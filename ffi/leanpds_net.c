#define _POSIX_C_SOURCE 200809L
#include <lean/lean.h>

#include <arpa/inet.h>
#include <ctype.h>
#include <errno.h>
#include <fcntl.h>
#include <netdb.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <sys/types.h>
#include <time.h>
#include <unistd.h>

#include <openssl/err.h>
#include <openssl/ssl.h>

/* =========================================================================
 * Global Initialization, Signal Handling & Thread-Safe Cached SSL_CTX
 * ========================================================================= */

static pthread_mutex_t g_init_mutex = PTHREAD_MUTEX_INITIALIZER;
static int g_net_initialized = 0;
static volatile sig_atomic_t g_stop_requested = 0;

static SSL_CTX *g_verified_ssl_ctx = NULL;
static SSL_CTX *g_unverified_ssl_ctx = NULL;

static void handle_shutdown_signal(int sig) {
    (void)sig;
    g_stop_requested = 1;
}

static void set_cloexec(int fd) {
    if (fd >= 0) {
        int flags = fcntl(fd, F_GETFD);
        if (flags >= 0) {
            (void)fcntl(fd, F_SETFD, flags | FD_CLOEXEC);
        }
    }
}

static void configure_ca_bundle(SSL_CTX *ctx) {
    SSL_CTX_set_default_verify_paths(ctx);
    const char *env_file = getenv("SSL_CERT_FILE");
    const char *env_dir  = getenv("SSL_CERT_DIR");
    if (env_file || env_dir) {
        SSL_CTX_load_verify_locations(ctx, env_file, env_dir);
    }
    static const char *const ca_candidates[] = {
        "/etc/pki/ca-trust/extracted/pem/tls-ca-bundle.pem",
        "/etc/ssl/certs/ca-certificates.crt",
        "/etc/ssl/cert.pem",
        "/etc/ssl/certs/ca-bundle.crt",
        "/etc/pki/tls/certs/ca-bundle.crt",
        NULL
    };
    for (int i = 0; ca_candidates[i] != NULL; i++) {
        if (access(ca_candidates[i], R_OK) == 0) {
            if (SSL_CTX_load_verify_locations(ctx, ca_candidates[i], NULL) == 1) {
                break;
            }
        }
    }
}

static void ensure_net_init(void) {
    pthread_mutex_lock(&g_init_mutex);
    if (!g_net_initialized) {
        signal(SIGPIPE, SIG_IGN);
        OPENSSL_init_ssl(0, NULL);
        g_net_initialized = 1;
    }
    pthread_mutex_unlock(&g_init_mutex);
}

static SSL_CTX *get_shared_ssl_ctx(int verify_tls) {
    ensure_net_init();
    pthread_mutex_lock(&g_init_mutex);
    SSL_CTX **slot = verify_tls ? &g_verified_ssl_ctx : &g_unverified_ssl_ctx;
    if (*slot == NULL) {
        SSL_CTX *ctx = SSL_CTX_new(TLS_client_method());
        if (ctx != NULL) {
            SSL_CTX_set_min_proto_version(ctx, TLS1_2_VERSION);
            SSL_CTX_set_mode(ctx, SSL_MODE_AUTO_RETRY | SSL_MODE_RELEASE_BUFFERS);
            SSL_CTX_set_session_cache_mode(ctx, SSL_SESS_CACHE_CLIENT);
            if (verify_tls) {
                configure_ca_bundle(ctx);
                SSL_CTX_set_verify(ctx, SSL_VERIFY_PEER, NULL);
            } else {
                SSL_CTX_set_verify(ctx, SSL_VERIFY_NONE, NULL);
            }
            *slot = ctx;
        }
    }
    SSL_CTX *out = *slot;
    pthread_mutex_unlock(&g_init_mutex);
    return out;
}

LEAN_EXPORT lean_obj_res leanpds_install_signal_handlers(lean_obj_arg world) {
    (void)world;
    ensure_net_init();
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = handle_shutdown_signal;
    sigemptyset(&sa.sa_mask);
    sa.sa_flags = 0; /* omit SA_RESTART so blocking poll wakes with EINTR immediately */
    sigaction(SIGINT, &sa, NULL);
    sigaction(SIGTERM, &sa, NULL);
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res leanpds_should_stop(lean_obj_arg world) {
    (void)world;
    uint8_t flag = g_stop_requested ? 1 : 0;
    return lean_io_result_mk_ok(lean_box(flag));
}

LEAN_EXPORT lean_obj_res leanpds_reset_stop_flag(lean_obj_arg world) {
    (void)world;
    g_stop_requested = 0;
    return lean_io_result_mk_ok(lean_box(0));
}

static lean_obj_res mk_io_err_str(const char *msg) {
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)));
}

static lean_obj_res mk_errno_err(const char *prefix) {
    char buf[256];
    snprintf(buf, sizeof(buf), "%s: %s (errno=%d)", prefix, strerror(errno), errno);
    return mk_io_err_str(buf);
}

/* =========================================================================
 * Server TCP Listen / Accept / Poll / Recv / Send / Close
 * ========================================================================= */

LEAN_EXPORT lean_obj_res leanpds_tcp_listen(b_lean_obj_arg host_obj, uint16_t port, uint32_t backlog) {
    ensure_net_init();
    const char *host = lean_string_cstr(host_obj);
    char port_str[16];
    snprintf(port_str, sizeof(port_str), "%u", (unsigned)port);

    struct addrinfo hints;
    memset(&hints, 0, sizeof(hints));
    hints.ai_family = (strchr(host, ':') != NULL) ? AF_INET6 : AF_INET;
    hints.ai_socktype = SOCK_STREAM;
    hints.ai_flags = AI_PASSIVE;

    struct addrinfo *res = NULL;
    int rc = getaddrinfo((host[0] == '\0') ? NULL : host, port_str, &hints, &res);
    if (rc != 0 || res == NULL) {
        hints.ai_family = AF_UNSPEC;
        rc = getaddrinfo((host[0] == '\0') ? NULL : host, port_str, &hints, &res);
    }
    if (rc != 0 || res == NULL) {
        char buf[256];
        snprintf(buf, sizeof(buf), "getaddrinfo failed for %s:%s: %s", host, port_str, gai_strerror(rc));
        return mk_io_err_str(buf);
    }

    int fd = socket(res->ai_family, res->ai_socktype, res->ai_protocol);
    if (fd < 0) {
        freeaddrinfo(res);
        return mk_errno_err("socket");
    }
    set_cloexec(fd);

    int yes = 1;
    setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &yes, sizeof(yes));
    setsockopt(fd, SOL_SOCKET, SO_KEEPALIVE, &yes, sizeof(yes));
    if (res->ai_family == AF_INET6 && strcmp(host, "::") == 0) {
        int no = 0;
        setsockopt(fd, IPPROTO_IPV6, IPV6_V6ONLY, &no, sizeof(no));
    }

    if (bind(fd, res->ai_addr, res->ai_addrlen) < 0) {
        int saved = errno;
        close(fd);
        freeaddrinfo(res);
        errno = saved;
        return mk_errno_err("bind");
    }
    freeaddrinfo(res);

    if (backlog < 128) backlog = 1024;
    if (listen(fd, (int)backlog) < 0) {
        int saved = errno;
        close(fd);
        errno = saved;
        return mk_errno_err("listen");
    }

    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
}

LEAN_EXPORT lean_obj_res leanpds_tcp_accept(uint32_t listen_fd, uint32_t timeout_ms) {
    ensure_net_init();
    if (g_stop_requested) {
        lean_object *pair = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(pair, 0, lean_box_uint32(0));
        lean_ctor_set(pair, 1, lean_mk_string(""));
        return lean_io_result_mk_ok(pair);
    }

    struct pollfd pfd;
    pfd.fd = (int)listen_fd;
    pfd.events = POLLIN;
    pfd.revents = 0;

    int prc = poll(&pfd, 1, (int)timeout_ms);
    if (prc < 0) {
        if (errno == EINTR) {
            lean_object *pair = lean_alloc_ctor(0, 2, 0);
            lean_ctor_set(pair, 0, lean_box_uint32(0));
            lean_ctor_set(pair, 1, lean_mk_string(""));
            return lean_io_result_mk_ok(pair);
        }
        return mk_errno_err("poll(accept)");
    }
    if (prc == 0 || !(pfd.revents & POLLIN)) {
        lean_object *pair = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(pair, 0, lean_box_uint32(0));
        lean_ctor_set(pair, 1, lean_mk_string(""));
        return lean_io_result_mk_ok(pair);
    }

    struct sockaddr_storage ss;
    socklen_t slen = sizeof(ss);
    int cfd = accept((int)listen_fd, (struct sockaddr *)&ss, &slen);
    if (cfd < 0) {
        if (errno == EAGAIN || errno == EWOULDBLOCK || errno == EINTR) {
            lean_object *pair = lean_alloc_ctor(0, 2, 0);
            lean_ctor_set(pair, 0, lean_box_uint32(0));
            lean_ctor_set(pair, 1, lean_mk_string(""));
            return lean_io_result_mk_ok(pair);
        }
        return mk_errno_err("accept");
    }

    set_cloexec(cfd);
    int one = 1;
    setsockopt(cfd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
    setsockopt(cfd, SOL_SOCKET, SO_KEEPALIVE, &one, sizeof(one));

    char ipbuf[INET6_ADDRSTRLEN];
    ipbuf[0] = '\0';
    if (ss.ss_family == AF_INET) {
        struct sockaddr_in *s4 = (struct sockaddr_in *)&ss;
        inet_ntop(AF_INET, &s4->sin_addr, ipbuf, sizeof(ipbuf));
    } else if (ss.ss_family == AF_INET6) {
        struct sockaddr_in6 *s6 = (struct sockaddr_in6 *)&ss;
        inet_ntop(AF_INET6, &s6->sin6_addr, ipbuf, sizeof(ipbuf));
        if (strncmp(ipbuf, "::ffff:", 7) == 0) {
            memmove(ipbuf, ipbuf + 7, strlen(ipbuf + 7) + 1);
        }
    }

    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, lean_box_uint32((uint32_t)cfd));
    lean_ctor_set(pair, 1, lean_mk_string(ipbuf));
    return lean_io_result_mk_ok(pair);
}

LEAN_EXPORT lean_obj_res leanpds_tcp_poll_read(uint32_t fd, uint32_t timeout_ms) {
    struct pollfd pfd;
    pfd.fd = (int)fd;
    pfd.events = POLLIN;
    pfd.revents = 0;
    int rc = poll(&pfd, 1, (int)timeout_ms);
    if (rc < 0) {
        if (errno == EINTR) return lean_io_result_mk_ok(lean_box(0));
        return mk_errno_err("poll(read)");
    }
    uint8_t ready = (rc > 0 && (pfd.revents & (POLLIN | POLLHUP | POLLERR))) ? 1 : 0;
    return lean_io_result_mk_ok(lean_box(ready));
}

LEAN_EXPORT lean_obj_res leanpds_tcp_recv(uint32_t fd, uint32_t max_bytes, uint32_t timeout_ms) {
    ensure_net_init();
    if (max_bytes == 0) max_bytes = 1;
    if (max_bytes > 4 * 1024 * 1024) max_bytes = 4 * 1024 * 1024;

    struct pollfd pfd;
    pfd.fd = (int)fd;
    pfd.events = POLLIN;
    pfd.revents = 0;

    uint32_t waited = 0;
    int prc = 0;
    for (;;) {
        if (g_stop_requested) {
            lean_object *empty = lean_alloc_sarray(1, 0, 0);
            lean_object *pair = lean_alloc_ctor(0, 2, 0);
            lean_ctor_set(pair, 0, lean_box(1));
            lean_ctor_set(pair, 1, empty);
            return lean_io_result_mk_ok(pair);
        }
        uint32_t rem_ms = (timeout_ms > waited) ? (timeout_ms - waited) : 0;
        uint32_t slice = (rem_ms > 100) ? 100 : rem_ms;
        pfd.revents = 0;
        prc = poll(&pfd, 1, (int)slice);
        if (prc != 0 || timeout_ms == 0) break;
        waited += slice;
        if (waited >= timeout_ms) break;
    }
    if (prc < 0) {
        if (errno == EINTR) {
            lean_object *empty = lean_alloc_sarray(1, 0, 0);
            lean_object *pair = lean_alloc_ctor(0, 2, 0);
            lean_ctor_set(pair, 0, lean_box(1));
            lean_ctor_set(pair, 1, empty);
            return lean_io_result_mk_ok(pair);
        }
        return mk_errno_err("poll(recv)");
    }
    if (prc == 0) {
        lean_object *empty = lean_alloc_sarray(1, 0, 0);
        lean_object *pair = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(pair, 0, lean_box(1));
        lean_ctor_set(pair, 1, empty);
        return lean_io_result_mk_ok(pair);
    }

    uint8_t stack_buf[65536];
    uint8_t *tmp = (max_bytes <= sizeof(stack_buf)) ? stack_buf : (uint8_t *)malloc(max_bytes);
    if (!tmp) return mk_io_err_str("malloc failed in tcp_recv");

    ssize_t n = recv((int)fd, tmp, max_bytes, 0);
    if (n < 0) {
        int saved = errno;
        if (tmp != stack_buf) free(tmp);
        if (saved == EINTR || saved == EAGAIN || saved == EWOULDBLOCK) {
            lean_object *empty = lean_alloc_sarray(1, 0, 0);
            lean_object *pair = lean_alloc_ctor(0, 2, 0);
            lean_ctor_set(pair, 0, lean_box(1));
            lean_ctor_set(pair, 1, empty);
            return lean_io_result_mk_ok(pair);
        }
        errno = saved;
        return mk_errno_err("recv");
    }

    lean_object *arr = lean_alloc_sarray(1, (size_t)n, (size_t)n);
    if (n > 0) {
        memcpy(lean_sarray_cptr(arr), tmp, (size_t)n);
    }
    if (tmp != stack_buf) free(tmp);

    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, lean_box(0));
    lean_ctor_set(pair, 1, arr);
    return lean_io_result_mk_ok(pair);
}

LEAN_EXPORT lean_obj_res leanpds_tcp_send_all(uint32_t fd, b_lean_obj_arg data_obj) {
    ensure_net_init();
    const uint8_t *ptr = lean_sarray_cptr(data_obj);
    size_t len = lean_sarray_size(data_obj);
    size_t sent = 0;
    while (sent < len) {
#ifdef MSG_NOSIGNAL
        ssize_t n = send((int)fd, ptr + sent, len - sent, MSG_NOSIGNAL);
#else
        ssize_t n = send((int)fd, ptr + sent, len - sent, 0);
#endif
        if (n < 0) {
            if (errno == EINTR) continue;
            if (errno == EAGAIN || errno == EWOULDBLOCK) {
                struct pollfd pfd = { .fd = (int)fd, .events = POLLOUT, .revents = 0 };
                int pr = poll(&pfd, 1, 5000);
                if (pr == 0) return mk_io_err_str("send poll timed out");
                continue;
            }
            return mk_errno_err("send");
        }
        if (n == 0) {
            return mk_io_err_str("send returned 0 (peer closed)");
        }
        sent += (size_t)n;
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res leanpds_tcp_close(uint32_t fd) {
    if (fd > 0) {
        close((int)fd);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res leanpds_now_micros(lean_obj_arg world) {
    (void)world;
    struct timespec ts;
    clock_gettime(CLOCK_REALTIME, &ts);
    uint64_t micros = (uint64_t)ts.tv_sec * 1000000ULL + (uint64_t)(ts.tv_nsec / 1000ULL);
    return lean_io_result_mk_ok(lean_box_uint64(micros));
}

/* =========================================================================
 * Zero-Copy O(1) File Slice `pread` & `stat` Size Helpers (for WAL & Range Blobs)
 * ========================================================================= */

LEAN_EXPORT lean_obj_res leanpds_file_size(b_lean_obj_arg path_obj) {
    const char *path = lean_string_cstr(path_obj);
    struct stat st;
    if (stat(path, &st) != 0 || !S_ISREG(st.st_mode)) {
        lean_object *pair = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(pair, 0, lean_box(0));
        lean_ctor_set(pair, 1, lean_box_uint64(0));
        return lean_io_result_mk_ok(pair);
    }
    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, lean_box(1));
    lean_ctor_set(pair, 1, lean_box_uint64((uint64_t)st.st_size));
    return lean_io_result_mk_ok(pair);
}

LEAN_EXPORT lean_obj_res leanpds_pread_file(b_lean_obj_arg path_obj, uint64_t offset, uint32_t length) {
    const char *path = lean_string_cstr(path_obj);
    if (length > 64 * 1024 * 1024) {
        length = 64 * 1024 * 1024;
    }
    int fd = open(path, O_RDONLY | O_CLOEXEC);
    if (fd < 0) {
        return mk_errno_err("open(pread_file)");
    }
    lean_object *arr = lean_alloc_sarray(1, 0, length);
    uint8_t *dst = lean_sarray_cptr(arr);
    size_t total = 0;
    while (total < (size_t)length) {
        ssize_t n = pread(fd, dst + total, (size_t)length - total, (off_t)(offset + total));
        if (n < 0) {
            if (errno == EINTR) continue;
            int saved = errno;
            close(fd);
            lean_dec_ref(arr);
            errno = saved;
            return mk_errno_err("pread");
        }
        if (n == 0) break;
        total += (size_t)n;
    }
    close(fd);
    /* Adjust actual ByteArray logical size to bytes read */
    lean_sarray_object *sarr = lean_to_sarray(arr);
    sarr->m_size = total;
    return lean_io_result_mk_ok(arr);
}

/* =========================================================================
 * Outbound HTTP/1.1 Keep-Alive TLS/TCP Connection Pool & Framing Engine
 * ========================================================================= */

#define POOL_MAX_CONNS 24
#define POOL_IDLE_TTL_SEC 25

typedef struct {
    int in_use;
    char host[256];
    uint16_t port;
    uint8_t use_tls;
    uint8_t verify_tls;
    int fd;
    SSL *ssl;
    time_t last_used;
} pooled_conn_t;

static pthread_mutex_t g_pool_mutex = PTHREAD_MUTEX_INITIALIZER;
static pooled_conn_t g_conn_pool[POOL_MAX_CONNS];

static void close_raw_conn(int fd, SSL *ssl) {
    if (ssl != NULL) {
        SSL_shutdown(ssl);
        SSL_free(ssl);
    }
    if (fd >= 0) {
        close(fd);
    }
}

static int is_socket_still_clean_idle(int fd) {
    struct pollfd pfd;
    pfd.fd = fd;
    pfd.events = POLLIN;
    pfd.revents = 0;
    int rc = poll(&pfd, 1, 0);
    /* An idle HTTP/1.1 client socket should NOT be readable (POLLIN means EOF/FIN or stray data). */
    return (rc == 0 && pfd.revents == 0) ? 1 : 0;
}

static int pool_checkout(const char *host, uint16_t port, uint8_t use_tls, uint8_t verify_tls, int *out_fd, SSL **out_ssl) {
    if (strlen(host) >= sizeof(g_conn_pool[0].host)) return 0;
    time_t now = time(NULL);
    pthread_mutex_lock(&g_pool_mutex);
    for (int i = 0; i < POOL_MAX_CONNS; i++) {
        if (!g_conn_pool[i].in_use) continue;
        if (now - g_conn_pool[i].last_used > POOL_IDLE_TTL_SEC) {
            int stale_fd = g_conn_pool[i].fd;
            SSL *stale_ssl = g_conn_pool[i].ssl;
            g_conn_pool[i].in_use = 0;
            pthread_mutex_unlock(&g_pool_mutex);
            close_raw_conn(stale_fd, stale_ssl);
            pthread_mutex_lock(&g_pool_mutex);
            continue;
        }
        if (g_conn_pool[i].port == port &&
            g_conn_pool[i].use_tls == use_tls &&
            g_conn_pool[i].verify_tls == verify_tls &&
            strcmp(g_conn_pool[i].host, host) == 0) {
            int fd = g_conn_pool[i].fd;
            SSL *ssl = g_conn_pool[i].ssl;
            g_conn_pool[i].in_use = 0;
            pthread_mutex_unlock(&g_pool_mutex);
            if (is_socket_still_clean_idle(fd)) {
                *out_fd = fd;
                *out_ssl = ssl;
                return 1;
            }
            close_raw_conn(fd, ssl);
            pthread_mutex_lock(&g_pool_mutex);
        }
    }
    pthread_mutex_unlock(&g_pool_mutex);
    return 0;
}

static void pool_checkin(const char *host, uint16_t port, uint8_t use_tls, uint8_t verify_tls, int fd, SSL *ssl) {
    if (strlen(host) >= sizeof(g_conn_pool[0].host)) {
        close_raw_conn(fd, ssl);
        return;
    }
    time_t now = time(NULL);
    int victim_fd = -1;
    SSL *victim_ssl = NULL;
    int stored = 0;

    pthread_mutex_lock(&g_pool_mutex);
    int oldest_idx = 0;
    time_t oldest_time = now + 1;
    for (int i = 0; i < POOL_MAX_CONNS; i++) {
        if (!g_conn_pool[i].in_use) {
            g_conn_pool[i].in_use = 1;
            strncpy(g_conn_pool[i].host, host, sizeof(g_conn_pool[i].host) - 1);
            g_conn_pool[i].host[sizeof(g_conn_pool[i].host) - 1] = '\0';
            g_conn_pool[i].port = port;
            g_conn_pool[i].use_tls = use_tls;
            g_conn_pool[i].verify_tls = verify_tls;
            g_conn_pool[i].fd = fd;
            g_conn_pool[i].ssl = ssl;
            g_conn_pool[i].last_used = now;
            stored = 1;
            break;
        }
        if (g_conn_pool[i].last_used < oldest_time) {
            oldest_time = g_conn_pool[i].last_used;
            oldest_idx = i;
        }
    }
    if (!stored) {
        victim_fd = g_conn_pool[oldest_idx].fd;
        victim_ssl = g_conn_pool[oldest_idx].ssl;
        strncpy(g_conn_pool[oldest_idx].host, host, sizeof(g_conn_pool[oldest_idx].host) - 1);
        g_conn_pool[oldest_idx].host[sizeof(g_conn_pool[oldest_idx].host) - 1] = '\0';
        g_conn_pool[oldest_idx].port = port;
        g_conn_pool[oldest_idx].use_tls = use_tls;
        g_conn_pool[oldest_idx].verify_tls = verify_tls;
        g_conn_pool[oldest_idx].fd = fd;
        g_conn_pool[oldest_idx].ssl = ssl;
        g_conn_pool[oldest_idx].last_used = now;
    }
    pthread_mutex_unlock(&g_pool_mutex);

    if (victim_fd >= 0) {
        close_raw_conn(victim_fd, victim_ssl);
    }
}

static int strncasecmp_ascii(const char *a, const char *b, size_t n) {
    for (size_t i = 0; i < n; i++) {
        int ca = tolower((unsigned char)a[i]);
        int cb = tolower((unsigned char)b[i]);
        if (ca != cb) return ca - cb;
        if (ca == 0) return 0;
    }
    return 0;
}

static int memcontains_ci(const char *hay, size_t hay_len, const char *needle) {
    size_t nlen = strlen(needle);
    if (nlen == 0 || hay_len < nlen) return 0;
    for (size_t i = 0; i + nlen <= hay_len; i++) {
        if (strncasecmp_ascii(hay + i, needle, nlen) == 0) return 1;
    }
    return 0;
}

static ssize_t find_header_end_c(const uint8_t *buf, size_t len) {
    if (len < 4) return -1;
    for (size_t i = 0; i + 3 < len; i++) {
        if (buf[i] == '\r' && buf[i + 1] == '\n' && buf[i + 2] == '\r' && buf[i + 3] == '\n') {
            return (ssize_t)(i + 4);
        }
    }
    return -1;
}

/* Check if chunked body in `body[0..len)` has reached terminating `0\r\n...\r\n`.
   Returns 1 and sets `*out_end` on complete body, 0 if incomplete, -1 if malformed. */
static int check_chunked_complete(const uint8_t *body, size_t len, size_t *out_end) {
    size_t cur = 0;
    while (cur < len) {
        size_t line_end = cur;
        int found_crlf = 0;
        while (line_end + 1 < len) {
            if (body[line_end] == '\r' && body[line_end + 1] == '\n') {
                found_crlf = 1;
                break;
            }
            line_end++;
        }
        if (!found_crlf) return 0;
        size_t chunk_len = 0;
        int saw_hex = 0;
        for (size_t k = cur; k < line_end; k++) {
            char c = (char)body[k];
            if (c == ';' || c == ' ' || c == '\t') break;
            size_t d = 0;
            if (c >= '0' && c <= '9') d = (size_t)(c - '0');
            else if (c >= 'a' && c <= 'f') d = (size_t)(10 + c - 'a');
            else if (c >= 'A' && c <= 'F') d = (size_t)(10 + c - 'A');
            else return -1;
            chunk_len = (chunk_len << 4) + d;
            saw_hex = 1;
        }
        if (!saw_hex) return -1;
        size_t data_start = line_end + 2;
        if (chunk_len == 0) {
            /* Consume optional trailers until blank line `\r\n` */
            size_t tcur = data_start;
            while (tcur + 1 < len) {
                if (body[tcur] == '\r' && body[tcur + 1] == '\n') {
                    *out_end = tcur + 2;
                    return 1;
                }
                /* Advance to end of trailer line */
                int t_crlf = 0;
                while (tcur + 1 < len) {
                    if (body[tcur] == '\r' && body[tcur + 1] == '\n') {
                        tcur += 2;
                        t_crlf = 1;
                        break;
                    }
                    tcur++;
                }
                if (!t_crlf) return 0;
            }
            return 0;
        }
        if (data_start + chunk_len + 2 > len) return 0;
        if (body[data_start + chunk_len] != '\r' || body[data_start + chunk_len + 1] != '\n') {
            return -1;
        }
        cur = data_start + chunk_len + 2;
    }
    return 0;
}

typedef enum {
    FRAME_UNKNOWN = 0,
    FRAME_FIXED = 1,
    FRAME_CHUNKED = 2,
    FRAME_EOF = 3
} http_frame_mode_t;

static void parse_response_framing(
    const uint8_t *buf,
    size_t hdr_end,
    int is_head_req,
    http_frame_mode_t *out_mode,
    size_t *out_expected_total,
    int *out_peer_close
) {
    *out_mode = FRAME_EOF;
    *out_expected_total = 0;
    *out_peer_close = 0;

    int status_code = 0;
    const char *p = (const char *)buf;
    const char *end = p + (hdr_end - 4);

    /* Parse status line: HTTP/1.1 200 ... */
    const char *sp = memchr(p, ' ', (size_t)(end - p));
    if (sp != NULL && sp + 4 <= end) {
        while (sp < end && *sp == ' ') sp++;
        while (sp < end && *sp >= '0' && *sp <= '9') {
            status_code = status_code * 10 + (*sp - '0');
            sp++;
        }
    }

    int has_cl = 0;
    size_t cl_val = 0;
    int is_chunked = 0;

    const char *line = memchr(p, '\n', (size_t)(end - p));
    if (line != NULL) line++;
    while (line != NULL && line < end) {
        const char *next_nl = memchr(line, '\n', (size_t)(end - line));
        const char *lend = next_nl ? next_nl : end;
        if (lend > line && *(lend - 1) == '\r') lend--;
        size_t llen = (size_t)(lend - line);
        const char *colon = memchr(line, ':', llen);
        if (colon != NULL) {
            size_t klen = (size_t)(colon - line);
            const char *vstart = colon + 1;
            while (vstart < lend && (*vstart == ' ' || *vstart == '\t')) vstart++;
            size_t vlen = (size_t)(lend - vstart);
            if (klen == 14 && strncasecmp_ascii(line, "content-length", 14) == 0) {
                size_t acc = 0;
                int ok = (vlen > 0);
                for (size_t j = 0; j < vlen; j++) {
                    if (vstart[j] >= '0' && vstart[j] <= '9') {
                        acc = acc * 10 + (size_t)(vstart[j] - '0');
                    } else if (vstart[j] == ' ' || vstart[j] == '\t') {
                        break;
                    } else {
                        ok = 0;
                        break;
                    }
                }
                if (ok) {
                    has_cl = 1;
                    cl_val = acc;
                }
            } else if (klen == 17 && strncasecmp_ascii(line, "transfer-encoding", 17) == 0) {
                if (memcontains_ci(vstart, vlen, "chunked")) {
                    is_chunked = 1;
                }
            } else if (klen == 10 && strncasecmp_ascii(line, "connection", 10) == 0) {
                if (memcontains_ci(vstart, vlen, "close")) {
                    *out_peer_close = 1;
                }
            }
        }
        line = next_nl ? (next_nl + 1) : NULL;
    }

    if (is_head_req || status_code == 204 || status_code == 304) {
        *out_mode = FRAME_FIXED;
        *out_expected_total = hdr_end;
    } else if (is_chunked) {
        *out_mode = FRAME_CHUNKED;
    } else if (has_cl) {
        *out_mode = FRAME_FIXED;
        *out_expected_total = hdr_end + cl_val;
    } else {
        *out_mode = FRAME_EOF;
        *out_peer_close = 1;
    }
}

static int open_fresh_outbound_conn(
    const char *host,
    uint16_t port,
    uint8_t use_tls,
    uint8_t verify_tls,
    uint32_t timeout_ms,
    int *out_fd,
    SSL **out_ssl,
    char *err_buf,
    size_t err_cap
) {
    char port_str[16];
    snprintf(port_str, sizeof(port_str), "%u", (unsigned)port);

    struct addrinfo hints;
    memset(&hints, 0, sizeof(hints));
    hints.ai_family = AF_UNSPEC;
    hints.ai_socktype = SOCK_STREAM;

    struct addrinfo *res = NULL;
    int rc = getaddrinfo(host, port_str, &hints, &res);
    if (rc != 0 || !res) {
        snprintf(err_buf, err_cap, "outbound getaddrinfo(%s:%s) failed: %s", host, port_str, gai_strerror(rc));
        return -1;
    }

    int fd = -1;
    for (struct addrinfo *ai = res; ai != NULL; ai = ai->ai_next) {
        fd = socket(ai->ai_family, ai->ai_socktype, ai->ai_protocol);
        if (fd < 0) continue;
        set_cloexec(fd);

        struct timeval tv;
        tv.tv_sec = timeout_ms / 1000;
        tv.tv_usec = (timeout_ms % 1000) * 1000;
        setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof(tv));
        setsockopt(fd, SOL_SOCKET, SO_SNDTIMEO, &tv, sizeof(tv));
        int one = 1;
        setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
        setsockopt(fd, SOL_SOCKET, SO_KEEPALIVE, &one, sizeof(one));

        if (connect(fd, ai->ai_addr, ai->ai_addrlen) == 0) {
            break;
        }
        close(fd);
        fd = -1;
    }
    freeaddrinfo(res);

    if (fd < 0) {
        snprintf(err_buf, err_cap, "outbound connect(%s:%s) failed: %s", host, port_str, strerror(errno));
        return -1;
    }

    SSL *ssl = NULL;
    if (use_tls) {
        SSL_CTX *ctx = get_shared_ssl_ctx(verify_tls);
        if (!ctx) {
            close(fd);
            snprintf(err_buf, err_cap, "SSL_CTX initialization failed");
            return -1;
        }
        ssl = SSL_new(ctx);
        if (!ssl) {
            close(fd);
            snprintf(err_buf, err_cap, "SSL_new failed");
            return -1;
        }
        SSL_set_tlsext_host_name(ssl, host);
        if (verify_tls) {
            SSL_set1_host(ssl, host);
        }
        SSL_set_fd(ssl, fd);
        if (SSL_connect(ssl) != 1) {
            unsigned long err = ERR_get_error();
            char ebuf[200];
            ERR_error_string_n(err, ebuf, sizeof(ebuf));
            SSL_free(ssl);
            close(fd);
            snprintf(err_buf, err_cap, "SSL_connect failed: %s", ebuf);
            return -1;
        }
    }

    *out_fd = fd;
    *out_ssl = ssl;
    return 0;
}

LEAN_EXPORT lean_obj_res leanpds_net_exchange(
    b_lean_obj_arg host_obj,
    uint16_t port,
    uint8_t use_tls,
    uint8_t verify_tls,
    b_lean_obj_arg req_bytes_obj,
    uint32_t timeout_ms
) {
    ensure_net_init();
    const char *host = lean_string_cstr(host_obj);
    const uint8_t *req_ptr = lean_sarray_cptr(req_bytes_obj);
    size_t req_len = lean_sarray_size(req_bytes_obj);
    int is_head_req = (req_len >= 5 && memcmp(req_ptr, "HEAD ", 5) == 0);
    int req_wants_close = memcontains_ci((const char *)req_ptr, req_len < 512 ? req_len : 512, "connection: close");

    const size_t max_resp = 64 * 1024 * 1024;
    size_t cap = 65536;
    uint8_t *buf = (uint8_t *)malloc(cap);
    if (!buf) {
        return mk_io_err_str("malloc failed in net_exchange");
    }

    char err_buf[384];
    err_buf[0] = '\0';

    for (int attempt = 0; attempt < 2; attempt++) {
        int fd = -1;
        SSL *ssl = NULL;
        int from_pool = 0;

        if (attempt == 0 && pool_checkout(host, port, use_tls, verify_tls, &fd, &ssl)) {
            from_pool = 1;
            struct timeval tv;
            tv.tv_sec = timeout_ms / 1000;
            tv.tv_usec = (timeout_ms % 1000) * 1000;
            setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof(tv));
            setsockopt(fd, SOL_SOCKET, SO_SNDTIMEO, &tv, sizeof(tv));
        } else {
            if (open_fresh_outbound_conn(host, port, use_tls, verify_tls, timeout_ms, &fd, &ssl, err_buf, sizeof(err_buf)) != 0) {
                free(buf);
                return mk_io_err_str(err_buf);
            }
        }

        /* Write request bytes */
        size_t sent = 0;
        int write_failed = 0;
        while (sent < req_len) {
            if (use_tls) {
                int wn = SSL_write(ssl, req_ptr + sent, (int)(req_len - sent));
                if (wn <= 0) {
                    write_failed = 1;
                    break;
                }
                sent += (size_t)wn;
            } else {
#ifdef MSG_NOSIGNAL
                ssize_t wn = send(fd, req_ptr + sent, req_len - sent, MSG_NOSIGNAL);
#else
                ssize_t wn = send(fd, req_ptr + sent, req_len - sent, 0);
#endif
                if (wn < 0) {
                    if (errno == EINTR) continue;
                    write_failed = 1;
                    break;
                }
                if (wn == 0) {
                    write_failed = 1;
                    break;
                }
                sent += (size_t)wn;
            }
        }

        if (write_failed) {
            close_raw_conn(fd, ssl);
            if (from_pool && attempt == 0) {
                continue; /* stale pooled socket: retry transparently on fresh connection */
            }
            free(buf);
            return mk_io_err_str("outbound socket write failed");
        }

        /* Read HTTP/1.1 response using exact framing detection */
        size_t total = 0;
        ssize_t hdr_end = -1;
        http_frame_mode_t frame_mode = FRAME_UNKNOWN;
        size_t expected_total = 0;
        int peer_close = 0;
        int clean_framed_complete = 0;

        for (;;) {
            if (hdr_end >= 0) {
                if (frame_mode == FRAME_FIXED && total >= expected_total) {
                    clean_framed_complete = (total == expected_total);
                    break;
                }
                if (frame_mode == FRAME_CHUNKED) {
                    size_t chunk_end = 0;
                    int crc = check_chunked_complete(buf + hdr_end, total - (size_t)hdr_end, &chunk_end);
                    if (crc == 1) {
                        expected_total = (size_t)hdr_end + chunk_end;
                        clean_framed_complete = (total == expected_total);
                        break;
                    } else if (crc < 0) {
                        peer_close = 1;
                        break;
                    }
                }
            }

            if (total + 16384 > cap) {
                if (cap * 2 > max_resp) {
                    peer_close = 1;
                    break;
                }
                cap *= 2;
                uint8_t *nb = (uint8_t *)realloc(buf, cap);
                if (!nb) {
                    close_raw_conn(fd, ssl);
                    free(buf);
                    return mk_io_err_str("realloc failed in net_exchange");
                }
                buf = nb;
            }

            ssize_t rn = 0;
            if (use_tls) {
                rn = (ssize_t)SSL_read(ssl, buf + total, 16384);
            } else {
                do {
                    rn = recv(fd, buf + total, 16384, 0);
                } while (rn < 0 && errno == EINTR);
            }

            if (rn <= 0) {
                peer_close = 1;
                break;
            }
            total += (size_t)rn;

            if (hdr_end < 0) {
                hdr_end = find_header_end_c(buf, total);
                if (hdr_end >= 0) {
                    parse_response_framing(buf, (size_t)hdr_end, is_head_req, &frame_mode, &expected_total, &peer_close);
                }
            }
        }

        if (total == 0 && from_pool && attempt == 0) {
            close_raw_conn(fd, ssl);
            continue; /* upstream closed idle keep-alive socket right as we wrote: retry fresh */
        }

        if (!req_wants_close && !peer_close && clean_framed_complete) {
            pool_checkin(host, port, use_tls, verify_tls, fd, ssl);
        } else {
            close_raw_conn(fd, ssl);
        }

        size_t out_len = (clean_framed_complete && expected_total > 0 && expected_total <= total) ? expected_total : total;
        lean_object *arr = lean_alloc_sarray(1, out_len, out_len);
        if (out_len > 0) {
            memcpy(lean_sarray_cptr(arr), buf, out_len);
        }
        free(buf);
        return lean_io_result_mk_ok(arr);
    }

    free(buf);
    return mk_io_err_str("outbound exchange failed after pooled connection retry");
}
