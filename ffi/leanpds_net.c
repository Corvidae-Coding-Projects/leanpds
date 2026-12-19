#define _POSIX_C_SOURCE 200809L
#include <lean/lean.h>

#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <netdb.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/time.h>
#include <sys/types.h>
#include <time.h>
#include <unistd.h>

#include <openssl/err.h>
#include <openssl/ssl.h>

static int g_net_initialized = 0;

static void ensure_net_init(void) {
    if (!g_net_initialized) {
        signal(SIGPIPE, SIG_IGN);
        OPENSSL_init_ssl(0, NULL);
        g_net_initialized = 1;
    }
}

static lean_obj_res mk_io_err_str(const char *msg) {
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)));
}

static lean_obj_res mk_errno_err(const char *prefix) {
    char buf[256];
    snprintf(buf, sizeof(buf), "%s: %s (errno=%d)", prefix, strerror(errno), errno);
    return mk_io_err_str(buf);
}

/* Listen on host:port and return socket fd as UInt32 */
LEAN_EXPORT lean_obj_res leanpds_tcp_listen(b_lean_obj_arg host_obj, uint16_t port, uint32_t backlog) {
    ensure_net_init();
    const char *host = lean_string_cstr(host_obj);
    char port_str[16];
    snprintf(port_str, sizeof(port_str), "%u", (unsigned)port);

    struct addrinfo hints;
    memset(&hints, 0, sizeof(hints));
    hints.ai_family = AF_INET;
    hints.ai_socktype = SOCK_STREAM;
    hints.ai_flags = AI_PASSIVE;

    struct addrinfo *res = NULL;
    int rc = getaddrinfo((host[0] == '\0') ? NULL : host, port_str, &hints, &res);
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

    int yes = 1;
    setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &yes, sizeof(yes));

    if (bind(fd, res->ai_addr, res->ai_addrlen) < 0) {
        int saved = errno;
        close(fd);
        freeaddrinfo(res);
        errno = saved;
        return mk_errno_err("bind");
    }
    freeaddrinfo(res);

    if (listen(fd, (int)backlog) < 0) {
        int saved = errno;
        close(fd);
        errno = saved;
        return mk_errno_err("listen");
    }

    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
}

/* Poll + accept with timeout_ms.
   Returns (0, "") on timeout, or (client_fd, peer_ip) on accepted connection. */
LEAN_EXPORT lean_obj_res leanpds_tcp_accept(uint32_t listen_fd, uint32_t timeout_ms) {
    ensure_net_init();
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

    int one = 1;
    setsockopt(cfd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));

    char ipbuf[INET6_ADDRSTRLEN];
    ipbuf[0] = '\0';
    if (ss.ss_family == AF_INET) {
        struct sockaddr_in *s4 = (struct sockaddr_in *)&ss;
        inet_ntop(AF_INET, &s4->sin_addr, ipbuf, sizeof(ipbuf));
    } else if (ss.ss_family == AF_INET6) {
        struct sockaddr_in6 *s6 = (struct sockaddr_in6 *)&ss;
        inet_ntop(AF_INET6, &s6->sin6_addr, ipbuf, sizeof(ipbuf));
    }

    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, lean_box_uint32((uint32_t)cfd));
    lean_ctor_set(pair, 1, lean_mk_string(ipbuf));
    return lean_io_result_mk_ok(pair);
}

/* Poll a socket for readability within timeout_ms.
   Returns 1 if readable (or HUP/ERR so recv will observe EOF), 0 if timed out. */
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

/* Receive up to max_bytes within timeout_ms.
   Returns (status, ByteArray):
   status = 0 -> got bytes (empty ByteArray means clean EOF!)
   status = 1 -> timeout (no bytes arrived within timeout_ms) */
LEAN_EXPORT lean_obj_res leanpds_tcp_recv(uint32_t fd, uint32_t max_bytes, uint32_t timeout_ms) {
    ensure_net_init();
    if (max_bytes == 0) max_bytes = 1;
    if (max_bytes > 4 * 1024 * 1024) max_bytes = 4 * 1024 * 1024;

    struct pollfd pfd;
    pfd.fd = (int)fd;
    pfd.events = POLLIN;
    pfd.revents = 0;

    int prc = poll(&pfd, 1, (int)timeout_ms);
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

    uint8_t *tmp = (uint8_t *)malloc(max_bytes);
    if (!tmp) return mk_io_err_str("malloc failed in tcp_recv");

    ssize_t n = recv((int)fd, tmp, max_bytes, 0);
    if (n < 0) {
        int saved = errno;
        free(tmp);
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
    free(tmp);

    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, lean_box(0));
    lean_ctor_set(pair, 1, arr);
    return lean_io_result_mk_ok(pair);
}

/* Send all bytes in ByteArray over socket fd */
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
                poll(&pfd, 1, 5000);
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

/* Close socket fd */
LEAN_EXPORT lean_obj_res leanpds_tcp_close(uint32_t fd) {
    if (fd > 0) {
        close((int)fd);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

/* Wall-clock Unix timestamp in microseconds (for ATProto TIDs and JWT timestamps) */
LEAN_EXPORT lean_obj_res leanpds_now_micros(lean_obj_arg world) {
    (void)world;
    struct timespec ts;
    clock_gettime(CLOCK_REALTIME, &ts);
    uint64_t micros = (uint64_t)ts.tv_sec * 1000000ULL + (uint64_t)(ts.tv_nsec / 1000ULL);
    return lean_io_result_mk_ok(lean_box_uint64(micros));
}

/* Outbound TCP or TLS raw request-response byte pipe (for AppView proxy, PLC directory, did:web).
   Pure Lean constructs the HTTP/1.1 request bytes (with Connection: close) and parses the raw response bytes. */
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
    char port_str[16];
    snprintf(port_str, sizeof(port_str), "%u", (unsigned)port);

    struct addrinfo hints;
    memset(&hints, 0, sizeof(hints));
    hints.ai_family = AF_UNSPEC;
    hints.ai_socktype = SOCK_STREAM;

    struct addrinfo *res = NULL;
    int rc = getaddrinfo(host, port_str, &hints, &res);
    if (rc != 0 || !res) {
        char buf[256];
        snprintf(buf, sizeof(buf), "outbound getaddrinfo(%s:%s) failed: %s", host, port_str, gai_strerror(rc));
        return mk_io_err_str(buf);
    }

    int fd = -1;
    for (struct addrinfo *ai = res; ai != NULL; ai = ai->ai_next) {
        fd = socket(ai->ai_family, ai->ai_socktype, ai->ai_protocol);
        if (fd < 0) continue;

        struct timeval tv;
        tv.tv_sec = timeout_ms / 1000;
        tv.tv_usec = (timeout_ms % 1000) * 1000;
        setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof(tv));
        setsockopt(fd, SOL_SOCKET, SO_SNDTIMEO, &tv, sizeof(tv));

        if (connect(fd, ai->ai_addr, ai->ai_addrlen) == 0) {
            break;
        }
        close(fd);
        fd = -1;
    }
    freeaddrinfo(res);

    if (fd < 0) {
        return mk_errno_err("outbound connect");
    }

    const uint8_t *req_ptr = lean_sarray_cptr(req_bytes_obj);
    size_t req_len = lean_sarray_size(req_bytes_obj);

    size_t cap = 65536;
    size_t total = 0;
    const size_t max_resp = 32 * 1024 * 1024;
    uint8_t *buf = (uint8_t *)malloc(cap);
    if (!buf) {
        close(fd);
        return mk_io_err_str("malloc failed in net_exchange");
    }

    if (use_tls) {
        SSL_CTX *ctx = SSL_CTX_new(TLS_client_method());
        if (!ctx) {
            free(buf);
            close(fd);
            return mk_io_err_str("SSL_CTX_new failed");
        }
        if (verify_tls) {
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
            SSL_CTX_set_verify(ctx, SSL_VERIFY_PEER, NULL);
        } else {
            SSL_CTX_set_verify(ctx, SSL_VERIFY_NONE, NULL);
        }

        SSL *ssl = SSL_new(ctx);
        if (!ssl) {
            SSL_CTX_free(ctx);
            free(buf);
            close(fd);
            return mk_io_err_str("SSL_new failed");
        }
        SSL_set_tlsext_host_name(ssl, host);
        if (verify_tls) {
            SSL_set1_host(ssl, host);
        }
        SSL_set_fd(ssl, fd);

        if (SSL_connect(ssl) != 1) {
            unsigned long err = ERR_get_error();
            char ebuf[256];
            ERR_error_string_n(err, ebuf, sizeof(ebuf));
            SSL_free(ssl);
            SSL_CTX_free(ctx);
            free(buf);
            close(fd);
            char msg[320];
            snprintf(msg, sizeof(msg), "SSL_connect failed: %s", ebuf);
            return mk_io_err_str(msg);
        }

        size_t sent = 0;
        while (sent < req_len) {
            int wn = SSL_write(ssl, req_ptr + sent, (int)(req_len - sent));
            if (wn <= 0) {
                SSL_free(ssl);
                SSL_CTX_free(ctx);
                free(buf);
                close(fd);
                return mk_io_err_str("SSL_write failed");
            }
            sent += (size_t)wn;
        }

        for (;;) {
            if (total + 16384 > cap) {
                if (cap * 2 > max_resp) break;
                cap *= 2;
                uint8_t *nb = (uint8_t *)realloc(buf, cap);
                if (!nb) {
                    SSL_free(ssl);
                    SSL_CTX_free(ctx);
                    free(buf);
                    close(fd);
                    return mk_io_err_str("realloc failed");
                }
                buf = nb;
            }
            int rn = SSL_read(ssl, buf + total, 16384);
            if (rn <= 0) break;
            total += (size_t)rn;
        }

        SSL_shutdown(ssl);
        SSL_free(ssl);
        SSL_CTX_free(ctx);
    } else {
        size_t sent = 0;
        while (sent < req_len) {
#ifdef MSG_NOSIGNAL
            ssize_t wn = send(fd, req_ptr + sent, req_len - sent, MSG_NOSIGNAL);
#else
            ssize_t wn = send(fd, req_ptr + sent, req_len - sent, 0);
#endif
            if (wn < 0) {
                if (errno == EINTR) continue;
                free(buf);
                close(fd);
                return mk_errno_err("outbound send");
            }
            sent += (size_t)wn;
        }

        for (;;) {
            if (total + 16384 > cap) {
                if (cap * 2 > max_resp) break;
                cap *= 2;
                uint8_t *nb = (uint8_t *)realloc(buf, cap);
                if (!nb) {
                    free(buf);
                    close(fd);
                    return mk_io_err_str("realloc failed");
                }
                buf = nb;
            }
            ssize_t rn = recv(fd, buf + total, 16384, 0);
            if (rn < 0) {
                if (errno == EINTR) continue;
                break;
            }
            if (rn == 0) break;
            total += (size_t)rn;
        }
    }

    close(fd);
    lean_object *arr = lean_alloc_sarray(1, total, total);
    if (total > 0) {
        memcpy(lean_sarray_cptr(arr), buf, total);
    }
    free(buf);
    return lean_io_result_mk_ok(arr);
}
