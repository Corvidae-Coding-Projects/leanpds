namespace LeanPDS.Net

@[extern "leanpds_install_signal_handlers"]
opaque installSignalHandlers : IO Unit

@[extern "leanpds_should_stop"]
opaque shouldStop : IO UInt8

@[extern "leanpds_reset_stop_flag"]
opaque resetStopFlag : IO Unit

@[extern "leanpds_tcp_listen"]
opaque tcpListen (host : @& String) (port : UInt16) (backlog : UInt32 := 1024) : IO UInt32

@[extern "leanpds_tcp_accept"]
opaque tcpAccept (listenFd : UInt32) (timeoutMs : UInt32 := 250) : IO (UInt32 × String)

@[extern "leanpds_tcp_poll_read"]
opaque tcpPollRead (fd : UInt32) (timeoutMs : UInt32 := 100) : IO UInt8

@[extern "leanpds_tcp_recv"]
opaque tcpRecv (fd : UInt32) (maxBytes : UInt32 := 65536) (timeoutMs : UInt32 := 5000) : IO (UInt8 × ByteArray)

@[extern "leanpds_tcp_send_all"]
opaque tcpSendAll (fd : UInt32) (data : @& ByteArray) : IO Unit

@[extern "leanpds_tcp_close"]
opaque tcpClose (fd : UInt32) : IO Unit

@[extern "leanpds_now_micros"]
opaque nowMicros : IO UInt64

@[extern "leanpds_file_size"]
opaque fileSizeBytes (path : @& String) : IO (UInt8 × UInt64)

@[extern "leanpds_pread_file"]
opaque preadFileSlice (path : @& String) (offset : UInt64) (length : UInt32) : IO ByteArray

@[extern "leanpds_net_exchange"]
opaque netExchange
    (host : @& String)
    (port : UInt16)
    (useTls : UInt8)
    (verifyTls : UInt8)
    (reqBytes : @& ByteArray)
    (timeoutMs : UInt32 := 15000) : IO ByteArray

end LeanPDS.Net
