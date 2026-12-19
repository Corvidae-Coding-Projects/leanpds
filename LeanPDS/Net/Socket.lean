namespace LeanPDS.Net

@[extern "leanpds_tcp_listen"]
opaque tcpListen (host : @& String) (port : UInt16) (backlog : UInt32 := 128) : IO UInt32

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

@[extern "leanpds_net_exchange"]
opaque netExchange
    (host : @& String)
    (port : UInt16)
    (useTls : UInt8)
    (verifyTls : UInt8)
    (reqBytes : @& ByteArray)
    (timeoutMs : UInt32 := 15000) : IO ByteArray

end LeanPDS.Net
