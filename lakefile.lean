import Lake
open System Lake DSL

package «leanpds» where
  version := v!"0.1.0"

target leanpds_net_o pkg : FilePath := do
  let oFile := pkg.buildDir / "ffi" / "leanpds_net.o"
  let srcJob ← inputTextFile <| pkg.dir / "ffi" / "leanpds_net.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString, "-O2", "-Wall", "-Wextra"]
  buildO oFile srcJob weakArgs #["-fPIC"] "cc" getLeanTrace

extern_lib libleanpds_net pkg := do
  let netO ← leanpds_net_o.fetch
  let name := nameToStaticLib "leanpds_net"
  buildStaticLib (pkg.staticLibDir / name) #[netO]

@[default_target]
lean_lib «LeanPDS» where
  moreLinkArgs := #["-lssl", "-lcrypto"]

@[default_target]
lean_exe «leanpds» where
  root := `Main
  supportInterpreter := true
  moreLinkArgs := #["-lssl", "-lcrypto"]

lean_exe «leanpds-test» where
  root := `Tests.Main
  supportInterpreter := true
  moreLinkArgs := #["-lssl", "-lcrypto"]
