import Lake
open Lake DSL

package «lean-gaokao» where
  version := v!"0.1.0"

@[default_target]
lean_lib LeanGaokao where
  roots := #[`LeanGaokao]

@[default_target]
lean_exe audit where
  root := `AuditMain
