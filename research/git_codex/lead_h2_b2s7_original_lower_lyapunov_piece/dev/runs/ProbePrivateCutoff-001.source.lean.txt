import B2SCentralLyapunov
import Lean
open Lean Elab Command in
run_cmd do
  let n := (Lean.Name.num `_private.B2SCommonRegularCutoff 0) ++ `Poincare4D.B2S.exists_commonSpatialCutoff
  let env := (← getEnv).setExporting false
  let some c := env.find? n | throwError "not found: {n}"
  logInfo m!"{n} {c.type}"
