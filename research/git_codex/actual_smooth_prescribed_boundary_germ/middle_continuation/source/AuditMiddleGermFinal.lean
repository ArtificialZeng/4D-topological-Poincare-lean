import AnchorSupportGerms
import ActualCornerSmooth
import OriginalCornerFields
import SmoothPrescribedGermTarget
import ActualCoefficientMargin
import CornerAnchorCoefficients
import MovingCornerCoefficients
import LiteralAnchorValues
import ActualContinuousExtension
import ActualMiddleSmooth
import CornerPullbackGerms
import ActualAllAnchorGerm
import CurveNativeCoefficients
import NativeCoefficientReconstruction
import MiddleGermNextTarget
import ActualMiddleCoefficients
import ActualSmoothBoundaryGerm
import ExactMiddleGermConsumers
import ActualMiddleScalarStrips
import OpenCornerCoefficientRooms
import SeparatedAnchorGlue
import ActualRelativeCoefficient
import AuditAnchorGermCP3
import AuditGermCP1a
import AuditGermCP1b
import AuditGermCP3
import AuditMiddleCurveCP2
import AuditMiddleNativeCP1
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`AnchorSupportGerms, `ActualCornerSmooth, `OriginalCornerFields, `SmoothPrescribedGermTarget, `ActualCoefficientMargin, `CornerAnchorCoefficients, `MovingCornerCoefficients, `LiteralAnchorValues, `ActualContinuousExtension, `ActualMiddleSmooth, `CornerPullbackGerms, `ActualAllAnchorGerm, `CurveNativeCoefficients, `NativeCoefficientReconstruction, `MiddleGermNextTarget, `ActualMiddleCoefficients, `ActualSmoothBoundaryGerm, `ExactMiddleGermConsumers, `ActualMiddleScalarStrips, `OpenCornerCoefficientRooms, `SeparatedAnchorGlue, `ActualRelativeCoefficient]
  let gates : Array Name := #[`AuditAnchorGermCP3, `AuditGermCP1a, `AuditGermCP1b, `AuditGermCP3, `AuditMiddleCurveCP2, `AuditMiddleNativeCP1]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => env.mainModule
    if owned.contains m || gates.contains m || m == env.mainModule then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do
        throwError "Nonstandard transitive axioms {n}: {axs}"
      if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unsafe/partial/implementedBy {n}"
      if ci.isAxiom then throwError "Owned axiom {n}"
      count := count + 1
      counts := counts.insert m (counts.getD m 0 + 1)
      liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for m in owned do
    let k := counts.getD m 0
    if k == 0 then throwError "No owned declarations {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{k}"
  for m in gates do
    let k := counts.getD m 0
    if k != 0 then throwError "Gate introduced declarations {m}"
    liftIO <| IO.println s!"GATE_IMPORTED\t{m}\t{k}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"GATE_CURRENT\t{env.mainModule}\t{counts.getD env.mainModule 0}"
  liftIO <| IO.println s!"STD3\t{allowed}"
