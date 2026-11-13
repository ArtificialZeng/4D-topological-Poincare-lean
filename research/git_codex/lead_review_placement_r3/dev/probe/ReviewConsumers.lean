import PlacementSanityR3
import CollarEndpoint
import Lean
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace PlacementR3ReviewConsumers
open Poincare4D FiniteBranchingPlumbingTower ThreadingContract GlobalSelfPlumbing
open PlacementContractR3
variable {Q : LevelTree} {G : GeometricTower Q 5} {N : Type} [TopologicalSpace N]
  {F : FramedTower N Q} {C : AdmissibleCollar Q F.cut}

def projected (S : ControlledSBPlacement G C) (B : RawStageComparison Q)
    (hf : FrameAgreement F B C) : OpenCassonPlacement F S.source.defining.Retained :=
  S.toPlacement B hf

theorem same_collar (S : ControlledSBPlacement G C) (B : RawStageComparison Q)
    (hf : FrameAgreement F B C) : (projected S B hf).collar = S.lift.collar := rfl
 theorem same_map (S : ControlledSBPlacement G C) (B : RawStageComparison Q)
    (hf : FrameAgreement F B C) (x : S.source.defining.Retained) :
    (projected S B hf).intoTower x = B.e (S.source.intoTower x.val) := rfl
 theorem root_map (S : ControlledSBPlacement G C) (B : RawStageComparison Q)
    (hf : FrameAgreement F B C) (a : CoreCassonTarget.OpenAttachingRegion Q) :
    (projected S B hf).intoTower ((projected S B hf).attaching a) = rootOpenIn Q a :=
  S.projection_root B hf a

-- No RawCassonComparison is needed for either of our retained-X consumers.
def relative_from_common (S : ControlledSBPlacement G C) (B : RawStageComparison Q)
    (hf : FrameAgreement F B C) {Y : Type} [MetricSpace Y]
    (D : CollarEndpoint.CommonQuotientInput (projected S B hf) Y) :
    RelativeOpenStandard (projected S B hf) := CollarEndpoint.ofCommonQuotient D

def normalize (S : ControlledSBPlacement G C) (B : RawStageComparison Q)
    (hf : FrameAgreement F B C) (e₀ : S.source.defining.Retained ≃ₜ OpenHandle Q)
    (A : OpenHandle Q ≃ₜ OpenHandle Q)
    (hA : CollarEndpoint.FullTransitionEquation (projected S B hf) e₀ A) :
    RelativeOpenStandard (projected S B hf) :=
  CollarEndpoint.normalizeByExtension (projected S B hf) e₀ A hA

def chosen [T2Space N] (S : ControlledSBPlacement G C) (B : RawStageComparison Q)
    (hf : FrameAgreement F B C) (s : RelativeOpenStandard (projected S B hf))
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < normalRadius) : ChosenHandle F ρ hρ :=
  chosenHandleOfRelative (projected S B hf) s ρ hρ

-- The bridge declarations really distinguish finite corrected/raw and infinite retained/raw.
example (B : RawStageComparison Q) :
    PlacementContractR3.Stage Q 5 ≃ₜ FiniteBranchingPlumbingTower.Stage Q 5 := B.e
example {T : LevelTree} {D : SBDefiningData T} (B : RawCassonComparison D) :
    CoreCassonTarget.CandidateCassonSpace T ≃ₜ D.Retained := B.e
end PlacementR3ReviewConsumers

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut pending : Array Name := #[`PlacementR3ReviewConsumers.projected, `PlacementR3ReviewConsumers.same_collar, `PlacementR3ReviewConsumers.same_map, `PlacementR3ReviewConsumers.root_map, `PlacementR3ReviewConsumers.relative_from_common, `PlacementR3ReviewConsumers.normalize, `PlacementR3ReviewConsumers.chosen]
  let modules : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let ns := env.header.moduleData[i]!.constNames
        if ns.isEmpty then throwError "Empty gate module {m}"
        pending := pending ++ ns
    unless found do throwError "Missing gate module {m}"
  if pending.isEmpty then throwError "Vacuous closure gate"
  let rootCount := pending.size
  let initialRoots := pending
  let mut seen : Std.HashSet Name := {}
  let mut ax : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "UNKNOWN_CONSTANT_IN_CLOSURE {n}"
      if ci.isUnsafe || ci.isPartial then
        throwError "Unsafe/partial closure constant {n}"
      if initialRoots.contains n && (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Root has implementedBy {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Nonstandard closure axiom {n}"
        ax := ax.insert n
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v =>
        for r in v.rules do pending := pending ++ r.rhs.getUsedConstants
      | _ => pure ()
  liftIO <| IO.println s!"REVIEW_CLOSURE_UNKNOWN_CHECK_PASS roots={rootCount} constants={seen.size} axioms={ax.size}"
