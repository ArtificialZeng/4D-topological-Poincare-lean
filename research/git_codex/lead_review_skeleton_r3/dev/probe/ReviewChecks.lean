import Section10SkeletonR3
import Section10SupplierImportsR3
import Lean
set_option autoImplicit false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open Poincare4D Poincare4D.OriginalCountableMorseDecomposition
open Poincare4D.Section10Skeleton Poincare4D.Section10SkeletonR3
namespace IndependentR3Review
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

-- The legacy container alone is still mutable; a tied export is the correction.
example {Z : RelTriad U} (Q : Relative23 Z) : Relative23 Z := {Q with boundary := 0}
example {Z : RelTriad U} {Q : Relative23 Z} (C : PresentationExportR3 Q) :
    Q.boundary = reindexedIncidenceR3 C.canonical C.d C.a := C.incidence_eq
example {Z : RelTriad U} {Q : Relative23 Z} (C : PresentationExportR3 Q) :
    C.boundary = reindexedIncidenceR3 C.canonical C.d C.a := rfl
example {Z : RelTriad U} {Q : Relative23 Z} (C : PresentationExportR3 Q) : True := by
  fail_if_success have bad : PresentationExportR3 {Q with boundary := 0} :=
    {C with incidence_eq := C.incidence_eq}
  trivial

example {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
    {B : BlueprintR3 E} (T : RawMiddleR3 B) : True := by
  fail_if_success have bad : RawMiddleR3 B := {T with BhandleTrace := fun _ _ => ∅}
  fail_if_success have bad := T.pass_delta
  trivial
example {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
    (B : BlueprintR3 E) (i : ℕ) (k : Fin (B.raw.Bhandles i).three) : B.BhandleTrace i k ≠ ∅ :=
  Set.nonempty_iff_ne_empty.mp (characteristic_trace_nonemptyR3 B i k)
example {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
    (B : BlueprintR3 E) (i : ℕ) :
    E.raw.tail (B.raw.tailIndex i) = selectedTailR3 E (B.selectedIndex i) :=
  blueprint_selected_tailR3 B i
example {R : OriginalRealization U} (E : Section10SkeletonR2.ImprovedEndsR2 R) (n : ℕ) :
    Section10SkeletonR2.ClosedTailControlR2 R (selectedTailR3 E n) (selectedTailR3 E (n+1)) :=
  selected_closed_controlR3 E n

-- R2's raw identity ambient container remains a legitimate no-op map.
def identityAmbient : Section10SkeletonR2.AmbientIsotopyR2 U where
  map := fun _ => Homeomorph.refl _
  joint := continuous_snd
  inverse_joint := continuous_snd
  initial := fun _ => rfl
  support := ∅
  compact := isCompact_empty
  fixed_outside := fun _ _ _ => rfl
  bottom_fixed := fun _ _ => rfl
  top_fixed := fun _ _ => rfl

-- Semantic obstruction, beyond the syntactic missing-field test.
example {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
    {B : BlueprintR3 E} {T : RawMiddleR3 B} {N : PassNormalizationR3 T}
    {J : RequestFamilyR3 T} {H : ReturnedFamilyR3 J} {M : PrescribedMotionR3 H}
    (I : WhitneyActionR3 N H M) (i : ℕ) (k : Fin (B.raw.Bhandles i).three)
    (j : Fin (B.raw.Bhandles i).two) (x : W U)
    (hd : x ∈ T.Bdescending i k) (ha : x ∈ T.Bascending i j)
    (hid : (I.Bmove i).map 1 x = x) : False :=
  action_moves_intersectionR3 I i k j x hd ha hid

example {R : OriginalRealization U} {S₀ S₁ : Set (W U)}
    {Q : FiniteBranchingPlumbingTower.LevelTree} {J : ThreadingRequestR3 R S₀ S₁ Q}
    (H : ReturnedChartR3 J) (f : C(ThreadingContract.CompactHandle Q J.radius,S₁))
    (hf : IsClosedEmbedding f) : True := by
  fail_if_success have bad : ReturnedChartR3 J :=
    {H with returned := {H.returned with chart := f, embedding := hf}}
  trivial

example (R : OriginalRealization U) : H7TargetR3 R → H8TargetR3 R := H7_to_H8R3 R
example : OwnH7TargetR3 → OwnH8TargetR3 := ownH7_to_ownH8R3
universe u
example : OwnH8TargetR3 → H9TargetR3.{u} := ownH8_to_H9R3
example : OwnH7TargetR3 → H9TargetR3.{u} := ownH7_to_H9R3
example : ControlledPlacementTargetR3 = PlacementContract.controlledSBPlacementTarget := rfl

-- These are frozen supplier definitions/theorems, not geometric producers.
#check ThreadingContract.ChosenHandle
#check ThreadingContract.ReturnedHandle.transport_eq
#check returned_same_trackR3
#check CollarEndpoint.chooseAlignedApproximants
#check CollarEndpoint.ofCommonQuotient
#check CollarEndpoint.normalization_iff
#check ThreadingContract.chosenHandleOfRelative
#print axioms Poincare4D.Section10SkeletonR3.ownH7_to_H9R3
end IndependentR3Review
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for n in #[`Poincare4D.ThreadingContract.ChosenHandle,
      `Poincare4D.ThreadingContract.ReturnedHandle,
      `Poincare4D.CollarEndpoint.ofCommonQuotient,
      `Poincare4D.Section10SkeletonR3.ControlledPlacementTargetR3,
      `Poincare4D.PlacementContract.controlledSBPlacementTarget] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing supplier {n}"
    logInfo m!"REVIEW_SUPPLIER {n} MODULE {env.header.moduleNames[idx.toNat]!}"
  if env.header.moduleNames.contains `ControlledSBPlacementTargetR2 then
    throwError "Unexpected placement R2 import"
  logInfo "PLACEMENT_R2_NOT_IMPORTED"
