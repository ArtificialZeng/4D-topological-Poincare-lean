import Section10SkeletonR3
/-! Successful guards for the EXPECTED negative witnesses. Original theorem INCOMPLETE. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open Poincare4D Poincare4D.OriginalCountableMorseDecomposition
open Poincare4D.Section10Skeleton Poincare4D.Section10SkeletonR3
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

example {Z : RelTriad U} {Q : Relative23 Z} (C : PresentationExportR3 Q) : True := by
  fail_if_success have bad : PresentationExportR3 {Q with boundary := 0} :=
    {C with incidence_eq := C.incidence_eq}
  trivial
example {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
    {B : BlueprintR3 E} (T : RawMiddleR3 B) : True := by
  fail_if_success have bad : RawMiddleR3 B := {T with BhandleTrace := fun _ _ => ∅}
  fail_if_success have bad := T.pass_delta
  fail_if_success have bad := T.passBasis
  trivial
example {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
    (B : BlueprintR3 E) (j : ℕ → ℕ) (hj : StrictMono j) : True := by
  fail_if_success have bad : BlueprintR3 E :=
    {B with selectedIndex := j, selected_strict := hj, index_eq := B.index_eq}
  trivial
example {R : OriginalRealization U} {S₀ S₁ : Set (W U)}
    {Q : FiniteBranchingPlumbingTower.LevelTree} {J : ThreadingRequestR3 R S₀ S₁ Q}
    (H : ReturnedChartR3 J) (f : C(ThreadingContract.CompactHandle Q J.radius,S₁))
    (hf : IsClosedEmbedding f) : True := by
  fail_if_success have bad : ReturnedChartR3 J :=
    {H with returned := {H.returned with chart := f, embedding := hf}}
  trivial
-- A raw R3 B handle cannot be empty when its actual handle label is supplied.
example {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
    (B : BlueprintR3 E) (i : ℕ) (k : Fin (B.raw.Bhandles i).three) :
    B.BhandleTrace i k ≠ ∅ := Set.nonempty_iff_ne_empty.mp (characteristic_trace_nonemptyR3 B i k)
