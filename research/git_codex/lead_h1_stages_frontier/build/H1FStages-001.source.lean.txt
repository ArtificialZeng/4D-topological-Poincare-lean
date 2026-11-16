import H1FTopology
import H1I2Status

/-! H1 side-frontier condition. Connectedness is derived from R; the missing
positive-stage side non-containment is kept explicit. Original theorem INCOMPLETE. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The original bottom is preconnected because it is a continuous retract of W. -/
theorem bottom_preconnected (R : OriginalRealization U) : PreconnectedSpace P := by
  let : ContractibleSpace (W U) := R.contractible
  have hs : Surjective R.bottom_retraction := by
    intro p
    exact ⟨bottom (U : Set P) p, congrArg (fun f : C(P, P) => f p) R.bottom_retracts⟩
  exact preconnectedSpace_iff_univ.mpr
    (hs.range_eq ▸ isPreconnected_range R.bottom_retraction.continuous)

/-- The original top is preconnected by the other continuous retraction. -/
theorem top_preconnected (R : OriginalRealization U) : PreconnectedSpace U := by
  let : ContractibleSpace (W U) := R.contractible
  have hs : Surjective R.top_retraction := by
    intro u
    exact ⟨top (U : Set P) u, congrArg (fun f : C(U, U) => f u) R.top_retracts⟩
  exact preconnectedSpace_iff_univ.mpr
    (hs.range_eq ▸ isPreconnected_range R.top_retraction.continuous)

/-- For either actual side, closedness and side non-containment suffice. -/
theorem componentsMeetFrontier_of_side (R : OriginalRealization U)
    (s : Side) {X : Set (W U)} (hX : IsClosed X)
    (hside_not_contained : ¬ sideSet U s ⊆ X) : ComponentsMeetFrontier U s X := by
  classical
  let : LocallyPathConnectedSpace P := ChartedSpace.locallyPathConnectedSpace Euclidean4 P
  let : LocallyPathConnectedSpace U := ChartedSpace.locallyPathConnectedSpace Euclidean4 U
  let : PreconnectedSpace P := bottom_preconnected R
  let : PreconnectedSpace U := top_preconnected R
  cases s with
  | bottom =>
    have hp : ∃ p : P, bottom (U : Set P) p ∉ X := by
      by_contra hn
      apply hside_not_contained
      rintro _ ⟨p, rfl⟩
      exact Classical.not_not.mp (fun h => hn ⟨p, h⟩)
    exact fun _ hx => _root_.H1F.image_component_meets_frontier
      (bottom (U : Set P)).continuous hX hp hx
  | top =>
    have hp : ∃ u : U, top (U : Set P) u ∉ X := by
      by_contra hn
      apply hside_not_contained
      rintro _ ⟨u, rfl⟩
      exact Classical.not_not.mp (fun h => hn ⟨u, h⟩)
    exact fun _ hx => _root_.H1F.image_component_meets_frontier
      (top (U : Set P)).continuous hX hp hx

/-- The exact remaining side fact, only for the parity-selected positive stages. -/
def SideNonContainment (R : OriginalRealization U) : Prop :=
  ∀ (T : ProtectedTails R) (m : ℕ), 0 < m → ¬ sideSet U (minusSide m) ⊆ T.tail m

/-- Q4 for every positive stage, conditional only on side non-containment. -/
theorem stagesMeetFrontier_of_sides (R : OriginalRealization U)
    (hside_not_contained : SideNonContainment R) : stagesMeetFrontier R := by
  intro T m hm
  exact componentsMeetFrontier_of_side R (minusSide m) (T.closed m)
    (hside_not_contained T m hm)

/-- The input buffer inequalities imply strictly increasing levels. -/
theorem levels_strictMono (R : OriginalRealization U) : StrictMono R.inputs.level := by
  exact strictMono_nat_of_lt_succ (fun n => (R.inputs.lower n).trans (R.inputs.upper n))

/-- A point at or below the band's lower level is excluded from a positive tail. -/
theorem not_mem_tail_of_le_lower (R : OriginalRealization U) (T : ProtectedTails R)
    {m : ℕ} (hm : 0 < m) {w : W U}
    (hw : R.function w ≤ R.inputs.level (T.provenance.lo m)) : w ∉ T.tail m := by
  intro ht
  have hnb : w ∉ band R (T.provenance.lo m) (T.provenance.hi m) :=
    fun hb => not_lt_of_ge hw hb.1
  have ho : w ∈ originalTail R (T.provenance.src m) :=
    ((Set.ext_iff.mp (T.provenance.outside m hm) w).mp ⟨ht, hnb⟩).1
  exact not_le_of_gt (hw.trans_lt (levels_strictMono R (T.provenance.lo_lt m))) ho

/-- A geometric level-based supplier for the remaining side fact. -/
def SideLowPoints (R : OriginalRealization U) : Prop :=
  ∀ (T : ProtectedTails R) (m : ℕ), 0 < m →
    ∃ w ∈ sideSet U (minusSide m), R.function w ≤ R.inputs.level (T.provenance.lo m)

/-- Protected provenance turns a low point on the selected side into properness. -/
theorem sideNonContainment_of_lowPoints (R : OriginalRealization U)
    (hlow : SideLowPoints R) : SideNonContainment R := by
  intro T m hm hsub
  obtain ⟨w, hws, hw⟩ := hlow T m hm
  exact not_mem_tail_of_le_lower R T hm hw (hsub hws)

/-- The level-based version has no additional topological hypotheses. -/
theorem stagesMeetFrontier_of_lowPoints (R : OriginalRealization U)
    (hlow : SideLowPoints R) : stagesMeetFrontier R :=
  stagesMeetFrontier_of_sides R (sideNonContainment_of_lowPoints R hlow)

/-- It suffices to have one point on each side at or below the initial level. -/
theorem stagesMeetFrontier_of_initialLowPoints (R : OriginalRealization U)
    (hlow : ∀ s : Side, ∃ w ∈ sideSet U s, R.function w ≤ R.inputs.level 0) :
    stagesMeetFrontier R := by
  apply stagesMeetFrontier_of_lowPoints R
  intro T m _
  obtain ⟨w, hws, hw⟩ := hlow (minusSide m)
  exact ⟨w, hws, hw.trans ((levels_strictMono R).monotone (Nat.zero_le _))⟩

end Poincare4D.H1.Handle.H1F
