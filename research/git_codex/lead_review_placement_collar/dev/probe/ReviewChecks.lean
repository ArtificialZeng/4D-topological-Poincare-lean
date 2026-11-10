import PlacementProjection
import CollarEndpoint

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace PlacementReview
open Poincare4D Poincare4D.ThreadingContract Poincare4D.PlacementContract
open Poincare4D.FiniteBranchingPlumbingTower Poincare4D.GlobalSelfPlumbing
variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 4) N]
  {Q : LevelTree} {F : FramedTower N Q} {G : SixStageGeometry F}

def rootPoint (Q : LevelTree) : CoreCassonTarget.OpenAttachingRegion Q := by
  let r := FiniteKinkPorts.outerRadius (CoreCassonTarget.rootKinks Q)
  have hr : 0 < r := by dsimp [r, FiniteKinkPorts.outerRadius]; positivity
  refine (⟨(r : ℂ), ?_⟩, ⟨0, ?_⟩)
  · rw [mem_sphere_zero_iff_norm]
    change ‖(r : ℂ)‖ = r
    simp [abs_of_pos hr]
  · rw [mem_ball_zero_iff]
    norm_num [normalRadius]

-- The actual frozen frontier equation puts every open attaching point in the
-- ambient frontier, even when the ambient itself has boundary.
theorem root_in_ambient_frontier (P : ControlledSBPlacement G)
    (a : CoreCassonTarget.OpenAttachingRegion Q) :
    F.frame (rootInCollar F a) ∈ frontier (range (F.tower.e ∘ P.intoTower)) := by
  have hc := P.collar_root a (rootInCollar F a) rfl
  have he := P.collar_frame (rootInCollar F a)
  rw [hc] at he
  rw [← he, P.frontier_eq]
  exact Or.inr ⟨P.root.openMap a, rfl⟩

-- This conditional obstruction uses a genuine relative-open attaching collar.
-- It constructs no SixStageGeometry and proves no unconditional counterexample.
theorem no_relative_open_frame (P : ControlledSBPlacement G)
    (a : CoreCassonTarget.OpenAttachingRegion Q)
    (ho : IsOpen (range F.frame)) : False := by
  have hs : range F.frame ⊆ range (F.tower.e ∘ P.intoTower) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨(P.collar x).val, P.collar_frame x⟩
  have hi : F.frame (rootInCollar F a) ∈
      interior (range (F.tower.e ∘ P.intoTower)) := by
    apply interior_mono hs
    rw [IsOpen.interior_eq ho]
    exact mem_range_self _
  have hf := root_in_ambient_frontier P a
  rw [frontier] at hf
  exact hf.2 hi

theorem no_relative_open_frame_unconditional_root (P : ControlledSBPlacement G)
    (ho : IsOpen (range F.frame)) : False :=
  no_relative_open_frame P (rootPoint Q) ho

-- Trivial finite/compact retained-space substitutions are rejected.
theorem finite_retained_rejected (P : ControlledSBPlacement G)
    (e : Stage Q 5 ≃ₜ P.defining.Retained) : False :=
  P.no_finiteStage_retained e

theorem compact_retained_rejected (P : ControlledSBPlacement G)
    [CompactSpace P.defining.Retained] : False :=
  P.retained_not_compact inferInstance

theorem empty_retained_rejected (P : ControlledSBPlacement G)
    [IsEmpty P.defining.Retained] : False :=
  isEmptyElim (P.collar (rootInCollar F (rootPoint Q)))

theorem singleton_K_rejected (P : ControlledSBPlacement G)
    [Subsingleton P.defining.K] : False := by
  let z := P.collar (rootInCollar F (rootPoint Q))
  have hp : P.defining.q P.retainedGeometry.endPoint.val ∈ P.defining.positiveFrontier :=
    ⟨P.retainedGeometry.endPoint.val,Or.inr P.retainedGeometry.endPoint.property,rfl⟩
  have he : P.defining.q P.retainedGeometry.endPoint.val = z.val := Subsingleton.elim _ _
  exact z.property (he ▸ hp)

theorem empty_region_rejected {T : LevelTree} (D : SBDefiningData T)
    (n : ℕ) (v : Vertex T (n+1)) (h : D.region n v = ∅) : False := by
  have hn := D.region_nonempty n v
  rw [h] at hn
  exact not_nonempty_empty hn

-- Type-level failed attempts only; not logical nonimplication theorems.
example (_h : Poincare4D.Consumers.ModelTowerStandard Q 5) : True := by
  fail_if_success
    have _p : Nonempty (ControlledSBPlacement G) := _h
  trivial

-- No strict nesting follows by definitional conversion from mere inclusion.
example {A : Type} [TopologicalSpace A] (s t : Set A) (_h : s ⊆ t) : True := by
  fail_if_success
    have _strict : s ⊆ interior t := _h
  trivial

open Poincare4D.CollarEndpoint
variable {X : Type} [TopologicalSpace X] (P : OpenCassonPlacement F X)

example (e₀ : X ≃ₜ OpenHandle Q) :
    Nonempty (RelativeOpenStandard P) ↔ RelativeCollarNormalization P e₀ :=
  normalization_iff P e₀

example (e₀ : X ≃ₜ OpenHandle Q) {ρ : ℝ} (w : CollarWindow F ρ) :
    Nonempty (RelativeOnWindow P w) ↔ WindowAdmissible P e₀ w :=
  window_normalization_iff P e₀ w

-- Admissibility does not depend on which initial recognition was chosen.
omit [ChartedSpace (EuclideanHalfSpace 4) N] in
theorem admissibility_independent (e₀ e₁ : X ≃ₜ OpenHandle Q) :
    RelativeCollarNormalization P e₀ ↔ RelativeCollarNormalization P e₁ :=
  (normalization_iff P e₀).symm.trans (normalization_iff P e₁)

-- The bounds admit a uniform window whenever the compact radius is admissible.
omit [ChartedSpace (EuclideanHalfSpace 4) N] in
theorem window_nonempty (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < normalRadius) :
    Nonempty (CollarWindow F ρ) := by
  obtain ⟨σ,hσ⟩ := exists_between hρ.2
  exact ⟨⟨F.cut,le_rfl,F.cut_lt,σ,hρ.1.trans hσ.1,hσ.1,hσ.2⟩⟩

example {Y : Type} [MetricSpace Y] (D : CommonQuotientInput P Y) :
    RelativeOpenStandard P := ofCommonQuotient D

example {ρ : ℝ} {w : CollarWindow F ρ} (_s : RelativeOnWindow P w) : True := by
  fail_if_success
    have _full : RelativeOpenStandard P := _s
  trivial

#print axioms root_in_ambient_frontier
#print axioms no_relative_open_frame
#print axioms finite_retained_rejected
#print axioms admissibility_independent
end PlacementReview
