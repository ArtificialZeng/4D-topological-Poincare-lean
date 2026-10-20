import CalibratedTubeFootDisk
import ActualFilledRegularTailIdentity
import RetainedClosedComponents

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.ActualRetainedFootDisks
open ManifoldArcRealization RegularEmbeddedArcTube

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

/-- Retention of a level disk is obtained from its actual connected image
and its retained anchor, rather than from the level equality alone. -/
theorem calibrated_disk_mem_retained
    {D : Set M} {p q : M} {T : RegularArcTube D p q} {f : M → ℝ}
    {a t₀ : ℝ} {V : Set M} (B : CalibratedFootDisk T f a t₀ V)
    {X : Type} [TopologicalSpace X] (e : C(M, X)) (g : X → ℝ)
    (hheight : ∀ x : M, g (e x) = f x)
    (hanchor : e (T.center t₀) ∈ RetainedClosedComponents.retained {x : X | a ≤ g x}) :
    ∀ v : NormalFootBall B.radius,
      e (B.map v) ∈ RetainedClosedComponents.retained {x : X | a ≤ g x} := by
  letI : PreconnectedSpace (NormalFootBall B.radius) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : Fin 3 → ℝ) B.radius).isPreconnected
  have hc : Continuous (e ∘ B.map) := e.continuous.comp B.embedding.continuous
  have hpc : IsPreconnected ((e ∘ B.map) '' (univ : Set (NormalFootBall B.radius))) :=
    isPreconnected_univ.image _ hc.continuousOn
  have hmem : e (T.center t₀) ∈ (e ∘ B.map) '' (univ : Set (NormalFootBall B.radius)) := by
    refine ⟨B.zero, mem_univ _, ?_⟩
    change e (B.map B.zero) = e (T.center t₀)
    rw [B.map_zero]
  have hraw : (e ∘ B.map) '' (univ : Set (NormalFootBall B.radius)) ⊆
      {x : X | a ≤ g x} := by
    rintro _ ⟨v, _, rfl⟩
    change a ≤ g (e (B.map v))
    exact (hheight _).trans (B.level v) |>.ge
  have hcc := hpc.subset_connectedComponentIn hmem hraw
  intro v
  exact RetainedClosedComponents.component_subset_retained hanchor
    (hcc ⟨v, mem_univ _, rfl⟩)

open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ActualFilledRegularTailIdentity
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- SAME original bottom foot: retain the SAME tube chart and normal labels,
shrink internally into any given open neighborhood, and prove that EVERY
actual bottom image of the closed level disk lies in the retained frontier. -/
theorem exists_original_bottom_retained_foot_disk
    (R : OriginalRealization U) (m : ℕ) {D : Set P} {p q : P}
    (T : RegularArcTube D p q) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hlevel : R.bottom_function (T.center t₀) = R.inputs.level m)
    (hanchor : bottom (U : Set P) (T.center t₀) ∈ retainedSet R m)
    (htrans : deriv (fun t => R.bottom_function (T.center t)) t₀ ≠ 0)
    {V : Set P} (hV : IsOpen V) (hfoot : T.center t₀ ∈ V) :
    ∃ B : CalibratedFootDisk T R.bottom_function (R.inputs.level m) t₀ V,
      ∀ v : NormalFootBall B.radius,
        bottom (U : Set P) (B.map v) ∈ frontier (retainedSet R m) := by
  obtain ⟨B⟩ := exists_calibrated_foot_disk T R.data.bottom_smooth
    (R.inputs.level m) t₀ ht₀ hlevel htrans hV hfoot
  have hret := calibrated_disk_mem_retained B (bottom (U : Set P)) R.function
    R.bottom_baseline hanchor
  refine ⟨B, ?_⟩
  intro v
  rw [original_retained_frontier_eq_level_inter R m]
  exact ⟨hret v, (R.bottom_baseline _).trans (B.level v)⟩

/-- The literal SAME-R top-end result. The top baseline, rather than any
inward-normal sign convention, identifies the original ambient level. -/
theorem exists_original_top_retained_foot_disk
    (R : OriginalRealization U) (m : ℕ) {D : Set U} {p q : U}
    (T : RegularArcTube D p q) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hlevel : R.top_function (T.center t₀) = R.inputs.level m)
    (hanchor : top (U : Set P) (T.center t₀) ∈ retainedSet R m)
    (htrans : deriv (fun t => R.top_function (T.center t)) t₀ ≠ 0)
    {V : Set U} (hV : IsOpen V) (hfoot : T.center t₀ ∈ V) :
    ∃ B : CalibratedFootDisk T R.top_function (R.inputs.level m) t₀ V,
      ∀ v : NormalFootBall B.radius,
        top (U : Set P) (B.map v) ∈ frontier (retainedSet R m) := by
  obtain ⟨B⟩ := exists_calibrated_foot_disk T R.data.top_smooth
    (R.inputs.level m) t₀ ht₀ hlevel htrans hV hfoot
  have hret := calibrated_disk_mem_retained B (top (U : Set P)) R.function
    R.top_baseline hanchor
  refine ⟨B, ?_⟩
  intro v
  rw [original_retained_frontier_eq_level_inter R m]
  exact ⟨hret v, (R.top_baseline _).trans (B.level v)⟩

end Poincare4D.ActualRetainedFootDisks
