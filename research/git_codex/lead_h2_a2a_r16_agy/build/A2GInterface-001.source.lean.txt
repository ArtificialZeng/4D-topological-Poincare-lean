import A2GRealizationCollar
import H2FStatementsR2
import H2FFrameR2
import H1FAnchoredRealization

/-!
# T2: A2b collar interface, verification, and non-vacuity on the anchored realization

1. `A2bCollarInterface R`: the exact interface that downstream leaf A2b (`SlabPushR2`,
   `A2TargetR2`, `CarvedSlab`, and A3/A4) needs from the fixed width-two collar `BoundaryCollar U`.
2. `A2bFromCollarTarget`: states (without proving A2b) the exact consumer obligation fed by
   `A2bCollarInterface (anchoredOriginalRealization seed)`.
3. `realizationA2bInterface` / `anchoredA2bInterface`: proves `realizationBoundaryCollar`
   provides every field of `A2bCollarInterface`.
4. `exists_anchored_a2a_collar` and `nonvacuous_cappedBoundaryCollar_euclidean4`: non-vacuity
   inhabitants on the actual anchored realization and on concrete Euclidean space.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.A2G
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5 H2F
open NativeComparisonTransport DifferentialGeometry.Topology.Morse
open H1.Handle.H1F (anchoredOriginalRealization exists_anchored_original_countable_morse_decomposition)

section Interface
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance instFactTwo : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩
private local instance instFactThree : Fact ((0 : ℝ) < 3) := ⟨by norm_num⟩

/-- Exact interface that A2b (`SlabPushR2`, `A2TargetR2`, `CarvedSlab`) and A3/A4 require
from the fixed width-two boundary collar on `W U`. -/
structure A2bCollarInterface (R : OriginalRealization U) where
  /-- The exact frozen width-two boundary collar (`H2R5.BoundaryCollar U`). -/
  collar : BoundaryCollar U
  /-- Closed embedding into `W U` (prevents leakage to `frontier U × (0,1)`). -/
  closed_embedding : IsClosedEmbedding collar.map
  /-- Disjoint bottom and top face collars so opposite-end slabs and pushes separate. -/
  disjoint_faces : Disjoint
    (range (fun q : P × Set.Icc (0 : ℝ) 2 => collar.map (Sum.inl q.1, q.2)))
    (range (fun q : U × Set.Icc (0 : ℝ) 2 => collar.map (Sum.inr q.1, q.2)))
  /-- Exact open interior `[0, 2)` covering `bottomFace U ∪ topFace U`. -/
  interior_eq : interior (range collar.map) =
    collar.map '' (univ ×ˢ {a : Set.Icc (0 : ℝ) 2 | (a : ℝ) < 2})
  /-- Exact frontier `{a = 2}` so any collar push fixing `a = 2` glues continuously with
  the identity off `range collar.map` (`SlabPushR2.fixed`). -/
  frontier_eq : frontier (range collar.map) =
    collar.map '' (univ ×ˢ {⟨2, by norm_num⟩})
  /-- Smoothness and tangent injectivity of both face branches in `CappedBoundary.cappedChartedSpace`. -/
  bottom_smooth : ContMDiff nativeModel nativeModel ∞
    (fun q : P × Set.Icc (0 : ℝ) 2 => collar.map (Sum.inl q.1, q.2))
  top_smooth : ContMDiff nativeModel nativeModel ∞
    (fun q : U × Set.Icc (0 : ℝ) 2 => collar.map (Sum.inr q.1, q.2))
  bottom_immersion : ∀ q : P × Set.Icc (0 : ℝ) 2,
    Injective (mfderiv nativeModel nativeModel
      (fun z : P × Set.Icc (0 : ℝ) 2 => collar.map (Sum.inl z.1, z.2)) q)
  top_immersion : ∀ q : U × Set.Icc (0 : ℝ) 2,
    Injective (mfderiv nativeModel nativeModel
      (fun z : U × Set.Icc (0 : ℝ) 2 => collar.map (Sum.inr z.1, z.2)) q)
  /-- Exact affine compatibility with `R.function` and noncriticality on the collar. -/
  bottomWidth : P → ℝ
  topWidth : U → ℝ
  bottomWidth_pos : ∀ p, 0 < bottomWidth p
  topWidth_pos : ∀ u, 0 < topWidth u
  level_bottom : ∀ p (a : Set.Icc (0 : ℝ) 2),
    R.function (collar.map (Sum.inl p, a)) = R.bottom_function p + (a : ℝ) * bottomWidth p
  level_top : ∀ u (a : Set.Icc (0 : ℝ) 2),
    R.function (collar.map (Sum.inr u, a)) = R.top_function u + (a : ℝ) * topWidth u
  noncritical : ∀ z ∈ range collar.map, ¬ IsCriticalPointAt nativeModel R.function z
  /-- Smooth closed extension to width three, placing `{a = 2}` inside a wider smooth collar. -/
  extMap : C((P ⊕ U) × Set.Icc (0 : ℝ) 3, W U)
  ext_closed : IsClosedEmbedding extMap
  ext_agrees : ∀ m (a : Set.Icc (0 : ℝ) 2),
    extMap (m, ⟨a.val, a.property.1, by linarith [a.property.2]⟩) = collar.map (m, a)
  ext_bottom_smooth : ContMDiff nativeModel nativeModel ∞
    (fun q : P × Set.Icc (0 : ℝ) 3 => extMap (Sum.inl q.1, q.2))
  ext_top_smooth : ContMDiff nativeModel nativeModel ∞
    (fun q : U × Set.Icc (0 : ℝ) 3 => extMap (Sum.inr q.1, q.2))

/-- Both physical boundary faces lie in the open interior of the collar. -/
theorem A2bCollarInterface.boundary_subset_interior {R : OriginalRealization U}
    (A : A2bCollarInterface R) :
    bottomFace U ∪ topFace U ⊆ interior (range A.collar.map) := by
  rw [A.interior_eq]
  rintro z (⟨p, rfl⟩ | ⟨u, rfl⟩)
  · refine ⟨(Sum.inl p, ⟨0, by norm_num⟩), ⟨trivial, by norm_num⟩, A.collar.base_bottom p⟩
  · refine ⟨(Sum.inr u, ⟨0, by norm_num⟩), ⟨trivial, by norm_num⟩, A.collar.base_top u⟩

/-- Exact downstream A2b/A2 obligation consuming `A2bCollarInterface` (STATED ONLY, not proved). -/
def A2bFromCollarTarget {seed : OriginalRealization U} {O : AnchoredOutput seed}
    (w : Windows O) (A : A2bCollarInterface (anchoredOriginalRealization seed)) : Prop :=
  ∃ (L : Layout w) (S : SlabLayout L) (E : ∀ i, SlabPushR2 S i),
    S.collar = A.collar ∧ A2TargetR2 L S E

/-- Main T1+T2 constructor: `realizationBoundaryCollar R` satisfies the entire A2b interface. -/
def realizationA2bInterface (R : OriginalRealization U) : A2bCollarInterface R where
  collar := realizationBoundaryCollar R
  closed_embedding := realizationBoundaryCollar_isClosedEmbedding R
  disjoint_faces := realizationBoundaryCollar_disjoint_faces R
  interior_eq := realizationBoundaryCollar_interior R
  frontier_eq := realizationBoundaryCollar_frontier R
  bottom_smooth := realizationBoundaryCollar_bottom_smooth R
  top_smooth := realizationBoundaryCollar_top_smooth R
  bottom_immersion := realizationBoundaryCollar_bottom_immersion R
  top_immersion := realizationBoundaryCollar_top_immersion R
  bottomWidth := realizationBottomWidth R
  topWidth := realizationTopWidth R
  bottomWidth_pos := fun p => (realizationBottomWidth_bounds R p).1
  topWidth_pos := fun u => (realizationTopWidth_bounds R u).1
  level_bottom := realizationBoundaryCollar_level_bottom R
  level_top := realizationBoundaryCollar_level_top R
  noncritical := fun _ hz => realizationBoundaryCollar_noncritical R hz
  extMap := realizationWidthThreeMap R
  ext_closed := realizationWidthThree_isClosedEmbedding R
  ext_agrees := realizationWidthThree_extends R
  ext_bottom_smooth := realizationWidthThree_bottom_smooth R
  ext_top_smooth := realizationWidthThree_top_smooth R

/-- Specialized to the anchored realization fixed at the entry of the H1–H6 chain. -/
def anchoredA2bInterface (seed : OriginalRealization U) :
    A2bCollarInterface (anchoredOriginalRealization seed) :=
  realizationA2bInterface (anchoredOriginalRealization seed)

theorem anchoredA2bInterface_collar_eq (seed : OriginalRealization U) :
    (anchoredA2bInterface seed).collar =
      realizationBoundaryCollar (anchoredOriginalRealization seed) := rfl

end Interface

section NonVacuity

/-- Non-vacuity on the actual anchored realization: every homotopy 4-sphere and puncture
inhabits the smooth manifold, open cap, anchored `OriginalRealization U`, and `A2bCollarInterface`. -/
theorem exists_anchored_a2a_collar
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃ c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
      ∃ hc : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M),
        let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := hc
        ∃ U : Opens ({p}ᶜ : Set M), ∃ R' : OriginalRealization U,
          H1.Handle.H1F.InitialExhaustionMeetsSides R' ∧
          H1.Handle.stagesMeetFrontier R' ∧
          Nonempty (A2bCollarInterface R') ∧
          Nonempty (BoundaryCollar U) := by
  obtain ⟨c, hc, U, R', hinit, hstage⟩ :=
    exists_anchored_original_countable_morse_decomposition h p
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
  let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := hc
  exact ⟨c, hc, U, R', hinit, hstage, ⟨realizationA2bInterface R'⟩,
    ⟨realizationBoundaryCollar R'⟩⟩

/-- Concrete zero-hypothesis inhabitant of `BoundaryCollar` on the standard Euclidean unit cap. -/
def nonvacuous_euclidean4_unitCap_collar :
    BoundaryCollar (⟨Metric.ball (0 : Euclidean4) 1, Metric.isOpen_ball⟩ : Opens Euclidean4) :=
  cappedBoundaryCollar ⟨Metric.ball (0 : Euclidean4) 1, Metric.isOpen_ball⟩

end NonVacuity

end Poincare4D.A2G
