import H1HandleTargetR21

/-! Frozen analytic interfaces for HA0c. Definitions only; no supplier is asserted. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Quantitative local sign control, required only in a small neighbourhood of the core. -/
structure HNFSignControl {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
    {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}
    {C : CollarData X N S O} (T : TubeData X N S O C) (i : Fin j) where
  a : ℝ
  b : ℝ
  a_pos : 0 < a
  a_lt_one : a < 1
  b_pos : 0 < b
  sign : ∀ w ∈ modelRegion (S i).placement (S i).k,
    ‖w.1‖ < 1 + a → ‖w.2‖ < b →
    (N.c ≤ N.ρ (T.tube i w) ↔ 1 ≤ ‖w.1‖ ^ 2)

/-- A compressed model embedding. The inverse is smooth on the whole closed image,
so immersion at the outer radius-40 boundary is retained. -/
structure HNFCoordinates (p : Placement) (k : ℕ) (a b : ℝ) where
  map : MS k → MS k
  inv : MS k → MS k
  smooth : ContMDiffOn 𝓘(ℝ, MS k) 𝓘(ℝ, MS k) ∞ map (modelRegion p k)
  inv_smooth : ContMDiffOn 𝓘(ℝ, MS k) 𝓘(ℝ, MS k) ∞ inv (map '' modelRegion p k)
  left_inv : ∀ w ∈ modelRegion p k, inv (map w) = w
  to_open : MapsTo map (modelRegion p k) (modelOpen p k)
  open_image : ∃ V : Set (MS k), IsOpen V ∧ map '' modelOpen p k = V ∩ modelOpen p k
  core : ∀ x ∈ coreDom p k, map (x, 0) = (x, 0)
  face : ∀ w ∈ modelRegion p k, (map w ∈ modelFace p k ↔ w ∈ modelFace p k)
  small_fst : ∀ w ∈ modelRegion p k, ‖(map w).1‖ < 1 + a
  small_snd : ∀ w ∈ modelRegion p k, ‖(map w).2‖ < b
  sign : ∀ w ∈ modelRegion p k, (1 ≤ ‖(map w).1‖ ^ 2 ↔ 0 ≤ mu0 w)

variable (U) in
/-- Unproved uniform sign-control supplier; derived from site transversality and adaptation. -/
def hnf_signControlTarget : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X) (j : ℕ)
    (S : Fin j → HandleSiteR2 X N .attach) (O : Set (W U))
    (C : CollarData X N S O) (T : TubeData X N S O C) (i : Fin j),
    Nonempty (HNFSignControl T i)

/-- Unproved Euclidean radial-compression supplier, uniform over the three placements. -/
def hnf_coordinatesTarget : Prop :=
  ∀ (p : Placement) (k : ℕ), 1 ≤ k → k ≤ 2 →
    ∀ a b : ℝ, 0 < a → a < 1 → 0 < b → Nonempty (HNFCoordinates p k a b)

/-- Elementary domain regularity needed for the derivative left-inverse argument. -/
def hnf_domainTarget : Prop :=
  ∀ (p : Placement) (k : ℕ), 1 ≤ k → k ≤ 2 →
    UniqueMDiffOn 𝓘(ℝ, MS k) (modelRegion p k)

end Poincare4D.H1.Handle
