import HTCompact

/-! The precise open geometric obligation, isolated at one actual core.
This record is data, not an existence theorem. In particular its inverse and
frontier compatibility are not claimed to follow from a single ambient chart. -/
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

/-- One adapted parametrization in a prescribed neighborhood. Finite-batch
disjointness and membership in the collar region are proved by the consumer. -/
structure HTLocalTube {X : Set (W U)} {N : NeatFrontier U X}
    (S : HandleSiteR2 X N .attach) (V : Set (W U)) where
  tube : MS S.k → W U
  smooth : ContMDiffOn 𝓘(ℝ, MS S.k) nativeModel ∞ tube
    (modelRegion S.placement S.k)
  isOpen_image : IsOpen (tube '' modelOpen S.placement S.k)
  inv : W U → MS S.k
  inv_smooth : ContMDiffOn nativeModel 𝓘(ℝ, MS S.k) ∞ inv
    (tube '' modelOpen S.placement S.k)
  left_inv : ∀ w ∈ modelRegion S.placement S.k, inv (tube w) = w
  core : ∀ x ∈ coreDom S.placement S.k, tube (x, 0) = S.core x
  face : ∀ s, (S.placement = .half s ∨ S.placement = .mixed s) →
    tube '' (modelRegion S.placement S.k ∩ modelFace S.placement S.k) ⊆ sideSet U s
  off_face : tube '' (modelRegion S.placement S.k \ modelFace S.placement S.k) ⊆
    interiorStratum U
  in_V : tube '' modelRegion S.placement S.k ⊆ V
  adapted : ∀ x ∈ attachArc S.placement S.k, ∀ z : Disk (5 - S.k),
    ((x, z) : MS S.k) ∈ modelRegion S.placement S.k → tube (x, z) ∈ frontier X

/-- The inverse already enforces injectivity, so it is not a residual input. -/
theorem HTLocalTube.injOn {X : Set (W U)} {N : NeatFrontier U X}
    {S : HandleSiteR2 X N .attach} {V : Set (W U)} (T : HTLocalTube S V) :
    InjOn T.tube (modelRegion S.placement S.k) := by
  intro w hw w' hw' heq
  calc
    w = T.inv (T.tube w) := (T.left_inv w hw).symm
    _ = T.inv (T.tube w') := congrArg T.inv heq
    _ = w' := T.left_inv w' hw'

theorem HTLocalTube.right_inv {X : Set (W U)} {N : NeatFrontier U X}
    {S : HandleSiteR2 X N .attach} {V : Set (W U)} (T : HTLocalTube S V)
    {y : W U} (hy : y ∈ T.tube '' modelRegion S.placement S.k) :
    T.tube (T.inv y) = y := by
  obtain ⟨w, hw, rfl⟩ := hy
  rw [T.left_inv w hw]

variable (U) in
/-- OPEN single-site geometric supplier. It is allowed to use the given
collars, but must work in every smaller open neighborhood of the actual core.
No claim of existence is part of this definition. -/
def ht_singleSiteTubularTarget : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X) (j : ℕ)
    (S : Fin j → HandleSiteR2 X N .attach) (O : Set (W U))
    (C : CollarData X N S O) (i : Fin j) (V : Set (W U)),
    IsOpen V → (S i).disk ⊆ V → V ⊆ C.G → Nonempty (HTLocalTube (S i) V)

end Poincare4D.H1.Handle
