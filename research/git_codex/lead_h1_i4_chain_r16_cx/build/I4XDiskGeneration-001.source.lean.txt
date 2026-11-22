import I4XStatements

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-- The contribution of absolute 2-cycles after passing to the actual minus pair. -/
def AbsoluteDiskImageLeaf (R : OriginalRealization U) : Prop :=
  ∀ (d m n h : ℕ) (X : Set (W U)) (_ : NeatFrontier U X), TailInput R d m n h X →
    ∀ z, integralAbsoluteToRelative 2 (minusBoundary n X) z ∈
      Submodule.span ℤ (diskClasses n X)

/-- Lifts the kernel in H₁ of the actual full minus boundary by sums of disk classes. -/
def ConnectingDiskImageLeaf (R : OriginalRealization U) : Prop :=
  ∀ (d m n h : ℕ) (X : Set (W U)) (_ : NeatFrontier U X), TailInput R d m n h X →
    ∀ a, integralSingularHomologyMap 1 (singularSubspaceInclusion (minusBoundary n X)) a = 0 →
      ∃ z ∈ Submodule.span ℤ (diskClasses n X),
        integralRelativeConnecting 1 (minusBoundary n X) z = a

theorem diskGeneration_of_pair_images (R : OriginalRealization U)
    (habs : AbsoluteDiskImageLeaf R) (hboundary : ConnectingDiskImageLeaf R) :
    DiskGenerationLeaf R := by
  intro d m n h X N tin
  let A := minusBoundary n X
  let V := Submodule.span ℤ (diskClasses n X)
  let δ := integralRelativeConnecting 1 A
  change V = ⊤
  apply top_unique
  intro x _
  have hx : integralSingularHomologyMap 1 (singularSubspaceInclusion A) (δ x) = 0 :=
    (integralRelative_exact_subspace 1 A (δ x)).mpr ⟨x, rfl⟩
  obtain ⟨w, hw, hwδ⟩ := hboundary d m n h X N tin (δ x) hx
  have heq : δ (x - w) = 0 := by
    rw [map_sub]
    change δ x - integralRelativeConnecting 1 A w = 0
    rw [hwδ, sub_self]
  obtain ⟨c, hc⟩ := (integralRelative_exact_relative 1 A (x - w)).mp heq
  have hdiff : x - w ∈ V := hc ▸ habs d m n h X N tin c
  have hsum : x - w + w ∈ V := V.add_mem hdiff hw
  simpa only [sub_add_cancel] using hsum

omit [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem diskClass_boundary_factors (n : ℕ) (X : Set (W U))
    {z : integralRelativeHomology 2 (minusBoundary n X)}
    (hz : z ∈ diskClasses n X) :
    ∃ (f : C(DiskTwo, X)) (hf : MapsTo f diskTwoBoundary (minusBoundary n X))
      (a : integralSingularHomology 1 diskTwoBoundary),
      integralRelativeConnecting 1 (minusBoundary n X) z =
        integralSingularHomologyMap 1 (singularPairRestriction f hf) a := by
  obtain ⟨f, hf, w, rfl⟩ := hz
  refine ⟨f, hf, integralRelativeConnecting 1 diskTwoBoundary w, ?_⟩
  exact (DFunLike.congr_fun (integralRelativeConnecting_natural 1 f hf) w).symm

end Poincare4D.H1.Handle.I4X
