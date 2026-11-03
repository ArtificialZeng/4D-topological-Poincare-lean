import ActualLiteralPairComparison
import ActualLowerTransportHomeomorph

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap
namespace Poincare4D.ActualOriginalCommonDeepPair
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open NativeComparisonTransport ActualOriginalUpperSelectedRead
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ρ : ℝ} {N : Set (CappedCylinder (U:Set P))}

/-- True geometric inclusion in the transported lower, from SAME-a deep fixing. -/
theorem deepToTransported (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A)
    (hdeep : ∀x : A.cut.lowerSet,g x.val≤c-A.b →
      (a (A.cut.lowerCopy x)).val=x.val) :
    deepCut F A⊆transportedLowerCut F A a := by
  intro y hy
  let x : A.cut.lowerSet := ⟨y.val,by
    change g y.val≤c-A.cut.δ
    rw [A.cut_eq]
    change g y.val≤c-A.b at hy
    linarith [A.positive]⟩
  exact ⟨A.cut.lowerCopy x,⟨x,rfl⟩,Subtype.ext (hdeep x hy)⟩

/-- The ACTUAL transported subspace restriction map is the composition of
the true literal inclusion and the genuine lower transport fixing deep points. -/
theorem actualTransportedRestriction_bijective
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀d : ℝ,IsCompact {x : CappedCylinder (U:Set P) | g x≤d})
    (hbottom : ∀x : P,g (bottom (U:Set P) x)=f₀ x)
    (htop : ∀x : U,g (top (U:Set P) x)=f₁ x)
    (hreg : lowerBandRegularity F A)
    (hdeep : ∀x : A.cut.lowerSet,g x.val≤c-A.b →
      (a (A.cut.lowerCopy x)).val=x.val) (n : ℕ) :
    Bijective (integralSingularHomologyMap n
      (singularPairRestriction (ContinuousMap.id (upperCarrier F A))
        (deepToTransported F A a hdeep))) := by
  let f := singularPairRestriction (ContinuousMap.id (upperCarrier F A)) (deepToLiteral F A)
  let k := singularPairRestriction (ContinuousMap.id (upperCarrier F A))
    (deepToTransported F A a hdeep)
  let E := (actualLowerTransport F A a hg.continuous).toHomotopyEquiv
  have hk : k=E.toFun.comp f := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    apply Subtype.ext
    exact (actualLowerTransport_fixed_deep F A a hg.continuous hdeep x).symm
  have he : Bijective (integralSingularHomologyMap n E.toFun) :=
    (integralSingularHomologyHomotopyEquiv n E).bijective
  change Bijective (integralSingularHomologyMap n k)
  rw [hk,integralSingularHomologyMap_comp]
  exact he.comp (actualLiteralRestriction_bijective F A hg hsub hbottom htop hreg n)

/-- Genuine relative homology of the SAME upper and the actual transported
lower, for the literal identity-ambient pair map in EVERY degree. -/
theorem actualDeepTransportedComparison_bijective
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀d : ℝ,IsCompact {x : CappedCylinder (U:Set P) | g x≤d})
    (hbottom : ∀x : P,g (bottom (U:Set P) x)=f₀ x)
    (htop : ∀x : U,g (top (U:Set P) x)=f₁ x)
    (hreg : lowerBandRegularity F A)
    (hdeep : ∀x : A.cut.lowerSet,g x.val≤c-A.b →
      (a (A.cut.lowerCopy x)).val=x.val) (n : ℕ) :
    Bijective (deepTransportedComparison n F A a (deepToTransported F A a hdeep)) := by
  apply integralRelativeHomologyMap_bijective_of_absolute_and_subspace
    (ContinuousMap.id (upperCarrier F A)) (deepToTransported F A a hdeep)
  · intro k
    rw [integralSingularHomologyMap_id]
    exact Function.bijective_id
  · intro k
    exact actualTransportedRestriction_bijective F A a hg hsub hbottom htop hreg hdeep k

end Poincare4D.ActualOriginalCommonDeepPair
