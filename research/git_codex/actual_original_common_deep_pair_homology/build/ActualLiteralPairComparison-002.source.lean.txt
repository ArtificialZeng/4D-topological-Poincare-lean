import ReusedStrongSublevelRetraction
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Homotopy

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.ActualOriginalCommonDeepPair

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open NativeComparisonTransport OrderedInteriorSlabs ActualOriginalUpperSelectedRead
open ActualNativeRegularSlabProducts ActualNativeStageInclusionPi1
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c ρ : ℝ}
  {N : Set (CappedCylinder (U : Set P))}

/-- Flatten the actual cut inside the actual upper sublevel, preserving its
underlying original point in both directions. -/
def nestedCutSublevelHomeomorph
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (s : ℝ) (hs : s ≤ c+A.b/4) :
    ({y : upperCarrier F A | g y.val ≤ s} : Set (upperCarrier F A)) ≃ₜ
      SublevelSpace g s where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, x.property.trans hs⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- The genuine nested-subspace restriction of the identity upper pair map is
an integral homology isomorphism. The complete original flow is produced from
the original data; the reused SDR's forward map is literal sublevel inclusion. -/
theorem actualLiteralRestriction_bijective
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀ d : ℝ, IsCompact {x : CappedCylinder (U : Set P) | g x ≤ d})
    (hbottom : ∀ x : P, g (bottom (U : Set P) x) = f₀ x)
    (htop : ∀ x : U, g (top (U : Set P) x) = f₁ x)
    (hreg : lowerBandRegularity F A) (n : ℕ) :
    Bijective (integralSingularHomologyMap n
      (singularPairRestriction (ContinuousMap.id (upperCarrier F A)) (deepToLiteral F A))) := by
  have hab : c-A.b < c-A.b/4 := by linarith [A.positive]
  have hdeepUpper : c-A.b ≤ c+A.b/4 := by linarith [A.positive]
  have hlowerUpper : c-A.b/4 ≤ c+A.b/4 := by linarith [A.positive]
  obtain ⟨S⟩ := exists_strong_sublevel_retraction_of_actual_product hg hab
    (has_actual_native_regular_slab_product U g f₀ f₁ hg hsub hbottom htop
      (c-A.b) (c-A.b/4) hab hreg.1 hreg.2.1 hreg.2.2)
  let eD : deepCut F A ≃ₜ SublevelSpace g (c-A.b) :=
    nestedCutSublevelHomeomorph F A (c-A.b) hdeepUpper
  let eL : literalLowerCut F A ≃ₜ SublevelSpace g (c-A.b/4) :=
    nestedCutSublevelHomeomorph F A (c-A.b/4) hlowerUpper
  let E : deepCut F A ≃ₕ literalLowerCut F A :=
    (eD.toHomotopyEquiv.trans S.toHomotopyEquiv).trans eL.symm.toHomotopyEquiv
  have hforward : E.toFun =
      singularPairRestriction (ContinuousMap.id (upperCarrier F A)) (deepToLiteral F A) := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    apply Subtype.ext
    rfl
  have h := (integralSingularHomologyHomotopyEquiv n E).bijective
  change Bijective (integralSingularHomologyMap n E.toFun) at h
  rw [hforward] at h
  exact h

/-- The actual identity pair map from the deep cut to the literal lower cut
induces a bijection on the genuine integral relative homology in every degree. -/
theorem actualDeepLiteralComparison_bijective
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀ d : ℝ, IsCompact {x : CappedCylinder (U : Set P) | g x ≤ d})
    (hbottom : ∀ x : P, g (bottom (U : Set P) x) = f₀ x)
    (htop : ∀ x : U, g (top (U : Set P) x) = f₁ x)
    (hreg : lowerBandRegularity F A) (n : ℕ) :
    Bijective (deepLiteralComparison n F A) := by
  apply integralRelativeHomologyMap_bijective_of_absolute_and_subspace
    (ContinuousMap.id (upperCarrier F A)) (deepToLiteral F A)
  · intro k
    rw [integralSingularHomologyMap_id]
    exact Function.bijective_id
  · intro k
    exact actualLiteralRestriction_bijective F A hg hsub hbottom htop hreg k

#print axioms nestedCutSublevelHomeomorph
#print axioms actualLiteralRestriction_bijective
#print axioms actualDeepLiteralComparison_bijective

end Poincare4D.ActualOriginalCommonDeepPair
