import ActualSpatialFamilyField
import GeneralSuspensionCompleteness

/-! Close the actual suspension producer from ORIGINAL F data. The spatial
field, compact strip, sigma compactness, cutoffs, suspension and complete
solution family are all produced internally, on the SAME actual capped W. -/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualJointSuspensionProducer

open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open ActualThreeStratumJointPatch HCAllStrataCriticalValueContract
open ActualJointGlobalRegularFamily ActualGlobalSpatialFamilyField
open ActualUnconditionalSpatialFamilyField NativeComparisonTransport NativeJointSuspension
open NativeSuspensionFlow

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U : Set P))}

/-- The actual original finite three-stratum data produce a smooth normalized
family, its terminal formula and compact joint strip, a genuine compact native
suspension, and a REAL complete solution family on original W×R.

No spatial field, compact-strip certificate, sigma-compactness instance,
chosen roundings, local fields, suspension or flow is an external hypothesis.
The original P smooth structure remains explicit. This does not assert the
original upper-sublevel comparison, relative deep-fixing or a proper product. -/
theorem exists_actual_joint_suspension
    (F : JointFamily U g f₀ f₁ u v N)
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c : ℝ) (hc : c ∈ allCriticalValues F) (η : ℝ) (hη : 0 < η)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀ a : ℝ, IsCompact {x : CappedCylinder (U : Set P) | g x ≤ a})
    (hbottom : ∀ x : P, g (bottom (U : Set P) x) = f₀ x)
    (htop : ∀ x : U, g (top (U : Set P) x) = f₁ x) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ η ∧ ∃ A : JointRoundings F c ρ,
      ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ (normalizedFamily A) ∧
      (∀ x, normalizedFamily A (x,1) = g x-c-A.b/4) ∧
      IsCompact {z : CappedCylinder (U : Set P) × ℝ |
        |normalizedFamily A z| ≤ 2*(A.b/200) ∧ z.2 ∈ Icc (0:ℝ) 1} ∧
      ∃ S : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200),
        HasProductCompleteSolutionFamily U S.Z := by
  obtain ⟨ρ,hρ,hρη,A,hH,hone,hK,⟨V⟩⟩ :=
    exists_actual_spatial_family_field F hends c hc η hη hg hsub hbottom htop
  let : SigmaCompactSpace (CappedCylinder (U : Set P)) :=
    sigmaCompactSpace_of_compact_sublevels hsub
  have hε : 0 < A.b/200 := div_pos A.positive (by norm_num)
  obtain ⟨S⟩ := exists_general_comparison_suspension U (normalizedFamily A) hH
    (A.b/200) hε hK V
  exact ⟨ρ,hρ,hρη,A,hH,hone,hK,S,S.hasProductCompleteSolutionFamily⟩

end Poincare4D.ActualJointSuspensionProducer

#print axioms Poincare4D.ActualJointSuspensionProducer.exists_actual_joint_suspension
