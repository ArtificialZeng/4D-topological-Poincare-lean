import ActualDeepSuspension

/-! Actual original-F moving upper transport, retaining the ambient endpoint
homeomorphism, its literal sublevel restriction, point values and both original
ends in both directions. No suspension/field/flow certificate is an input. -/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualJointDeepTransport

open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open ActualThreeStratumJointPatch HCAllStrataCriticalValueContract
open ActualJointGlobalRegularFamily ActualUnconditionalSpatialFamilyField
open NativeComparisonTransport NativeJointSuspension

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U : Set P))}

/-- From the original finite three-stratum data, transport the LITERAL initial
normalized sublevel to the original g upper sublevel on the SAME W and SAME A.
The actual ambient map and both restriction value formulas are retained.
Each original endpoint range is preserved separately in both directions.

No S, V, flow, local-field, compact-strip or sigma-compactness certificate is
an input. The actual cutoff is chosen above the explicit original deep cut
so the ambient map and its inverse fix g≤c-b pointwise on the SAME A.
This does not identify the initial set with a union of local cells or assert
any proper product or cancellation. -/
theorem exists_actual_joint_upper_transport_fixing_deep
    (F : JointFamily U g f₀ f₁ u v N)
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c : ℝ) (hc : c ∈ allCriticalValues F) (η : ℝ) (hη : 0 < η)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀ a : ℝ, IsCompact {x : CappedCylinder (U : Set P) | g x ≤ a})
    (hbottom : ∀ x : P, g (bottom (U : Set P) x) = f₀ x)
    (htop : ∀ x : U, g (top (U : Set P) x) = f₁ x) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ η ∧ ∃ A : JointRoundings F c ρ,
      ∃ S : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200),
      ∃ E : CappedCylinder (U : Set P) ≃ₜ CappedCylinder (U : Set P),
        E = S.endpointHomeomorph ∧
        (∀ x, g x ≤ c-A.b → E x=x ∧ E.symm x=x) ∧
        (∀ x, g (E x) ≤ c+A.b/4 ↔ normalizedFamily A (x,0) ≤ 0) ∧
        (∀ x, (E x ∈ range (bottom (U : Set P)) ↔ x ∈ range (bottom (U : Set P))) ∧
          (E x ∈ range (top (U : Set P)) ↔ x ∈ range (top (U : Set P)))) ∧
        (∀ x, (E.symm x ∈ range (bottom (U : Set P)) ↔ x ∈ range (bottom (U : Set P))) ∧
          (E.symm x ∈ range (top (U : Set P)) ↔ x ∈ range (top (U : Set P)))) ∧
        ∃ e : ({x : CappedCylinder (U : Set P) | normalizedFamily A (x,0) ≤ 0} : Set _) ≃ₜ
            ({x : CappedCylinder (U : Set P) | g x ≤ c+A.b/4} : Set _),
          (∀ x, (e x : CappedCylinder (U : Set P)) = E (x : CappedCylinder (U : Set P))) ∧
          (∀ y, (e.symm y : CappedCylinder (U : Set P)) = E.symm (y : CappedCylinder (U : Set P))) ∧
          (∀ x, ((e x : CappedCylinder (U : Set P)) ∈ range (bottom (U : Set P)) ↔
              (x : CappedCylinder (U : Set P)) ∈ range (bottom (U : Set P))) ∧
            ((e x : CappedCylinder (U : Set P)) ∈ range (top (U : Set P)) ↔
              (x : CappedCylinder (U : Set P)) ∈ range (top (U : Set P)))) ∧
          (∀ y, ((e.symm y : CappedCylinder (U : Set P)) ∈ range (bottom (U : Set P)) ↔
              (y : CappedCylinder (U : Set P)) ∈ range (bottom (U : Set P))) ∧
            ((e.symm y : CappedCylinder (U : Set P)) ∈ range (top (U : Set P)) ↔
              (y : CappedCylinder (U : Set P)) ∈ range (top (U : Set P)))) := by
  obtain ⟨ρ,hρ,hρη,A,hH,hone,hK,⟨V⟩⟩ :=
    exists_actual_spatial_family_field F hends c hc η hη hg hsub hbottom htop
  obtain ⟨S,-,hdeep⟩ := exists_actual_deep_suspension A hg hsub hH hK V
  let E := S.endpointHomeomorph
  have hupper (x : CappedCylinder (U : Set P)) :
      normalizedFamily A (x,1) ≤ 0 ↔ g x ≤ c+A.b/4 := by
    rw [hone x]
    constructor <;> intro h <;> linarith
  have hiff (x : CappedCylinder (U : Set P)) :
      g (E x) ≤ c+A.b/4 ↔ normalizedFamily A (x,0) ≤ 0 :=
    (hupper (E x)).symm.trans (S.endpoint_sublevel_iff x)
  let e : ({x : CappedCylinder (U : Set P) | normalizedFamily A (x,0) ≤ 0} : Set _) ≃ₜ
      ({x : CappedCylinder (U : Set P) | g x ≤ c+A.b/4} : Set _) :=
    E.subtype (fun x => (hiff x).symm)
  refine ⟨ρ,hρ,hρη,A,S,E,rfl,hdeep,hiff,S.endpointHomeomorph_ends,
    S.endpointHomeomorph_inverse_ends,e,?_,?_,?_,?_⟩
  · intro x
    rfl
  · intro y
    rfl
  · intro x
    exact S.endpointHomeomorph_ends x.val
  · intro y
    exact S.endpointHomeomorph_inverse_ends y.val

end Poincare4D.ActualJointDeepTransport

#print axioms Poincare4D.ActualJointDeepTransport.exists_actual_joint_upper_transport_fixing_deep
