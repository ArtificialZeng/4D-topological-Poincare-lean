import AllPasting
import ActualJointUpperTransport

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualAllStrataPairPasting
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open ActualJointGlobalRegularFamily ActualJointUpperTransport HCAllStrataCriticalValueContract
open NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- Actual whole-cluster upper attachment from the ORIGINAL finite
three-stratum data. Every original closed common-cut cell is included, and
all geometric local pairs, finite pasting, spatial fields, suspension and
endpoint transport are internally produced.

The ambient E preserves each original end; the sublevel comparison e is
explicitly its composition with the actual local-cell pasting. This statement
does not additionally assert lower-cut fixing, an iterated handle
decomposition, handle cancellation or a proper product. -/
theorem exists_actual_all_cell_upper_transport
    (F : JointFamily U g f₀ f₁ u v N)
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c : ℝ) (hc : c∈allCriticalValues F) (η : ℝ) (hη : 0<η)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀a : ℝ, IsCompact {x : CappedCylinder (U:Set P) | g x≤a})
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x)
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x) :
    ∃ρ : ℝ, 0<ρ ∧ ρ≤η ∧ ∃A : JointRoundings F c ρ,
      ∃E : CappedCylinder (U:Set P) ≃ₜ CappedCylinder (U:Set P),
        ∃e : (A.cut.lowerSet∪range A.cut.allCellMap : Set (CappedCylinder (U:Set P))) ≃ₜ
          ({x : CappedCylinder (U:Set P) | g x≤c+A.b/4} : Set _),
          (∀x, (e x : CappedCylinder (U:Set P))=
            E (allStrataPastingHomeomorph A x : CappedCylinder (U:Set P))) ∧
          (∀x, (E x∈range (bottom (U:Set P)) ↔ x∈range (bottom (U:Set P))) ∧
            (E x∈range (top (U:Set P)) ↔ x∈range (top (U:Set P)))) ∧
          (∀x, (E.symm x∈range (bottom (U:Set P)) ↔ x∈range (bottom (U:Set P))) ∧
            (E.symm x∈range (top (U:Set P)) ↔ x∈range (top (U:Set P)))) := by
  obtain ⟨ρ,hρ,hρη,A,E,-,hE,hEi,e0,he0,-,-,-⟩ :=
    exists_actual_joint_upper_transport F hends c hc η hη hg hsub hbottom htop
  let e := (allStrataPastingHomeomorph A).trans e0
  exact ⟨ρ,hρ,hρη,A,E,e,(fun x => he0 (allStrataPastingHomeomorph A x)),hE,hEi⟩

end Poincare4D.ActualAllStrataPairPasting
