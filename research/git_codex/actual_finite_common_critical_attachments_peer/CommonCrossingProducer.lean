import CommonRealizedStage

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.FiniteCommonCriticalAttachments
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open DifferentialGeometry.Topology.Morse
open HCAllStrataCriticalValueContract ControlledAllStrataAttachment NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}

/-- Actual single-value output data for finite recursion. The constructor below
produces every field from the original F; it is not a new mathematical axiom
or a desired crossing premise of the final original-data theorem. -/
structure CommonCrossing (F : JointFamily U g f₀ f₁ u v N) (c η : ℝ) where
  ρ : ℝ
  positive : 0<ρ
  small : ρ≤η
  scales : JointRoundings F c ρ
  homeo : scales.cut.adjunction≃ₜSublevelSpace g (c+scales.b/4)
  deep : ∀x : scales.cut.lowerSet, g x.val≤c-scales.b → (homeo (scales.cut.lowerCopy x)).val=x.val
  ends : ∀z, ((homeo z).val∈range (bottom (U:Set P)) ↔
      (∃x : scales.cut.lowerSet, x.val∈range (bottom (U:Set P)) ∧ z=scales.cut.lowerCopy x) ∨
      (∃q : scales.cut.cells, scales.cut.allCellMap q∈range (bottom (U:Set P)) ∧ z=scales.cut.cellCopy q)) ∧
    ((homeo z).val∈range (top (U:Set P)) ↔
      (∃x : scales.cut.lowerSet, x.val∈range (top (U:Set P)) ∧ z=scales.cut.lowerCopy x) ∨
      (∃q : scales.cut.cells, scales.cut.allCellMap q∈range (top (U:Set P)) ∧ z=scales.cut.cellCopy q))

namespace CommonCrossing
variable {F : JointFamily U g f₀ f₁ u v N} {c η : ℝ}

def lowerCut (C : CommonCrossing F c η) : ℝ := c-C.scales.b/4
def upperCut (C : CommonCrossing F c η) : ℝ := c+C.scales.b/4

theorem width_le (C : CommonCrossing F c η) : C.scales.b≤η := C.scales.small.trans C.small
end CommonCrossing

variable [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.isManifold_capped

/-- Reuse the actual original-data one-value producer. No local pair, flow,
relative identity or original end preservation is supplied by the caller. -/
theorem exists_common_crossing
    (F : JointFamily U g f₀ f₁ u v N)
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c : ℝ) (hc : c∈allCriticalValues F) (η : ℝ) (hη : 0<η)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀a : ℝ, IsCompact {x : CappedCylinder (U:Set P) | g x≤a})
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x)
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x) :
    Nonempty (CommonCrossing F c η) := by
  obtain ⟨ρ,hρ,hρη,A,-,-,-,-,-,-,-,-,J,-,-,hdeep,-,htrace⟩ :=
    exists_actual_relative_all_cell_attachment F hends c hc η hη hg hsub hbottom htop
  exact ⟨⟨ρ,hρ,hρη,A,J,hdeep,htrace⟩⟩
end Poincare4D.FiniteCommonCriticalAttachments
