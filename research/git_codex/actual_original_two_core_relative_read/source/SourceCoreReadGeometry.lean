import TwoCoreRelativeReadTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalTwoCoreRelativeRead
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ActualOriginalTwoHandleCollapse

variable {H X : Type} [TopologicalSpace H] [TopologicalSpace X] [T2Space X]
  [ChartedSpace H X] {I : ModelWithCorners ℝ (MorseModel 5) H} {g : X → ℝ} {c : ℝ}

theorem sourceCoreRead_interior (D : MorseChart 5 2 (by decide) c I g)
    (hg : Continuous g) (u : OpenCore) :
    sourceCoreRead D hg (closedCore u)=(u : OnePoint OpenCore) := by
  change actualCarrierCollapse D hg (handlePoint D (interiorHandle (u,⟨0,by simp⟩)))=_
  exact actualCarrierCollapse_apply D hg _

theorem sourceCoreRead_infty_iff (D : MorseChart 5 2 (by decide) c I g)
    (hg : Continuous g) (u : ClosedCell 2) :
    sourceCoreRead D hg u=OnePoint.infty ↔ u∈sourceBoundary := by
  change actualCarrierCollapse D hg (handlePoint D (u,⟨0,by simp⟩))=OnePoint.infty ↔ _
  rw [actualCarrierCollapse_infty_iff]
  exact closedHandle_lower_iff D (u,⟨0,by simp⟩)

/-- Exact finite chart over the ENTIRE source disk; boundary points have no
finite value. In particular the actual finite origin has exactly one preimage. -/
theorem sourceCoreRead_finite_fibre (D : MorseChart 5 2 (by decide) c I g)
    (hg : Continuous g) (u : OpenCore) :
    sourceCoreRead D hg ⁻¹' {(u : OnePoint OpenCore)}={closedCore u} := by
  ext z
  constructor
  · intro hz
    change sourceCoreRead D hg z=(u : OnePoint OpenCore) at hz
    have hn : ‖z.val‖<1 := by
      have hl : ‖z.val‖≤1 := z.property
      apply lt_of_le_of_ne hl
      intro he
      have hi := (sourceCoreRead_infty_iff D hg z).mpr he
      rw [hz] at hi
      exact OnePoint.coe_ne_infty u hi
    let v : OpenCore := ⟨z.val,by simpa only [Metric.mem_ball,dist_zero_right] using hn⟩
    have hv : closedCore v=z := Subtype.ext rfl
    have hh := sourceCoreRead_interior D hg v
    rw [hv,hz] at hh
    have he : v=u := (OnePoint.coe_injective hh).symm
    change z=closedCore u
    exact hv.symm.trans (congrArg closedCore he)
  · intro hz
    change z=closedCore u at hz
    rw [hz]
    exact sourceCoreRead_interior D hg u

end Poincare4D.ActualOriginalTwoCoreRelativeRead
#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.sourceCoreRead_interior
#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.sourceCoreRead_infty_iff
#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.sourceCoreRead_finite_fibre
