import A9XInteriorBalls5

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff
namespace Poincare4D.A9X

section LinearCharts

variable {M E V : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def postLinearChart (e : OpenPartialHomeomorph M E) (L : E ≃L[ℝ] V) :
    OpenPartialHomeomorph M V := e.trans L.toHomeomorph.toOpenPartialHomeomorph

@[simp] theorem postLinearChart_apply (e : OpenPartialHomeomorph M E) (L : E ≃L[ℝ] V) (z : M) :
    postLinearChart e L z = L (e z) := rfl

@[simp] theorem postLinearChart_symm_apply (e : OpenPartialHomeomorph M E) (L : E ≃L[ℝ] V) (v : V) :
    (postLinearChart e L).symm v = e.symm (L.symm v) := rfl

@[simp] theorem postLinearChart_source (e : OpenPartialHomeomorph M E) (L : E ≃L[ℝ] V) :
    (postLinearChart e L).source = e.source := by
  simp [postLinearChart,OpenPartialHomeomorph.trans_source]

@[simp] theorem postLinearChart_target (e : OpenPartialHomeomorph M E) (L : E ≃L[ℝ] V) :
    (postLinearChart e L).target = L.symm ⁻¹' e.target := by
  simp [postLinearChart,OpenPartialHomeomorph.trans_target]

theorem postLinearChart_transition_apply (X Y : OpenPartialHomeomorph M E)
    (A B : E ≃L[ℝ] V) (v : V) :
    (postLinearChart Y B ∘ (postLinearChart X A).symm) v =
      B ((Y ∘ X.symm) (A.symm v)) := rfl

theorem postLinearChart_smooth (X Y : OpenPartialHomeomorph M E) (A B : E ≃L[ℝ] V)
    (h : ContDiffOn ℝ ∞ (Y ∘ X.symm) (X.target ∩ X.symm ⁻¹' Y.source)) :
    ContDiffOn ℝ ∞ (postLinearChart Y B ∘ (postLinearChart X A).symm)
      ((postLinearChart X A).target ∩ (postLinearChart X A).symm ⁻¹' (postLinearChart Y B).source) := by
  let U := X.target ∩ X.symm ⁻¹' Y.source
  have hm : MapsTo A.symm ((postLinearChart X A).target ∩
      (postLinearChart X A).symm ⁻¹' (postLinearChart Y B).source) U := by
    intro v hv
    simp only [postLinearChart_target,postLinearChart_source,mem_inter_iff,mem_preimage,
      postLinearChart_symm_apply] at hv
    exact hv
  have hB : ContDiff ℝ ∞ (B : E → V) := B.toContinuousLinearMap.contDiff
  have hA : ContDiff ℝ ∞ (A.symm : V → E) := A.symm.toContinuousLinearMap.contDiff
  exact hB.comp_contDiffOn (h.comp hA.contDiffOn hm)

theorem postLinearChart_transition_deriv (X Y : OpenPartialHomeomorph M E) (A B : E ≃L[ℝ] V)
    (z : M) (h : DifferentiableAt ℝ (Y ∘ X.symm) (X z)) :
    fderiv ℝ (postLinearChart Y B ∘ (postLinearChart X A).symm) (postLinearChart X A z) =
      B.toContinuousLinearMap.comp ((fderiv ℝ (Y ∘ X.symm) (X z)).comp A.symm.toContinuousLinearMap) := by
  let F := Y ∘ X.symm
  let u := A (X z)
  have hd : HasFDerivAt F (fderiv ℝ F (X z)) (A.symm u) := by
    rw [show A.symm u = X z from A.symm_apply_apply _]
    exact h.hasFDerivAt
  have hd' : HasFDerivAt (F ∘ A.symm)
      ((fderiv ℝ F (X z)).comp A.symm.toContinuousLinearMap) u :=
    hd.comp u A.symm.toContinuousLinearMap.hasFDerivAt
  exact (B.toContinuousLinearMap.hasFDerivAt.comp u hd').fderiv

theorem postLinearChart_overlap_differentiable (X Y : OpenPartialHomeomorph M E)
    (h : ContDiffOn ℝ ∞ (Y ∘ X.symm) (X.target ∩ X.symm ⁻¹' Y.source))
    (z : M) (hx : z ∈ X.source) (hy : z ∈ Y.source) :
    DifferentiableAt ℝ (Y ∘ X.symm) (X z) := by
  have ho : IsOpen (X.target ∩ X.symm ⁻¹' Y.source) :=
    X.symm.isOpen_inter_preimage Y.open_source
  have he : X z ∈ X.target ∩ X.symm ⁻¹' Y.source := by
    refine ⟨X.map_source hx,?_⟩
    change X.symm (X z) ∈ Y.source
    rwa [X.left_inv hx]
  exact (h.contDiffAt (ho.mem_nhds he)).differentiableAt (by simp)

end LinearCharts

end Poincare4D.A9X
