import PolarJetCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitBoundaryPolarRoom
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm

/-- Real local inverse through the whole restricted target; no global exp injectivity. -/
lemma polar_partial_room (theta0 : Circle) (beta : ℂ) (a : ℝ) (ha : 0<a)
    (V : Set (ℂ × ℂ)) (hV : IsOpen V) (hV0 : ((theta0 : ℂ),beta)∈V) :
    ∃ P : PartialDiffeomorph sourceModel ICoord Four (ℂ × ℂ) ∞,
      nativeCenter∈P.source ∧ (∀ q,P q=polarParam theta0 beta q) ∧
      (∀ q∈P.source,P q∈V) ∧ (∀ q∈P.source,|q 2|<min (a/2) (1/2)) := by
  let F := polarParam theta0 beta
  let A := polarCLE theta0
  have hf : ContDiffAt ℝ ∞ F nativeCenter := (polar_smooth theta0 beta).contDiffAt
  have hd : HasFDerivAt F (A : Four →L[ℝ] (ℂ × ℂ)) nativeCenter :=
    polar_hasFDerivAt theta0 beta
  have he : {q : Four | ∃ B : Four ≃L[ℝ] (ℂ × ℂ),
      (B : Four →L[ℝ] (ℂ × ℂ))=fderiv ℝ F q}∈𝓝 nativeCenter := by
    have hn := A.nhds
    rw [← hd.fderiv] at hn
    exact (hf.continuousAt_fderiv (by simp)).preimage_mem_nhds hn
  obtain ⟨D,hD,hDo,hD0⟩ := _root_.mem_nhds_iff.mp he
  let C : Set Four := {q | |q 2|<min (a/2) (1/2)}
  have hC : IsOpen C := isOpen_lt (by fun_prop) continuous_const
  have hC0 : nativeCenter∈C := by
    change |(0 : ℝ)|<min (a/2) (1/2)
    rw [abs_zero]
    exact lt_min (half_pos ha) (by norm_num)
  let W := D ∩ (F ⁻¹' V) ∩ C
  have hW : IsOpen W := (hDo.inter (hV.preimage (polar_smooth theta0 beta).continuous)).inter hC
  have hW0 : nativeCenter∈W := ⟨⟨hD0,by
    change polarParam theta0 beta nativeCenter∈V
    rw [polar_center];exact hV0⟩,hC0⟩
  let E := hf.toOpenPartialHomeomorph F hd (by simp)
  let R := E.restr W
  have hR0 : nativeCenter∈R.source := by
    change nativeCenter∈E.source ∩ interior W
    rw [hW.interior_eq]
    exact ⟨hf.mem_toOpenPartialHomeomorph_source hd (by simp),hW0⟩
  have hs : R.source⊆W := fun q hq => interior_subset hq.2
  have hc : ContDiffOn ℝ ∞ (R : Four → ℂ × ℂ) R.source :=
    (polar_smooth theta0 beta).contDiffOn
  have hi : ContDiffOn ℝ ∞ (R.symm : ℂ × ℂ → Four) R.target := by
    intro z hz
    have hw := R.map_target hz
    obtain ⟨B,hB⟩ := hD (hs hw).1.1
    apply (R.contDiffAt_symm (f₀' := B) hz ?_ ?_).contDiffWithinAt
    · change HasFDerivAt F (B : Four →L[ℝ] (ℂ × ℂ)) (R.symm z)
      rw [hB]
      exact ((polar_smooth theta0 beta).differentiable (by simp) _).hasFDerivAt
    · exact (hc _ hw).contDiffAt (R.open_source.mem_nhds hw)
  let P : PartialDiffeomorph sourceModel ICoord Four (ℂ × ℂ) ∞ := {
    toPartialEquiv := R.toPartialEquiv
    open_source := R.open_source
    open_target := R.open_target
    contMDiffOn_toFun := hc.contMDiffOn
    contMDiffOn_invFun := hi.contMDiffOn }
  refine ⟨P,hR0,fun _ => rfl,?_,?_⟩
  · intro q hq
    exact (hs hq).1.2
  · intro q hq
    exact (hs hq).2
end Poincare4D.ActualUnitBoundaryPolarRoom
#print axioms Poincare4D.ActualUnitBoundaryPolarRoom.polar_partial_room
