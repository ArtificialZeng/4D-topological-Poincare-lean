import DoublePointTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualDoublePointNormalForm
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion

/-- Upgrade the genuine normed inverse theorem on an actual open smooth domain.
Both directions are smooth THROUGHOUT their open domains, not only at the centre. -/
theorem smooth_inverse_on_open (F : Ambient → Ambient) (V : Set Ambient)
    (hV : IsOpen V) (h0 : (0 : Ambient) ∈ V) (hF : ContDiffOn ℝ ∞ F V)
    (hD : (fderiv ℝ F 0).IsInvertible) :
    ∃ P : PartialDiffeomorph ICoord ICoord Ambient Ambient ∞,
      (0 : Ambient) ∈ P.source ∧ (∀ z, P z = F z) := by
  obtain ⟨A,hA⟩ := hD
  have hf : ContDiffAt ℝ ∞ F 0 := (hF 0 h0).contDiffAt (hV.mem_nhds h0)
  have hd : HasFDerivAt F (A : Ambient →L[ℝ] Ambient) 0 := by
    rw [hA]
    exact (hf.differentiableAt (by simp)).hasFDerivAt
  have he : {z | ∃ B : Ambient ≃L[ℝ] Ambient, (B : Ambient →L[ℝ] Ambient) = fderiv ℝ F z}
      ∈ 𝓝 (0 : Ambient) := by
    have hn := A.nhds
    rw [hA] at hn
    exact (hf.continuousAt_fderiv (by simp)).preimage_mem_nhds hn
  obtain ⟨U,hU,ho,hU0⟩ := _root_.mem_nhds_iff.mp he
  let E := hf.toOpenPartialHomeomorph F hd (by simp)
  let R := E.restr (V ∩ U)
  have hR : (0 : Ambient) ∈ R.source := by
    change 0 ∈ E.source ∩ interior (V ∩ U)
    exact ⟨hf.mem_toOpenPartialHomeomorph_source hd (by simp),
      by rw [(hV.inter ho).interior_eq]; exact ⟨h0,hU0⟩⟩
  have hs : R.source ⊆ V ∩ U := fun z hz => interior_subset hz.2
  have hc : ContDiffOn ℝ ∞ (R : Ambient → Ambient) R.source := by
    exact hF.mono (fun z hz => (hs hz).1)
  have hi : ContDiffOn ℝ ∞ (R.symm : Ambient → Ambient) R.target := by
    intro z hz
    have hw := R.map_target hz
    obtain ⟨B,hB⟩ := hU (hs hw).2
    apply (R.contDiffAt_symm (f₀' := B) hz ?_ ?_).contDiffWithinAt
    · change HasFDerivAt F (B : Ambient →L[ℝ] Ambient) (R.symm z)
      rw [hB]
      exact (((hF _ (hs hw).1).contDiffAt (hV.mem_nhds (hs hw).1)).differentiableAt
        (by simp)).hasFDerivAt
    · exact (hc _ hw).contDiffAt (R.open_source.mem_nhds hw)
  let P : PartialDiffeomorph ICoord ICoord Ambient Ambient ∞ := {
    toPartialEquiv := R.toPartialEquiv
    open_source := R.open_source
    open_target := R.open_target
    contMDiffOn_toFun := hc.contMDiffOn
    contMDiffOn_invFun := hi.contMDiffOn }
  exact ⟨P,hR,fun _ => rfl⟩
end Poincare4D.ActualDoublePointNormalForm
