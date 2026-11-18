import H3CornerSourceRaw

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Poincare4D.H3.OriginalCorner

/-- The normed inverse theorem, restricted to the open smooth domain and to
points where the derivative stays invertible. -/
theorem smoothLocalInverse {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (F : X → X) (V : Set X) (hV : IsOpen V) {p : X} (hp : p ∈ V)
    (hF : ContDiffOn ℝ ∞ F V) {L : X ≃L[ℝ] X}
    (hL : HasFDerivAt F L.toContinuousLinearMap p) :
    ∃ e : PartialDiffeomorph 𝓘(ℝ, X) 𝓘(ℝ, X) X X ∞,
      p ∈ e.source ∧ e.source ⊆ V ∧ (∀ z, e z = F z) ∧
      HasFDerivAt e.symm L.symm.toContinuousLinearMap (F p) := by
  have hf := hF.contDiffAt (hV.mem_nhds hp)
  have he : {z | ∃ B : X ≃L[ℝ] X, B.toContinuousLinearMap = fderiv ℝ F z} ∈ 𝓝 p := by
    have hn := L.nhds
    rw [← hL.fderiv] at hn
    exact (hf.continuousAt_fderiv (by simp)).preimage_mem_nhds hn
  obtain ⟨U, hU, ho, hpU⟩ := mem_nhds_iff.mp he
  let E := hf.toOpenPartialHomeomorph F hL (by simp)
  let Q := E.restr (V ∩ U)
  have hQ : p ∈ Q.source := by
    change p ∈ E.source ∩ interior (V ∩ U)
    exact ⟨hf.mem_toOpenPartialHomeomorph_source hL (by simp),
      by rw [(hV.inter ho).interior_eq]; exact ⟨hp, hpU⟩⟩
  have hs : Q.source ⊆ V ∩ U := fun _ hz => interior_subset hz.2
  have hc : ContDiffOn ℝ ∞ (Q : X → X) Q.source := hF.mono fun _ hz => (hs hz).1
  have hi : ContDiffOn ℝ ∞ (Q.symm : X → X) Q.target := by
    intro z hz
    have hw := Q.map_target hz
    obtain ⟨B, hB⟩ := hU (hs hw).2
    apply (Q.contDiffAt_symm (f₀' := B) hz ?_ ?_).contDiffWithinAt
    · change HasFDerivAt F B.toContinuousLinearMap (Q.symm z)
      rw [hB]
      exact ((hF.contDiffAt (hV.mem_nhds (hs hw).1)).differentiableAt
        (by simp)).hasFDerivAt
    · exact hc.contDiffAt (Q.open_source.mem_nhds hw)
  let e : PartialDiffeomorph 𝓘(ℝ, X) 𝓘(ℝ, X) X X ∞ :=
    { toPartialEquiv := Q.toPartialEquiv
      open_source := Q.open_source
      open_target := Q.open_target
      contMDiffOn_toFun := hc.contMDiffOn
      contMDiffOn_invFun := hi.contMDiffOn }
  have ht : F p ∈ Q.target := Q.map_source hQ
  have hpre : Q.symm (F p) = p := Q.left_inv hQ
  refine ⟨e, hQ, fun _ hz => (hs hz).1, fun _ => rfl, ?_⟩
  apply Q.hasFDerivAt_symm ht
  rw [hpre]
  exact hL

end Poincare4D.H3.OriginalCorner
