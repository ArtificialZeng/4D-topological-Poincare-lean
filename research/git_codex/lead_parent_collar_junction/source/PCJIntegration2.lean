import PCJConsequences

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas

theorem pcj_negative_box_eq (j : Bool) (δ ρ η : ℝ) :
    jBoxR2 j δ ρ η ∩ {q | q.1.im < 0} = jPar ρ η j := by
  ext q
  simp only [jBoxR2, jPar, jSrc, mem_inter_iff, mem_ofPred_eq]
  tauto

/-- J3 interior integration, conditional on the ACTUAL derivative coercivity. -/
theorem pcj_strong_mono_interior {f : ℂ × ℂ → ℂ × ℂ} {j : Bool} {δ ρ η p μ : ℝ}
    (hf : ContDiffOn ℝ ∞ f (jBoxR2 j δ ρ η))
    (hd : ∀ q ∈ jBoxR2 j δ ρ η ∩ {q | q.1.im < 0}, ∀ v,
      μ * nsq v ≤ jPair p j (fderiv ℝ f q v) v)
    {q r : ℂ × ℂ} (hq : q ∈ jBoxR2 j δ ρ η ∩ {q | q.1.im < 0})
    (hr : r ∈ jBoxR2 j δ ρ η ∩ {q | q.1.im < 0}) :
    μ * nsq (q - r) ≤ jPair p j (f q - f r) (q - r) := by
  let Δ := q - r
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1,
      r + t • Δ ∈ jBoxR2 j δ ρ η ∩ {q | q.1.im < 0} := by
    intro t ht
    rw [pcj_negative_box_eq] at hq hr ⊢
    have he : r + t • Δ = (1 - t) • r + t • q := by dsimp [Δ]; module
    rw [he]
    exact convex_jPar ρ η j hr hq (by linarith [ht.2]) ht.1 (by ring)
  have hder : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => jPair p j (f (r + s • Δ)) Δ)
        (jPair p j (fderiv ℝ f (r + t • Δ) Δ) Δ) t := by
    intro t ht
    have hc := hf.contDiffAt ((pcj_isOpen_box j δ ρ η).mem_nhds (hseg t ht).1)
    have hdiff := hc.differentiableAt (by simp)
    let L : ℝ →L[ℝ] (ℂ × ℂ) := (ContinuousLinearMap.id ℝ ℝ).smulRight Δ
    have hline := (L.hasFDerivAt (x := t)).const_add r
    have hcomp := hdiff.hasFDerivAt.comp t hline
    have hid := hcomp.comp_hasDerivAt t (hasDerivAt_id t)
    simpa [L] using (hasDerivAt_jPair (p₁ := p) (j := j) (Δ := Δ) hid)

  obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope
    (fun s : ℝ => jPair p j (f (r + s • Δ)) Δ) _ zero_lt_one
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => hder t (Ioo_subset_Icc_self ht))
  have hpos := hd _ (hseg c (Ioo_subset_Icc_self hc)) Δ
  rw [heq] at hpos
  simp only [zero_smul, add_zero, one_smul, sub_zero, div_one] at hpos
  have he : r + Δ = q := by dsimp [Δ]; abel
  rw [he] at hpos
  rw [jPair_sub]
  exact hpos

end Poincare4D.ParentCollarLead
