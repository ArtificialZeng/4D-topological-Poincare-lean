import PCJRegBounds

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas
open BoundaryPeriodicLocal (epsilon phaseConstant)

theorem pcj_jBase_regPoint (negative : Bool) (lam : ℝ → ℝ) (p : ℂ × ℂ) :
    jBase negative (pcjRegPoint lam p) = collarBase negative (regDepth lam (-p.1.im) p.2)
      (AffineMap.lineMap (BoundaryPeriodicLocal.leftParameter negative)
        (BoundaryPeriodicLocal.rightParameter negative) (2 * p.1.re), p.2.re) := by
  simp [jBase, jS, pcjRegPoint]

theorem pcj_cda_jLocalR (negative j : Bool) {lam : ℝ → ℝ} {δ L κ : ℝ}
    (hδ : 0 < δ) (hp : IsProfile lam δ L κ) {q : ℂ × ℂ}
    (hW : 0 < regDepth lam (-q.1.im) q.2) (hg : pcjRegPoint lam q ∈ goodL negative) :
    ContDiffAt ℝ ∞ (jLocalR negative j lam) q := by
  have hB := (cda_jBase negative hg).comp q (pcj_cda_regPoint hδ hp hW)
  have hσ := hB.fst
  have hθ := hB.snd
  have hd : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => -p.1.im) q := contDiff_im_fst.contDiffAt.neg
  have hv := contDiff_im_snd.contDiffAt (x := q)
  have hR1 := cda_collarRadius1' hd hσ hg.1
  have hR2 := cda_collarRadius2' hd hσ hg.1
  have hWt := cda_smoothWeight (pcj_cda_regDepth hδ hp hW) hσ hW.ne'
  have he : jLocalR negative j lam = fun p =>
      let b := jBase negative (pcjRegPoint lam p)
      if j then
        (⟨collarRadius2 (-p.1.im) b.1, collarRadius1 (-p.1.im) b.1⟩,
          ⟨-b.2 + epsilon negative * phaseConstant negative +
             epsilon negative * (1 - smoothWeight (regDepth lam (-p.1.im) p.2) b.1) * p.2.im +
             (if negative then 2 * Real.pi else 0), p.2.im⟩)
      else
        (⟨collarRadius1 (-p.1.im) b.1, collarRadius2 (-p.1.im) b.1⟩,
          ⟨b.2 + epsilon negative * smoothWeight (regDepth lam (-p.1.im) p.2) b.1 * p.2.im, p.2.im⟩) := by
    funext p
    rw [pcj_jBase_regPoint]
    rfl
  rw [he]
  cases j
  · exact (cda_complexMk hR1 hR2).prodMk
      (cda_complexMk (hθ.add ((hWt.const_smul (epsilon negative)).mul hv)) hv)
  · exact (cda_complexMk hR2 hR1).prodMk (cda_complexMk
      ((((hθ.neg.add contDiffAt_const).add
        (((contDiffAt_const.sub hWt).const_smul (epsilon negative)).mul hv)).add contDiffAt_const)) hv)

theorem pcj_cda_jLocalR2 (negative j : Bool) {lam : ℝ → ℝ} {δ L κ η : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) (hp : IsProfile lam δ L κ) {q : ℂ × ℂ}
    (hW : 0 < regDepth lam (-q.1.im) q.2) (hg : pcjRegPoint lam q ∈ goodL negative) :
    ContDiffAt ℝ ∞ (jLocalR2 negative j lam η) q := by
  have hl := pcj_cda_jLocalR negative j hδ hp hW hg
  have hc : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q :=
    (pcj_contDiff_jCut hη).contDiffAt.comp q
    (contDiff_re_fst.contDiffAt.sub contDiffAt_const)
  have hd : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => -p.1.im) q := contDiff_im_fst.contDiffAt.neg
  have he := (pcj_cda_regDepth hδ hp hW).sub hd
  have hr := Complex.reCLM.contDiff.contDiffAt.comp q hl.fst
  have hi := Complex.imCLM.contDiff.contDiffAt.comp q hl.fst
  exact (cda_complexMk (hr.sub (hc.mul he)) hi).prodMk hl.snd

theorem pcj_cda_jPolarR2 (negative j : Bool) {lam : ℝ → ℝ} {δ L κ η : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) (hp : IsProfile lam δ L κ) {q : ℂ × ℂ}
    (hW : 0 < regDepth lam (-q.1.im) q.2) (hg : pcjRegPoint lam q ∈ goodL negative)
    (hb : q ∈ goodB j) : ContDiffAt ℝ ∞ (jPolarR2 negative j lam η) q := by
  have hl := pcj_cda_jLocalR2 negative j hη hδ hp hW hg
  exact hl.add ((pcj_cda_jWeightR hδ hp hW).smul ((cda_jOut negative j hb).sub hl))

/-- J0, with constants selected uniformly before the profile. No derivative error estimates used. -/
theorem pcj_J0 (negative j : Bool) {ρ : ℝ} (hρ : ρ < 1 / 16) :
    ∃ η c : ℝ, 0 < η ∧ η ≤ 1 / 32 ∧ η < 9 / 1000 ∧ 0 < c ∧ c < 1 / 8 ∧
      ∀ (δ : ℝ) (lam : ℝ → ℝ) (L κ : ℝ), 0 < δ → δ < ρ →
        IsProfile lam δ L κ → L ≤ c → κ ≤ c * η →
        ContDiffOn ℝ ∞ (jPolarR2 negative j lam η) (jBoxR2 j δ ρ η) := by
  obtain ⟨r, hr, hbox⟩ := exists_box negative j hρ
  let η := min (r / 4) pcjEta
  have hη : 0 < η := lt_min (by positivity) pcj_constants.1
  have hηr : 2 * η ≤ r := by have := min_le_left (r / 4) pcjEta; dsimp [η]; linarith
  have hηe : η ≤ pcjEta := min_le_right _ _
  refine ⟨η, pcjC, hη, hηe.trans pcj_constants.2.1,
    lt_of_le_of_lt hηe pcj_constants.2.2.1, pcj_constants.2.2.2.1, pcj_constants.2.2.2.2, ?_⟩
  intro δ lam L κ hδ _ hp _ hκ q hq
  have hkη : κ ≤ η := by
    have hc : pcjC ≤ 1 := by norm_num [pcjC]
    nlinarith
  have hreg := pcj_regPoint_mem hp hη hηr hkη hq
  have hqold : q ∈ jSrc ρ r j := by
    refine ⟨lt_of_lt_of_le hq.1 (by linarith), lt_of_lt_of_le hq.2.1 (by linarith), hq.2.2.1⟩
  exact (pcj_cda_jPolarR2 negative j hη hδ hp (pcj_regDepth_pos hp hq)
    (hbox _ hreg).1 (hbox _ hqold).2.1).contDiffWithinAt

end Poincare4D.ParentCollarLead
