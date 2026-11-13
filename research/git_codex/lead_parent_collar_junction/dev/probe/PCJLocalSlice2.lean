import PCJLocalJet2

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas

def pcjJetNormal2 : ((ℂ × ℂ) × ℝ) →L[ℝ] (ℂ × ℂ) :=
  let Q := ContinuousLinearMap.fst ℝ (ℂ × ℂ) ℝ
  let i := Complex.imCLM.comp ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp Q)
  let W := ContinuousLinearMap.snd ℝ (ℂ × ℂ) ℝ
  ((W + i).smulRight Complex.I).prod 0

theorem pcjJetNormal2_apply (p : (ℂ × ℂ) × ℝ) :
    pcjJetNormal2 p = ((⟨0, p.2 + p.1.1.im⟩ : ℂ), 0) := by
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
  all_goals simp [pcjJetNormal2]

def pcjJetA2 (negative j : Bool) : ((ℂ × ℂ) × ℝ) →L[ℝ] (ℂ × ℂ) :=
  (LA negative j).comp pcjJetReg2 + pcjJetNormal2

theorem pcjJetA2_apply (negative j : Bool) (v : (ℂ × ℂ) × ℝ) :
    pcjJetA2 negative j v =
      ((⟨-jSide j * (2 * jRL negative) * v.1.1.re - v.2, v.1.1.im⟩ : ℂ),
        (⟨jSide j * v.1.2.re / 2, v.1.2.im⟩ : ℂ)) := by
  change LA negative j (pcjJetReg2 v) + pcjJetNormal2 v = _
  rw [LA_apply, pcjJetReg2_apply, pcjJetNormal2_apply]
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
  all_goals simp [mA] <;> ring

theorem pcj_local_jet_decompose2 (negative j : Bool) (p : (ℂ × ℂ) × ℝ) :
    pcjLocalJet2 negative j p = jLocal negative j (pcjJetReg2 p) +
      pcjJetDelta2 negative p • (((1 + Complex.I : ℂ), 0) : ℂ × ℂ) + pcjJetNormal2 p := by
  rw [pcjJetNormal2_apply]
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
  all_goals simp [pcjLocalJet2] <;> ring

/-- The square-root remainder has zero derivative on the entire compact slice. -/
theorem pcj_delta_slice_deriv2 (negative j : Bool) (ζ : ℂ) (hu : |ζ.re| < 1 / 16) :
    HasFDerivAt (𝕜 := ℝ) (pcjJetDelta2 negative) 0 ((((jTau j : ℂ), ζ), 0) : (ℂ × ℂ) × ℝ) := by
  let p0 : (ℂ × ℂ) × ℝ := (((jTau j : ℂ), ζ), 0)
  have hR : pcjJetReg2 p0 = ((jTau j : ℂ), ζ) := by
    rw [pcjJetReg2_apply]
    refine Prod.ext (Complex.ext ?_ ?_) rfl
    all_goals simp [p0]
  have hg : pcjJetReg2 p0 ∈ goodL negative := by rw [hR]; exact slice_mem_goodL negative j ζ hu
  have hB := (cda_jBase negative hg).comp p0 (pcjJetReg2.contDiff.contDiffAt (n := ∞))
  have hs := (hB.fst.differentiableAt (by simp)).hasFDerivAt
  have hi : ContDiffAt ℝ ∞ (fun z : (ℂ × ℂ) × ℝ => z.1.1.im) p0 :=
    contDiff_im_fst.contDiffAt.comp p0 contDiff_fst.contDiffAt
  have hW : ContDiffAt ℝ ∞ (fun z : (ℂ × ℂ) × ℝ => z.2) p0 := contDiff_snd.contDiffAt
  have hpow := pow_ne_zero 2 hg.1
  have hr1 : (jBase negative (pcjJetReg2 p0)).1 ^ 2 + p0.1.1.im ^ 2 ≠ 0 := by
    simpa [p0] using hpow
  have hr2 : (jBase negative (pcjJetReg2 p0)).1 ^ 2 + p0.2 ^ 2 ≠ 0 := by
    simpa [p0] using hpow
  have h1 := ((hs.pow 2).add (((hi.differentiableAt (by simp)).hasFDerivAt).pow 2)).sqrt hr1
  have h2 := ((hs.pow 2).add (((hW.differentiableAt (by simp)).hasFDerivAt).pow 2)).sqrt hr2
  have hd := (h1.sub h2).mul_const ((2 : ℝ)⁻¹)
  simpa [pcjJetDelta2, p0, div_eq_mul_inv, Function.comp_def] using! hd

/-- Exact profile-independent first derivative; true depth and width are separate columns. -/
theorem pcj_local_slice_deriv2 (negative j : Bool) (ζ : ℂ) (hu : |ζ.re| < 1 / 16) :
    HasFDerivAt (pcjLocalJet2 negative j) (pcjJetA2 negative j)
      ((((jTau j : ℂ), ζ), 0) : (ℂ × ℂ) × ℝ) := by
  let p0 : (ℂ × ℂ) × ℝ := (((jTau j : ℂ), ζ), 0)
  have hR : pcjJetReg2 p0 = ((jTau j : ℂ), ζ) := by
    rw [pcjJetReg2_apply]
    refine Prod.ext (Complex.ext ?_ ?_) rfl
    all_goals simp [p0]
  have hg : pcjJetReg2 p0 ∈ goodL negative := by rw [hR]; exact slice_mem_goodL negative j ζ hu
  have hl := ((cda_jLocal negative j hg).differentiableAt (by simp)).hasFDerivAt.comp p0 pcjJetReg2.hasFDerivAt
  have he : fderiv ℝ (jLocal negative j) (pcjJetReg2 p0) = LA negative j := by
    rw [hR]
    exact fderiv_jLocal_eq_LA negative j ζ hu
  rw [he] at hl
  have hD := pcj_delta_slice_deriv2 negative j ζ hu
  have hN := pcjJetNormal2.hasFDerivAt (x := p0)
  have hfun : pcjLocalJet2 negative j = fun p => jLocal negative j (pcjJetReg2 p) +
      pcjJetDelta2 negative p • (((1 + Complex.I : ℂ), 0) : ℂ × ℂ) + pcjJetNormal2 p :=
    funext (pcj_local_jet_decompose2 negative j)
  rw [hfun]
  simpa [pcjJetA2, Function.comp_def] using! (hl.add (hD.smul_const (((1 + Complex.I : ℂ), 0) : ℂ × ℂ))).add hN

end Poincare4D.ParentCollarLead
