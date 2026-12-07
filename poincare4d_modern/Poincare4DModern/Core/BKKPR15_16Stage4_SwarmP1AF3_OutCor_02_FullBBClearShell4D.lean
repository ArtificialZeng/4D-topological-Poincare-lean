import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_OutCor_01_SmoothExteriorTube4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_08_BumpedShellEmbedding4D

/-!
# Frontier #3 Stage-4 `Sub2.5` — `OutCor_02`: Full-`b_B`-Clear 4D Shells
(`BKKPR15_16Stage4_SwarmP1AF3_OutCor_02_FullBBClearShell4D`)

1. **Section 1 (`outCorExtShellMap isB`, Case A & B)**: Smooth 4D embedded exterior-pocket punctured-torus
   shell (`outCorPocketShift r_c ∘ s2bShellMid isB`, `0 < r_c ≤ 1/128`) around `(-1, 1/4)` (`y > sin(1/8)`,
   `cdxUltra25_radialSq > 1`, `∈ Metric.ball 0 2`), avoiding `T₀` (full `b_B`/`b_A`), `T₁`,
   `v0ModelNeckAndSlab`, `M_A`, full `M_B.framing`, and `v0ModelArchedCrescent`. (Unlinked exterior pocket;
   for the genuine 4D `T₁`-linking Case-B obstruction, see `OutCor_03`.)
2. **Section 2 (`outCor_exists_bumpedPinchedA_full_clear`)**: Upgrades `CdxUltra25_08.cdxUltra25_bumpedPinchedA`
   (genuine `T₁`-linking Case-A shell) to avoid ALL `SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l`, lifted
   `v0ModelArchedCrescent`, lifted `swarmModelMeridianA.core`, and lifted `swarmModelMeridianB.core`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Exterior-Pocket 4D Smooth Embedded Shells (`outCorExtShellMap`, Case A & B) -/

section ExteriorPocketShell4D

def outCorPocketShiftRaw (r_c : ℝ) (z : Euc4) : Euc4 :=
  let x := -1 + r_c * (torusThickInvV z) 0; let y := (1 / 4 : ℝ) + r_c * (torusThickInvV z) 1
  euc2ProdToEuc4 ((1 + (x + y) / 64) • (-torusThickInvTheta z), (1 + (x - y) / 64) • (-torusThickInvPhi z))

def outCorPocketShiftRawInv (r_c : ℝ) (y : Euc4) : Euc4 :=
  let n1 := ‖euc4FstCLM y‖; let n2 := ‖euc4SndCLM y‖
  let x := 32 * (n1 + n2 - 2); let y2 := 32 * (n1 - n2)
  torusThickMap (-(n1⁻¹ • euc4FstCLM y)) (-(n2⁻¹ • euc4SndCLM y))
    (WithLp.toLp 2 ![(x + 1) / r_c, (y2 - 1 / 4) / r_c])

def outCorPocketShift (r_c : ℝ) (z : Euc4) : Euc4 := swarmPsiShift (outCorPocketShiftRaw r_c z)

/-- Smooth 4D embedded exterior-pocket punctured-torus shell map (for both Case A `false` & Case B `true`). -/
def outCorExtShellMap (isB : Bool) (τ_star φ_star s_star ε_s ε_t0 ε_t1 r_c : ℝ) (sgn : Bool) (z : Euc4) : Euc4 :=
  outCorPocketShift r_c (s2bShellMid isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn z)

private lemma outCor_pocket_xy_bounds {r_c : ℝ} (hrc0 : 0 < r_c) (hrc : r_c ≤ 1 / 128)
    {z : Euc4} (hz : z ∈ torusThickOpenDom) :
    -(65 / 64 : ℝ) < -1 + r_c * (torusThickInvV z) 0 ∧ -1 + r_c * (torusThickInvV z) 0 < -(63 / 64 : ℝ) ∧
    (15 / 64 : ℝ) < (1 / 4 : ℝ) + r_c * (torusThickInvV z) 1 ∧ (1 / 4 : ℝ) + r_c * (torusThickInvV z) 1 < (17 / 64 : ℝ) := by
  have hv0 : |(torusThickInvV z) 0| < 2 := by
    change |4 * (‖(euc4ToEuc2Prod z).1‖ - 1)| < 2; rw [abs_lt]; constructor <;> linarith [hz.1, hz.2.1]
  have hv1 : |(torusThickInvV z) 1| < 2 := by
    change |4 * (‖(euc4ToEuc2Prod z).2‖ - 1)| < 2; rw [abs_lt]; constructor <;> linarith [hz.2.2.1, hz.2.2.2]
  have hr0 : |r_c * (torusThickInvV z) 0| < 1 / 64 := by rw [abs_mul, abs_of_pos hrc0]; nlinarith [abs_nonneg ((torusThickInvV z) 0)]
  have hr1 : |r_c * (torusThickInvV z) 1| < 1 / 64 := by rw [abs_mul, abs_of_pos hrc0]; nlinarith [abs_nonneg ((torusThickInvV z) 1)]
  have h0 := abs_lt.mp hr0; have h1 := abs_lt.mp hr1
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma outCorPocketShiftRaw_mem_a4Dom {r_c : ℝ} (hrc0 : 0 < r_c) (hrc : r_c ≤ 1 / 128)
    {z : Euc4} (hz : z ∈ torusThickOpenDom) : outCorPocketShiftRaw r_c z ∈ a4TorusAnnulusDom := by
  obtain ⟨hθ1, hφ1⟩ := s2b_torusThickInv_unit hz
  obtain ⟨hx1, hx2, hy1, hy2⟩ := outCor_pocket_xy_bounds hrc0 hrc hz
  set x := -1 + r_c * (torusThickInvV z) 0; set y := (1 / 4 : ℝ) + r_c * (torusThickInvV z) 1
  have hr1 : 0 ≤ 1 + (x + y) / 64 := by linarith
  have hr2 : 0 ≤ 1 + (x - y) / 64 := by linarith
  have hn1 : ‖euc4FstCLM (outCorPocketShiftRaw r_c z)‖ = 1 + (x + y) / 64 := by
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((1 + (x + y) / 64) • (-torusThickInvTheta z), _))).1‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hr1, norm_neg, hθ1, mul_one]
  have hn2 : ‖euc4SndCLM (outCorPocketShiftRaw r_c z)‖ = 1 + (x - y) / 64 := by
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (_, (1 + (x - y) / 64) • (-torusThickInvPhi z)))).2‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hr2, norm_neg, hφ1, mul_one]
  exact ⟨by rw [hn1]; linarith, by rw [hn1]; linarith, by rw [hn2]; linarith, by rw [hn2]; linarith⟩

private lemma outCorPocketShiftRaw_leftInv {r_c : ℝ} (hrc0 : 0 < r_c) (hrc : r_c ≤ 1 / 128)
    {z : Euc4} (hz : z ∈ torusThickOpenDom) :
    outCorPocketShiftRawInv r_c (outCorPocketShiftRaw r_c z) = z := by
  obtain ⟨hθ1, hφ1⟩ := s2b_torusThickInv_unit hz
  obtain ⟨hx1, hx2, hy1, hy2⟩ := outCor_pocket_xy_bounds hrc0 hrc hz
  set x := -1 + r_c * (torusThickInvV z) 0; set y := (1 / 4 : ℝ) + r_c * (torusThickInvV z) 1
  have hr1 : 0 < 1 + (x + y) / 64 := by linarith
  have hr2 : 0 < 1 + (x - y) / 64 := by linarith
  have hf : euc4FstCLM (outCorPocketShiftRaw r_c z) = (1 + (x + y) / 64) • (-torusThickInvTheta z) := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hs : euc4SndCLM (outCorPocketShiftRaw r_c z) = (1 + (x - y) / 64) • (-torusThickInvPhi z) := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hn1 : ‖euc4FstCLM (outCorPocketShiftRaw r_c z)‖ = 1 + (x + y) / 64 := by
    rw [hf, norm_smul, Real.norm_of_nonneg hr1.le, norm_neg, hθ1, mul_one]
  have hn2 : ‖euc4SndCLM (outCorPocketShiftRaw r_c z)‖ = 1 + (x - y) / 64 := by
    rw [hs, norm_smul, Real.norm_of_nonneg hr2.le, norm_neg, hφ1, mul_one]
  unfold outCorPocketShiftRawInv; dsimp only
  rw [hn1, hn2, hf, hs, smul_smul, smul_smul, inv_mul_cancel₀ hr1.ne', inv_mul_cancel₀ hr2.ne',
    one_smul, one_smul, neg_neg, neg_neg]
  have hv_eq : (WithLp.toLp 2 ![(32 * (1 + (x + y) / 64 + (1 + (x - y) / 64) - 2) + 1) / r_c,
      (32 * (1 + (x + y) / 64 - (1 + (x - y) / 64)) - 1 / 4) / r_c] : Euc 2) = torusThickInvV z := by
    ext i; fin_cases i
    · change (32 * (1 + (x + y) / 64 + (1 + (x - y) / 64) - 2) + 1) / r_c = (torusThickInvV z) 0
      rw [show 32 * (1 + (x + y) / 64 + (1 + (x - y) / 64) - 2) + 1 = r_c * (torusThickInvV z) 0 by dsimp only [x, y]; ring,
        mul_div_cancel_left₀ _ hrc0.ne']
    · change (32 * (1 + (x + y) / 64 - (1 + (x - y) / 64)) - 1 / 4) / r_c = (torusThickInvV z) 1
      rw [show 32 * (1 + (x + y) / 64 - (1 + (x - y) / 64)) - 1 / 4 = r_c * (torusThickInvV z) 1 by dsimp only [x, y]; ring,
        mul_div_cancel_left₀ _ hrc0.ne']
  rw [hv_eq]; exact torusThickMap_torusThickInv hz

private lemma contDiffOn_outCorPocketShiftRaw (r_c : ℝ) :
    ContDiffOn ℝ ∞ (outCorPocketShiftRaw r_c) torusThickOpenDom := by
  have hθ : ContDiffOn ℝ ∞ torusThickInvTheta torusThickOpenDom := contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv
  have hφ : ContDiffOn ℝ ∞ torusThickInvPhi torusThickOpenDom := (contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv
  have hv : ContDiffOn ℝ ∞ torusThickInvV torusThickOpenDom := (contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv
  have hx : ContDiffOn ℝ ∞ (fun z => (-1 : ℝ) + r_c * (torusThickInvV z) 0) torusThickOpenDom :=
    contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hv))
  have hy : ContDiffOn ℝ ∞ (fun z => (1 / 4 : ℝ) + r_c * (torusThickInvV z) 1) torusThickOpenDom :=
    contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hv))
  have hr1 : ContDiffOn ℝ ∞ (fun z => (1 : ℝ) + ((-1 + r_c * (torusThickInvV z) 0) + (1 / 4 + r_c * (torusThickInvV z) 1)) / 64) torusThickOpenDom :=
    contDiffOn_const.add ((hx.add hy).div_const 64)
  have hr2 : ContDiffOn ℝ ∞ (fun z => (1 : ℝ) + ((-1 + r_c * (torusThickInvV z) 0) - (1 / 4 + r_c * (torusThickInvV z) 1)) / 64) torusThickOpenDom :=
    contDiffOn_const.add ((hx.sub hy).div_const 64)
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn ((hr1.smul hθ.neg).prodMk (hr2.smul hφ.neg))

private lemma contDiffOn_outCorPocketShiftRawInv (r_c : ℝ) :
    ContDiffOn ℝ ∞ (outCorPocketShiftRawInv r_c) a4TorusAnnulusDom := by
  have hn1 : ContDiffOn ℝ ∞ (fun y : Euc4 => ‖euc4FstCLM y‖) a4TorusAnnulusDom := fun y hy =>
    ((contDiffAt_norm ℝ (norm_pos_iff.mp (by linarith [hy.1]))).comp y euc4FstCLM.contDiff.contDiffAt).contDiffWithinAt
  have hn2 : ContDiffOn ℝ ∞ (fun y : Euc4 => ‖euc4SndCLM y‖) a4TorusAnnulusDom := fun y hy =>
    ((contDiffAt_norm ℝ (norm_pos_iff.mp (by linarith [hy.2.2.1]))).comp y euc4SndCLM.contDiff.contDiffAt).contDiffWithinAt
  have hθ : ContDiffOn ℝ ∞ (fun y : Euc4 => -(‖euc4FstCLM y‖⁻¹ • euc4FstCLM y)) a4TorusAnnulusDom :=
    ((hn1.inv fun y hy => (by linarith [hy.1] : (0 : ℝ) < ‖euc4FstCLM y‖).ne').smul euc4FstCLM.contDiff.contDiffOn).neg
  have hφ : ContDiffOn ℝ ∞ (fun y : Euc4 => -(‖euc4SndCLM y‖⁻¹ • euc4SndCLM y)) a4TorusAnnulusDom :=
    ((hn2.inv fun y hy => (by linarith [hy.2.2.1] : (0 : ℝ) < ‖euc4SndCLM y‖).ne').smul euc4SndCLM.contDiff.contDiffOn).neg
  have hw0 : ContDiffOn ℝ ∞ (fun y : Euc4 => (32 * (‖euc4FstCLM y‖ + ‖euc4SndCLM y‖ - 2) + 1) / r_c) a4TorusAnnulusDom :=
    ((contDiffOn_const.mul ((hn1.add hn2).sub contDiffOn_const)).add contDiffOn_const).div_const r_c
  have hw1 : ContDiffOn ℝ ∞ (fun y : Euc4 => (32 * (‖euc4FstCLM y‖ - ‖euc4SndCLM y‖) - 1 / 4) / r_c) a4TorusAnnulusDom :=
    ((contDiffOn_const.mul (hn1.sub hn2)).sub contDiffOn_const).div_const r_c
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
    (((contDiffOn_const.add (contDiffOn_const.mul hw0)).smul hθ).prodMk
     ((contDiffOn_const.add (contDiffOn_const.mul hw1)).smul hφ))

/-- `outCorPocketShift r_c` is a smooth regular global embedding on all of `torusThickOpenDom`. -/
theorem outCorPocketShift_embedding {r_c : ℝ} (hrc0 : 0 < r_c) (hrc : r_c ≤ 1 / 128) :
    ContDiffOn ℝ ∞ (outCorPocketShift r_c) torusThickOpenDom ∧
    (∀ z ∈ torusThickOpenDom, Function.Bijective (fderiv ℝ (outCorPocketShift r_c) z)) ∧
    Set.InjOn (outCorPocketShift r_c) torusThickOpenDom := by
  have hmaps : Set.MapsTo (outCorPocketShiftRaw r_c) torusThickOpenDom a4TorusAnnulusDom :=
    fun _ hz => outCorPocketShiftRaw_mem_a4Dom hrc0 hrc hz
  have hf := contDiffOn_outCorPocketShiftRaw r_c; have hg := contDiffOn_outCorPocketShiftRawInv r_c
  refine ⟨swarmPsiShift_smooth.comp hf hmaps, fun z hz => ?_, fun z₁ hz₁ z₂ hz₂ hEq => ?_⟩
  · have hd_f : DifferentiableAt ℝ (outCorPocketShiftRaw r_c) z :=
      (hf.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz)).differentiableAt (by simp)
    have hd_g : DifferentiableAt ℝ (outCorPocketShiftRawInv r_c) (outCorPocketShiftRaw r_c z) :=
      (hg.contDiffAt (isOpen_a4TorusAnnulusDom.mem_nhds (hmaps hz))).differentiableAt (by simp)
    have hev : (outCorPocketShiftRawInv r_c ∘ outCorPocketShiftRaw r_c) =ᶠ[𝓝 z] id := by
      filter_upwards [isOpen_torusThickOpenDom.mem_nhds hz] with w hw; exact outCorPocketShiftRaw_leftInv hrc0 hrc hw
    have hcomp : (fderiv ℝ (outCorPocketShiftRawInv r_c) (outCorPocketShiftRaw r_c z)).comp
        (fderiv ℝ (outCorPocketShiftRaw r_c) z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z hd_g hd_f, hev.fderiv_eq, fderiv_id]
    have hf_inj : Function.Injective (fderiv ℝ (outCorPocketShiftRaw r_c) z) := fun a b hab => by
      have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp; have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb; rw [← ha, hab, hb]
    have hd_psi : DifferentiableAt ℝ swarmPsiShift (outCorPocketShiftRaw r_c z) :=
      (swarmPsiShift_smooth.contDiffAt (isOpen_a4TorusAnnulusDom.mem_nhds (hmaps hz))).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ (swarmPsiShift ∘ outCorPocketShiftRaw r_c) z); rw [fderiv_comp z hd_psi hd_f]
    exact (swarmPsiShift_bijective_fderiv (hmaps hz)).comp ⟨hf_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hf_inj⟩
  · have hraw := swarmPsiShift_injOn (hmaps hz₁) (hmaps hz₂) hEq
    rw [← outCorPocketShiftRaw_leftInv hrc0 hrc hz₁, hraw, outCorPocketShiftRaw_leftInv hrc0 hrc hz₂]

/-- Uniform 4D exterior-pocket clearance on `torusThickOpenDom` (`y > sin(1/8)`, `radialSq > 1`,
`∈ Metric.ball 0 2`, avoids `T₀`, `T₁`, `v0ModelNeckAndSlab`, `M_A`, full `M_B.framing`, `v0ModelArchedCrescent`). -/
theorem outCorPocketShift_clear_4d (sgn : Bool) {α ρ r_c : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (hrc0 : 0 < r_c) (hrc : r_c ≤ 1 / 128) {z : Euc4} (hz : z ∈ torusThickOpenDom) :
    let w := outCorPocketShift r_c z
    Real.sin (1 / 8) < (1 / 4 : ℝ) + r_c * (torusThickInvV z) 1 ∧
    1 < cdxUltra25_radialSq w ∧ w ∈ Metric.ball (0 : Euc4) 2 ∧
    w ∉ swarmModelStage.toThickened.thickening ∧ w ∉ swarmParTorusMap sgn α ρ '' swarmFullThickTorus4D ∧
    w ∉ v0ModelNeckAndSlab ∧ w ∉ Set.range swarmModelMeridianA.framing ∧
    w ∉ Set.range swarmModelMeridianB.framing ∧ w ∉ v0ModelArchedCrescent := by
  intro w
  obtain ⟨hθ1, hφ1⟩ := s2b_torusThickInv_unit hz
  obtain ⟨hx1, hx2, hy1, hy2⟩ := outCor_pocket_xy_bounds hrc0 hrc hz
  set x := -1 + r_c * (torusThickInvV z) 0; set y := (1 / 4 : ℝ) + r_c * (torusThickInvV z) 1
  have hsin8 : Real.sin (1 / 8 : ℝ) ≤ 1 / 8 := Real.sin_le (by norm_num)
  have hrad : 1 < x ^ 2 + y ^ 2 := by nlinarith
  have hw_eq : w = outCorCliffMap (torusThickInvTheta z) (torusThickInvPhi z) x y := rfl
  have hcl := outCorCliffMap_clear_4d sgn hα hρ0 hρ hθ1 hφ1
    (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩) hrad (by linarith) (by linarith)
  have hRad : 1 < cdxUltra25_radialSq w := by
    rw [hw_eq, outCorCliffMap_radialSq hθ1 hφ1 (by linarith) (by linarith)]; exact hrad
  exact ⟨by linarith, hRad, hcl.1, hcl.2.1, hcl.2.2.1, hcl.2.2.2.1, hcl.2.2.2.2.1,
    hcl.2.2.2.2.2.2.2 (by linarith), hcl.2.2.2.2.2.2.1⟩

/-- **Smooth 4D Embedding Theorem for `outCorExtShellMap isB`** (both Case A `false` & Case B `true`). -/
theorem outCorExtShellMap_embedding (isB : Bool) {τ_star φ_star s_star ε_s ε_t0 ε_t1 r_c : ℝ}
    (hp : S2BShellParams τ_star φ_star s_star ε_s ε_t0 ε_t1) (hrc0 : 0 < r_c) (hrc : r_c ≤ 1 / 128)
    (sgn : Bool) :
    ContDiffOn ℝ ∞ (outCorExtShellMap isB τ_star φ_star s_star ε_s ε_t0 ε_t1 r_c sgn) swarmParTorusOpenDom ∧
    (∀ z ∈ swarmParTorusOpenDom,
      Function.Bijective (fderiv ℝ (outCorExtShellMap isB τ_star φ_star s_star ε_s ε_t0 ε_t1 r_c sgn) z)) ∧
    Set.InjOn (outCorExtShellMap isB τ_star φ_star s_star ε_s ε_t0 ε_t1 r_c sgn) swarmParTorusOpenDom := by
  obtain ⟨hPcd, hPbij, hPinj⟩ := outCorPocketShift_embedding hrc0 hrc
  have hSmaps : Set.MapsTo (s2bShellMid isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn)
      swarmParTorusOpenDom torusThickOpenDom := fun _ hz => (s2bShellMid_mem_and_leftInv isB hp sgn hz).1
  have hScd := contDiffOn_s2bShellMid isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn
  refine ⟨hPcd.comp hScd hSmaps, fun z hz => ?_, hPinj.comp (s2bShellMid_injOn isB hp sgn) hSmaps⟩
  have hd1 : DifferentiableAt ℝ (s2bShellMid isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn) z :=
    (hScd.contDiffAt (isOpen_swarmParTorusOpenDom.mem_nhds hz)).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (outCorPocketShift r_c) (s2bShellMid isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn z) :=
    (hPcd.contDiffAt (isOpen_torusThickOpenDom.mem_nhds (hSmaps hz))).differentiableAt (by simp)
  change Function.Bijective (fderiv ℝ (outCorPocketShift r_c ∘ s2bShellMid isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn) z)
  rw [fderiv_comp z hd2 hd1]; exact (hPbij _ (hSmaps hz)).comp (s2bShellMid_bijective_fderiv isB hp sgn hz)

/-- Pairwise disjointness of distinct exterior-pocket shells (A/A, B/B, or A/B) under radial separation. -/
theorem outCorExtShellMap_disj_of_eps_sep (isB₁ isB₂ : Bool)
    {τ₁ φ₁ s₁ εs₁ εt0₁ εt1₁ τ₂ φ₂ s₂ εs₂ εt0₂ εt1₂ r_c : ℝ}
    (hp₁ : S2BShellParams τ₁ φ₁ s₁ εs₁ εt0₁ εt1₁) (hp₂ : S2BShellParams τ₂ φ₂ s₂ εs₂ εt0₂ εt1₂)
    (hrc0 : 0 < r_c) (hrc : r_c ≤ 1 / 128) (sgn₁ sgn₂ : Bool) (hsep : εt0₁ + εt0₂ < |εs₁ - εs₂|) :
    Disjoint (outCorExtShellMap isB₁ τ₁ φ₁ s₁ εs₁ εt0₁ εt1₁ r_c sgn₁ '' swarmFullThickTorus4D)
      (outCorExtShellMap isB₂ τ₂ φ₂ s₂ εs₂ εt0₂ εt1₂ r_c sgn₂ '' swarmFullThickTorus4D) := by
  have h := s2bShellMid_disj_of_eps_sep isB₁ isB₂ hp₁ hp₂ sgn₁ sgn₂ hsep
  have hPinj := (outCorPocketShift_embedding hrc0 hrc).2.2
  rw [Set.disjoint_left] at h ⊢
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
  have hxy := hPinj (s2bShellMid_mem_and_leftInv isB₁ hp₁ sgn₁ (swarmFullThickTorus4D_subset_openDom hx)).1
    (s2bShellMid_mem_and_leftInv isB₂ hp₂ sgn₂ (swarmFullThickTorus4D_subset_openDom hy)).1 hEq.symm
  exact h ⟨x, hx, rfl⟩ ⟨y, hy, hxy.symm⟩

section LiftedExteriorPocketShell
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}

/-- Lifted exterior-pocket smooth 4D shell clearance & dual corner-chart control budgets (Case A & B). -/
theorem outCorExtShellMap_lift_clear
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (m : Qv.Q.S.κ) (sgnT : Bool) {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (isB : Bool) {τ φ s ε_s ε_t0 ε_t1 r_c : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (hrc0 : 0 < r_c) (hrc : r_c ≤ 1 / 128) (sgnS : Bool) :
    let A := (Qv.Q.cornerChart m).chart.scaledEmbed ''
      (outCorExtShellMap isB τ φ s ε_s ε_t0 ε_t1 r_c sgnS '' swarmParTorusOpenDom)
    A ⊆ (Qv.Q.cornerChart m).chart.imgBall ∧ HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) A ∧
    HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill) A ∧
    (∀ n, Disjoint A (Qv.Q.transverseSurface n).body.thickening) ∧
    (∀ n, Disjoint A (Set.range (preparedCapBoundary (Qv.Q.transverseSurface n) (extra05_capBIdx Qv n)).map)) ∧
    Disjoint A ((SwarmV5.swarmLiftParTorus Qv hLift m sgnT hα hρ0 hρ).torusMap '' swarmFullThickTorus4D) ∧
    (∀ n, Disjoint A (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv n)) ∧
    Disjoint A ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent) :=
  outCor_lift_clear_of_model_clear Qv hLift hCorner_pw m sgnT hα hρ0 hρ fun _ hz => by
    rcases hz with ⟨z, hz, rfl⟩
    have h := outCorPocketShift_clear_4d sgnT hα hρ0 hρ hrc0 hrc (s2bShellMid_mem_and_leftInv isB hp sgnS hz).1
    exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

end LiftedExteriorPocketShell
end ExteriorPocketShell4D

/-! ## Section 2: Complete Obstacle Clearance Upgrade for Genuine `T₁`-Linking Case-A Shell -/

section CaseAFullClearUpgrade

private lemma outCor_stripAngle_abs_le (y : ℝ) : |stripAngle y| ≤ (3 / 2 : ℝ) * |y| := by
  have hsq2 : Real.sqrt 2 < 3 / 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hbd : ∀ s : ℝ, (0 : ℝ) ≤ stripDeriv s ∧ stripDeriv s ≤ 3 / 2 := fun s =>
    ⟨by linarith [(stripDeriv_bounds s).1], (stripDeriv_bounds s).2.trans hsq2.le⟩
  have hint : ∀ a b : ℝ, IntervalIntegrable stripDeriv MeasureTheory.volume a b := fun a b =>
    contDiff_stripDeriv.continuous.intervalIntegrable a b
  unfold stripAngle; by_cases hy : 0 ≤ y
  · have hhi := intervalIntegral.integral_mono_on hy (hint 0 y) intervalIntegrable_const fun s _ => (hbd s).2
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hhi
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg hy fun s _ => (hbd s).1), abs_of_nonneg hy]; linarith
  · have hyn : y ≤ 0 := le_of_not_ge hy
    have hhi := intervalIntegral.integral_mono_on hyn (hint y 0) intervalIntegrable_const fun s _ => (hbd s).2
    rw [intervalIntegral.integral_const, smul_eq_mul, zero_sub] at hhi
    rw [intervalIntegral.integral_symm y 0, abs_neg,
      abs_of_nonneg (intervalIntegral.integral_nonneg hyn fun s _ => (hbd s).1), abs_of_nonpos hyn]; linarith

/-- Exact first-factor formula and norms of `swarmParTorusMap sgnV1 α ρ (torusThickMap θ φ v)`. -/
lemma outCor_parTorus_fst_snd (sgnV1 : Bool) (α ρ : ℝ)
    {θ φ v : Euc 2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv0 : |v 0| < 5 / 4) (hv1 : |v 1| < 5 / 4) :
    let vf := swarmParFlipV1 sgnV1 v; let w := normalStripMap α ρ vf
    let θ'' := swarmNarrowPinchMap (thetaPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv θ)
    let p := swarmParTorusMap sgnV1 α ρ (torusThickMap θ φ v)
    euc4FstCLM p = swarmAngleShift2D ((1 + (w 0 + w 1) / 64) • (-θ'')) ∧
    ‖euc4FstCLM p‖ = 1 + (w 0 + w 1) / 64 ∧ ‖euc4SndCLM p‖ = 1 + (w 0 - w 1) / 64 := by
  intro vf w θ'' p
  obtain ⟨h1, h2, h3, _⟩ := torusThickInv_leftInverse_open hθ hφ (hv0.trans (by norm_num)) (hv1.trans (by norm_num))
  have hθ' : ‖swarmPuncDiskDiffeo2D.toEquiv θ‖ = 1 := by rw [norm_swarmPuncDiskDiffeo2D, hθ]
  have hφ' : ‖swarmPuncDiskDiffeo2D.toEquiv φ‖ = 1 := by rw [norm_swarmPuncDiskDiffeo2D, hφ]
  have hv0' : |vf 0| < 5 / 4 := by dsimp only [vf]; rwa [swarmParFlipV1_apply0]
  have hv1' : |vf 1| < 5 / 4 := by dsimp only [vf]; rw [swarmParFlipV1_apply1]; split_ifs <;> simpa using hv1
  obtain ⟨k1, k2, k3, _⟩ := torusThickInv_leftInverse_open hθ' hφ' (hv0'.trans (by norm_num)) (hv1'.trans (by norm_num))
  let φ'' := swarmNarrowPinchMap (phiPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv φ)
  have hstrip : swarmParStrip4D sgnV1 α ρ (torusThickMap θ φ v) = torusThickMap θ'' φ'' w := by
    unfold swarmParStrip4D swarmNarrowStrip4D swarmParPreMap; rw [h1, h2, h3, k1, k2, k3]
  have hθ'' : ‖θ''‖ = 1 := by dsimp only [θ'']; rw [norm_swarmNarrowPinchMap, hθ']
  have hφ'' : ‖φ''‖ = 1 := by dsimp only [φ'']; rw [norm_swarmNarrowPinchMap, hφ']
  have hsq2 : Real.sqrt 2 < 3 / 2 := by
    have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith [Real.sqrt_nonneg 2]
  have hw0 : |w 0| < 2 := by
    change |vf 0 * Real.cos (α + ρ * stripAngle (vf 1)) * stripDeriv (vf 1)| < 2
    have hsd := stripDeriv_bounds (vf 1)
    rw [abs_mul, abs_mul, abs_of_pos (show 0 < stripDeriv (vf 1) by linarith [hsd.1])]
    have h12 : |vf 0| * |Real.cos (α + ρ * stripAngle (vf 1))| ≤ |vf 0| :=
      mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    nlinarith [hsd.1, hsd.2]
  have hw1 : |w 1| < 2 := (Real.abs_sin_le_one _).trans_lt (by norm_num)
  have hp_eq : p = outCorCliffMap θ'' φ'' (w 0) (w 1) := by
    have hweq : w = WithLp.toLp 2 ![w 0, w 1] := by ext i; fin_cases i <;> rfl
    change swarmPsiShift (a4CliffordTwist (swarmParStrip4D sgnV1 α ρ (torusThickMap θ φ v))) = _
    rw [hstrip, hweq, ← outCorCliffMap_eq_twist_torusThickMap hθ'' hφ'' hw0 hw1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1_nn : 0 ≤ 1 + (w 0 + w 1) / 64 := by linarith [(abs_lt.mp hw0).1, (abs_lt.mp hw1).1]
  have h2_nn : 0 ≤ 1 + (w 0 - w 1) / 64 := by linarith [(abs_lt.mp hw0).1, (abs_lt.mp hw1).2]
  have hns := outCorCliffMap_norms hθ'' hφ'' h1_nn h2_nn
  refine ⟨?_, by rw [hp_eq]; exact hns.1, by rw [hp_eq]; exact hns.2⟩
  rw [hp_eq]; unfold outCorCliffMap swarmPsiShift
  simp only [euc4FstCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]

/-- On the parallel-torus strip (`0 < α ≤ 1/200`, `0 < ρ ≤ α/8`, `|v 0|, |v 1| < 5/4`),
`(9/16) * α ≤ w 1` and strictly `‖euc4SndCLM p‖ < ‖euc4FstCLM p‖`. -/
lemma outCor_parTorus_snd_lt_fst (sgnV1 : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8)
    {θ φ v : Euc 2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv0 : |v 0| < 5 / 4) (hv1 : |v 1| < 5 / 4) :
    (9 / 16 : ℝ) * α ≤ (normalStripMap α ρ (swarmParFlipV1 sgnV1 v)) 1 ∧
    ‖euc4SndCLM (swarmParTorusMap sgnV1 α ρ (torusThickMap θ φ v))‖ <
      ‖euc4FstCLM (swarmParTorusMap sgnV1 α ρ (torusThickMap θ φ v))‖ := by
  set vf := swarmParFlipV1 sgnV1 v
  have hv1' : |vf 1| < 5 / 4 := by dsimp only [vf]; rw [swarmParFlipV1_apply1]; split_ifs <;> simpa using hv1
  have hst : |stripAngle (vf 1)| < 2 := (outCor_stripAngle_abs_le (vf 1)).trans_lt (by linarith)
  have hst' := abs_lt.mp hst; set β := α + ρ * stripAngle (vf 1)
  have hβ_lo : (3 / 4 : ℝ) * α ≤ β := by dsimp only [β]; nlinarith
  have hβ_hi : β ≤ 1 / 8 := by dsimp only [β]; nlinarith
  have hw1 : (9 / 16 : ℝ) * α ≤ (normalStripMap α ρ vf) 1 := by
    change (9 / 16 : ℝ) * α ≤ Real.sin β
    linarith [outCor_sin_ge_three_quarters (by linarith) hβ_hi]
  have hfs := outCor_parTorus_fst_snd sgnV1 α ρ hθ hφ hv0 hv1
  exact ⟨hw1, by linarith [hfs.2.1, hfs.2.2]⟩

private lemma outCor_exactNeck_fst_le_snd {z : Euc4} (hz : z ∈ v0ModelExactNeck) :
    ‖euc4FstCLM z‖ ≤ ‖euc4SndCLM z‖ := by
  rcases hz with ⟨u, hu, rfl⟩
  have h := v0ModelExactNeck_fst_snd hu; rw [h.2.1, h.2.2.1]
  by_cases hlo : (235 / 1000 : ℝ) < (u.1 2) ^ 2
  · rw [swarmR1_eq_63_64 (by linarith)]; exact h.2.2.2.1
  · rw [swarmBeta_eq_zero (not_lt.mp hlo)]; linarith [(swarmR1_bounds (u.1 2)).2]

/-- Every point of `swarmParTorusMap sgnV1 α ρ (torusThickMap θ φ v)` (`|v 0|, |v 1| < 5/4`)
automatically avoids `v0ModelExactNeck`, `v0ModelArchedCrescent`, and `swarmModelMeridianA.core`. -/
theorem outCor_parTorus_disj_exactNeck_crescent_MAcore (sgnV1 : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8)
    {θ φ v : Euc 2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv0 : |v 0| < 5 / 4) (hv1 : |v 1| < 5 / 4) :
    let p := swarmParTorusMap sgnV1 α ρ (torusThickMap θ φ v)
    p ∉ v0ModelExactNeck ∧ p ∉ v0ModelArchedCrescent ∧ p ∉ Set.range swarmModelMeridianA.core := by
  intro p
  have hlt := (outCor_parTorus_snd_lt_fst sgnV1 hα0 hα200 hρ0 hρ8 hθ hφ hv0 hv1).2
  refine ⟨fun h => not_le_of_gt hlt (outCor_exactNeck_fst_le_snd h),
    fun h => not_le_of_gt hlt (v0ModelArchedCrescent_bounds h).2.1, fun h => ?_⟩
  rw [swarmModelMeridianA_core_range] at h
  have h2 : ‖euc4SndCLM p‖ = swarmMeridianRadiusA := by
    change ‖(euc4ToEuc2Prod p).2‖ = _; rw [h.2]; unfold swarmMeridianNormalA swarmMeridianRadiusA
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_rotAngle2D, norm_torusBaseE0, mul_one]
  have h1 : ‖euc4FstCLM p‖ ≤ swarmMeridianRadiusA := h.1
  linarith

/-- On `cdxUltra25_bumpedShellCoord δ Φ v` (`|δ| ≤ 1/16`, `0 < ε_s ≤ α/16`, `1 < ‖v‖ < min (5/4) (1 + 2*ε_s)`),
`swarmParTorusMap` avoids BOTH `v0ModelOuterSlab` AND `Set.range swarmModelMeridianB.core`! -/
theorem outCor_bumpedShellCoord_disj_outerSlab_MBcore (sgnV1 : Bool) {α ρ δ ε_s : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8)
    (hδ : |δ| ≤ 1 / 16) (hε0 : 0 < ε_s) (hεa : ε_s ≤ α / 16)
    {φ v : Euc 2} (hφ : ‖φ‖ = 1) (hv1_gt : 1 < ‖v‖) (hv_lt : ‖v‖ < min (5 / 4) (1 + 2 * ε_s)) :
    let p := swarmParTorusMap sgnV1 α ρ (cdxUltra25_bumpedShellCoord δ φ v)
    p ∉ v0ModelOuterSlab ∧ p ∉ Set.range swarmModelMeridianB.core := by
  intro p
  have hv_54 : ‖v‖ < 5 / 4 := hv_lt.trans_le (min_le_left _ _)
  have hv_2e : ‖v‖ < 1 + 2 * ε_s := hv_lt.trans_le (min_le_right _ _)
  have hv0 : |v 0| < 5 / 4 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt hv_54
  have hv1 : |v 1| < 5 / 4 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt hv_54
  set t := cdxUltra25_bumpedAngle δ v; set θ := rotAngle2D t torusBaseE0
  have hθ : ‖θ‖ = 1 := by dsimp only [θ]; rw [norm_rotAngle2D, norm_torusBaseE0]
  have hkey : ∀ s : ℝ, |s| ≤ 1 / 8 →
      euc4FstCLM p ≠ (63 / 64 : ℝ) • rotAngle2D (swarmShiftAngle s) torusBaseE0 := by
    intro s hs hEq
    have hfs := outCor_parTorus_fst_snd sgnV1 α ρ hθ hφ hv0 hv1
    have hw1_ge := (outCor_parTorus_snd_lt_fst sgnV1 hα0 hα200 hρ0 hρ8 hθ hφ hv0 hv1).1
    set vf := swarmParFlipV1 sgnV1 v; set w := normalStripMap α ρ vf
    have hp_def : p = swarmParTorusMap sgnV1 α ρ (torusThickMap θ φ v) := rfl
    have hfst_n : ‖euc4FstCLM p‖ = 1 + (w 0 + w 1) / 64 := by rw [hp_def]; exact hfs.2.1
    have hfst_eq : euc4FstCLM p = swarmAngleShift2D ((1 + (w 0 + w 1) / 64) •
        (-swarmNarrowPinchMap (thetaPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv θ))) := by
      rw [hp_def]; exact hfs.1
    have hnorm_eq : ‖euc4FstCLM p‖ = 63 / 64 := by
      rw [hEq, norm_smul, Real.norm_of_nonneg (by norm_num), norm_rotAngle2D, norm_torusBaseE0, mul_one]
    by_cases hy : |v 1| ≤ 1 / 2
    · have hvf1 : |vf 1| ≤ 1 / 2 := by dsimp only [vf]; rw [swarmParFlipV1_apply1]; split_ifs <;> simpa using hy
      have hsd : stripDeriv (vf 1) = (Real.sqrt (1 - (vf 1) ^ 2))⁻¹ := stripDeriv_eq_arcsin_deriv hvf1
      have hvf_sq : (vf 0) ^ 2 + (vf 1) ^ 2 = ‖v‖ ^ 2 := by
        have hnv : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        have h0 : vf 0 = v 0 := swarmParFlipV1_apply0 sgnV1 v
        have h1 : (vf 1) ^ 2 = (v 1) ^ 2 := by dsimp only [vf]; rw [swarmParFlipV1_apply1]; split_ifs <;> ring
        rw [h0, hnv, h1]
      have hden : (3 / 4 : ℝ) ≤ 1 - (vf 1) ^ 2 := by
        have : (vf 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (vf 1)]
        linarith
      have hnv2 : ‖v‖ ^ 2 < (1 + 2 * ε_s) ^ 2 := by nlinarith [norm_nonneg v]
      have hprod_sq : (vf 0 * stripDeriv (vf 1)) ^ 2 < (1 + 4 * ε_s) ^ 2 := by
        rw [mul_pow, hsd, inv_pow, Real.sq_sqrt (by linarith), ← div_eq_mul_inv, div_lt_iff₀ (by linarith)]
        have h_lhs : (vf 0) ^ 2 < (1 - (vf 1) ^ 2) + (4 * ε_s + 4 * ε_s ^ 2) := by linarith
        have h_rhs : (1 - (vf 1) ^ 2) + (3 / 4 : ℝ) * (8 * ε_s + 16 * ε_s ^ 2) ≤
            (1 + 4 * ε_s) ^ 2 * (1 - (vf 1) ^ 2) := by nlinarith
        nlinarith
      have hprod_abs : |vf 0 * stripDeriv (vf 1)| < 1 + 4 * ε_s := by
        have h1 : |vf 0 * stripDeriv (vf 1)| ^ 2 < (1 + 4 * ε_s) ^ 2 := by rwa [sq_abs]
        nlinarith [abs_nonneg (vf 0 * stripDeriv (vf 1))]
      have hw0_ge : -(1 + 4 * ε_s) ≤ w 0 := by
        change -(1 + 4 * ε_s) ≤ vf 0 * Real.cos (α + ρ * stripAngle (vf 1)) * stripDeriv (vf 1)
        have habs : |vf 0 * Real.cos (α + ρ * stripAngle (vf 1)) * stripDeriv (vf 1)| ≤ 1 + 4 * ε_s := by
          rw [show vf 0 * Real.cos (α + ρ * stripAngle (vf 1)) * stripDeriv (vf 1) =
              (vf 0 * stripDeriv (vf 1)) * Real.cos (α + ρ * stripAngle (vf 1)) by ring, abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hprod_abs.le
        exact (abs_le.mp habs).1
      linarith
    · have hT : t = -Real.pi / 2 + 1 / 8 + δ := by
        dsimp only [t, cdxUltra25_bumpedAngle]; rw [cdxUltra25_angleBump_one (le_of_not_ge hy), mul_one]; ring
      have ht_lo : -Real.pi / 2 ≤ t := by rw [hT]; linarith [(abs_le.mp hδ).1]
      have ht_hi : t ≤ 0 := by rw [hT]; linarith [(abs_le.mp hδ).2, Real.two_le_pi]
      have hrhs : (63 / 64 : ℝ) • rotAngle2D (swarmShiftAngle s) torusBaseE0 =
          swarmAngleShift2D ((63 / 64 : ℝ) • rotAngle2D s torusBaseE0) :=
        (swarmAngleShift2D_smul_rotBase (by norm_num : (0 : ℝ) < 63 / 64) s).symm
      have hr1_eq : 1 + (w 0 + w 1) / 64 = 63 / 64 := by linarith
      have hlhs_ne : (1 + (w 0 + w 1) / 64) • (-swarmNarrowPinchMap (thetaPinchScale ρ vf)
          (swarmPuncDiskDiffeo2D.toEquiv θ)) ≠ 0 := by
        rw [hr1_eq]; exact smul_ne_zero (by norm_num) (neg_ne_zero.mpr (norm_pos_iff.mp
          (by rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hθ]; norm_num)))
      have hrhs_ne : (63 / 64 : ℝ) • rotAngle2D s torusBaseE0 ≠ 0 :=
        smul_ne_zero (by norm_num) (norm_pos_iff.mp (by rw [norm_rotAngle2D, norm_torusBaseE0]; norm_num))
      have hvec := swarmAngleShift2D_injOn hlhs_ne hrhs_ne (hfst_eq.symm.trans (hEq.trans hrhs))
      rw [hr1_eq] at hvec
      have hneg := smul_right_injective (Euc 2) (by norm_num : (63 / 64 : ℝ) ≠ 0) hvec
      have hθs : swarmNarrowPinchMap (thetaPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv θ) =
          rotAngle2D s torusAntiE0 := by
        rw [neg_eq_iff_eq_neg.mp hneg]; ext i; fin_cases i <;> simp [rotAngle2D_torusBaseE0, rotAngle2D_torusAntiE0]
      have htb := thetaPinchScale_bounds hρ0 (by linarith) vf
      exact r2b_parTorus_theta_not_in_wall_of_neg_quad (by linarith [htb.1]) htb.2 ht_lo ht_hi (by linarith) hθs
  constructor
  · rintro ⟨q, hq, hEq⟩
    have hs : |(q.2 : Euc 2) 0 / 8| ≤ 1 / 8 := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (q.2 : Euc 2) (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.2.2)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
    refine hkey ((q.2 : Euc 2) 0 / 8) hs ?_
    rw [← hEq]; change (euc4ToEuc2Prod (swarmMeridianBExt (handleToEuc4 q))).1 = _; unfold swarmMeridianBExt
    simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, hq.2, zero_div, Real.cos_zero, Real.sin_zero]; norm_num
  · intro hB; rw [swarmModelMeridianB_core_range] at hB
    refine hkey 0 (by norm_num) ?_
    change (euc4ToEuc2Prod p).1 = _; rw [hB.1, swarmShiftAngle_zero]; unfold swarmMeridianNormalB; norm_num

section LiftedCaseAUpgrade
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}

private lemma outCor_meridianA_core_subset_ball2 : Set.range swarmModelMeridianA.core ⊆ Metric.ball (0 : Euc4) 2 := by
  intro z hz; rw [swarmModelMeridianA_core_range] at hz; rw [mem_ball_zero_iff]
  have h2 : ‖euc4SndCLM z‖ = 65 / 64 := by
    change ‖(euc4ToEuc2Prod z).2‖ = _; rw [hz.2]; unfold swarmMeridianNormalA
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_rotAngle2D, norm_torusBaseE0, mul_one]; norm_num
  have h1 : ‖euc4FstCLM z‖ ≤ 65 / 64 := by have h : ‖euc4FstCLM z‖ ≤ swarmMeridianRadiusA := hz.1; unfold swarmMeridianRadiusA at h; linarith
  nlinarith [v0_euc4_norm_sq_split z, norm_nonneg z, norm_nonneg (euc4FstCLM z)]

private lemma outCor_meridianB_core_subset_ball2 : Set.range swarmModelMeridianB.core ⊆ Metric.ball (0 : Euc4) 2 := by
  intro z hz; rw [swarmModelMeridianB_core_range] at hz; rw [mem_ball_zero_iff]
  have h1 : ‖euc4FstCLM z‖ = 63 / 64 := by
    change ‖(euc4ToEuc2Prod z).1‖ = _; rw [hz.1]; unfold swarmMeridianNormalB
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_rotAngle2D, norm_torusBaseE0, mul_one]; norm_num
  have h2 : ‖euc4SndCLM z‖ ≤ 63 / 64 := by have h : ‖euc4SndCLM z‖ ≤ swarmMeridianRadiusB := hz.2; unfold swarmMeridianRadiusB at h; linarith
  nlinarith [v0_euc4_norm_sq_split z, norm_nonneg z, norm_nonneg (euc4SndCLM z)]

/-- **Complete Obstacle-Clearance Upgrade for Genuine `T₁`-Linking Case-A Shell (`cdxUltra25_bumpedPinchedA`)**:
Upgrades `CdxUltra25_08.cdxUltra25_exists_bumpedPinchedA_lift` with full avoidance of ALL
`SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l`, lifted `v0ModelArchedCrescent`, lifted
`swarmModelMeridianA.core`, and lifted `swarmModelMeridianB.core` across EVERY corner label `l`! -/
theorem outCor_exists_bumpedPinchedA_full_clear
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun m l : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart m).chart.imgBall (Qv.Q.cornerChart l).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1) (hExt : V0Stage1ExtClear S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hpar : S1.isParTorus k j) :
    ∃ a : ℝ, 0 < a ∧
      ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ}, S2BShellParams τ φ s ε_s ε_t0 ε_t1 → ∀ (sgn : Bool),
        |τ| + (5 / 4 : ℝ) * ε_t1 ≤ 1 / 16 → ε_s < a →
        let S := cdxUltra25_bumpedPinchedA τ φ s ε_s ε_t0 ε_t1 sgn
        let G := (S1.t k).torusMap j ∘ S
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G swarmParTorusOpenDom ∧
        (∀ z ∈ swarmParTorusOpenDom, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z)) ∧
        Set.InjOn G swarmParTorusOpenDom ∧ Disjoint (G '' swarmParTorusOpenDom) (v6StepDKbB Qv) ∧
        Disjoint (G '' swarmParTorusOpenDom) ((S1.t k).torusMap j '' modelPuncturedTorus4D) ∧
        HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (G '' swarmParTorusOpenDom) ∧
        HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill) (G '' swarmParTorusOpenDom) ∧
        (∀ l, Disjoint (G '' swarmParTorusOpenDom) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l)) ∧
        (∀ l, Disjoint (G '' swarmParTorusOpenDom) ((Qv.Q.cornerChart l).chart.scaledEmbed '' v0ModelArchedCrescent)) ∧
        (∀ l, Disjoint (G '' swarmParTorusOpenDom) ((Qv.Q.cornerChart l).chart.scaledEmbed '' Set.range swarmModelMeridianA.core)) ∧
        (∀ l, Disjoint (G '' swarmParTorusOpenDom) ((Qv.Q.cornerChart l).chart.scaledEmbed '' Set.range swarmModelMeridianB.core)) := by
  obtain ⟨a₀, ha₀, hbase⟩ := cdxUltra25_exists_bumpedPinchedA_lift Qv hLift hCorner_pw S1 hKind hExt k j hpar
  have hKd := hKind k j; have hEx := hExt k j
  cases hk : S1.kind k j with
  | localFill => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar
  | parallelTorus m sgnV1 α ρ hα hρ0 hρ hA hB =>
    rw [hk] at hKd hEx
    obtain ⟨hα0, hα200, hρ8, _, _⟩ := hKd; obtain ⟨ε_ext, hε_ext, hEq_ext⟩ := hEx
    refine ⟨min (min a₀ (α / 16)) (ε_ext / 2), lt_min (lt_min ha₀ (by linarith)) (half_pos hε_ext), ?_⟩
    intro τ φ s ε_s ε_t0 ε_t1 hp sgn hτ hsmall; dsimp only
    have h1 := hbase hp sgn hτ (hsmall.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have hεa : ε_s ≤ α / 16 := (hsmall.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
    have h2e : 2 * ε_s < ε_ext := by linarith [hsmall.trans_le (min_le_right _ _)]
    have hB4 {z : Euc4} (hz : z ∈ Metric.ball (0 : Euc4) 2) : z ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz)
    have hpt (z : Euc4) (hz : z ∈ swarmParTorusOpenDom) :
        ∃ p ∈ Metric.ball (0 : Euc4) 2,
          ((S1.t k).torusMap j (cdxUltra25_bumpedPinchedA τ φ s ε_s ε_t0 ε_t1 sgn z)) =
            (Qv.Q.cornerChart m).chart.scaledEmbed p ∧ p ∉ v0ModelNeckAndSlab ∧
          p ∉ v0ModelArchedCrescent ∧ p ∉ Set.range swarmModelMeridianA.core ∧ p ∉ Set.range swarmModelMeridianB.core := by
      obtain ⟨δ, Φ, v, hδ, hv1, hv2, hrepr⟩ := cdxUltra25_bumpedPinchedA_repr hp sgn hτ hz
      have hv_lt : ‖v‖ < min (5 / 4) (1 + 2 * ε_s) := lt_min (by linarith [hv2, hp.hεs_le]) hv2
      have hv_54 : ‖v‖ < 5 / 4 := hv_lt.trans_le (min_le_left _ _)
      have hv0 : |v 0| < 5 / 4 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt hv_54
      have hv1' : |v 1| < 5 / 4 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt hv_54
      let θ : BoundaryS1 := ⟨rotAngle2D (cdxUltra25_bumpedAngle δ v) torusBaseE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
      have hExPt := hEq_ext θ Φ v (cdxUltra25_bumpedAngle_exterior hδ Φ.1 v) (by linarith)
      have hball := (v0_cliffRhoSq_swarmParTorusMap sgnV1 hα hρ0 hρ
        (norm_eq_one_of_boundaryS1 θ) (norm_eq_one_of_boundaryS1 Φ) hv0 hv1').2
      have h3 := outCor_parTorus_disj_exactNeck_crescent_MAcore sgnV1 hα0 hα200 hρ0 hρ8
        (norm_eq_one_of_boundaryS1 θ) (norm_eq_one_of_boundaryS1 Φ) hv0 hv1'
      have h2 := outCor_bumpedShellCoord_disj_outerSlab_MBcore sgnV1 hα0 hα200 hρ0 hρ8
        hδ hp.hεs0 hεa (norm_eq_one_of_boundaryS1 Φ) hv1 hv_lt
      exact ⟨swarmParTorusMap sgnV1 α ρ (cdxUltra25_bumpedShellCoord δ Φ.1 v), hball,
        by rw [hrepr]; exact hExPt.2.trans (by rw [(SwarmV5.swarmLiftParTorus Qv hLift m sgnV1 hα hρ0 hρ).torusMap_eq]; rfl),
        fun h => h.elim h3.1 h2.1, h3.2.1, h3.2.2, h2.2⟩
    have hDisjModel (T : Set Euc4) (hTball : T ⊆ Metric.ball (0 : Euc4) 2)
        (hTclear : ∀ z ∈ swarmParTorusOpenDom, ∀ p ∈ Metric.ball (0 : Euc4) 2,
          ((S1.t k).torusMap j (cdxUltra25_bumpedPinchedA τ φ s ε_s ε_t0 ε_t1 sgn z)) =
            (Qv.Q.cornerChart m).chart.scaledEmbed p → p ∉ T) :
        ∀ l, Disjoint (((S1.t k).torusMap j ∘ cdxUltra25_bumpedPinchedA τ φ s ε_s ε_t0 ε_t1 sgn) '' swarmParTorusOpenDom)
          ((Qv.Q.cornerChart l).chart.scaledEmbed '' T) := fun l => by
      rw [Set.disjoint_left]; rintro x ⟨z, hz, rfl⟩ ⟨w, hw, hweq⟩
      obtain ⟨p, hpball, hpeq, _, _, _, _⟩ := hpt z hz
      by_cases hlm : l = m
      · subst l
        have hpw := (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
          (hB4 (hTball hw)) (hB4 hpball) (hweq.trans hpeq)
        exact hTclear z hz p hpball hpeq (hpw ▸ hw)
      · exact Set.disjoint_left.mp (hCorner_pw (Ne.symm hlm))
          ((Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le ⟨p, hB4 hpball, rfl⟩)
          ((Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le ⟨w, hB4 (hTball hw), hweq.trans hpeq⟩)
    have hUniq (z : Euc4) (hz : z ∈ swarmParTorusOpenDom) (p : Euc4) (hpball : p ∈ Metric.ball (0 : Euc4) 2)
        (hpeq : (S1.t k).torusMap j (cdxUltra25_bumpedPinchedA τ φ s ε_s ε_t0 ε_t1 sgn z) = (Qv.Q.cornerChart m).chart.scaledEmbed p) :
        p ∉ v0ModelNeckAndSlab ∧ p ∉ v0ModelArchedCrescent ∧
        p ∉ Set.range swarmModelMeridianA.core ∧ p ∉ Set.range swarmModelMeridianB.core := by
      obtain ⟨p', hp'b, hp'eq, hcl⟩ := hpt z hz
      have := (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
        (hB4 hpball) (hB4 hp'b) (hpeq.symm.trans hp'eq)
      rwa [this]
    refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2, ?_,
      hDisjModel v0ModelArchedCrescent (fun _ hw => (v0ModelArchedCrescent_bounds hw).2.2.2.2.2.1)
        (fun z hz p hpball hpeq => (hUniq z hz p hpball hpeq).2.1),
      hDisjModel (Set.range swarmModelMeridianA.core) outCor_meridianA_core_subset_ball2
        (fun z hz p hpball hpeq => (hUniq z hz p hpball hpeq).2.2.1),
      hDisjModel (Set.range swarmModelMeridianB.core) outCor_meridianB_core_subset_ball2
        (fun z hz p hpball hpeq => (hUniq z hz p hpball hpeq).2.2.2)⟩
    intro l
    have hsub : SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l ⊆ (Qv.Q.cornerChart l).chart.scaledEmbed '' v0ModelNeckAndSlab := by
      rintro _ (⟨u, hu, rfl⟩ | ⟨w, hw, rfl⟩); exact ⟨_, Or.inl ⟨u, hu, rfl⟩, rfl⟩; exact ⟨w, Or.inr hw, rfl⟩
    exact (hDisjModel v0ModelNeckAndSlab (fun _ hw => v0ModelNeckAndSlab_subset_ball2 hw)
      (fun z hz p hpball hpeq => (hUniq z hz p hpball hpeq).1) l).mono_right hsub

end LiftedCaseAUpgrade
end CaseAFullClearUpgrade

#print axioms outCorPocketShift_embedding
#print axioms outCorPocketShift_clear_4d
#print axioms outCorExtShellMap_embedding
#print axioms outCorExtShellMap_disj_of_eps_sep
#print axioms outCorExtShellMap_lift_clear
#print axioms outCor_parTorus_fst_snd
#print axioms outCor_parTorus_snd_lt_fst
#print axioms outCor_parTorus_disj_exactNeck_crescent_MAcore
#print axioms outCor_bumpedShellCoord_disj_outerSlab_MBcore
#print axioms outCor_exists_bumpedPinchedA_full_clear

end Poincare4DModern.Core
