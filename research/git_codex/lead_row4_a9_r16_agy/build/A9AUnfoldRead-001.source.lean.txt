import A9AUnfoldProfile
import GPLRow3InwardRoundingRead

/-!
# A9AUnfoldRead: Unified C^∞ rank-2 read across seam and radius-7/8 cut-off (T2, part 2)

Defines `unfoldedRoundingRead β δ b : ℝ × ℝ → ℂ × ℂ`, proves it is `C^∞`, agrees identically
with `inwardRoundingRead` for `s ≤ 1/7`, lands in `row3InwardStrip` for `s ≤ 1/3`, and has
injective full real derivative (rank 2) at EVERY `(θ, s)` with `s ≤ 1/3` (including `s = 0`
and the radius-7/8 cut-off `s = 1/7`). Also gives the inward-scaled variant `pushedRoundingRead`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.A9A
open Set Metric Topology
open scoped ContDiff
open Poincare4D.Thm51Rows34

/-- Unified `C^∞` read in `ℂ × ℂ` covering the torus side (`s ≤ 0`), the one-sided rounding
band (`0 ≤ s ≤ δ ≤ 1/7`), the cut-off `s = 1/7` (`ρ = 7/8`), and the unfolded cap collar
(`1/7 ≤ s ≤ 1/3`, i.e., `3/4 ≤ ρ ≤ 7/8`). -/
def unfoldedRoundingRead (β : S1) (δ : ℝ) (b : Bool) (p : ℝ × ℝ) : ℂ × ℂ :=
  let v := inwardPositive δ p.2
  let ρ := (1 + v)⁻¹
  (unfoldR1 ρ • (Circle.exp p.1 : ℂ),
   unfoldR2 ρ • (compressionPhase β (roundingAngle b p.2 v) : ℂ))

private theorem circleRead_smooth : ContDiff ℝ ∞ (fun θ : ℝ => (Circle.exp θ : ℂ)) := by
  simp only [Circle.coe_exp]
  exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

private theorem phaseRead_smooth (β : S1) :
    ContDiff ℝ ∞ (fun α : ℝ => (compressionPhase β α : ℂ)) :=
  contDiff_const.mul (circleRead_smooth.comp (contDiff_const.mul contDiff_id))

theorem unfoldedRoundingRead_smooth (β : S1) {δ : ℝ} (hδ : 0 < δ) (b : Bool) :
    ContDiff ℝ ∞ (unfoldedRoundingRead β δ b) := by
  have hV : ContDiff ℝ ∞ (fun p : ℝ × ℝ => inwardPositive δ p.2) :=
    (inwardPositive_smooth δ).comp contDiff_snd
  have hρ : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (1 + inwardPositive δ p.2)⁻¹) :=
    (contDiff_const.add hV).inv fun p => ne_of_gt (by linarith [(inwardPositive_bounds (s := p.2) hδ).1])
  have hA : ContDiff ℝ ∞ (fun p : ℝ × ℝ => roundingAngle b p.2 (inwardPositive δ p.2)) :=
    contDiff_const.mul ((contDiff_snd.sub hV).div_const 2)
  exact ((unfoldR1_smooth.comp hρ).smul (circleRead_smooth.comp contDiff_fst)).prodMk
    ((unfoldR2_smooth.comp hρ).smul ((phaseRead_smooth β).comp hA))

theorem unfoldedRoundingRead_eq_inward (β : S1) {δ : ℝ} (hδ : 0 < δ) (b : Bool)
    (θ : ℝ) {s : ℝ} (hs : s ≤ 1 / 7) :
    unfoldedRoundingRead β δ b (θ, s) = inwardRoundingRead β δ b (θ, s) := by
  have hv := inwardPositive_bounds (s := s) hδ
  have hv_le : inwardPositive δ s ≤ 1 / 7 := hv.2.trans (max_le hs (by norm_num))
  have hpos : 0 < 1 + inwardPositive δ s := by linarith [hv.1]
  have hρ : (7 : ℝ) / 8 ≤ (1 + inwardPositive δ s)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 7 / 8) hpos]; linarith
  unfold unfoldedRoundingRead inwardRoundingRead
  dsimp only
  rw [unfoldR1_outer hρ, unfoldR2_outer hρ, one_smul]

theorem unfoldedRoundingRead_mem_strip (β : S1) {δ : ℝ} (hδ : 0 < δ) (b : Bool)
    (θ : ℝ) {s : ℝ} (hs : s ≤ 1 / 3) :
    unfoldedRoundingRead β δ b (θ, s) ∈ row3InwardStrip := by
  have hv := inwardPositive_bounds (s := s) hδ
  have hv_le : inwardPositive δ s ≤ 1 / 3 := hv.2.trans (max_le hs (by norm_num))
  have hpos : 0 < 1 + inwardPositive δ s := by linarith [hv.1]
  have hρlo : (3 : ℝ) / 4 ≤ (1 + inwardPositive δ s)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 3 / 4) hpos]; linarith
  have hρhi : (1 + inwardPositive δ s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [hv.1])
  have h1 := unfoldR1_bounds hρlo hρhi
  have h2 := unfoldR2_bounds hρlo
  have h1pos : 0 < unfoldR1 (1 + inwardPositive δ s)⁻¹ := by linarith
  have h2pos : 0 < unfoldR2 (1 + inwardPositive δ s)⁻¹ := by linarith
  let u := Circle.exp θ
  let w := compressionPhase β (roundingAngle b s (inwardPositive δ s))
  have hu := mem_sphere_zero_iff_norm.mp u.property
  have hw := mem_sphere_zero_iff_norm.mp w.property
  change ‖unfoldR1 _ • (u : ℂ)‖ ≤ 1 ∧ ‖unfoldR2 _ • (w : ℂ)‖ ≤ 4 / 3 ∧
    unfoldR1 _ • (u : ℂ) ≠ 0 ∧ unfoldR2 _ • (w : ℂ) ≠ 0
  refine ⟨?_, ?_, smul_ne_zero h1pos.ne' (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)),
      smul_ne_zero h2pos.ne' (norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero))⟩
  · rw [norm_smul, Real.norm_of_nonneg h1pos.le, hu, mul_one]; exact h1.2
  · rw [norm_smul, Real.norm_of_nonneg h2pos.le, hw, mul_one]; linarith [h2.2]

private theorem circleRead_hasDerivAt (θ : ℝ) :
    HasDerivAt (fun x : ℝ => (Circle.exp x : ℂ)) ((Circle.exp θ : ℂ) * Complex.I) θ := by
  simpa only [Circle.coe_exp, id, Function.comp_def, one_mul] using
    (((Complex.hasDerivAt_exp ((θ : ℂ) * Complex.I)).comp (θ : ℂ)
      ((hasDerivAt_id (θ : ℂ)).mul_const Complex.I)).comp_ofReal)

private theorem complex_unit_orthog (u : S1) (a b : ℝ)
    (h : a • (u : ℂ) + b • ((u : ℂ) * Complex.I) = 0) : a = 0 ∧ b = 0 := by
  have hu : (u : ℂ) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp u.property]; exact one_ne_zero)
  have hfac : (u : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I) = 0 := by
    convert h using 1; simp [Complex.real_smul]; ring
  have h0 : (a : ℂ) + (b : ℂ) * Complex.I = 0 := (mul_eq_zero.mp hfac).resolve_left hu
  exact ⟨by simpa using congrArg Complex.re h0, by simpa using congrArg Complex.im h0⟩

/-- **Verified rank two everywhere on `s ≤ 1/3`**, including across the seam `s = 0` AND
across the radius-7/8 cap cut-off `s = 1/7` AND throughout the unfolded cap collar `[1/7, 1/3]`. -/
theorem unfoldedRoundingRead_rank_two (β : S1) {δ : ℝ} (hδ : 0 < δ) (hw : δ ≤ 1 / 7)
    (b : Bool) (θ : ℝ) {s : ℝ} (hs : s ≤ 1 / 3) :
    Function.Injective (fderiv ℝ (unfoldedRoundingRead β δ b) (θ, s)) := by
  let V : ℝ → ℝ := inwardPositive δ
  let ρf : ℝ → ℝ := fun z => (1 + V z)⁻¹
  let R1 : ℝ → ℝ := fun z => unfoldR1 (ρf z)
  let R2 : ℝ → ℝ := fun z => unfoldR2 (ρf z)
  let αf : ℝ → ℝ := fun z => roundingAngle b z (V z)
  let wf : ℝ → ℂ := fun z => (compressionPhase β (αf z) : ℂ)
  have hV_diff : DifferentiableAt ℝ V s := (inwardPositive_smooth δ).differentiable (by simp) s
  have hV_pos : 0 < 1 + V s := by linarith [(inwardPositive_bounds (s := s) hδ).1]
  have hρ_hd : HasDerivAt ρf (-(deriv V s) / (1 + V s) ^ 2) s :=
    (hV_diff.hasDerivAt.const_add 1).inv hV_pos.ne'
  have hR1_hd : HasDerivAt R1 (deriv R1 s) s :=
    ((unfoldR1_smooth.differentiable (by simp) _).hasDerivAt.comp s hρ_hd).differentiableAt.hasDerivAt
  have hR2_hd : HasDerivAt R2 (deriv R2 s) s :=
    ((unfoldR2_smooth.differentiable (by simp) _).hasDerivAt.comp s hρ_hd).differentiableAt.hasDerivAt
  have hα_hd : HasDerivAt αf ((if b then (1 : ℝ) else -1) * ((1 - deriv V s) / 2)) s := by
    have h := (((hasDerivAt_id s).sub hV_diff.hasDerivAt).div_const 2).const_mul (if b then (1 : ℝ) else -1)
    exact h
  have hw_hd : HasDerivAt wf ((2 * Real.pi * deriv αf s) • (wf s * Complex.I)) s := by
    have hd := circleRead_hasDerivAt (2 * Real.pi * αf s)
    have hcomp := (hd.scomp s (hα_hd.const_mul (2 * Real.pi))).const_mul (β : ℂ)
    rw [hα_hd.deriv]
    convert hcomp using 1
    · funext z; rfl
    · simp only [wf, compressionPhase, Complex.real_smul]; ring
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  let B := ContinuousLinearMap.snd ℝ ℝ ℝ
  let u : S1 := Circle.exp θ
  let w0 : S1 := compressionPhase β (αf s)
  have hfirst : HasFDerivAt (fun p : ℝ × ℝ => R1 p.2 • (Circle.exp p.1 : ℂ))
      ((B.smulRight (deriv R1 s • (u : ℂ))) + (A.smulRight (R1 s • ((u : ℂ) * Complex.I)))) (θ, s) := by
    have h1 := (hR1_hd.comp_hasFDerivAt (θ, s) B.hasFDerivAt).smul
      ((circleRead_hasDerivAt θ).hasFDerivAt.comp (θ, s) A.hasFDerivAt)
    convert h1 using 1
    · rfl
    · apply ContinuousLinearMap.ext
      rintro ⟨dx, dy⟩
      simp [A, B, u, Complex.real_smul]
      ring
  have hsecond : HasFDerivAt (fun p : ℝ × ℝ => R2 p.2 • wf p.2)
      (B.smulRight (deriv R2 s • (w0 : ℂ) + (R2 s * (2 * Real.pi * deriv αf s)) • ((w0 : ℂ) * Complex.I)))
      (θ, s) := by
    have h2 := (hR2_hd.smul hw_hd).hasFDerivAt.comp (θ, s) B.hasFDerivAt
    convert h2 using 1
    · rfl
    · apply ContinuousLinearMap.ext
      rintro ⟨dx, dy⟩
      simp [B, w0, wf, Complex.real_smul]
      ring
  have hd : fderiv ℝ (unfoldedRoundingRead β δ b) (θ, s) =
      ((B.smulRight (deriv R1 s • (u : ℂ)) + A.smulRight (R1 s • ((u : ℂ) * Complex.I))).prod
        (B.smulRight (deriv R2 s • (w0 : ℂ) + (R2 s * (2 * Real.pi * deriv αf s)) • ((w0 : ℂ) * Complex.I)))) :=
    (hfirst.prodMk hsecond).fderiv
  have hv := inwardPositive_bounds (s := s) hδ
  have hρlo : (3 : ℝ) / 4 ≤ ρf s := by
    rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 3 / 4) hV_pos]
    linarith [hv.2.trans (max_le hs (by norm_num))]
  have hρhi : ρf s ≤ 1 := inv_le_one_of_one_le₀ (by linarith [hv.1])
  have hR1_pos : 0 < R1 s := by linarith [(unfoldR1_bounds hρlo hρhi).1]
  have hR2_pos : 0 < R2 s := by linarith [(unfoldR2_bounds hρlo).1]
  have htrans : deriv R1 s ≠ 0 ∨ deriv R2 s ≠ 0 ∨ deriv αf s ≠ 0 := by
    by_cases hle : s ≤ 1 / 7
    · have hEqR1 : EqOn R1 ρf (Iic (1 / 7)) := by
        intro z hz
        have hzv := inwardPositive_bounds (s := z) hδ
        have hzp : 0 < 1 + V z := by linarith [hzv.1]
        have hzρ : (7 : ℝ) / 8 ≤ ρf z := by
          rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 7 / 8) hzp]
          linarith [hzv.2.trans (max_le hz (by norm_num))]
        exact unfoldR1_outer hzρ
      have hR1_val : deriv R1 s = -(deriv V s) / (1 + V s) ^ 2 :=
        deriv_eq_of_eqOn hR1_hd.differentiableAt hρ_hd (mem_Iic.mpr hle)
          (uniqueDiffOn_Iic (1 / 7 : ℝ) s hle) hEqR1
      by_cases hv0 : deriv V s = 0
      · right; right; rw [hα_hd.deriv, hv0]; cases b <;> norm_num
      · left; rw [hR1_val]; exact div_ne_zero (neg_ne_zero.mpr hv0) (pow_ne_zero 2 hV_pos.ne')
    · push_neg at hle
      have hEqV : EqOn V id (Ici (1 / 7)) := by
        intro z hz
        have hzd : 1 ≤ z / δ := (le_div_iff₀ hδ).mpr (by linarith [mem_Ici.mp hz])
        change z * Real.smoothTransition (z / δ) = z
        rw [Real.smoothTransition.one_of_one_le hzd, mul_one]
      have hVs : deriv V s = 1 :=
        deriv_eq_of_eqOn hV_diff (hasDerivAt_id s) (mem_Ici.mpr hle.le)
          (uniqueDiffOn_Ici (1 / 7 : ℝ) s hle.le) hEqV
      have hρ_ne : deriv ρf s ≠ 0 := by
        rw [hρ_hd.deriv, hVs]; exact div_ne_zero (by norm_num) (pow_ne_zero 2 hV_pos.ne')
      have hR1c : deriv R1 s = deriv unfoldR1 (ρf s) * deriv ρf s :=
        ((unfoldR1_smooth.differentiable (by simp) _).hasDerivAt.comp s hρ_hd.differentiableAt.hasDerivAt).deriv
      have hR2c : deriv R2 s = deriv unfoldR2 (ρf s) * deriv ρf s :=
        ((unfoldR2_smooth.differentiable (by simp) _).hasDerivAt.comp s hρ_hd.differentiableAt.hasDerivAt).deriv
      rcases unfoldR12_deriv_ne_zero (ρf s) with hr | hr
      · left; rw [hR1c]; exact mul_ne_zero hr hρ_ne
      · right; left; rw [hR2c]; exact mul_ne_zero hr hρ_ne
  rw [hd]
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨x, y⟩ hxy
  have hfst : (y * deriv R1 s) • (u : ℂ) + (x * R1 s) • ((u : ℂ) * Complex.I) = 0 := by
    have h1 := congrArg Prod.fst hxy
    refine Eq.trans ?_ h1
    simp [A, B, Complex.real_smul]
    ring
  have hsnd : (y * deriv R2 s) • (w0 : ℂ) +
      (y * (R2 s * (2 * Real.pi * deriv αf s))) • ((w0 : ℂ) * Complex.I) = 0 := by
    have h2 := congrArg Prod.snd hxy
    refine Eq.trans ?_ h2
    simp [B, Complex.real_smul]
    ring
  obtain ⟨h1a, h1b⟩ := complex_unit_orthog u _ _ hfst
  obtain ⟨h2a, h2b⟩ := complex_unit_orthog w0 _ _ hsnd
  have hx : x = 0 := (mul_eq_zero.mp h1b).resolve_right hR1_pos.ne'
  have hy : y = 0 := by
    rcases htrans with h | h | h
    · exact (mul_eq_zero.mp h1a).resolve_right h
    · exact (mul_eq_zero.mp h2a).resolve_right h
    · exact (mul_eq_zero.mp h2b).resolve_right
        (mul_ne_zero hR2_pos.ne' (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') h))
  exact Prod.ext hx hy

/-- Radial inward scaling `z ↦ (r₀ • z.1, z.2)` as an ℝ-linear equivalence when `r₀ ≠ 0`. -/
def inwardPushLinear (r₀ : ℝ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  (r₀ • ContinuousLinearMap.fst ℝ ℂ ℂ).prod (ContinuousLinearMap.snd ℝ ℂ ℂ)

theorem inwardPushLinear_injective {r₀ : ℝ} (hr₀ : r₀ ≠ 0) :
    Function.Injective (inwardPushLinear r₀) := by
  intro x y h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp [inwardPushLinear] at h1 h2
  exact Prod.ext (h1.resolve_right hr₀) h2

/-- Inward-pushed smooth rank-2 read (lands strictly in `‖z.1‖ ≤ r₀ < 1`, inside `interior (Handle Q)`). -/
def pushedRoundingRead (r₀ : ℝ) (β : S1) (δ : ℝ) (b : Bool) (p : ℝ × ℝ) : ℂ × ℂ :=
  inwardPushLinear r₀ (unfoldedRoundingRead β δ b p)

theorem pushedRoundingRead_smooth (r₀ : ℝ) (β : S1) {δ : ℝ} (hδ : 0 < δ) (b : Bool) :
    ContDiff ℝ ∞ (pushedRoundingRead r₀ β δ b) :=
  (inwardPushLinear r₀).contDiff.comp (unfoldedRoundingRead_smooth β hδ b)

theorem pushedRoundingRead_rank_two {r₀ : ℝ} (hr₀ : r₀ ≠ 0) (β : S1) {δ : ℝ}
    (hδ : 0 < δ) (hw : δ ≤ 1 / 7) (b : Bool) (θ : ℝ) {s : ℝ} (hs : s ≤ 1 / 3) :
    Function.Injective (fderiv ℝ (pushedRoundingRead r₀ β δ b) (θ, s)) := by
  have hd : DifferentiableAt ℝ (unfoldedRoundingRead β δ b) (θ, s) :=
    (unfoldedRoundingRead_smooth β hδ b).differentiable (by simp) (θ, s)
  have hcomp : fderiv ℝ (pushedRoundingRead r₀ β δ b) (θ, s) =
      (inwardPushLinear r₀).comp (fderiv ℝ (unfoldedRoundingRead β δ b) (θ, s)) :=
    ((inwardPushLinear r₀).hasFDerivAt.comp (θ, s) hd.hasFDerivAt).fderiv
  rw [hcomp]
  exact (inwardPushLinear_injective hr₀).comp (unfoldedRoundingRead_rank_two β hδ hw b θ hs)

end Poincare4D.A9A
