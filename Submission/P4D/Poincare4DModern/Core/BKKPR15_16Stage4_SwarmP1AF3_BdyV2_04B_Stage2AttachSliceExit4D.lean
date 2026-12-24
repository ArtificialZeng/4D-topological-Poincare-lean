import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_04A_SignedTorusSliceChart4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Step C — Module BdyV2_04B: Signed Stage-2 Attaching-Slice Exit & Star-Shaped Pillar Avoidance
(`BKKPR15_16Stage4_SwarmP1AF3_BdyV2_04B_Stage2AttachSliceExit4D`)

Proves the unconditional 4D constant-radius attaching-slice exit theorem
`bdyV2_stage2_attach_slice_exit_4d` for **ANY** `(isB ancPos : Bool)`:
- `(isB = false, ancPos = false)`: `GA l j` along `basisA` at **`-s32cOrthoS1 = (0, -1)`**
  (100% disjoint from `v6StepDKbB Qv` via `R2B_05B2`!),
- `(isB = true, ancPos = true)`: `GB l j` along `basisB` at **`+s32cOrthoS1 = (0, +1)`**
  (with `|p_in 0|, |p_in 1| ≤ 3/20 < 1/5 = δ_x/2` AND exact IVT zero `(p_in (e^{iθ₀})) 0 = 0`!).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff InnerProductSpace Classical

section SignedAttachSliceHelpers

/-- Standard basis vectors in `Euc4`. -/
private def bdyV2E0 : Euc4 := WithLp.toLp 2 ![1, 0, 0, 0]
private def bdyV2E1 : Euc4 := WithLp.toLp 2 ![0, 1, 0, 0]
private def bdyV2E2 : Euc4 := WithLp.toLp 2 ![0, 0, 1, 0]
private def bdyV2E3 : Euc4 := WithLp.toLp 2 ![0, 0, 0, 1]

/-- Seam compact disc `{α = 0, t = 0, v₀² + v₁² ≤ 1}` in `Euc4`. -/
private def bdyV2SeamK0 : Set Euc4 :=
  {x : Euc4 | x 0 = 0 ∧ x 1 = 0 ∧ x 2 ^ 2 + x 3 ^ 2 ≤ 1}

private lemma bdyV2_euc4_proj_cd (i : Fin 4) : ContDiff ℝ ∞ (fun x : Euc4 => x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma bdyV2_euc4_dir_eq {f : Euc4 → Euc4} {x₀ e v : Euc4}
    (hfd : HasFDerivAt f (fderiv ℝ f x₀) x₀)
    (hd : HasDerivAt (fun r : ℝ => f (x₀ + r • e)) v 0) :
    fderiv ℝ f x₀ e = v := by
  have hg : HasDerivAt (fun r : ℝ => x₀ + r • e) e 0 := by
    have h1 : HasDerivAt (fun r : ℝ => r • e) ((1 : ℝ) • e) (0 : ℝ) :=
      (hasDerivAt_id (0 : ℝ)).smul_const e
    rw [one_smul] at h1
    exact h1.const_add x₀
  have hfd0 : HasFDerivAt f (fderiv ℝ f x₀) (x₀ + (0 : ℝ) • e) := by
    simpa [zero_smul, add_zero] using hfd
  exact (hfd0.comp_hasDerivAt (0 : ℝ) hg).unique hd

private lemma bdyV2_hasDerivAt_euc4_mk {f0 f1 f2 f3 : ℝ → ℝ} {d0 d1 d2 d3 t : ℝ}
    (h0 : HasDerivAt f0 d0 t) (h1 : HasDerivAt f1 d1 t)
    (h2 : HasDerivAt f2 d2 t) (h3 : HasDerivAt f3 d3 t) :
    HasDerivAt (fun r : ℝ => (WithLp.toLp 2 ![f0 r, f1 r, f2 r, f3 r] : Euc4))
      (WithLp.toLp 2 ![d0, d1, d2, d3]) t := by
  have hpi : HasDerivAt (fun r => fun i : Fin 4 => ![f0 r, f1 r, f2 r, f3 r] i)
      (fun i : Fin 4 => ![d0, d1, d2, d3] i) t :=
    hasDerivAt_pi.mpr fun i => by fin_cases i <;> assumption
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi

private lemma bdyV2_isCompact_seamK0 : IsCompact bdyV2SeamK0 := by
  have hcl : IsClosed bdyV2SeamK0 :=
    (isClosed_eq (bdyV2_euc4_proj_cd 0).continuous continuous_const).inter <|
    (isClosed_eq (bdyV2_euc4_proj_cd 1).continuous continuous_const).inter <|
    isClosed_le (((bdyV2_euc4_proj_cd 2).continuous.pow 2).add
      ((bdyV2_euc4_proj_cd 3).continuous.pow 2)) continuous_const
  refine (isCompact_closedBall (0 : Euc4) 1).of_isClosed_subset hcl fun x hx => ?_
  rw [mem_closedBall_zero_iff]
  have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]
  rw [hx.1, hx.2.1] at hsq; nlinarith [hx.2.2, norm_nonneg x]

private lemma bdyV2_mem_thickening_seamK0 {r α t v₀ v₁ : ℝ}
    (hα : |α| < r / 4) (ht : |t| < r / 4)
    (hv : ‖(WithLp.toLp 2 ![v₀, v₁] : Euc 2)‖ < 1 + r / 4) :
    WithLp.toLp 2 ![α, t, v₀, v₁] ∈ Metric.thickening r bdyV2SeamK0 := by
  have hr0 : 0 < r := by linarith [abs_nonneg α]
  let v : Euc 2 := WithLp.toLp 2 ![v₀, v₁]
  let v' : Euc 2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
  have hv'_n : ‖v'‖ ≤ 1 := by
    dsimp only [v']; split_ifs with h
    · exact h
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr fun hz => by rw [hz, norm_zero] at h; linarith)]
  have hv_diff : ‖v - v'‖ < r / 4 := by
    dsimp only [v']; split_ifs with h
    · rw [sub_self, norm_zero]; positivity
    · have hpos : 0 < ‖v‖ := by linarith
      rw [show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by rw [sub_smul, one_smul],
        norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ (le_of_not_ge h))),
        sub_mul, one_mul, inv_mul_cancel₀ hpos.ne']
      linarith
  let y : Euc4 := WithLp.toLp 2 ![0, 0, v' 0, v' 1]
  refine Metric.mem_thickening_iff.mpr ⟨y, ⟨by simp [y], by simp [y], ?_⟩, ?_⟩
  · have hsq : ‖v'‖ ^ 2 = v' 0 ^ 2 + v' 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    change v' 0 ^ 2 + v' 1 ^ 2 ≤ 1; nlinarith [norm_nonneg v']
  · rw [dist_eq_norm]
    have hsq : ‖(WithLp.toLp 2 ![α, t, v₀, v₁] : Euc4) - y‖ ^ 2 = α ^ 2 + t ^ 2 + ‖v - v'‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [y, v, Real.norm_eq_abs, sq_abs]; ring
    have hα2 : α ^ 2 ≤ (r / 4) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg α]
    have ht2 : t ^ 2 ≤ (r / 4) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
    have hv2 : ‖v - v'‖ ^ 2 ≤ (r / 4) ^ 2 := by nlinarith [norm_nonneg (v - v')]
    nlinarith [norm_nonneg ((WithLp.toLp 2 ![α, t, v₀, v₁] : Euc4) - y)]

private lemma bdyV2_open_bij_nhds_of_compact {H : Euc4 → Euc4} {U K : Set Euc4}
    (hU_open : IsOpen U) (hK_sub : K ⊆ U) (hH_cd : ContDiffOn ℝ ∞ H U)
    (hH_bij : ∀ x ∈ K, Function.Bijective (fderiv ℝ H x)) :
    ∃ U_b : Set Euc4, IsOpen U_b ∧ K ⊆ U_b ∧ U_b ⊆ U ∧
      ∀ y ∈ U_b, Function.Bijective (fderiv ℝ H y) := by
  have hH_dc : ContinuousOn (fderiv ℝ H) U := hH_cd.continuousOn_fderiv_of_isOpen hU_open (by simp)
  have hLoc : ∀ x ∈ K, ∃ r > 0, Metric.ball x r ⊆ U ∧
      ∀ y ∈ Metric.ball x r, Function.Bijective (fderiv ℝ H y) := fun x hx => by
    have hbx := hH_bij x hx
    let Ex : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ H x)
      (LinearMap.ker_eq_bot.mpr hbx.1) (LinearMap.range_eq_top.mpr hbx.2)
    let M0 : ℝ := ‖(Ex.symm : Euc4 →L[ℝ] Euc4)‖ + 1
    have hM0 : 0 < M0 := by dsimp only [M0]; positivity
    obtain ⟨r₁, hr₁0, hr₁⟩ := Metric.isOpen_iff.mp hU_open x (hK_sub hx)
    obtain ⟨r₂, hr₂0, hr₂⟩ := Metric.continuousAt_iff.mp
      (hH_dc.continuousAt (hU_open.mem_nhds (hK_sub hx))) (M0⁻¹ / 2) (by positivity)
    refine ⟨min r₁ r₂, lt_min hr₁0 hr₂0, (Metric.ball_subset_ball (min_le_left _ _)).trans hr₁,
      fun y hy => ?_⟩
    have hd : ‖fderiv ℝ H y - (Ex : Euc4 →L[ℝ] Euc4)‖ < M0⁻¹ / 2 := by
      have := hr₂ (Metric.ball_subset_ball (min_le_right _ _) hy)
      rw [dist_eq_norm] at this; exact this
    have hinj : Function.Injective (fderiv ℝ H y) := by
      rw [injective_iff_map_eq_zero]; intro w hw
      have h1 : w = (Ex.symm : Euc4 →L[ℝ] Euc4) ((Ex : Euc4 →L[ℝ] Euc4) w - fderiv ℝ H y w) := by
        rw [hw, sub_zero]; exact (Ex.symm_apply_apply w).symm
      have h2 : ‖w‖ ≤ ‖(Ex.symm : Euc4 →L[ℝ] Euc4)‖ *
          (‖fderiv ℝ H y - (Ex : Euc4 →L[ℝ] Euc4)‖ * ‖w‖) := by
        calc ‖w‖ = ‖(Ex.symm : Euc4 →L[ℝ] Euc4) ((Ex : Euc4 →L[ℝ] Euc4) w - fderiv ℝ H y w)‖ :=
              congrArg norm h1
          _ ≤ ‖(Ex.symm : Euc4 →L[ℝ] Euc4)‖ * ‖(Ex : Euc4 →L[ℝ] Euc4) w - fderiv ℝ H y w‖ :=
              ContinuousLinearMap.le_opNorm (Ex.symm : Euc4 →L[ℝ] Euc4) _
          _ = ‖(Ex.symm : Euc4 →L[ℝ] Euc4)‖ * ‖(fderiv ℝ H y - (Ex : Euc4 →L[ℝ] Euc4)) w‖ := by
              rw [sub_apply, norm_sub_rev]
          _ ≤ ‖(Ex.symm : Euc4 →L[ℝ] Euc4)‖ * (‖fderiv ℝ H y - (Ex : Euc4 →L[ℝ] Euc4)‖ * ‖w‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ w) (norm_nonneg _)
      have hprod : ‖(Ex.symm : Euc4 →L[ℝ] Euc4)‖ * ‖fderiv ℝ H y - (Ex : Euc4 →L[ℝ] Euc4)‖ ≤ 1 / 2 := by
        calc ‖(Ex.symm : Euc4 →L[ℝ] Euc4)‖ * ‖fderiv ℝ H y - (Ex : Euc4 →L[ℝ] Euc4)‖
            ≤ M0 * (M0⁻¹ / 2) := mul_le_mul (by dsimp only [M0]; linarith) hd.le (norm_nonneg _) hM0.le
          _ = 1 / 2 := by field_simp [hM0.ne']
      exact norm_le_zero_iff.mp (by nlinarith [norm_nonneg w])
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  refine ⟨⋃ x : K, Metric.ball x.1 (Classical.choose (hLoc x.1 x.2)),
    isOpen_iUnion fun _ => Metric.isOpen_ball,
    fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (Classical.choose_spec (hLoc x hx)).1⟩,
    Set.iUnion_subset fun x => (Classical.choose_spec (hLoc x.1 x.2)).2.1,
    fun y hy => by rcases Set.mem_iUnion.mp hy with ⟨x, hx⟩; exact (Classical.choose_spec (hLoc x.1 x.2)).2.2 y hx⟩

/-- Collar map `E_col ancPos ![α, t, v₀, v₁] = euc2ProdToEuc4 ((1 - t) • rotAngle2D α anc, ![v₀, v₁])`. -/
def bdyV2BaseCollarMap (ancPos : Bool) (x : Euc4) : Euc4 :=
  euc2ProdToEuc4
    ((1 - x 1) • rotAngle2D (x 0) (bdyV2Ortho ancPos).1,
     WithLp.toLp 2 ![x 2, x 3])

lemma bdyV2BaseCollarMap_contDiff (ancPos : Bool) : ContDiff ℝ ∞ (bdyV2BaseCollarMap ancPos) := by
  have hrot : ContDiff ℝ ∞ (fun x : Euc4 => rotAngle2D (x 0) (bdyV2Ortho ancPos).1) := by
    have hEq : (fun x : Euc4 => rotAngle2D (x 0) (bdyV2Ortho ancPos).1) =
        fun x => WithLp.toLp 2
          ![-(bdyV2AncSgn ancPos * Real.sin (x 0)), bdyV2AncSgn ancPos * Real.cos (x 0)] :=
      funext fun x => bdyV2_rotAngle2D_ortho ancPos (x 0)
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (contDiff_const.mul (Real.contDiff_sin.comp (bdyV2_euc4_proj_cd 0))).neg
    · exact contDiff_const.mul (Real.contDiff_cos.comp (bdyV2_euc4_proj_cd 0))
  have hv : ContDiff ℝ ∞ (fun x : Euc4 => (WithLp.toLp 2 ![x 2, x 3] : Euc 2)) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp <| contDiff_pi.mpr fun i => by
      fin_cases i
      · exact bdyV2_euc4_proj_cd 2
      · exact bdyV2_euc4_proj_cd 3
  exact euc2ProdToEuc4CLM.contDiff.comp (((contDiff_const.sub (bdyV2_euc4_proj_cd 1)).smul hrot).prodMk hv)

/-- At `x = ![0, 0, v₀, v₁]`, `fderiv ℝ (bdyV2BaseCollarMap ancPos) x` is bijective. -/
lemma bdyV2BaseCollarMap_fderiv_bij (ancPos : Bool) (v₀ v₁ : ℝ) :
    Function.Bijective (fderiv ℝ (bdyV2BaseCollarMap ancPos) (WithLp.toLp 2 ![0, 0, v₀, v₁])) := by
  let x₀ : Euc4 := WithLp.toLp 2 ![0, 0, v₀, v₁]
  let s : ℝ := bdyV2AncSgn ancPos
  have hs_ne : s ≠ 0 := by cases ancPos <;> simp [s, bdyV2AncSgn]
  have hfd : HasFDerivAt (bdyV2BaseCollarMap ancPos) (fderiv ℝ (bdyV2BaseCollarMap ancPos) x₀) x₀ :=
    ((bdyV2BaseCollarMap_contDiff ancPos).contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hcoord : ∀ x : Euc4, bdyV2BaseCollarMap ancPos x =
      WithLp.toLp 2 ![-(1 - x 1) * (s * Real.sin (x 0)), (1 - x 1) * (s * Real.cos (x 0)), x 2, x 3] := by
    intro x; unfold bdyV2BaseCollarMap; rw [bdyV2_rotAngle2D_ortho]
    ext i; fin_cases i <;> simp [euc2ProdToEuc4, s] <;> ring
  have hFe0 : fderiv ℝ (bdyV2BaseCollarMap ancPos) x₀ bdyV2E0 = WithLp.toLp 2 ![-s, 0, 0, 0] := by
    refine bdyV2_euc4_dir_eq hfd ?_
    have hEq : (fun r : ℝ => bdyV2BaseCollarMap ancPos (x₀ + r • bdyV2E0)) =
        fun r => WithLp.toLp 2 ![-(s * Real.sin r), s * Real.cos r, v₀, v₁] := funext fun r => by
      rw [hcoord]; congr 1; ext i; fin_cases i <;> simp [x₀, bdyV2E0]
    rw [hEq]
    exact bdyV2_hasDerivAt_euc4_mk
      (((Real.hasDerivAt_sin 0).const_mul s).neg.congr_deriv (by simp))
      (((Real.hasDerivAt_cos 0).const_mul s).congr_deriv (by simp))
      (hasDerivAt_const 0 v₀) (hasDerivAt_const 0 v₁)
  have hFe1 : fderiv ℝ (bdyV2BaseCollarMap ancPos) x₀ bdyV2E1 = WithLp.toLp 2 ![0, -s, 0, 0] := by
    refine bdyV2_euc4_dir_eq hfd ?_
    have hEq : (fun r : ℝ => bdyV2BaseCollarMap ancPos (x₀ + r • bdyV2E1)) =
        fun r => WithLp.toLp 2 ![0, (1 - r) * s, v₀, v₁] := funext fun r => by
      rw [hcoord]; congr 1; ext i; fin_cases i <;> simp [x₀, bdyV2E1]
    rw [hEq]
    exact bdyV2_hasDerivAt_euc4_mk (hasDerivAt_const 0 0)
      ((((hasDerivAt_id (0 : ℝ)).const_sub 1).mul_const s).congr_deriv (by ring))
      (hasDerivAt_const 0 v₀) (hasDerivAt_const 0 v₁)
  have hFe2 : fderiv ℝ (bdyV2BaseCollarMap ancPos) x₀ bdyV2E2 = WithLp.toLp 2 ![0, 0, 1, 0] := by
    refine bdyV2_euc4_dir_eq hfd ?_
    have hEq : (fun r : ℝ => bdyV2BaseCollarMap ancPos (x₀ + r • bdyV2E2)) =
        fun r => WithLp.toLp 2 ![0, s, v₀ + r, v₁] := funext fun r => by
      rw [hcoord]; congr 1; ext i; fin_cases i <;> simp [x₀, bdyV2E2]
    rw [hEq]
    exact bdyV2_hasDerivAt_euc4_mk (hasDerivAt_const 0 0) (hasDerivAt_const 0 s)
      ((hasDerivAt_id (0 : ℝ)).const_add v₀) (hasDerivAt_const 0 v₁)
  have hFe3 : fderiv ℝ (bdyV2BaseCollarMap ancPos) x₀ bdyV2E3 = WithLp.toLp 2 ![0, 0, 0, 1] := by
    refine bdyV2_euc4_dir_eq hfd ?_
    have hEq : (fun r : ℝ => bdyV2BaseCollarMap ancPos (x₀ + r • bdyV2E3)) =
        fun r => WithLp.toLp 2 ![0, s, v₀, v₁ + r] := funext fun r => by
      rw [hcoord]; congr 1; ext i; fin_cases i <;> simp [x₀, bdyV2E3]
    rw [hEq]
    exact bdyV2_hasDerivAt_euc4_mk (hasDerivAt_const 0 0) (hasDerivAt_const 0 s)
      (hasDerivAt_const 0 v₀) ((hasDerivAt_id (0 : ℝ)).const_add v₁)
  have hinj : Function.Injective (fderiv ℝ (bdyV2BaseCollarMap ancPos) x₀) := by
    rw [injective_iff_map_eq_zero]; intro w hw
    have hdec : w = w 0 • bdyV2E0 + w 1 • bdyV2E1 + w 2 • bdyV2E2 + w 3 • bdyV2E3 := by
      ext i; fin_cases i <;> simp [bdyV2E0, bdyV2E1, bdyV2E2, bdyV2E3]
    rw [hdec, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      hFe0, hFe1, hFe2, hFe3] at hw
    have hc0 : w 0 * (-s) = 0 := by simpa using congrArg (fun z : Euc4 => z 0) hw
    have hc1 : w 1 * (-s) = 0 := by simpa using congrArg (fun z : Euc4 => z 1) hw
    ext i; fin_cases i
    · exact (mul_eq_zero.mp hc0).resolve_right (neg_ne_zero.mpr hs_ne)
    · exact (mul_eq_zero.mp hc1).resolve_right (neg_ne_zero.mpr hs_ne)
    · simpa using congrArg (fun z : Euc4 => z 2) hw
    · simpa using congrArg (fun z : Euc4 => z 3) hw
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

private lemma bdyV2_unitCircle_eq_imp_eq {a b : ℝ}
    (ha : |a| < Real.pi / 2) (hb : |b| ≤ Real.pi)
    (heq : (r2bUnitCircle a : Euc 2) = (r2bUnitCircle b : Euc 2)) : a = b := by
  have hcos : Real.cos b = Real.cos a := by
    have := congrArg (fun u : Euc 2 => u 0) heq
    rw [(bdyV2_r2bUnitCircle_coords a).1, (bdyV2_r2bUnitCircle_coords b).1] at this; exact this.symm
  have hsin : Real.sin b = Real.sin a := by
    have := congrArg (fun u : Euc 2 => u 1) heq
    rw [(bdyV2_r2bUnitCircle_coords a).2, (bdyV2_r2bUnitCircle_coords b).2] at this; exact this.symm
  have hca_pos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo (abs_lt.mp ha)
  have hb_lt : |b| < Real.pi / 2 := by
    by_contra hge; push Not at hge
    have : Real.cos b ≤ 0 := by
      rw [← Real.cos_abs]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos])
    linarith
  rw [← Real.arcsin_sin (abs_lt.mp ha).1.le (abs_lt.mp ha).2.le,
    ← Real.arcsin_sin (abs_lt.mp hb_lt).1.le (abs_lt.mp hb_lt).2.le, hsin]

/-- If `bdyV2_tau isB ancPos q₁ = bdyV2_tau isB ancPos q₂` with `|q₁ 1|, |q₁ 2| < π/2`,
`|q₂ 1|, |q₂ 2| ≤ π`, and `|q₁ 3|, |q₂ 3| < 1/2`, then `q₁ 1 = q₂ 1` and `q₁ 2 = q₂ 2`! -/
lemma bdyV2_tau_eq_imp_yx (isB ancPos : Bool) {q₁ q₂ : Euc4}
    (h1y : |q₁ 1| < Real.pi / 2) (h1x : |q₁ 2| < Real.pi / 2) (h1s : |q₁ 3| < 1 / 2)
    (h2y : |q₂ 1| ≤ Real.pi) (h2x : |q₂ 2| ≤ Real.pi) (h2s : |q₂ 3| < 1 / 2)
    (hEq : bdyV2_tau isB ancPos q₁ = bdyV2_tau isB ancPos q₂) :
    q₁ 1 = q₂ 1 ∧ q₁ 2 = q₂ 2 := by
  have unpack_tau : ∀ (q : Euc4), |q 3| < 1 / 2 →
      (if isB then r2bTorusUnpackTheta (bdyV2_tau isB ancPos q)
        else r2bTorusUnpackPhi (bdyV2_tau isB ancPos q)) = -(r2bUnitCircle (q 1) : Euc 2) ∧
      r2bTorusUnpackV (bdyV2_tau isB ancPos q) =
        ((1 + q 3) * bdyV2NormSgn isB) • (r2bUnitCircle (q 2) : Euc 2) := fun q hqs => by
    have h1p : 0 < 1 + q 3 := by linarith [(abs_lt.mp hqs).1]
    have hsgn : |bdyV2NormSgn isB| = 1 := by cases isB <;> simp [bdyV2NormSgn]
    let uα : BoundaryS1 := ⟨rotAngle2D (q 0) (bdyV2Ortho ancPos).1, by
      rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
    let dφ : BoundaryS1 := ⟨-(r2bUnitCircle (q 1) : Euc 2), by
      rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
    let nv : Euc 2 := ((1 + q 3) * bdyV2NormSgn isB) • (r2bUnitCircle (q 2) : Euc 2)
    have hnv : ‖nv‖ = 1 + q 3 := by
      dsimp only [nv]; rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos h1p, hsgn, mul_one,
        norm_eq_one_of_boundaryS1, mul_one]
    have hgt : ∀ i : Fin 2, -4 < nv i := fun i => by
      have := PiLp.norm_apply_le nv i; rw [Real.norm_eq_abs, hnv] at this
      linarith [(abs_le.mp this).1, (abs_lt.mp hqs).2]
    cases isB
    · obtain ⟨_, hv, _, hφ⟩ := r2bTorusUnpack_torusThickMap (θ := uα) (φ := dφ) (hgt 0) (hgt 1)
      exact ⟨hφ, hv⟩
    · obtain ⟨_, hv, hθ, _⟩ := r2bTorusUnpack_torusThickMap (θ := dφ) (φ := uα) (hgt 0) (hgt 1)
      exact ⟨hθ, hv⟩
  obtain ⟨hd1, hv1⟩ := unpack_tau q₁ h1s
  obtain ⟨hd2, hv2⟩ := unpack_tau q₂ h2s
  have hdy : (r2bUnitCircle (q₁ 1) : Euc 2) = (r2bUnitCircle (q₂ 1) : Euc 2) :=
    neg_inj.mp (by rw [← hd1, ← hd2, hEq])
  have hveq : ((1 + q₁ 3) * bdyV2NormSgn isB) • (r2bUnitCircle (q₁ 2) : Euc 2) =
      ((1 + q₂ 3) * bdyV2NormSgn isB) • (r2bUnitCircle (q₂ 2) : Euc 2) := by
    rw [← hv1, ← hv2, hEq]
  have hsgn_abs : |bdyV2NormSgn isB| = 1 := by cases isB <;> simp [bdyV2NormSgn]
  have hsgn_ne : bdyV2NormSgn isB ≠ 0 := by cases isB <;> simp [bdyV2NormSgn]
  have h1p : 0 < 1 + q₁ 3 := by linarith [(abs_lt.mp h1s).1]
  have h2p : 0 < 1 + q₂ 3 := by linarith [(abs_lt.mp h2s).1]
  have hs_eq : 1 + q₁ 3 = 1 + q₂ 3 := by
    have := congrArg norm hveq
    simpa [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos h1p, abs_of_pos h2p, hsgn_abs,
      norm_eq_one_of_boundaryS1] using this
  rw [hs_eq] at hveq
  exact ⟨bdyV2_unitCircle_eq_imp_eq h1y h2y hdy,
    bdyV2_unitCircle_eq_imp_eq h1x h2x (smul_right_injective (Euc 2) (mul_ne_zero h2p.ne' hsgn_ne) hveq)⟩

private lemma bdyV2_torusThickMap_sub_v_norm (θ φ : BoundaryS1) (v₁ v₂ : Euc 2) :
    ‖torusThickMap θ.1 φ.1 v₁ - torusThickMap θ.1 φ.1 v₂‖ = (1 / 4 : ℝ) * ‖v₁ - v₂‖ := by
  have hdiff : torusThickMap θ.1 φ.1 v₁ - torusThickMap θ.1 φ.1 v₂ =
      euc2ProdToEuc4 (((1 / 4 : ℝ) * (v₁ 0 - v₂ 0)) • θ.1, ((1 / 4 : ℝ) * (v₁ 1 - v₂ 1)) • φ.1) := by
    unfold torusThickMap
    ext i; fin_cases i <;> simp [euc2ProdToEuc4] <;> ring
  rw [hdiff]
  have hsq : ∀ (a b : Euc 2), ‖euc2ProdToEuc4 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := fun a b => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
  have h1 : ‖euc2ProdToEuc4 (((1 / 4 : ℝ) * (v₁ 0 - v₂ 0)) • θ.1,
      ((1 / 4 : ℝ) * (v₁ 1 - v₂ 1)) • φ.1)‖ ^ 2 = ((1 / 4 : ℝ) * ‖v₁ - v₂‖) ^ 2 := by
    rw [hsq, norm_smul, norm_smul, norm_eq_one_of_boundaryS1, norm_eq_one_of_boundaryS1,
      mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    conv_rhs => rw [mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]; ring
  nlinarith [norm_nonneg (euc2ProdToEuc4 (((1 / 4 : ℝ) * (v₁ 0 - v₂ 0)) • θ.1,
    ((1 / 4 : ℝ) * (v₁ 1 - v₂ 1)) • φ.1)), norm_nonneg (v₁ - v₂)]

/-- **Pure-Euclidean Seam Columns Lemma**: if `Ψ : Euc4 → Euc4` is `C^∞` on open `U ⊇ bdyV2SeamK0`
and equals `![α, v₀/8, v₁/8, 0]` on `{t = 0, |α| < δ, v₀² + v₁² ≤ 1}`, then its `e0, e2, e3`
directional derivatives equal `e0, (1/8)•e1, (1/8)•e2` on ALL of `bdyV2SeamK0`. -/
private lemma bdyV2_seam_fderiv_cols {Ψ : Euc4 → Euc4} {U : Set Euc4}
    (hU_open : IsOpen U) (hK0_sub : bdyV2SeamK0 ⊆ U) (hΨ_cd : ContDiffOn ℝ ∞ Ψ U)
    (hSeam : ∀ α v₀ v₁ : ℝ, |α| < Real.pi / 2 → v₀ ^ 2 + v₁ ^ 2 ≤ 1 →
      Ψ (WithLp.toLp 2 ![α, 0, v₀, v₁]) = WithLp.toLp 2 ![α, (1 / 8 : ℝ) * v₀, (1 / 8 : ℝ) * v₁, 0]) :
    ∀ x ∈ bdyV2SeamK0,
      fderiv ℝ Ψ x bdyV2E0 = bdyV2E0 ∧
      fderiv ℝ Ψ x bdyV2E2 = (1 / 8 : ℝ) • bdyV2E1 ∧
      fderiv ℝ Ψ x bdyV2E3 = (1 / 8 : ℝ) • bdyV2E2 := by
  have hInt : ∀ v₀ v₁ : ℝ, v₀ ^ 2 + v₁ ^ 2 < 1 →
      let x : Euc4 := WithLp.toLp 2 ![0, 0, v₀, v₁]
      fderiv ℝ Ψ x bdyV2E0 = bdyV2E0 ∧
      fderiv ℝ Ψ x bdyV2E2 = (1 / 8 : ℝ) • bdyV2E1 ∧
      fderiv ℝ Ψ x bdyV2E3 = (1 / 8 : ℝ) • bdyV2E2 := by
    intro v₀ v₁ hv x
    have hxU : x ∈ U := hK0_sub ⟨by simp [x], by simp [x], hv.le⟩
    have hfd : HasFDerivAt Ψ (fderiv ℝ Ψ x) x :=
      ((hΨ_cd.contDiffAt (hU_open.mem_nhds hxU)).differentiableAt (by simp)).hasFDerivAt
    have hv0 : |v₀| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg v₁]
    have hv1 : |v₁| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg v₀]
    let δ : ℝ := min (1 / 2) ((1 - (v₀ ^ 2 + v₁ ^ 2)) / 4)
    have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
    refine ⟨bdyV2_euc4_dir_eq hfd ?_, bdyV2_euc4_dir_eq hfd ?_, bdyV2_euc4_dir_eq hfd ?_⟩
    · refine (bdyV2_hasDerivAt_euc4_mk (hasDerivAt_id (0 : ℝ))
        (hasDerivAt_const (0 : ℝ) ((1 / 8 : ℝ) * v₀))
        (hasDerivAt_const (0 : ℝ) ((1 / 8 : ℝ) * v₁))
        (hasDerivAt_const (0 : ℝ) (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < Real.pi / 2 by positivity)] with r hr
      have hxr : x + r • bdyV2E0 = WithLp.toLp 2 ![r, 0, v₀, v₁] := by
        ext i; fin_cases i <;> simp [x, bdyV2E0]
      rw [hxr, hSeam r v₀ v₁ (by simpa [Real.dist_eq] using hr) hv.le]; rfl
    · have hlin := bdyV2_hasDerivAt_euc4_mk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
        ((((hasDerivAt_id (0 : ℝ)).const_add v₀).const_mul (1 / 8 : ℝ)).congr_deriv (mul_one (1 / 8 : ℝ)))
        (hasDerivAt_const (0 : ℝ) ((1 / 8 : ℝ) * v₁)) (hasDerivAt_const (0 : ℝ) (0 : ℝ))
      rw [show (WithLp.toLp 2 ![0, (1 / 8 : ℝ), 0, 0] : Euc4) = (1 / 8 : ℝ) • bdyV2E1 by
        ext i; fin_cases i <;> simp [bdyV2E1]] at hlin
      refine hlin.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ0] with r hr
      have hr' : |r| < δ := by simpa [Real.dist_eq] using hr
      have hr1 : |r| < 1 / 2 := hr'.trans_le (min_le_left _ _)
      have hr2 : |r| < (1 - (v₀ ^ 2 + v₁ ^ 2)) / 4 := hr'.trans_le (min_le_right _ _)
      have h2vr : 2 * v₀ * r ≤ 2 * |r| := by
        have := le_abs_self (2 * v₀ * r)
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
        nlinarith [abs_nonneg r]
      have hrsq : r ^ 2 ≤ |r| := by rw [← sq_abs]; nlinarith [abs_nonneg r]
      have hxr : x + r • bdyV2E2 = WithLp.toLp 2 ![0, 0, v₀ + r, v₁] := by
        ext i; fin_cases i <;> simp [x, bdyV2E2]
      rw [hxr, hSeam 0 (v₀ + r) v₁ (by simp; positivity) (by nlinarith)]; rfl
    · have hlin := bdyV2_hasDerivAt_euc4_mk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
        (hasDerivAt_const (0 : ℝ) ((1 / 8 : ℝ) * v₀))
        ((((hasDerivAt_id (0 : ℝ)).const_add v₁).const_mul (1 / 8 : ℝ)).congr_deriv (mul_one (1 / 8 : ℝ)))
        (hasDerivAt_const (0 : ℝ) (0 : ℝ))
      rw [show (WithLp.toLp 2 ![0, 0, (1 / 8 : ℝ), 0] : Euc4) = (1 / 8 : ℝ) • bdyV2E2 by
        ext i; fin_cases i <;> simp [bdyV2E2]] at hlin
      refine hlin.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ0] with r hr
      have hr' : |r| < δ := by simpa [Real.dist_eq] using hr
      have hr1 : |r| < 1 / 2 := hr'.trans_le (min_le_left _ _)
      have hr2 : |r| < (1 - (v₀ ^ 2 + v₁ ^ 2)) / 4 := hr'.trans_le (min_le_right _ _)
      have h2vr : 2 * v₁ * r ≤ 2 * |r| := by
        have := le_abs_self (2 * v₁ * r)
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
        nlinarith [abs_nonneg r]
      have hrsq : r ^ 2 ≤ |r| := by rw [← sq_abs]; nlinarith [abs_nonneg r]
      have hxr : x + r • bdyV2E3 = WithLp.toLp 2 ![0, 0, v₀, v₁ + r] := by
        ext i; fin_cases i <;> simp [x, bdyV2E3]
      rw [hxr, hSeam 0 v₀ (v₁ + r) (by simp; positivity) (by nlinarith)]; rfl
  intro x hx
  have hdc : ContinuousOn (fderiv ℝ Ψ) U := hΨ_cd.continuousOn_fderiv_of_isOpen hU_open (by simp)
  let seq : ℕ → Euc4 := fun n => (1 - ((n : ℝ) + 2)⁻¹) • x
  have htend : Filter.Tendsto seq Filter.atTop (𝓝 x) := by
    have hsc : Filter.Tendsto (fun n : ℕ => 1 - ((n : ℝ) + 2)⁻¹) Filter.atTop (𝓝 (1 : ℝ)) := by
      have hsub : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - ((n : ℝ) + 2)⁻¹) Filter.atTop (𝓝 ((1 : ℝ) - 0)) :=
        tendsto_const_nhds.sub
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rwa [sub_zero] at hsub
    simpa [seq] using hsc.smul_const x
  have hseq_eq (n : ℕ) : seq n =
      WithLp.toLp 2 ![0, 0, (1 - ((n : ℝ) + 2)⁻¹) * x 2, (1 - ((n : ℝ) + 2)⁻¹) * x 3] := by
    ext i; fin_cases i <;> simp [seq, hx.1, hx.2.1]
  have hseq_lt (n : ℕ) :
      ((1 - ((n : ℝ) + 2)⁻¹) * x 2) ^ 2 + ((1 - ((n : ℝ) + 2)⁻¹) * x 3) ^ 2 < 1 := by
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h1 : 0 < ((n : ℝ) + 2)⁻¹ := inv_pos.mpr hn
    have h2 : ((n : ℝ) + 2)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]; right; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hsq : (1 - ((n : ℝ) + 2)⁻¹) ^ 2 < 1 := by nlinarith
    nlinarith [hx.2.2, sq_nonneg (x 2), sq_nonneg (x 3)]
  have hlim (e w : Euc4) (h : ∀ n, fderiv ℝ Ψ (seq n) e = w) : fderiv ℝ Ψ x e = w :=
    tendsto_nhds_unique
      (((ContinuousLinearMap.apply ℝ Euc4 e).continuous.continuousAt.comp
        (hdc.continuousAt (hU_open.mem_nhds (hK0_sub hx)))).tendsto.comp htend)
      (tendsto_const_nhds.congr fun n => (h n).symm)
  exact ⟨hlim bdyV2E0 bdyV2E0 fun n => by rw [hseq_eq n]; exact (hInt _ _ (hseq_lt n)).1,
    hlim bdyV2E2 ((1 / 8 : ℝ) • bdyV2E1) fun n => by rw [hseq_eq n]; exact (hInt _ _ (hseq_lt n)).2.1,
    hlim bdyV2E3 ((1 / 8 : ℝ) • bdyV2E2) fun n => by rw [hseq_eq n]; exact (hInt _ _ (hseq_lt n)).2.2⟩

/-- **Pure-Euclidean Constant-Slice Inversion Lemma (`bdyV2_seam_slice_euc4`)**:
Inverts `H(x) = ![Ψ x 0, Ψ x 3, x 2, x 3]` on a uniform neighborhood `U_H` of `bdyV2SeamK0` and
extracts the uniform near-identity 2D family `hMap s v = ![8 * Ψ(H⁻¹(0, s, v)) 1, 8 * Ψ(H⁻¹(0, s, v)) 2]`. -/
private theorem bdyV2_seam_slice_euc4
    {Ψ : Euc4 → Euc4} {U_sm : Set Euc4} {r_cap : ℝ} (hrcap0 : 0 < r_cap)
    (hU_open : IsOpen U_sm) (hK0_sub : bdyV2SeamK0 ⊆ U_sm) (hΨ_cd : ContDiffOn ℝ ∞ Ψ U_sm)
    (hSeam : ∀ α v₀ v₁ : ℝ, |α| < Real.pi / 2 → v₀ ^ 2 + v₁ ^ 2 ≤ 1 →
      Ψ (WithLp.toLp 2 ![α, 0, v₀, v₁]) = WithLp.toLp 2 ![α, (1 / 8 : ℝ) * v₀, (1 / 8 : ℝ) * v₁, 0])
    (hc_pos : ∀ x ∈ bdyV2SeamK0, 0 < (fderiv ℝ Ψ x bdyV2E1) 3) :
    ∃ (δ_s ε_h r_1 : ℝ) (U_H : Set Euc4) (H_inv : Euc4 → Euc4),
      0 < δ_s ∧ δ_s ≤ min r_cap (1 / 4) ∧ 0 < ε_h ∧ 0 < r_1 ∧ r_1 ≤ 1 / 16 ∧
      IsOpen U_H ∧ U_H ⊆ U_sm ∧
      (∀ (α t : ℝ) (v : Euc 2), |α| < δ_s → |t| < δ_s → ‖v‖ ≤ 1 →
        WithLp.toLp 2 ![α, t, v 0, v 1] ∈ U_H) ∧
      (∀ x ∈ U_H, H_inv (WithLp.toLp 2 ![Ψ x 0, Ψ x 3, x 2, x 3]) = x) ∧
      ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ ≤ ε_h →
        ∃ (t_lo t_anc r_pos : ℝ),
          0 < t_lo ∧ t_lo ≤ t_anc ∧ t_anc ≤ δ_s / 2 ∧ 0 < r_pos ∧ r_pos ≤ r_1 ∧
          (∀ v : Euc 2, ‖v‖ ≤ 1 + r_pos →
            let y : Euc4 := WithLp.toLp 2 ![0, ε₁, v 0, v 1]
            H_inv y ∈ U_H ∧
            Ψ (H_inv y) 0 = 0 ∧ Ψ (H_inv y) 3 = ε₁ ∧
            (H_inv y) 2 = v 0 ∧ (H_inv y) 3 = v 1 ∧
            |(H_inv y) 0| ≤ δ_s / 2 ∧ t_lo ≤ (H_inv y) 1 ∧ (H_inv y) 1 ≤ δ_s / 2) ∧
          ContinuousOn (fun v : Euc 2 => H_inv (WithLp.toLp 2 ![0, ε₁, v 0, v 1]))
            (Metric.closedBall (0 : Euc 2) (1 + r_pos)) ∧
          (H_inv (WithLp.toLp 2 ![0, ε₁, 0, 0])) 1 = t_anc ∧
          ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_pos →
            let h : Euc 2 → Euc 2 := fun v =>
              let q := Ψ (H_inv (WithLp.toLp 2 ![0, ε₁, v 0, v 1]))
              WithLp.toLp 2 ![8 * q 1, 8 * q 2]
            (∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + r₀), ‖h v - v‖ ≤ 1 / 64 + (1 / 64 : ℝ) * ‖v‖) ∧
            (∀ v₂ ∈ Metric.sphere (0 : Euc 2) (1 + r₀), (3 / 4 : ℝ) ≤ ‖h v₂‖) ∧
            (∀ v₁ ∈ Metric.closedBall (0 : Euc 2) 1, ∀ v₂ ∈ Metric.sphere (0 : Euc 2) (1 + r₀),
              ∀ lam : ℝ, 1 ≤ lam → h v₁ ≠ lam • h v₂) ∧
            ContinuousOn h (Metric.closedBall (0 : Euc 2) (1 + r₀)) := by
  have hcols := bdyV2_seam_fderiv_cols hU_open hK0_sub hΨ_cd hSeam
  let H : Euc4 → Euc4 := fun x => WithLp.toLp 2 ![Ψ x 0, Ψ x 3, x 2, x 3]
  have hH_cd : ContDiffOn ℝ ∞ H U_sm := fun x hx =>
    ((EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.contDiffAt.comp x <|
      contDiffAt_pi.mpr fun i => by
        have hΨx := hΨ_cd.contDiffAt (hU_open.mem_nhds hx)
        fin_cases i
        · exact (bdyV2_euc4_proj_cd 0).contDiffAt.comp x hΨx
        · exact (bdyV2_euc4_proj_cd 3).contDiffAt.comp x hΨx
        · exact (bdyV2_euc4_proj_cd 2).contDiffAt
        · exact (bdyV2_euc4_proj_cd 3).contDiffAt).contDiffWithinAt
  have hH_id : ∀ x ∈ bdyV2SeamK0, H x = x := fun x hx => by
    have hxeq : x = WithLp.toLp 2 ![0, 0, x 2, x 3] := by ext i; fin_cases i <;> simp [hx.1, hx.2.1]
    have hΨx := hSeam 0 (x 2) (x 3) (by simp; positivity) hx.2.2
    ext i; fin_cases i
    · change Ψ x 0 = x 0; rw [hxeq, hΨx]; simp [hx.1]
    · change Ψ x 3 = x 1; rw [hxeq, hΨx]; simp [hx.2.1]
    · rfl
    · rfl
  have hH_fd : ∀ x ∈ U_sm, ∀ w : Euc4,
      fderiv ℝ H x w = WithLp.toLp 2 ![fderiv ℝ Ψ x w 0, fderiv ℝ Ψ x w 3, w 2, w 3] := by
    intro x hx w
    have hΨd : HasFDerivAt Ψ (fderiv ℝ Ψ x) x :=
      ((hΨ_cd.contDiffAt (hU_open.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    let L : Euc4 →L[ℝ] Euc4 :=
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp <|
        ContinuousLinearMap.pi fun i => match i with
          | 0 => (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).comp (fderiv ℝ Ψ x)
          | 1 => (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).comp (fderiv ℝ Ψ x)
          | 2 => EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)
          | 3 => EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)
    have hHd : HasFDerivAt H L x :=
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x <|
        hasFDerivAt_pi.mpr fun i => by
          fin_cases i
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp x hΨd
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt.comp x hΨd
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt
    rw [hHd.fderiv]; ext i; fin_cases i <;> rfl
  have hH_bij_K0 : ∀ x ∈ bdyV2SeamK0, Function.Bijective (fderiv ℝ H x) := fun x hx => by
    have hinj : Function.Injective (fderiv ℝ H x) := by
      rw [injective_iff_map_eq_zero]; intro w hw
      rw [hH_fd x (hK0_sub hx) w] at hw
      have hw2 : w 2 = 0 := by simpa using congrArg (fun z : Euc4 => z 2) hw
      have hw3 : w 3 = 0 := by simpa using congrArg (fun z : Euc4 => z 3) hw
      have hdec : w = w 0 • bdyV2E0 + w 1 • bdyV2E1 := by
        ext i; fin_cases i <;> simp [bdyV2E0, bdyV2E1, hw2, hw3]
      have h3 : w 1 * (fderiv ℝ Ψ x bdyV2E1) 3 = 0 := by
        have := congrArg (fun z : Euc4 => z 1) hw
        change (fderiv ℝ Ψ x w) 3 = 0 at this
        rw [hdec, map_add, map_smul, map_smul, (hcols x hx).1] at this
        simpa [bdyV2E0] using this
      have hw1 : w 1 = 0 := (mul_eq_zero.mp h3).resolve_right (hc_pos x hx).ne'
      have hw0 : w 0 = 0 := by
        have := congrArg (fun z : Euc4 => z 0) hw
        change (fderiv ℝ Ψ x w) 0 = 0 at this
        rw [hdec, hw1, zero_smul, add_zero, map_smul, (hcols x hx).1] at this
        simpa [bdyV2E0] using this
      ext i; fin_cases i <;> assumption
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  obtain ⟨U_b, hUb_open, hK0_Ub, hUb_sub, hUb_bij⟩ :=
    bdyV2_open_bij_nhds_of_compact hU_open hK0_sub hH_cd hH_bij_K0
  obtain ⟨r_H, hrH0, hrH_sub, hrH_inj⟩ := r2b_injOn_open_nhds_of_compact hUb_open bdyV2_isCompact_seamK0
    hK0_Ub (fun y hy => (contMDiffAt_iff_contDiffAt.mpr ((hH_cd.mono hUb_sub).contDiffAt
      (hUb_open.mem_nhds hy))).contMDiffWithinAt)
    (fun y hy => by simpa [Function.comp_def] using hUb_bij y hy)
    (fun x hx y hy hxy => by rw [hH_id x hx, hH_id y hy] at hxy; exact hxy)
  let U_H : Set Euc4 := Metric.thickening r_H bdyV2SeamK0
  have hUH_open : IsOpen U_H := Metric.isOpen_thickening
  have hUH_sub : U_H ⊆ U_sm := hrH_sub.trans hUb_sub
  obtain ⟨hVH_open, H_inv, hHinv_cd, hHinv_left, hHinv_right⟩ :=
    bdyV2_open_inv_euc4_of_injOn hUH_open (hH_cd.mono hUH_sub)
      (fun y hy => hUb_bij y (hrH_sub hy)) hrH_inj
  have hK0_VH : bdyV2SeamK0 ⊆ H '' U_H := fun x hx =>
    ⟨x, Metric.self_subset_thickening hrH0 bdyV2SeamK0 hx, hH_id x hx⟩
  have hHinv_id : ∀ x ∈ bdyV2SeamK0, H_inv x = x := fun x hx => by
    have := hHinv_left x (Metric.self_subset_thickening hrH0 bdyV2SeamK0 hx)
    rwa [hH_id x hx] at this
  have hHinv_mem : ∀ y ∈ H '' U_H, H_inv y ∈ U_H := by
    rintro y ⟨x, hx, rfl⟩; rwa [hHinv_left x hx]
  let δ_s : ℝ := min (r_H / 4) (min r_cap (1 / 4))
  have hδs0 : 0 < δ_s := lt_min (by positivity) (lt_min hrcap0 (by norm_num))
  let hPair : Euc4 → Euc 2 := fun y =>
    let q := Ψ (H_inv y); WithLp.toLp 2 ![8 * q 1, 8 * q 2]
  have hhPair_cd : ContDiffOn ℝ ∞ hPair (H '' U_H) := fun y hy => by
    have h1 := (hΨ_cd.contDiffAt (hU_open.mem_nhds (hUH_sub (hHinv_mem y hy)))).comp y
      (hHinv_cd.contDiffAt (hVH_open.mem_nhds hy))
    exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp y <|
      contDiffAt_pi.mpr fun i => by
        fin_cases i
        · exact contDiffAt_const.mul ((bdyV2_euc4_proj_cd 1).contDiffAt.comp y h1)
        · exact contDiffAt_const.mul ((bdyV2_euc4_proj_cd 2).contDiffAt.comp y h1)).contDiffWithinAt
  let injV : Euc 2 →L[ℝ] Euc4 :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp <|
      ContinuousLinearMap.pi fun i => match i with
        | 0 => 0
        | 1 => 0
        | 2 => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
        | 3 => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hhMap_fd : ∀ (s : ℝ) (v : Euc 2), WithLp.toLp 2 ![0, s, v 0, v 1] ∈ H '' U_H →
      fderiv ℝ (fun w : Euc 2 => hPair (WithLp.toLp 2 ![0, s, w 0, w 1])) v =
        (fderiv ℝ hPair (WithLp.toLp 2 ![0, s, v 0, v 1])).comp injV := by
    intro s v hm
    have hEq : (fun w : Euc 2 => hPair (WithLp.toLp 2 ![0, s, w 0, w 1])) =
        fun w => hPair (WithLp.toLp 2 ![0, s, 0, 0] + injV w) := funext fun w => by
      congr 1; ext i; fin_cases i <;> simp [injV]
    have hpt : WithLp.toLp 2 ![0, s, 0, 0] + injV v = WithLp.toLp 2 ![0, s, v 0, v 1] := by
      ext i; fin_cases i <;> simp [injV]
    rw [hEq]
    have h1 : HasFDerivAt (fun w : Euc 2 => WithLp.toLp 2 ![0, s, 0, 0] + injV w) injV v :=
      injV.hasFDerivAt.const_add _
    have h2 : HasFDerivAt hPair (fderiv ℝ hPair (WithLp.toLp 2 ![0, s, v 0, v 1]))
        (WithLp.toLp 2 ![0, s, 0, 0] + injV v) := by
      rw [hpt]; exact ((hhPair_cd.contDiffAt (hVH_open.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt
    exact (h2.comp v h1).fderiv
  have hhPair_K0 : ∀ y ∈ bdyV2SeamK0, (fderiv ℝ hPair y).comp injV = ContinuousLinearMap.id ℝ (Euc 2) := by
    have hInt : ∀ v₀ v₁ : ℝ, v₀ ^ 2 + v₁ ^ 2 < 1 →
        (fderiv ℝ hPair (WithLp.toLp 2 ![0, 0, v₀, v₁])).comp injV = ContinuousLinearMap.id ℝ (Euc 2) := by
      intro v₀ v₁ hv
      let v : Euc 2 := WithLp.toLp 2 ![v₀, v₁]
      rw [show v₀ = v 0 from rfl, show v₁ = v 1 from rfl, ← hhMap_fd 0 v (hK0_VH ⟨by simp, by simp, hv.le⟩)]
      have hvn : ‖v‖ < 1 := by
        have : ‖v‖ ^ 2 = v₀ ^ 2 + v₁ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v, Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg v]
      have hEq : (fun w : Euc 2 => hPair (WithLp.toLp 2 ![0, 0, w 0, w 1])) =ᶠ[𝓝 v] id := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hvn)] with w hw
        have hw2 : w 0 ^ 2 + w 1 ^ 2 ≤ 1 := by
          have : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w]
        dsimp only [hPair]
        rw [hHinv_id _ ⟨by simp, by simp, hw2⟩, hSeam 0 (w 0) (w 1) (by simp; positivity) hw2]
        ext i; fin_cases i <;> simp
      rw [hEq.fderiv_eq, fderiv_id]
    intro y hy
    have hdc : ContinuousOn (fun z => (fderiv ℝ hPair z).comp injV) (H '' U_H) :=
      ((ContinuousLinearMap.compL ℝ (Euc 2) Euc4 (Euc 2)).flip injV).continuous.comp_continuousOn
        (hhPair_cd.continuousOn_fderiv_of_isOpen hVH_open (by simp))
    let seq : ℕ → Euc4 := fun n => (1 - ((n : ℝ) + 2)⁻¹) • y
    have htend : Filter.Tendsto seq Filter.atTop (𝓝 y) := by
      have hsc : Filter.Tendsto (fun n : ℕ => 1 - ((n : ℝ) + 2)⁻¹) Filter.atTop (𝓝 (1 : ℝ)) := by
        have hsub : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - ((n : ℝ) + 2)⁻¹) Filter.atTop (𝓝 ((1 : ℝ) - 0)) :=
          tendsto_const_nhds.sub
            (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        rwa [sub_zero] at hsub
      simpa [seq] using hsc.smul_const y
    have hconst : ∀ n, (fderiv ℝ hPair (seq n)).comp injV = ContinuousLinearMap.id ℝ (Euc 2) := fun n => by
      have hse : seq n = WithLp.toLp 2 ![0, 0, (1 - ((n : ℝ) + 2)⁻¹) * y 2, (1 - ((n : ℝ) + 2)⁻¹) * y 3] := by
        ext i; fin_cases i <;> simp [seq, hy.1, hy.2.1]
      rw [hse]; refine hInt _ _ ?_
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h1 : 0 < ((n : ℝ) + 2)⁻¹ := inv_pos.mpr hn
      have h2 : ((n : ℝ) + 2)⁻¹ < 1 := by
        rw [inv_lt_one_iff₀]; right; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hsq : (1 - ((n : ℝ) + 2)⁻¹) ^ 2 < 1 := by nlinarith
      nlinarith [hy.2.2, sq_nonneg (y 2), sq_nonneg (y 3)]
    exact tendsto_nhds_unique ((hdc.continuousAt (hVH_open.mem_nhds (hK0_VH hy))).tendsto.comp htend)
      (tendsto_const_nhds.congr fun n => (hconst n).symm)
  have hdHinv_pos : ∀ y ∈ bdyV2SeamK0, 0 < (fderiv ℝ H_inv y bdyV2E1) 1 := fun y hy => by
    have hcid : H ∘ H_inv =ᶠ[𝓝 y] id := by
      filter_upwards [hVH_open.mem_nhds (hK0_VH hy)] with w hw; exact hHinv_right w hw
    have hd := fderiv_comp y
      (by rw [hHinv_id y hy]; exact (hH_cd.contDiffAt (hU_open.mem_nhds (hK0_sub hy))).differentiableAt (by simp))
      ((hHinv_cd.contDiffAt (hVH_open.mem_nhds (hK0_VH hy))).differentiableAt (by simp))
    rw [hcid.fderiv_eq, fderiv_id, hHinv_id y hy] at hd
    let u := fderiv ℝ H_inv y bdyV2E1
    have hHu : fderiv ℝ H y u = bdyV2E1 := by
      have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L bdyV2E1) hd.symm; simpa [u] using this
    rw [hH_fd y (hK0_sub hy) u] at hHu
    have hu2 : u 2 = 0 := by simpa [bdyV2E1] using congrArg (fun z : Euc4 => z 2) hHu
    have hu3 : u 3 = 0 := by simpa [bdyV2E1] using congrArg (fun z : Euc4 => z 3) hHu
    have hdec : u = u 0 • bdyV2E0 + u 1 • bdyV2E1 := by
      ext i; fin_cases i <;> simp [bdyV2E0, bdyV2E1, hu2, hu3]
    have h1 : (fderiv ℝ Ψ y u) 3 = 1 := by
      have := congrArg (fun z : Euc4 => z 1) hHu; simpa [bdyV2E1] using this
    rw [hdec, map_add, map_smul, map_smul, (hcols y hy).1] at h1
    have hmul : u 1 * (fderiv ℝ Ψ y bdyV2E1) 3 = 1 := by simpa [bdyV2E0] using h1
    nlinarith [hc_pos y hy]
  let W_g : Set Euc4 := (H '' U_H) ∩
    {y | ‖(fderiv ℝ hPair y).comp injV - ContinuousLinearMap.id ℝ (Euc 2)‖ < 1 / 64 ∧
         0 < (fderiv ℝ H_inv y bdyV2E1) 1 ∧
         |(H_inv y) 0| < δ_s / 2 ∧ |(H_inv y) 1| < δ_s / 2}
  have hWg_open : IsOpen W_g := by
    have hc1 : ContinuousOn (fun y => ‖(fderiv ℝ hPair y).comp injV - ContinuousLinearMap.id ℝ (Euc 2)‖) (H '' U_H) :=
      ((((ContinuousLinearMap.compL ℝ (Euc 2) Euc4 (Euc 2)).flip injV).continuous.comp_continuousOn
        (hhPair_cd.continuousOn_fderiv_of_isOpen hVH_open (by simp))).sub continuousOn_const).norm
    have hc2 : ContinuousOn (fun y => (fderiv ℝ H_inv y bdyV2E1) 1) (H '' U_H) :=
      (bdyV2_euc4_proj_cd 1).continuous.comp_continuousOn <|
        (ContinuousLinearMap.apply ℝ Euc4 bdyV2E1).continuous.comp_continuousOn
          (hHinv_cd.continuousOn_fderiv_of_isOpen hVH_open (by simp))
    have hc3 : ContinuousOn (fun y => |(H_inv y) 0|) (H '' U_H) :=
      (bdyV2_euc4_proj_cd 0).continuous.abs.comp_continuousOn hHinv_cd.continuousOn
    have hc4 : ContinuousOn (fun y => |(H_inv y) 1|) (H '' U_H) :=
      (bdyV2_euc4_proj_cd 1).continuous.abs.comp_continuousOn hHinv_cd.continuousOn
    have hEq : W_g =
        ((H '' U_H) ∩ {y | ‖(fderiv ℝ hPair y).comp injV - ContinuousLinearMap.id ℝ (Euc 2)‖ < 1 / 64}) ∩
        ((H '' U_H) ∩ {y | 0 < (fderiv ℝ H_inv y bdyV2E1) 1}) ∩
        ((H '' U_H) ∩ {y | |(H_inv y) 0| < δ_s / 2}) ∩
        ((H '' U_H) ∩ {y | |(H_inv y) 1| < δ_s / 2}) := by
      ext y; simp only [W_g, mem_inter_iff, mem_ofPred_eq]; tauto
    rw [hEq]
    exact (((hc1.isOpen_inter_preimage hVH_open isOpen_Iio).inter
      (hc2.isOpen_inter_preimage hVH_open isOpen_Ioi)).inter
      (hc3.isOpen_inter_preimage hVH_open isOpen_Iio)).inter
      (hc4.isOpen_inter_preimage hVH_open isOpen_Iio)
  obtain ⟨r_g, hrg0, hrg_sub⟩ := bdyV2_isCompact_seamK0.exists_thickening_subset_open hWg_open fun y hy =>
    ⟨hK0_VH hy, by rw [hhPair_K0 y hy, sub_self, norm_zero]; norm_num, hdHinv_pos y hy,
     by rw [hHinv_id y hy, hy.1, abs_zero]; positivity,
     by rw [hHinv_id y hy, hy.2.1, abs_zero]; positivity⟩
  have hline0 : Continuous (fun s : ℝ => (WithLp.toLp 2 ![0, s, 0, 0] : Euc4)) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp <| continuous_pi fun i => by
      fin_cases i <;> first | exact continuous_const | exact continuous_id
  have h0_mem : (WithLp.toLp 2 ![0, 0, 0, 0] : Euc4) ∈ H '' U_H :=
    hK0_VH ⟨by simp, by simp, by simp⟩
  have hh0_at : ContinuousAt (fun s : ℝ => hPair (WithLp.toLp 2 ![0, s, 0, 0])) 0 :=
    ContinuousAt.comp (g := hPair) (f := fun s : ℝ => (WithLp.toLp 2 ![0, s, 0, 0] : Euc4))
      (hhPair_cd.continuousOn.continuousAt (hVH_open.mem_nhds h0_mem)) hline0.continuousAt
  have hh0_z : hPair (WithLp.toLp 2 ![0, 0, 0, 0]) = 0 := by
    dsimp only [hPair]
    rw [hHinv_id _ ⟨by simp, by simp, by simp⟩, hSeam 0 0 0 (by simp; positivity) (by simp)]
    ext i; fin_cases i <;> simp
  obtain ⟨ε_h0, hεh0_pos, hεh0⟩ := Metric.continuousAt_iff.mp hh0_at (1 / 64 : ℝ) (by norm_num)
  let r_1 : ℝ := min (r_g / 8) (1 / 16)
  let ε_h : ℝ := min (r_g / 8) (ε_h0 / 2)
  refine ⟨δ_s, ε_h, r_1, U_H, H_inv, hδs0, min_le_right _ _,
    lt_min (by positivity) (half_pos hεh0_pos), lt_min (by positivity) (by norm_num),
    min_le_right _ _, hUH_open, hUH_sub,
    fun α t v hα ht hv => bdyV2_mem_thickening_seamK0
      (hα.trans_le (min_le_left _ _)) (ht.trans_le (min_le_left _ _)) (by
        have hEqv : (WithLp.toLp 2 ![v 0, v 1] : Euc 2) = v := by ext i; fin_cases i <;> rfl
        rw [hEqv]; linarith),
    hHinv_left, ?_⟩
  intro ε₁ hε₁0 hε₁le
  have hWg_box : ∀ (s : ℝ) (v : Euc 2), |s| ≤ ε_h → ‖v‖ < 1 + r_g / 4 →
      WithLp.toLp 2 ![0, s, v 0, v 1] ∈ W_g := fun s v hs hv =>
    hrg_sub <| bdyV2_mem_thickening_seamK0 (by simp; positivity)
      (by linarith [hs.trans (min_le_left _ _)])
      (by have hEqv : (WithLp.toLp 2 ![v 0, v 1] : Euc 2) = v := by ext i; fin_cases i <;> rfl
          rw [hEqv]; exact hv)
  have hε₁_abs : |ε₁| ≤ ε_h := by rw [abs_of_pos hε₁0]; exact hε₁le
  let t_fn : Euc 2 → ℝ := fun v => (H_inv (WithLp.toLp 2 ![0, ε₁, v 0, v 1])) 1
  have hmap_c : Continuous (fun v : Euc 2 => (WithLp.toLp 2 ![0, ε₁, v 0, v 1] : Euc4)) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp <| continuous_pi fun i => by
      fin_cases i
      · exact continuous_const
      · exact continuous_const
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hinv_c : ContinuousOn (fun v : Euc 2 => H_inv (WithLp.toLp 2 ![0, ε₁, v 0, v 1]))
      (Metric.ball (0 : Euc 2) (1 + r_g / 4)) :=
    hHinv_cd.continuousOn.comp hmap_c.continuousOn fun v hv => (hWg_box ε₁ v hε₁_abs (mem_ball_zero_iff.mp hv)).1
  have htfn_c : ContinuousOn t_fn (Metric.ball (0 : Euc 2) (1 + r_g / 4)) :=
    (bdyV2_euc4_proj_cd 1).continuous.comp_continuousOn hinv_c
  have htfn_pos : ∀ v ∈ Metric.closedBall (0 : Euc 2) 1, 0 < t_fn v := fun v hv => by
    let g : ℝ → ℝ := fun s => (H_inv (WithLp.toLp 2 ![0, s, v 0, v 1])) 1
    have hg0 : g 0 = 0 := by
      have hv2 : v 0 ^ 2 + v 1 ^ 2 ≤ 1 := by
        have : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        nlinarith [mem_closedBall_zero_iff.mp hv, norm_nonneg v]
      dsimp only [g]; rw [hHinv_id _ ⟨by simp, by simp, hv2⟩]; simp
    have hgd : ∀ s ∈ Set.Icc (0 : ℝ) ε₁,
        HasDerivAt g ((fderiv ℝ H_inv (WithLp.toLp 2 ![0, s, v 0, v 1]) bdyV2E1) 1) s ∧
        0 < (fderiv ℝ H_inv (WithLp.toLp 2 ![0, s, v 0, v 1]) bdyV2E1) 1 := fun s hs => by
      have hwg := hWg_box s v (by rw [abs_of_nonneg hs.1]; exact hs.2.trans hε₁le)
        (by linarith [mem_closedBall_zero_iff.mp hv])
      have hfd := ((hHinv_cd.contDiffAt (hVH_open.mem_nhds hwg.1)).differentiableAt (by simp)).hasFDerivAt
      have hln := bdyV2_hasDerivAt_euc4_mk (hasDerivAt_const s (0 : ℝ)) (hasDerivAt_id s)
        (hasDerivAt_const s (v 0)) (hasDerivAt_const s (v 1))
      exact ⟨(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt.comp_hasDerivAt s
        (hfd.comp_hasDerivAt s hln), hwg.2.2.1⟩
    have hsm := strictMonoOn_of_deriv_pos (convex_Icc 0 ε₁)
      (fun s hs => (hgd s hs).1.continuousAt.continuousWithinAt)
      (fun s hs => by rw [(hgd s (interior_subset hs)).1.deriv]; exact (hgd s (interior_subset hs)).2)
    have := hsm ⟨le_rfl, hε₁0.le⟩ ⟨hε₁0.le, le_rfl⟩ hε₁0
    rwa [hg0] at this
  have hcb1_sub : Metric.closedBall (0 : Euc 2) 1 ⊆ Metric.ball (0 : Euc 2) (1 + r_g / 4) :=
    Metric.closedBall_subset_ball (by linarith [hrg0])
  obtain ⟨v_m, hvm_mem, hvm_le⟩ := (isCompact_closedBall (0 : Euc 2) 1).exists_isMinOn
    ⟨0, mem_closedBall_self zero_le_one⟩ (htfn_c.mono hcb1_sub)
  let t_lo : ℝ := t_fn v_m / 2
  have htlo_pos : 0 < t_lo := half_pos (htfn_pos v_m hvm_mem)
  obtain ⟨r_t, hrt0, hrt_sub⟩ := (isCompact_closedBall (0 : Euc 2) 1).exists_thickening_subset_open
    (htfn_c.isOpen_inter_preimage Metric.isOpen_ball (isOpen_Ioi (a := t_lo)))
    fun v hv => ⟨hcb1_sub hv, show t_lo < t_fn v by
      have hle : t_fn v_m ≤ t_fn v := hvm_le hv
      dsimp only [t_lo]; linarith [hle, htfn_pos v_m hvm_mem]⟩
  let r_pos : ℝ := min r_1 (r_t / 2)
  have hrpos0 : 0 < r_pos := lt_min (lt_min (by positivity) (by norm_num)) (half_pos hrt0)
  have hrpos_lt : r_pos < r_g / 4 := by
    have : r_pos ≤ r_g / 8 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have htfn_ge : ∀ v : Euc 2, ‖v‖ ≤ 1 + r_pos → t_lo ≤ t_fn v := fun v hv => by
    let v' : Euc 2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
    refine (hrt_sub (Metric.mem_thickening_iff.mpr ⟨v', ?_, ?_⟩)).2.le
    · dsimp only [v']; split_ifs with h
      · exact mem_closedBall_zero_iff.mpr h
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr fun hz => by rw [hz, norm_zero] at h; linarith)]
    · rw [dist_eq_norm]; dsimp only [v']; split_ifs with h
      · rw [sub_self, norm_zero]; exact hrt0
      · have hpos : 0 < ‖v‖ := by linarith
        rw [show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by rw [sub_smul, one_smul],
          norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ (le_of_not_ge h))),
          sub_mul, one_mul, inv_mul_cancel₀ hpos.ne']
        linarith [min_le_right r_1 (r_t / 2)]
  refine ⟨t_lo, t_fn 0, r_pos, htlo_pos, htfn_ge 0 (by simp; linarith),
    (abs_le.mp (hWg_box ε₁ 0 hε₁_abs (by simp; positivity)).2.2.2.2.le).2,
    hrpos0, min_le_left _ _, ?_,
    hinv_c.mono (Metric.closedBall_subset_ball (by linarith)), rfl, ?_⟩
  · intro v hv y
    have hwg := hWg_box ε₁ v hε₁_abs (by linarith)
    have hHy : H (H_inv y) = y := hHinv_right y hwg.1
    exact ⟨hHinv_mem y hwg.1,
      congrArg (fun w : Euc4 => w 0) hHy, congrArg (fun w : Euc4 => w 1) hHy,
      congrArg (fun w : Euc4 => w 2) hHy, congrArg (fun w : Euc4 => w 3) hHy,
      hwg.2.2.2.1.le, htfn_ge v hv, (abs_le.mp hwg.2.2.2.2.le).2⟩
  · intro r₀ hr₀0 hr₀le h
    have hr₀_16 : r₀ ≤ 1 / 16 := (hr₀le.trans (min_le_left _ _)).trans (min_le_right _ _)
    have hCB_sub : Metric.closedBall (0 : Euc 2) (1 + r₀) ⊆ Metric.ball (0 : Euc 2) (1 + r_g / 4) :=
      Metric.closedBall_subset_ball (by linarith)
    have hh_cd : ContDiffOn ℝ ∞ h (Metric.ball (0 : Euc 2) (1 + r_g / 4)) := fun v hv => by
      have h1 : ContDiffAt ℝ ∞ (fun w : Euc 2 => (WithLp.toLp 2 ![0, ε₁, w 0, w 1] : Euc4)) v :=
        (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.contDiffAt.comp v <| contDiffAt_pi.mpr fun i => by
          fin_cases i
          · exact contDiffAt_const
          · exact contDiffAt_const
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt
      exact ((hhPair_cd.contDiffAt (hVH_open.mem_nhds
        (hWg_box ε₁ v hε₁_abs (mem_ball_zero_iff.mp hv)).1)).comp v h1).contDiffWithinAt
    have hh0_le : ‖h 0‖ ≤ 1 / 64 := by
      have := hεh0 (show dist ε₁ 0 < ε_h0 by
        rw [Real.dist_eq, sub_zero, abs_of_pos hε₁0]
        exact (hε₁le.trans (min_le_right _ _)).trans_lt (half_lt_self hεh0_pos))
      rw [hh0_z, dist_zero_right] at this; exact this.le
    have hDh64 : ∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + r₀),
        ‖fderiv ℝ h v - ContinuousLinearMap.id ℝ (Euc 2)‖ ≤ 1 / 64 := fun v hv => by
      have hwg := hWg_box ε₁ v hε₁_abs (by linarith [mem_closedBall_zero_iff.mp hv])
      change ‖fderiv ℝ (fun w : Euc 2 => hPair (WithLp.toLp 2 ![0, ε₁, w 0, w 1])) v - _‖ ≤ _
      rw [hhMap_fd ε₁ v hwg.1]; exact hwg.2.1.le
    obtain ⟨_, _, hsph_lb, hray_disj⟩ := bdyV2_star_shaped_ray_disjoint_of_deriv_near_id
      hr₀0 (by linarith) Metric.isOpen_ball hCB_sub hh_cd (by linarith)
      fun v hv => (hDh64 v hv).trans (by norm_num)
    have herr64 : ∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + r₀),
        ‖h v - v‖ ≤ 1 / 64 + (1 / 64 : ℝ) * ‖v‖ := fun v hv => by
      have hfd : ∀ x ∈ Metric.closedBall (0 : Euc 2) (1 + r₀),
          HasFDerivWithinAt (fun w => h w - w) (fderiv ℝ h x - ContinuousLinearMap.id ℝ (Euc 2))
            (Metric.closedBall (0 : Euc 2) (1 + r₀)) x := fun x hx =>
        (((hh_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hCB_sub hx))).differentiableAt
          (by simp)).hasFDerivAt.sub (hasFDerivAt_id x)).hasFDerivWithinAt
      have hbd := (convex_closedBall (0 : Euc 2) (1 + r₀)).norm_image_sub_le_of_norm_hasFDerivWithin_le
        hfd hDh64 (mem_closedBall_self (by linarith)) hv
      simp only [sub_zero] at hbd
      calc ‖h v - v‖ = ‖((h v - v) - h 0) + h 0‖ := by abel_nf
        _ ≤ ‖(h v - v) - h 0‖ + ‖h 0‖ := norm_add_le _ _
        _ ≤ (1 / 64 : ℝ) * ‖v‖ + 1 / 64 := add_le_add hbd hh0_le
        _ = 1 / 64 + (1 / 64 : ℝ) * ‖v‖ := by ring
    exact ⟨herr64, hsph_lb, hray_disj, hh_cd.continuousOn.mono hCB_sub⟩

end SignedAttachSliceHelpers

section MasterTheorem

set_option maxHeartbeats 800000 in
/-- **Master Signed Stage-2 Attaching-Slice Exit (`bdyV2_stage2_attach_slice_exit_4d`)**:
Works uniformly for ALL `(isB ancPos : Bool)` (including `GA` at `-s32cOrthoS1` and `GB` at `+s32cOrthoS1`),
with zero `r₀`-vs-`ε₁` quantifier conflict! -/
theorem bdyV2_stage2_attach_slice_exit_4d
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (isB ancPos : Bool)
    {G_tor : Euc4 → M} {U_tor : Set Euc4}
    (hUtor_open : IsOpen U_tor)
    (hTor_dom : modelPuncturedTorus4D ⊆ U_tor)
    (hTor_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_tor U_tor)
    (hTor_bij : ∀ z ∈ U_tor, Function.Bijective (fderiv ℝ (chartAt Euc4 (G_tor z) ∘ G_tor) z))
    (hTor_inj : Set.InjOn G_tor modelPuncturedTorus4D)
    {G_base : Euc4 → M} {U_base : Set Euc4}
    (hUbase_open : IsOpen U_base)
    (hBase_dom : handleToEuc4 '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖} ⊆ U_base)
    (hBase_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_base U_base)
    (hBase_bij : ∀ x ∈ U_base, Function.Bijective (fderiv ℝ (chartAt Euc4 (G_base x) ∘ G_base) x))
    (hAgree : ∀ p : attachingRegion,
      G_base (handleToEuc4 p.1) = G_tor (if isB then torusBasisBMap p else torusBasisAMap p))
    (hDisj_int : ∀ (u v : Euc 2), (1 / 2 : ℝ) ≤ ‖u‖ → ‖u‖ < 1 → ‖v‖ ≤ 1 →
      G_base (euc2ProdToEuc4 (u, v)) ∉ G_tor '' modelPuncturedTorus4D) :
    ∃ (δ_seam ε_star : ℝ), 0 < δ_seam ∧ δ_seam ≤ 1 / 4 ∧ 0 < ε_star ∧ ε_star ≤ 1 / 8 ∧
      (∀ (y x s : ℝ), |s| ≤ ε_star →
        bdyV2_tau isB ancPos (WithLp.toLp 2 ![0, y, x, s]) ∈ U_tor) ∧
      ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ ≤ ε_star →
        ∃ (t_lo t_hi α_hi t_anc r_pos : ℝ),
          0 < t_lo ∧ t_lo ≤ t_anc ∧ t_anc ≤ t_hi ∧ t_hi < δ_seam ∧
          0 < α_hi ∧ α_hi < δ_seam ∧ 0 < r_pos ∧ r_pos ≤ 1 / 16 ∧
          ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_pos →
            ∃ (p_in : C(BoundaryS1, Euc 2)) (θ₀ : ℝ) (H_seam : C(unitInterval × BoundaryS1, M)),
              (∀ z : BoundaryS1,
                (3 / 32 : ℝ) ≤ ‖p_in z‖ ∧ |(p_in z) 0| ≤ 3 / 20 ∧ |(p_in z) 1| ≤ 3 / 20) ∧
              θ₀ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
              (p_in (r2bUnitCircle θ₀)) 0 = 0 ∧
              (1 / 16 : ℝ) < (p_in (r2bUnitCircle θ₀)) 1 ∧
              (∀ (z : BoundaryS1) (lam : ℝ), 1 ≤ lam →
                |lam * (p_in z) 0| ≤ Real.pi → |lam * (p_in z) 1| ≤ Real.pi →
                ∀ (α t : ℝ) (v : Euc 2), |α| < δ_seam → 0 ≤ t → t < δ_seam → ‖v‖ ≤ 1 →
                  G_tor (bdyV2_tau isB ancPos
                      (WithLp.toLp 2 ![0, lam * (p_in z) 1, lam * (p_in z) 0, ε₁])) ≠
                    G_base (euc2ProdToEuc4 ((1 - t) • rotAngle2D α (bdyV2Ortho ancPos).1, v))) ∧
              (∀ (y : ℝ), |y| ≤ Real.pi →
                ∀ (α t : ℝ) (v : Euc 2), |α| < δ_seam → 0 ≤ t → t < δ_seam → ‖v‖ ≤ 1 →
                  G_tor (bdyV2_tau isB ancPos (WithLp.toLp 2 ![0, y, Real.pi, ε₁])) ≠
                    G_base (euc2ProdToEuc4 ((1 - t) • rotAngle2D α (bdyV2Ortho ancPos).1, v))) ∧
              (∀ z : BoundaryS1, H_seam (0, z) =
                G_base (euc2ProdToEuc4 ((1 - t_anc) • (bdyV2Ortho ancPos).1, (1 + r₀) • z.1))) ∧
              (∀ z : BoundaryS1, H_seam (1, z) =
                G_tor (bdyV2_tau isB ancPos (WithLp.toLp 2 ![0, (p_in z) 1, (p_in z) 0, ε₁]))) ∧
              (∀ (τ : unitInterval) (z : BoundaryS1),
                ∃ (α t : ℝ), |α| ≤ α_hi ∧ t_lo ≤ t ∧ t ≤ t_hi ∧
                  H_seam (τ, z) =
                    G_base (euc2ProdToEuc4 ((1 - t) • rotAngle2D α (bdyV2Ortho ancPos).1,
                      (1 + r₀) • z.1))) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  -- 1. Injective open collar `U_tor_inj` + `C^∞` inverse `G_tor_inv`:
  have hMod_cpt : IsCompact modelPuncturedTorus4D := by
    have hP_cl : IsClosed torusPunctured2D :=
      isClosed_le continuous_const
        ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    exact (hP_cl.isCompact.prod isCompact_univ).image
      (s32c_torusThickMap_continuous.comp
        ((((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨r_tor, hrtor0, hrtor_sub, hrtor_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hUtor_open hMod_cpt hTor_dom hTor_cd hTor_bij hTor_inj
  let U_tor_inj : Set Euc4 := Metric.thickening r_tor modelPuncturedTorus4D
  obtain ⟨hWtor_open, G_tor_inv, hGti_cd, hGti_left, _⟩ :=
    bdyV2_open_inv_of_injOn Metric.isOpen_thickening (hTor_cd.mono hrtor_sub)
      (fun z hz => hTor_bij z (hrtor_sub hz)) hrtor_inj
  let ε_cyl : ℝ := min (1 / 8 : ℝ) (r_tor / 2)
  have hεcyl0 : 0 < ε_cyl := lt_min (by norm_num) (by positivity)
  have hCyl_in_Uti : ∀ (y x s : ℝ), |s| ≤ ε_cyl →
      bdyV2_tau isB ancPos (WithLp.toLp 2 ![0, y, x, s]) ∈ U_tor_inj := fun y x s hs => by
    let u0 : BoundaryS1 := bdyV2Ortho ancPos
    let dφ : BoundaryS1 := ⟨-(r2bUnitCircle y : Euc 2), by
      rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
    let nv0 : ClosedD2 := ⟨bdyV2NormSgn isB • (r2bUnitCircle x : Euc 2), by
      rw [ClosedD2, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        show |bdyV2NormSgn isB| = 1 by cases isB <;> simp [bdyV2NormSgn],
        norm_eq_one_of_boundaryS1, mul_one]⟩
    have hmem0 : bdyV2_tau isB ancPos (WithLp.toLp 2 ![0, y, x, 0]) ∈ modelPuncturedTorus4D := by
      have hq : bdyV2_tau isB ancPos (WithLp.toLp 2 ![0, y, x, 0]) =
          if isB then torusThickMap dφ.1 u0.1 nv0.1 else torusThickMap u0.1 dφ.1 nv0.1 := by
        unfold bdyV2_tau; simp [u0, dφ, nv0, rotAngle2D_zero]
      rw [hq]; cases isB
      · exact ⟨((u0, dφ), nv0), ⟨bdyV2Ortho_mem_torusPunctured2D_left ancPos dφ, trivial⟩, rfl⟩
      · exact ⟨((dφ, u0), nv0), ⟨bdyV2Ortho_mem_torusPunctured2D_right ancPos dφ, trivial⟩, rfl⟩
    refine Metric.mem_thickening_iff.mpr ⟨_, hmem0, ?_⟩
    rw [dist_eq_norm]
    let nv_s : Euc 2 := ((1 + s) * bdyV2NormSgn isB) • (r2bUnitCircle x : Euc 2)
    have hvn : ‖nv_s - nv0.1‖ = |s| := by
      dsimp only [nv_s, nv0]
      rw [← sub_smul, show (1 + s) * bdyV2NormSgn isB - bdyV2NormSgn isB = s * bdyV2NormSgn isB by ring,
        norm_smul, Real.norm_eq_abs, abs_mul,
        show |bdyV2NormSgn isB| = 1 by cases isB <;> simp [bdyV2NormSgn],
        mul_one, norm_eq_one_of_boundaryS1, mul_one]
    have hnd : ‖bdyV2_tau isB ancPos (WithLp.toLp 2 ![0, y, x, s]) -
        bdyV2_tau isB ancPos (WithLp.toLp 2 ![0, y, x, 0])‖ = (1 / 4 : ℝ) * |s| := by
      have hq_s : bdyV2_tau isB ancPos (WithLp.toLp 2 ![0, y, x, s]) =
          if isB then torusThickMap dφ.1 u0.1 nv_s else torusThickMap u0.1 dφ.1 nv_s := by
        unfold bdyV2_tau; simp [u0, dφ, nv_s, rotAngle2D_zero]
      have hq_0 : bdyV2_tau isB ancPos (WithLp.toLp 2 ![0, y, x, 0]) =
          if isB then torusThickMap dφ.1 u0.1 nv0.1 else torusThickMap u0.1 dφ.1 nv0.1 := by
        unfold bdyV2_tau; simp [u0, dφ, nv0, rotAngle2D_zero]
      rw [hq_s, hq_0]; cases isB
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [bdyV2_torusThickMap_sub_v_norm, hvn]
      · simp only [↓reduceIte]; rw [bdyV2_torusThickMap_sub_v_norm, hvn]
    rw [hnd]; linarith [hs.trans (min_le_right _ _)]
  -- 2. Define transition map `Ψ x = bdyV2_tau_inv (G_tor_inv (G_base (E_col x)))`:
  let E_col := bdyV2BaseCollarMap ancPos
  let W_dom : Set M := G_tor '' (U_tor_inj ∩ bdyV2_tauDom isB ancPos)
  have hWdom_open : IsOpen W_dom :=
    (bdyV2_open_inv_of_injOn (Metric.isOpen_thickening.inter (bdyV2_tauDom_isOpen isB ancPos))
      (hTor_cd.mono (inter_subset_left.trans hrtor_sub))
      (fun z hz => hTor_bij z (hrtor_sub hz.1)) (hrtor_inj.mono inter_subset_left)).1
  let U_Ψ : Set Euc4 := E_col ⁻¹' (U_base ∩ G_base ⁻¹' W_dom)
  have hUΨ_open : IsOpen U_Ψ :=
    (hBase_cd.continuousOn.isOpen_inter_preimage hUbase_open hWdom_open).preimage
      (bdyV2BaseCollarMap_contDiff ancPos).continuous
  let Ψ : Euc4 → Euc4 := fun x => bdyV2_tau_inv isB ancPos (G_tor_inv (G_base (E_col x)))
  have hG_rec : ∀ x ∈ U_Ψ, bdyV2_tau isB ancPos (Ψ x) ∈ U_tor_inj ∧
      G_base (E_col x) = G_tor (bdyV2_tau isB ancPos (Ψ x)) := fun x hx => by
    rcases hx.2 with ⟨z, ⟨hz_uti, hz_td⟩, hz_eq⟩
    dsimp only [Ψ]; rw [← hz_eq, hGti_left z hz_uti, bdyV2_tau_rightInv isB ancPos hz_td]
    exact ⟨hz_uti, rfl⟩
  have hseam : ∀ (α v₀ v₁ : ℝ), |α| < Real.pi / 2 → v₀ ^ 2 + v₁ ^ 2 ≤ 1 →
      WithLp.toLp 2 ![α, 0, v₀, v₁] ∈ U_Ψ ∧
      Ψ (WithLp.toLp 2 ![α, 0, v₀, v₁]) = WithLp.toLp 2 ![α, (1 / 8 : ℝ) * v₀, (1 / 8 : ℝ) * v₁, 0] := by
    intro α v₀ v₁ hα hv
    let uα : BoundaryS1 := ⟨rotAngle2D α (bdyV2Ortho ancPos).1, by
      rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
    let vD : ClosedD2 := ⟨WithLp.toLp 2 ![v₀, v₁], by
      rw [ClosedD2, mem_closedBall_zero_iff]
      have : ‖(WithLp.toLp 2 ![v₀, v₁] : Euc 2)‖ ^ 2 = v₀ ^ 2 + v₁ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![v₀, v₁] : Euc 2)]⟩
    let p_att : attachingRegion := ⟨(⟨uα.1, sphere_subset_closedBall uα.2⟩, vD), uα.2⟩
    have hEx : E_col (WithLp.toLp 2 ![α, 0, v₀, v₁]) = handleToEuc4 p_att.1 := by
      simp [E_col, bdyV2BaseCollarMap, handleToEuc4, p_att, uα, vD]
    have hEx_base : E_col (WithLp.toLp 2 ![α, 0, v₀, v₁]) ∈ U_base := hBase_dom ⟨p_att.1, by
      change (1 / 2 : ℝ) ≤ ‖uα.1‖; rw [norm_eq_one_of_boundaryS1]; norm_num, hEx.symm⟩
    let q : Euc4 := WithLp.toLp 2 ![α, (1 / 8 : ℝ) * v₀, (1 / 8 : ℝ) * v₁, 0]
    have hv0 : |v₀| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg v₁]
    have hv1 : |v₁| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg v₀]
    have hq1 : |q 1| < Real.pi / 2 := by
      change |(1 / 8 : ℝ) * v₀| < _; rw [abs_mul, abs_of_pos (by norm_num)]; linarith
    have hq2 : |q 2| < Real.pi / 2 := by
      change |(1 / 8 : ℝ) * v₁| < _; rw [abs_mul, abs_of_pos (by norm_num)]; linarith
    have hq_tau := bdyV2_tau_mem_tauDom_and_leftInv isB ancPos (q := q) hα hq1 hq2 (by simp [q])
    have hq_mod : bdyV2_tau isB ancPos q ∈ modelPuncturedTorus4D :=
      (bdyV2_tau_mem_modelPunc_iff isB ancPos hq1 (by simp [q])).mpr (by simp [q])
    have hGeq : G_base (E_col (WithLp.toLp 2 ![α, 0, v₀, v₁])) = G_tor (bdyV2_tau isB ancPos q) := by
      rw [hEx, hAgree p_att]; exact congrArg G_tor (bdyV2_tau_basis_eq isB ancPos α vD).symm
    have hq_uti := Metric.self_subset_thickening hrtor0 modelPuncturedTorus4D hq_mod
    refine ⟨⟨hEx_base, _, ⟨hq_uti, hq_tau.1⟩, hGeq.symm⟩, ?_⟩
    dsimp only [Ψ]; rw [hGeq, hGti_left _ hq_uti, hq_tau.2]
  have hK0_UΨ : bdyV2SeamK0 ⊆ U_Ψ := fun x hx => by
    have : x = WithLp.toLp 2 ![0, 0, x 2, x 3] := by ext i; fin_cases i <;> simp [hx.1, hx.2.1]
    rw [this]; exact (hseam 0 (x 2) (x 3) (by simp; positivity) hx.2.2).1
  have hΨ_cd : ContDiffOn ℝ ∞ Ψ U_Ψ := fun x hx => by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (G_base ∘ E_col) x :=
      (hBase_cd.contMDiffAt (hUbase_open.mem_nhds hx.1)).comp x
        (contMDiffAt_iff_contDiffAt.mpr (bdyV2BaseCollarMap_contDiff ancPos).contDiffAt)
    rcases hx.2 with ⟨z, ⟨hz_uti, hz_td⟩, hz_eq⟩
    have h2 := hGti_cd.contMDiffAt (hWtor_open.mem_nhds ⟨z, hz_uti, hz_eq⟩)
    have h3 : ContDiffAt ℝ ∞ (bdyV2_tau_inv isB ancPos) (G_tor_inv (G_base (E_col x))) := by
      rw [← hz_eq, hGti_left z hz_uti]
      exact (bdyV2_tau_inv_contDiffOn isB ancPos).contDiffAt
        ((bdyV2_tauDom_isOpen isB ancPos).mem_nhds hz_td)
    exact (h3.comp x (contMDiffAt_iff_contDiffAt.mp (h2.comp x h1))).contDiffWithinAt
  let U_sm : Set Euc4 := U_Ψ ∩
    {x | |Ψ x 1| < Real.pi / 4 ∧ |Ψ x 2| < Real.pi / 4 ∧ |Ψ x 3| < 1 / 4}
  have hUsm_open : IsOpen U_sm := by
    have hp (i : Fin 4) := (bdyV2_euc4_proj_cd i).continuous.abs.comp_continuousOn hΨ_cd.continuousOn
    have hEq : U_sm = (U_Ψ ∩ {x | |Ψ x 1| < Real.pi / 4}) ∩
        (U_Ψ ∩ {x | |Ψ x 2| < Real.pi / 4}) ∩ (U_Ψ ∩ {x | |Ψ x 3| < 1 / 4}) := by
      ext x; simp only [U_sm, mem_inter_iff, mem_ofPred_eq]; tauto
    rw [hEq]
    exact (((hp 1).isOpen_inter_preimage hUΨ_open isOpen_Iio).inter
      ((hp 2).isOpen_inter_preimage hUΨ_open isOpen_Iio)).inter
      ((hp 3).isOpen_inter_preimage hUΨ_open isOpen_Iio)
  have hK0_sm : bdyV2SeamK0 ⊆ U_sm := fun x hx => by
    have hxeq : x = WithLp.toLp 2 ![0, 0, x 2, x 3] := by ext i; fin_cases i <;> simp [hx.1, hx.2.1]
    have hs := hseam 0 (x 2) (x 3) (by simp; positivity) hx.2.2
    have hv0 : |x 2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [hx.2.2, sq_nonneg (x 3)]
    have hv1 : |x 3| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [hx.2.2, sq_nonneg (x 2)]
    rw [hxeq]; refine ⟨hs.1, ?_, ?_, ?_⟩
    · rw [hs.2]; change |(1 / 8 : ℝ) * x 2| < _; rw [abs_mul, abs_of_pos (by norm_num)]; linarith
    · rw [hs.2]; change |(1 / 8 : ℝ) * x 3| < _; rw [abs_mul, abs_of_pos (by norm_num)]; linarith
    · rw [hs.2]; change |(0 : ℝ)| < 1 / 4; norm_num
  obtain ⟨r_Ψ_raw, hrΨ_raw, hrΨ_sub⟩ := bdyV2_isCompact_seamK0.exists_thickening_subset_open hUsm_open hK0_sm
  let r_Ψ : ℝ := min r_Ψ_raw (1 / 4)
  have hrΨ0 : 0 < r_Ψ := lt_min hrΨ_raw (by norm_num)
  -- 3. Strict Hopf derivative `0 < (fderiv ℝ Ψ x bdyV2E1) 3` on `bdyV2SeamK0`:
  have hcols := bdyV2_seam_fderiv_cols hUΨ_open hK0_UΨ hΨ_cd fun α v₀ v₁ hα hv => (hseam α v₀ v₁ hα hv).2
  have hc_pos : ∀ x ∈ bdyV2SeamK0, 0 < (fderiv ℝ Ψ x bdyV2E1) 3 := fun x hx => by
    have hxU := hK0_UΨ hx
    have hbij : Function.Bijective (fderiv ℝ Ψ x) := by
      rcases hxU.2 with ⟨z, ⟨hz_uti, hz_td⟩, hz_eq⟩
      let y : M := G_base (E_col x)
      let ψM := chartAt Euc4 y
      have hy_src : y ∈ ψM.source := mem_chart_source Euc4 y
      have hE_bij : Function.Bijective (fderiv ℝ E_col x) := by
        have : x = WithLp.toLp 2 ![0, 0, x 2, x 3] := by ext i; fin_cases i <;> simp [hx.1, hx.2.1]
        rw [this]; exact bdyV2BaseCollarMap_fderiv_bij ancPos (x 2) (x 3)
      have hGti_cd_at : ContDiffAt ℝ ∞ (G_tor_inv ∘ ψM.symm) (ψM y) := by
        have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_tor_inv (ψM.symm (ψM y)) := by
          rw [ψM.left_inv hy_src]; exact hGti_cd.contMDiffAt (hWtor_open.mem_nhds ⟨z, hz_uti, hz_eq⟩)
        have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ψM.symm (ψM y) :=
          (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := y)).contMDiffAt
            (ψM.open_target.mem_nhds (ψM.map_source hy_src))
        exact contMDiffAt_iff_contDiffAt.mp (h1.comp (ψM y) h2)
      have hGt_cd_at : ContDiffAt ℝ ∞ (ψM ∘ G_tor) z := by
        have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ψM (G_tor z) :=
          (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := y)).contMDiffAt
            (ψM.open_source.mem_nhds (by rw [hz_eq]; exact hy_src))
        exact contMDiffAt_iff_contDiffAt.mp (h1.comp z
          (hTor_cd.contMDiffAt (hUtor_open.mem_nhds (hrtor_sub hz_uti))))
      have hGti_bij : Function.Bijective (fderiv ℝ (G_tor_inv ∘ ψM.symm) (ψM y)) := by
        have hcid : (G_tor_inv ∘ ψM.symm) ∘ (ψM ∘ G_tor) =ᶠ[𝓝 z] id := by
          have hO := (hTor_cd.mono hrtor_sub).continuousOn.isOpen_inter_preimage Metric.isOpen_thickening ψM.open_source
          filter_upwards [hO.mem_nhds ⟨hz_uti, show G_tor z ∈ ψM.source by rw [hz_eq]; exact hy_src⟩] with w hw
          change G_tor_inv (ψM.symm (ψM (G_tor w))) = w; rw [ψM.left_inv hw.2, hGti_left w hw.1]
        have hgz : (ψM ∘ G_tor) z = ψM y := congrArg ψM hz_eq
        have hd := fderiv_comp z (hgz.symm ▸ hGti_cd_at.differentiableAt (by simp))
          (hGt_cd_at.differentiableAt (by simp))
        rw [hcid.fderiv_eq, fderiv_id, hgz] at hd
        have hsurj : Function.Surjective (fderiv ℝ (G_tor_inv ∘ ψM.symm) (ψM y)) := fun w =>
          ⟨fderiv ℝ (ψM ∘ G_tor) z w, by
            simpa using congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w) hd.symm⟩
        exact ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
      have hTau_bij : Function.Bijective (fderiv ℝ (bdyV2_tau_inv isB ancPos) z) := by
        have hcid : bdyV2_tau isB ancPos ∘ bdyV2_tau_inv isB ancPos =ᶠ[𝓝 z] id := by
          filter_upwards [(bdyV2_tauDom_isOpen isB ancPos).mem_nhds hz_td] with w hw
          exact bdyV2_tau_rightInv isB ancPos hw
        have hd := fderiv_comp z ((bdyV2_tau_contDiff isB ancPos).contDiffAt.differentiableAt (by simp))
          (((bdyV2_tau_inv_contDiffOn isB ancPos).contDiffAt
            ((bdyV2_tauDom_isOpen isB ancPos).mem_nhds hz_td)).differentiableAt (by simp))
        rw [hcid.fderiv_eq, fderiv_id] at hd
        have hinj : Function.Injective (fderiv ℝ (bdyV2_tau_inv isB ancPos) z) := fun u v huv => by
          have hu := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L u) hd.symm
          have hv := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hd.symm
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hu hv
          rw [huv] at hu; exact hu.symm.trans hv
        exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      have hΨ_ev : Ψ =ᶠ[𝓝 x]
          bdyV2_tau_inv isB ancPos ∘ (G_tor_inv ∘ ψM.symm) ∘ (ψM ∘ G_base) ∘ E_col := by
        have hO := (hBase_cd.continuousOn.isOpen_inter_preimage hUbase_open ψM.open_source).preimage
          (bdyV2BaseCollarMap_contDiff ancPos).continuous
        filter_upwards [hO.mem_nhds ⟨hxU.1, hy_src⟩] with w hw
        change bdyV2_tau_inv isB ancPos (G_tor_inv (G_base (E_col w))) =
          bdyV2_tau_inv isB ancPos (G_tor_inv (ψM.symm (ψM (G_base (E_col w)))))
        rw [ψM.left_inv hw.2]
      have hGb_cd : ContDiffAt ℝ ∞ (ψM ∘ G_base) (E_col x) :=
        contMDiffAt_iff_contDiffAt.mp <|
          ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := y)).contMDiffAt
            (ψM.open_source.mem_nhds hy_src)).comp (E_col x)
            (hBase_cd.contMDiffAt (hUbase_open.mem_nhds hxU.1))
      have hd1 := (hGb_cd.differentiableAt (by simp)).hasFDerivAt.comp x
        ((bdyV2BaseCollarMap_contDiff ancPos).contDiffAt.differentiableAt (by simp)).hasFDerivAt
      have hd2 := (hGti_cd_at.differentiableAt (by simp)).hasFDerivAt.comp x hd1
      have hti_at : HasFDerivAt (bdyV2_tau_inv isB ancPos) (fderiv ℝ (bdyV2_tau_inv isB ancPos) z)
          ((G_tor_inv ∘ ψM.symm) (ψM y)) := by
        have hzy : (G_tor_inv ∘ ψM.symm) (ψM y) = z := by
          change G_tor_inv (ψM.symm (ψM y)) = z; rw [ψM.left_inv hy_src]
          change G_tor_inv (G_base (E_col x)) = z; rw [← hz_eq, hGti_left z hz_uti]
        rw [hzy]
        exact (((bdyV2_tau_inv_contDiffOn isB ancPos).contDiffAt
          ((bdyV2_tauDom_isOpen isB ancPos).mem_nhds hz_td)).differentiableAt (by simp)).hasFDerivAt
      rw [hΨ_ev.fderiv_eq, (hti_at.comp x hd2).fderiv]
      exact hTau_bij.comp (hGti_bij.comp ((hBase_bij (E_col x) hxU.1).comp hE_bij))
    have hne : (fderiv ℝ Ψ x bdyV2E1) 3 ≠ 0 := fun h0 => by
      obtain ⟨hc0, hc2, hc3⟩ := hcols x hx
      let a := (fderiv ℝ Ψ x bdyV2E1) 0; let b := (fderiv ℝ Ψ x bdyV2E1) 1; let c := (fderiv ℝ Ψ x bdyV2E1) 2
      have hcomb : fderiv ℝ Ψ x bdyV2E1 =
          fderiv ℝ Ψ x (a • bdyV2E0 + (8 * b) • bdyV2E2 + (8 * c) • bdyV2E3) := by
        rw [map_add, map_add, map_smul, map_smul, map_smul, hc0, hc2, hc3]
        ext i; fin_cases i
        · simp [a, bdyV2E0, bdyV2E1, bdyV2E2]
        · simp [b, bdyV2E0, bdyV2E1, bdyV2E2]; ring
        · simp [c, bdyV2E0, bdyV2E1, bdyV2E2]; ring
        · show ((fderiv ℝ Ψ x) bdyV2E1) 3 =
              (a • bdyV2E0 + (8 * b) • (1 / 8 : ℝ) • bdyV2E1 + (8 * c) • (1 / 8 : ℝ) • bdyV2E2) 3
          rw [h0]
          change (0 : ℝ) = a * 0 + (8 * b) * ((1 / 8 : ℝ) * 0) + (8 * c) * ((1 / 8 : ℝ) * 0)
          ring
      have := congrArg (fun w : Euc4 => w 1) (hbij.1 hcomb)
      simp [bdyV2E0, bdyV2E1, bdyV2E2, bdyV2E3] at this
    refine lt_of_le_of_ne ?_ hne.symm
    by_contra hlt; push Not at hlt
    have hfd_x : HasFDerivAt Ψ (fderiv ℝ Ψ x) x :=
      ((hΨ_cd.contDiffAt (hUΨ_open.mem_nhds hxU)).differentiableAt (by simp)).hasFDerivAt
    have hfd : HasFDerivAt Ψ (fderiv ℝ Ψ x) (x + (0 : ℝ) • bdyV2E1) := by
      rwa [zero_smul, add_zero]
    have hln : HasDerivAt (fun t : ℝ => x + t • bdyV2E1) bdyV2E1 (0 : ℝ) := by
      have h1 : HasDerivAt (fun t : ℝ => t • bdyV2E1) ((1 : ℝ) • bdyV2E1) (0 : ℝ) :=
        (hasDerivAt_id (0 : ℝ)).smul_const bdyV2E1
      rw [one_smul] at h1; exact h1.const_add x
    have hd : HasDerivAt (fun t : ℝ => Ψ (x + t • bdyV2E1) 3) ((fderiv ℝ Ψ x bdyV2E1) 3) (0 : ℝ) := by
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt.comp
        (x + (0 : ℝ) • bdyV2E1) hfd).comp_hasDerivAt (0 : ℝ) hln
      exact h1
    have hx3 : Ψ x 3 = 0 := by
      have hxeq : x = WithLp.toLp 2 ![0, 0, x 2, x 3] := by ext i; fin_cases i <;> simp [hx.1, hx.2.1]
      rw [hxeq, (hseam 0 (x 2) (x 3) (by simp; positivity) hx.2.2).2]; rfl
    obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp <| eventually_nhdsWithin_iff.mp <|
      (hasDerivAt_iff_tendsto_slope_zero.mp hd).eventually (Iio_mem_nhds hlt)
    let t : ℝ := min (δ / 2) (r_Ψ / 8)
    have ht0 : 0 < t := lt_min (half_pos hδ0) (by positivity)
    have hsp : t⁻¹ * (Ψ (x + t • bdyV2E1) 3 - Ψ x 3) < 0 := by
      have := hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
                     exact (min_le_left _ _).trans_lt (half_lt_self hδ0)) ht0.ne'
      simpa [slope_def_module, smul_eq_mul] using this
    rw [hx3, sub_zero] at hsp
    have hneg : Ψ (x + t • bdyV2E1) 3 < 0 := by have := inv_pos.mpr ht0; nlinarith
    have hxt_eq : x + t • bdyV2E1 = WithLp.toLp 2 ![0, t, x 2, x 3] := by
      ext i; fin_cases i <;> simp [hx.1, hx.2.1, bdyV2E1]
    have hvn : ‖(WithLp.toLp 2 ![x 2, x 3] : Euc 2)‖ ≤ 1 := by
      have : ‖(WithLp.toLp 2 ![x 2, x 3] : Euc 2)‖ ^ 2 = x 2 ^ 2 + x 3 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [hx.2.2, norm_nonneg (WithLp.toLp 2 ![x 2, x 3] : Euc 2)]
    have hxt_sm : x + t • bdyV2E1 ∈ U_sm := hrΨ_sub <| by
      rw [hxt_eq]
      exact Metric.thickening_mono (min_le_left r_Ψ_raw (1 / 4 : ℝ)) bdyV2SeamK0 <|
        bdyV2_mem_thickening_seamK0 (by simp; positivity)
          (by rw [abs_of_pos ht0]; exact (min_le_right _ _).trans_lt (by linarith)) (by linarith)
    have hmod := (bdyV2_tau_mem_modelPunc_iff isB ancPos (by linarith [hxt_sm.2.1])
      (by linarith [hxt_sm.2.2.2])).mpr hneg.le
    have ht_half : t < 1 / 2 := (min_le_right _ _).trans_lt (by linarith [min_le_right r_Ψ_raw (1 / 4 : ℝ)])
    have hE_eq : E_col (x + t • bdyV2E1) =
        euc2ProdToEuc4 ((1 - t) • (bdyV2Ortho ancPos).1, WithLp.toLp 2 ![x 2, x 3]) := by
      rw [hxt_eq]; simp [E_col, bdyV2BaseCollarMap, rotAngle2D_zero]
    exact hDisj_int _ _
      (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)
      (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)
      hvn ⟨_, hmod, hE_eq ▸ (hG_rec _ hxt_sm.1).2.symm⟩
  -- 4. Call pure-Euclidean constant-slice inversion `bdyV2_seam_slice_euc4`:
  obtain ⟨δ_s, ε_h, r_1, U_H, H_inv, hδs0, hδs_le, hεh0, hr10, hr1_le, _, hUH_sub,
    hUH_box, hHinv_left, hSlice⟩ :=
    bdyV2_seam_slice_euc4 (r_cap := r_Ψ / 4) (by positivity) hUsm_open hK0_sm
      (hΨ_cd.mono inter_subset_left) (fun α v₀ v₁ hα hv => (hseam α v₀ v₁ hα hv).2) hc_pos
  have hδs_rΨ : δ_s ≤ r_Ψ / 4 := hδs_le.trans (min_le_left _ _)
  let ε_star : ℝ := min ε_cyl ε_h
  refine ⟨δ_s, ε_star, hδs0, hδs_le.trans (min_le_right _ _),
    lt_min hεcyl0 hεh0, (min_le_left _ _).trans (min_le_left _ _),
    fun y x s hs => hrtor_sub (hCyl_in_Uti y x s (hs.trans (min_le_left _ _))), ?_⟩
  intro ε₁ hε₁0 hε₁le
  obtain ⟨t_lo, t_anc, r_pos_raw, htlo0, htanc_lo, htanc_hi, hrpos_raw0, hrpos_r1,
    hV_ok, hHinv_c, _, hStar⟩ := hSlice ε₁ hε₁0 (hε₁le.trans (min_le_right _ _))
  let r_pos : ℝ := min r_pos_raw (r_Ψ / 8)
  have hrpos0 : 0 < r_pos := lt_min hrpos_raw0 (by positivity)
  have hε₁_cyl : |ε₁| ≤ ε_cyl := by rw [abs_of_pos hε₁0]; exact hε₁le.trans (min_le_left _ _)
  have hε₁_8 : ε₁ ≤ 1 / 8 := (hε₁le.trans (min_le_left _ _)).trans (min_le_left _ _)
  refine ⟨t_lo, δ_s / 2, δ_s / 2, t_anc, r_pos, htlo0, htanc_lo, htanc_hi, by linarith,
    by positivity, by linarith, hrpos0, (min_le_left _ _).trans (hrpos_r1.trans hr1_le), ?_⟩
  · intro r₀ hr₀0 hr₀le
    have hr₀_raw : r₀ ≤ r_pos_raw := hr₀le.trans (min_le_left _ _)
    have hr₀_16 : r₀ ≤ 1 / 16 := (hr₀_raw.trans hrpos_r1).trans hr1_le
    obtain ⟨herr64, hsph_lb, hray_disj, hh_c⟩ := hStar r₀ hr₀0 hr₀_raw
    let h : Euc 2 → Euc 2 := fun v =>
      let q := Ψ (H_inv (WithLp.toLp 2 ![0, ε₁, v 0, v 1]))
      WithLp.toLp 2 ![8 * q 1, 8 * q 2]
    obtain ⟨θ₀, hθ₀_Icc, hθ₀_z, hθ₀_pos⟩ := bdyV2_near_id_ivt_zero hr₀0 (by linarith) hh_c
      fun v hv => by linarith [herr64 v hv, norm_nonneg v]
    let p_in : C(BoundaryS1, Euc 2) :=
      ⟨fun z => WithLp.toLp 2 ![(1 / 8 : ℝ) * (h ((1 + r₀) • z.1)) 1,
          (1 / 8 : ℝ) * (h ((1 + r₀) • z.1)) 0], by
        have hsc_c : Continuous (fun z : BoundaryS1 => (1 + r₀) • z.1) :=
          continuous_subtype_val.const_smul (1 + r₀)
        have hzc : Continuous (fun z : BoundaryS1 => h ((1 + r₀) • z.1)) :=
          hh_c.comp_continuous hsc_c fun z =>
            mem_closedBall_zero_iff.mpr (by
              rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one])
        exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp <| continuous_pi fun i => by
          fin_cases i
          · exact continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hzc)
          · exact continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hzc)⟩
    let α_fn (v : Euc 2) : ℝ := (H_inv (WithLp.toLp 2 ![0, ε₁, v 0, v 1])) 0
    let t_fn (v : Euc 2) : ℝ := (H_inv (WithLp.toLp 2 ![0, ε₁, v 0, v 1])) 1
    let H_seam : C(unitInterval × BoundaryS1, M) :=
      ⟨fun q => G_base (E_col (WithLp.toLp 2
          ![(q.1 : ℝ) * α_fn ((1 + r₀) • q.2.1),
            (1 - (q.1 : ℝ)) * t_anc + (q.1 : ℝ) * t_fn ((1 + r₀) • q.2.1),
            ((1 + r₀) • q.2.1) 0, ((1 + r₀) • q.2.1) 1])), by
        have hvc : Continuous (fun q : unitInterval × BoundaryS1 => (1 + r₀) • q.2.1) :=
          (continuous_subtype_val.comp continuous_snd).const_smul (1 + r₀)
        have hvin : ∀ q : unitInterval × BoundaryS1,
            (1 + r₀) • q.2.1 ∈ Metric.closedBall (0 : Euc 2) (1 + r_pos_raw) := fun q =>
          mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)
        have hic := hHinv_c.comp_continuous hvc hvin
        have hαc := (bdyV2_euc4_proj_cd 0).continuous.comp hic
        have htc := (bdyV2_euc4_proj_cd 1).continuous.comp hic
        have harg : Continuous (fun q : unitInterval × BoundaryS1 =>
            (WithLp.toLp 2 ![(q.1 : ℝ) * α_fn ((1 + r₀) • q.2.1),
              (1 - (q.1 : ℝ)) * t_anc + (q.1 : ℝ) * t_fn ((1 + r₀) • q.2.1),
              ((1 + r₀) • q.2.1) 0, ((1 + r₀) • q.2.1) 1] : Euc4)) :=
          (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp <| continuous_pi fun i => by
            fin_cases i
            · exact (continuous_subtype_val.comp continuous_fst).mul hαc
            · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
                continuous_const).add ((continuous_subtype_val.comp continuous_fst).mul htc)
            · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hvc
            · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hvc
        refine hBase_cd.continuousOn.comp_continuous
          ((bdyV2BaseCollarMap_contDiff ancPos).continuous.comp harg) fun q => ?_
        have hvn : ‖(1 + r₀) • q.2.1‖ = 1 + r₀ := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]
        have hok := hV_ok _ (by linarith)
        have hα_lt : |(q.1 : ℝ) * α_fn ((1 + r₀) • q.2.1)| < r_Ψ / 4 := by
          rw [abs_mul, abs_of_nonneg q.1.2.1]
          have h1 : (q.1 : ℝ) * |α_fn ((1 + r₀) • q.2.1)| ≤ 1 * (δ_s / 2) :=
            mul_le_mul q.1.2.2 hok.2.2.2.2.2.1 (abs_nonneg _) zero_le_one
          linarith [hδs_rΨ]
        have ht_lt : |(1 - (q.1 : ℝ)) * t_anc + (q.1 : ℝ) * t_fn ((1 + r₀) • q.2.1)| < r_Ψ / 4 := by
          have hnn : 0 ≤ (1 - (q.1 : ℝ)) * t_anc + (q.1 : ℝ) * t_fn ((1 + r₀) • q.2.1) := by
            nlinarith [q.1.2.1, q.1.2.2, htlo0, htanc_lo, hok.2.2.2.2.2.2.1]
          have hle : (1 - (q.1 : ℝ)) * t_anc + (q.1 : ℝ) * t_fn ((1 + r₀) • q.2.1) ≤ δ_s / 2 := by
            nlinarith [q.1.2.1, q.1.2.2, htanc_hi, hok.2.2.2.2.2.2.2]
          rw [abs_of_nonneg hnn]; linarith [hδs_rΨ]
        have hmem : WithLp.toLp 2 ![(q.1 : ℝ) * α_fn ((1 + r₀) • q.2.1),
            (1 - (q.1 : ℝ)) * t_anc + (q.1 : ℝ) * t_fn ((1 + r₀) • q.2.1),
            ((1 + r₀) • q.2.1) 0, ((1 + r₀) • q.2.1) 1] ∈ U_sm :=
          hrΨ_sub <| Metric.thickening_mono (min_le_left r_Ψ_raw (1 / 4 : ℝ)) bdyV2SeamK0 <|
            bdyV2_mem_thickening_seamK0 (r := r_Ψ) hα_lt ht_lt
              (by have : (WithLp.toLp 2 ![((1 + r₀) • q.2.1) 0, ((1 + r₀) • q.2.1) 1] : Euc 2) = (1 + r₀) • q.2.1 := by
                    ext i; fin_cases i <;> rfl
                  rw [this, hvn]; linarith [hr₀le.trans (min_le_right _ _)])
        exact hmem.1.1⟩
    refine ⟨p_in, θ₀, H_seam, ?_, hθ₀_Icc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z
      have hzn : ‖(1 + r₀) • z.1‖ = 1 + r₀ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]
      have hlb := hsph_lb _ (mem_sphere_zero_iff_norm.mpr hzn)
      have herr := herr64 _ (mem_closedBall_zero_iff.mpr hzn.le); rw [hzn] at herr
      have hnp : ‖p_in z‖ = (1 / 8 : ℝ) * ‖h ((1 + r₀) • z.1)‖ := by
        have hsq : ‖p_in z‖ ^ 2 = ((1 / 8 : ℝ) * ‖h ((1 + r₀) • z.1)‖) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [Real.norm_eq_abs, sq_abs]
          have hp0 : (p_in z) 0 = (1 / 8 : ℝ) * (h ((1 + r₀) • z.1)) 1 := rfl
          have hp1 : (p_in z) 1 = (1 / 8 : ℝ) * (h ((1 + r₀) • z.1)) 0 := rfl
          rw [hp0, hp1]; ring
        nlinarith [norm_nonneg (p_in z), norm_nonneg (h ((1 + r₀) • z.1))]
      have hub : ‖h ((1 + r₀) • z.1)‖ ≤ 6 / 5 := by
        have := norm_sub_norm_le (h ((1 + r₀) • z.1)) ((1 + r₀) • z.1); rw [hzn] at this; linarith
      refine ⟨by linarith, ?_, ?_⟩
      · have := PiLp.norm_apply_le (p_in z) 0; rw [Real.norm_eq_abs, hnp] at this; linarith
      · have := PiLp.norm_apply_le (p_in z) 1; rw [Real.norm_eq_abs, hnp] at this; linarith
    · change (1 / 8 : ℝ) * (h ((1 + r₀) • (r2bUnitCircle θ₀ : Euc 2))) 1 = 0
      rw [hθ₀_z, mul_zero]
    · change (1 / 16 : ℝ) < (1 / 8 : ℝ) * (h ((1 + r₀) • (r2bUnitCircle θ₀ : Euc 2))) 0
      linarith
    · intro z lam hlam hlam0 hlam1 α t v hα ht0 ht hv hEq
      let x : Euc4 := WithLp.toLp 2 ![α, t, v 0, v 1]
      have hx_UH : x ∈ U_H := hUH_box α t v hα (by rw [abs_of_nonneg ht0]; exact ht) hv
      have hx_sm := hUH_sub hx_UH
      have hEx : E_col x = euc2ProdToEuc4 ((1 - t) • rotAngle2D α (bdyV2Ortho ancPos).1, v) := by
        simp [E_col, bdyV2BaseCollarMap, x]
      rw [← hEx, (hG_rec x hx_sm.1).2] at hEq
      have htau_eq := hrtor_inj (hCyl_in_Uti _ _ ε₁ hε₁_cyl) (hG_rec x hx_sm.1).1 hEq
      obtain ⟨hy_eq, hx_eq⟩ := bdyV2_tau_eq_imp_yx isB ancPos
        (by linarith [hx_sm.2.1]) (by linarith [hx_sm.2.2.1]) (by linarith [hx_sm.2.2.2])
        hlam1 hlam0 (by change |ε₁| < 1 / 2; rw [abs_of_pos hε₁0]; linarith) htau_eq.symm
      have hy_eq' : Ψ x 1 = lam * (p_in z) 1 := hy_eq
      have hx_eq' : Ψ x 2 = lam * (p_in z) 0 := hx_eq
      have hq_td := bdyV2_tau_mem_tauDom_and_leftInv isB ancPos
        (q := WithLp.toLp 2 ![0, lam * (p_in z) 1, lam * (p_in z) 0, ε₁])
        (by simp; positivity) (by change |lam * (p_in z) 1| < _; rw [← hy_eq']; linarith [hx_sm.2.1])
        (by change |lam * (p_in z) 0| < _; rw [← hx_eq']; linarith [hx_sm.2.2.1])
        (by change |ε₁| < 1 / 2; rw [abs_of_pos hε₁0]; linarith)
      have hΨx : Ψ x = WithLp.toLp 2 ![0, lam * (p_in z) 1, lam * (p_in z) 0, ε₁] := by
        rcases hx_sm.1.2 with ⟨zt, ⟨hzt_u, hzt_t⟩, hzt_e⟩
        have hzt_tau : bdyV2_tau isB ancPos (Ψ x) = zt := by
          dsimp only [Ψ]; rw [← hzt_e, hGti_left zt hzt_u, bdyV2_tau_rightInv isB ancPos hzt_t]
        have h1 : zt = bdyV2_tau isB ancPos (WithLp.toLp 2 ![0, lam * (p_in z) 1, lam * (p_in z) 0, ε₁]) :=
          hzt_tau.symm.trans htau_eq.symm
        dsimp only [Ψ]; rw [← hzt_e, hGti_left zt hzt_u, h1, hq_td.2]
      have hx_inv : x = H_inv (WithLp.toLp 2 ![0, ε₁, v 0, v 1]) := by
        have h1 := hHinv_left x hx_UH
        have h2 : (WithLp.toLp 2 ![Ψ x 0, Ψ x 3, x 2, x 3] : Euc4) = WithLp.toLp 2 ![0, ε₁, v 0, v 1] := by
          ext i; fin_cases i <;> simp [hΨx, x]
        rw [h2] at h1; exact h1.symm
      refine hray_disj v (mem_closedBall_zero_iff.mpr hv) ((1 + r₀) • z.1)
        (mem_sphere_zero_iff_norm.mpr (by rw [norm_smul, Real.norm_of_nonneg (by linarith),
          norm_eq_one_of_boundaryS1, mul_one])) lam hlam ?_
      change WithLp.toLp 2 ![8 * Ψ (H_inv _) 1, 8 * Ψ (H_inv _) 2] = lam • h ((1 + r₀) • z.1)
      rw [← hx_inv, hΨx]
      ext i; fin_cases i
      · change 8 * (lam * ((1 / 8 : ℝ) * (h ((1 + r₀) • z.1)) 0)) = lam * (h ((1 + r₀) • z.1)) 0; ring
      · change 8 * (lam * ((1 / 8 : ℝ) * (h ((1 + r₀) • z.1)) 1)) = lam * (h ((1 + r₀) • z.1)) 1; ring
    · intro y hy α t v hα ht0 ht hv hEq
      let x : Euc4 := WithLp.toLp 2 ![α, t, v 0, v 1]
      have hx_sm := hUH_sub (hUH_box α t v hα (by rw [abs_of_nonneg ht0]; exact ht) hv)
      have hEx : E_col x = euc2ProdToEuc4 ((1 - t) • rotAngle2D α (bdyV2Ortho ancPos).1, v) := by
        simp [E_col, bdyV2BaseCollarMap, x]
      rw [← hEx, (hG_rec x hx_sm.1).2] at hEq
      have htau_eq := hrtor_inj (hCyl_in_Uti y Real.pi ε₁ hε₁_cyl) (hG_rec x hx_sm.1).1 hEq
      have hx_eq := (bdyV2_tau_eq_imp_yx isB ancPos
        (by linarith [hx_sm.2.1]) (by linarith [hx_sm.2.2.1]) (by linarith [hx_sm.2.2.2])
        hy (by change |Real.pi| ≤ Real.pi; rw [abs_of_pos Real.pi_pos])
        (by change |ε₁| < 1 / 2; rw [abs_of_pos hε₁0]; linarith) htau_eq.symm).2
      change Ψ x 2 = Real.pi at hx_eq
      have := hx_sm.2.2.1; rw [hx_eq, abs_of_pos Real.pi_pos] at this; linarith
    · intro z; change G_base (E_col _) = _
      have hv_id : (WithLp.toLp 2 ![((1 + r₀) • z.1) 0, ((1 + r₀) • z.1) 1] : Euc 2) = (1 + r₀) • z.1 := by
        ext i; fin_cases i <;> rfl
      have h0 : E_col (WithLp.toLp 2 ![(0 : ℝ) * α_fn ((1 + r₀) • z.1),
          (1 - (0 : ℝ)) * t_anc + (0 : ℝ) * t_fn ((1 + r₀) • z.1),
          ((1 + r₀) • z.1) 0, ((1 + r₀) • z.1) 1]) =
          euc2ProdToEuc4 ((1 - t_anc) • (bdyV2Ortho ancPos).1, (1 + r₀) • z.1) := by
        change euc2ProdToEuc4 ((1 - ((1 - 0) * t_anc + 0 * t_fn _)) •
          rotAngle2D (0 * α_fn _) (bdyV2Ortho ancPos).1,
          WithLp.toLp 2 ![((1 + r₀) • z.1) 0, ((1 + r₀) • z.1) 1]) = _
        rw [hv_id]; simp [rotAngle2D_zero]
      exact congrArg G_base h0
    · intro z
      let v : Euc 2 := (1 + r₀) • z.1
      have hok := hV_ok v (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)
      let x : Euc4 := H_inv (WithLp.toLp 2 ![0, ε₁, v 0, v 1])
      have hx_eq : WithLp.toLp 2 ![α_fn v, t_fn v, v 0, v 1] = x := by
        ext i; fin_cases i
        · rfl
        · rfl
        · exact hok.2.2.2.1.symm
        · exact hok.2.2.2.2.1.symm
      have hΨx : Ψ x = WithLp.toLp 2 ![0, (p_in z) 1, (p_in z) 0, ε₁] := by
        ext i; fin_cases i
        · exact hok.2.1
        · change Ψ x 1 = (1 / 8 : ℝ) * (8 * Ψ x 1); ring
        · change Ψ x 2 = (1 / 8 : ℝ) * (8 * Ψ x 2); ring
        · exact hok.2.2.1
      change G_base (E_col (WithLp.toLp 2 ![1 * α_fn v, (1 - 1) * t_anc + 1 * t_fn v, v 0, v 1])) = _
      simp only [one_mul, sub_self, zero_mul, zero_add]
      rw [hx_eq, (hG_rec x (hUH_sub hok.1).1).2, hΨx]
    · intro τ z
      have hok := hV_ok ((1 + r₀) • z.1) (by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)
      refine ⟨(τ : ℝ) * α_fn ((1 + r₀) • z.1),
        (1 - (τ : ℝ)) * t_anc + (τ : ℝ) * t_fn ((1 + r₀) • z.1), ?_, ?_, ?_, ?_⟩
      · rw [abs_mul, abs_of_nonneg τ.2.1]
        exact (mul_le_mul τ.2.2 hok.2.2.2.2.2.1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      · nlinarith [τ.2.1, τ.2.2, htanc_lo, hok.2.2.2.2.2.2.1]
      · nlinarith [τ.2.1, τ.2.2, htanc_hi, hok.2.2.2.2.2.2.2]
      · change G_base (euc2ProdToEuc4 (_, WithLp.toLp 2 ![((1 + r₀) • z.1) 0, ((1 + r₀) • z.1) 1])) = _
        have hv_id : (WithLp.toLp 2 ![((1 + r₀) • z.1) 0, ((1 + r₀) • z.1) 1] : Euc 2) = (1 + r₀) • z.1 := by
          ext i; fin_cases i <;> rfl
        rw [hv_id]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

end MasterTheorem

#print axioms bdyV2BaseCollarMap_contDiff
#print axioms bdyV2BaseCollarMap_fderiv_bij
#print axioms bdyV2_tau_eq_imp_yx
#print axioms bdyV2_stage2_attach_slice_exit_4d

end Poincare4DModern.Core
