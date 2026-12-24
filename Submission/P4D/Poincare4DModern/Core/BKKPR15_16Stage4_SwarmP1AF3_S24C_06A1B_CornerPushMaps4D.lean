import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B3B_ParTorusWallPush4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` Step C — Module 06A1B: Corner `v`-Push & Radial `(α_θ, α_φ)` Expansion
(`BKKPR15_16Stage4_SwarmP1AF3_S24C_06A1B_CornerPushMaps4D`)

Self-contained algebraic push maps for clearing the two-wall corner `{α_θ ≤ α₂, α_φ ≤ α₂}`
without touching EITHER `v 0 = r2bVWall (v 1)` (`b_B`) OR `v 0 = -r2bVWall (v 1)` (`b_A`):

1. **`s24cReflX`**: reflection `(v 0, v 1) ↦ (-v 0, v 1)` in `Euc 2`.
2. **`s24cCornerVPush` + `continuous_s24cCornerVPush` + `s24cCornerVPush_props`**:
   globally continuous push sending every `v` with `‖v‖ ≤ 1 + ε`, `|v 0 ± r2bVWall (v 1)| ≥ δ_v`,
   `|v 1| ≥ δ_y` to `‖v'‖ = 1 + ε` while strictly preserving avoidance of BOTH walls `v 0 = ±r2bVWall (v 1)`.
3. **`s24cCornerAlphaScale` + `continuous_s24cCornerAlphaScale` + `s24cCornerAlphaScale_props`**:
   globally continuous radial outward scaling factor on `(α_θ, α_φ)` away from `(0, 0)` (fixing `v`),
   expanding a cleared inner box `max |a| |b| ≤ α_c` onto `max |a| |b| < α₂` on `‖v‖ ≤ 1 + ε`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private lemma s24c_continuous_toLp2 {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => (WithLp.toLp 2 ![f x, g x] : Euc 2)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i
    · simpa using hf
    · simpa using hg)

private lemma s24c_norm_sq_euc2 (v : Euc 2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

/-- Reflection `(v 0, v 1) ↦ (-v 0, v 1)` in `Euc 2`. -/
def s24cReflX (v : Euc 2) : Euc 2 := WithLp.toLp 2 ![-(v 0), v 1]

lemma continuous_s24cReflX : Continuous s24cReflX :=
  s24c_continuous_toLp2
    ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))).neg
    ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ)))

lemma s24cReflX_invol (v : Euc 2) : s24cReflX (s24cReflX v) = v := by
  ext i; fin_cases i <;> simp [s24cReflX]

lemma s24cReflX_norm (v : Euc 2) : ‖s24cReflX v‖ = ‖v‖ := by
  have h : ‖s24cReflX v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [s24c_norm_sq_euc2, s24c_norm_sq_euc2]; simp [s24cReflX]
  nlinarith [norm_nonneg (s24cReflX v), norm_nonneg v]

/-- Two-sided `Q1`: pulls `|v 0|` inward toward `7/10` while preserving `‖v‖` on `‖v‖ ≥ 1 + ε`. -/
def s24cCornerQ1 (ε l : ℝ) (v : Euc 2) : Euc 2 :=
  if 0 ≤ v 0 then s24cReflX (r2bVWallQ1 ε l (s24cReflX v)) else r2bVWallQ1 ε l v

/-- Vertical push on `|w 0| ≤ 7/10` away from `w 1 = 0` onto `‖w'‖ = R`, keeping `w 0` fixed! -/
def s24cCornerQ2Vert (R δ_y l : ℝ) (w : Euc 2) : Euc 2 :=
  let chih : ℝ := Real.smoothTransition ((705 / 1000 - |w 0|) / (5 / 1000))
  let chiy : ℝ := Real.smoothTransition (|w 1| / δ_y)
  let tgt : ℝ := Real.sqrt (max 0 (R ^ 2 - w 0 ^ 2))
  let leff : ℝ := l * chih * chiy
  WithLp.toLp 2 ![w 0, if 0 ≤ w 1 then w 1 + leff * max 0 (tgt - w 1)
                       else w 1 - leff * max 0 (tgt + w 1)]

/-- Combined globally continuous two-sided corner `v`-push (`R = 1 + ε`) avoiding BOTH
`v 0 = r2bVWall (v 1)` (`b_B`) and `v 0 = -r2bVWall (v 1)` (`b_A`)! -/
def s24cCornerVPush (ε δ_v δ_y lam : ℝ) (v : Euc 2) : Euc 2 :=
  if v 0 < r2bVWall (v 1) then
    let l := lam * Real.smoothTransition ((r2bVWall (v 1) - v 0) / δ_v)
    r2bVWallPushNeg (1 + ε) l v
  else if -r2bVWall (v 1) < v 0 then
    let l := lam * Real.smoothTransition ((v 0 + r2bVWall (v 1)) / δ_v)
    s24cReflX (r2bVWallPushNeg (1 + ε) l (s24cReflX v))
  else
    let l := lam * Real.smoothTransition (min (v 0 - r2bVWall (v 1)) (-r2bVWall (v 1) - v 0) / δ_v)
    s24cCornerQ2Vert (1 + ε) δ_y l (s24cCornerQ1 ε l v)

lemma s24cCornerQ1_zero (ε : ℝ) (v : Euc 2) : s24cCornerQ1 ε 0 v = v := by
  unfold s24cCornerQ1; split_ifs <;> simp [r2bVWallQ1_zero, s24cReflX_invol]

lemma s24cCornerQ2Vert_zero (R δ_y : ℝ) (w : Euc 2) : s24cCornerQ2Vert R δ_y 0 w = w := by
  ext i; fin_cases i <;> simp [s24cCornerQ2Vert]

lemma s24cCornerVPush_zero (ε δ_v δ_y : ℝ) (v : Euc 2) : s24cCornerVPush ε δ_v δ_y 0 v = v := by
  unfold s24cCornerVPush
  split_ifs <;> simp [r2bVWallPushNeg_zero, s24cReflX_invol, s24cCornerQ1_zero, s24cCornerQ2Vert_zero]

private lemma s24c_r2bVWallQ1_eq_self_of_ge {ε l : ℝ} {v : Euc 2} (hv : -(7 / 10 : ℝ) ≤ v 0) :
    r2bVWallQ1 ε l v = v := by
  ext i; fin_cases i
  · change v 0 + l * max 0 (-(7 / 10 : ℝ) - v 0) = v 0
    rw [max_eq_left (by linarith), mul_zero, add_zero]
  · change (if 0 ≤ v 1 then Real.sqrt _ else -Real.sqrt _) = v 1
    rw [max_eq_left (by linarith : -(7 / 10 : ℝ) - v 0 ≤ 0), mul_zero, add_zero, sub_self,
      max_self, mul_zero, add_zero, Real.sqrt_sq_eq_abs]
    split_ifs with h
    · exact abs_of_nonneg h
    · rw [abs_of_neg (not_le.mp h), neg_neg]

private lemma s24c_r2bVWallQ1_contOn {ε : ℝ} (hε0 : 0 < ε) :
    ContinuousOn (fun p : ℝ × Euc 2 => r2bVWallQ1 ε p.1 p.2)
      {p : ℝ × Euc 2 | r2bVWall (p.2 1) ≤ p.2 0} := by
  have hv0_c : Continuous (fun p : ℝ × Euc 2 => p.2 0) :=
    (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ)).comp continuous_snd)
  have hv1_c : Continuous (fun p : ℝ × Euc 2 => p.2 1) :=
    (continuous_apply 1).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ)).comp continuous_snd)
  have hw0_c : Continuous (fun p : ℝ × Euc 2 => p.2 0 + p.1 * max 0 (-(7 / 10 : ℝ) - p.2 0)) :=
    hv0_c.add (continuous_fst.mul (continuous_const.max (continuous_const.sub hv0_c)))
  have hmu_c : Continuous (fun p : ℝ × Euc 2 => Real.smoothTransition ((‖p.2‖ - 1) / ε)) :=
    Real.smoothTransition.continuous.comp ((continuous_snd.norm.sub continuous_const).div_const ε)
  have hr1_c : Continuous (fun p : ℝ × Euc 2 =>
      Real.sqrt (p.2 1 ^ 2 + Real.smoothTransition ((‖p.2‖ - 1) / ε) *
        max 0 (p.2 0 ^ 2 - (p.2 0 + p.1 * max 0 (-(7 / 10 : ℝ) - p.2 0)) ^ 2))) :=
    ((hv1_c.pow 2).add (hmu_c.mul (continuous_const.max ((hv0_c.pow 2).sub (hw0_c.pow 2))))).sqrt
  let S : Set (ℝ × Euc 2) := {p | r2bVWall (p.2 1) ≤ p.2 0}
  rw [continuousOn_iff_continuous_domRestrict]
  let A₁ : Set S := {p | 0 ≤ p.1.2 1}
  let A₂ : Set S := {p | p.1.2 1 ≤ 0}
  have hcov : A₁ ∪ A₂ = Set.univ := by ext p; simp [A₁, A₂, le_total]
  rw [← continuousOn_univ, ← hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_
    (isClosed_le continuous_const (hv1_c.comp continuous_subtype_val))
    (isClosed_le (hv1_c.comp continuous_subtype_val) continuous_const)
  · exact (s24c_continuous_toLp2 (hw0_c.comp continuous_subtype_val) (hr1_c.comp continuous_subtype_val)).continuousOn.congr
      fun p hp => by
        ext i; fin_cases i
        · rfl
        · change (if 0 ≤ p.1.2 1 then _ else -_) = _; exact ite_eq_left (show 0 ≤ p.1.2 1 from hp)
  · exact (s24c_continuous_toLp2 (hw0_c.comp continuous_subtype_val) (hr1_c.comp continuous_subtype_val).neg).continuousOn.congr
      fun p hp => by
        ext i; fin_cases i
        · rfl
        · change (if 0 ≤ p.1.2 1 then _ else -_) = -_
          by_cases h0 : 0 ≤ p.1.2 1
          · rw [ite_eq_left h0]
            have hy0 : p.1.2 1 = 0 := le_antisymm hp h0
            have hx_ge : -1 ≤ p.1.2 0 := by
              have hmem : r2bVWall (p.1.2 1) ≤ p.1.2 0 := p.2
              rw [hy0, r2bVWall_zero] at hmem; exact hmem
            have hmd : Real.smoothTransition ((‖p.1.2‖ - 1) / ε) *
                max 0 (p.1.2 0 ^ 2 - (p.1.2 0 + p.1.1 * max 0 (-(7 / 10 : ℝ) - p.1.2 0)) ^ 2) = 0 := by
              by_cases h7 : p.1.2 0 ≤ -(7 / 10 : ℝ)
              · have hn1 : ‖p.1.2‖ ≤ 1 := by
                  have hsq := s24c_norm_sq_euc2 p.1.2; rw [hy0] at hsq; nlinarith [norm_nonneg p.1.2]
                rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε0.le), zero_mul]
              · push Not at h7
                rw [max_eq_left (by linarith : -(7 / 10 : ℝ) - p.1.2 0 ≤ 0), mul_zero, add_zero, sub_self,
                  max_self, mul_zero]
            simp [hy0, hmd]
          · exact ite_eq_right h0

lemma continuous_s24cCornerVPush {ε δ_v δ_y : ℝ} (hε0 : 0 < ε) (_hδv0 : 0 < δ_v) (_hδy0 : 0 < δ_y) :
    Continuous (fun p : ℝ × Euc 2 => s24cCornerVPush ε δ_v δ_y p.1 p.2) := by
  have hv0_c : Continuous (fun p : ℝ × Euc 2 => p.2 0) :=
    (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ)).comp continuous_snd)
  have hv1_c : Continuous (fun p : ℝ × Euc 2 => p.2 1) :=
    (continuous_apply 1).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ)).comp continuous_snd)
  have hvw_c : Continuous (fun p : ℝ × Euc 2 => r2bVWall (p.2 1)) :=
    continuous_r2bVWall.comp hv1_c
  have hPN_c : Continuous (fun p : ℝ × Euc 2 => r2bVWallPushNeg (1 + ε) p.1 p.2) :=
    s24c_continuous_toLp2
      (hv0_c.sub (continuous_fst.mul (continuous_const.max
        (hv0_c.add (continuous_const.max (continuous_const.sub (hv1_c.pow 2))).sqrt))))
      hv1_c
  have hQ2V_c : Continuous (fun p : ℝ × Euc 2 => s24cCornerQ2Vert (1 + ε) δ_y p.1 p.2) := by
    have hch_c : Continuous (fun p : ℝ × Euc 2 => Real.smoothTransition ((705 / 1000 - |p.2 0|) / (5 / 1000))) :=
      Real.smoothTransition.continuous.comp ((continuous_const.sub hv0_c.abs).div_const _)
    have hcy_c : Continuous (fun p : ℝ × Euc 2 => Real.smoothTransition (|p.2 1| / δ_y)) :=
      Real.smoothTransition.continuous.comp (hv1_c.abs.div_const _)
    have htg_c : Continuous (fun p : ℝ × Euc 2 => Real.sqrt (max 0 ((1 + ε) ^ 2 - p.2 0 ^ 2))) :=
      (continuous_const.max (continuous_const.sub (hv0_c.pow 2))).sqrt
    have hle_c : Continuous (fun p : ℝ × Euc 2 =>
        p.1 * Real.smoothTransition ((705 / 1000 - |p.2 0|) / (5 / 1000)) *
          Real.smoothTransition (|p.2 1| / δ_y)) :=
      (continuous_fst.mul hch_c).mul hcy_c
    let A₁ : Set (ℝ × Euc 2) := {p | 0 ≤ p.2 1}
    let A₂ : Set (ℝ × Euc 2) := {p | p.2 1 ≤ 0}
    have hcov : A₁ ∪ A₂ = Set.univ := by ext p; simp [A₁, A₂, le_total]
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le continuous_const hv1_c) (isClosed_le hv1_c continuous_const)
    · exact (s24c_continuous_toLp2 hv0_c
        (hv1_c.add (hle_c.mul (continuous_const.max (htg_c.sub hv1_c))))).continuousOn.congr
        fun p hp => by
          ext i; fin_cases i
          · rfl
          · change (if 0 ≤ p.2 1 then _ else _) = _; exact ite_eq_left (show 0 ≤ p.2 1 from hp)
    · exact (s24c_continuous_toLp2 hv0_c
        (hv1_c.sub (hle_c.mul (continuous_const.max (htg_c.add hv1_c))))).continuousOn.congr
        fun p hp => by
          ext i; fin_cases i
          · rfl
          · change (if 0 ≤ p.2 1 then _ else _) = _
            by_cases h0 : 0 ≤ p.2 1
            · rw [ite_eq_left h0]
              have hy0 : p.2 1 = 0 := le_antisymm hp h0
              simp [hy0, Real.smoothTransition.zero_of_nonpos le_rfl]
            · exact ite_eq_right h0
  let S_L : Set (ℝ × Euc 2) := {p | p.2 0 ≤ r2bVWall (p.2 1)}
  let S_M : Set (ℝ × Euc 2) := {p | r2bVWall (p.2 1) ≤ p.2 0 ∧ p.2 0 ≤ -r2bVWall (p.2 1)}
  let S_R : Set (ℝ × Euc 2) := {p | -r2bVWall (p.2 1) ≤ p.2 0}
  have hQ1_M : ContinuousOn (fun p : ℝ × Euc 2 => s24cCornerQ1 ε p.1 p.2) S_M := by
    let S_Mp : Set (ℝ × Euc 2) := S_M ∩ {p | 0 ≤ p.2 0}
    let S_Mn : Set (ℝ × Euc 2) := S_M ∩ {p | p.2 0 ≤ 0}
    have hEqM : S_M = S_Mp ∪ S_Mn := by
      ext p; simp only [S_Mp, S_Mn, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h => (le_total 0 (p.2 0)).imp (fun h0 => ⟨h, h0⟩) (fun h0 => ⟨h, h0⟩),
        fun h => h.elim And.left And.left⟩
    rw [hEqM]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (((isClosed_le hvw_c hv0_c).inter (isClosed_le hv0_c hvw_c.neg)).inter (isClosed_le continuous_const hv0_c))
      (((isClosed_le hvw_c hv0_c).inter (isClosed_le hv0_c hvw_c.neg)).inter (isClosed_le hv0_c continuous_const))
    · have hcomp : ContinuousOn (fun p : ℝ × Euc 2 => s24cReflX (r2bVWallQ1 ε p.1 (s24cReflX p.2))) S_Mp :=
        continuous_s24cReflX.comp_continuousOn
          ((s24c_r2bVWallQ1_contOn hε0).comp (continuous_fst.prodMk (continuous_s24cReflX.comp continuous_snd)).continuousOn
            fun p hp => by change r2bVWall (p.2 1) ≤ -(p.2 0); linarith [hp.1.2])
      exact hcomp.congr fun p hp => by
        dsimp only; unfold s24cCornerQ1; exact ite_eq_left (show 0 ≤ p.2 0 from hp.2)
    · have hcomp : ContinuousOn (fun p : ℝ × Euc 2 => r2bVWallQ1 ε p.1 p.2) S_Mn :=
        (s24c_r2bVWallQ1_contOn hε0).mono fun p hp => hp.1.1
      exact hcomp.congr fun p hp => by
        dsimp only; unfold s24cCornerQ1
        by_cases h0 : 0 ≤ p.2 0
        · rw [ite_eq_left h0]
          have hx0 : p.2 0 = 0 := le_antisymm hp.2 h0
          rw [s24c_r2bVWallQ1_eq_self_of_ge (by change -(7 / 10 : ℝ) ≤ -(p.2 0); linarith),
            s24cReflX_invol, s24c_r2bVWallQ1_eq_self_of_ge (by linarith)]
        · exact ite_eq_right h0
  have hcov : (S_L ∪ S_M) ∪ S_R = Set.univ := by
    ext p; simp only [S_L, S_M, S_R, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    by_cases h1 : p.2 0 ≤ r2bVWall (p.2 1)
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : p.2 0 ≤ -r2bVWall (p.2 1)
      · exact Or.inl (Or.inr ⟨(not_le.mp h1).le, h2⟩)
      · exact Or.inr (not_le.mp h2).le
  rw [← continuousOn_univ, ← hcov]
  refine ContinuousOn.union_of_isClosed
    (ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le hv0_c hvw_c) ((isClosed_le hvw_c hv0_c).inter (isClosed_le hv0_c hvw_c.neg)))
    ?_ ((isClosed_le hv0_c hvw_c).union ((isClosed_le hvw_c hv0_c).inter (isClosed_le hv0_c hvw_c.neg)))
    (isClosed_le hvw_c.neg hv0_c)
  · have hc : Continuous (fun p : ℝ × Euc 2 =>
        r2bVWallPushNeg (1 + ε) (p.1 * Real.smoothTransition ((r2bVWall (p.2 1) - p.2 0) / δ_v)) p.2) :=
      hPN_c.comp ((continuous_fst.mul (Real.smoothTransition.continuous.comp
        ((hvw_c.sub hv0_c).div_const δ_v))).prodMk continuous_snd)
    exact hc.continuousOn.congr fun p hp => by
      dsimp only; unfold s24cCornerVPush
      by_cases hlt : p.2 0 < r2bVWall (p.2 1)
      · exact ite_eq_left hlt
      · have heq : p.2 0 = r2bVWall (p.2 1) := le_antisymm hp (not_lt.mp hlt)
        have hneg : r2bVWall (p.2 1) < 0 := (r2bVWall_lt_neg_705 _).trans (by norm_num)
        rw [ite_eq_right hlt, ite_eq_right (show ¬ (-r2bVWall (p.2 1) < p.2 0) by linarith)]
        have hs0 : Real.smoothTransition ((r2bVWall (p.2 1) - p.2 0) / δ_v) = 0 := by
          rw [heq, sub_self, zero_div]; exact Real.smoothTransition.zero_of_nonpos le_rfl
        have hsm0 : Real.smoothTransition (min (p.2 0 - r2bVWall (p.2 1)) (-r2bVWall (p.2 1) - p.2 0) / δ_v) = 0 := by
          rw [heq, sub_self, min_eq_left (by linarith), zero_div]
          exact Real.smoothTransition.zero_of_nonpos le_rfl
        simp [hs0, hsm0, r2bVWallPushNeg_zero, s24cCornerQ1_zero, s24cCornerQ2Vert_zero]
  · let lM : ℝ × Euc 2 → ℝ := fun p =>
      p.1 * Real.smoothTransition (min (p.2 0 - r2bVWall (p.2 1)) (-r2bVWall (p.2 1) - p.2 0) / δ_v)
    have hlM : Continuous lM :=
      continuous_fst.mul (Real.smoothTransition.continuous.comp
        (((hv0_c.sub hvw_c).min (hvw_c.neg.sub hv0_c)).div_const δ_v))
    have hc : ContinuousOn (fun p : ℝ × Euc 2 =>
        s24cCornerQ2Vert (1 + ε) δ_y (lM p) (s24cCornerQ1 ε (lM p) p.2)) S_M :=
      hQ2V_c.comp_continuousOn (hlM.continuousOn.prodMk
        (hQ1_M.comp (hlM.continuousOn.prodMk continuous_snd.continuousOn) fun p hp => hp))
    exact hc.congr fun p hp => by
      dsimp only; unfold s24cCornerVPush
      rw [ite_eq_right (not_lt.mpr hp.1), ite_eq_right (not_lt.mpr hp.2)]
  · have hc : Continuous (fun p : ℝ × Euc 2 =>
        s24cReflX (r2bVWallPushNeg (1 + ε) (p.1 * Real.smoothTransition ((p.2 0 + r2bVWall (p.2 1)) / δ_v)) (s24cReflX p.2))) :=
      continuous_s24cReflX.comp (hPN_c.comp ((continuous_fst.mul (Real.smoothTransition.continuous.comp
        ((hv0_c.add hvw_c).div_const δ_v))).prodMk (continuous_s24cReflX.comp continuous_snd)))
    exact hc.continuousOn.congr fun p hp => by
      dsimp only; unfold s24cCornerVPush
      have hp' : -r2bVWall (p.2 1) ≤ p.2 0 := hp
      have hneg : r2bVWall (p.2 1) < 0 := (r2bVWall_lt_neg_705 _).trans (by norm_num)
      rw [ite_eq_right (show ¬ (p.2 0 < r2bVWall (p.2 1)) by linarith)]
      by_cases hgt : -r2bVWall (p.2 1) < p.2 0
      · exact ite_eq_left hgt
      · have heq : p.2 0 = -r2bVWall (p.2 1) := le_antisymm (not_lt.mp hgt) hp'
        rw [ite_eq_right hgt]
        have hs0 : Real.smoothTransition ((p.2 0 + r2bVWall (p.2 1)) / δ_v) = 0 := by
          rw [heq, neg_add_cancel, zero_div]; exact Real.smoothTransition.zero_of_nonpos le_rfl
        have hsm0 : Real.smoothTransition (min (p.2 0 - r2bVWall (p.2 1)) (-r2bVWall (p.2 1) - p.2 0) / δ_v) = 0 := by
          rw [heq, sub_self, min_eq_right (by linarith), zero_div]
          exact Real.smoothTransition.zero_of_nonpos le_rfl
        simp [hs0, hsm0, r2bVWallPushNeg_zero, s24cReflX_invol, s24cCornerQ1_zero, s24cCornerQ2Vert_zero]

private lemma s24c_pushNeg_props {R l : ℝ} (hR1 : 1 < R) (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    {v : Euc 2} (hlt : v 0 < r2bVWall (v 1)) :
    let v' := r2bVWallPushNeg R l v
    ‖v'‖ ≤ max ‖v‖ R ∧ (R ≤ ‖v‖ → R ≤ ‖v'‖) ∧
    v' 0 < r2bVWall (v' 1) ∧ v' 0 < 0 ∧
    (l = 1 → ‖v‖ ≤ R → ‖v'‖ = R) := by
  set v' := r2bVWallPushNeg R l v
  have hv'1 : v' 1 = v 1 := rfl
  have hv'0 : v' 0 = v 0 - l * max 0 (v 0 + Real.sqrt (max 0 (R ^ 2 - v 1 ^ 2))) := rfl
  have hv'0_le : v' 0 ≤ v 0 := by
    rw [hv'0]; nlinarith [le_max_left (0 : ℝ) (v 0 + Real.sqrt (max 0 (R ^ 2 - v 1 ^ 2)))]
  have hv0_neg : v 0 < 0 := hlt.trans ((r2bVWall_lt_neg_705 _).trans (by norm_num))
  have hv'0_neg : v' 0 < 0 := lt_of_le_of_lt hv'0_le hv0_neg
  have hnorm_ge : ‖v‖ ≤ ‖v'‖ := by
    have hsq : ‖v‖ ^ 2 ≤ ‖v'‖ ^ 2 := by
      rw [s24c_norm_sq_euc2, s24c_norm_sq_euc2, hv'1]; nlinarith
    nlinarith [norm_nonneg v, norm_nonneg v']
  refine ⟨?_, fun h => h.trans hnorm_ge, by rw [hv'1]; exact lt_of_le_of_lt hv'0_le hlt, hv'0_neg, ?_⟩
  · by_cases hR : R ≤ ‖v‖
    · have hmax : max 0 (v 0 + Real.sqrt (max 0 (R ^ 2 - v 1 ^ 2))) = 0 := by
        apply max_eq_left
        have hsq : R ^ 2 ≤ v 0 ^ 2 + v 1 ^ 2 := by rw [← s24c_norm_sq_euc2]; nlinarith
        have hrt : Real.sqrt (max 0 (R ^ 2 - v 1 ^ 2)) ≤ -v 0 := by
          rw [Real.sqrt_le_left (by linarith)]; exact max_le (by nlinarith) (by linarith)
        linarith
      have heq : v' = v := by
        ext i; fin_cases i
        · change v' 0 = v 0; rw [hv'0, hmax, mul_zero, sub_zero]
        · exact hv'1
      rw [heq]; exact le_max_left _ _
    · push Not at hR
      have hsq : v 0 ^ 2 + v 1 ^ 2 < R ^ 2 := by rw [← s24c_norm_sq_euc2]; nlinarith [norm_nonneg v]
      have hsub_nn : 0 ≤ R ^ 2 - v 1 ^ 2 := by nlinarith
      have hrt_sq : Real.sqrt (R ^ 2 - v 1 ^ 2) ^ 2 = R ^ 2 - v 1 ^ 2 := Real.sq_sqrt hsub_nn
      have hrt_ge : -v 0 ≤ Real.sqrt (R ^ 2 - v 1 ^ 2) := by
        nlinarith [Real.sqrt_nonneg (R ^ 2 - v 1 ^ 2)]
      have hv'0_ge : -Real.sqrt (R ^ 2 - v 1 ^ 2) ≤ v' 0 := by
        rw [hv'0, max_eq_right hsub_nn, max_eq_right (by linarith)]; nlinarith
      have hsq' : ‖v'‖ ^ 2 ≤ R ^ 2 := by
        rw [s24c_norm_sq_euc2, hv'1]; nlinarith [Real.sqrt_nonneg (R ^ 2 - v 1 ^ 2)]
      exact (le_of_sq_le_sq hsq' (by linarith)).trans (le_max_right _ _)
  · intro hl1eq hvR
    have hsq : v 0 ^ 2 + v 1 ^ 2 ≤ R ^ 2 := by rw [← s24c_norm_sq_euc2]; nlinarith [norm_nonneg v]
    have hsub_nn : 0 ≤ R ^ 2 - v 1 ^ 2 := by nlinarith
    have hrt_sq : Real.sqrt (R ^ 2 - v 1 ^ 2) ^ 2 = R ^ 2 - v 1 ^ 2 := Real.sq_sqrt hsub_nn
    have hrt_ge : -v 0 ≤ Real.sqrt (R ^ 2 - v 1 ^ 2) := by
      nlinarith [Real.sqrt_nonneg (R ^ 2 - v 1 ^ 2)]
    have hv'0_eq : v' 0 = -Real.sqrt (R ^ 2 - v 1 ^ 2) := by
      rw [hv'0, hl1eq, one_mul, max_eq_right hsub_nn, max_eq_right (by linarith)]; ring
    have hsq' : ‖v'‖ ^ 2 = R ^ 2 := by
      rw [s24c_norm_sq_euc2, hv'0_eq, hv'1, neg_sq, hrt_sq]; ring
    nlinarith [norm_nonneg v']

private lemma s24c_r2bVWallQ1_props {ε l : ℝ} (hε0 : 0 < ε) (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    {u : Euc 2} (_hu : r2bVWall (u 1) ≤ u 0) :
    let q := r2bVWallQ1 ε l u
    q 0 ^ 2 ≤ u 0 ^ 2 ∧ ‖q‖ ≤ ‖u‖ ∧ (1 + ε ≤ ‖u‖ → ‖q‖ = ‖u‖) ∧
    |u 1| ≤ |q 1| ∧ (u 0 ≤ 0 → q 0 ≤ 0) ∧
    (r2bVWall (u 1) < u 0 → u 0 ≤ 0 → r2bVWall (q 1) < q 0) ∧
    (l = 1 → -(7 / 10 : ℝ) ≤ q 0) := by
  set q := r2bVWallQ1 ε l u
  have hq0_sq : q 0 ^ 2 ≤ u 0 ^ 2 := by
    change (u 0 + l * max 0 (-(7 / 10 : ℝ) - u 0)) ^ 2 ≤ u 0 ^ 2
    by_cases h7 : u 0 ≤ -(7 / 10 : ℝ)
    · rw [max_eq_right (by linarith)]
      have hlo : u 0 ≤ u 0 + l * (-(7 / 10 : ℝ) - u 0) := by nlinarith
      have hhi : u 0 + l * (-(7 / 10 : ℝ) - u 0) ≤ 0 := by nlinarith
      nlinarith
    · rw [max_eq_left (by linarith), mul_zero, add_zero]
  have hq_nsq : ‖q‖ ^ 2 = q 0 ^ 2 + u 1 ^ 2 +
      Real.smoothTransition ((‖u‖ - 1) / ε) * (u 0 ^ 2 - q 0 ^ 2) := by
    rw [s24c_norm_sq_euc2]; dsimp only [q, r2bVWallQ1]
    have hsub : 0 ≤ u 0 ^ 2 - (u 0 + l * max 0 (-(7 / 10 : ℝ) - u 0)) ^ 2 := sub_nonneg.mpr hq0_sq
    have harg : 0 ≤ u 1 ^ 2 + Real.smoothTransition ((‖u‖ - 1) / ε) *
        (u 0 ^ 2 - (u 0 + l * max 0 (-(7 / 10 : ℝ) - u 0)) ^ 2) :=
      add_nonneg (sq_nonneg _) (mul_nonneg (Real.smoothTransition.nonneg _) hsub)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, max_eq_right hsub]
    split_ifs <;> simp [Real.sq_sqrt harg, add_assoc]
  have hq_le : ‖q‖ ≤ ‖u‖ := by
    have h1 : ‖q‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [hq_nsq, s24c_norm_sq_euc2]; nlinarith [Real.smoothTransition.le_one ((‖u‖ - 1) / ε)]
    nlinarith [norm_nonneg q, norm_nonneg u]
  have hq_eq : 1 + ε ≤ ‖u‖ → ‖q‖ = ‖u‖ := fun huR => by
    have hm1 : Real.smoothTransition ((‖u‖ - 1) / ε) = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [one_le_div hε0]; linarith)
    have h1 : ‖q‖ ^ 2 = ‖u‖ ^ 2 := by rw [hq_nsq, hm1, s24c_norm_sq_euc2]; ring
    nlinarith [norm_nonneg q, norm_nonneg u]
  have hq1_ge : |u 1| ≤ |q 1| := by
    have hsq1 : u 1 ^ 2 ≤ q 1 ^ 2 := by
      have := hq_nsq; rw [s24c_norm_sq_euc2] at this
      nlinarith [Real.smoothTransition.nonneg ((‖u‖ - 1) / ε)]
    rwa [← sq_le_sq]
  have hq0_np : u 0 ≤ 0 → q 0 ≤ 0 := fun hu0 => by
    change u 0 + l * max 0 (-(7 / 10 : ℝ) - u 0) ≤ 0
    by_cases h7 : u 0 ≤ -(7 / 10 : ℝ)
    · rw [max_eq_right (by linarith)]; nlinarith
    · rw [max_eq_left (by linarith), mul_zero, add_zero]; exact hu0
  have hq_wall : r2bVWall (u 1) < u 0 → u 0 ≤ 0 → r2bVWall (q 1) < q 0 := fun hgt hu0 => by
    by_cases h7 : -(7 / 10 : ℝ) ≤ q 0
    · exact (r2bVWall_lt_neg_705 _).trans_le (by linarith)
    · push Not at h7
      have hsq_u : u 0 ^ 2 < r2bVWall (u 1) ^ 2 := by nlinarith [r2bVWall_lt_neg_705 (u 1)]
      have hmono := r2bVWall_sq_add_sq_mono hq1_ge
      have hsq_q : q 0 ^ 2 + q 1 ^ 2 ≤ u 0 ^ 2 + u 1 ^ 2 := by
        rw [← s24c_norm_sq_euc2, ← s24c_norm_sq_euc2]; nlinarith [norm_nonneg q, norm_nonneg u]
      nlinarith [r2bVWall_lt_neg_705 (q 1)]
  have hq_7 : l = 1 → -(7 / 10 : ℝ) ≤ q 0 := fun hl1eq => by
    change -(7 / 10 : ℝ) ≤ u 0 + l * max 0 (-(7 / 10 : ℝ) - u 0)
    rw [hl1eq, one_mul]; linarith [le_max_right (0 : ℝ) (-(7 / 10 : ℝ) - u 0)]
  exact ⟨hq0_sq, hq_le, hq_eq, hq1_ge, hq0_np, hq_wall, hq_7⟩

private lemma s24c_cornerQ2Vert_props {R δ_y l : ℝ} (hR1 : 1 < R) (hδy0 : 0 < δ_y)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (w : Euc 2) :
    let v' := s24cCornerQ2Vert R δ_y l w
    ‖v'‖ ≤ max ‖w‖ R ∧ ‖w‖ ≤ ‖v'‖ ∧
    (|w 0| < -r2bVWall (w 1) → v' 0 ≠ r2bVWall (v' 1) ∧ v' 0 ≠ -r2bVWall (v' 1)) ∧
    (l = 1 → |w 0| ≤ 7 / 10 → δ_y ≤ |w 1| → ‖w‖ ≤ R → ‖v'‖ = R) := by
  set chih := Real.smoothTransition ((705 / 1000 - |w 0|) / (5 / 1000))
  set chiy := Real.smoothTransition (|w 1| / δ_y)
  set tgt := Real.sqrt (max 0 (R ^ 2 - w 0 ^ 2))
  set leff := l * chih * chiy
  let v' : Euc 2 := s24cCornerQ2Vert R δ_y l w
  have hv'0 : v' 0 = w 0 := rfl
  have hv'1_def : v' 1 = if 0 ≤ w 1 then w 1 + leff * max 0 (tgt - w 1)
                         else w 1 - leff * max 0 (tgt + w 1) := rfl
  have hleff_0 : 0 ≤ leff :=
    mul_nonneg (mul_nonneg hl0 (Real.smoothTransition.nonneg _)) (Real.smoothTransition.nonneg _)
  have hleff_1 : leff ≤ 1 := by
    have h1 := Real.smoothTransition.nonneg ((705 / 1000 - |w 0|) / (5 / 1000))
    have h2 := Real.smoothTransition.le_one ((705 / 1000 - |w 0|) / (5 / 1000))
    have h3 := Real.smoothTransition.nonneg (|w 1| / δ_y)
    have h4 := Real.smoothTransition.le_one (|w 1| / δ_y)
    have h12 : l * chih ≤ 1 := by dsimp only [chih]; nlinarith
    have h12_0 : 0 ≤ l * chih := mul_nonneg hl0 h1
    dsimp only [leff, chiy]; nlinarith
  have hv'1_ge : |w 1| ≤ |v' 1| := by
    rw [hv'1_def]
    split_ifs with h1
    · rw [abs_of_nonneg h1, abs_of_nonneg (by nlinarith [le_max_left (0 : ℝ) (tgt - w 1)])]
      nlinarith [le_max_left (0 : ℝ) (tgt - w 1)]
    · rw [abs_of_neg (not_le.mp h1), abs_of_neg (by nlinarith [le_max_left (0 : ℝ) (tgt + w 1)])]
      nlinarith [le_max_left (0 : ℝ) (tgt + w 1)]
  have hv'_norm_ge : ‖w‖ ≤ ‖v'‖ := by
    have hsq1 : w 1 ^ 2 ≤ v' 1 ^ 2 := sq_le_sq.mpr hv'1_ge
    have hsq : ‖w‖ ^ 2 ≤ ‖v'‖ ^ 2 := by rw [s24c_norm_sq_euc2, s24c_norm_sq_euc2, hv'0]; linarith
    nlinarith [norm_nonneg w, norm_nonneg v']
  have hv'_norm_le : ‖v'‖ ≤ max ‖w‖ R := by
    by_cases hwR : R ≤ ‖w‖
    · have hsq : R ^ 2 ≤ w 0 ^ 2 + w 1 ^ 2 := by rw [← s24c_norm_sq_euc2]; nlinarith
      have hrt : tgt ≤ |w 1| := by
        rw [Real.sqrt_le_left (abs_nonneg _)]
        exact max_le (sq_nonneg _) (by rw [sq_abs]; linarith)
      have hv'1_eq : v' 1 = w 1 := by
        rw [hv'1_def]; split_ifs with h1
        · rw [abs_of_nonneg h1] at hrt
          rw [max_eq_left (by linarith : tgt - w 1 ≤ 0), mul_zero, add_zero]
        · rw [abs_of_neg (not_le.mp h1)] at hrt
          rw [max_eq_left (by linarith : tgt + w 1 ≤ 0), mul_zero, sub_zero]
      have hveq : v' = w := by
        ext i; fin_cases i
        · change v' 0 = w 0; exact hv'0
        · change v' 1 = w 1; exact hv'1_eq
      rw [hveq]; exact le_max_left _ _
    · push Not at hwR
      have hsq : w 0 ^ 2 + w 1 ^ 2 < R ^ 2 := by rw [← s24c_norm_sq_euc2]; nlinarith [norm_nonneg w]
      have hsub : 0 ≤ R ^ 2 - w 0 ^ 2 := by nlinarith
      have htgt_sq : tgt ^ 2 = R ^ 2 - w 0 ^ 2 := by dsimp only [tgt]; rw [max_eq_right hsub, Real.sq_sqrt hsub]
      have hw1_le : |w 1| ≤ tgt := by nlinarith [Real.sqrt_nonneg (max 0 (R ^ 2 - w 0 ^ 2)), sq_abs (w 1)]
      have hv'1_le : |v' 1| ≤ tgt := by
        rw [hv'1_def]; split_ifs with h1
        · rw [abs_of_nonneg h1] at hw1_le
          rw [abs_of_nonneg (by nlinarith [le_max_left (0 : ℝ) (tgt - w 1)]), max_eq_right (by linarith)]; nlinarith
        · rw [abs_of_neg (not_le.mp h1)] at hw1_le
          rw [abs_of_neg (by nlinarith [le_max_left (0 : ℝ) (tgt + w 1)]), max_eq_right (by linarith)]; nlinarith
      have hsq1' : v' 1 ^ 2 ≤ tgt ^ 2 := sq_le_sq.mpr (hv'1_le.trans (le_abs_self tgt))
      have hsq' : ‖v'‖ ^ 2 ≤ R ^ 2 := by rw [s24c_norm_sq_euc2, hv'0]; linarith
      exact (le_of_sq_le_sq hsq' (by linarith)).trans (le_max_right _ _)
  refine ⟨hv'_norm_le, hv'_norm_ge, fun hlt => ?_, fun hl1eq hw0_7 hw1_dy hwR => ?_⟩
  · by_cases h705 : |w 0| < 705 / 1000
    · have h1 := r2bVWall_lt_neg_705 (v' 1)
      rw [hv'0]
      exact ⟨fun h => by linarith [neg_le_abs (w 0)], fun h => by linarith [le_abs_self (w 0)]⟩
    · push Not at h705
      have hch0 : chih = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
      have hle0 : leff = 0 := by dsimp only [leff]; rw [hch0, mul_zero, zero_mul]
      have hv'eq : v' = w := by
        ext i; fin_cases i
        · change v' 0 = w 0; exact hv'0
        · change v' 1 = w 1; rw [hv'1_def]; split_ifs <;> simp [hle0]
      change v' 0 ≠ r2bVWall (v' 1) ∧ v' 0 ≠ -r2bVWall (v' 1)
      rw [hv'eq]
      exact ⟨fun h => by linarith [neg_le_abs (w 0)], fun h => by linarith [le_abs_self (w 0)]⟩
  · have hch1 : chih = 1 := Real.smoothTransition.one_of_one_le (by rw [one_le_div (by norm_num)]; linarith)
    have hcy1 : chiy = 1 := Real.smoothTransition.one_of_one_le (by rwa [one_le_div hδy0])
    have hle1 : leff = 1 := by dsimp only [leff]; rw [hl1eq, hch1, hcy1]; ring
    have hsq : w 0 ^ 2 + w 1 ^ 2 ≤ R ^ 2 := by rw [← s24c_norm_sq_euc2]; nlinarith [norm_nonneg w]
    have hsub : 0 ≤ R ^ 2 - w 0 ^ 2 := by nlinarith
    have htgt_sq : tgt ^ 2 = R ^ 2 - w 0 ^ 2 := by dsimp only [tgt]; rw [max_eq_right hsub, Real.sq_sqrt hsub]
    have hw1_le : |w 1| ≤ tgt := by nlinarith [Real.sqrt_nonneg (max 0 (R ^ 2 - w 0 ^ 2)), sq_abs (w 1)]
    have hv'1_sq : v' 1 ^ 2 = tgt ^ 2 := by
      rw [hv'1_def, hle1, one_mul]
      split_ifs with h1
      · rw [abs_of_nonneg h1] at hw1_le; rw [max_eq_right (by linarith)]; ring
      · rw [abs_of_neg (not_le.mp h1)] at hw1_le; rw [max_eq_right (by linarith)]; ring
    have hsq' : ‖v'‖ ^ 2 = R ^ 2 := by rw [s24c_norm_sq_euc2, hv'0, hv'1_sq, htgt_sq]; ring
    nlinarith [norm_nonneg v']

/-- Key geometric invariants of `s24cCornerVPush ε δ_v δ_y lam v` for `lam ∈ [0, 1]`. -/
theorem s24cCornerVPush_props {ε δ_v δ_y lam : ℝ} (hε0 : 0 < ε) (hδv0 : 0 < δ_v) (hδy0 : 0 < δ_y)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (v : Euc 2) :
    let v' := s24cCornerVPush ε δ_v δ_y lam v
    ‖v'‖ ≤ max ‖v‖ (1 + ε) ∧
    (1 + ε ≤ ‖v‖ → 1 + ε ≤ ‖v'‖) ∧
    (v 0 ≠ r2bVWall (v 1) ∧ v 0 ≠ -r2bVWall (v 1) →
      v' 0 ≠ r2bVWall (v' 1) ∧ v' 0 ≠ -r2bVWall (v' 1)) ∧
    (lam = 1 → ‖v‖ ≤ 1 + ε → δ_v ≤ |v 0 - r2bVWall (v 1)| → δ_v ≤ |v 0 + r2bVWall (v 1)| →
      δ_y ≤ |v 1| → ‖v'‖ = 1 + ε) := by
  set R := 1 + ε
  have hR1 : 1 < R := by linarith
  by_cases hL : v 0 < r2bVWall (v 1)
  · set l := lam * Real.smoothTransition ((r2bVWall (v 1) - v 0) / δ_v)
    have hl_0 : 0 ≤ l := mul_nonneg hl0 (Real.smoothTransition.nonneg _)
    have hl_1 : l ≤ 1 := by
      have h0 := Real.smoothTransition.nonneg ((r2bVWall (v 1) - v 0) / δ_v)
      have h1 := Real.smoothTransition.le_one ((r2bVWall (v 1) - v 0) / δ_v); dsimp only [l]; nlinarith
    have hEq : s24cCornerVPush ε δ_v δ_y lam v = r2bVWallPushNeg R l v := by
      unfold s24cCornerVPush; exact ite_eq_left hL
    obtain ⟨h1, h2, h3, _, h5⟩ := s24c_pushNeg_props hR1 hl_0 hl_1 hL
    dsimp only; rw [hEq]
    refine ⟨h1, h2, fun _ => ⟨h3.ne, by linarith [r2bVWall_lt_neg_705 ((r2bVWallPushNeg R l v) 1)]⟩,
      fun hlam hvR hdvB _ _ => h5 ?_ hvR⟩
    have hdv' : δ_v ≤ r2bVWall (v 1) - v 0 := by
      rwa [abs_of_neg (by linarith : v 0 - r2bVWall (v 1) < 0), neg_sub] at hdvB
    have hst : Real.smoothTransition ((r2bVWall (v 1) - v 0) / δ_v) = 1 :=
      Real.smoothTransition.one_of_one_le (by rwa [one_le_div hδv0])
    dsimp only [l]; rw [hlam, hst, mul_one]
  · by_cases hR : -r2bVWall (v 1) < v 0
    · set l := lam * Real.smoothTransition ((v 0 + r2bVWall (v 1)) / δ_v)
      have hl_0 : 0 ≤ l := mul_nonneg hl0 (Real.smoothTransition.nonneg _)
      have hl_1 : l ≤ 1 := by
        have h0 := Real.smoothTransition.nonneg ((v 0 + r2bVWall (v 1)) / δ_v)
        have h1 := Real.smoothTransition.le_one ((v 0 + r2bVWall (v 1)) / δ_v); dsimp only [l]; nlinarith
      have hEq : s24cCornerVPush ε δ_v δ_y lam v = s24cReflX (r2bVWallPushNeg R l (s24cReflX v)) := by
        unfold s24cCornerVPush; rw [ite_eq_right hL, ite_eq_left hR]
      have hlt_r : (s24cReflX v) 0 < r2bVWall ((s24cReflX v) 1) := by
        change -(v 0) < r2bVWall (v 1); linarith
      obtain ⟨h1, h2, h3, h4, h5⟩ := s24c_pushNeg_props hR1 hl_0 hl_1 hlt_r
      rw [s24cReflX_norm] at h1 h2 h5
      dsimp only; rw [hEq, s24cReflX_norm]
      refine ⟨h1, h2, fun _ => ⟨?_, ?_⟩, fun hlam hvR _ hdvA _ => h5 ?_ hvR⟩
      · have hpos : 0 < (s24cReflX (r2bVWallPushNeg R l (s24cReflX v))) 0 := by
          change 0 < -((r2bVWallPushNeg R l (s24cReflX v)) 0); linarith
        linarith [r2bVWall_lt_neg_705 ((s24cReflX (r2bVWallPushNeg R l (s24cReflX v))) 1)]
      · change -((r2bVWallPushNeg R l (s24cReflX v)) 0) ≠ -r2bVWall ((r2bVWallPushNeg R l (s24cReflX v)) 1)
        exact fun h => h3.ne (neg_inj.mp h)
      · have hdv' : δ_v ≤ v 0 + r2bVWall (v 1) := by
          rwa [abs_of_pos (by linarith : 0 < v 0 + r2bVWall (v 1))] at hdvA
        have hst : Real.smoothTransition ((v 0 + r2bVWall (v 1)) / δ_v) = 1 :=
          Real.smoothTransition.one_of_one_le (by rwa [one_le_div hδv0])
        dsimp only [l]; rw [hlam, hst, mul_one]
    · set l := lam * Real.smoothTransition (min (v 0 - r2bVWall (v 1)) (-r2bVWall (v 1) - v 0) / δ_v)
      have hl_0 : 0 ≤ l := mul_nonneg hl0 (Real.smoothTransition.nonneg _)
      have hl_1 : l ≤ 1 := by
        have h0 := Real.smoothTransition.nonneg (min (v 0 - r2bVWall (v 1)) (-r2bVWall (v 1) - v 0) / δ_v)
        have h1 := Real.smoothTransition.le_one (min (v 0 - r2bVWall (v 1)) (-r2bVWall (v 1) - v 0) / δ_v)
        dsimp only [l]; nlinarith
      have hEq : s24cCornerVPush ε δ_v δ_y lam v = s24cCornerQ2Vert R δ_y l (s24cCornerQ1 ε l v) := by
        unfold s24cCornerVPush; rw [ite_eq_right hL, ite_eq_right hR]
      set w := s24cCornerQ1 ε l v
      have hw_props : ‖w‖ ≤ ‖v‖ ∧ (R ≤ ‖v‖ → ‖w‖ = ‖v‖) ∧ |v 1| ≤ |w 1| ∧
          (v 0 ≠ r2bVWall (v 1) ∧ v 0 ≠ -r2bVWall (v 1) → |w 0| < -r2bVWall (w 1)) ∧
          (l = 1 → |w 0| ≤ 7 / 10) := by
        by_cases h0 : 0 ≤ v 0
        · have hwdef : w = s24cReflX (r2bVWallQ1 ε l (s24cReflX v)) := by
            dsimp only [w, s24cCornerQ1]; exact ite_eq_left h0
          obtain ⟨_, hle, heq, hy, hnp, hwl, h7⟩ :=
            s24c_r2bVWallQ1_props hε0 hl_0 hl_1 (u := s24cReflX v)
              (by change r2bVWall (v 1) ≤ -(v 0); linarith [not_lt.mp hR])
          rw [s24cReflX_norm] at hle heq
          rw [hwdef, s24cReflX_norm]
          refine ⟨hle, heq, hy, fun ⟨_, hneA⟩ => ?_, fun hl1eq => ?_⟩
          · have hlt_r : r2bVWall ((s24cReflX v) 1) < (s24cReflX v) 0 := by
              change r2bVWall (v 1) < -(v 0); exact lt_of_le_of_ne (by linarith [not_lt.mp hR]) (fun h => hneA (by linarith))
            have hw0_nn : 0 ≤ (s24cReflX (r2bVWallQ1 ε l (s24cReflX v))) 0 := by
              change 0 ≤ -((r2bVWallQ1 ε l (s24cReflX v)) 0); linarith [hnp (by change -(v 0) ≤ 0; linarith)]
            rw [abs_of_nonneg hw0_nn]
            change -((r2bVWallQ1 ε l (s24cReflX v)) 0) < -r2bVWall ((r2bVWallQ1 ε l (s24cReflX v)) 1)
            linarith [hwl hlt_r (by change -(v 0) ≤ 0; linarith)]
          · have hw0_nn : 0 ≤ (s24cReflX (r2bVWallQ1 ε l (s24cReflX v))) 0 := by
              change 0 ≤ -((r2bVWallQ1 ε l (s24cReflX v)) 0); linarith [hnp (by change -(v 0) ≤ 0; linarith)]
            rw [abs_of_nonneg hw0_nn]; change -((r2bVWallQ1 ε l (s24cReflX v)) 0) ≤ 7 / 10; linarith [h7 hl1eq]
        · have hwdef : w = r2bVWallQ1 ε l v := by dsimp only [w, s24cCornerQ1]; exact ite_eq_right h0
          obtain ⟨_, hle, heq, hy, hnp, hwl, h7⟩ := s24c_r2bVWallQ1_props hε0 hl_0 hl_1 (not_lt.mp hL)
          rw [hwdef]
          refine ⟨hle, heq, hy, fun ⟨hneB, _⟩ => ?_, fun hl1eq => ?_⟩
          · have hlt_v : r2bVWall (v 1) < v 0 := lt_of_le_of_ne (not_lt.mp hL) hneB.symm
            have hw0_np : (r2bVWallQ1 ε l v) 0 ≤ 0 := hnp (not_le.mp h0).le
            rw [abs_of_nonpos hw0_np]; linarith [hwl hlt_v (not_le.mp h0).le]
          · rw [abs_of_nonpos (hnp (not_le.mp h0).le)]; linarith [h7 hl1eq]
      obtain ⟨hq_le, hq_ge, hq_wall, hq_hit⟩ := s24c_cornerQ2Vert_props hR1 hδy0 hl_0 hl_1 w
      dsimp only; rw [hEq]
      refine ⟨hq_le.trans (max_le_max hw_props.1 le_rfl),
        fun hvR => hvR.trans ((hw_props.2.1 hvR).symm.le.trans hq_ge),
        fun hne => hq_wall (hw_props.2.2.2.1 hne),
        fun hlam hvR hdvB hdvA hdy => ?_⟩
      have hl1eq : l = 1 := by
        have hmin : δ_v ≤ min (v 0 - r2bVWall (v 1)) (-r2bVWall (v 1) - v 0) :=
          le_min (by rwa [abs_of_nonneg (by linarith [not_lt.mp hL])] at hdvB)
                 (by rw [show -r2bVWall (v 1) - v 0 = -(v 0 + r2bVWall (v 1)) by ring]
                     rwa [abs_of_nonpos (by linarith [not_lt.mp hR])] at hdvA)
        have hst : Real.smoothTransition (min (v 0 - r2bVWall (v 1)) (-r2bVWall (v 1) - v 0) / δ_v) = 1 :=
          Real.smoothTransition.one_of_one_le (by rwa [one_le_div hδv0])
        dsimp only [l]; rw [hlam, hst, mul_one]
      exact hq_hit hl1eq (hw_props.2.2.2.2 hl1eq) (hdy.trans hw_props.2.2.1) (hw_props.1.trans hvR)

/-- Radial outward scaling factor on `(α_θ, α_φ)` away from `(0, 0)`, identity on `max |a| |b| ≤ α_c/2`,
`max |a| |b| ≥ α₂`, and `r ≥ 1 + (5/4)*ε`. -/
def s24cCornerAlphaScale (α_c α₂ ε r a b : ℝ) : ℝ :=
  let m := max |a| |b|
  let cv := Real.smoothTransition ((1 + (5 / 4 : ℝ) * ε - r) / (ε / 4))
  let ca := Real.smoothTransition ((m - α_c / 2) / (α_c / 2))
  1 + cv * ca * max 0 (α₂ - m) / max (α_c / 4) m

lemma continuous_s24cCornerAlphaScale {α_c α₂ ε : ℝ} (hαc0 : 0 < α_c) :
    Continuous (fun p : ℝ × ℝ × ℝ => s24cCornerAlphaScale α_c α₂ ε p.1 p.2.1 p.2.2) := by
  have hm_c : Continuous (fun p : ℝ × ℝ × ℝ => max |p.2.1| |p.2.2|) :=
    (continuous_fst.comp continuous_snd).abs.max (continuous_snd.comp continuous_snd).abs
  have hcv_c : Continuous (fun p : ℝ × ℝ × ℝ => Real.smoothTransition ((1 + (5 / 4 : ℝ) * ε - p.1) / (ε / 4))) :=
    Real.smoothTransition.continuous.comp ((continuous_const.sub continuous_fst).div_const _)
  have hca_c : Continuous (fun p : ℝ × ℝ × ℝ => Real.smoothTransition ((max |p.2.1| |p.2.2| - α_c / 2) / (α_c / 2))) :=
    Real.smoothTransition.continuous.comp ((hm_c.sub continuous_const).div_const _)
  exact continuous_const.add (((hcv_c.mul hca_c).mul (continuous_const.max (continuous_const.sub hm_c))).div
    (continuous_const.max hm_c) fun p => (lt_of_lt_of_le (by linarith) (le_max_left _ _)).ne')

lemma s24cCornerAlphaScale_props {α_c α₂ ε r a b : ℝ} (hαc0 : 0 < α_c) (_hαlt : α_c < α₂) (hε0 : 0 < ε) :
    let s := s24cCornerAlphaScale α_c α₂ ε r a b
    let m := max |a| |b|
    1 ≤ s ∧
    max |s * a| |s * b| ≤ max m α₂ ∧
    (α₂ ≤ m ∨ 1 + (5 / 4 : ℝ) * ε ≤ r → s = 1) ∧
    (r ≤ 1 + ε → α_c ≤ m → m ≤ α₂ → max |s * a| |s * b| = α₂) := by
  set m := max |a| |b|
  set cv := Real.smoothTransition ((1 + (5 / 4 : ℝ) * ε - r) / (ε / 4))
  set ca := Real.smoothTransition ((m - α_c / 2) / (α_c / 2))
  set d := max (α_c / 4) m
  set s := 1 + cv * ca * max 0 (α₂ - m) / d
  have hm_nn : 0 ≤ m := le_trans (abs_nonneg a) (le_max_left _ _)
  have hd_pos : 0 < d := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hcv0 : 0 ≤ cv := Real.smoothTransition.nonneg _
  have hcv1 : cv ≤ 1 := Real.smoothTransition.le_one _
  have hca0 : 0 ≤ ca := Real.smoothTransition.nonneg _
  have hca1 : ca ≤ 1 := Real.smoothTransition.le_one _
  have hprod0 : 0 ≤ cv * ca := mul_nonneg hcv0 hca0
  have hprod1 : cv * ca ≤ 1 := by nlinarith
  have hs1 : 1 ≤ s := by
    have : 0 ≤ cv * ca * max 0 (α₂ - m) / d := div_nonneg (mul_nonneg hprod0 (le_max_left _ _)) hd_pos.le
    dsimp only [s]; linarith
  have hmax_eq : max |s * a| |s * b| = s * m := by
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < s), mul_max_of_nonneg _ _ (by linarith)]
  change 1 ≤ s ∧ max |s * a| |s * b| ≤ max m α₂ ∧
    (α₂ ≤ m ∨ 1 + (5 / 4 : ℝ) * ε ≤ r → s = 1) ∧
    (r ≤ 1 + ε → α_c ≤ m → m ≤ α₂ → max |s * a| |s * b| = α₂)
  refine ⟨hs1, ?_, ?_, ?_⟩
  · rw [hmax_eq]
    by_cases hca_z : m ≤ α_c / 2
    · have h0 : ca = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      have hseq : s = 1 := by dsimp only [s]; rw [h0, mul_zero, zero_mul, zero_div, add_zero]
      rw [hseq, one_mul]; exact le_max_left _ _
    · push Not at hca_z
      have hdm : d = m := max_eq_right (by linarith)
      have hsm : s * m = m + cv * ca * max 0 (α₂ - m) := by
        dsimp only [s]; rw [hdm, add_mul, one_mul, div_mul_cancel₀ _ (by linarith)]
      rw [hsm]
      by_cases hm2 : m ≤ α₂
      · rw [max_eq_right (by linarith)]; exact (by nlinarith : m + cv * ca * (α₂ - m) ≤ α₂).trans (le_max_right _ _)
      · rw [max_eq_left (by linarith), mul_zero, add_zero]; exact le_max_left _ _
  · rintro (hm2 | hr)
    · dsimp only [s]; rw [max_eq_left (by linarith : α₂ - m ≤ 0), mul_zero, zero_div, add_zero]
    · have h0 : cv = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      dsimp only [s]; rw [h0, zero_mul, zero_mul, zero_div, add_zero]
  · intro hr hm_lo hm_hi
    have hcv_1 : cv = 1 := Real.smoothTransition.one_of_one_le (by rw [one_le_div (by linarith)]; linarith)
    have hca_1 : ca = 1 := Real.smoothTransition.one_of_one_le (by rw [one_le_div (by linarith)]; linarith)
    have hdm : d = m := max_eq_right (by linarith)
    rw [hmax_eq]; dsimp only [s]
    rw [hcv_1, hca_1, one_mul, one_mul, max_eq_right (by linarith), hdm, add_mul, one_mul,
      div_mul_cancel₀ _ (by linarith)]; ring

#print axioms continuous_s24cReflX
#print axioms continuous_s24cCornerVPush
#print axioms s24cCornerVPush_props
#print axioms continuous_s24cCornerAlphaScale
#print axioms s24cCornerAlphaScale_props

end Poincare4DModern.Core
