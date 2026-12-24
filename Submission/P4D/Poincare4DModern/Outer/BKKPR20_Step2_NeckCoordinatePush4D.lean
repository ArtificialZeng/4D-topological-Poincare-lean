import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_FramedNeckSlidePart2_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Verified coordinate-axis push primitives for Step 2
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold InnerProductSpace
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

section CoordinatePush

/-- Helper: simple 1-coordinate smooth push of `c` to `c + d • e_dir` supported inside a compact box
`{(∑_{i≠dir} (x i - c i)²) ≤ R_tr², a_lo ≤ x dir ≤ a_hi}` inside `U`! -/
lemma exists_smoothBoxPush4D_verified {U : Set Euc4} (c : Euc4) (dir : Fin 4)
    {d a_lo a_min a_max a_hi R_tr : ℝ}
    (hlo : a_lo < a_min) (hmid : a_min ≤ a_max) (hhi : a_max < a_hi) (hR : 0 < R_tr)
    (hc_lo : a_min ≤ c dir) (hc_hi : c dir ≤ a_max)
    (hd_lo : a_min ≤ c dir + d) (hd_hi : c dir + d ≤ a_max)
    (hBox : {x : Euc4 | (∑ i : Fin 4, if i = dir then (0 : ℝ) else (x i - c i) ^ 2) ≤ R_tr ^ 2 ∧
      a_lo ≤ x dir ∧ x dir ≤ a_hi} ⊆ U) :
    ∃ Φ : SmoothAmbientIsotopy4D U,
      (∀ t (x : Euc4),
        (R_tr ^ 2 < (∑ i : Fin 4, if i = dir then (0 : ℝ) else (x i - c i) ^ 2) ∨
          x dir < a_lo ∨ a_hi < x dir) → Φ.toAmbient.homeo t x = x) ∧
      (∀ (x : Euc4),
        (∑ i : Fin 4, if i = dir then (0 : ℝ) else (x i - c i) ^ 2) ≤ (R_tr / 4) ^ 2 →
        x dir = c dir →
        Φ.toAmbient.homeo 1 x = x + d • EuclideanSpace.single dir 1) ∧
      (∀ (x : Euc4), x dir = c dir →
        min (c dir) (c dir + d) ≤ (Φ.toAmbient.homeo 1 x) dir ∧
        (Φ.toAmbient.homeo 1 x) dir ≤ max (c dir) (c dir + d) ∧
        ∀ i : Fin 4, i ≠ dir → (Φ.toAmbient.homeo 1 x) i = x i) := by
  let c₀ : Euc4 := WithLp.toLp 2 (fun i : Fin 4 => if i = dir then 0 else c i)
  let U₀ : Set Euc4 := (fun y => y + c₀) ⁻¹' U
  let H₀ : Euc4 → ℝ := fun y =>
    let r2 := ∑ i : Fin 4, if i = dir then (0 : ℝ) else (y i) ^ 2
    d * (1 - Real.smoothTransition ((r2 - (R_tr / 4) ^ 2) / ((R_tr / 2) ^ 2 - (R_tr / 4) ^ 2)))
  have hden : 0 < (R_tr / 2) ^ 2 - (R_tr / 4) ^ 2 := by nlinarith
  have hH₀_cd : ContDiff ℝ ∞ H₀ := by
    have hr2 : ContDiff ℝ ∞ (fun y : Euc4 => ∑ i : Fin 4, if i = dir then (0 : ℝ) else (y i) ^ 2) :=
      ContDiff.sum fun i _ => by split_ifs; exact contDiff_const; exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow 2
    exact contDiff_const.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp ((hr2.sub contDiff_const).div_const _)))
  have hH₀_indep : ∀ (y : Euc4) (s : ℝ), H₀ (y + s • EuclideanSpace.single dir 1) = H₀ y := fun y s => by
    have heq : (∑ i : Fin 4, if i = dir then (0 : ℝ) else ((y + s • EuclideanSpace.single dir 1 : Euc4) i) ^ 2) =
        ∑ i : Fin 4, if i = dir then (0 : ℝ) else (y i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      split_ifs with hi
      · rfl
      · simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, hi]
    dsimp only [H₀]
    rw [heq]
  have hH₀_supp : ∀ y : Euc4, R_tr ^ 2 ≤ (∑ i : Fin 4, if i = dir then (0 : ℝ) else (y i) ^ 2) → H₀ y = 0 := fun y hy => by
    dsimp only [H₀]
    have hge1 : 1 ≤ ((∑ i : Fin 4, if i = dir then (0 : ℝ) else (y i) ^ 2) - (R_tr / 4) ^ 2) /
        ((R_tr / 2) ^ 2 - (R_tr / 4) ^ 2) := (one_le_div hden).mpr (by nlinarith)
    rw [Real.smoothTransition.one_of_one_le hge1, sub_self, mul_zero]
  have hBox₀ : {y : Euc4 | (∑ i : Fin 4, if i = dir then (0 : ℝ) else (y i) ^ 2) ≤ R_tr ^ 2 ∧
      a_lo ≤ y dir ∧ y dir ≤ a_hi} ⊆ U₀ := fun y hy => by
    apply hBox
    refine ⟨?_, ?_, ?_⟩
    · have heq : (∑ i : Fin 4, if i = dir then (0 : ℝ) else ((y + c₀) i - c i) ^ 2) =
          ∑ i : Fin 4, if i = dir then (0 : ℝ) else (y i) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by
          split_ifs with hi
          · rfl
          · simp [c₀, hi, PiLp.add_apply]
      rw [heq]; exact hy.1
    · have : (y + c₀) dir = y dir := by simp [c₀, PiLp.add_apply]
      rw [this]; exact hy.2.1
    · have : (y + c₀) dir = y dir := by simp [c₀, PiLp.add_apply]
      rw [this]; exact hy.2.2
  obtain ⟨Φ₀, hΦ₀_push, hΦ₀_fix, hΦ₀_other, hΦ₀_bd⟩ := smoothCoordPush4D dir a_lo a_min a_max a_hi hlo hmid hhi R_tr hR
    hBox₀ H₀ hH₀_cd hH₀_indep hH₀_supp
  let Φ : SmoothAmbientIsotopy4D U := Φ₀.translate c₀ (by rintro _ ⟨y, hy, rfl⟩; exact hy)
  have hsub_tr : ∀ x : Euc4, (∑ i : Fin 4, if i = dir then (0 : ℝ) else ((x - c₀) i) ^ 2) =
      ∑ i : Fin 4, if i = dir then (0 : ℝ) else (x i - c i) ^ 2 := fun x =>
    Finset.sum_congr rfl fun i _ => by split_ifs with hi; rfl; simp [c₀, hi, PiLp.sub_apply]
  have hsub_dir : ∀ x : Euc4, (x - c₀) dir = x dir := fun x => by simp [c₀, PiLp.sub_apply]
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro t x hx
    change Φ₀.toAmbient.homeo t (x - c₀) + c₀ = x
    rw [hΦ₀_fix t (x - c₀) (by rw [hsub_tr, hsub_dir]; exact hx), sub_add_cancel]
  · intro x htr hxdir
    have hH : H₀ (x - c₀) = d := by
      dsimp only [H₀]; rw [hsub_tr]
      have hle0 : ((∑ i : Fin 4, if i = dir then (0 : ℝ) else (x i - c i) ^ 2) - (R_tr / 4) ^ 2) /
          ((R_tr / 2) ^ 2 - (R_tr / 4) ^ 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
      rw [Real.smoothTransition.zero_of_nonpos hle0, sub_zero, mul_one]
    have h1 := hΦ₀_push (x - c₀) (fun s hs => by
      rw [hsub_dir, hxdir, hH]
      constructor <;> nlinarith [hs.1, hs.2, hc_lo, hc_hi, hd_lo, hd_hi])
    change Φ₀.toAmbient.homeo 1 (x - c₀) + c₀ = x + d • EuclideanSpace.single dir 1
    rw [h1, hH]; abel
  · intro x hxdir
    have hH_bd : min 0 d ≤ H₀ (x - c₀) ∧ H₀ (x - c₀) ≤ max 0 d := by
      dsimp only [H₀]
      have h0 := Real.smoothTransition.nonneg (((∑ i : Fin 4, if i = dir then (0 : ℝ) else ((x - c₀) i) ^ 2) - (R_tr / 4) ^ 2) /
        ((R_tr / 2) ^ 2 - (R_tr / 4) ^ 2))
      have h1 := Real.smoothTransition.le_one (((∑ i : Fin 4, if i = dir then (0 : ℝ) else ((x - c₀) i) ^ 2) - (R_tr / 4) ^ 2) /
        ((R_tr / 2) ^ 2 - (R_tr / 4) ^ 2))
      by_cases hd0 : 0 ≤ d
      · rw [min_eq_left hd0, max_eq_right hd0]; constructor <;> nlinarith
      · push Not at hd0; rw [min_eq_right hd0.le, max_eq_left hd0.le]; constructor <;> nlinarith
    have h1 := hΦ₀_push (x - c₀) (fun s hs => by
      rw [hsub_dir, hxdir]
      constructor
      · have hle : min (c dir) (c dir + d) ≤ c dir + s * H₀ (x - c₀) := by
          by_cases hd0 : 0 ≤ d
          · rw [min_eq_left (by linarith)]; rw [min_eq_left hd0] at hH_bd; nlinarith [hs.1, hH_bd.1]
          · push Not at hd0; rw [min_eq_right (by linarith)]; rw [min_eq_right hd0.le, max_eq_left hd0.le] at hH_bd
            nlinarith [hs.1, hs.2, hH_bd.1, hH_bd.2]
        exact (le_min hc_lo hd_lo).trans hle
      · have hge : c dir + s * H₀ (x - c₀) ≤ max (c dir) (c dir + d) := by
          by_cases hd0 : 0 ≤ d
          · rw [max_eq_right (by linarith)]; rw [min_eq_left hd0, max_eq_right hd0] at hH_bd
            nlinarith [hs.1, hs.2, hH_bd.1, hH_bd.2]
          · push Not at hd0; rw [max_eq_left (by linarith)]; rw [max_eq_left hd0.le] at hH_bd; nlinarith [hs.1, hH_bd.2]
        exact hge.trans (max_le hc_hi hd_hi))
    have hΦ1 : Φ.toAmbient.homeo 1 x = x + H₀ (x - c₀) • EuclideanSpace.single dir 1 := by
      change Φ₀.toAmbient.homeo 1 (x - c₀) + c₀ = _; rw [h1]; abel
    rw [hΦ1]
    refine ⟨?_, ?_, fun i hi => by simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, Pi.single_apply, hi]⟩
    · have heq : (x + H₀ (x - c₀) • EuclideanSpace.single dir 1 : Euc4) dir = c dir + H₀ (x - c₀) := by
        simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, hxdir]
      rw [heq]
      by_cases hd0 : 0 ≤ d
      · rw [min_eq_left (by linarith)]; rw [min_eq_left hd0] at hH_bd; linarith
      · push Not at hd0; rw [min_eq_right (by linarith)]; rw [min_eq_right hd0.le] at hH_bd; linarith
    · have heq : (x + H₀ (x - c₀) • EuclideanSpace.single dir 1 : Euc4) dir = c dir + H₀ (x - c₀) := by
        simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, hxdir]
      rw [heq]
      by_cases hd0 : 0 ≤ d
      · rw [max_eq_right (by linarith)]; rw [max_eq_right hd0] at hH_bd; linarith
      · push Not at hd0; rw [max_eq_left (by linarith)]; rw [max_eq_left hd0.le] at hH_bd; linarith

/-- Helper: 1-coordinate smooth slab push translating EVERY `x` with transverse distance `≤ R_tr / 4`
and `x dir, x dir + d ∈ [a_min, a_max]` by `d • e_dir`, while giving global coordinate bounds for ALL `x`! -/
lemma exists_smoothSlabPush4D_verified {U : Set Euc4} (c : Euc4) (dir : Fin 4)
    {d a_lo a_min a_max a_hi R_tr : ℝ}
    (hlo : a_lo < a_min) (hmid : a_min ≤ a_max) (hhi : a_max < a_hi) (hR : 0 < R_tr)
    (hBox : {x : Euc4 | (∑ i : Fin 4, if i = dir then (0 : ℝ) else (x i - c i) ^ 2) ≤ R_tr ^ 2 ∧
      a_lo ≤ x dir ∧ x dir ≤ a_hi} ⊆ U) :
    ∃ Φ : SmoothAmbientIsotopy4D U,
      (∀ t (x : Euc4),
        (R_tr ^ 2 < (∑ i : Fin 4, if i = dir then (0 : ℝ) else (x i - c i) ^ 2) ∨
          x dir < a_lo ∨ a_hi < x dir) → Φ.toAmbient.homeo t x = x) ∧
      (∀ (x : Euc4),
        (∑ i : Fin 4, if i = dir then (0 : ℝ) else (x i - c i) ^ 2) ≤ (R_tr / 4) ^ 2 →
        a_min ≤ x dir → x dir ≤ a_max → a_min ≤ x dir + d → x dir + d ≤ a_max →
        Φ.toAmbient.homeo 1 x = x + d • EuclideanSpace.single dir 1) ∧
      (∀ (x : Euc4),
        x dir + min 0 d ≤ (Φ.toAmbient.homeo 1 x) dir ∧
        (Φ.toAmbient.homeo 1 x) dir ≤ x dir + max 0 d ∧
        ∀ i : Fin 4, i ≠ dir → (Φ.toAmbient.homeo 1 x) i = x i) := by
  let c₀ : Euc4 := WithLp.toLp 2 (fun i : Fin 4 => if i = dir then 0 else c i)
  let U₀ : Set Euc4 := (fun y => y + c₀) ⁻¹' U
  let H₀ : Euc4 → ℝ := fun y =>
    let r2 := ∑ i : Fin 4, if i = dir then (0 : ℝ) else (y i) ^ 2
    d * (1 - Real.smoothTransition ((r2 - (R_tr / 4) ^ 2) / ((R_tr / 2) ^ 2 - (R_tr / 4) ^ 2)))
  have hden : 0 < (R_tr / 2) ^ 2 - (R_tr / 4) ^ 2 := by nlinarith
  have hH₀_cd : ContDiff ℝ ∞ H₀ := by
    have hr2 : ContDiff ℝ ∞ (fun y : Euc4 => ∑ i : Fin 4, if i = dir then (0 : ℝ) else (y i) ^ 2) :=
      ContDiff.sum fun i _ => by split_ifs; exact contDiff_const; exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow 2
    exact contDiff_const.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp ((hr2.sub contDiff_const).div_const _)))
  have hH₀_indep : ∀ (y : Euc4) (s : ℝ), H₀ (y + s • EuclideanSpace.single dir 1) = H₀ y := fun y s => by
    have heq : (∑ i : Fin 4, if i = dir then (0 : ℝ) else ((y + s • EuclideanSpace.single dir 1 : Euc4) i) ^ 2) =
        ∑ i : Fin 4, if i = dir then (0 : ℝ) else (y i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      split_ifs with hi
      · rfl
      · simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, hi]
    dsimp only [H₀]
    rw [heq]
  have hH₀_supp : ∀ y : Euc4, R_tr ^ 2 ≤ (∑ i : Fin 4, if i = dir then (0 : ℝ) else (y i) ^ 2) → H₀ y = 0 := fun y hy => by
    dsimp only [H₀]
    have hge1 : 1 ≤ ((∑ i : Fin 4, if i = dir then (0 : ℝ) else (y i) ^ 2) - (R_tr / 4) ^ 2) /
        ((R_tr / 2) ^ 2 - (R_tr / 4) ^ 2) := (one_le_div hden).mpr (by nlinarith)
    rw [Real.smoothTransition.one_of_one_le hge1, sub_self, mul_zero]
  have hBox₀ : {y : Euc4 | (∑ i : Fin 4, if i = dir then (0 : ℝ) else (y i) ^ 2) ≤ R_tr ^ 2 ∧
      a_lo ≤ y dir ∧ y dir ≤ a_hi} ⊆ U₀ := fun y hy => by
    apply hBox
    refine ⟨?_, by simp [c₀, PiLp.add_apply]; exact hy.2.1, by simp [c₀, PiLp.add_apply]; exact hy.2.2⟩
    have heq : (∑ i : Fin 4, if i = dir then (0 : ℝ) else ((y + c₀) i - c i) ^ 2) =
        ∑ i : Fin 4, if i = dir then (0 : ℝ) else (y i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by split_ifs with hi; rfl; simp [c₀, hi, PiLp.add_apply]
    rw [heq]; exact hy.1
  obtain ⟨Φ₀, hΦ₀_push, hΦ₀_fix, hΦ₀_other, hΦ₀_bd⟩ := smoothCoordPush4D dir a_lo a_min a_max a_hi hlo hmid hhi R_tr hR
    hBox₀ H₀ hH₀_cd hH₀_indep hH₀_supp
  let Φ : SmoothAmbientIsotopy4D U := Φ₀.translate c₀ (by rintro _ ⟨y, hy, rfl⟩; exact hy)
  have hsub_tr : ∀ x : Euc4, (∑ i : Fin 4, if i = dir then (0 : ℝ) else ((x - c₀) i) ^ 2) =
      ∑ i : Fin 4, if i = dir then (0 : ℝ) else (x i - c i) ^ 2 := fun x =>
    Finset.sum_congr rfl fun i _ => by split_ifs with hi; rfl; simp [c₀, hi, PiLp.sub_apply]
  have hsub_dir : ∀ x : Euc4, (x - c₀) dir = x dir := fun x => by simp [c₀, PiLp.sub_apply]
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro t x hx
    change Φ₀.toAmbient.homeo t (x - c₀) + c₀ = x
    rw [hΦ₀_fix t (x - c₀) (by rw [hsub_tr, hsub_dir]; exact hx), sub_add_cancel]
  · intro x htr hx1 hx2 hxd1 hxd2
    have hH : H₀ (x - c₀) = d := by
      dsimp only [H₀]; rw [hsub_tr]
      have hle0 : ((∑ i : Fin 4, if i = dir then (0 : ℝ) else (x i - c i) ^ 2) - (R_tr / 4) ^ 2) /
          ((R_tr / 2) ^ 2 - (R_tr / 4) ^ 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
      rw [Real.smoothTransition.zero_of_nonpos hle0, sub_zero, mul_one]
    have h1 := hΦ₀_push (x - c₀) (fun s hs => by
      rw [hsub_dir, hH]; constructor <;> nlinarith [hs.1, hs.2])
    change Φ₀.toAmbient.homeo 1 (x - c₀) + c₀ = x + d • EuclideanSpace.single dir 1
    rw [h1, hH]; abel
  · intro x
    have hH_bd : min 0 d ≤ H₀ (x - c₀) ∧ H₀ (x - c₀) ≤ max 0 d := by
      dsimp only [H₀]
      have h0 := Real.smoothTransition.nonneg (((∑ i : Fin 4, if i = dir then (0 : ℝ) else ((x - c₀) i) ^ 2) - (R_tr / 4) ^ 2) /
        ((R_tr / 2) ^ 2 - (R_tr / 4) ^ 2))
      have h1 := Real.smoothTransition.le_one (((∑ i : Fin 4, if i = dir then (0 : ℝ) else ((x - c₀) i) ^ 2) - (R_tr / 4) ^ 2) /
        ((R_tr / 2) ^ 2 - (R_tr / 4) ^ 2))
      by_cases hd0 : 0 ≤ d
      · rw [min_eq_left hd0, max_eq_right hd0]; constructor <;> nlinarith
      · push Not at hd0; rw [min_eq_right hd0.le, max_eq_left hd0.le]; constructor <;> nlinarith
    have hbd := hΦ₀_bd (x - c₀)
    have hdir_eq : (Φ.toAmbient.homeo 1 x) dir = (Φ₀.toAmbient.homeo 1 (x - c₀)) dir := by
      change (Φ₀.toAmbient.homeo 1 (x - c₀) + c₀) dir = _; simp [c₀, PiLp.add_apply]
    refine ⟨?_, ?_, fun i hi => ?_⟩
    · rw [hdir_eq]; have := hbd.1; rw [hsub_dir] at this
      have hmin : min 0 d ≤ min 0 (H₀ (x - c₀)) := le_min (min_le_left 0 d) hH_bd.1
      linarith
    · rw [hdir_eq]; have := hbd.2; rw [hsub_dir] at this
      have hmax : max 0 (H₀ (x - c₀)) ≤ max 0 d := max_le (le_max_left 0 d) hH_bd.2
      linarith
    · change (Φ₀.toAmbient.homeo 1 (x - c₀) + c₀) i = x i
      rw [PiLp.add_apply, hΦ₀_other (x - c₀) i hi, PiLp.sub_apply, sub_add_cancel]


#print axioms exists_smoothBoxPush4D_verified
#print axioms exists_smoothSlabPush4D_verified

end CoordinatePush
end Poincare4DModern.Outer
