import Poincare4DModern.Outer.BKKPR20_Step2_FramedNeckSlidePart2_4D

/-!
# BKKPR Ch. 20 Step 2C (Part 3) — Neck Slide Pushes, Exact Belt Geometry, & Upper-Half Locality
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold InnerProductSpace
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

section Part3NeckSlideGeometry

/-- Helper: simple 1-coordinate smooth push of `c` to `c + d • e_dir` supported inside a compact box
`{(∑_{i≠dir} (x i - c i)²) ≤ R_tr², a_lo ≤ x dir ≤ a_hi}` inside `U`! -/
lemma exists_smoothBoxPush4D {U : Set Euc4} (c : Euc4) (dir : Fin 4)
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
    d * (1 - bumpSmooth ((r2 - (R_tr / 4) ^ 2) / ((R_tr / 2) ^ 2 - (R_tr / 4) ^ 2)))
  have hden : 0 < (R_tr / 2) ^ 2 - (R_tr / 4) ^ 2 := by nlinarith
  have hH₀_cd : ContDiff ℝ ∞ H₀ := by
    have hr2 : ContDiff ℝ ∞ (fun y : Euc4 => ∑ i : Fin 4, if i = dir then (0 : ℝ) else (y i) ^ 2) :=
      contDiff_finset_sum fun i _ => by split_ifs; exact contDiff_const; exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow 2
    exact contDiff_const.mul (contDiff_const.sub (contDiff_bumpSmooth.comp ((hr2.sub contDiff_const).div_const _)))
  have hH₀_indep : ∀ (y : Euc4) (s : ℝ), H₀ (y + s • EuclideanSpace.single dir 1) = H₀ y := fun y s => by
    dsimp only [H₀]; congr 3
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rfl
    · simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, Pi.single_apply, hi]
  have hH₀_supp : ∀ y : Euc4, R_tr ^ 2 ≤ (∑ i : Fin 4, if i = dir then (0 : ℝ) else (y i) ^ 2) → H₀ y = 0 := fun y hy => by
    dsimp only [H₀]
    have hge1 : 1 ≤ ((∑ i : Fin 4, if i = dir then (0 : ℝ) else (y i) ^ 2) - (R_tr / 4) ^ 2) /
        ((R_tr / 2) ^ 2 - (R_tr / 4) ^ 2) := (one_le_div hden).mpr (by nlinarith)
    rw [bumpSmooth_eq_one hge1, sub_self, mul_zero]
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
      rw [bumpSmooth_eq_zero hle0, sub_zero, mul_one]
    have h1 := hΦ₀_push (x - c₀) (fun s hs => by
      rw [hsub_dir, hxdir, hH]
      constructor <;> nlinarith [hs.1, hs.2, hc_lo, hc_hi, hd_lo, hd_hi])
    change Φ₀.toAmbient.homeo 1 (x - c₀) + c₀ = x + d • EuclideanSpace.single dir 1
    rw [h1, hH]; abel
  · intro x hxdir
    have hH_bd : min 0 d ≤ H₀ (x - c₀) ∧ H₀ (x - c₀) ≤ max 0 d := by
      dsimp only [H₀]
      have h0 := bumpSmooth_nonneg (((∑ i : Fin 4, if i = dir then (0 : ℝ) else ((x - c₀) i) ^ 2) - (R_tr / 4) ^ 2) /
        ((R_tr / 2) ^ 2 - (R_tr / 4) ^ 2))
      have h1 := bumpSmooth_le_one (((∑ i : Fin 4, if i = dir then (0 : ℝ) else ((x - c₀) i) ^ 2) - (R_tr / 4) ^ 2) /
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
    · simp only [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, Pi.single_apply, ↓reduceIte, smul_eq_mul, mul_one, hxdir]
      by_cases hd0 : 0 ≤ d
      · rw [min_eq_left (by linarith)]; rw [min_eq_left hd0] at hH_bd; linarith
      · push Not at hd0; rw [min_eq_right (by linarith)]; rw [min_eq_right hd0.le] at hH_bd; linarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, Pi.single_apply, ↓reduceIte, smul_eq_mul, mul_one, hxdir]
      by_cases hd0 : 0 ≤ d
      · rw [max_eq_right (by linarith)]; rw [max_eq_right hd0] at hH_bd; linarith
      · push Not at hd0; rw [max_eq_left (by linarith)]; rw [max_eq_left hd0.le] at hH_bd; linarith

/-- Helper: 1-coordinate smooth slab push translating EVERY `x` with transverse distance `≤ R_tr / 4`
and `x dir, x dir + d ∈ [a_min, a_max]` by `d • e_dir`, while giving global coordinate bounds for ALL `x`! -/
lemma exists_smoothSlabPush4D {U : Set Euc4} (c : Euc4) (dir : Fin 4)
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
    d * (1 - bumpSmooth ((r2 - (R_tr / 4) ^ 2) / ((R_tr / 2) ^ 2 - (R_tr / 4) ^ 2)))
  have hden : 0 < (R_tr / 2) ^ 2 - (R_tr / 4) ^ 2 := by nlinarith
  have hH₀_cd : ContDiff ℝ ∞ H₀ := by
    have hr2 : ContDiff ℝ ∞ (fun y : Euc4 => ∑ i : Fin 4, if i = dir then (0 : ℝ) else (y i) ^ 2) :=
      contDiff_finset_sum fun i _ => by split_ifs; exact contDiff_const; exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow 2
    exact contDiff_const.mul (contDiff_const.sub (contDiff_bumpSmooth.comp ((hr2.sub contDiff_const).div_const _)))
  have hH₀_indep : ∀ (y : Euc4) (s : ℝ), H₀ (y + s • EuclideanSpace.single dir 1) = H₀ y := fun y s => by
    dsimp only [H₀]; congr 3
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi; rfl; simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, Pi.single_apply, hi]
  have hH₀_supp : ∀ y : Euc4, R_tr ^ 2 ≤ (∑ i : Fin 4, if i = dir then (0 : ℝ) else (y i) ^ 2) → H₀ y = 0 := fun y hy => by
    dsimp only [H₀]
    have hge1 : 1 ≤ ((∑ i : Fin 4, if i = dir then (0 : ℝ) else (y i) ^ 2) - (R_tr / 4) ^ 2) /
        ((R_tr / 2) ^ 2 - (R_tr / 4) ^ 2) := (one_le_div hden).mpr (by nlinarith)
    rw [bumpSmooth_eq_one hge1, sub_self, mul_zero]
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
      rw [bumpSmooth_eq_zero hle0, sub_zero, mul_one]
    have h1 := hΦ₀_push (x - c₀) (fun s hs => by
      rw [hsub_dir, hH]; constructor <;> nlinarith [hs.1, hs.2])
    change Φ₀.toAmbient.homeo 1 (x - c₀) + c₀ = x + d • EuclideanSpace.single dir 1
    rw [h1, hH]; abel
  · intro x
    have hH_bd : min 0 d ≤ H₀ (x - c₀) ∧ H₀ (x - c₀) ≤ max 0 d := by
      dsimp only [H₀]
      have h0 := bumpSmooth_nonneg (((∑ i : Fin 4, if i = dir then (0 : ℝ) else ((x - c₀) i) ^ 2) - (R_tr / 4) ^ 2) /
        ((R_tr / 2) ^ 2 - (R_tr / 4) ^ 2))
      have h1 := bumpSmooth_le_one (((∑ i : Fin 4, if i = dir then (0 : ℝ) else ((x - c₀) i) ^ 2) - (R_tr / 4) ^ 2) /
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

set_option maxHeartbeats 1200000 in
/-- **Theorem A (`exists_push_to_north_ray_4d`)**:
Pushes `att_a.core` along a smooth guiding arc inside `U \ (Z_extra ∪ Set.range att_b.core)` onto the
north-pole radial ray `t ↦ att_b.framing (northPoleS2, (t, 0))` at its **exact first hit `t_min ∈ (0, r_q]`**,
keeping `Ψ_1(att_a.core)` disjoint from `att_b.framing (S² × closedBall 0 r_clear)` for some `r_clear ∈ (0, t_min)`! -/
theorem exists_push_to_north_ray_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (att_a att_b : AnnularCInfFramedSphere M ∅)
    (ha_inj : Function.Injective att_a.framing) (ha_reg : att_a.IsRegular)
    (hb_inj : Function.Injective att_b.framing)
    (hdisj_ab : Disjoint (Set.range att_a.core) (Set.range att_b.core))
    {U Z_extra : Set M} (hU_open : IsOpen U) (hU_path : IsPathConnected U)
    (hZ_cl : IsClosed Z_extra) (hZ_tr : IsSmooth2DTrace Z_extra)
    (ha_U : Set.range att_a.core ⊆ U)
    {F_bad_a : Set SphereS2} (hF_fin : F_bad_a.Finite)
    (hF_cov : ∀ θ : SphereS2, att_a.core θ ∈ Z_extra → θ ∈ F_bad_a)
    {r_q : ℝ} (hrq_pos : 0 < r_q) (hrq_le : r_q ≤ 1 / 2)
    (hq_good : let q₀ := att_b.framing (northPoleS2, ⟨WithLp.toLp 2 ![r_q, 0], by
        rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [abs_of_pos hrq_pos]; linarith⟩)
      q₀ ∈ U ∧ q₀ ∉ Z_extra ∧ q₀ ∉ Set.range att_a.core ∧ q₀ ∉ Set.range att_b.core) :
    ∃ (Ψ_1 : ManifoldSmoothIsotopy4D M) (K_1 : Set M) (t_min r_clear : ℝ),
      IsCompact K_1 ∧ K_1 ⊆ U ∧
      Disjoint K_1 Z_extra ∧ Disjoint K_1 (Set.range att_b.core) ∧
      (∀ t p, p ∉ K_1 → Ψ_1.toGlobal.homeo t p = p) ∧
      0 < r_clear ∧ r_clear < t_min ∧ t_min ≤ r_q ∧
      (att_b.framing (northPoleS2, ⟨WithLp.toLp 2 ![t_min, 0], by
        rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [abs_of_pos (by linarith : 0 < t_min)]; linarith⟩) ∈
          Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core) ∧
      (∀ (t : ℝ) (ht0 : 0 ≤ t) (ht_lt : t < t_min),
        att_b.framing (northPoleS2, ⟨WithLp.toLp 2 ![t, 0], by
          rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
          simp [abs_of_nonneg ht0]; linarith⟩) ∉
            Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core) ∧
      Disjoint (Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core)
        (att_b.framing '' (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ r_clear})) := by
  let q₀ : M := att_b.framing (northPoleS2, ⟨WithLp.toLp 2 ![r_q, 0], by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [abs_of_pos hrq_pos]; linarith⟩)
  obtain ⟨hq_U, hq_Z, hq_a, hq_b⟩ := hq_good
  -- Step 1: Pick `θ_a ∈ SphereS2 \ F_bad_a` so `p₀ := att_a.core θ_a ∈ U \ (Z_extra ∪ range att_b.core ∪ {q₀})`!
  obtain ⟨θ_a, hθa_notF⟩ := exists_sphereS2_not_mem_finite hF_fin
  let p₀ : M := att_a.core θ_a
  have hp₀_U : p₀ ∈ U := ha_U ⟨θ_a, rfl⟩
  have hp₀_Z : p₀ ∉ Z_extra := fun h => hθa_notF (hF_cov θ_a h)
  have hp₀_b : p₀ ∉ Set.range att_b.core := Set.disjoint_left.mp hdisj_ab ⟨θ_a, rfl⟩
  have hp₀_q : p₀ ≠ q₀ := fun h => hq_a ⟨θ_a, h⟩
  -- Step 2: Chart `e_a := chartAt Euc4 p₀` and ball `Metric.closedBall c_a r_a` avoiding `Z_extra ∪ range att_b.core ∪ {q₀}`!
  let e_a := chartAt Euc4 p₀
  have hea_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) p₀
  let c_a : Euc4 := e_a p₀
  have hca_tgt : c_a ∈ e_a.target := e_a.map_source (mem_chart_source Euc4 p₀)
  have hBad_cl : IsClosed (Z_extra ∪ Set.range att_b.core ∪ {q₀}) :=
    (hZ_cl.union (isCompact_range att_b.core.continuous).isClosed).union isClosed_singleton
  have hp₀_good : p₀ ∈ U \ (Z_extra ∪ Set.range att_b.core ∪ {q₀}) :=
    ⟨hp₀_U, fun h => by rcases h with (h | h) | h; exact hp₀_Z h; exact hp₀_b h; exact hp₀_q h⟩
  let W_a : Set Euc4 := e_a.target ∩ e_a.symm ⁻¹' (U \ (Z_extra ∪ Set.range att_b.core ∪ {q₀}))
  have hWa_open : IsOpen W_a :=
    e_a.continuousOn_symm.isOpen_inter_preimage e_a.open_target (hU_open.sdiff hBad_cl)
  have hca_Wa : c_a ∈ W_a := ⟨hca_tgt, by change e_a.symm (e_a p₀) ∈ _; rwa [e_a.left_inv (mem_chart_source Euc4 p₀)]⟩
  obtain ⟨r_a', hra'_pos, hra'_sub⟩ := Metric.isOpen_iff.mp hWa_open c_a hca_Wa
  let r_a : ℝ := r_a' / 2
  have hra_pos : 0 < r_a := by positivity
  have hra_sub : Metric.closedBall c_a r_a ⊆ W_a := fun x hx =>
    hra'_sub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by dsimp only [r_a]; linarith)))
  -- Step 3: Straighten `att_a.core` at `p₀` inside `Metric.closedBall c_a r_a`!
  let f_a : Euc 2 → Euc4 := fun u => e_a (annularLocalCoreMap4D att_a θ_a (sphereLocalCoord4D θ_a + u))
  have hfa_0 : f_a 0 = c_a := by
    change e_a (att_a.extMap (sphereLocalParam4D θ_a (sphereLocalCoord4D θ_a + 0), 0)) = e_a p₀
    rw [add_zero, sphereLocalParam4D_coord, att_a.extMap_eq]; rfl
  have hfa_cd0 : ContDiffAt ℝ ∞ f_a 0 := by
    have h1 : ContDiffAt ℝ ∞ (e_a ∘ annularLocalFramedMap4D att_a θ_a) (euc2ProdToEuc4 (sphereLocalCoord4D θ_a, 0)) :=
      contDiffAt_chart_annularLocalFramedMap4D att_a θ_a
    have h2 : ContDiff ℝ ∞ (fun u : Euc 2 => euc2ProdToEuc4 (sphereLocalCoord4D θ_a + u, 0)) :=
      euc4ProdCLEStep2.symm.contDiff.comp ((contDiff_const.add contDiff_id).prodMk contDiff_const)
    have heq : f_a = (e_a ∘ annularLocalFramedMap4D att_a θ_a) ∘ (fun u => euc2ProdToEuc4 (sphereLocalCoord4D θ_a + u, 0)) := by
      ext u; change e_a (att_a.extMap (sphereLocalParam4D θ_a (sphereLocalCoord4D θ_a + u), 0)) = _
      simp [annularLocalFramedMap4D, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [heq]; exact (by simpa using h1).comp 0 h2.contDiffAt
  obtain ⟨r_fa, hrfa_pos, hfa_cd⟩ := by
    have h1 := hfa_cd0.contDiffOn (m := ∞) (by simp)
    rcases h1 with ⟨U_f, hUf_nhds, hUf_cd⟩
    obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp hUf_nhds
    exact ⟨r, hr, hUf_cd.mono hrsub⟩
  have hfa_inj : Function.Injective (fderiv ℝ f_a 0) := by
    let emb2 : Euc 2 →L[ℝ] Euc4 :=
      euc4ProdCLEStep2.symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
    have hemb2_inj : Function.Injective emb2 := fun a b hEq => by
      have h1 := congrArg Prod.fst (euc4ProdCLEStep2.symm.injective hEq)
      exact h1
    have hfd_eq : fderiv ℝ f_a 0 =
        (fderiv ℝ (e_a ∘ annularLocalFramedMap4D att_a θ_a) (euc2ProdToEuc4 (sphereLocalCoord4D θ_a, 0))).comp emb2 := by
      let g : Euc 2 → Euc4 := fun u => euc2ProdToEuc4 (sphereLocalCoord4D θ_a + u, 0)
      have hg_fd : HasFDerivAt g emb2 0 := by
        have hsum : g = fun u => euc2ProdToEuc4 (sphereLocalCoord4D θ_a, 0) + emb2 u := by
          ext u; dsimp only [g, emb2]
          rw [← map_add]; congr 1; ext <;> simp
        rw [hsum]; exact (hasFDerivAt_const _ 0).add emb2.hasFDerivAt |>.congr_fderiv (by simp)
      have hf_eq : f_a = (e_a ∘ annularLocalFramedMap4D att_a θ_a) ∘ g := by
        ext u; change e_a (att_a.extMap (sphereLocalParam4D θ_a (sphereLocalCoord4D θ_a + u), 0)) = _
        simp [annularLocalFramedMap4D, g, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hf_eq]
      have hg0 : g 0 = euc2ProdToEuc4 (sphereLocalCoord4D θ_a, 0) := by simp [g]
      have hcomp := fderiv_comp 0
        (by rw [hg0]; exact (contDiffAt_chart_annularLocalFramedMap4D att_a θ_a).differentiableAt (by simp))
        hg_fd.differentiableAt
      rw [hg0, hg_fd.fderiv] at hcomp; exact hcomp
    rw [hfd_eq]; exact (ha_reg θ_a).1.comp hemb2_inj
  obtain ⟨Φ_1a, r₀, h_a, hr₀_pos, hr₀_lt, h1a_out, hha_cd, hha0, hha_in, hha_bij, h1a_flat⟩ :=
    exists_local_surface_straighten_4d (U := e_a.target) c_a hra_pos
      (fun x hx => (hra_sub hx).1) hrfa_pos f_a hfa_cd hfa_0 hfa_inj
  let Ψ_1a : ManifoldSmoothIsotopy4D M := Φ_1a.liftToManifold e_a hea_max Subset.rfl
  -- Step 4: Find `r₀' ∈ (0, r₀/2]` so `p₁ := e_a.symm (c_a + (0, 0, r₀'/2, 0))` avoids `A_1 := Ψ_1a(att_a.core)`!
  have h1a_fix_out : ∀ t p, p ∉ e_a.symm '' Metric.closedBall c_a r_a → Ψ_1a.toGlobal.homeo t p = p := fun t p hp => by
    by_cases hps : p ∈ e_a.source
    · change (DiffTop.extendIsotopyOfChart e_a Subset.rfl Φ_1a.toAmbient).homeo t p = p
      rw [DiffTop.extendIsotopyOfChart_apply_source e_a Subset.rfl Φ_1a.toAmbient t hps]
      have hgt : r_a < ‖e_a p - c_a‖ := by
        by_contra hle; push Not at hle
        exact hp ⟨e_a p, Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]), e_a.left_inv hps⟩
      rw [h1a_out t (e_a p) hgt, e_a.left_inv hps]
    · exact DiffTop.extendIsotopyOfChart_apply_outside e_a Subset.rfl Φ_1a.toAmbient t
        fun ⟨x, hxt, hxp⟩ => hps (hxp ▸ e_a.map_target hxt)
  -- Local surjectivity of `u ↦ sphereLocalParam4D θ_a (sphereLocalCoord4D θ_a + h_a u)` near `0`:
  have hha_inv : ∃ δ_far > 0, ∀ θ : SphereS2, dist θ θ_a < δ_far →
      ∃ u ∈ Metric.closedBall (0 : Euc 2) r₀,
        sphereLocalParam4D θ_a (sphereLocalCoord4D θ_a + h_a u) = θ.1 ∧
        annularLocalCoreMap4D att_a θ_a (sphereLocalCoord4D θ_a + h_a u) ∈ e_a.source := by
    have hha_at0 : ContDiffAt ℝ ∞ h_a 0 := hha_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
    let Lh : Euc 2 ≃L[ℝ] Euc 2 :=
      (LinearEquiv.ofBijective (fderiv ℝ h_a 0).toLinearMap (hha_bij 0 (Metric.mem_closedBall_self hr₀_pos.le))).toContinuousLinearEquiv
    have hfd_h : HasFDerivAt h_a (Lh : Euc 2 →L[ℝ] Euc 2) 0 := by
      have hEq : (Lh : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ h_a 0 := ContinuousLinearMap.ext fun _ => rfl
      rw [hEq]; exact (hha_at0.differentiableAt (by simp)).hasFDerivAt
    let ph := hha_at0.toOpenPartialHomeomorph h_a hfd_h (by simp)
    have h0_src : (0 : Euc 2) ∈ ph.source := hha_at0.mem_toOpenPartialHomeomorph_source hfd_h (by simp)
    have h0_tgt : (0 : Euc 2) ∈ ph.target := by
      have : ph 0 = 0 := hha0
      rw [← this]; exact ph.map_source h0_src
    let V_u : Set (Euc 2) := Metric.ball 0 r₀ ∩
      (fun u => annularLocalCoreMap4D att_a θ_a (sphereLocalCoord4D θ_a + h_a u)) ⁻¹' e_a.source
    have hVu_open : IsOpen V_u := by
      have hcont : ContinuousOn (fun u => annularLocalCoreMap4D att_a θ_a (sphereLocalCoord4D θ_a + h_a u))
          (Metric.ball 0 (2 * r₀)) := by
        have h1 : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (annularLocalCoreMap4D att_a θ_a) := by
          unfold annularLocalCoreMap4D
          exact att_a.contMDiffOn_extMap.comp_contMDiff
            ((contDiff_sphereLocalParam4D_ann θ_a).prodMk contDiff_const).contMDiff fun u =>
              mem_annularSphereDomain_of_sphere ⟨sphereLocalParam4D θ_a u, sphereLocalParam4D_mem_sphere θ_a u⟩ 0
        exact h1.continuous.comp_continuousOn (continuousOn_const.add hha_cd.continuousOn)
      exact (hcont.mono (Metric.ball_subset_ball (by linarith))).isOpen_inter_preimage Metric.isOpen_ball e_a.open_source
    have h0_Vu : (0 : Euc 2) ∈ V_u := ⟨Metric.mem_ball_self hr₀_pos, by
      change att_a.extMap (sphereLocalParam4D θ_a (sphereLocalCoord4D θ_a + h_a 0), 0) ∈ e_a.source
      rw [hha0, add_zero, sphereLocalParam4D_coord, att_a.extMap_eq]; exact mem_chart_source Euc4 p₀⟩
    let W_v : Set (Euc 2) := ph.target ∩ ph.symm ⁻¹' V_u
    have hWv_open : IsOpen W_v := ph.continuousOn_symm.isOpen_inter_preimage ph.open_target hVu_open
    have h0_Wv : (0 : Euc 2) ∈ W_v := ⟨h0_tgt, by
      change ph.symm 0 ∈ V_u; have : ph 0 = 0 := hha0; rw [← this, ph.left_inv h0_src]; exact h0_Vu⟩
    let H_θ : Set SphereS2 := {θ : SphereS2 | (if 0 ≤ θ_a.1 2 then -1 / 2 < θ.1 2 else θ.1 2 < 1 / 2) ∧
      sphereLocalInv4D θ_a θ.1 - sphereLocalCoord4D θ_a ∈ W_v}
    have hHθ_open : IsOpen H_θ := by
      have h1 : IsOpen {θ : SphereS2 | if 0 ≤ θ_a.1 2 then -1 / 2 < θ.1 2 else θ.1 2 < 1 / 2} := by
        split_ifs
        · exact isOpen_Ioi.preimage ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)
        · exact isOpen_Iio.preimage ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)
      have hcont : ContinuousOn (fun θ : SphereS2 => sphereLocalInv4D θ_a θ.1 - sphereLocalCoord4D θ_a)
          {θ : SphereS2 | if 0 ≤ θ_a.1 2 then -1 / 2 < θ.1 2 else θ.1 2 < 1 / 2} := fun θ hθ =>
        (((contDiffAt_sphereLocalInv4D_of_mem (θ := θ_a) (x := θ.1) hθ).continuousAt.comp
          continuous_subtype_val.continuousAt).sub continuousAt_const).continuousWithinAt
      exact hcont.isOpen_inter_preimage h1 hWv_open
    have hθa_H : θ_a ∈ H_θ := ⟨by split_ifs <;> linarith, by rw [sphereLocalInv4D_self, sub_self]; exact h0_Wv⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hHθ_open θ_a hθa_H
    refine ⟨δ, hδ_pos, fun θ hθ => ?_⟩
    have hH := hδ_sub hθ
    let v := sphereLocalInv4D θ_a θ.1 - sphereLocalCoord4D θ_a
    let u := ph.symm v
    have hu_Vu : u ∈ V_u := hH.2.2
    have hhu : h_a u = v := ph.right_inv hH.2.1
    refine ⟨u, Metric.ball_subset_closedBall hu_Vu.1, ?_, hu_Vu.2⟩
    rw [hhu, add_sub_cancel]
    exact sphereLocalParam4D_sphereLocalInv4D θ_a θ.2 hH.1
  obtain ⟨δ_far, hδfar_pos, hδfar_spec⟩ := hha_inv
  let K_far : Set SphereS2 := {θ : SphereS2 | δ_far ≤ dist θ θ_a}
  have hKfar_cpt : IsCompact K_far :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact
  let A_1 : Set M := Ψ_1a.toGlobal.homeo 1 '' Set.range att_a.core
  have hp₀_eq_Ψ : Ψ_1a.toGlobal.homeo 1 p₀ = p₀ := by
    have h1 := h1a_flat 0 (Metric.mem_closedBall_self hr₀_pos.le)
    rw [hha0, hfa_0] at h1
    have h0 : c_a + WithLp.toLp 2 ![(0 : ℝ), 0, 0, 0] = c_a := by ext i; fin_cases i <;> simp
    rw [h0] at h1
    change (DiffTop.extendIsotopyOfChart e_a Subset.rfl Φ_1a.toAmbient).homeo 1 p₀ = p₀
    rw [DiffTop.extendIsotopyOfChart_apply_source e_a Subset.rfl Φ_1a.toAmbient 1 (mem_chart_source Euc4 p₀)]
    change e_a.symm (Φ_1a.toAmbient.homeo 1 c_a) = p₀
    rw [h1]; exact e_a.left_inv (mem_chart_source Euc4 p₀)
  have hKfar_not_p₀ : p₀ ∉ (Ψ_1a.toGlobal.homeo 1 ∘ att_a.core) '' K_far := by
    rintro ⟨θ, hθ, hEq⟩
    have hθ_eq : θ = θ_a := by
      have h1 : att_a.core θ = att_a.core θ_a := (Ψ_1a.toGlobal.homeo 1).injective (hEq.trans hp₀_eq_Ψ.symm)
      exact congrArg Prod.fst (ha_inj h1)
    rw [hθ_eq, dist_self] at hθ; linarith
  have hKfar_img_cl : IsClosed ((Ψ_1a.toGlobal.homeo 1 ∘ att_a.core) '' K_far) :=
    (hKfar_cpt.image ((Ψ_1a.toGlobal.homeo 1).continuous.comp att_a.core.continuous)).isClosed
  obtain ⟨r_far, hrfar_pos, hrfar_sub⟩ := Metric.isOpen_iff.mp
    (e_a.continuousOn_symm.isOpen_inter_preimage e_a.open_target hKfar_img_cl.isOpen_compl) c_a
    ⟨hca_tgt, by change e_a.symm (e_a p₀) ∉ _; rwa [e_a.left_inv (mem_chart_source Euc4 p₀)]⟩
  let r₀' : ℝ := min (r₀ / 2) (r_far / 2)
  have hr₀'_pos : 0 < r₀' := lt_min (by positivity) (by positivity)
  have hr₀'_le_ra : r₀' ≤ r_a := by
    have : r₀' ≤ r₀ / 2 := min_le_left _ _; linarith
  let p₁ : M := e_a.symm (c_a + WithLp.toLp 2 ![0, 0, r₀' / 2, 0])
  have hp₁_ball : c_a + WithLp.toLp 2 ![0, 0, r₀' / 2, 0] ∈ Metric.closedBall c_a r_a := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    have hnorm : ‖(WithLp.toLp 2 ![0, 0, r₀' / 2, 0] : Euc4)‖ = r₀' / 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]; simp [abs_of_pos hr₀'_pos]
    rw [hnorm]; linarith
  have hp₁_notA1 : p₁ ∉ A_1 := by
    rintro ⟨_, ⟨θ, rfl⟩, hEq⟩
    by_cases hfar : δ_far ≤ dist θ θ_a
    · have hmem := (hrfar_sub (Metric.mem_ball.mpr (by
        rw [dist_eq_norm, add_sub_cancel_left]
        have hnorm : ‖(WithLp.toLp 2 ![0, 0, r₀' / 2, 0] : Euc4)‖ = r₀' / 2 := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]; simp [abs_of_pos hr₀'_pos]
        rw [hnorm]; have : r₀' ≤ r_far / 2 := min_le_right _ _; linarith))).2
      exact hmem ⟨θ, hfar, hEq⟩
    · push Not at hfar
      obtain ⟨u, hu_cb, hparam, hsrc⟩ := hδfar_spec θ hfar
      have hcore_eq : att_a.core θ = annularLocalCoreMap4D att_a θ_a (sphereLocalCoord4D θ_a + h_a u) := by
        change att_a.framing (θ, 0) = att_a.extMap (sphereLocalParam4D θ_a (sphereLocalCoord4D θ_a + h_a u), 0)
        rw [hparam, att_a.extMap_eq]
      have hΨ_eq : Ψ_1a.toGlobal.homeo 1 (att_a.core θ) = e_a.symm (c_a + WithLp.toLp 2 ![u 0, u 1, 0, 0]) := by
        rw [hcore_eq]
        change (DiffTop.extendIsotopyOfChart e_a Subset.rfl Φ_1a.toAmbient).homeo 1 _ = _
        rw [DiffTop.extendIsotopyOfChart_apply_source e_a Subset.rfl Φ_1a.toAmbient 1 hsrc]
        change e_a.symm (Φ_1a.toAmbient.homeo 1 (f_a (h_a u))) = _
        rw [h1a_flat u hu_cb]
      rw [hΨ_eq] at hEq
      have hc_u_tgt : c_a + WithLp.toLp 2 ![u 0, u 1, 0, 0] ∈ e_a.target := by
        apply (hra_sub ?_).1
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        have hnu : ‖(WithLp.toLp 2 ![u 0, u 1, 0, 0] : Euc4)‖ = ‖u‖ := by
          have hsq : ‖(WithLp.toLp 2 ![u 0, u 1, 0, 0] : Euc4)‖ ^ 2 = ‖u‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
            simp [Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg (WithLp.toLp 2 ![u 0, u 1, 0, 0] : Euc4), norm_nonneg u]
        rw [hnu]; have : ‖u‖ ≤ r₀ := by simpa using hu_cb; linarith
      have hv_eq := e_a.symm.injOn hc_u_tgt (hra_sub hp₁_ball).1 hEq
      have h2 := congrArg (fun z : Euc4 => z 2) hv_eq
      simp [PiLp.add_apply] at h2; linarith
  -- Step 5: Build guiding-arc chart `C_arc` from `p₁` to `q₀` avoiding `Z := A_1 ∪ Z_extra ∪ Set.range att_b.core`!
  let Z : Set M := (A_1 ∪ Z_extra) ∪ Set.range att_b.core
  have hZ_closed : IsClosed Z :=
    (((isCompact_range att_a.core.continuous).image (Ψ_1a.toGlobal.homeo 1).continuous).isClosed.union hZ_cl).union
      (isCompact_range att_b.core.continuous).isClosed
  have hZ_trace : IsSmooth2DTrace Z :=
    ((isSmooth2DTrace_manifoldIsotopy_annularCore Ψ_1a att_a).union hZ_tr).union
      (att_b.isSmooth2DTrace_parallelPushoff 0)
  have hp₁_Wa := hra_sub hp₁_ball
  have hp₁_U : p₁ ∈ U := hp₁_Wa.2.1
  have hp₁_notZ : p₁ ∉ Z := fun h => by
    rcases h with (h | h) | h
    · exact hp₁_notA1 h
    · exact hp₁_Wa.2.2 (Or.inl (Or.inl h))
    · exact hp₁_Wa.2.2 (Or.inl (Or.inr h))
  have hq₀_notA1 : q₀ ∉ A_1 := by
    rintro ⟨x, hx, hEq⟩
    have hq_out : q₀ ∉ e_a.symm '' Metric.closedBall c_a r_a := fun ⟨y, hy, hyEq⟩ =>
      (hra_sub hy).2.2 (Or.inr hyEq)
    have hfix := h1a_fix_out 1 q₀ hq_out
    have hx_eq : x = q₀ := (Ψ_1a.toGlobal.homeo 1).injective (hEq.trans hfix.symm)
    exact hq_a (hx_eq ▸ hx)
  have hq₀_notZ : q₀ ∉ Z := fun h => by
    rcases h with (h | h) | h; exact hq₀_notA1 h; exact hq_Z h; exact hq_b h
  have hp₁_ne_q₀ : p₁ ≠ q₀ := fun h => hp₁_Wa.2.2 (Or.inr h)
  obtain ⟨α, hα_U⟩ := hU_path.joinedIn p₁ hp₁_U q₀ hq_U
  obtain ⟨C_arc, γ, hC_UZ, hγ0, hγ1, hC_arc⟩ :=
    exists_smoothChart4D_joining_points_avoiding_2d_trace_4d (K := (∅ : Set M))
      hU_open hZ_closed hZ_trace (Set.disjoint_empty _) hp₁_ne_q₀ hp₁_notZ hq₀_notZ α hα_U
  -- Step 6: Push `p₀ ↦ p₁` in `e_a` (inside `Metric.closedBall c_a r₀'`) and `p₁ ↦ q₀` in `C_arc.e`!
  obtain ⟨Φ_1ab, h1ab_out, h1ab_push, _⟩ :=
    exists_smoothBoxPush4D (U := e_a.target) c_a (2 : Fin 4)
      (c_a 2 - r₀' / 4) (c_a 2 - r₀' / 8) (c_a 2 + r₀' / 2) (c_a 2 + 3 * r₀' / 4)
      (by linarith) (by linarith) (by linarith) (r₀' / 4) (by positivity)
      (by linarith) (by linarith) (by linarith) (by linarith)
      (fun x hx => (hra_sub (by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hsq : ‖x - c_a‖ ^ 2 = (∑ i : Fin 4, if i = (2 : Fin 4) then (0 : ℝ) else (x i - c_a i) ^ 2) +
            (x 2 - c_a 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
          simp [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]; ring
        have h2 : (x 2 - c_a 2) ^ 2 ≤ (3 * r₀' / 4) ^ 2 := by nlinarith [hx.2.1, hx.2.2]
        nlinarith [norm_nonneg (x - c_a), hx.1, hr₀'_le_ra])).1)
  let Ψ_1ab : ManifoldSmoothIsotopy4D M := Φ_1ab.liftToManifold e_a hea_max Subset.rfl
  -- Find a small closed box `B_arc` around `[0, 1] × {0,0,0}` inside `W_C := C_arc.e.target ∩ C_arc.e.symm ⁻¹' (U \ Z)`!
  let W_C : Set Euc4 := C_arc.e.target ∩ C_arc.e.symm ⁻¹' (U \ Z)
  have hWC_open : IsOpen W_C :=
    C_arc.e.continuousOn_symm.isOpen_inter_preimage C_arc.e.open_target (hU_open.sdiff hZ_closed)
  let seg01 : Set Euc4 := (fun t : ℝ => WithLp.toLp 2 ![t, (0 : ℝ), 0, 0]) '' Set.Icc 0 1
  have hseg_cpt : IsCompact seg01 :=
    isCompact_Icc.image ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
      (continuous_pi fun i => by fin_cases i <;> [exact continuous_id; exact continuous_const; exact continuous_const; exact continuous_const]))
  have hseg_sub : seg01 ⊆ W_C := by
    rintro _ ⟨t, ht, rfl⟩
    have hb := (hC_arc t ht).1
    exact ⟨C_arc.closedBall_subset_target hb, hC_UZ ⟨_, hb, rfl⟩⟩
  have hδC_ex : ∃ δ_C > 0, ∀ x : Euc4,
      (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ δ_C ^ 2 ∧ -δ_C ≤ x 0 ∧ x 0 ≤ 1 + δ_C) → x ∈ W_C := by
    have hball_ex : ∀ x ∈ seg01, ∃ rx > 0, Metric.ball x rx ⊆ W_C := fun x hx => Metric.isOpen_iff.mp hWC_open x (hseg_sub hx)
    have hcov : seg01 ⊆ ⋃ x ∈ seg01, Metric.ball x (Classical.choose (hball_ex x ‹_›) / 2) := fun x hx =>
      mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (half_pos (Classical.choose_spec (hball_ex x hx)).1)⟩
    obtain ⟨S_fin, hS_sub, hS_cov⟩ := hseg_cpt.elim_finite_subcover_image
      (fun x _ => Metric.isOpen_ball) hcov
    let ρ : ℝ := if hne : S_fin.Nonempty then S_fin.inf' hne (fun x =>
      if hx : x ∈ seg01 then Classical.choose (hball_ex x hx) / 2 else 1) else 1
    have hρ_pos : 0 < ρ := by
      dsimp only [ρ]; split_ifs with hne
      · refine (Finset.lt_inf'_iff hne).mpr fun x hx => ?_
        rw [dite_eq_left (hS_sub hx)]; exact half_pos (Classical.choose_spec (hball_ex x (hS_sub hx))).1
      · exact one_pos
    refine ⟨ρ / 2, by positivity, fun x hx => ?_⟩
    let t₀ : ℝ := max 0 (min 1 (x 0))
    have ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    let y : Euc4 := WithLp.toLp 2 ![t₀, 0, 0, 0]
    have hy_seg : y ∈ seg01 := ⟨t₀, ht₀, rfl⟩
    rcases mem_iUnion₂.mp (hS_cov hy_seg) with ⟨z, hzS, hyz⟩
    have hz_seg : z ∈ seg01 := hS_sub hzS
    have hρ_le : ρ ≤ Classical.choose (hball_ex z hz_seg) / 2 := by
      dsimp only [ρ]; rw [dite_eq_left ⟨z, hzS⟩]
      exact (Finset.inf'_le _ hzS).trans_eq (dite_eq_left hz_seg)
    have hxy : dist x y < ρ := by
      rw [dist_eq_norm]
      have h0 : |x 0 - t₀| ≤ ρ / 2 := by
        dsimp only [t₀]
        by_cases h1 : x 0 < 0
        · rw [min_eq_right (by linarith), max_eq_left h1.le, sub_zero, abs_of_neg h1]; linarith [hx.2.1]
        · push Not at h1
          by_cases h2 : 1 < x 0
          · rw [min_eq_left h2.le, max_eq_right zero_le_one, abs_of_pos (by linarith)]; linarith [hx.2.2]
          · push Not at h2
            rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero]; positivity
      have hsq : ‖x - y‖ ^ 2 = (x 0 - t₀) ^ 2 + (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp [y, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; ring
      have h0sq : (x 0 - t₀) ^ 2 ≤ (ρ / 2) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 0 - t₀)]
      nlinarith [norm_nonneg (x - y), hx.1]
    exact (Classical.choose_spec (hball_ex z hz_seg)).2
      (Metric.mem_ball.mpr (lt_of_le_of_lt (dist_triangle x y z) (by linarith [Metric.mem_ball.mp hyz])))
  obtain ⟨δ_C, hδC_pos, hδC_sub⟩ := hδC_ex
  let B_arc : Set Euc4 := {x : Euc4 | x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ δ_C ^ 2 ∧ -δ_C ≤ x 0 ∧ x 0 ≤ 1 + δ_C}
  have hBarc_cpt : IsCompact B_arc := by
    have hcl : IsClosed B_arc :=
      (isClosed_le ((((PiLp.continuous_apply 2 _ 1).pow 2).add ((PiLp.continuous_apply 2 _ 2).pow 2)).add
        ((PiLp.continuous_apply 2 _ 3).pow 2)) continuous_const).inter
        ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).inter
          (isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const))
    have hbd : B_arc ⊆ Metric.closedBall (0 : Euc4) (1 + 2 * δ_C) := fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]; ring
      have hx0 : x 0 ^ 2 ≤ (1 + δ_C) ^ 2 := by nlinarith [hx.2.1, hx.2.2]
      nlinarith [norm_nonneg x, hx.1]
    exact (isCompact_closedBall (0 : Euc4) (1 + 2 * δ_C)).of_isClosed_subset hcl hbd
  obtain ⟨Φ_1b, h1b_out, h1b_push, _⟩ :=
    exists_smoothBoxPush4D (U := W_C) (0 : Euc4) (0 : Fin 4)
      (-δ_C) (-(δ_C / 2)) (1 + δ_C / 2) (1 + δ_C)
      (by linarith) (by linarith) (by linarith) δ_C hδC_pos
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (fun x hx => hδC_sub x (by
        have heq : (∑ i : Fin 4, if i = (0 : Fin 4) then (0 : ℝ) else (x i - (0 : Euc4) i) ^ 2) =
            x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by rw [Fin.sum_univ_four]; simp; ring
        rw [heq] at hx; exact hx))
  let Ψ_1b : ManifoldSmoothIsotopy4D M := Φ_1b.liftToManifold C_arc.e C_arc.e_mem_atlas Set.inter_subset_left
  let Ψ_1 : ManifoldSmoothIsotopy4D M := Ψ_1a.trans (Ψ_1ab.trans Ψ_1b)
  let K_1 : Set M := (e_a.symm '' Metric.closedBall c_a r_a) ∪ (C_arc.e.symm '' B_arc)
  have hK1_cpt : IsCompact K_1 :=
    ((isCompact_closedBall c_a r_a).image_of_continuousOn (e_a.continuousOn_symm.mono fun x hx => (hra_sub hx).1)).union
      (hBarc_cpt.image_of_continuousOn (C_arc.e.continuousOn_symm.mono fun x hx => (hδC_sub x hx).1))
  have hK1_U : K_1 ⊆ U := by
    rintro p (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact (hra_sub hx).2.1
    · exact (hδC_sub x hx).2.1
  have hK1_Z : Disjoint K_1 Z_extra := by
    rw [Set.disjoint_left]; rintro p (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) hpZ
    · exact (hra_sub hx).2.2 (Or.inl (Or.inl hpZ))
    · exact (hδC_sub x hx).2.2 (Or.inl (Or.inr hpZ))
  have hK1_b : Disjoint K_1 (Set.range att_b.core) := by
    rw [Set.disjoint_left]; rintro p (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) hpb
    · exact (hra_sub hx).2.2 (Or.inl (Or.inr hpb))
    · exact (hδC_sub x hx).2.2 (Or.inr hpb)
  have h1ab_fix_out : ∀ t p, p ∉ e_a.symm '' Metric.closedBall c_a r_a → Ψ_1ab.toGlobal.homeo t p = p := fun t p hp => by
    by_cases hps : p ∈ e_a.source
    · change (DiffTop.extendIsotopyOfChart e_a Subset.rfl Φ_1ab.toAmbient).homeo t p = p
      rw [DiffTop.extendIsotopyOfChart_apply_source e_a Subset.rfl Φ_1ab.toAmbient t hps]
      have hgt : r_a < ‖e_a p - c_a‖ := by
        by_contra hle; push Not at hle
        exact hp ⟨e_a p, Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]), e_a.left_inv hps⟩
      have hout : (r₀' / 4) ^ 2 < (∑ i : Fin 4, if i = (2 : Fin 4) then (0 : ℝ) else (e_a p i - c_a i) ^ 2) ∨
          e_a p 2 < c_a 2 - r₀' / 4 ∨ c_a 2 + 3 * r₀' / 4 < e_a p 2 := by
        by_contra hall; push Not at hall
        have hsq : ‖e_a p - c_a‖ ^ 2 = (∑ i : Fin 4, if i = (2 : Fin 4) then (0 : ℝ) else (e_a p i - c_a i) ^ 2) +
            (e_a p 2 - c_a 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
          simp [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]; ring
        have h2 : (e_a p 2 - c_a 2) ^ 2 ≤ (3 * r₀' / 4) ^ 2 := by nlinarith [hall.2.1, hall.2.2]
        nlinarith [norm_nonneg (e_a p - c_a), hall.1, hr₀'_le_ra]
      rw [h1ab_out t (e_a p) hout, e_a.left_inv hps]
    · exact DiffTop.extendIsotopyOfChart_apply_outside e_a Subset.rfl Φ_1ab.toAmbient t
        fun ⟨x, hxt, hxp⟩ => hps (hxp ▸ e_a.map_target hxt)
  have h1b_fix_out : ∀ t p, p ∉ C_arc.e.symm '' B_arc → Ψ_1b.toGlobal.homeo t p = p := fun t p hp => by
    by_cases hps : p ∈ C_arc.e.source
    · change (DiffTop.extendIsotopyOfChart C_arc.e Set.inter_subset_left Φ_1b.toAmbient).homeo t p = p
      rw [DiffTop.extendIsotopyOfChart_apply_source C_arc.e Set.inter_subset_left Φ_1b.toAmbient t hps]
      have hout : δ_C ^ 2 < (∑ i : Fin 4, if i = (0 : Fin 4) then (0 : ℝ) else (C_arc.e p i - (0 : Euc4) i) ^ 2) ∨
          C_arc.e p 0 < -δ_C ∨ 1 + δ_C < C_arc.e p 0 := by
        by_contra hall; push Not at hall
        have heq : (∑ i : Fin 4, if i = (0 : Fin 4) then (0 : ℝ) else (C_arc.e p i - (0 : Euc4) i) ^ 2) =
            C_arc.e p 1 ^ 2 + C_arc.e p 2 ^ 2 + C_arc.e p 3 ^ 2 := by rw [Fin.sum_univ_four]; simp; ring
        rw [heq] at hall
        exact hp ⟨C_arc.e p, ⟨hall.1, hall.2.1, hall.2.2⟩, C_arc.e.left_inv hps⟩
      rw [h1b_out t (C_arc.e p) hout, C_arc.e.left_inv hps]
    · exact DiffTop.extendIsotopyOfChart_apply_outside C_arc.e Set.inter_subset_left Φ_1b.toAmbient t
        fun ⟨x, hxW, hxp⟩ => hps (hxp ▸ C_arc.e.map_target hxW.1)
  have hΨ1_fix : ∀ t p, p ∉ K_1 → Ψ_1.toGlobal.homeo t p = p := fun t p hp => by
    have hp1 : p ∉ e_a.symm '' Metric.closedBall c_a r_a := fun h => hp (Or.inl h)
    have hp2 : p ∉ C_arc.e.symm '' B_arc := fun h => hp (Or.inr h)
    -- `trans` on `GlobalIsotopy` applies each factor sequentially on subintervals; if every factor fixes `p`, `trans` fixes `p`!
    have htrans_fix : ∀ (G₁ G₂ : GlobalIsotopy M) (q : M),
        (∀ s, G₁.homeo s q = q) → (∀ s, G₂.homeo s q = q) → ∀ s, (G₁.trans G₂).homeo s q = q := fun G₁ G₂ q h1 h2 s => by
      unfold GlobalIsotopy.trans GlobalIsotopy.homeo; dsimp only; split_ifs with hs
      · exact h1 _
      · rw [h1 1]; exact h2 _
    exact htrans_fix Ψ_1a.toGlobal (Ψ_1ab.toGlobal.trans Ψ_1b.toGlobal) p
      (fun s => h1a_fix_out s p hp1)
      (htrans_fix Ψ_1ab.toGlobal Ψ_1b.toGlobal p (fun s => h1ab_fix_out s p hp1) (fun s => h1b_fix_out s p hp2)) t
  -- Step 7: Show `Ψ_1.toGlobal.homeo 1 p₀ = q₀`, then take the exact first hit `t_min` along the north-pole ray!
  have hΨ1_p0 : Ψ_1.toGlobal.homeo 1 p₀ = q₀ := by
    have htrans_one : ∀ (G₁ G₂ : GlobalIsotopy M) (q : M), (G₁.trans G₂).homeo 1 q = G₂.homeo 1 (G₁.homeo 1 q) :=
      fun G₁ G₂ q => by
        unfold GlobalIsotopy.trans GlobalIsotopy.homeo; dsimp only
        rw [if_neg (by change ¬((1 : ℝ) ≤ 1 / 2); norm_num)]
        have h1 : (⟨2 * (1 : ℝ) - 1, by norm_num, by norm_num⟩ : unitInterval) = 1 := Subtype.ext (by norm_num)
        rw [h1]
    change (Ψ_1a.toGlobal.trans (Ψ_1ab.toGlobal.trans Ψ_1b.toGlobal)).homeo 1 p₀ = q₀
    rw [htrans_one, htrans_one, hp₀_eq_Ψ]
    have hp0_p1 : Ψ_1ab.toGlobal.homeo 1 p₀ = p₁ := by
      change (DiffTop.extendIsotopyOfChart e_a Subset.rfl Φ_1ab.toAmbient).homeo 1 p₀ = p₁
      rw [DiffTop.extendIsotopyOfChart_apply_source e_a Subset.rfl Φ_1ab.toAmbient 1 (mem_chart_source Euc4 p₀)]
      change e_a.symm (Φ_1ab.toAmbient.homeo 1 c_a) = p₁
      rw [h1ab_push c_a (by simp; positivity) rfl]
      congr 1; ext i; fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, Pi.single_apply]
    rw [hp0_p1]
    have hp1_arc : C_arc.e.symm (0 : Euc4) = p₁ := by
      have h0 := (hC_arc 0 ⟨le_rfl, zero_le_one⟩).2
      rw [hγ0] at h0
      have hz : (0 : Euc4) = WithLp.toLp 2 ![(0 : ℝ), 0, 0, 0] := by ext i; fin_cases i <;> rfl
      rw [hz]; exact h0
    have h0_tgt : (0 : Euc4) ∈ C_arc.e.target := by
      have hz : (0 : Euc4) = WithLp.toLp 2 ![(0 : ℝ), 0, 0, 0] := by ext i; fin_cases i <;> rfl
      rw [hz]; exact C_arc.closedBall_subset_target (hC_arc 0 ⟨le_rfl, zero_le_one⟩).1
    rw [← hp1_arc]
    change (DiffTop.extendIsotopyOfChart C_arc.e Set.inter_subset_left Φ_1b.toAmbient).homeo 1 (C_arc.e.symm 0) = q₀
    rw [DiffTop.extendIsotopyOfChart_apply_chart C_arc.e Set.inter_subset_left Φ_1b.toAmbient 1 h0_tgt]
    rw [h1b_push 0 (by simp; positivity) rfl]
    have h1_eq : (0 : Euc4) + (1 : ℝ) • EuclideanSpace.single (0 : Fin 4) 1 = WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0] := by
      ext i; fin_cases i <;> simp [EuclideanSpace.single, Pi.single_apply]
    rw [h1_eq, (hC_arc 1 ⟨zero_le_one, le_rfl⟩).2, hγ1]
  -- Now minimize `t ∈ [0, r_q]` with `att_b.framing (northPoleS2, (t, 0)) ∈ A_hit := Ψ_1(att_a.core)`!
  let A_hit : Set M := Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core
  have hAhit_cpt : IsCompact A_hit :=
    (isCompact_range att_a.core.continuous).image (Ψ_1.toGlobal.homeo 1).continuous
  have hAhit_disj_b : Disjoint A_hit (Set.range att_b.core) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨θ, rfl⟩, rfl⟩ ⟨φ, hφ⟩
    have hfix := hΨ1_fix 1 (att_b.core φ) (fun h => Set.disjoint_left.mp hK1_b h ⟨φ, rfl⟩)
    have heq := (Ψ_1.toGlobal.homeo 1).injective (hφ.symm.trans hfix.symm)
    exact Set.disjoint_left.mp hdisj_ab ⟨θ, rfl⟩ ⟨φ, heq.symm⟩
  let ray : ℝ → M := fun t => att_b.extMap (northPoleS2.1, WithLp.toLp 2 ![t, 0])
  have hray_eq : ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
      ray t = att_b.framing (northPoleS2, ⟨WithLp.toLp 2 ![t, 0], by
        rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [abs_of_nonneg ht0]; exact ht1⟩) :=
    fun t ht0 ht1 => att_b.extMap_eq northPoleS2 _
  have hray_cont : Continuous ray :=
    (att_b.contMDiffOn_extMap.continuousOn).comp_continuous
      (continuous_const.prodMk ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
        (continuous_pi fun i => by fin_cases i; exact continuous_id; exact continuous_const)))
      fun t => mem_annularSphereDomain_of_sphere northPoleS2 _
  let S_t : Set ℝ := Set.Icc 0 r_q ∩ ray ⁻¹' A_hit
  have hSt_cpt : IsCompact S_t := isCompact_Icc.inter_right (hAhit_cpt.isClosed.preimage hray_cont)
  have hSt_ne : S_t.Nonempty := ⟨r_q, ⟨hrq_pos.le, le_rfl⟩, by
    rw [Set.mem_preimage, hray_eq r_q hrq_pos.le (by linarith)]
    exact ⟨p₀, ⟨θ_a, rfl⟩, hΨ1_p0⟩⟩
  obtain ⟨t_min, htmin_mem, htmin_le⟩ := hSt_cpt.exists_isMinOn hSt_ne continuousOn_id
  have htmin_pos : 0 < t_min := lt_of_le_of_ne htmin_mem.1.1 fun h0 => by
    have hhit : ray 0 ∈ A_hit := h0 ▸ htmin_mem.2
    rw [hray_eq 0 le_rfl zero_le_one] at hhit
    have hzero : (⟨WithLp.toLp 2 ![(0 : ℝ), 0], by simp⟩ : ClosedD2) = 0 := by ext i; fin_cases i <;> rfl
    exact Set.disjoint_left.mp hAhit_disj_b hhit ⟨northPoleS2, by simp [AnnularCInfFramedSphere.core, hzero]⟩
  -- Find `r_clear ∈ (0, t_min)` so `A_hit` is disjoint from `att_b.framing (S² × closedBall 0 r_clear)`!
  have hrclear_ex : ∃ r_clear > 0, r_clear < t_min ∧
      Disjoint A_hit (att_b.framing '' (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ r_clear})) := by
    let O_b : Set (SphereS2 × ClosedD2) := att_b.framing ⁻¹' A_hitᶜ
    have hOb_open : IsOpen O_b := hAhit_cpt.isClosed.isOpen_compl.preimage att_b.framing.continuous
    have hcore_sub : ∀ θ : SphereS2, (θ, (0 : ClosedD2)) ∈ O_b := fun θ =>
      fun h => Set.disjoint_left.mp hAhit_disj_b h ⟨θ, rfl⟩
    have htube_ex : ∀ θ : SphereS2, ∃ r > 0, Metric.ball θ r ×ˢ Metric.ball (0 : ClosedD2) r ⊆ O_b := fun θ => by
      obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hOb_open (θ, 0) (hcore_sub θ)
      exact ⟨r, hr, fun p hp => hrsub (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨Metric.mem_ball.mp hp.1, Metric.mem_ball.mp hp.2⟩)⟩
    haveI : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
    obtain ⟨S_fin, hS_cov⟩ := isCompact_univ.elim_finite_subcover
      (fun θ : SphereS2 => Metric.ball θ (Classical.choose (htube_ex θ)))
      (fun _ => Metric.isOpen_ball)
      (fun θ _ => mem_iUnion.mpr ⟨θ, Metric.mem_ball_self (Classical.choose_spec (htube_ex θ)).1⟩)
    let r_c : ℝ := min (t_min / 2) (if hne : S_fin.Nonempty then
      (S_fin.inf' hne fun θ => Classical.choose (htube_ex θ)) / 2 else 1 / 2)
    have hrc_pos : 0 < r_c := by
      refine lt_min (by positivity) ?_
      split_ifs with hne
      · exact half_pos ((Finset.lt_inf'_iff hne).mpr fun θ _ => (Classical.choose_spec (htube_ex θ)).1)
      · norm_num
    refine ⟨r_c, hrc_pos, lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
    rw [Set.disjoint_left]; rintro _ hA ⟨⟨θ, v⟩, ⟨_, hv⟩, rfl⟩
    rcases mem_iUnion₂.mp (hS_cov (Set.mem_univ θ)) with ⟨θ₀, hθ₀S, hθ_ball⟩
    have hv_ball : v ∈ Metric.ball (0 : ClosedD2) (Classical.choose (htube_ex θ₀)) := by
      rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right]
      have hle : r_c ≤ Classical.choose (htube_ex θ₀) / 2 := by
        refine (min_le_right _ _).trans ?_
        rw [dite_eq_left ⟨θ₀, hθ₀S⟩]
        exact div_le_div_of_nonneg_right (Finset.inf'_le _ hθ₀S) (by norm_num)
      have hpos := (Classical.choose_spec (htube_ex θ₀)).1
      linarith
    exact (Classical.choose_spec (htube_ex θ₀)).2 ⟨hθ_ball, hv_ball⟩ hA
  obtain ⟨r_clear, hrc_pos, hrc_lt, hrc_disj⟩ := hrclear_ex
  refine ⟨Ψ_1, K_1, t_min, r_clear, hK1_cpt, hK1_U, hK1_Z, hK1_b, hΨ1_fix,
    hrc_pos, hrc_lt, htmin_mem.1.2, ?_, ?_, hrc_disj⟩
  · rw [← hray_eq t_min htmin_pos.le (by linarith [htmin_mem.1.2])]; exact htmin_mem.2
  · intro t ht0 ht_lt hhit
    have ht_St : t ∈ S_t := ⟨⟨ht0, by linarith [htmin_mem.1.2]⟩, by
      rw [Set.mem_preimage, hray_eq t ht0 (by linarith [htmin_mem.1.2])]; exact hhit⟩
    have hle := htmin_le ht_St
    linarith

set_option maxHeartbeats 1200000 in
/-- **Helper for Theorem B (`exists_push2_drop1_min_4d`)**:
Drops `q_min = (0, 0, y_min, 0)` along `dir = 2` to `(0, 0, 7/4, 0)` via `Φ_drop1`, then extracts the
global `x₂`-minimum `x_min` of `A_4 = Ψ_drop1(Ψ_1(att_a.core))` inside `{x₀² + x₁² + x₂² ≤ 4}`,
together with the local smooth chart `f_4`, `r_f`, `r_st ≤ 1/32`, and all hypotheses of
`exists_local_surface_straighten_fix_x2_4d`! -/
lemma exists_push2_drop1_min_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (att_a : AnnularCInfFramedSphere M ∅)
    (ha_inj : Function.Injective att_a.framing) (ha_reg : att_a.IsRegular)
    (Ψ_1 : ManifoldSmoothIsotopy4D M)
    (e_big : OpenPartialHomeomorph M Euc4)
    (he_big : e_big ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {R_big y_min : ℝ} (hy_gt2 : 2 < y_min) (hR_gt : y_min < R_big)
    (he_tgt : e_big.target = beltAnnDomOf R_big)
    (hq_hit : e_big.symm (WithLp.toLp 2 ![0, 0, y_min, 0]) ∈ Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core)
    (hA3_out2 : ∀ x ∈ beltAnnDomOf R_big, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 4 →
      e_big.symm x ∉ Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core)
    (hA3_ray : ∀ y : ℝ, 2 ≤ y → y < y_min →
      e_big.symm (WithLp.toLp 2 ![0, 0, y, 0]) ∉ Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core) :
    ∃ (Φ_drop1 : SmoothAmbientIsotopy4D (beltAnnDomOf R_big)) (K_drop1 : Set Euc4)
      (x_min : Euc4) (θ_min : SphereS2) (r_f r_st : ℝ),
      let Ψ_drop1 : ManifoldSmoothIsotopy4D M := Φ_drop1.liftToManifold e_big he_big (by rw [he_tgt])
      let A_4 : Set M := Ψ_drop1.toGlobal.homeo 1 '' (Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core)
      let f_4 : Euc 2 → Euc4 := fun z =>
        e_big (Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1
          (annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + z))))
      IsCompact K_drop1 ∧ K_drop1 ⊆ beltAnnDomOf R_big ∧
      (∀ x ∈ K_drop1, (5 / 4 : ℝ) ≤ x 2 ∧ |x 3| ≤ 1 / 4) ∧
      (∀ t x, x ∉ K_drop1 → Φ_drop1.toAmbient.homeo t x = x) ∧
      x_min 0 ^ 2 + x_min 1 ^ 2 + x_min 3 ^ 2 ≤ (1 / 256 : ℝ) ^ 2 ∧
      (111 / 64 : ℝ) < x_min 2 ∧ x_min 2 ≤ 7 / 4 ∧
      Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1 (att_a.core θ_min)) = e_big.symm x_min ∧
      (∀ x ∈ beltAnnDomOf R_big, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 4 → e_big.symm x ∈ A_4 → x_min 2 ≤ x 2) ∧
      0 < r_f ∧ 0 < r_st ∧ r_st ≤ 1 / 32 ∧
      ContDiffOn ℝ ∞ f_4 (Metric.ball 0 r_f) ∧
      f_4 0 = x_min ∧
      Function.Injective (fderiv ℝ f_4 0) ∧
      (∀ z ∈ Metric.ball (0 : Euc 2) r_f, x_min 2 ≤ f_4 z 2) ∧
      (∀ z : Euc 2, (fderiv ℝ f_4 0 z) 2 = 0) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ z ∈ Metric.ball (0 : Euc 2) r_f, ‖f_4 z - x_min‖ < δ → ‖z‖ < ε) ∧
      (∀ z ∈ Metric.ball (0 : Euc 2) r_f,
        Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1
          (annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + z))) ∈ e_big.source ∧
        (if 0 ≤ θ_min.1 2 then -1 / 2 < sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + z) 2
         else sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + z) 2 < 1 / 2)) ∧
      (∀ x ∈ beltAnnDomOf R_big, ‖x - x_min‖ ≤ r_st → e_big.symm x ∈ A_4 →
        ∃ z ∈ Metric.ball (0 : Euc 2) r_f, f_4 z = x) := by
  let A_3 : Set M := Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core
  have hA3_cpt : IsCompact A_3 :=
    (isCompact_range att_a.core.continuous).image (Ψ_1.toGlobal.homeo 1).continuous
  let r_eps : ℝ := min ((y_min - 2) / 4) (min ((R_big - y_min) / 4) (1 / 256))
  have hreps_pos : 0 < r_eps := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hreps_le1 : r_eps ≤ (y_min - 2) / 4 := min_le_left _ _
  have hreps_le2 : r_eps ≤ (R_big - y_min) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hreps_le3 : r_eps ≤ 1 / 256 := (min_le_right _ _).trans (min_le_right _ _)
  -- Step 1: Compact vertical segment `seg := {(0, 0, y, 0) | y ∈ [27/16, y_min - r_eps]}` avoids `A_3`!
  let seg : Set Euc4 := (fun y : ℝ => WithLp.toLp 2 ![0, 0, y, 0]) '' Set.Icc (27 / 16) (y_min - r_eps)
  have hseg_cpt : IsCompact seg :=
    isCompact_Icc.image ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
      (continuous_pi fun i => by fin_cases i <;> [exact continuous_const; exact continuous_const; exact continuous_id; exact continuous_const]))
  have hO3_open : IsOpen (e_big.target ∩ e_big.symm ⁻¹' A_3ᶜ) :=
    e_big.continuousOn_symm.isOpen_inter_preimage e_big.open_target hA3_cpt.isClosed.isOpen_compl
  have hseg_sub : seg ⊆ e_big.target ∩ e_big.symm ⁻¹' A_3ᶜ := by
    rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩
    have hy_dom : WithLp.toLp 2 ![(0 : ℝ), 0, y, 0] ∈ beltAnnDomOf R_big :=
      ⟨by change (1 / 4 : ℝ) < 0 ^ 2 + 0 ^ 2 + y ^ 2; nlinarith,
       by change (0 : ℝ) ^ 2 + 0 ^ 2 + y ^ 2 < R_big ^ 2; nlinarith,
       by change |(0 : ℝ)| < Real.pi / 2; rw [abs_zero]; positivity⟩
    refine ⟨by rwa [he_tgt], ?_⟩
    by_cases hy2' : y ≤ 2
    · exact hA3_out2 _ hy_dom (by change (0 : ℝ) ^ 2 + 0 ^ 2 + y ^ 2 ≤ 4; nlinarith)
    · push Not at hy2'
      exact hA3_ray y hy2'.le (by linarith)
  have hseg_tube : ∃ δ > 0, ∀ p ∈ seg, Metric.ball p δ ⊆ e_big.target ∩ e_big.symm ⁻¹' A_3ᶜ := by
    have hcov : ∀ p ∈ seg, ∃ r > 0, Metric.ball p (2 * r) ⊆ e_big.target ∩ e_big.symm ⁻¹' A_3ᶜ := fun p hp => by
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hO3_open p (hseg_sub hp)
      exact ⟨r / 2, half_pos hr, by rwa [show 2 * (r / 2) = r by ring]⟩
    obtain ⟨S_fin, hS_sub, hS_cov⟩ := hseg_cpt.elim_finite_subcover_image
      (fun p hp => Metric.isOpen_ball (x := p) (ε := Classical.choose (hcov p hp)))
      (fun p hp => mem_biUnion hp (Metric.mem_ball_self (Classical.choose_spec (hcov p hp)).1))
    have hne : S_fin.Nonempty := by
      have h27 : WithLp.toLp 2 ![(0 : ℝ), 0, 27 / 16, 0] ∈ seg := ⟨27 / 16, ⟨le_rfl, by linarith⟩, rfl⟩
      rcases mem_iUnion₂.mp (hS_cov h27) with ⟨p₀, hp₀, _⟩; exact ⟨p₀, hp₀⟩
    let δ : ℝ := S_fin.inf' hne fun p => if hp : p ∈ seg then Classical.choose (hcov p hp) else 1
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun p hp => by
      rw [dite_eq_left (hS_sub hp)]; exact (Classical.choose_spec (hcov p (hS_sub hp))).1
    refine ⟨δ, hδ_pos, fun p hp x hx => ?_⟩
    rcases mem_iUnion₂.mp (hS_cov hp) with ⟨q, hqS, hpq⟩
    have hq_seg : q ∈ seg := hS_sub hqS
    have hδ_le : δ ≤ Classical.choose (hcov q hq_seg) := by
      have h1 := Finset.inf'_le (f := fun p => if hp : p ∈ seg then Classical.choose (hcov p hp) else 1) hqS
      rwa [dite_eq_left hq_seg] at h1
    apply (Classical.choose_spec (hcov q hq_seg)).2
    rw [Metric.mem_ball] at hx hpq ⊢
    calc dist x q ≤ dist x p + dist p q := dist_triangle x p q
      _ < δ + Classical.choose (hcov q hq_seg) := add_lt_add hx hpq
      _ ≤ 2 * Classical.choose (hcov q hq_seg) := by linarith
  obtain ⟨δ_seg, hδseg_pos, hδseg_sub⟩ := hseg_tube
  let r_cyl : ℝ := min (δ_seg / 2) r_eps
  have hrcyl_pos : 0 < r_cyl := lt_min (by positivity) hreps_pos
  have hrcyl_lt_δ : r_cyl < δ_seg := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hrcyl_le_eps : r_cyl ≤ r_eps := min_le_right _ _
  have hcyl_avoid : ∀ x : Euc4, x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 ≤ r_cyl ^ 2 →
      27 / 16 ≤ x 2 → x 2 ≤ y_min - r_eps → e_big.symm x ∉ A_3 := fun x htr hlo hhi => by
    let p : Euc4 := WithLp.toLp 2 ![0, 0, x 2, 0]
    have hp_seg : p ∈ seg := ⟨x 2, ⟨hlo, hhi⟩, rfl⟩
    have hdist : dist x p < δ_seg := by
      rw [dist_eq_norm]
      have hsq : ‖x - p‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [p, Real.norm_eq_abs, sq_abs]; ring
      have hle : ‖x - p‖ ≤ r_cyl := by nlinarith [norm_nonneg (x - p)]
      linarith
    exact (hδseg_sub p hp_seg hdist).2
  -- Construct `Φ_drop1` pushing `c_min = (0, 0, y_min, 0)` to `(0, 0, 7/4, 0)`!
  let c_min : Euc4 := WithLp.toLp 2 ![0, 0, y_min, 0]
  let K_drop1 : Set Euc4 := {x : Euc4 | x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 ≤ r_cyl ^ 2 ∧
    27 / 16 ≤ x 2 ∧ x 2 ≤ y_min + r_cyl}
  have hKdrop1_sub : K_drop1 ⊆ beltAnnDomOf R_big := fun x ⟨h1, h2, h3⟩ => by
    have hx3s : x 3 ^ 2 ≤ r_cyl ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx3_abs : |x 3| ≤ r_cyl := by rw [← sq_abs] at hx3s; nlinarith [abs_nonneg (x 3)]
    refine ⟨by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)], ?_, by linarith [Real.two_le_pi]⟩
    have h01 : x 0 ^ 2 + x 1 ^ 2 ≤ r_cyl ^ 2 := by nlinarith [sq_nonneg (x 3)]
    have hr1 : r_cyl ≤ (R_big - y_min) / 4 := hrcyl_le_eps.trans hreps_le2
    nlinarith
  have hKdrop1_cpt : IsCompact K_drop1 := by
    have hcl : IsClosed K_drop1 :=
      (isClosed_le ((((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)).add
        ((PiLp.continuous_apply 2 _ 3).pow 2)) continuous_const).inter
      ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 2)).inter
        (isClosed_le (PiLp.continuous_apply 2 _ 2) continuous_const))
    refine (isCompact_closedBall (0 : Euc4) (y_min + 2)).of_isClosed_subset hcl fun x ⟨h1, h2, h3⟩ => ?_
    rw [mem_closedBall_zero_iff]
    have hsq : ‖x‖ ^ 2 = (x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2) + x 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]; ring
    nlinarith [norm_nonneg x]
  have hKdrop1_geom : ∀ x ∈ K_drop1, (5 / 4 : ℝ) ≤ x 2 ∧ |x 3| ≤ 1 / 4 := fun x ⟨h1, h2, _⟩ => by
    have hx3s : x 3 ^ 2 ≤ r_cyl ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx3_abs : |x 3| ≤ r_cyl := by rw [← sq_abs] at hx3s; nlinarith [abs_nonneg (x 3)]
    exact ⟨by linarith, by linarith⟩
  have htr2_eq : ∀ x : Euc4, (∑ i : Fin 4, if i = (2 : Fin 4) then (0 : ℝ) else (x i - c_min i) ^ 2) =
      x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 := fun x => by rw [Fin.sum_univ_four]; simp [c_min]; ring
  obtain ⟨Φ_drop1, hdrop1_out, hdrop1_push, hdrop1_bd⟩ :=
    exists_smoothSlabPush4D (U := beltAnnDomOf R_big) c_min (2 : Fin 4)
      (d := 7 / 4 - y_min) (a_lo := 27 / 16) (a_min := 7 / 4) (a_max := y_min) (a_hi := y_min + r_cyl)
      (R_tr := r_cyl) (by norm_num) (by linarith) (by linarith) hrcyl_pos
      (fun x ⟨h1, h2, h3⟩ => hKdrop1_sub ⟨by rwa [← htr2_eq x], h2, h3⟩)
  have hdrop1_fix : ∀ t x, x ∉ K_drop1 → Φ_drop1.toAmbient.homeo t x = x := fun t x hx => by
    apply hdrop1_out t x; rw [htr2_eq x]
    by_contra hall; push Not at hall; exact hx ⟨hall.1, hall.2.1, hall.2.2⟩
  let Ψ_drop1 : ManifoldSmoothIsotopy4D M := Φ_drop1.liftToManifold e_big he_big (by rw [he_tgt])
  let A_4 : Set M := Ψ_drop1.toGlobal.homeo 1 '' A_3
  have hA4_cpt : IsCompact A_4 := hA3_cpt.image (Ψ_drop1.toGlobal.homeo 1).continuous
  have hΨdrop1_fix : ∀ p, p ∉ e_big.symm '' K_drop1 → Ψ_drop1.toGlobal.homeo 1 p = p := fun p hp => by
    by_cases hps : p ∈ e_big.source
    · change (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_drop1.toAmbient).homeo 1 p = p
      rw [DiffTop.extendIsotopyOfChart_apply_source e_big (by rw [he_tgt]) Φ_drop1.toAmbient 1 hps]
      rw [hdrop1_fix 1 (e_big p) (fun h => hp ⟨e_big p, h, e_big.left_inv hps⟩), e_big.left_inv hps]
    · exact DiffTop.extendIsotopyOfChart_apply_outside e_big (by rw [he_tgt]) Φ_drop1.toAmbient 1
        fun ⟨x, hx, hxp⟩ => hps (hxp ▸ e_big.map_target (by rwa [he_tgt]))
  have h74_mem : e_big.symm (WithLp.toLp 2 ![0, 0, 7 / 4, 0]) ∈ A_4 := by
    have hc_tgt : c_min ∈ e_big.target := by rw [he_tgt]; exact hKdrop1_sub ⟨by simp [c_min]; positivity, by simp [c_min]; linarith, by simp [c_min]; linarith⟩
    refine ⟨e_big.symm c_min, hq_hit, ?_⟩
    change (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_drop1.toAmbient).homeo 1 (e_big.symm c_min) = _
    rw [DiffTop.extendIsotopyOfChart_apply_chart e_big (by rw [he_tgt]) Φ_drop1.toAmbient 1 hc_tgt]
    have hpush := hdrop1_push c_min (by rw [htr2_eq]; simp [c_min]; positivity)
      (by simp [c_min]; linarith) (by simp [c_min]) (by simp [c_min]) (by simp [c_min]; linarith)
    rw [hpush]; congr 1; ext i; fin_cases i <;> simp [c_min, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, Pi.single_apply]
  -- Key property of `A_4`: every `x ∈ beltAnnDomOf R_big` with `x₀²+x₁²+x₂² ≤ 4` and `e_big.symm x ∈ A_4`
  -- came from `K_drop1` with `y_min - r_eps < x_pre 2`, hence `111/64 < x 2` and `x₀²+x₁²+x₃² ≤ r_cyl²`!
  have hA4_in4 : ∀ x ∈ beltAnnDomOf R_big, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 4 → e_big.symm x ∈ A_4 →
      x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 ≤ r_cyl ^ 2 ∧ (111 / 64 : ℝ) < x 2 := fun x hx hx4 ⟨p, hp3, hpEq⟩ => by
    have hp_in : p ∈ e_big.symm '' K_drop1 := by
      by_contra hnot
      have hfix := hΨdrop1_fix p hnot
      have hp_eq : p = e_big.symm x := hfix.symm.trans hpEq
      exact hA3_out2 x hx hx4 (hp_eq ▸ hp3)
    rcases hp_in with ⟨x_pre, hxpre_K, rfl⟩
    have hxpre_tgt : x_pre ∈ e_big.target := by rw [he_tgt]; exact hKdrop1_sub hxpre_K
    have hx_eq_img : Φ_drop1.toAmbient.homeo 1 x_pre = x := by
      have h1 : (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_drop1.toAmbient).homeo 1 (e_big.symm x_pre) =
          e_big.symm (Φ_drop1.toAmbient.homeo 1 x_pre) :=
        DiffTop.extendIsotopyOfChart_apply_chart e_big (by rw [he_tgt]) Φ_drop1.toAmbient 1 hxpre_tgt
      have h2 : e_big.symm (Φ_drop1.toAmbient.homeo 1 x_pre) = e_big.symm x := h1.symm.trans hpEq
      have hdom_img : Φ_drop1.toAmbient.homeo 1 x_pre ∈ beltAnnDomOf R_big := by
        by_contra hnot
        have hnotK : Φ_drop1.toAmbient.homeo 1 x_pre ∉ K_drop1 := fun h => hnot (hKdrop1_sub h)
        -- Actually `Φ_drop1.toAmbient.homeo 1` maps `beltAnnDomOf R_big` into itself (fixes complement)!
        have hfix_inv := hdrop1_fix 1 (Φ_drop1.toAmbient.homeo 1 x_pre) hnotK
        have h3 := (Φ_drop1.toAmbient.homeo 1).injective hfix_inv
        exact hnotK (h3.symm ▸ hxpre_K)
      exact e_big.symm.injOn (by rwa [he_tgt]) (by rwa [he_tgt]) h2
    have hgt : y_min - r_eps < x_pre 2 := by
      by_contra hle; push Not at hle
      exact hcyl_avoid x_pre hxpre_K.1 hxpre_K.2.1 hle hp3
    have hbd := hdrop1_bd x_pre
    rw [hx_eq_img] at hbd
    have h0 : x 0 = x_pre 0 := hbd.2.2 0 (by decide)
    have h1 : x 1 = x_pre 1 := hbd.2.2 1 (by decide)
    have h3 : x 3 = x_pre 3 := hbd.2.2 3 (by decide)
    have hmin : min (0 : ℝ) (7 / 4 - y_min) = 7 / 4 - y_min := min_eq_right (by linarith)
    rw [hmin] at hbd
    refine ⟨by rw [h0, h1, h3]; exact hxpre_K.1, ?_⟩
    linarith
  -- Step 2: Global minimum `x_min` of `x ↦ x 2` on `S_low`!
  let B_low : Set Euc4 := {x : Euc4 | x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 ≤ r_cyl ^ 2 ∧
    111 / 64 ≤ x 2 ∧ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 4}
  have hBlow_sub : B_low ⊆ beltAnnDomOf R_big := fun x ⟨h1, h2, h3⟩ => by
    have hx3s : x 3 ^ 2 ≤ r_cyl ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx3_abs : |x 3| ≤ r_cyl := by rw [← sq_abs] at hx3s; nlinarith [abs_nonneg (x 3)]
    exact ⟨by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)], by nlinarith, by linarith [Real.two_le_pi]⟩
  have hBlow_cpt : IsCompact B_low := by
    have hcl : IsClosed B_low :=
      (isClosed_le ((((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)).add
        ((PiLp.continuous_apply 2 _ 3).pow 2)) continuous_const).inter
      ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 2)).inter
        (isClosed_le ((((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)).add
          ((PiLp.continuous_apply 2 _ 2).pow 2)) continuous_const))
    refine (isCompact_closedBall (0 : Euc4) 3).of_isClosed_subset hcl fun x ⟨h1, _, h3⟩ => ?_
    rw [mem_closedBall_zero_iff]
    have hsq : ‖x‖ ^ 2 = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + x 3 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]; ring
    have hx3s : x 3 ^ 2 ≤ r_cyl ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    nlinarith [norm_nonneg x]
  let S_low : Set Euc4 := B_low ∩ e_big.symm ⁻¹' A_4
  have hSlow_cpt : IsCompact S_low := by
    have hcl : IsClosed (e_big.target ∩ e_big.symm ⁻¹' A_4) → IsCompact S_low := fun _ => by
      -- Since `B_low ⊆ e_big.target` and `e_big.symm` is continuous on `B_low`:
      have hcont : ContinuousOn e_big.symm B_low := e_big.continuousOn_symm.mono (by rw [he_tgt]; exact hBlow_sub)
      exact hBlow_cpt.of_isClosed_subset (hBlow_cpt.isClosed.inter (by
        --Wait: `S_low = B_low ∩ e_big.symm ⁻¹' A_4` is closed in `B_low`, hence closed in `Euc4`!
        have hsub : B_low ⊆ e_big.target := by rw [he_tgt]; exact hBlow_sub
        have hcl_B : IsClosed {x : B_low | e_big.symm x.1 ∈ A_4} :=
          hA4_cpt.isClosed.preimage (e_big.continuousOn_symm.comp_continuous continuous_subtype_val fun x => hsub x.2)
        have himg : S_low = Subtype.val '' {x : B_low | e_big.symm x.1 ∈ A_4} := by
          ext x; constructor
          · intro ⟨hxB, hxA⟩; exact ⟨⟨x, hxB⟩, hxA, rfl⟩
          · rintro ⟨⟨x, hxB⟩, hxA, rfl⟩; exact ⟨hxB, hxA⟩
        rw [himg]
        exact (hBlow_cpt.isClosed.isClosedMap_subtype_val _ hcl_B))) Set.inter_subset_left
    -- Direct 4-line proof without the unused implication:
    have hsub : B_low ⊆ e_big.target := by rw [he_tgt]; exact hBlow_sub
    have hcl_B : IsClosed {x : B_low | e_big.symm x.1 ∈ A_4} :=
      hA4_cpt.isClosed.preimage (e_big.continuousOn_symm.comp_continuous continuous_subtype_val fun x => hsub x.2)
    have himg : S_low = Subtype.val '' {x : B_low | e_big.symm x.1 ∈ A_4} := by
      ext x; constructor
      · intro ⟨hxB, hxA⟩; exact ⟨⟨x, hxB⟩, hxA, rfl⟩
      · rintro ⟨⟨x, hxB⟩, hxA, rfl⟩; exact ⟨hxB, hxA⟩
    have hS_cl : IsClosed S_low := by rw [himg]; exact hBlow_cpt.isClosed.isClosedMap_subtype_val _ hcl_B
    exact hBlow_cpt.of_isClosed_subset hS_cl Set.inter_subset_left
  have hSlow_ne : S_low.Nonempty := ⟨WithLp.toLp 2 ![0, 0, 7 / 4, 0],
    ⟨⟨by simp; positivity, by simp; norm_num, by simp; norm_num⟩, h74_mem⟩⟩
  obtain ⟨x_min, hxmin_mem, hxmin_le⟩ :=
    hSlow_cpt.exists_isMinOn hSlow_ne (PiLp.continuous_apply 2 _ 2).continuousOn
  have hxmin_dom : x_min ∈ beltAnnDomOf R_big := hBlow_sub hxmin_mem.1
  have hxmin_tgt : x_min ∈ e_big.target := by rwa [he_tgt]
  have hxmin_in4 := hA4_in4 x_min hxmin_dom hxmin_mem.1.2.2 hxmin_mem.2
  have hxmin_tr : x_min 0 ^ 2 + x_min 1 ^ 2 + x_min 3 ^ 2 ≤ (1 / 256 : ℝ) ^ 2 := by
    nlinarith [hxmin_in4.1, hrcyl_pos, hrcyl_le_eps, hreps_le3]
  have hxmin_lo : (111 / 64 : ℝ) < x_min 2 := hxmin_in4.2
  have hxmin_hi : x_min 2 ≤ 7 / 4 := by
    have h1 := hxmin_le (show WithLp.toLp 2 ![(0 : ℝ), 0, 7 / 4, 0] ∈ S_low from
      ⟨⟨by simp; positivity, by simp; norm_num, by simp; norm_num⟩, h74_mem⟩)
    simpa using h1
  have hA4_min : ∀ x ∈ beltAnnDomOf R_big, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 4 → e_big.symm x ∈ A_4 →
      x_min 2 ≤ x 2 := fun x hx hx4 hxA => by
    have hin := hA4_in4 x hx hx4 hxA
    exact hxmin_le ⟨⟨hin.1, hin.2.le, hx4⟩, hxA⟩
  rcases hxmin_mem.2 with ⟨_, ⟨_, ⟨θ_min, rfl⟩, rfl⟩, hθmin_eq⟩
  -- Define `f_4 : Euc 2 → Euc4` and find `r_f`, `r_st`!
  let Ψ_14 : ManifoldSmoothIsotopy4D M := Ψ_1.trans Ψ_drop1
  have hΨ14_one : ∀ p : M, Ψ_14.toGlobal.homeo 1 p = Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1 p) := fun p => by
    unfold Ψ_14 ManifoldSmoothIsotopy4D.trans GlobalIsotopy.trans GlobalIsotopy.homeo; dsimp only
    rw [if_neg (by change ¬((1 : ℝ) ≤ 1 / 2); norm_num)]
    have h1 : (⟨2 * (1 : ℝ) - 1, by norm_num, by norm_num⟩ : unitInterval) = 1 := Subtype.ext (by norm_num)
    rw [h1]
  let f_4 : Euc 2 → Euc4 := fun z =>
    e_big (Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1
      (annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + z))))
  have hf4_0 : f_4 0 = x_min := by
    change e_big (Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1
      (att_a.extMap (sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + 0), 0)))) = x_min
    rw [add_zero, sphereLocalParam4D_coord, att_a.extMap_eq]
    change e_big (Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1 (att_a.core θ_min))) = x_min
    rw [hθmin_eq, e_big.right_inv hxmin_tgt]
  have hloc_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞
      (fun z : Euc 2 => Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1
        (annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + z)))) := by
    refine Ψ_drop1.contMDiff_one.comp (Ψ_1.contMDiff_one.comp ?_)
    unfold annularLocalCoreMap4D
    exact att_a.contMDiffOn_extMap.comp_contMDiff
      (((contDiff_sphereLocalParam4D_ann θ_min).comp (contDiff_const.add contDiff_id)).prodMk contDiff_const).contMDiff
      fun z => mem_annularSphereDomain_of_sphere ⟨_, sphereLocalParam4D_mem_sphere θ_min _⟩ 0
  have h0_src : Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1
      (annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + 0))) ∈ e_big.source := by
    change Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1
      (att_a.extMap (sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + 0), 0))) ∈ e_big.source
    rw [add_zero, sphereLocalParam4D_coord, att_a.extMap_eq]
    change Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1 (att_a.core θ_min)) ∈ e_big.source
    rw [hθmin_eq]; exact e_big.map_target hxmin_tgt
  have hf4_cd0 : ContDiffAt ℝ ∞ f_4 0 :=
    contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas he_big).contMDiffAt
      (e_big.open_source.mem_nhds h0_src)).comp 0 hloc_sm.contMDiffAt)
  let U_good : Set (Euc 2) :=
    ((fun z : Euc 2 => Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1
        (annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + z)))) ⁻¹' e_big.source) ∩
    {z : Euc 2 | (if 0 ≤ θ_min.1 2 then -1 / 2 < sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + z) 2
                  else sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + z) 2 < 1 / 2)}
  have hUgood_open : IsOpen U_good := by
    refine (e_big.open_source.preimage hloc_sm.continuous).inter ?_
    have hcont_p : Continuous (fun z : Euc 2 => sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + z) 2) :=
      (PiLp.continuous_apply 2 _ 2).comp ((contDiff_sphereLocalParam4D_ann θ_min).continuous.comp (continuous_const.add continuous_id))
    split_ifs
    · exact isOpen_Ioi.preimage hcont_p
    · exact isOpen_Iio.preimage hcont_p
  have h0_Ugood : (0 : Euc 2) ∈ U_good := ⟨h0_src, by rw [add_zero, sphereLocalParam4D_coord]; split_ifs <;> linarith⟩
  obtain ⟨U_cd, hUcd_nhds, hUcd_cd⟩ := hf4_cd0.contDiffOn (m := ∞) (by simp)
  have hball4_nhds : {z : Euc 2 | f_4 z 0 ^ 2 + f_4 z 1 ^ 2 + f_4 z 2 ^ 2 < 4} ∈ 𝓝 (0 : Euc 2) := by
    have hcont : ContinuousAt (fun z : Euc 2 => f_4 z 0 ^ 2 + f_4 z 1 ^ 2 + f_4 z 2 ^ 2) 0 :=
      ((((PiLp.continuous_apply 2 _ 0).continuousAt.comp hf4_cd0.continuousAt).pow 2).add
        (((PiLp.continuous_apply 2 _ 1).continuousAt.comp hf4_cd0.continuousAt).pow 2)).add
        (((PiLp.continuous_apply 2 _ 2).continuousAt.comp hf4_cd0.continuousAt).pow 2)
    refine hcont.eventually (isOpen_Iio.mem_nhds ?_)
    change f_4 0 0 ^ 2 + f_4 0 1 ^ 2 + f_4 0 2 ^ 2 < 4
    rw [hf4_0]; nlinarith [sq_nonneg (x_min 3)]
  obtain ⟨r_f_big, hrfbig_pos, hrfbig_sub⟩ := Metric.mem_nhds_iff.mp
    ((hUgood_open.mem_nhds h0_Ugood).inter (hUcd_nhds.inter hball4_nhds))
  let r_f : ℝ := r_f_big / 2
  have hrf_pos : 0 < r_f := half_pos hrfbig_pos
  have hrf_cl_sub : Metric.closedBall (0 : Euc 2) r_f ⊆ Metric.ball (0 : Euc 2) r_f_big :=
    Metric.closedBall_subset_ball (by dsimp only [r_f]; linarith)
  have hf4_cd : ContDiffOn ℝ ∞ f_4 (Metric.ball 0 r_f) :=
    hUcd_cd.mono fun z hz => (hrfbig_sub (hrf_cl_sub (Metric.ball_subset_closedBall hz))).2.1
  have hf4_good : ∀ z ∈ Metric.closedBall (0 : Euc 2) r_f,
      Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1
        (annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + z))) ∈ e_big.source ∧
      (if 0 ≤ θ_min.1 2 then -1 / 2 < sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + z) 2
       else sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + z) 2 < 1 / 2) ∧
      f_4 z 0 ^ 2 + f_4 z 1 ^ 2 + f_4 z 2 ^ 2 < 4 := fun z hz => by
    have h := hrfbig_sub (hrf_cl_sub hz)
    exact ⟨h.1.1, h.1.2, h.2.2⟩
  have hf4_min : ∀ z ∈ Metric.ball (0 : Euc 2) r_f, x_min 2 ≤ f_4 z 2 := fun z hz => by
    have hg := hf4_good z (Metric.ball_subset_closedBall hz)
    have hdom : f_4 z ∈ beltAnnDomOf R_big := by rw [← he_tgt]; exact e_big.map_source hg.1
    have hmem : e_big.symm (f_4 z) ∈ A_4 := by
      rw [e_big.left_inv hg.1]
      exact ⟨Ψ_1.toGlobal.homeo 1 (att_a.core ⟨sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + z),
        sphereLocalParam4D_mem_sphere θ_min _⟩), ⟨_, ⟨_, rfl⟩, rfl⟩, by
        congr 2; exact att_a.extMap_eq _ 0⟩
    exact hA4_min (f_4 z) hdom hg.2.2.le hmem
  have hf4_horz : ∀ z : Euc 2, (fderiv ℝ f_4 0 z) 2 = 0 := by
    have hmin_loc : IsLocalMin (fun z : Euc 2 => f_4 z 2) 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrf_pos)] with z hz
      rw [hf4_0]; exact hf4_min z hz
    have hfd : HasFDerivAt (fun z : Euc 2 => f_4 z 2)
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).comp (fderiv ℝ f_4 0)) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt.comp 0
        (hf4_cd0.differentiableAt (by simp)).hasFDerivAt
    have h0 := hmin_loc.hasFDerivAt_eq_zero hfd
    intro z
    have := congrArg (fun L : Euc 2 →L[ℝ] ℝ => L z) h0
    simpa using this
  have hf4_inj_cl : Set.InjOn f_4 (Metric.closedBall (0 : Euc 2) r_f) := fun z₁ hz₁ z₂ hz₂ hEq => by
    have h1 := (hf4_good z₁ hz₁).1
    have h2 := (hf4_good z₂ hz₂).1
    have hM := e_big.injOn h1 h2 hEq
    have hcore := (Ψ_1.toGlobal.homeo 1).injective ((Ψ_drop1.toGlobal.homeo 1).injective hM)
    have hcore1 : annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + z₁) =
        att_a.core ⟨sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + z₁), sphereLocalParam4D_mem_sphere θ_min _⟩ :=
      att_a.extMap_eq _ 0
    have hcore2 : annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + z₂) =
        att_a.core ⟨sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + z₂), sphereLocalParam4D_mem_sphere θ_min _⟩ :=
      att_a.extMap_eq _ 0
    rw [hcore1, hcore2] at hcore
    have hθ := congrArg (fun p : SphereS2 × ClosedD2 => p.1.1) (ha_inj hcore)
    have hcoord := congrArg (sphereLocalInv4D θ_min) hθ
    rw [sphereLocalInv4D_sphereLocalParam4D_self, sphereLocalInv4D_sphereLocalParam4D_self] at hcoord
    exact add_left_cancel hcoord
  have hf4_closed : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ Metric.ball (0 : Euc 2) r_f, ‖f_4 z - x_min‖ < δ → ‖z‖ < ε := fun ε hε => by
    let K_ε : Set (Euc 2) := Metric.closedBall (0 : Euc 2) r_f \ Metric.ball (0 : Euc 2) ε
    have hKε_cpt : IsCompact K_ε := (isCompact_closedBall 0 r_f).diff Metric.isOpen_ball
    by_cases hne : K_ε.Nonempty
    · have hcont : ContinuousOn (fun z : Euc 2 => ‖f_4 z - x_min‖) K_ε := by
        have hf4_cont_cl : ContinuousOn f_4 (Metric.closedBall 0 r_f) :=
          (hUcd_cd.mono fun z hz => (hrfbig_sub (hrf_cl_sub hz)).2.1).continuousOn
        exact (hf4_cont_cl.mono Set.diff_subset |>.sub continuousOn_const).norm
      obtain ⟨z₀, hz₀_mem, hz₀_le⟩ := hKε_cpt.exists_isMinOn hne hcont
      have hpos : 0 < ‖f_4 z₀ - x_min‖ := by
        rw [norm_pos_iff, sub_ne_zero]
        intro hEq
        have hz₀_0 := hf4_inj_cl hz₀_mem.1 (Metric.mem_closedBall_self hrf_pos.le) (hEq.trans hf4_0.symm)
        exact hz₀_mem.2 (hz₀_0 ▸ Metric.mem_ball_self hε)
      refine ⟨‖f_4 z₀ - x_min‖, hpos, fun z hz hlt => ?_⟩
      by_contra hge; push Not at hge
      have hz_K : z ∈ K_ε := ⟨Metric.ball_subset_closedBall hz, by rw [Metric.mem_ball, dist_zero_right]; linarith⟩
      linarith [hz₀_le hz_K]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, zero_lt_one, fun z hz _ => ?_⟩
      by_contra hge; push Not at hge
      have hz_K : z ∈ K_ε := ⟨Metric.ball_subset_closedBall hz, by rw [Metric.mem_ball, dist_zero_right]; linarith⟩
      rw [hne] at hz_K; exact hz_K
  have hf4_inj : Function.Injective (fderiv ℝ f_4 0) := by
    let p₀ := att_a.core θ_min
    let ch₀ := chartAt Euc4 p₀
    have hch₀ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) p₀
    let G_ch : Euc4 → Euc4 := e_big ∘ (Ψ_14.toGlobal.homeo 1) ∘ ch₀.symm
    let G_inv : Euc4 → Euc4 := ch₀ ∘ (Ψ_14.toGlobal.homeo 1).symm ∘ e_big.symm
    have hpm_src : Ψ_14.toGlobal.homeo 1 p₀ ∈ e_big.source := by
      rw [hΨ14_one, hθmin_eq]; exact e_big.map_target hxmin_tgt
    have hG_cd : ContDiffAt ℝ ∞ G_ch (ch₀ p₀) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch₀.symm (ch₀ p₀) :=
        (contMDiffOn_symm_of_mem_maximalAtlas hch₀).contMDiffAt
          (ch₀.open_target.mem_nhds (ch₀.map_source (mem_chart_source Euc4 p₀)))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Ψ_14.toGlobal.homeo 1) (ch₀.symm (ch₀ p₀)) :=
        Ψ_14.contMDiff_one.contMDiffAt
      have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e_big (Ψ_14.toGlobal.homeo 1 (ch₀.symm (ch₀ p₀))) :=
        (contMDiffOn_of_mem_maximalAtlas he_big).contMDiffAt
          (e_big.open_source.mem_nhds (by rwa [ch₀.left_inv (mem_chart_source Euc4 p₀)]))
      exact contMDiffAt_iff_contDiffAt.mp (h3.comp (ch₀ p₀) (h2.comp (ch₀ p₀) h1))
    have hGinv_cd : ContDiffAt ℝ ∞ G_inv (G_ch (ch₀ p₀)) := by
      have hGpt : G_ch (ch₀ p₀) = x_min := by
        change e_big (Ψ_14.toGlobal.homeo 1 (ch₀.symm (ch₀ p₀))) = x_min
        rw [ch₀.left_inv (mem_chart_source Euc4 p₀), hΨ14_one, hθmin_eq, e_big.right_inv hxmin_tgt]
      rw [hGpt]
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e_big.symm x_min :=
        (contMDiffOn_symm_of_mem_maximalAtlas he_big).contMDiffAt (e_big.open_target.mem_nhds hxmin_tgt)
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Ψ_14.toGlobal.homeo 1).symm (e_big.symm x_min) :=
        Ψ_14.contMDiff_one_symm.contMDiffAt
      have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch₀ ((Ψ_14.toGlobal.homeo 1).symm (e_big.symm x_min)) :=
        (contMDiffOn_of_mem_maximalAtlas hch₀).contMDiffAt (ch₀.open_source.mem_nhds (by
          rw [← hθmin_eq, ← hΨ14_one, (Ψ_14.toGlobal.homeo 1).symm_apply_apply]; exact mem_chart_source Euc4 p₀))
      exact contMDiffAt_iff_contDiffAt.mp (h3.comp x_min (h2.comp x_min h1))
    have hG_left : (G_inv ∘ G_ch) =ᶠ[𝓝 (ch₀ p₀)] id := by
      have h1 : ∀ᶠ z in 𝓝 (ch₀ p₀), z ∈ ch₀.target := ch₀.open_target.mem_nhds (ch₀.map_source (mem_chart_source Euc4 p₀))
      have h2 : ∀ᶠ z in 𝓝 (ch₀ p₀), Ψ_14.toGlobal.homeo 1 (ch₀.symm z) ∈ e_big.source :=
        ((Ψ_14.toGlobal.homeo 1).continuous.continuousAt.comp
          (ch₀.continuousOn_symm.continuousAt (ch₀.open_target.mem_nhds (ch₀.map_source (mem_chart_source Euc4 p₀))))).eventually
          (by rw [ch₀.left_inv (mem_chart_source Euc4 p₀)]; exact e_big.open_source.mem_nhds hpm_src)
      filter_upwards [h1, h2] with z hz1 hz2
      change ch₀ ((Ψ_14.toGlobal.homeo 1).symm (e_big.symm (e_big (Ψ_14.toGlobal.homeo 1 (ch₀.symm z))))) = z
      rw [e_big.left_inv hz2, (Ψ_14.toGlobal.homeo 1).symm_apply_apply, ch₀.right_inv hz1]
    have hG_inj : Function.Injective (fderiv ℝ G_ch (ch₀ p₀)) := by
      have hcomp := fderiv_comp (ch₀ p₀) (hGinv_cd.differentiableAt (by simp)) (hG_cd.differentiableAt (by simp))
      have hid : fderiv ℝ (G_inv ∘ G_ch) (ch₀ p₀) = ContinuousLinearMap.id ℝ Euc4 := by
        rw [hG_left.fderiv_eq, (hasFDerivAt_id (ch₀ p₀)).fderiv]
      intro a b hEq
      have h1 := congrArg (fderiv ℝ G_inv (G_ch (ch₀ p₀))) hEq
      change ((fderiv ℝ G_inv (G_ch (ch₀ p₀))).comp (fderiv ℝ G_ch (ch₀ p₀))) a =
        ((fderiv ℝ G_inv (G_ch (ch₀ p₀))).comp (fderiv ℝ G_ch (ch₀ p₀))) b at h1
      rw [← hcomp, hid] at h1; exact h1
    let emb2 : Euc 2 →L[ℝ] Euc4 :=
      euc4ProdCLEStep2.symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
    have hemb2_inj : Function.Injective emb2 := fun a b hEq => congrArg Prod.fst (euc4ProdCLEStep2.symm.injective hEq)
    let g : Euc 2 → Euc4 := fun u => euc2ProdToEuc4 (sphereLocalCoord4D θ_min + u, 0)
    have hf4_ev : f_4 =ᶠ[𝓝 (0 : Euc 2)] G_ch ∘ ((ch₀ ∘ annularLocalFramedMap4D att_a θ_min) ∘ g) := by
      have hcont : ContinuousAt (fun u : Euc 2 => annularLocalFramedMap4D att_a θ_min (g u)) 0 :=
        (contMDiffAt_annularLocalFramedMap4D att_a θ_min).continuousAt.comp
          (by change ContinuousAt g 0; exact (euc4ProdCLEStep2.symm.continuous.comp
            ((continuous_const.add continuous_id).prodMk continuous_const)).continuousAt)
      filter_upwards [hcont.eventually (by
        have h0 : annularLocalFramedMap4D att_a θ_min (g 0) = p₀ := by
          change att_a.extMap (sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + 0), 0) = p₀
          rw [add_zero, sphereLocalParam4D_coord, att_a.extMap_eq]; rfl
        rw [h0]; exact ch₀.open_source.mem_nhds (mem_chart_source Euc4 p₀))] with u hu
      change e_big (Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1 (annularLocalFramedMap4D att_a θ_min (g u)))) =
        e_big (Ψ_14.toGlobal.homeo 1 (ch₀.symm (ch₀ (annularLocalFramedMap4D att_a θ_min (g u)))))
      rw [ch₀.left_inv hu, hΨ14_one]
    have hg_fd : HasFDerivAt g emb2 0 := by
      have hsum : g = fun u => euc2ProdToEuc4 (sphereLocalCoord4D θ_min, 0) + emb2 u := by
        ext u; dsimp only [g, emb2]; rw [← map_add]; congr 1; ext <;> simp
      rw [hsum]; exact (hasFDerivAt_const _ 0).add emb2.hasFDerivAt |>.congr_fderiv (by simp)
    have hg0 : g 0 = euc2ProdToEuc4 (sphereLocalCoord4D θ_min, 0) := by simp [g]
    have h0_pt : (ch₀ ∘ annularLocalFramedMap4D att_a θ_min) (g 0) = ch₀ p₀ := by
      change ch₀ (att_a.extMap (sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + 0), 0)) = ch₀ p₀
      rw [add_zero, sphereLocalParam4D_coord, att_a.extMap_eq]; rfl
    have hfd_inner : fderiv ℝ ((ch₀ ∘ annularLocalFramedMap4D att_a θ_min) ∘ g) 0 =
        (fderiv ℝ (ch₀ ∘ annularLocalFramedMap4D att_a θ_min) (g 0)).comp emb2 := by
      have h1 := fderiv_comp 0
        (by rw [hg0]; exact (contDiffAt_chart_annularLocalFramedMap4D att_a θ_min).differentiableAt (by simp))
        hg_fd.differentiableAt
      rw [hg_fd.fderiv] at h1; exact h1
    have hfd_tot : fderiv ℝ f_4 0 = (fderiv ℝ G_ch (ch₀ p₀)).comp
        ((fderiv ℝ (ch₀ ∘ annularLocalFramedMap4D att_a θ_min) (g 0)).comp emb2) := by
      rw [hf4_ev.fderiv_eq, fderiv_comp 0 (by rw [h0_pt]; exact hG_cd.differentiableAt (by simp))
        (((by rw [hg0]; exact (contDiffAt_chart_annularLocalFramedMap4D att_a θ_min).differentiableAt (by simp)) :
          DifferentiableAt ℝ _ (g 0)).comp 0 hg_fd.differentiableAt), h0_pt, hfd_inner]
    rw [hfd_tot]
    exact hG_inj.comp ((by rw [hg0]; exact (ha_reg θ_min).1).comp hemb2_inj)
  -- Find `r_st ≤ 1/32` so `e_big.symm '' closedBall x_min r_st` meets `A_4` ONLY inside `f_4 '' ball 0 r_f`!
  let V_θ : Set SphereS2 := {θ : SphereS2 |
    (if 0 ≤ θ_min.1 2 then -1 / 2 < θ.1 2 else θ.1 2 < 1 / 2) ∧
    sphereLocalInv4D θ_min θ.1 - sphereLocalCoord4D θ_min ∈ Metric.ball (0 : Euc 2) r_f}
  have hVθ_open : IsOpen V_θ := by
    have h1 : IsOpen {θ : SphereS2 | if 0 ≤ θ_min.1 2 then -1 / 2 < θ.1 2 else θ.1 2 < 1 / 2} := by
      split_ifs
      · exact isOpen_Ioi.preimage ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)
      · exact isOpen_Iio.preimage ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)
    have hcont : ContinuousOn (fun θ : SphereS2 => sphereLocalInv4D θ_min θ.1 - sphereLocalCoord4D θ_min)
        {θ : SphereS2 | if 0 ≤ θ_min.1 2 then -1 / 2 < θ.1 2 else θ.1 2 < 1 / 2} := fun θ hθ =>
      (((contDiffAt_sphereLocalInv4D_of_mem (θ := θ_min) (x := θ.1) hθ).continuousAt.comp
        continuous_subtype_val.continuousAt).sub continuousAt_const).continuousWithinAt
    exact hcont.isOpen_inter_preimage h1 Metric.isOpen_ball
  have hθm_Vθ : θ_min ∈ V_θ := ⟨by split_ifs <;> linarith, by rw [sphereLocalInv4D_self, sub_self]; exact Metric.mem_ball_self hrf_pos⟩
  haveI : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have hKfar_cl : IsClosed ((Ψ_drop1.toGlobal.homeo 1 ∘ Ψ_1.toGlobal.homeo 1 ∘ att_a.core) '' V_θᶜ) :=
    (hVθ_open.isClosed_compl.isCompact.image
      ((Ψ_drop1.toGlobal.homeo 1).continuous.comp ((Ψ_1.toGlobal.homeo 1).continuous.comp att_a.core.continuous))).isClosed
  have hxmin_notKfar : e_big.symm x_min ∉ (Ψ_drop1.toGlobal.homeo 1 ∘ Ψ_1.toGlobal.homeo 1 ∘ att_a.core) '' V_θᶜ := by
    rintro ⟨θ, hθ, hEq⟩
    have hθ_eq : θ = θ_min := congrArg Prod.fst (ha_inj ((Ψ_1.toGlobal.homeo 1).injective
      ((Ψ_drop1.toGlobal.homeo 1).injective (hEq.trans hθmin_eq.symm))))
    exact hθ (hθ_eq ▸ hθm_Vθ)
  obtain ⟨r_far4, hrfar4_pos, hrfar4_sub⟩ := Metric.isOpen_iff.mp
    (e_big.continuousOn_symm.isOpen_inter_preimage e_big.open_target hKfar_cl.isOpen_compl) x_min
    ⟨hxmin_tgt, hxmin_notKfar⟩
  let r_st : ℝ := min (1 / 32) (r_far4 / 2)
  have hrst_pos : 0 < r_st := lt_min (by norm_num) (by positivity)
  refine ⟨Φ_drop1, K_drop1, x_min, θ_min, r_f, r_st, hKdrop1_cpt, hKdrop1_sub, hKdrop1_geom, hdrop1_fix,
    hxmin_tr, hxmin_lo, hxmin_hi, hθmin_eq, hA4_min, hrf_pos, hrst_pos, min_le_left _ _,
    hf4_cd, hf4_0, hf4_inj, hf4_min, hf4_horz, hf4_closed,
    fun z hz => ⟨(hf4_good z (Metric.ball_subset_closedBall hz)).1, (hf4_good z (Metric.ball_subset_closedBall hz)).2.1⟩,
    fun x hx hx_dist hxA => ?_⟩
  rcases hxA with ⟨_, ⟨_, ⟨θ, rfl⟩, rfl⟩, hθEq⟩
  have hθ_V : θ ∈ V_θ := by
    by_contra hnot
    have hball_mem : x ∈ Metric.ball x_min r_far4 := by
      rw [Metric.mem_ball, dist_eq_norm]; have : r_st ≤ r_far4 / 2 := min_le_right _ _; linarith
    exact (hrfar4_sub hball_mem).2 ⟨θ, hnot, hθEq⟩
  let z : Euc 2 := sphereLocalInv4D θ_min θ.1 - sphereLocalCoord4D θ_min
  refine ⟨z, hθ_V.2, ?_⟩
  have hparam : sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + z) = θ.1 := by
    dsimp only [z]; rw [add_sub_cancel]; exact sphereLocalParam4D_sphereLocalInv4D θ_min θ.2 hθ_V.1
  have hcore_eq : annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + z) = att_a.core θ := by
    change att_a.extMap (sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + z), 0) = att_a.core θ
    rw [hparam]; exact att_a.extMap_eq θ 0
  change e_big (Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1 (annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + z)))) = x
  rw [hcore_eq, hθEq, e_big.right_inv (by rwa [he_tgt])]

set_option maxHeartbeats 1600000 in
/-- **Theorem B (`exists_push2_in_extendedBelt_4d`)**:
Inside the single extended belt chart `e_big` (`target = beltAnnDomOf R_big`, `2 < y_min < R_big`),
drops `q_min = (0, 0, y_min, 0)` to `(0, 0, 7/4, 0)`, takes the global `x₂`-minimum `x_min`, straightens
while preserving `x_min 2 ≤ x 2`, adjusts orientation via optional `smoothGivensRot4D 0 3 π` (fixing `x 2`),
horizontally centers `(x_min 0, x_min 1, x_min 2, x_min 3) ↦ (0, 0, x_min 2, 0)` (fixing `x 2`),
expands the isolated flat disc radially to `3/32`, and drops `x₀² + x₁² ≤ (1/16)²` down to `x₂ = 13/8` —
supported strictly inside `{x ∈ beltAnnDomOf R_big | x 2 ≥ 5 / 4 ∧ |x 3| ≤ 1 / 4}`! -/
theorem exists_push2_in_extendedBelt_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (att_a : AnnularCInfFramedSphere M ∅)
    (ha_inj : Function.Injective att_a.framing) (ha_reg : att_a.IsRegular)
    (Ψ_1 : ManifoldSmoothIsotopy4D M) (pos : Bool)
    (e_big : OpenPartialHomeomorph M Euc4)
    (he_big : e_big ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {R_big y_min : ℝ} (hy_gt2 : 2 < y_min) (hR_gt : y_min < R_big)
    (he_tgt : e_big.target = beltAnnDomOf R_big)
    (hq_hit : e_big.symm (WithLp.toLp 2 ![0, 0, y_min, 0]) ∈ Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core)
    (hA3_out2 : ∀ x ∈ beltAnnDomOf R_big, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 4 →
      e_big.symm x ∉ Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core)
    (hA3_ray : ∀ y : ℝ, 2 ≤ y → y < y_min →
      e_big.symm (WithLp.toLp 2 ![0, 0, y, 0]) ∉ Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core) :
    let sp : SphereS2 := ⟨WithLp.toLp 2 ![0, 0, -1], by
      change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_three]⟩
    ∃ (Φ_2 : SmoothAmbientIsotopy4D (beltAnnDomOf R_big)) (K_2_euc : Set Euc4)
      (θ_min : SphereS2) (h_cap : Euc 2 → Euc 2),
      IsCompact K_2_euc ∧ K_2_euc ⊆ beltAnnDomOf R_big ∧
      (∀ x ∈ K_2_euc, (5 / 4 : ℝ) ≤ x 2 ∧ |x 3| ≤ 1 / 4) ∧
      (∀ t x, x ∉ K_2_euc → Φ_2.toAmbient.homeo t x = x) ∧
      ContDiffOn ℝ ∞ h_cap (Metric.ball 0 (3 / 32)) ∧
      (∀ u ∈ Metric.closedBall (0 : Euc 2) (1 / 16),
        let p_u := Ψ_1.toGlobal.homeo 1 (att_a.core ⟨sphereLocalParam4D θ_min (h_cap u),
          sphereLocalParam4D_mem_sphere θ_min (h_cap u)⟩)
        (Φ_2.liftToManifold e_big he_big (by rw [he_tgt])).toGlobal.homeo 1 p_u =
          e_big.symm (WithLp.toLp 2 ![u 0, u 1, 13 / 8, 0])) ∧
      (∀ u ∈ Metric.ball (0 : Euc 2) (3 / 256), Function.Bijective (fderiv ℝ h_cap u)) ∧
      (∀ u ∈ Metric.ball (0 : Euc 2) (3 / 256),
        (if 0 ≤ θ_min.1 2 then -1 / 2 < sphereLocalParam4D θ_min (h_cap u) 2
         else sphereLocalParam4D θ_min (h_cap u) 2 < 1 / 2) ∧
        sphereLocalInv4D θ_min (sphereLocalParam4D θ_min (h_cap u)) = h_cap u) ∧
      (0 < LinearMap.det (fderiv ℝ (fun v => sphereLocalInv4D sp (capRayMap v)) 0).toLinearMap *
           LinearMap.det (fderiv ℝ h_cap 0).toLinearMap ↔ pos = true) ∧
      (∀ (θ : SphereS2) (x : Euc4), x ∈ beltAnnDomOf R_big →
        x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ (99 / 64 : ℝ) ^ 2 → |x 3| ≤ Real.pi / 4 →
        (Φ_2.liftToManifold e_big he_big (by rw [he_tgt])).toGlobal.homeo 1
          (Ψ_1.toGlobal.homeo 1 (att_a.core θ)) = e_big.symm x →
        (∃ u ∈ Metric.closedBall (0 : Euc 2) (1 / 16),
          θ.1 = sphereLocalParam4D θ_min (h_cap u) ∧ x = WithLp.toLp 2 ![u 0, u 1, 13 / 8, 0]) ∨
        ((13 / 8 : ℝ) ≤ x 2 ∧ ((1 / 16 : ℝ) ^ 2 < x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 ∨ 105 / 64 < x 2))) := by
  intro sp
  obtain ⟨Φ_drop1, K_drop1, x_min, θ_min, r_f, r_st,
    hKdrop1_cpt, hKdrop1_sub, hKdrop1_geom, hdrop1_fix,
    hxmin_tr, hxmin_lo, hxmin_hi, hθmin_eq, hA4_min,
    hrf_pos, hrst_pos, hrst_le, hf4_cd, hf4_0, hf4_inj, hf4_min, hf4_horz, hf4_closed,
    hf4_good, hA4_near⟩ :=
    exists_push2_drop1_min_4d att_a ha_inj ha_reg Ψ_1 e_big he_big hy_gt2 hR_gt he_tgt hq_hit hA3_out2 hA3_ray
  let Ψ_drop1 : ManifoldSmoothIsotopy4D M := Φ_drop1.liftToManifold e_big he_big (by rw [he_tgt])
  let A_3 : Set M := Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core
  let A_4 : Set M := Ψ_drop1.toGlobal.homeo 1 '' A_3
  let f_4 : Euc 2 → Euc4 := fun z =>
    e_big (Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1
      (annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + z))))
  have hxmin_abs0 : |x_min 0| ≤ 1 / 256 := by
    have : x_min 0 ^ 2 ≤ (1 / 256 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x_min 1), sq_nonneg (x_min 3)]
    rw [← sq_abs] at this; nlinarith [abs_nonneg (x_min 0)]
  have hxmin_abs1 : |x_min 1| ≤ 1 / 256 := by
    have : x_min 1 ^ 2 ≤ (1 / 256 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x_min 0), sq_nonneg (x_min 3)]
    rw [← sq_abs] at this; nlinarith [abs_nonneg (x_min 1)]
  have hxmin_abs3 : |x_min 3| ≤ 1 / 256 := by
    have : x_min 3 ^ 2 ≤ (1 / 256 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x_min 0), sq_nonneg (x_min 1)]
    rw [← sq_abs] at this; nlinarith [abs_nonneg (x_min 3)]
  -- Shared compact support box `K_inner` containing Steps 3–7:
  let K_inner : Set Euc4 := {x : Euc4 | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 4 ∧ 5 / 4 ≤ x 2 ∧ |x 3| ≤ 1 / 4}
  have hKinner_sub : K_inner ⊆ beltAnnDomOf R_big := fun x ⟨h1, h2, h3⟩ =>
    ⟨by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)], by nlinarith, by linarith [Real.two_le_pi]⟩
  have hKinner_cpt : IsCompact K_inner := by
    have hcl : IsClosed K_inner :=
      (isClosed_le ((((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)).add
        ((PiLp.continuous_apply 2 _ 2).pow 2)) continuous_const).inter
      ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 2)).inter
        (isClosed_le (PiLp.continuous_apply 2 _ 3).abs continuous_const))
    refine (isCompact_closedBall (0 : Euc4) 3).of_isClosed_subset hcl fun x ⟨h1, _, h3⟩ => ?_
    rw [mem_closedBall_zero_iff]
    have hsq : ‖x‖ ^ 2 = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + x 3 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]; ring
    have h3s : x 3 ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 3)]
    nlinarith [norm_nonneg x]
  have hball_st_K : Metric.closedBall x_min r_st ⊆ K_inner := fun x hx => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have h0 : |x 0 - x_min 0| ≤ r_st := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (x - x_min) 0).trans hx
    have h1 : |x 1 - x_min 1| ≤ r_st := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (x - x_min) 1).trans hx
    have h2 : |x 2 - x_min 2| ≤ r_st := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (x - x_min) 2).trans hx
    have h3 : |x 3 - x_min 3| ≤ r_st := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (x - x_min) 3).trans hx
    have hx0 : |x 0| ≤ 9 / 256 := by linarith [(abs_le.mp h0).1, (abs_le.mp h0).2, (abs_le.mp hxmin_abs0).1, (abs_le.mp hxmin_abs0).2, abs_le.mpr ⟨by linarith [(abs_le.mp h0).1, (abs_le.mp hxmin_abs0).1], by linarith [(abs_le.mp h0).2, (abs_le.mp hxmin_abs0).2]⟩]
    have hx1 : |x 1| ≤ 9 / 256 := abs_le.mpr ⟨by linarith [(abs_le.mp h1).1, (abs_le.mp hxmin_abs1).1], by linarith [(abs_le.mp h1).2, (abs_le.mp hxmin_abs1).2]⟩
    have hx3 : |x 3| ≤ 9 / 256 := abs_le.mpr ⟨by linarith [(abs_le.mp h3).1, (abs_le.mp hxmin_abs3).1], by linarith [(abs_le.mp h3).2, (abs_le.mp hxmin_abs3).2]⟩
    have hx2_lo : 5 / 4 ≤ x 2 := by linarith [(abs_le.mp h2).1]
    have hx2_hi : x 2 ≤ 57 / 32 := by linarith [(abs_le.mp h2).2]
    have hx0s : x 0 ^ 2 ≤ (9 / 256 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 0)]
    have hx1s : x 1 ^ 2 ≤ (9 / 256 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 1)]
    exact ⟨by nlinarith, hx2_lo, by linarith⟩
  -- Step 3: `x₂`-lower-bound-preserving straightening `Φ_st` at `x_min`!
  obtain ⟨Φ_st, r_fl, r₀, h_st, hr₀_pos, hr₀_lt_fl, hrfl_le_st, hst_out, hhst_cd, hhst0,
    hhst_in, hhst_bij, hst_flat, hst_min⟩ :=
    exists_local_surface_straighten_fix_x2_4d (U := beltAnnDomOf R_big) x_min hrst_pos
      (hball_st_K.trans hKinner_sub) hrf_pos f_4 hf4_cd hf4_0 hf4_inj hf4_min hf4_horz hf4_closed
  have hst_fixK : ∀ t x, x ∉ K_inner → Φ_st.toAmbient.homeo t x = x := fun t x hx =>
    hst_out t x (by by_contra hle; push Not at hle; exact hx (hball_st_K (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))))
  -- Step 4: Optional `smoothGivensRot4D (0 : Fin 4) 3 Real.pi` at `x_min` (radius `r₀ / 2`), FIXING `x 2`!
  let σ : Euc 2 → Euc 2 := fun v => sphereLocalInv4D sp (capRayMap v)
  have hσ_det0_ne : LinearMap.det (fderiv ℝ σ 0).toLinearMap ≠ 0 :=
    LinearMap.det_ne_zero_of_bijective (capRayMap_coord_smooth_and_bijective.2 0 (Metric.mem_ball_self (by norm_num)))
  have hhst_det0_ne : LinearMap.det (fderiv ℝ h_st 0).toLinearMap ≠ 0 :=
    LinearMap.det_ne_zero_of_bijective (hhst_bij 0 (Metric.mem_closedBall_self hr₀_pos.le))
  let useFlip : Bool := decide ((0 < LinearMap.det (fderiv ℝ σ 0).toLinearMap *
    LinearMap.det (fderiv ℝ h_st 0).toLinearMap) ≠ (pos = true))
  have hball_fl_sub : Metric.closedBall x_min (r₀ / 2) ⊆ beltAnnDomOf R_big := fun x hx =>
    hKinner_sub (hball_st_K (Metric.mem_closedBall.mpr (le_trans (Metric.mem_closedBall.mp hx) (by linarith))))
  let Φ_flip : SmoothAmbientIsotopy4D (beltAnnDomOf R_big) :=
    if useFlip then smoothGivensRot4D (by decide : (0 : Fin 4) ≠ 3) Real.pi x_min (r := r₀ / 2) (by positivity) hball_fl_sub
    else SmoothAmbientIsotopy4D.refl (beltAnnDomOf R_big)
  have hflip_fixK : ∀ t x, x ∉ K_inner → Φ_flip.toAmbient.homeo t x = x := fun t x hx => by
    dsimp only [Φ_flip]; split_ifs
    · exact smoothGivensRot4D_apply_outer (by decide) Real.pi x_min (by positivity) hball_fl_sub t x (by
        by_contra hlt; push Not at hlt
        exact hx (hball_st_K (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith))))
    · rfl
  have hflip_x2 : ∀ x, (Φ_flip.toAmbient.homeo 1 x) 2 = x 2 := fun x => by
    dsimp only [Φ_flip]; split_ifs
    · exact smoothGivensRot4D_apply_other (by decide) Real.pi x_min (by positivity) hball_fl_sub 1 x (by decide) (by decide)
    · rfl
  let flip2 : Euc 2 →L[ℝ] Euc 2 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        if i = 0 then -(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) else EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
  have hflip2_det : LinearMap.det flip2.toLinearMap = -1 := by
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    rw [← LinearMap.det_toMatrix b.toBasis, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, flip2, b]
  have hflip2_norm : ∀ u : Euc 2, ‖flip2 u‖ = ‖u‖ := fun u => by
    have hsq : ‖flip2 u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [flip2, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (flip2 u), norm_nonneg u]
  let h_raw : Euc 2 → Euc 2 := fun u => h_st (if useFlip then flip2 u else u)
  let h_1 : Euc 2 → Euc 2 := fun u => sphereLocalCoord4D θ_min + h_raw u
  have hstf_flat : ∀ u ∈ Metric.closedBall (0 : Euc 2) (r₀ / 4),
      (Φ_st.comp Φ_flip).toAmbient.homeo 1 (f_4 (h_raw u)) = x_min + WithLp.toLp 2 ![u 0, u 1, 0, 0] := fun u hu => by
    rw [SmoothAmbientIsotopy4D.comp_apply_one]
    have hnu : ‖u‖ ≤ r₀ / 4 := by simpa using hu
    have hfu_le : ‖(if useFlip then flip2 u else u)‖ ≤ r₀ := by split_ifs; rw [hflip2_norm]; linarith; linarith
    rw [hst_flat _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hfu_le)]
    dsimp only [Φ_flip]; split_ifs with hfl
    · have hnorm_in : ‖(x_min + WithLp.toLp 2 ![(flip2 u) 0, (flip2 u) 1, 0, 0]) - x_min‖ ≤ (r₀ / 2) / 2 := by
        rw [add_sub_cancel_left]
        have hsq : ‖(WithLp.toLp 2 ![(flip2 u) 0, (flip2 u) 1, 0, 0] : Euc4)‖ ^ 2 = ‖u‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [flip2, Real.norm_eq_abs, sq_abs]
        have hEq : ‖(WithLp.toLp 2 ![(flip2 u) 0, (flip2 u) 1, 0, 0] : Euc4)‖ = ‖u‖ := by
          nlinarith [norm_nonneg (WithLp.toLp 2 ![(flip2 u) 0, (flip2 u) 1, 0, 0] : Euc4), norm_nonneg u]
        linarith
      rw [smoothGivensRot4D_apply_inner (by decide) Real.pi x_min (by positivity) hball_fl_sub hnorm_in, add_sub_cancel_left]
      congr 1; ext i; fin_cases i <;> simp [givensRot4D, flip2, Real.cos_pi, Real.sin_pi]
    · rfl
  -- Step 5: 3 horizontal shifts (`dir = 0, 1, 3`) moving `x_min ↦ (0, 0, x_min 2, 0)` while FIXING `x 2`!
  let c_sh0 : Euc4 := WithLp.toLp 2 ![0, x_min 1, x_min 2, x_min 3]
  let c_sh1 : Euc4 := WithLp.toLp 2 ![0, 0, x_min 2, x_min 3]
  let c_sh3 : Euc4 := WithLp.toLp 2 ![0, 0, x_min 2, 0]
  have hsh0_K : {x : Euc4 | (∑ i : Fin 4, if i = (0 : Fin 4) then (0 : ℝ) else (x i - c_sh0 i) ^ 2) ≤ (1 / 16 : ℝ) ^ 2 ∧
      -(1 / 16 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 / 16} ⊆ K_inner := fun x ⟨htr, hlo, hhi⟩ => by
    rw [Fin.sum_univ_four] at htr; simp [c_sh0] at htr
    have hx1 : |x 1 - x_min 1| ≤ 1 / 16 := by
      have : (x 1 - x_min 1) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 2 - x_min 2), sq_nonneg (x 3 - x_min 3)]
      rw [← sq_abs] at this; nlinarith [abs_nonneg (x 1 - x_min 1)]
    have hx2 : |x 2 - x_min 2| ≤ 1 / 16 := by
      have : (x 2 - x_min 2) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 1 - x_min 1), sq_nonneg (x 3 - x_min 3)]
      rw [← sq_abs] at this; nlinarith [abs_nonneg (x 2 - x_min 2)]
    have hx3 : |x 3 - x_min 3| ≤ 1 / 16 := by
      have : (x 3 - x_min 3) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 1 - x_min 1), sq_nonneg (x 2 - x_min 2)]
      rw [← sq_abs] at this; nlinarith [abs_nonneg (x 3 - x_min 3)]
    have hx1a : |x 1| ≤ 17 / 256 := abs_le.mpr ⟨by linarith [(abs_le.mp hx1).1, (abs_le.mp hxmin_abs1).1], by linarith [(abs_le.mp hx1).2, (abs_le.mp hxmin_abs1).2]⟩
    have hx3a : |x 3| ≤ 17 / 256 := abs_le.mpr ⟨by linarith [(abs_le.mp hx3).1, (abs_le.mp hxmin_abs3).1], by linarith [(abs_le.mp hx3).2, (abs_le.mp hxmin_abs3).2]⟩
    have hx0s : x 0 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith
    have hx1s : x 1 ^ 2 ≤ (17 / 256 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 1)]
    exact ⟨by nlinarith [(abs_le.mp hx2).1, (abs_le.mp hx2).2], by linarith [(abs_le.mp hx2).1], by linarith⟩
  have hsh1_K : {x : Euc4 | (∑ i : Fin 4, if i = (1 : Fin 4) then (0 : ℝ) else (x i - c_sh1 i) ^ 2) ≤ (1 / 16 : ℝ) ^ 2 ∧
      -(1 / 16 : ℝ) ≤ x 1 ∧ x 1 ≤ 1 / 16} ⊆ K_inner := fun x ⟨htr, hlo, hhi⟩ => by
    rw [Fin.sum_univ_four] at htr; simp [c_sh1] at htr
    have hx2 : |x 2 - x_min 2| ≤ 1 / 16 := by
      have : (x 2 - x_min 2) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 3 - x_min 3)]
      rw [← sq_abs] at this; nlinarith [abs_nonneg (x 2 - x_min 2)]
    have hx3 : |x 3 - x_min 3| ≤ 1 / 16 := by
      have : (x 3 - x_min 3) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 2 - x_min 2)]
      rw [← sq_abs] at this; nlinarith [abs_nonneg (x 3 - x_min 3)]
    have hx3a : |x 3| ≤ 17 / 256 := abs_le.mpr ⟨by linarith [(abs_le.mp hx3).1, (abs_le.mp hxmin_abs3).1], by linarith [(abs_le.mp hx3).2, (abs_le.mp hxmin_abs3).2]⟩
    have hx0s : x 0 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 2 - x_min 2), sq_nonneg (x 3 - x_min 3)]
    have hx1s : x 1 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith
    exact ⟨by nlinarith [(abs_le.mp hx2).1, (abs_le.mp hx2).2], by linarith [(abs_le.mp hx2).1], by linarith⟩
  have hsh3_K : {x : Euc4 | (∑ i : Fin 4, if i = (3 : Fin 4) then (0 : ℝ) else (x i - c_sh3 i) ^ 2) ≤ (1 / 16 : ℝ) ^ 2 ∧
      -(1 / 16 : ℝ) ≤ x 3 ∧ x 3 ≤ 1 / 16} ⊆ K_inner := fun x ⟨htr, hlo, hhi⟩ => by
    rw [Fin.sum_univ_four] at htr; simp [c_sh3] at htr
    have hx2 : |x 2 - x_min 2| ≤ 1 / 16 := by
      have : (x 2 - x_min 2) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      rw [← sq_abs] at this; nlinarith [abs_nonneg (x 2 - x_min 2)]
    have h01 : x 0 ^ 2 + x 1 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 2 - x_min 2)]
    exact ⟨by nlinarith [(abs_le.mp hx2).1, (abs_le.mp hx2).2], by linarith [(abs_le.mp hx2).1],
      abs_le.mpr ⟨by linarith, by linarith⟩⟩
  obtain ⟨Φ_sh0, hsh0_out, hsh0_push, hsh0_bd⟩ :=
    exists_smoothSlabPush4D (U := beltAnnDomOf R_big) c_sh0 (0 : Fin 4)
      (d := -x_min 0) (a_lo := -(1 / 16)) (a_min := -(1 / 32)) (a_max := 1 / 32) (a_hi := 1 / 16) (R_tr := 1 / 16)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hsh0_K.trans hKinner_sub)
  obtain ⟨Φ_sh1, hsh1_out, hsh1_push, hsh1_bd⟩ :=
    exists_smoothSlabPush4D (U := beltAnnDomOf R_big) c_sh1 (1 : Fin 4)
      (d := -x_min 1) (a_lo := -(1 / 16)) (a_min := -(1 / 32)) (a_max := 1 / 32) (a_hi := 1 / 16) (R_tr := 1 / 16)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hsh1_K.trans hKinner_sub)
  obtain ⟨Φ_sh3, hsh3_out, hsh3_push, hsh3_bd⟩ :=
    exists_smoothSlabPush4D (U := beltAnnDomOf R_big) c_sh3 (3 : Fin 4)
      (d := -x_min 3) (a_lo := -(1 / 16)) (a_min := -(1 / 32)) (a_max := 1 / 32) (a_hi := 1 / 16) (R_tr := 1 / 16)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hsh3_K.trans hKinner_sub)
  have hsh0_fixK : ∀ t x, x ∉ K_inner → Φ_sh0.toAmbient.homeo t x = x := fun t x hx =>
    hsh0_out t x (by by_contra h; push Not at h; exact hx (hsh0_K ⟨h.1, h.2.1, h.2.2⟩))
  have hsh1_fixK : ∀ t x, x ∉ K_inner → Φ_sh1.toAmbient.homeo t x = x := fun t x hx =>
    hsh1_out t x (by by_contra h; push Not at h; exact hx (hsh1_K ⟨h.1, h.2.1, h.2.2⟩))
  have hsh3_fixK : ∀ t x, x ∉ K_inner → Φ_sh3.toAmbient.homeo t x = x := fun t x hx =>
    hsh3_out t x (by by_contra h; push Not at h; exact hx (hsh3_K ⟨h.1, h.2.1, h.2.2⟩))
  -- Combine Steps 3–5 into `Φ_mid` (supported in `K_inner`) and `Φ_16 = Φ_drop1.comp Φ_mid`:
  let Φ_mid : SmoothAmbientIsotopy4D (beltAnnDomOf R_big) :=
    (Φ_st.comp Φ_flip).comp (Φ_sh0.comp (Φ_sh1.comp Φ_sh3))
  let Φ_16 : SmoothAmbientIsotopy4D (beltAnnDomOf R_big) := Φ_drop1.comp Φ_mid
  have hcomp_fix : ∀ (S : Set Euc4) (A B : SmoothAmbientIsotopy4D (beltAnnDomOf R_big)),
      (∀ t x, x ∉ S → A.toAmbient.homeo t x = x) →
      (∀ t x, x ∉ S → B.toAmbient.homeo t x = x) →
      ∀ t x, x ∉ S → (A.comp B).toAmbient.homeo t x = x := fun S A B hA hB t x hx => by
    rw [SmoothAmbientIsotopy4D.comp_apply]; split_ifs
    · exact hA _ x hx
    · rw [hA 1 x hx, hB _ x hx]
  have hmid_fixK : ∀ t x, x ∉ K_inner → Φ_mid.toAmbient.homeo t x = x :=
    hcomp_fix K_inner _ _ (hcomp_fix K_inner _ _ hst_fixK hflip_fixK)
      (hcomp_fix K_inner _ _ hsh0_fixK (hcomp_fix K_inner _ _ hsh1_fixK hsh3_fixK))
  let r_disc : ℝ := min (r₀ / 4) (1 / 256)
  have hrdisc_pos : 0 < r_disc := lt_min (by positivity) (by norm_num)
  have hmid_flat : ∀ u ∈ Metric.closedBall (0 : Euc 2) r_disc,
      Φ_mid.toAmbient.homeo 1 (f_4 (h_raw u)) = WithLp.toLp 2 ![u 0, u 1, x_min 2, 0] := fun u hu => by
    have hnu : ‖u‖ ≤ r_disc := by simpa using hu
    have hu0 : |u 0| ≤ 1 / 256 := by
      have : |u 0| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u 0
      linarith [min_le_right (r₀ / 4) (1 / 256 : ℝ)]
    have hu1 : |u 1| ≤ 1 / 256 := by
      have : |u 1| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u 1
      linarith [min_le_right (r₀ / 4) (1 / 256 : ℝ)]
    have hu0s : u 0 ^ 2 ≤ (1 / 256 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (u 0)]
    have hu1s : u 1 ^ 2 ≤ (1 / 256 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (u 1)]
    rw [SmoothAmbientIsotopy4D.comp_apply_one, SmoothAmbientIsotopy4D.comp_apply_one, SmoothAmbientIsotopy4D.comp_apply_one]
    rw [hstf_flat u (Metric.closedBall_subset_closedBall (min_le_left _ _) hu)]
    let p0 : Euc4 := x_min + WithLp.toLp 2 ![u 0, u 1, 0, 0]
    let p1 : Euc4 := WithLp.toLp 2 ![u 0, x_min 1 + u 1, x_min 2, x_min 3]
    let p2 : Euc4 := WithLp.toLp 2 ![u 0, u 1, x_min 2, x_min 3]
    have hsh0_eq : Φ_sh0.toAmbient.homeo 1 p0 = p1 := by
      have h1 := hsh0_push p0 (by rw [Fin.sum_univ_four]; simp [p0, c_sh0, PiLp.add_apply]; nlinarith)
        (by simp [p0, PiLp.add_apply]; linarith [(abs_le.mp hxmin_abs0).1, (abs_le.mp hu0).1])
        (by simp [p0, PiLp.add_apply]; linarith [(abs_le.mp hxmin_abs0).2, (abs_le.mp hu0).2])
        (by simp [p0, PiLp.add_apply]; linarith [(abs_le.mp hu0).1])
        (by simp [p0, PiLp.add_apply]; linarith [(abs_le.mp hu0).2])
      rw [h1]; ext i; fin_cases i <;> simp [p0, p1, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, Pi.single_apply]
    have hsh1_eq : Φ_sh1.toAmbient.homeo 1 p1 = p2 := by
      have h1 := hsh1_push p1 (by rw [Fin.sum_univ_four]; simp [p1, c_sh1]; nlinarith)
        (by simp [p1]; linarith [(abs_le.mp hxmin_abs1).1, (abs_le.mp hu1).1])
        (by simp [p1]; linarith [(abs_le.mp hxmin_abs1).2, (abs_le.mp hu1).2])
        (by simp [p1]; linarith [(abs_le.mp hu1).1])
        (by simp [p1]; linarith [(abs_le.mp hu1).2])
      rw [h1]; ext i; fin_cases i <;> simp [p1, p2, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, Pi.single_apply]
    have hsh3_eq : Φ_sh3.toAmbient.homeo 1 p2 = WithLp.toLp 2 ![u 0, u 1, x_min 2, 0] := by
      have h1 := hsh3_push p2 (by rw [Fin.sum_univ_four]; simp [p2, c_sh3]; nlinarith)
        (by simp [p2]; linarith [(abs_le.mp hxmin_abs3).1])
        (by simp [p2]; linarith [(abs_le.mp hxmin_abs3).2])
        (by simp [p2]; norm_num) (by simp [p2]; norm_num)
      rw [h1]; ext i; fin_cases i <;> simp [p2, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, Pi.single_apply]
    change Φ_sh3.toAmbient.homeo 1 (Φ_sh1.toAmbient.homeo 1 (Φ_sh0.toAmbient.homeo 1 p0)) = _
    rw [hsh0_eq, hsh1_eq, hsh3_eq]
  -- Helper: `Φ_mid` lifts to `M` and preserves `x_min 2 ≤ x 2` on `A_6 ∩ {x₀²+x₁²+x₂² ≤ 4}`!
  let Ψ_16 : ManifoldSmoothIsotopy4D M := Φ_16.liftToManifold e_big he_big (by rw [he_tgt])
  let A_6 : Set M := Ψ_16.toGlobal.homeo 1 '' A_3
  have hΨ16_eq_mid : ∀ p : M, Ψ_16.toGlobal.homeo 1 p =
      (Φ_mid.liftToManifold e_big he_big (by rw [he_tgt])).toGlobal.homeo 1 (Ψ_drop1.toGlobal.homeo 1 p) := fun p => by
    by_cases hps : p ∈ e_big.source
    · have hx_tgt : e_big p ∈ e_big.target := e_big.map_source hps
      have hdrop_tgt : Φ_drop1.toAmbient.homeo 1 (e_big p) ∈ e_big.target := by
        by_contra hnot
        have hnotK : Φ_drop1.toAmbient.homeo 1 (e_big p) ∉ K_drop1 := fun h => hnot (by rw [he_tgt]; exact hKdrop1_sub h)
        have hfix := hdrop1_fix 1 (Φ_drop1.toAmbient.homeo 1 (e_big p)) hnotK
        have hEq := (Φ_drop1.toAmbient.homeo 1).injective hfix
        exact hnot (hEq ▸ hx_tgt)
      change (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_16.toAmbient).homeo 1 p =
        (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_mid.toAmbient).homeo 1
          ((DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_drop1.toAmbient).homeo 1 p)
      rw [DiffTop.extendIsotopyOfChart_apply_source e_big (by rw [he_tgt]) Φ_16.toAmbient 1 hps,
          DiffTop.extendIsotopyOfChart_apply_source e_big (by rw [he_tgt]) Φ_drop1.toAmbient 1 hps,
          DiffTop.extendIsotopyOfChart_apply_chart e_big (by rw [he_tgt]) Φ_mid.toAmbient 1 hdrop_tgt,
          SmoothAmbientIsotopy4D.comp_apply_one]
    · have h1 := DiffTop.extendIsotopyOfChart_apply_outside e_big (by rw [he_tgt]) Φ_16.toAmbient 1
        fun ⟨x, hx, hxp⟩ => hps (hxp ▸ e_big.map_target (by rwa [he_tgt]))
      have h2 := DiffTop.extendIsotopyOfChart_apply_outside e_big (by rw [he_tgt]) Φ_drop1.toAmbient 1
        fun ⟨x, hx, hxp⟩ => hps (hxp ▸ e_big.map_target (by rwa [he_tgt]))
      have h3 := DiffTop.extendIsotopyOfChart_apply_outside e_big (by rw [he_tgt]) Φ_mid.toAmbient 1
        fun ⟨x, hx, hxp⟩ => hps (hxp ▸ e_big.map_target (by rwa [he_tgt]))
      change (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_16.toAmbient).homeo 1 p =
        (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_mid.toAmbient).homeo 1
          ((DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_drop1.toAmbient).homeo 1 p)
      rw [h1, h2, h3]
  have hA6_min : ∀ x ∈ beltAnnDomOf R_big, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 4 → e_big.symm x ∈ A_6 →
      x_min 2 ≤ x 2 := fun x hx hx4 ⟨p, hp3, hpEq⟩ => by
    rw [hΨ16_eq_mid] at hpEq
    set q := Ψ_drop1.toGlobal.homeo 1 p
    have hq4 : q ∈ A_4 := ⟨p, hp3, rfl⟩
    by_cases hxK : x ∈ K_inner
    · have hpre_in : q ∈ e_big.symm '' K_inner := by
        by_contra hnot
        have hfix : (Φ_mid.liftToManifold e_big he_big (by rw [he_tgt])).toGlobal.homeo 1 q = q := by
          by_cases hqs : q ∈ e_big.source
          · change (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_mid.toAmbient).homeo 1 q = q
            rw [DiffTop.extendIsotopyOfChart_apply_source e_big (by rw [he_tgt]) Φ_mid.toAmbient 1 hqs,
                hmid_fixK 1 (e_big q) (fun h => hnot ⟨e_big q, h, e_big.left_inv hqs⟩), e_big.left_inv hqs]
          · exact DiffTop.extendIsotopyOfChart_apply_outside e_big (by rw [he_tgt]) Φ_mid.toAmbient 1
              fun ⟨y, hy, hyq⟩ => hqs (hyq ▸ e_big.map_target (by rwa [he_tgt]))
        exact hnot ⟨x, hxK, (hfix.symm.trans hpEq).symm⟩
      rcases hpre_in with ⟨x_4, hx4_K, hq_eq⟩
      have hx4_dom : x_4 ∈ beltAnnDomOf R_big := hKinner_sub hx4_K
      have hx4_tgt : x_4 ∈ e_big.target := by rwa [he_tgt]
      have hx_img : Φ_mid.toAmbient.homeo 1 x_4 = x := by
        have h1 : (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_mid.toAmbient).homeo 1 (e_big.symm x_4) =
            e_big.symm (Φ_mid.toAmbient.homeo 1 x_4) :=
          DiffTop.extendIsotopyOfChart_apply_chart e_big (by rw [he_tgt]) Φ_mid.toAmbient 1 hx4_tgt
        have h2 : e_big.symm (Φ_mid.toAmbient.homeo 1 x_4) = e_big.symm x := h1.symm.trans (hq_eq ▸ hpEq)
        have hdom_img : Φ_mid.toAmbient.homeo 1 x_4 ∈ beltAnnDomOf R_big := by
          by_contra hnot
          have hnotK : Φ_mid.toAmbient.homeo 1 x_4 ∉ K_inner := fun h => hnot (hKinner_sub h)
          have hEq := (Φ_mid.toAmbient.homeo 1).injective (hmid_fixK 1 _ hnotK)
          exact hnotK (hEq.symm ▸ hx4_K)
        exact e_big.symm.injOn (by rwa [he_tgt]) (by rwa [he_tgt]) h2
      have hx4_A4 : e_big.symm x_4 ∈ A_4 := hq_eq ▸ hq4
      have hx4_ge : x_min 2 ≤ x_4 2 := hA4_min x_4 hx4_dom hx4_K.1 hx4_A4
      have hst_ge : x_min 2 ≤ (Φ_st.toAmbient.homeo 1 x_4) 2 :=
        hst_min x_4 hx4_ge fun hfl => hA4_near x_4 hx4_dom (by linarith) hx4_A4
      rw [← hx_img]
      change (Φ_sh3.toAmbient.homeo 1 (Φ_sh1.toAmbient.homeo 1 (Φ_sh0.toAmbient.homeo 1
        (Φ_flip.toAmbient.homeo 1 (Φ_st.toAmbient.homeo 1 x_4))))) 2 ≥ x_min 2
      rw [(hsh3_bd _).2.2 2 (by decide), (hsh1_bd _).2.2 2 (by decide), (hsh0_bd _).2.2 2 (by decide), hflip_x2]
      exact hst_ge
    · have hfix_x : (Φ_mid.liftToManifold e_big he_big (by rw [he_tgt])).toGlobal.homeo 1 (e_big.symm x) = e_big.symm x := by
        change (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_mid.toAmbient).homeo 1 (e_big.symm x) = e_big.symm x
        rw [DiffTop.extendIsotopyOfChart_apply_chart e_big (by rw [he_tgt]) Φ_mid.toAmbient 1 (by rwa [he_tgt]),
            hmid_fixK 1 x hxK]
      have hq_eq : q = e_big.symm x :=
        ((Φ_mid.liftToManifold e_big he_big (by rw [he_tgt])).toGlobal.homeo 1).injective (hpEq.trans hfix_x.symm)
      exact hA4_min x hx hx4 (hq_eq ▸ hq4)
  -- Step 6: Isolate the flat disc at `c_sh3 = (0, 0, x_min 2, 0)` and expand from `r_disc'` to `3/32`!
  have hh1_inv : ∃ δ_m > 0, ∀ θ : SphereS2, dist θ θ_min < δ_m →
      ∃ u ∈ Metric.closedBall (0 : Euc 2) r_disc, sphereLocalParam4D θ_min (h_1 u) = θ.1 := by
    have hhraw_cd : ContDiffAt ℝ ∞ h_raw 0 := by
      have h0 : (if useFlip then flip2 0 else (0 : Euc 2)) = 0 := by split_ifs <;> simp
      have hinner : ContDiff ℝ ∞ (fun u : Euc 2 => if useFlip then flip2 u else u) := by
        split_ifs; exact flip2.contDiff; exact contDiff_id
      exact (hhst_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (by rw [h0]; exact Metric.mem_ball_self (by positivity)))).comp
        0 hinner.contDiffAt
    have hhraw_bij : Function.Bijective (fderiv ℝ h_raw 0) := by
      have h0 : (if useFlip then flip2 0 else (0 : Euc 2)) = 0 := by split_ifs <;> simp
      have hinner_d : DifferentiableAt ℝ (fun u : Euc 2 => if useFlip then flip2 u else u) 0 := by
        split_ifs; exact flip2.differentiableAt; exact differentiableAt_id
      have hcomp := fderiv_comp (0 : Euc 2)
        ((hhst_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (by rw [h0]; exact Metric.mem_ball_self (by positivity)))).differentiableAt (by simp))
        hinner_d
      change Function.Bijective (fderiv ℝ (h_st ∘ fun u => if useFlip then flip2 u else u) 0)
      rw [hcomp, h0]
      have hfbij : Function.Bijective (fderiv ℝ (fun u : Euc 2 => if useFlip then flip2 u else u) 0) := by
        split_ifs
        · rw [flip2.fderiv]
          have hinj : Function.Injective flip2 := fun a b hEq => by
            ext i; fin_cases i
            · have := congrArg (fun z : Euc 2 => z 0) hEq; simp [flip2] at this; exact this
            · have := congrArg (fun z : Euc 2 => z 1) hEq; simp [flip2] at this; exact this
          exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
        · rw [fderiv_id]; exact Function.bijective_id
      exact (hhst_bij 0 (Metric.mem_closedBall_self hr₀_pos.le)).comp hfbij
    let Lr : Euc 2 ≃L[ℝ] Euc 2 :=
      (LinearEquiv.ofBijective (fderiv ℝ h_raw 0).toLinearMap hhraw_bij).toContinuousLinearEquiv
    have hfd_r : HasFDerivAt h_raw (Lr : Euc 2 →L[ℝ] Euc 2) 0 := by
      have hEq : (Lr : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ h_raw 0 := ContinuousLinearMap.ext fun _ => rfl
      rw [hEq]; exact (hhraw_cd.differentiableAt (by simp)).hasFDerivAt
    let ph := hhraw_cd.toOpenPartialHomeomorph h_raw hfd_r (by simp)
    have hhraw0 : h_raw 0 = 0 := by dsimp only [h_raw]; split_ifs <;> simp [hhst0]
    have h0_src : (0 : Euc 2) ∈ ph.source := hhraw_cd.mem_toOpenPartialHomeomorph_source hfd_r (by simp)
    have h0_tgt : (0 : Euc 2) ∈ ph.target := by
      have : ph 0 = 0 := hhraw0; rw [← this]; exact ph.map_source h0_src
    let W_v : Set (Euc 2) := ph.target ∩ ph.symm ⁻¹' Metric.ball 0 r_disc
    have hWv_open : IsOpen W_v := ph.continuousOn_symm.isOpen_inter_preimage ph.open_target Metric.isOpen_ball
    have h0_Wv : (0 : Euc 2) ∈ W_v := ⟨h0_tgt, by
      change ph.symm 0 ∈ Metric.ball 0 r_disc
      have : ph 0 = 0 := hhraw0; rw [← this, ph.left_inv h0_src]; exact Metric.mem_ball_self hrdisc_pos⟩
    let H_θ : Set SphereS2 := {θ : SphereS2 | (if 0 ≤ θ_min.1 2 then -1 / 2 < θ.1 2 else θ.1 2 < 1 / 2) ∧
      sphereLocalInv4D θ_min θ.1 - sphereLocalCoord4D θ_min ∈ W_v}
    have hHθ_open : IsOpen H_θ := by
      have h1 : IsOpen {θ : SphereS2 | if 0 ≤ θ_min.1 2 then -1 / 2 < θ.1 2 else θ.1 2 < 1 / 2} := by
        split_ifs
        · exact isOpen_Ioi.preimage ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)
        · exact isOpen_Iio.preimage ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)
      have hcont : ContinuousOn (fun θ : SphereS2 => sphereLocalInv4D θ_min θ.1 - sphereLocalCoord4D θ_min)
          {θ : SphereS2 | if 0 ≤ θ_min.1 2 then -1 / 2 < θ.1 2 else θ.1 2 < 1 / 2} := fun θ hθ =>
        (((contDiffAt_sphereLocalInv4D_of_mem (θ := θ_min) (x := θ.1) hθ).continuousAt.comp
          continuous_subtype_val.continuousAt).sub continuousAt_const).continuousWithinAt
      exact hcont.isOpen_inter_preimage h1 hWv_open
    have hθm_H : θ_min ∈ H_θ := ⟨by split_ifs <;> linarith, by rw [sphereLocalInv4D_self, sub_self]; exact h0_Wv⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hHθ_open θ_min hθm_H
    refine ⟨δ, hδ_pos, fun θ hθ => ?_⟩
    have hH := hδ_sub hθ
    let v := sphereLocalInv4D θ_min θ.1 - sphereLocalCoord4D θ_min
    let u := ph.symm v
    refine ⟨u, Metric.ball_subset_closedBall hH.2.2, ?_⟩
    have hhu : h_raw u = v := ph.right_inv hH.2.1
    have hh1u : h_1 u = sphereLocalInv4D θ_min θ.1 := by dsimp only [h_1]; rw [hhu, add_sub_cancel]
    rw [hh1u]; exact sphereLocalParam4D_sphereLocalInv4D θ_min θ.2 hH.1
  obtain ⟨δ_m, hδm_pos, hδm_spec⟩ := hh1_inv
  have hΨ16_disc : ∀ u ∈ Metric.closedBall (0 : Euc 2) r_disc,
      Ψ_16.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1 (att_a.core
        ⟨sphereLocalParam4D θ_min (h_1 u), sphereLocalParam4D_mem_sphere θ_min (h_1 u)⟩)) =
        e_big.symm (WithLp.toLp 2 ![u 0, u 1, x_min 2, 0]) := fun u hu => by
    rw [hΨ16_eq_mid]
    have hfu_le : ‖(if useFlip then flip2 u else u)‖ ≤ r₀ := by
      have hnu : ‖u‖ ≤ r₀ / 4 := (by simpa using hu : ‖u‖ ≤ r_disc).trans (min_le_left _ _)
      split_ifs; rw [hflip2_norm]; linarith; linarith
    have hz_ball : h_raw u ∈ Metric.ball (0 : Euc 2) r_f :=
      hhst_in _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hfu_le)
    have hcore_eq : att_a.core ⟨sphereLocalParam4D θ_min (h_1 u), sphereLocalParam4D_mem_sphere θ_min (h_1 u)⟩ =
        annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + h_raw u) := (att_a.extMap_eq _ 0).symm
    rw [hcore_eq]
    have hsrc := (hf4_good (h_raw u) hz_ball).1
    change (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_mid.toAmbient).homeo 1 _ = _
    rw [DiffTop.extendIsotopyOfChart_apply_source e_big (by rw [he_tgt]) Φ_mid.toAmbient 1 hsrc]
    change e_big.symm (Φ_mid.toAmbient.homeo 1 (f_4 (h_raw u))) = _
    rw [hmid_flat u hu]
  have hcsh3_dom : c_sh3 ∈ beltAnnDomOf R_big :=
    hKinner_sub ⟨by simp [c_sh3]; nlinarith, by simp [c_sh3]; linarith, by simp [c_sh3]; norm_num⟩
  have hcsh3_tgt : c_sh3 ∈ e_big.target := by rwa [he_tgt]
  have hcsh3_eq : Ψ_16.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1 (att_a.core θ_min)) = e_big.symm c_sh3 := by
    have h0 := hΨ16_disc 0 (Metric.mem_closedBall_self hrdisc_pos.le)
    have hh10 : h_1 0 = sphereLocalCoord4D θ_min := by
      dsimp only [h_1, h_raw]; split_ifs <;> simp [hhst0]
    have hθ0 : (⟨sphereLocalParam4D θ_min (h_1 0), sphereLocalParam4D_mem_sphere θ_min (h_1 0)⟩ : SphereS2) = θ_min :=
      Subtype.ext (by rw [hh10, sphereLocalParam4D_coord])
    rw [hθ0] at h0; exact h0
  haveI : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  let K_far6 : Set SphereS2 := {θ : SphereS2 | δ_m ≤ dist θ θ_min}
  have hKfar6_cl : IsClosed ((Ψ_16.toGlobal.homeo 1 ∘ Ψ_1.toGlobal.homeo 1 ∘ att_a.core) '' K_far6) :=
    ((isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact.image
      ((Ψ_16.toGlobal.homeo 1).continuous.comp ((Ψ_1.toGlobal.homeo 1).continuous.comp att_a.core.continuous))).isClosed
  have hcsh3_notKfar : e_big.symm c_sh3 ∉ (Ψ_16.toGlobal.homeo 1 ∘ Ψ_1.toGlobal.homeo 1 ∘ att_a.core) '' K_far6 := by
    rintro ⟨θ, hθ, hEq⟩
    have hθ_eq : θ = θ_min := congrArg Prod.fst (ha_inj ((Ψ_1.toGlobal.homeo 1).injective
      ((Ψ_16.toGlobal.homeo 1).injective (hEq.trans hcsh3_eq.symm))))
    rw [hθ_eq, dist_self] at hθ; linarith
  obtain ⟨r_far6, hrfar6_pos, hrfar6_sub⟩ := Metric.isOpen_iff.mp
    (e_big.continuousOn_symm.isOpen_inter_preimage e_big.open_target hKfar6_cl.isOpen_compl) c_sh3
    ⟨hcsh3_tgt, hcsh3_notKfar⟩
  let r_disc' : ℝ := min r_disc (r_far6 / 4)
  have hrdisc'_pos : 0 < r_disc' := lt_min hrdisc_pos (by positivity)
  have hrdisc'_le_disc : r_disc' ≤ r_disc := min_le_left _ _
  have hrdisc'_le_256 : r_disc' ≤ 1 / 256 := hrdisc'_le_disc.trans (min_le_right _ _)
  have hrdisc'_le_far : r_disc' ≤ r_far6 / 4 := min_le_right _ _
  have hexp_K : {x : Euc4 | (x 0 - c_sh3 0) ^ 2 + (x 1 - c_sh3 1) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 ∧
      |x 2 - c_sh3 2| ≤ r_disc' / 2 ∧ |x 3 - c_sh3 3| ≤ r_disc' / 2} ⊆ K_inner := fun x ⟨h01, h2, h3⟩ => by
    simp only [c_sh3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero] at h01 h2 h3
    exact ⟨by nlinarith [(abs_le.mp h2).1, (abs_le.mp h2).2], by linarith [(abs_le.mp h2).1], by linarith⟩
  obtain ⟨Φ_exp, hexp_out, hexp_in, hexp_23⟩ :=
    exists_smoothPlanarExpand4D (U := beltAnnDomOf R_big) c_sh3
      (r₀ := r_disc') (r₁ := 3 / 32) (r_out := 1 / 8) (h_z := r_disc' / 2)
      hrdisc'_pos (by linarith) (by norm_num) (by positivity) (hexp_K.trans hKinner_sub)
  have hexp_fixK : ∀ t x, x ∉ K_inner → Φ_exp.toAmbient.homeo t x = x := fun t x hx =>
    hexp_out t x (by by_contra h; push Not at h; exact hx (hexp_K ⟨h.1, h.2.1, h.2.2⟩))
  -- Step 7: Drop `x₂` from `x_min 2` down to `13/8` on `{x₀² + x₁² ≤ (1/16)², |x₃| ≤ r_disc'/8}` via `Φ_drop2`!
  let d₂ : ℝ := 13 / 8 - x_min 2
  have hd₂_neg : d₂ < 0 := by dsimp only [d₂]; linarith
  have hden3 : 0 < (r_disc' / 4) ^ 2 - (r_disc' / 8) ^ 2 := by nlinarith
  have hden01 : (0 : ℝ) < (3 / 32 : ℝ) ^ 2 - (1 / 16 : ℝ) ^ 2 := by norm_num
  let χ₃ : ℝ → ℝ := fun s => 1 - bumpSmooth ((s - (r_disc' / 8) ^ 2) / ((r_disc' / 4) ^ 2 - (r_disc' / 8) ^ 2))
  let χ₀₁ : ℝ → ℝ := fun s => 1 - bumpSmooth ((s - (1 / 16 : ℝ) ^ 2) / ((3 / 32 : ℝ) ^ 2 - (1 / 16 : ℝ) ^ 2))
  have hχ₃_cd : ContDiff ℝ ∞ χ₃ :=
    contDiff_const.sub (contDiff_bumpSmooth.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hχ₀₁_cd : ContDiff ℝ ∞ χ₀₁ :=
    contDiff_const.sub (contDiff_bumpSmooth.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hχ₃_mem : ∀ s, 0 ≤ χ₃ s ∧ χ₃ s ≤ 1 := fun s =>
    ⟨by dsimp only [χ₃]; linarith [bumpSmooth_le_one ((s - (r_disc' / 8) ^ 2) / ((r_disc' / 4) ^ 2 - (r_disc' / 8) ^ 2))],
     by dsimp only [χ₃]; linarith [bumpSmooth_nonneg ((s - (r_disc' / 8) ^ 2) / ((r_disc' / 4) ^ 2 - (r_disc' / 8) ^ 2))]⟩
  have hχ₀₁_mem : ∀ s, 0 ≤ χ₀₁ s ∧ χ₀₁ s ≤ 1 := fun s =>
    ⟨by dsimp only [χ₀₁]; linarith [bumpSmooth_le_one ((s - (1 / 16 : ℝ) ^ 2) / ((3 / 32 : ℝ) ^ 2 - (1 / 16 : ℝ) ^ 2))],
     by dsimp only [χ₀₁]; linarith [bumpSmooth_nonneg ((s - (1 / 16 : ℝ) ^ 2) / ((3 / 32 : ℝ) ^ 2 - (1 / 16 : ℝ) ^ 2))]⟩
  let H₂ : Euc4 → ℝ := fun x => d₂ * χ₃ (x 3 ^ 2) * χ₀₁ (x 0 ^ 2 + x 1 ^ 2)
  have hH₂_cd : ContDiff ℝ ∞ H₂ :=
    (contDiff_const.mul (hχ₃_cd.comp ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.pow 2))).mul
      (hχ₀₁_cd.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.pow 2)))
  have hH₂_indep : ∀ (x : Euc4) (s : ℝ), H₂ (x + s • EuclideanSpace.single (2 : Fin 4) 1) = H₂ x := fun x s => by
    dsimp only [H₂]; simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, Pi.single_apply]
  have hH₂_zero_01 : ∀ x : Euc4, (3 / 32 : ℝ) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 → H₂ x = 0 := fun x hx => by
    dsimp only [H₂, χ₀₁]
    rw [bumpSmooth_eq_one ((one_le_div hden01).mpr (by linarith)), sub_self, mul_zero]
  have hH₂_zero_3 : ∀ x : Euc4, (r_disc' / 4) ^ 2 ≤ x 3 ^ 2 → H₂ x = 0 := fun x hx => by
    dsimp only [H₂, χ₃]
    rw [bumpSmooth_eq_one ((one_le_div hden3).mpr (by linarith)), sub_self, mul_zero, zero_mul]
  have hH₂_supp : ∀ x : Euc4, (1 / 8 : ℝ) ^ 2 ≤ (∑ i : Fin 4, if i = (2 : Fin 4) then (0 : ℝ) else (x i) ^ 2) →
      H₂ x = 0 := fun x hx => by
    rw [Fin.sum_univ_four] at hx; simp at hx
    by_cases h3 : (r_disc' / 4) ^ 2 ≤ x 3 ^ 2
    · exact hH₂_zero_3 x h3
    · push Not at h3; apply hH₂_zero_01 x; nlinarith
  have hdrop2_K : {x : Euc4 | (∑ i : Fin 4, if i = (2 : Fin 4) then (0 : ℝ) else (x i) ^ 2) ≤ (1 / 8 : ℝ) ^ 2 ∧
      103 / 64 ≤ x 2 ∧ x 2 ≤ x_min 2 + r_disc' / 4} ⊆ K_inner := fun x ⟨htr, hlo, hhi⟩ => by
    rw [Fin.sum_univ_four] at htr; simp at htr
    have h01 : x 0 ^ 2 + x 1 ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 3)]
    have h3s : x 3 ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have h3a : |x 3| ≤ 1 / 8 := by rw [← sq_abs] at h3s; nlinarith [abs_nonneg (x 3)]
    exact ⟨by nlinarith, by linarith, by linarith⟩
  obtain ⟨Φ_drop2, hdrop2_push, hdrop2_out, hdrop2_other, hdrop2_bd⟩ :=
    smoothCoordPush4D (U := beltAnnDomOf R_big) (2 : Fin 4)
      (103 / 64) (13 / 8) (x_min 2) (x_min 2 + r_disc' / 4)
      (by norm_num) (by linarith) (by linarith) (1 / 8) (by norm_num)
      (hdrop2_K.trans hKinner_sub) H₂ hH₂_cd hH₂_indep hH₂_supp
  have hdrop2_fixK : ∀ t x, x ∉ K_inner → Φ_drop2.toAmbient.homeo t x = x := fun t x hx =>
    hdrop2_out t x (by by_contra h; push Not at h; exact hx (hdrop2_K ⟨h.1, h.2.1, h.2.2⟩))
  -- Assemble `Φ_2`, `K_2_euc`, and `h_cap`!
  let Φ_2 : SmoothAmbientIsotopy4D (beltAnnDomOf R_big) := Φ_16.comp (Φ_exp.comp Φ_drop2)
  let K_2_euc : Set Euc4 := K_drop1 ∪ K_inner
  let λ_sc : ℝ := r_disc' / (3 / 32)
  have hλ_pos : 0 < λ_sc := by positivity
  let h_cap : Euc 2 → Euc 2 := fun v => h_1 (λ_sc • v)
  have hK2_cpt : IsCompact K_2_euc := hKdrop1_cpt.union hKinner_cpt
  have hK2_sub : K_2_euc ⊆ beltAnnDomOf R_big := Set.union_subset hKdrop1_sub hKinner_sub
  have hK2_geom : ∀ x ∈ K_2_euc, (5 / 4 : ℝ) ≤ x 2 ∧ |x 3| ≤ 1 / 4 := fun x hx =>
    hx.elim (hKdrop1_geom x) (fun h => ⟨h.2.1, h.2.2⟩)
  have hΦ2_fix : ∀ t x, x ∉ K_2_euc → Φ_2.toAmbient.homeo t x = x :=
    hcomp_fix K_2_euc _ _
      (hcomp_fix K_2_euc _ _ (fun t x hx => hdrop1_fix t x fun h => hx (Or.inl h))
        (fun t x hx => hmid_fixK t x fun h => hx (Or.inr h)))
      (hcomp_fix K_2_euc _ _ (fun t x hx => hexp_fixK t x fun h => hx (Or.inr h))
        (fun t x hx => hdrop2_fixK t x fun h => hx (Or.inr h)))
  have hΨ2_eq_comp : ∀ p : M, (Φ_2.liftToManifold e_big he_big (by rw [he_tgt])).toGlobal.homeo 1 p =
      ((Φ_exp.comp Φ_drop2).liftToManifold e_big he_big (by rw [he_tgt])).toGlobal.homeo 1
        (Ψ_16.toGlobal.homeo 1 p) := fun p => by
    by_cases hps : p ∈ e_big.source
    · have hx_tgt : e_big p ∈ e_big.target := e_big.map_source hps
      have h16_tgt : Φ_16.toAmbient.homeo 1 (e_big p) ∈ e_big.target := by
        by_contra hnot
        have hnotK : Φ_16.toAmbient.homeo 1 (e_big p) ∉ K_2_euc := fun h => hnot (by rw [he_tgt]; exact hK2_sub h)
        have hfix := hcomp_fix K_2_euc _ _ (fun t x hx => hdrop1_fix t x fun h => hx (Or.inl h))
          (fun t x hx => hmid_fixK t x fun h => hx (Or.inr h)) 1 _ hnotK
        exact hnot (((Φ_16.toAmbient.homeo 1).injective hfix) ▸ hx_tgt)
      change (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_2.toAmbient).homeo 1 p =
        (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) (Φ_exp.comp Φ_drop2).toAmbient).homeo 1
          ((DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_16.toAmbient).homeo 1 p)
      rw [DiffTop.extendIsotopyOfChart_apply_source e_big (by rw [he_tgt]) Φ_2.toAmbient 1 hps,
          DiffTop.extendIsotopyOfChart_apply_source e_big (by rw [he_tgt]) Φ_16.toAmbient 1 hps,
          DiffTop.extendIsotopyOfChart_apply_chart e_big (by rw [he_tgt]) (Φ_exp.comp Φ_drop2).toAmbient 1 h16_tgt,
          SmoothAmbientIsotopy4D.comp_apply_one]
    · have h1 := DiffTop.extendIsotopyOfChart_apply_outside e_big (by rw [he_tgt]) Φ_2.toAmbient 1
        fun ⟨x, hx, hxp⟩ => hps (hxp ▸ e_big.map_target (by rwa [he_tgt]))
      have h2 := DiffTop.extendIsotopyOfChart_apply_outside e_big (by rw [he_tgt]) Φ_16.toAmbient 1
        fun ⟨x, hx, hxp⟩ => hps (hxp ▸ e_big.map_target (by rwa [he_tgt]))
      have h3 := DiffTop.extendIsotopyOfChart_apply_outside e_big (by rw [he_tgt]) (Φ_exp.comp Φ_drop2).toAmbient 1
        fun ⟨x, hx, hxp⟩ => hps (hxp ▸ e_big.map_target (by rwa [he_tgt]))
      change (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_2.toAmbient).homeo 1 p =
        (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) (Φ_exp.comp Φ_drop2).toAmbient).homeo 1
          ((DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_16.toAmbient).homeo 1 p)
      rw [h1, h2, h3]
  have hlin_cd : ContDiff ℝ ∞ (fun v : Euc 2 => if useFlip then flip2 (λ_sc • v) else λ_sc • v) := by
    split_ifs
    · exact flip2.contDiff.comp (contDiff_const.smul contDiff_id)
    · exact contDiff_const.smul contDiff_id
  have hhcap_cd : ContDiffOn ℝ ∞ h_cap (Metric.ball 0 (3 / 32)) := by
    refine contDiffOn_const.add (hhst_cd.comp hlin_cd.contDiffOn fun v hv => ?_)
    rw [Metric.mem_ball, dist_zero_right] at hv ⊢
    have hsc : ‖λ_sc • v‖ < r_disc' := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hλ_pos]
      dsimp only [λ_sc]; calc (r_disc' / (3 / 32)) * ‖v‖ < (r_disc' / (3 / 32)) * (3 / 32) := by nlinarith
        _ = r_disc' := by ring
    have hrdisc'_lt : r_disc' < 2 * r₀ := by
      have : r_disc' ≤ r₀ / 4 := hrdisc'_le_disc.trans (min_le_left _ _); linarith
    split_ifs
    · rw [hflip2_norm]; linarith
    · linarith
  refine ⟨Φ_2, K_2_euc, θ_min, h_cap, hK2_cpt, hK2_sub, hK2_geom, hΦ2_fix, hhcap_cd, ?_, ?_, ?_, ?_, ?_⟩
  · -- Clause 1: Flat disc `u ∈ closedBall 0 (1/16)` lands on `(u₀, u₁, 13/8, 0)`!
    intro u hu
    have hnu : ‖u‖ ≤ 1 / 16 := by simpa using hu
    have hλu_le : ‖λ_sc • u‖ ≤ r_disc' := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hλ_pos]
      dsimp only [λ_sc]; nlinarith
    have hλu_disc : λ_sc • u ∈ Metric.closedBall (0 : Euc 2) r_disc := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hλu_le.trans hrdisc'_le_disc
    dsimp only
    rw [hΨ2_eq_comp, hΨ16_disc (λ_sc • u) hλu_disc]
    have hpt_dom : WithLp.toLp 2 ![(λ_sc • u) 0, (λ_sc • u) 1, x_min 2, 0] ∈ beltAnnDomOf R_big :=
      hKinner_sub ⟨by
        have hsq : ((λ_sc • u) 0) ^ 2 + ((λ_sc • u) 1) ^ 2 = ‖λ_sc • u‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; nlinarith,
        by simp; linarith, by simp; norm_num⟩
    change (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) (Φ_exp.comp Φ_drop2).toAmbient).homeo 1 _ = _
    rw [DiffTop.extendIsotopyOfChart_apply_chart e_big (by rw [he_tgt]) (Φ_exp.comp Φ_drop2).toAmbient 1 (by rwa [he_tgt]),
        SmoothAmbientIsotopy4D.comp_apply_one]
    have hexp_pt : Φ_exp.toAmbient.homeo 1 (WithLp.toLp 2 ![(λ_sc • u) 0, (λ_sc • u) 1, x_min 2, 0]) =
        WithLp.toLp 2 ![u 0, u 1, x_min 2, 0] := by
      have hsq : ((λ_sc • u) 0) ^ 2 + ((λ_sc • u) 1) ^ 2 ≤ r_disc' ^ 2 := by
        have h1 : ((λ_sc • u) 0) ^ 2 + ((λ_sc • u) 1) ^ 2 = ‖λ_sc • u‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg (λ_sc • u)]
      have h2 := hexp_in ((λ_sc • u) 0) ((λ_sc • u) 1) (x_min 2) 0 hsq
        (by simp [c_sh3]; positivity) (by simp [c_sh3]; positivity)
      have hlhs : WithLp.toLp 2 ![c_sh3 0 + (λ_sc • u) 0, c_sh3 1 + (λ_sc • u) 1, x_min 2, 0] =
          WithLp.toLp 2 ![(λ_sc • u) 0, (λ_sc • u) 1, x_min 2, 0] := by ext i; fin_cases i <;> simp [c_sh3]
      rw [hlhs] at h2; rw [h2]
      ext i; fin_cases i
      · simp [c_sh3, PiLp.smul_apply, smul_eq_mul, λ_sc]; field_simp [hrdisc'_pos.ne']
      · simp [c_sh3, PiLp.smul_apply, smul_eq_mul, λ_sc]; field_simp [hrdisc'_pos.ne']
      · simp
      · simp
    rw [hexp_pt]
    let x_u : Euc4 := WithLp.toLp 2 ![u 0, u 1, x_min 2, 0]
    have hH2_u : H₂ x_u = d₂ := by
      dsimp only [H₂, χ₃, χ₀₁, x_u]
      have h3 : ((0 : ℝ) ^ 2 - (r_disc' / 8) ^ 2) / ((r_disc' / 4) ^ 2 - (r_disc' / 8) ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith) hden3.le
      have h01_sq : u 0 ^ 2 + u 1 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
        have h1 : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg u]
      have h01 : (u 0 ^ 2 + u 1 ^ 2 - (1 / 16 : ℝ) ^ 2) / ((3 / 32 : ℝ) ^ 2 - (1 / 16 : ℝ) ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hden01.le
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [bumpSmooth_eq_zero h3, bumpSmooth_eq_zero h01]; ring
    have hdp := hdrop2_push x_u (fun s hs => by
      rw [hH2_u]; change 13 / 8 ≤ x_min 2 + s * d₂ ∧ x_min 2 + s * d₂ ≤ x_min 2
      dsimp only [d₂]; constructor <;> nlinarith [hs.1, hs.2])
    change e_big.symm (Φ_drop2.toAmbient.homeo 1 x_u) = _
    rw [hdp, hH2_u]; congr 1; ext i; fin_cases i <;>
      simp [x_u, d₂, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, Pi.single_apply]
  · -- Clause 2: `fderiv ℝ h_cap u` is bijective on `Metric.ball 0 (3 / 256)`!
    intro u hu
    have hnu : ‖u‖ < 3 / 256 := by simpa using hu
    let T_lin : Euc 2 →L[ℝ] Euc 2 :=
      if useFlip then flip2.comp (λ_sc • ContinuousLinearMap.id ℝ (Euc 2))
      else λ_sc • ContinuousLinearMap.id ℝ (Euc 2)
    have hT_bij : Function.Bijective T_lin := by
      have hsc_bij : Function.Bijective (λ_sc • ContinuousLinearMap.id ℝ (Euc 2)) := by
        have hinj : Function.Injective (λ_sc • ContinuousLinearMap.id ℝ (Euc 2)) := fun a b hEq =>
          smul_right_injective (Euc 2) hλ_pos.ne' hEq
        exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      dsimp only [T_lin]; split_ifs
      · have hfl_inj : Function.Injective flip2 := fun a b hEq => by
          ext i; fin_cases i
          · have := congrArg (fun z : Euc 2 => z 0) hEq; simp [flip2] at this; exact this
          · have := congrArg (fun z : Euc 2 => z 1) hEq; simp [flip2] at this; exact this
        exact ⟨hfl_inj, LinearMap.injective_iff_surjective.mp hfl_inj⟩ |>.comp hsc_bij
      · exact hsc_bij
    have hTu_le : ‖T_lin u‖ ≤ r₀ := by
      have hsc : ‖λ_sc • u‖ < r_disc' := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hλ_pos]; dsimp only [λ_sc]; nlinarith
      have hdisc_r0 : r_disc' ≤ r₀ / 4 := hrdisc'_le_disc.trans (min_le_left _ _)
      dsimp only [T_lin]; split_ifs
      · change ‖flip2 (λ_sc • u)‖ ≤ r₀; rw [hflip2_norm]; linarith
      · change ‖λ_sc • u‖ ≤ r₀; linarith
    have hhcap_eq : h_cap = fun v => sphereLocalCoord4D θ_min + h_st (T_lin v) := by
      ext v i; dsimp only [h_cap, h_1, h_raw, T_lin]; split_ifs <;> rfl
    rw [hhcap_eq]
    have hfd_hst : DifferentiableAt ℝ h_st (T_lin u) :=
      (hhst_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith))).differentiableAt (by simp)
    have hfd : HasFDerivAt (fun v => sphereLocalCoord4D θ_min + h_st (T_lin v))
        ((fderiv ℝ h_st (T_lin u)).comp T_lin) u := by
      have h1 : HasFDerivAt (fun v => h_st (T_lin v)) ((fderiv ℝ h_st (T_lin u)).comp T_lin) u :=
        hfd_hst.hasFDerivAt.comp u T_lin.hasFDerivAt
      exact ((hasFDerivAt_const _ u).add h1).congr_fderiv (by simp)
    rw [hfd.fderiv]
    exact (hhst_bij (T_lin u) (by simpa [Metric.mem_closedBall, dist_zero_right] using hTu_le)).comp hT_bij
  · -- Clause 3: hemisphere & inverse check on `Metric.ball 0 (3 / 256)`!
    intro u hu
    have hnu : ‖u‖ < 3 / 256 := by simpa using hu
    have hfu_le : ‖(if useFlip then flip2 (λ_sc • u) else λ_sc • u)‖ ≤ r₀ := by
      have hsc : ‖λ_sc • u‖ < r_disc' := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hλ_pos]; dsimp only [λ_sc]; nlinarith
      have hdisc_r0 : r_disc' ≤ r₀ / 4 := hrdisc'_le_disc.trans (min_le_left _ _)
      split_ifs; rw [hflip2_norm]; linarith; linarith
    have hz_ball : h_raw (λ_sc • u) ∈ Metric.ball (0 : Euc 2) r_f :=
      hhst_in _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hfu_le)
    exact ⟨(hf4_good (h_raw (λ_sc • u)) hz_ball).2, sphereLocalInv4D_sphereLocalParam4D_self θ_min (h_cap u)⟩
  · -- Clause 4: determinant sign matches `pos : Bool`!
    let T_lin : Euc 2 →L[ℝ] Euc 2 :=
      if useFlip then flip2.comp (λ_sc • ContinuousLinearMap.id ℝ (Euc 2))
      else λ_sc • ContinuousLinearMap.id ℝ (Euc 2)
    have hhcap_eq : h_cap = fun v => sphereLocalCoord4D θ_min + h_st (T_lin v) := by
      ext v i; dsimp only [h_cap, h_1, h_raw, T_lin]; split_ifs <;> rfl
    have hfd_hst0 : DifferentiableAt ℝ h_st 0 :=
      (hhst_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))).differentiableAt (by simp)
    have hfd0 : fderiv ℝ h_cap 0 = (fderiv ℝ h_st 0).comp T_lin := by
      rw [hhcap_eq]
      have h1 : HasFDerivAt (fun v => h_st (T_lin v)) ((fderiv ℝ h_st 0).comp T_lin) 0 := by
        have h0 : T_lin 0 = 0 := map_zero T_lin
        exact (h0 ▸ hfd_hst0.hasFDerivAt).comp 0 T_lin.hasFDerivAt
      exact ((hasFDerivAt_const _ 0).add h1 |>.congr_fderiv (by simp)).fderiv
    have hdet_sc : LinearMap.det (λ_sc • LinearMap.id (R := ℝ) (M := Euc 2)) = λ_sc ^ 2 := by
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
    have hdet_T : LinearMap.det T_lin.toLinearMap = if useFlip then -(λ_sc ^ 2) else λ_sc ^ 2 := by
      dsimp only [T_lin]; split_ifs
      · change LinearMap.det (flip2.toLinearMap.comp (λ_sc • LinearMap.id)) = _
        rw [LinearMap.det_comp, hflip2_det, hdet_sc]; ring
      · exact hdet_sc
    have hdet_cap : LinearMap.det (fderiv ℝ h_cap 0).toLinearMap =
        LinearMap.det (fderiv ℝ h_st 0).toLinearMap * (if useFlip then -(λ_sc ^ 2) else λ_sc ^ 2) := by
      rw [hfd0]; change LinearMap.det ((fderiv ℝ h_st 0).toLinearMap.comp T_lin.toLinearMap) = _
      rw [LinearMap.det_comp, hdet_T]
    rw [hdet_cap]
    set D : ℝ := LinearMap.det (fderiv ℝ σ 0).toLinearMap * LinearMap.det (fderiv ℝ h_st 0).toLinearMap
    have hD_ne : D ≠ 0 := mul_ne_zero hσ_det0_ne hhst_det0_ne
    have hλ2_pos : 0 < λ_sc ^ 2 := sq_pos_of_pos hλ_pos
    have hprod_eq : LinearMap.det (fderiv ℝ σ 0).toLinearMap *
        (LinearMap.det (fderiv ℝ h_st 0).toLinearMap * (if useFlip then -(λ_sc ^ 2) else λ_sc ^ 2)) =
        D * (if useFlip then -(λ_sc ^ 2) else λ_sc ^ 2) := by ring
    rw [hprod_eq]
    by_cases hfl : useFlip = true
    · rw [if_pos hfl]
      have hne : (0 < D) ≠ (pos = true) := of_decide_eq_true hfl
      cases pos
      · simp only [Bool.false_eq_true, iff_false, not_lt]
        have hD_pos : 0 < D := by by_contra hle; exact hne (propext ⟨fun h => absurd h hle, fun h => Bool.noConfusion h⟩)
        nlinarith
      · simp only [iff_true]
        have hD_neg : D < 0 := lt_of_le_of_ne (not_lt.mp fun hpos => hne (propext ⟨fun _ => rfl, fun _ => hpos⟩)) hD_ne
        nlinarith
    · rw [if_neg hfl]
      have heq : (0 < D) = (pos = true) := by
        have hnot : ¬((0 < D) ≠ (pos = true)) := of_decide_eq_false (Bool.eq_false_iff.mpr hfl)
        exact not_ne_iff.mp hnot
      rw [← heq]
      exact ⟨fun h => by nlinarith, fun h => mul_pos h hλ2_pos⟩
  · -- Clause 5: Global exact dichotomy inside `{x₀² + x₁² + x₂² ≤ (99/64)², |x₃| ≤ π/4}`!
    intro θ x hx hx99 hx3 hHit
    rw [hΨ2_eq_comp] at hHit
    set p_6 := Ψ_16.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1 (att_a.core θ))
    have hp6_A6 : p_6 ∈ A_6 := ⟨Ψ_1.toGlobal.homeo 1 (att_a.core θ), ⟨_, ⟨θ, rfl⟩, rfl⟩, rfl⟩
    -- Pull `x` back through `Φ_drop2` and `Φ_exp`:
    by_cases hxK : x ∈ K_inner
    · have hp6_in : p_6 ∈ e_big.symm '' K_inner := by
        by_contra hnot
        have hfix : ((Φ_exp.comp Φ_drop2).liftToManifold e_big he_big (by rw [he_tgt])).toGlobal.homeo 1 p_6 = p_6 := by
          by_cases hps : p_6 ∈ e_big.source
          · change (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) (Φ_exp.comp Φ_drop2).toAmbient).homeo 1 p_6 = p_6
            rw [DiffTop.extendIsotopyOfChart_apply_source e_big (by rw [he_tgt]) (Φ_exp.comp Φ_drop2).toAmbient 1 hps,
                hcomp_fix K_inner _ _ hexp_fixK hdrop2_fixK 1 (e_big p_6) (fun h => hnot ⟨e_big p_6, h, e_big.left_inv hps⟩),
                e_big.left_inv hps]
          · exact DiffTop.extendIsotopyOfChart_apply_outside e_big (by rw [he_tgt]) (Φ_exp.comp Φ_drop2).toAmbient 1
              fun ⟨y, hy, hyp⟩ => hps (hyp ▸ e_big.map_target (by rwa [he_tgt]))
        exact hnot ⟨x, hxK, (hfix.symm.trans hHit).symm⟩
      rcases hp6_in with ⟨x_6, hx6_K, hp6_eq⟩
      have hx6_dom : x_6 ∈ beltAnnDomOf R_big := hKinner_sub hx6_K
      have hx6_tgt : x_6 ∈ e_big.target := by rwa [he_tgt]
      have hx6_ge : x_min 2 ≤ x_6 2 := hA6_min x_6 hx6_dom hx6_K.1 (hp6_eq ▸ hp6_A6)
      have hx_img : (Φ_exp.comp Φ_drop2).toAmbient.homeo 1 x_6 = x := by
        have h1 : (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) (Φ_exp.comp Φ_drop2).toAmbient).homeo 1 (e_big.symm x_6) =
            e_big.symm ((Φ_exp.comp Φ_drop2).toAmbient.homeo 1 x_6) :=
          DiffTop.extendIsotopyOfChart_apply_chart e_big (by rw [he_tgt]) (Φ_exp.comp Φ_drop2).toAmbient 1 hx6_tgt
        have h2 : e_big.symm ((Φ_exp.comp Φ_drop2).toAmbient.homeo 1 x_6) = e_big.symm x := h1.symm.trans (hp6_eq ▸ hHit)
        have hdom_img : (Φ_exp.comp Φ_drop2).toAmbient.homeo 1 x_6 ∈ beltAnnDomOf R_big := by
          by_contra hnot
          have hnotK : (Φ_exp.comp Φ_drop2).toAmbient.homeo 1 x_6 ∉ K_inner := fun h => hnot (hKinner_sub h)
          have hEq := ((Φ_exp.comp Φ_drop2).toAmbient.homeo 1).injective
            (hcomp_fix K_inner _ _ hexp_fixK hdrop2_fixK 1 _ hnotK)
          exact hnotK (hEq.symm ▸ hx6_K)
        exact e_big.symm.injOn (by rwa [he_tgt]) (by rwa [he_tgt]) h2
      rw [SmoothAmbientIsotopy4D.comp_apply_one] at hx_img
      set x_7 := Φ_exp.toAmbient.homeo 1 x_6
      have hx7_2 : x_7 2 = x_6 2 := (hexp_23 x_6).1
      have hx7_3 : x_7 3 = x_6 3 := (hexp_23 x_6).2
      have hx7_ge : x_min 2 ≤ x_7 2 := hx7_2 ▸ hx6_ge
      have hx_0 : x 0 = x_7 0 := by rw [← hx_img]; exact hdrop2_other x_7 0 (by decide)
      have hx_1 : x 1 = x_7 1 := by rw [← hx_img]; exact hdrop2_other x_7 1 (by decide)
      have hx_3 : x 3 = x_7 3 := by rw [← hx_img]; exact hdrop2_other x_7 3 (by decide)
      have hH2_bd : d₂ ≤ H₂ x_7 ∧ H₂ x_7 ≤ 0 := by
        dsimp only [H₂]
        have h3 := hχ₃_mem (x_7 3 ^ 2)
        have h01 := hχ₀₁_mem (x_7 0 ^ 2 + x_7 1 ^ 2)
        have hmul : 0 ≤ χ₃ (x_7 3 ^ 2) * χ₀₁ (x_7 0 ^ 2 + x_7 1 ^ 2) ∧
            χ₃ (x_7 3 ^ 2) * χ₀₁ (x_7 0 ^ 2 + x_7 1 ^ 2) ≤ 1 := ⟨mul_nonneg h3.1 h01.1, by nlinarith⟩
        constructor <;> nlinarith
      have hx2_ge_138 : (13 / 8 : ℝ) ≤ x 2 := by
        have hbd := (hdrop2_bd x_7).1
        rw [hx_img, min_eq_right hH2_bd.2] at hbd
        dsimp only [d₂] at hH2_bd; linarith
      by_cases hact : x_7 0 ^ 2 + x_7 1 ^ 2 ≤ (3 / 32 : ℝ) ^ 2 ∧ |x_7 3| ≤ r_disc' / 4 ∧ x_7 2 ≤ x_min 2 + r_disc' / 4
      · -- Active region: by 4-line Isolation Lemma, `x_6` lies on the exact flat disc `u ↦ (u₀, u₁, x_min 2, 0)`!
        let u₀ : ℝ := λ_sc * x_7 0
        let u₁ : ℝ := λ_sc * x_7 1
        let x_pre : Euc4 := WithLp.toLp 2 ![u₀, u₁, x_7 2, x_7 3]
        have hu01_sq : u₀ ^ 2 + u₁ ^ 2 ≤ r_disc' ^ 2 := by
          dsimp only [u₀, u₁, λ_sc]
          have : (r_disc' / (3 / 32) * x_7 0) ^ 2 + (r_disc' / (3 / 32) * x_7 1) ^ 2 =
              (r_disc' / (3 / 32)) ^ 2 * (x_7 0 ^ 2 + x_7 1 ^ 2) := by ring
          rw [this]; nlinarith [hact.1, sq_nonneg (r_disc' / (3 / 32))]
        have hexp_pre : Φ_exp.toAmbient.homeo 1 x_pre = x_7 := by
          have h1 := hexp_in u₀ u₁ (x_7 2) (x_7 3) hu01_sq
            (by simp [c_sh3]; rw [abs_le]; constructor <;> linarith)
            (by simp [c_sh3]; linarith [hact.2.1])
          have hlhs : WithLp.toLp 2 ![c_sh3 0 + u₀, c_sh3 1 + u₁, x_7 2, x_7 3] = x_pre := by
            ext i; fin_cases i <;> simp [c_sh3, x_pre]
          rw [hlhs] at h1; rw [h1]
          ext i; fin_cases i
          · simp [c_sh3, u₀, λ_sc]; field_simp [hrdisc'_pos.ne']
          · simp [c_sh3, u₁, λ_sc]; field_simp [hrdisc'_pos.ne']
          · simp
          · simp
        have hx6_eq_pre : x_6 = x_pre := (Φ_exp.toAmbient.homeo 1).injective hexp_pre.symm
        have hx6_ball : x_6 ∈ Metric.ball c_sh3 r_far6 := by
          rw [Metric.mem_ball, dist_eq_norm, hx6_eq_pre]
          have hsq : ‖x_pre - c_sh3‖ ^ 2 = (u₀ ^ 2 + u₁ ^ 2) + (x_7 2 - x_min 2) ^ 2 + x_7 3 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
            simp [x_pre, c_sh3, Real.norm_eq_abs, sq_abs]; ring
          have h2s : (x_7 2 - x_min 2) ^ 2 ≤ (r_disc' / 4) ^ 2 := by nlinarith [hx7_ge, hact.2.2]
          have h3s : x_7 3 ^ 2 ≤ (r_disc' / 4) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x_7 3), hact.2.1]
          have hlt_sq : ‖x_pre - c_sh3‖ ^ 2 < r_far6 ^ 2 := by nlinarith
          nlinarith [norm_nonneg (x_pre - c_sh3)]
        have hθ_near : dist θ θ_min < δ_m := by
          by_contra hge; push Not at hge
          exact (hrfar6_sub hx6_ball).2 ⟨θ, hge, hp6_eq.symm⟩
        obtain ⟨u_1, hu1_disc, hθ_eq_u1⟩ := hδm_spec θ hθ_near
        have hθ_sub : θ = ⟨sphereLocalParam4D θ_min (h_1 u_1), sphereLocalParam4D_mem_sphere θ_min (h_1 u_1)⟩ :=
          Subtype.ext hθ_eq_u1.symm
        have hx6_flat : x_6 = WithLp.toLp 2 ![u_1 0, u_1 1, x_min 2, 0] := by
          have h1 := hΨ16_disc u_1 hu1_disc
          rw [← hθ_sub] at h1
          have h2 : e_big.symm x_6 = e_big.symm (WithLp.toLp 2 ![u_1 0, u_1 1, x_min 2, 0]) := hp6_eq.trans h1
          have hdom_u1 : WithLp.toLp 2 ![u_1 0, u_1 1, x_min 2, 0] ∈ beltAnnDomOf R_big :=
            hKinner_sub ⟨by
              have hnu1 : ‖u_1‖ ≤ 1 / 256 := (by simpa using hu1_disc : ‖u_1‖ ≤ r_disc).trans (min_le_right _ _)
              have hsq : u_1 0 ^ 2 + u_1 1 ^ 2 = ‖u_1‖ ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; nlinarith,
              by simp; linarith, by simp; norm_num⟩
          exact e_big.symm.injOn hx6_tgt (by rwa [he_tgt]) h2
        have hx7_2_eq : x_7 2 = x_min 2 := by rw [hx7_2, hx6_flat]; simp
        have hx7_3_eq : x_7 3 = 0 := by rw [hx7_3, hx6_flat]; simp
        by_cases h16 : x 0 ^ 2 + x 1 ^ 2 ≤ (1 / 16 : ℝ) ^ 2
        · -- Left disjunct: `x = (u₀, u₁, 13/8, 0)` and `θ.1 = sphereLocalParam4D θ_min (h_cap u)`!
          left
          let v : Euc 2 := WithLp.toLp 2 ![x 0, x 1]
          have hv_cl : v ∈ Metric.closedBall (0 : Euc 2) (1 / 16) := by
            rw [Metric.mem_closedBall, dist_zero_right]
            have hsq : ‖v‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v, Real.norm_eq_abs, sq_abs]
            nlinarith [norm_nonneg v]
          have hu1_eq : u_1 = λ_sc • v := by
            ext i; fin_cases i
            · have h0 := congrArg (fun z : Euc4 => z 0) (hx6_flat.symm.trans hx6_eq_pre)
              simpa [x_pre, u₀, v, hx_0, PiLp.smul_apply, smul_eq_mul] using h0
            · have h1 := congrArg (fun z : Euc4 => z 1) (hx6_flat.symm.trans hx6_eq_pre)
              simpa [x_pre, u₁, v, hx_1, PiLp.smul_apply, smul_eq_mul] using h1
          have hH2_x7 : H₂ x_7 = d₂ := by
            dsimp only [H₂, χ₃, χ₀₁]
            rw [hx7_3_eq, ← hx_0, ← hx_1]
            have h3 : ((0 : ℝ) ^ 2 - (r_disc' / 8) ^ 2) / ((r_disc' / 4) ^ 2 - (r_disc' / 8) ^ 2) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by nlinarith) hden3.le
            have h01 : (x 0 ^ 2 + x 1 ^ 2 - (1 / 16 : ℝ) ^ 2) / ((3 / 32 : ℝ) ^ 2 - (1 / 16 : ℝ) ^ 2) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith) hden01.le
            rw [bumpSmooth_eq_zero h3, bumpSmooth_eq_zero h01]; ring
          have hx_eq_drop : x = x_7 + d₂ • EuclideanSpace.single (2 : Fin 4) 1 := by
            rw [← hx_img, ← hH2_x7]
            exact hdrop2_push x_7 (fun s hs => by
              rw [hx7_2_eq, hH2_x7]; dsimp only [d₂]; constructor <;> nlinarith [hs.1, hs.2])
          refine ⟨v, hv_cl, by dsimp only [h_cap]; rw [← hu1_eq, hθ_eq_u1], ?_⟩
          rw [hx_eq_drop]; ext i; fin_cases i
          · simp [v, hx_0, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, Pi.single_apply]
          · simp [v, hx_1, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, Pi.single_apply]
          · simp [hx7_2_eq, d₂, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, Pi.single_apply]
          · simp [hx7_3_eq, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, Pi.single_apply]
        · -- Right disjunct: `(1/16)² < x₀² + x₁² + x₃²` and `13/8 ≤ x 2`!
          push Not at h16
          right; exact ⟨hx2_ge_138, Or.inl (by nlinarith [sq_nonneg (x 3)])⟩
      · -- Outside active region: `Φ_drop2` fixes `x_7`, so `x 2 = x_7 2 ≥ x_min 2 > 111/64 > 105/64`!
        have hx2_eq_x7 : x 2 = x_7 2 := by
          by_cases hhi : x_min 2 + r_disc' / 4 < x_7 2
          · rw [← hx_img, hdrop2_out 1 x_7 (Or.inr (Or.inr hhi))]
          · push Not at hhi
            have hH2_0 : H₂ x_7 = 0 := by
              by_cases h01 : x_7 0 ^ 2 + x_7 1 ^ 2 ≤ (3 / 32 : ℝ) ^ 2
              · have h3_gt : r_disc' / 4 < |x_7 3| := by
                  by_contra h3_le; push Not at h3_le; exact hact ⟨h01, h3_le, hhi⟩
                apply hH₂_zero_3 x_7
                rw [← sq_abs]; nlinarith [abs_nonneg (x_7 3)]
              · push Not at h01; exact hH₂_zero_01 x_7 h01.le
            have hbd := hdrop2_bd x_7
            rw [hx_img, hH2_0, min_self, max_self, add_zero] at hbd
            linarith
        right; exact ⟨by linarith, Or.inr (by linarith)⟩
    · -- `x ∉ K_inner`: `Φ_exp.comp Φ_drop2` fixes `e_big.symm x`, so `e_big.symm x ∈ A_6`, hence `x 2 ≥ x_min 2 > 105/64`!
      have hfix_x : ((Φ_exp.comp Φ_drop2).liftToManifold e_big he_big (by rw [he_tgt])).toGlobal.homeo 1 (e_big.symm x) =
          e_big.symm x := by
        change (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) (Φ_exp.comp Φ_drop2).toAmbient).homeo 1 (e_big.symm x) = e_big.symm x
        rw [DiffTop.extendIsotopyOfChart_apply_chart e_big (by rw [he_tgt]) (Φ_exp.comp Φ_drop2).toAmbient 1 (by rwa [he_tgt]),
            hcomp_fix K_inner _ _ hexp_fixK hdrop2_fixK 1 x hxK]
      have hp6_eq : p_6 = e_big.symm x :=
        (((Φ_exp.comp Φ_drop2).liftToManifold e_big he_big (by rw [he_tgt])).toGlobal.homeo 1).injective
          (hHit.trans hfix_x.symm)
      have hx2_ge : x_min 2 ≤ x 2 := hA6_min x hx (by nlinarith) (hp6_eq ▸ hp6_A6)
      right; exact ⟨by linarith, Or.inr (by linarith)⟩

/-- Changing the second argument of `transverseSign` by ANY `C¹` local diffeomorphism
`T : Euc 2 → Euc 2` (`det(DT(x₂)) ≠ 0`) multiplies `transverseSign` by `sign(det(DT(x₂)))`! -/
lemma transverseSign_comp_right_nonzero_det
    {f₁ f₂ : Euc 2 → Euc4} {T : Euc 2 → Euc 2} {x₁ x₂ : Euc 2}
    (hf₂ : DifferentiableAt ℝ f₂ (T x₂)) (hT : DifferentiableAt ℝ T x₂)
    (hdetT : LinearMap.det (fderiv ℝ T x₂).toLinearMap ≠ 0) :
    transverseSign (show 2 + 2 = 4 by norm_num) f₁ (f₂ ∘ T) x₁ x₂ =
      (if 0 < LinearMap.det (fderiv ℝ T x₂).toLinearMap then (1 : ℤ) else -1) *
        transverseSign (show 2 + 2 = 4 by norm_num) f₁ f₂ x₁ (T x₂) := by
  let blockT : Euc4 →L[ℝ] Euc4 :=
    (inlEuc (show 2 + 2 = 4 by norm_num)).comp (projLeft (show 2 + 2 = 4 by norm_num)) +
    (inrEuc (show 2 + 2 = 4 by norm_num)).comp
      ((fderiv ℝ T x₂).comp (projRight (show 2 + 2 = 4 by norm_num)))
  have htd : transverseDiffMap (show 2 + 2 = 4 by norm_num) f₁ (f₂ ∘ T) x₁ x₂ =
      (transverseDiffMap (show 2 + 2 = 4 by norm_num) f₁ f₂ x₁ (T x₂)).comp blockT := by
    have hfd : fderiv ℝ (f₂ ∘ T) x₂ = (fderiv ℝ f₂ (T x₂)).comp (fderiv ℝ T x₂) :=
      (hf₂.hasFDerivAt.comp x₂ hT.hasFDerivAt).fderiv
    ext z i
    simp [transverseDiffMap, blockT, hfd, projLeft_inlEuc, projRight_inlEuc,
      projLeft_inrEuc, projRight_inrEuc]
  have hdet_block : LinearMap.det blockT.toLinearMap = LinearMap.det (fderiv ℝ T x₂).toLinearMap := by
    let eP : (Euc 2 × Euc 2) ≃ₗ[ℝ] Euc4 := (prodEucEquiv (show 2 + 2 = 4 by norm_num)).toLinearEquiv
    have hconj : blockT.toLinearMap =
        eP.toLinearMap.comp
          ((LinearMap.prodMap (LinearMap.id : Euc 2 →ₗ[ℝ] Euc 2) (fderiv ℝ T x₂).toLinearMap).comp
            eP.symm.toLinearMap) := by
      ext z i
      change (blockT z) i =
        (prodEucEquiv (show 2 + 2 = 4 by norm_num)
          (((prodEucEquiv (show 2 + 2 = 4 by norm_num)).symm z).1,
            fderiv ℝ T x₂ (((prodEucEquiv (show 2 + 2 = 4 by norm_num)).symm z).2))) i
      have hsum : blockT z =
          prodEucEquiv (show 2 + 2 = 4 by norm_num)
            (projLeft (show 2 + 2 = 4 by norm_num) z,
              fderiv ℝ T x₂ (projRight (show 2 + 2 = 4 by norm_num) z)) := by
        dsimp only [blockT, inlEuc, inrEuc]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          add_apply, ← map_add]
        congr 1; apply Prod.ext <;> simp
      rw [hsum]; rfl
    rw [hconj, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, one_mul]
  unfold transverseSign
  rw [htd]
  change (if 0 < LinearMap.det ((transverseDiffMap (show 2 + 2 = 4 by norm_num) f₁ f₂ x₁ (T x₂)).toLinearMap.comp
        blockT.toLinearMap) then (1 : ℤ)
      else if LinearMap.det ((transverseDiffMap (show 2 + 2 = 4 by norm_num) f₁ f₂ x₁ (T x₂)).toLinearMap.comp
        blockT.toLinearMap) < 0 then -1 else 0) = _
  rw [LinearMap.det_comp, hdet_block, mul_comm]
  set a := LinearMap.det (fderiv ℝ T x₂).toLinearMap
  set b := LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) f₁ f₂ x₁ (T x₂)).toLinearMap
  rcases lt_or_gt_of_ne hdetT with ha | ha
  · rw [if_neg (not_lt.mpr ha.le)]
    rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [if_pos (mul_pos_of_neg_of_neg ha hb), if_neg (not_lt.mpr hb.le), if_pos hb]; ring
    · simp
    · rw [if_neg (not_lt.mpr (mul_neg_of_neg_of_pos ha hb).le), if_pos (mul_neg_of_neg_of_pos ha hb), if_pos hb]; ring
  · rw [if_pos ha, one_mul]
    rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [if_neg (not_lt.mpr (mul_neg_of_pos_of_neg ha hb).le), if_pos (mul_neg_of_pos_of_neg ha hb),
          if_neg (not_lt.mpr hb.le), if_pos hb]
    · simp
    · rw [if_pos (mul_pos ha hb), if_pos hb]

set_option maxHeartbeats 800000 in
/-- **Exact Geometry of `Φ_3 := Φ_dent.comp Φ_exp` in `beltEucDom` (`dent_beltExpand_exact_geometry_4d`)**:
Packages `Φ_dent` (`exists_dentIsotopy4D`) followed by `Φ_exp` (`exists_smoothBeltExpand4D`) inside `beltEucDom`,
showing:
1. Supported in `{x₀² + x₁² + x₂² ≤ (99/64)² ∧ |x₃| ≤ π/4}`,
2. Maps the inner cap `(u₀, u₁, 13/8, 0)` (`‖u‖ < 3/256`) onto `((3/2) • capRayMap u, 0)`,
3. Maps the outer skirt (`3/256 ≤ ‖u‖ ≤ 1/16`) and the entire non-dent upper zone (`13/8 ≤ x₂`, `|x₃| ≤ 1/4`)
   into `{3/2 ≤ ‖Y‖ ≤ 99/64, |α| ≤ 1/4, 0 < Y₂}`! -/
lemma dent_beltExpand_exact_geometry_4d :
    ∃ Φ_3 : SmoothAmbientIsotopy4D beltEucDom,
      (∀ t (x : Euc4), ((99 / 64 : ℝ) ^ 2 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ∨ Real.pi / 4 < |x 3|) →
        Φ_3.toAmbient.homeo t x = x) ∧
      (∀ u ∈ Metric.ball (0 : Euc 2) (3 / 256),
        Φ_3.toAmbient.homeo 1 (WithLp.toLp 2 ![u 0, u 1, 13 / 8, 0]) =
          WithLp.toLp 2 ![(3 / 2 : ℝ) * capRayMap u 0, (3 / 2 : ℝ) * capRayMap u 1,
            (3 / 2 : ℝ) * capRayMap u 2, 0]) ∧
      (∀ u ∈ Metric.closedBall (0 : Euc 2) (1 / 16), (3 / 256 : ℝ) ≤ ‖u‖ →
        let y := Φ_3.toAmbient.homeo 1 (WithLp.toLp 2 ![u 0, u 1, 13 / 8, 0])
        (3 / 2 : ℝ) ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 ∧
        y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 ≤ (99 / 64 : ℝ) ^ 2 ∧
        y 3 = 0 ∧ 0 < y 2) ∧
      (∀ x : Euc4, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ (99 / 64 : ℝ) ^ 2 → |x 3| ≤ 1 / 4 →
        (13 / 8 : ℝ) ≤ x 2 → ((1 / 16 : ℝ) ^ 2 < x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 ∨ 105 / 64 < x 2) →
        let y := Φ_3.toAmbient.homeo 1 x
        (3 / 2 : ℝ) ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 ∧
        y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 ≤ (99 / 64 : ℝ) ^ 2 ∧
        y 3 = x 3 ∧ 0 < y 2) := by
  have hU_dent : {x : Euc4 | x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 ∧
      23 / 16 ≤ x 2 ∧ x 2 ≤ 105 / 64} ⊆ beltEucDom := fun x ⟨htr, hlo, hhi⟩ => by
    have h01 : x 0 ^ 2 + x 1 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 3)]
    have h3s : x 3 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have h3a : |x 3| ≤ 1 / 16 := by rw [← sq_abs] at h3s; nlinarith [abs_nonneg (x 3)]
    exact ⟨by nlinarith, by linarith [Real.two_le_pi]⟩
  have hU_exp : {x : Euc4 | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ (99 / 64 : ℝ) ^ 2 ∧ |x 3| ≤ Real.pi / 4} ⊆ beltEucDom :=
    fun x ⟨h1, h2⟩ => ⟨by nlinarith, by linarith [Real.pi_pos]⟩
  obtain ⟨Φ_dent, hdent_out, hdent_flat⟩ := exists_dentIsotopy4D hU_dent
  obtain ⟨Φ_exp, hexp_out, hexp_sph, hexp_ray⟩ := exists_smoothBeltExpand4D hU_exp
  let Φ_3 : SmoothAmbientIsotopy4D beltEucDom := Φ_dent.comp Φ_exp
  have h3_out : ∀ t (x : Euc4), ((99 / 64 : ℝ) ^ 2 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ∨ Real.pi / 4 < |x 3|) →
      Φ_3.toAmbient.homeo t x = x := fun t x hx => by
    have hd : ∀ s, Φ_dent.toAmbient.homeo s x = x := fun s => hdent_out s x (by
      by_contra h; push Not at h
      have h01 : x 0 ^ 2 + x 1 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 3)]
      have h3s : x 3 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have h3a : |x 3| ≤ 1 / 16 := by rw [← sq_abs] at h3s; nlinarith [abs_nonneg (x 3)]
      rcases hx with hx1 | hx2
      · nlinarith [h.2.1, h.2.2]
      · linarith [Real.two_le_pi])
    unfold Φ_3 SmoothAmbientIsotopy4D.comp; dsimp only; split_ifs
    · exact hd _
    · rw [Homeomorph.trans_apply, hd 1]; exact hexp_out _ x hx
  have h3_cap : ∀ u : Euc 2, u 0 ^ 2 + u 1 ^ 2 ≤ (7 / 512 : ℝ) ^ 2 →
      Φ_3.toAmbient.homeo 1 (WithLp.toLp 2 ![u 0, u 1, 13 / 8, 0]) =
        WithLp.toLp 2 ![(3 / 2 : ℝ) * capRayMap u 0, (3 / 2 : ℝ) * capRayMap u 1,
          (3 / 2 : ℝ) * capRayMap u 2, 0] := fun u hu => by
    rw [SmoothAmbientIsotopy4D.comp_apply_one, hdent_flat, dentProfile_on_cap hu]
    let pc : Euc 3 := WithLp.toLp 2 ![0, 0, 47 / 32]
    let s : ℝ := (64 * u 0) ^ 2 + (64 * u 1) ^ 2
    have h1s : 0 ≤ 1 - s := by dsimp only [s]; nlinarith
    let ω : Euc 3 := WithLp.toLp 2 ![64 * u 0, 64 * u 1, -Real.sqrt (1 - s)]
    have hω : ‖ω‖ = 1 := by
      have hsq : ‖ω‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [ω, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs, neg_sq, Real.sq_sqrt h1s]
        dsimp only [s]; ring
      nlinarith [norm_nonneg ω]
    have hrt : Real.sqrt ((1 / 64 : ℝ) ^ 2 - (u 0 ^ 2 + u 1 ^ 2)) = (1 / 64 : ℝ) * Real.sqrt (1 - s) := by
      rw [show (1 / 64 : ℝ) ^ 2 - (u 0 ^ 2 + u 1 ^ 2) = (1 / 64 : ℝ) ^ 2 * (1 - s) by dsimp only [s]; ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have hxin : WithLp.toLp 2 ![u 0, u 1, (47 / 32 : ℝ) - Real.sqrt ((1 / 64 : ℝ) ^ 2 - (u 0 ^ 2 + u 1 ^ 2)), 0] =
        WithLp.toLp 2 ![(pc + (1 / 64 : ℝ) • ω) 0, (pc + (1 / 64 : ℝ) • ω) 1, (pc + (1 / 64 : ℝ) • ω) 2, 0] := by
      ext i; fin_cases i
      · simp [pc, ω, PiLp.add_apply, PiLp.smul_apply]; ring
      · simp [pc, ω, PiLp.add_apply, PiLp.smul_apply]; ring
      · simp [pc, ω, PiLp.add_apply, PiLp.smul_apply, hrt]; ring
      · simp
    rw [hxin, hexp_sph ω hω 0 (by rw [abs_zero]; positivity)]
    ext i; fin_cases i <;> simp [capRayMap, pc, ω, s, PiLp.add_apply, PiLp.smul_apply] <;> ring
  have hnorm_ray_le : ∀ {ω : Euc 3}, ‖ω‖ = 1 → ∀ {r' : ℝ}, 0 ≤ r' → r' ≤ beltRayRadius (99 / 64) (ω 2) →
      let pc : Euc 3 := WithLp.toLp 2 ![0, 0, 47 / 32]
      ‖pc + r' • ω‖ ^ 2 ≤ (99 / 64 : ℝ) ^ 2 := fun {ω} hω {r'} hr'0 hr'le => by
    intro pc
    have hωsq : ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2 = 1 := by
      have := congrArg (fun t : ℝ => t ^ 2) hω
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at this; simpa [Real.norm_eq_abs, sq_abs] using this
    have hsq : ‖pc + r' • ω‖ ^ 2 = (47 / 32 : ℝ) ^ 2 + 2 * (47 / 32) * (ω 2) * r' + r' ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [pc, PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul,
        Real.norm_eq_abs, sq_abs]; nlinarith [hωsq]
    have hsqR := beltRayRadius_sq_eq (R := 99 / 64) (by norm_num) ω hω
    have hsqR' : (47 / 32 : ℝ) ^ 2 + 2 * (47 / 32) * (ω 2) * beltRayRadius (99 / 64) (ω 2) +
        (beltRayRadius (99 / 64) (ω 2)) ^ 2 = (99 / 64 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsqR
      simp only [PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul,
        Real.norm_eq_abs, sq_abs] at hsqR; nlinarith [hωsq, hsqR]
    have hsum : 0 ≤ beltRayRadius (99 / 64) (ω 2) + r' + 2 * (47 / 32) * ω 2 := by
      have hR_def : beltRayRadius (99 / 64) (ω 2) + (47 / 32) * ω 2 =
          Real.sqrt (((47 / 32) * ω 2) ^ 2 + ((99 / 64) ^ 2 - (47 / 32) ^ 2)) := by unfold beltRayRadius; ring
      have h1 : (47 / 32 : ℝ) * |ω 2| ≤ Real.sqrt (((47 / 32) * ω 2) ^ 2 + ((99 / 64) ^ 2 - (47 / 32) ^ 2)) := by
        rw [← Real.sqrt_sq (mul_nonneg (by norm_num) (abs_nonneg (ω 2)))]
        exact Real.sqrt_le_sqrt (by rw [mul_pow, sq_abs]; nlinarith)
      have h2 : -(47 / 32 : ℝ) * ω 2 ≤ (47 / 32) * |ω 2| := by nlinarith [neg_abs_le (ω 2)]
      linarith [hR_def, h1, h2]
    nlinarith [hsq, hsqR', hr'le, hsum]
  have hnorm_in_99 : ∀ {ω : Euc 3}, ‖ω‖ = 1 → ∀ {r : ℝ}, 0 ≤ r →
      ‖WithLp.toLp 2 ![0, 0, 47 / 32] + r • ω‖ ^ 2 ≤ (99 / 64 : ℝ) ^ 2 → r ≤ beltRayRadius (99 / 64) (ω 2) :=
    fun {ω} hω {r} hr0 hle => by
      by_contra hgt; push Not at hgt
      have hωsq : ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2 = 1 := by
        have := congrArg (fun t : ℝ => t ^ 2) hω
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at this; simpa [Real.norm_eq_abs, sq_abs] using this
      have hsq : ‖WithLp.toLp 2 ![0, 0, 47 / 32] + r • ω‖ ^ 2 = (47 / 32 : ℝ) ^ 2 + 2 * (47 / 32) * (ω 2) * r + r ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul,
          Real.norm_eq_abs, sq_abs]; nlinarith [hωsq]
      have hsqR := beltRayRadius_sq_eq (R := 99 / 64) (by norm_num) ω hω
      have hsqR' : (47 / 32 : ℝ) ^ 2 + 2 * (47 / 32) * (ω 2) * beltRayRadius (99 / 64) (ω 2) +
          (beltRayRadius (99 / 64) (ω 2)) ^ 2 = (99 / 64 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsqR
        simp only [PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul,
          Real.norm_eq_abs, sq_abs] at hsqR; nlinarith [hωsq, hsqR]
      have hge0 : 0 < beltRayRadius (99 / 64) (ω 2) + (47 / 32) * ω 2 := by
        have hR_def : beltRayRadius (99 / 64) (ω 2) + (47 / 32) * ω 2 =
            Real.sqrt (((47 / 32) * ω 2) ^ 2 + ((99 / 64) ^ 2 - (47 / 32) ^ 2)) := by unfold beltRayRadius; ring
        rw [hR_def]; exact Real.sqrt_pos.mpr (by nlinarith [sq_nonneg ((47 / 32 : ℝ) * ω 2)])
      nlinarith
  refine ⟨Φ_3, h3_out, ?_, ?_, ?_⟩
  · intro u hu
    have hu_sq : u 0 ^ 2 + u 1 ^ 2 ≤ (7 / 512 : ℝ) ^ 2 := by
      rw [Metric.mem_ball, dist_zero_right] at hu
      have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg u]
    exact h3_cap u hu_sq
  · intro u hu hge
    have hu_sq : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hnu_le : ‖u‖ ≤ 1 / 16 := by simpa using hu
    by_cases hcap : u 0 ^ 2 + u 1 ^ 2 ≤ (7 / 512 : ℝ) ^ 2
    · dsimp only; rw [h3_cap u hcap]
      have hsph := capRayMap_mem_sphere hcap
      have hsq1 : capRayMap u 0 ^ 2 + capRayMap u 1 ^ 2 + capRayMap u 2 ^ 2 = 1 := by
        have h1 := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp hsph)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1; simpa [Real.norm_eq_abs, sq_abs] using h1
      have hz_pos : 0 < capRayMap u 2 := by
        by_contra hle; push Not at hle
        have hlt := capRayMap_norm_lt_of_z_le_zero hcap hle
        nlinarith [hu_sq, hge]
      refine ⟨by simp; nlinarith, by simp; nlinarith, by simp, by simp; linarith⟩
    · push Not at hcap
      dsimp only; rw [SmoothAmbientIsotopy4D.comp_apply_one, hdent_flat]
      let pc : Euc 3 := WithLp.toLp 2 ![0, 0, 47 / 32]
      let d : Euc 3 := WithLp.toLp 2 ![u 0, u 1, dentProfile (u 0) (u 1) - 47 / 32]
      have hd_sq : ‖d‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + (dentProfile (u 0) (u 1) - 47 / 32) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [d, Real.norm_eq_abs, sq_abs]; ring
      have hd_ge : (1 / 64 : ℝ) ≤ ‖d‖ := by
        nlinarith [dentProfile_outside_ball (u 0) (u 1), norm_nonneg d, hd_sq]
      have hd_pos : 0 < ‖d‖ := by linarith
      let ω : Euc 3 := ‖d‖⁻¹ • d
      have hω : ‖ω‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd_pos, inv_mul_cancel₀ hd_pos.ne']
      have hx_eq : WithLp.toLp 2 ![u 0, u 1, dentProfile (u 0) (u 1), 0] =
          WithLp.toLp 2 ![(pc + ‖d‖ • ω) 0, (pc + ‖d‖ • ω) 1, (pc + ‖d‖ • ω) 2, 0] := by
        ext i; fin_cases i
        · simp [pc, ω, d, PiLp.add_apply, PiLp.smul_apply]; field_simp [hd_pos.ne']
        · simp [pc, ω, d, PiLp.add_apply, PiLp.smul_apply]; field_simp [hd_pos.ne']
        · simp [pc, ω, d, PiLp.add_apply, PiLp.smul_apply]; field_simp [hd_pos.ne']; ring
        · simp
      rw [hx_eq]
      obtain ⟨r', hr'1, hr'2, hray⟩ := hexp_ray ω hω ‖d‖ 0 hd_ge (by rw [abs_zero]; positivity)
      rw [hray]
      have hd_in99 : ‖pc + ‖d‖ • ω‖ ^ 2 ≤ (99 / 64 : ℝ) ^ 2 := by
        have hbd := dentProfile_bounds (u 0) (u 1)
        have hY : pc + ‖d‖ • ω = WithLp.toLp 2 ![u 0, u 1, dentProfile (u 0) (u 1)] := by
          ext i; fin_cases i
          · simp [pc, ω, d, PiLp.add_apply, PiLp.smul_apply]; field_simp [hd_pos.ne']
          · simp [pc, ω, d, PiLp.add_apply, PiLp.smul_apply]; field_simp [hd_pos.ne']
          · simp [pc, ω, d, PiLp.add_apply, PiLp.smul_apply]; field_simp [hd_pos.ne']; ring
        rw [hY, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
        nlinarith [hu_sq, hnu_le, hbd.1, hbd.2]
      have hr'_leR : r' ≤ beltRayRadius (99 / 64) (ω 2) :=
        hr'2.trans (max_le (hnorm_in_99 hω hd_pos.le hd_in99) le_rfl)
      have hω2_ge : -(1 / 2 : ℝ) ≤ ω 2 := by
        have hsk := dentProfile_skirt_ge hcap.le
        have hrt_le : Real.sqrt ((1 / 64 : ℝ) ^ 2 - (7 / 512 : ℝ) ^ 2) ≤ 1 / 128 := by
          rw [Real.sqrt_le_iff]; norm_num
        have hd2_ge : -(1 / 128 : ℝ) ≤ d 2 := by change -(1 / 128 : ℝ) ≤ dentProfile (u 0) (u 1) - 47 / 32; linarith
        change -(1 / 2 : ℝ) ≤ ‖d‖⁻¹ * d 2
        rw [show -(1 / 2 : ℝ) = ‖d‖⁻¹ * (-(1 / 2) * ‖d‖) by field_simp [hd_pos.ne']]
        exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hd_pos.le)
      have hguard := beltExpand_y2_pos_of_omega2_ge_neg_half hω hω2_ge hr'1 hr'_leR
      have hsq_y : (pc + r' • ω) 0 ^ 2 + (pc + r' • ω) 1 ^ 2 + (pc + r' • ω) 2 ^ 2 = ‖pc + r' • ω‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]; ring
      have hr'_nn : 0 ≤ r' := le_trans (le_of_lt (beltRayRadius_bounds (by norm_num) (abs_le.mpr ⟨by
        have hωsq : ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2 = 1 := by
          have := congrArg (fun t : ℝ => t ^ 2) hω; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at this
          simpa [Real.norm_eq_abs, sq_abs] using this
        nlinarith [sq_nonneg (ω 0), sq_nonneg (ω 1)], by
        have hωsq : ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2 = 1 := by
          have := congrArg (fun t : ℝ => t ^ 2) hω; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at this
          simpa [Real.norm_eq_abs, sq_abs] using this
        nlinarith [sq_nonneg (ω 0), sq_nonneg (ω 1)]⟩)).1) hr'1
      have hle99 := hnorm_ray_le hω hr'_nn hr'_leR
      refine ⟨by simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]; rw [hsq_y]; nlinarith [hguard.1],
        by simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]; rw [hsq_y]; exact hle99,
        rfl, by simp only [WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; linarith [hguard.2]⟩
  · intro x hx99 hx3 hx2 hnot_dent
    dsimp only; rw [SmoothAmbientIsotopy4D.comp_apply_one]
    have hd_fix : Φ_dent.toAmbient.homeo 1 x = x := hdent_out 1 x (by
      rcases hnot_dent with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr h2))
    rw [hd_fix]
    let pc : Euc 3 := WithLp.toLp 2 ![0, 0, 47 / 32]
    let d : Euc 3 := WithLp.toLp 2 ![x 0, x 1, x 2 - 47 / 32]
    have hd2_ge : (5 / 32 : ℝ) ≤ d 2 := by change (5 / 32 : ℝ) ≤ x 2 - 47 / 32; linarith
    have hd_ge : (1 / 64 : ℝ) ≤ ‖d‖ := by
      have h1 : |d 2| ≤ ‖d‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le d 2
      linarith [(abs_le.mp (le_trans (by linarith [abs_of_nonneg (by linarith : 0 ≤ d 2)] : |d 2| ≤ ‖d‖) le_rfl)).2]
    have hd_pos : 0 < ‖d‖ := by linarith
    let ω : Euc 3 := ‖d‖⁻¹ • d
    have hω : ‖ω‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd_pos, inv_mul_cancel₀ hd_pos.ne']
    have hx_eq : x = WithLp.toLp 2 ![(pc + ‖d‖ • ω) 0, (pc + ‖d‖ • ω) 1, (pc + ‖d‖ • ω) 2, x 3] := by
      ext i; fin_cases i
      · simp [pc, ω, d, PiLp.add_apply, PiLp.smul_apply]; field_simp [hd_pos.ne']
      · simp [pc, ω, d, PiLp.add_apply, PiLp.smul_apply]; field_simp [hd_pos.ne']
      · simp [pc, ω, d, PiLp.add_apply, PiLp.smul_apply]; field_simp [hd_pos.ne']; ring
      · simp
    have hx3_pi : |x 3| ≤ Real.pi / 8 := by linarith [Real.two_le_pi]
    rw [hx_eq]
    obtain ⟨r', hr'1, hr'2, hray⟩ := hexp_ray ω hω ‖d‖ (x 3) hd_ge hx3_pi
    rw [hray]
    have hd_in99 : ‖pc + ‖d‖ • ω‖ ^ 2 ≤ (99 / 64 : ℝ) ^ 2 := by
      have hY : pc + ‖d‖ • ω = WithLp.toLp 2 ![x 0, x 1, x 2] := by
        ext i; fin_cases i
        · simp [pc, ω, d, PiLp.add_apply, PiLp.smul_apply]; field_simp [hd_pos.ne']
        · simp [pc, ω, d, PiLp.add_apply, PiLp.smul_apply]; field_simp [hd_pos.ne']
        · simp [pc, ω, d, PiLp.add_apply, PiLp.smul_apply]; field_simp [hd_pos.ne']; ring
      rw [hY, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simpa [Real.norm_eq_abs, sq_abs] using hx99
    have hr'_leR : r' ≤ beltRayRadius (99 / 64) (ω 2) :=
      hr'2.trans (max_le (hnorm_in_99 hω hd_pos.le hd_in99) le_rfl)
    have hω2_pos : 0 ≤ ω 2 := mul_nonneg (inv_nonneg.mpr hd_pos.le) (by linarith)
    have hguard := beltExpand_y2_pos_of_omega2_ge_neg_half hω (by linarith) hr'1 hr'_leR
    have hsq_y : (pc + r' • ω) 0 ^ 2 + (pc + r' • ω) 1 ^ 2 + (pc + r' • ω) 2 ^ 2 = ‖pc + r' • ω‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]; ring
    have hr'_nn : 0 ≤ r' := le_trans (le_of_lt (beltRayRadius_bounds (by norm_num) (abs_le.mpr ⟨by
      have hωsq : ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2 = 1 := by
        have := congrArg (fun t : ℝ => t ^ 2) hω; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at this
        simpa [Real.norm_eq_abs, sq_abs] using this
      nlinarith [sq_nonneg (ω 0), sq_nonneg (ω 1)], by
      have hωsq : ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2 = 1 := by
        have := congrArg (fun t : ℝ => t ^ 2) hω; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at this
        simpa [Real.norm_eq_abs, sq_abs] using this
      nlinarith [sq_nonneg (ω 0), sq_nonneg (ω 1)]⟩)).1) hr'1
    have hle99 := hnorm_ray_le hω hr'_nn hr'_leR
    refine ⟨by simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]; rw [hsq_y]; nlinarith [hguard.1],
      by simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]; rw [hsq_y]; exact hle99,
      rfl, by simp only [WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; linarith [hguard.2]⟩

/-! ### Exact Locality Lemmas for `reparamUpperHalf_5d`, `shrinkUpperHalf_5d`, & `slideUpperHalf_5d` -/

lemma reparamUpperHalf_5d_H3_eq {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (φ : κ → (unitSphere 3 ≃ₜ unitSphere 3)) (k : κ) (hk : φ k = Homeomorph.refl _) :
    (reparamUpperHalf_5d H φ).hi.H3 k = H.hi.H3 k ∧
    ∀ q : ModelH3, (((reparamUpperHalf_5d H φ).hi.h3Chart k).symm q).1 = ((H.hi.h3Chart k).symm q).1 := by
  refine ⟨rfl, fun q => ?_⟩
  change ((H.hi.h3Chart k).symm (reparamModelH3 (H.hi_r₀_pos k) (φ k) q)).1 = ((H.hi.h3Chart k).symm q).1
  congr 2; rw [hk]
  apply Subtype.ext; apply (modelH3ToDiskCap (H.hi_r₀_pos k)).injective
  rw [reparamModelH3_diskCap]; rfl

lemma shrinkUpperHalf_5d_H3_not_mem {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_idx : Set κ) (ρ : κ → ℝ) (hρ0 : ∀ j, 0 < ρ j) (hρ1 : ∀ j, ρ j ≤ 1 / 2)
    {k : κ} (hk : k ∉ S_idx) :
    (shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1).hi.H3 k = H.hi.H3 k ∧
    ∀ q : ModelH3, (((shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1).hi.h3Chart k).symm q).1 = ((H.hi.h3Chart k).symm q).1 := by
  have hfix : ∀ w ∈ H.hi.H3 k,
      (shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1).hi.H3 k = H.hi.H3 k → True := fun _ _ _ => trivial
  have hΨ_fix : ∀ w ∈ H.hi.H3 k,
      w ∈ (⋃ j : S_idx, embL5UpperHalfOpen H j.1 (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num))ᶜ :=
    fun w hw hmem => by
      rcases mem_iUnion.mp hmem with ⟨j, p, _, hpEq⟩
      exact Set.disjoint_left.mp (embL5UpperHalf_disjoint_H3_ne H (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
        (fun h => hk (h ▸ j.2))) ⟨p, hpEq⟩ hw
  have hchart : ∀ q : ModelH3,
      (((shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1).hi.h3Chart k).symm q).1 = ((H.hi.h3Chart k).symm q).1 := fun q => by
    unfold shrinkUpperHalf_5d pullbackUpperHalf_5d; dsimp only
    rw [blockPasteHomeo_symm_apply_out (hΨ_fix _ ((H.hi.h3Chart k).symm q).2)]; rfl
  refine ⟨?_, hchart⟩
  ext w; constructor
  · intro hw
    have h1 := ((shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1).hi.h3Chart k).symm_apply_apply ⟨w, hw⟩
    have h2 := congrArg Subtype.val h1
    rw [hchart] at h2
    exact h2 ▸ ((H.hi.h3Chart k).symm _).2
  · intro hw
    have h1 : w = (((shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1).hi.h3Chart k).symm (H.hi.h3Chart k ⟨w, hw⟩)).1 := by
      rw [hchart, (H.hi.h3Chart k).symm_apply_apply]
    exact h1 ▸ (((shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1).hi.h3Chart k).symm _).2

lemma shrinkUpperHalf_5d_collarHi_outside {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_idx : Set κ) (ρ : κ → ℝ) (hρ0 : ∀ j, 0 < ρ j) (hρ1 : ∀ j, ρ j ≤ 1 / 2)
    (m₁ : M₁) (s : unitInterval)
    (hout : m₁ ∉ (⋃ j ∈ S_idx, U_top H j) ∨ (1 / 2 : ℝ) ≤ s.1) :
    ((shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1).hi.collarHiHomeo.symm (m₁, s)).1 =
      (H.hi.collarHiHomeo.symm (m₁, s)).1 := by
  have hnotU : (H.hi.collarHiHomeo.symm (m₁, s)).1 ∈
      (⋃ j : S_idx, embL5UpperHalfOpen H j.1 (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num))ᶜ := fun hmem => by
    rcases mem_iUnion.mp hmem with ⟨j, p, ⟨hp1, hp2⟩, hpEq⟩
    by_cases hy1 : 1 ≤ ‖p.1.2‖
    · rw [embL5UpperHalf_on_collar H j.1 (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num) p hy1] at hpEq
      have hpair := H.hi.collarHiHomeo.symm.injective (Subtype.ext hpEq)
      have hm_eq : topSliceUpperHalf H j.1 _ = m₁ := congrArg Prod.fst hpair
      have hs_eq : (1 / 2 : ℝ) * (‖p.1.2‖ - 1) = s.1 := congrArg (fun q : M₁ × unitInterval => q.2.1) hpair
      rcases hout with hm_out | hs_ge
      · exact hm_out (mem_iUnion₂.mpr ⟨j.1, j.2, _, hp1, hm_eq⟩)
      · linarith
    · push Not at hy1
      have hx1 : ‖p.1.1‖ ≤ 1 := by rcases p.2.2.2 with h | h; exact h; linarith
      rw [embL5UpperHalf_on_H3 H j.1 (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num) p ⟨hx1, hy1.le⟩] at hpEq
      obtain ⟨hB, hs0, hm₁_belt⟩ := H.hi_inter_collar_H3 j.1 m₁ s _ hpEq.symm
      rcases hout with hm_out | hs_ge
      · -- Wait: `m₁` is on the belt sphere of `j ∈ S_idx`, which lies INSIDE `U_top H j` (`‖p.1.1‖ = 0 < 2`)!
        have htop0 : m₁ ∈ U_top H j.1 := by
          have hy_pos : 0 < ‖p.1.2‖ := by
            have := (modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos j.1) _).mp hB
            rw [mem_sphere_zero_iff_norm] at this
            have hcap : (modelH3ToDiskCap (H.hi_r₀_pos j.1) _).2.1 = p.1.2 := by
              rw [Equiv.apply_symm_apply]; rfl
            rw [hcap] at this; linarith
          -- Actually `hB` gives `‖p.1.2‖ = 1`, contradicting `hy1 : ‖p.1.2‖ < 1`!!
          have h1 := (modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos j.1) _).mp hB
          rw [mem_sphere_zero_iff_norm] at h1
          have hcap : (modelH3ToDiskCap (H.hi_r₀_pos j.1) _).2.1 = p.1.2 := by
            rw [Equiv.apply_symm_apply]; rfl
          rw [hcap] at h1; linarith
        exact hm_out (mem_iUnion₂.mpr ⟨j.1, j.2, htop0⟩)
      · have : s.1 = 0 := congrArg Subtype.val hs0; linarith
  unfold shrinkUpperHalf_5d pullbackUpperHalf_5d; dsimp only
  rw [blockPasteHomeo_symm_apply_out hnotU]; rfl

lemma slideUpperHalf_5d_H3_not_mem {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (hT_cont : ∀ j, Continuous (T_new j)) (hT_inj : ∀ j, Function.Injective (T_new j))
    (hT_disj : Pairwise (Disjoint on fun j => Set.range (T_new j)))
    (hT_lf : LocallyFinite (fun j => Set.range (T_new j)))
    (hT_inact : ∀ b, b ∉ S_active → T_new b = H.hiTube b)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    (hΦ_tubes : ∀ (j : κ) (hj : j ∈ S_active) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      ∃ hmem : H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H S_active,
        (Φ.homeo 1 ⟨H.hi.botEmb (T_new j q), hmem⟩).1 = H.hi.botEmb (H.hiTube j q))
    {k : κ} (hk : k ∉ S_active) :
    (slideUpperHalf_5d H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_lf hT_inact Φ hΦ_tubes).hi.H3 k =
      H.hi.H3 k ∧
    ∀ q : ModelH3,
      (((slideUpperHalf_5d H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_lf hT_inact Φ hΦ_tubes).hi.h3Chart k).symm q).1 =
        ((H.hi.h3Chart k).symm q).1 := by
  refine ⟨slideUpperHalf_5d_H3_inactive H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_lf hT_inact Φ hΦ_tubes hk,
    fun q => slideUpperHalf_5d_h3Chart_inactive H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_lf hT_inact Φ hΦ_tubes hk q⟩

lemma slideUpperHalf_5d_collarHi_outside {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (hT_cont : ∀ j, Continuous (T_new j)) (hT_inj : ∀ j, Function.Injective (T_new j))
    (hT_disj : Pairwise (Disjoint on fun j => Set.range (T_new j)))
    (hT_lf : LocallyFinite (fun j => Set.range (T_new j)))
    (hT_inact : ∀ b, b ∉ S_active → T_new b = H.hiTube b)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    (hΦ_tubes : ∀ (j : κ) (hj : j ∈ S_active) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      ∃ hmem : H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H S_active,
        (Φ.homeo 1 ⟨H.hi.botEmb (T_new j q), hmem⟩).1 = H.hi.botEmb (H.hiTube j q))
    {m₁ : M₁} (hm₁ : m₁ ∈ (⋃ j ∈ S_active, U_top H j)ᶜ)
    (hΦ_fix : ∀ t : unitInterval,
      Φ.homeo t ⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H S_active hm₁⟩ =
        ⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H S_active hm₁⟩)
    (s : unitInterval) :
    ((slideUpperHalf_5d H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_lf hT_inact Φ hΦ_tubes).hi.collarHiHomeo.symm
      (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1 := by
  have hout : (m₁, s) ∈ slideCollarOutDom H S_active hs₀0 hs₀1 := fun hmem => by
    rcases mem_iUnion₂.mp hmem with ⟨j, hj, hU, _⟩
    exact hm₁ (mem_iUnion₂.mpr ⟨j, hj, hU⟩)
  change (slideCollarHomeo H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj
    (fun j hj q => (hΦ_tubes j hj q).1) Φ (fun j hj q => (hΦ_tubes j hj q).2) (m₁, s)).1 = _
  rw [slideCollarHomeo_apply_out H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj
    (fun j hj q => (hΦ_tubes j hj q).1) Φ (fun j hj q => (hΦ_tubes j hj q).2) hout]
  by_cases hle : s.1 ≤ s₀ / 4
  · rw [slideCollarOutHomeo_apply_le H S_active hs₀0 hs₀1 Φ ⟨(m₁, s), hout⟩ hle hm₁]
    set x₀ : UpperHalfPeeledSlice H S_active :=
      ⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H S_active hm₁⟩
    have hsym : (Φ.homeo 1).symm x₀ = x₀ := (Φ.homeo 1).injective (by rw [(Φ.homeo 1).apply_symm_apply, hΦ_fix 1])
    rw [hsym]
    change (peelCollarHomeo_upperHalf H S_active hs₀0 hs₀1 (Φ.homeo _ x₀, _)).1 = _
    rw [hΦ_fix _, peelCollarHomeo_upperHalf_apply_collar H S_active hs₀0 hs₀1 hm₁]
    congr 2; apply Prod.ext rfl (Subtype.ext (by change s₀ * (s.1 / s₀) = s.1; exact mul_div_cancel₀ s.1 hs₀0.ne'))
  · exact slideCollarOutHomeo_apply_gt H S_active hs₀0 hs₀1 Φ ⟨(m₁, s), hout⟩ hle


end Part3NeckSlideGeometry

end Poincare4DModern.Outer
