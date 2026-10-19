import WhiteheadSpanningDiskTube

/-!
# Constant-angle slices of the actual Whitehead tube (descendant-stage obligation, first piece)

Handoff 11 (`c188cdec`) fixed the convention: the stage frame is `stageT = univ ×ˢ closedBall 0 2 ⊆ Angle × ℂ`, the
ACTUAL (unrotated) chart `Φ = tubeChart`, the stages `tubeStage 0 = stageT`, `tubeStage (n+1) = Φ '' tubeStage n`, and
the hatched disk A is `Φ '' ({cA} ×ˢ closedBall 0 2)`. This file proves:

* `tubeChart_mapsTo_stageT`, `tubeStage_succ_subset`: the stages are nested;
* the exact angles of the four pieces: arcs `ΘI σ`, `ΘIII σ`, both in `(θB, 2π + θA)`, hook A in
  `θA + [0, 33/4096]` (`tubeChart_hookA_angle`), hook B in `θB - [0, 33/4096]` (`tubeChart_hookB_angle`);
* `slice_generic`: for `θA + 33/4096 < θ₀ < 2π + θB - 33/4096` the slice `Φ '' stageT ∩ {x | x.1 = θ₀}` is EXACTLY the
  two meridian disks at the arc parameters `(θ₀ + 3π - 3/4)/4` and `(9π - 3/4 - θ₀)/4`;
* `hatchA_inter_stage`: hatched disk A meets the next stage in exactly two meridian disks, at the parameters
  `9π/8 - 15/64` and `15π/8 - 9/64` (which are again generic, `hatchA_children_generic`).

The hook classes (`θ₀` in a hook range: a non-meridional component) and the clasp class (four meridian disks) are not
treated here; the interval-certified depth-7/depth-4 hook witnesses of handoff 11 remain script evidence.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Real

/-- The stage frame: the standard solid torus of normal radius `2`. -/
def stageT : Set (Real.Angle × ℂ) := univ ×ˢ closedBall (0 : ℂ) 2

/-- The actual (unrotated) self-similar stages. -/
def tubeStage : ℕ → Set (Real.Angle × ℂ)
  | 0 => stageT
  | n + 1 => tubeChart '' tubeStage n

theorem ΘI_mem {σ : ℝ} (h1 : sW4 < σ) (h2 : σ < sW1) : -(15 / 128) < ΘI σ ∧ ΘI σ < 2 * π + 15 / 128 := by
  have e1 := ΘI_sW4; have e2 := ΘI_sW1; unfold θB at e1; unfold θA at e2; rw [← e1, ← e2]; unfold ΘI; constructor <;> linarith

theorem ΘIII_mem {σ : ℝ} (h1 : sW2 < σ) (h2 : σ < sW3) : -(15 / 128) < ΘIII σ ∧ ΘIII σ < 2 * π + 15 / 128 := by
  have e1 := ΘIII_sW3; have e2 := ΘIII_sW2; unfold θB at e1; unfold θA at e2; rw [← e1, ← e2]; unfold ΘIII
  constructor <;> linarith

theorem tubeChart_arcI_fst {σ : ℝ} (h1 : sW4 < σ) (h2 : σ < sW1) (ζ : ℂ) :
    (tubeChart ((σ : Real.Angle), ζ)).1 = (ΘI σ : Real.Angle) := by
  rw [tubeChart_arcI h1 h2]; rfl

theorem tubeChart_arcIII_fst {σ : ℝ} (h1 : sW2 < σ) (h2 : σ < sW3) (ζ : ℂ) :
    (tubeChart ((σ : Real.Angle), ζ)).1 = (ΘIII σ : Real.Angle) := by
  rw [tubeChart_arcIII h1 h2]; rfl

/-- The hook offset `wtε (1/4 + wtr Re ζ) cos φ` lies in `[0, 33/4096]` on the normal disk of radius `2`. -/
theorem hook_offset_mem {ζ : ℂ} (hζ : ‖ζ‖ ≤ 2) {φ : ℝ} (h1 : -(π / 2) ≤ φ) (h2 : φ ≤ π / 2) :
    0 ≤ wtε * ((1 / 4 + wtr * ζ.re) * Real.cos φ) ∧ wtε * ((1 / 4 + wtr * ζ.re) * Real.cos φ) ≤ 33 / 4096 := by
  have hc0 := Real.cos_nonneg_of_neg_pi_div_two_le_of_le h1 h2
  have hc1 := Real.cos_le_one φ
  have hre : |ζ.re| ≤ 2 := (Complex.abs_re_le_norm ζ).trans hζ
  obtain ⟨hr1, hr2⟩ := abs_le.1 hre
  have hd0 : 0 ≤ 1 / 4 + wtr * ζ.re := by unfold wtr; linarith
  have hd1 : 1 / 4 + wtr * ζ.re ≤ 1 / 4 + 2 / 256 := by unfold wtr; linarith
  constructor
  · unfold wtε; positivity
  · have : (1 / 4 + wtr * ζ.re) * Real.cos φ ≤ 1 / 4 + 2 / 256 :=
      (mul_le_of_le_one_right hd0 hc1).trans hd1
    unfold wtε; nlinarith

/-- The angle of a hook-A point: `θA` plus an offset in `[0, 33/4096]`. -/
theorem tubeChart_hookA_angle {σ : ℝ} (h1 : sW1 ≤ σ) (h2 : σ ≤ sW2) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 2) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ 33 / 4096 ∧ (tubeChart ((σ : Real.Angle), ζ)).1 = ((15 / 128 + δ : ℝ) : Real.Angle) := by
  obtain ⟨hφ1, hφ2⟩ := φA_mem h1 h2
  obtain ⟨hδ0, hδ1⟩ := hook_offset_mem hζ hφ1 hφ2
  refine ⟨_, hδ0, hδ1, ?_⟩
  rw [tubeChart_hookA h1 h2, Real.Angle.coe_add]
  rfl

/-- The angle of a hook-B point: `θB` minus an offset in `[0, 33/4096]`. -/
theorem tubeChart_hookB_angle {σ : ℝ} (h1 : sW3 ≤ σ) (h2 : σ ≤ sW4 + 2 * π) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 2) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ 33 / 4096 ∧
      (tubeChart ((σ : Real.Angle), ζ)).1 = ((-(15 / 128) - δ : ℝ) : Real.Angle) := by
  obtain ⟨hφ1, hφ2⟩ := φB_mem h1 h2
  obtain ⟨hδ0, hδ1⟩ := hook_offset_mem hζ hφ1 hφ2
  refine ⟨_, hδ0, hδ1, ?_⟩
  rw [tubeChart_hookB h1 h2]
  show (θB : Real.Angle) + ((-wtε * ((1 / 4 + wtr * ζ.re) * Real.cos (φB σ)) : ℝ) : Real.Angle) = _
  rw [← Real.Angle.coe_add]
  congr 1
  unfold θB; ring

/-- The four pieces in terms of `σ = sOf u`. -/
theorem sOf_cases (u : Real.Angle) :
    (sW4 < sOf u ∧ sOf u < sW1) ∨ (sW1 ≤ sOf u ∧ sOf u ≤ sW2) ∨ (sW2 < sOf u ∧ sOf u < sW3) ∨
      (sW3 ≤ sOf u ∧ sOf u ≤ sW4 + 2 * π) := by
  obtain ⟨h1, h2⟩ := sOf_mem u
  rcases lt_or_ge (sOf u) sW1 with a | a
  · exact Or.inl ⟨h1, a⟩
  rcases le_or_gt (sOf u) sW2 with b | b
  · exact Or.inr (Or.inl ⟨a, b⟩)
  rcases lt_or_ge (sOf u) sW3 with c | c
  · exact Or.inr (Or.inr (Or.inl ⟨b, c⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨c, h2⟩))

/-! ### Nesting of the stages -/

theorem norm_tubeChart_le {u : Real.Angle} {ζ : ℂ} (hζ : ‖ζ‖ ≤ 2) : ‖(tubeChart (u, ζ)).2‖ ≤ 2 := by
  have hu : u = ((sOf u : ℝ) : Real.Angle) := (coe_sOf u).symm
  rw [hu]
  have hw : wtr * 2 ≤ 1 := by unfold wtr; norm_num
  have hre : |ζ.re| ≤ 2 := (Complex.abs_re_le_norm ζ).trans hζ
  have him : |ζ.im| ≤ 2 := (Complex.abs_im_le_norm ζ).trans hζ
  rcases sOf_cases u with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [tubeChart_arcI h1 h2]
    show ‖WI (ΘI (sOf u)) + (wtr : ℂ) * frameMap (AI (ΘI (sOf u))) false ζ‖ ≤ 2
    calc _ ≤ ‖WI (ΘI (sOf u))‖ + ‖(wtr : ℂ) * frameMap (AI (ΘI (sOf u))) false ζ‖ := norm_add_le _ _
      _ ≤ 1 / 4 + wtr * 2 := by
        rw [norm_mul, Complex.norm_real, norm_frameMap, Real.norm_eq_abs, abs_of_pos (by norm_num [wtr])]
        exact add_le_add (norm_WI_le _) (mul_le_mul_of_nonneg_left hζ (by norm_num [wtr]))
      _ ≤ 2 := by linarith
  · rw [tubeChart_hookA h1 h2]
    obtain ⟨hφ1, hφ2⟩ := φA_mem h1 h2
    calc _ ≤ ‖(((1 / 4 + wtr * ζ.re) * Real.sin (φA (sOf u)) : ℝ) : ℂ)‖ + ‖((wtr * ζ.im : ℝ) : ℂ) * Complex.I‖ :=
          norm_add_le _ _
      _ ≤ (1 / 4 + wtr * 2) + wtr * 2 := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num [wtr] : (0 : ℝ) < wtr)]
        have hs := Real.abs_sin_le_one (φA (sOf u))
        have hd : |1 / 4 + wtr * ζ.re| ≤ 1 / 4 + wtr * 2 := by
          rw [abs_le]; unfold wtr; constructor <;> nlinarith [abs_le.1 hre]
        refine add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hs).trans hd)
          (mul_le_mul_of_nonneg_left him (by norm_num [wtr]))
      _ ≤ 2 := by unfold wtr; norm_num
  · rw [tubeChart_arcIII h1 h2]
    show ‖WIII (ΘIII (sOf u)) + (wtr : ℂ) * frameMap (AIII (ΘIII (sOf u))) true ζ‖ ≤ 2
    calc _ ≤ ‖WIII (ΘIII (sOf u))‖ + ‖(wtr : ℂ) * frameMap (AIII (ΘIII (sOf u))) true ζ‖ := norm_add_le _ _
      _ ≤ 1 / 4 + wtr * 2 := by
        rw [norm_mul, Complex.norm_real, norm_frameMap, Real.norm_eq_abs, abs_of_pos (by norm_num [wtr]), WIII,
          norm_neg]
        exact add_le_add (norm_WI_le _) (mul_le_mul_of_nonneg_left hζ (by norm_num [wtr]))
      _ ≤ 2 := by linarith
  · rw [tubeChart_hookB h1 h2]
    calc _ ≤ ‖(((1 / 4 + wtr * ζ.re) * Real.sin (φB (sOf u)) : ℝ) : ℂ) * Complex.I‖ + ‖((wtr * ζ.im : ℝ) : ℂ)‖ :=
          _root_.norm_sub_le _ _
      _ ≤ (1 / 4 + wtr * 2) + wtr * 2 := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num [wtr] : (0 : ℝ) < wtr)]
        have hs := Real.abs_sin_le_one (φB (sOf u))
        have hd : |1 / 4 + wtr * ζ.re| ≤ 1 / 4 + wtr * 2 := by
          rw [abs_le]; unfold wtr; constructor <;> nlinarith [abs_le.1 hre]
        refine add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hs).trans hd)
          (mul_le_mul_of_nonneg_left him (by norm_num [wtr]))
      _ ≤ 2 := by unfold wtr; norm_num

theorem tubeChart_mapsTo_stageT : MapsTo tubeChart stageT stageT := by
  rintro ⟨u, ζ⟩ ⟨-, hζ⟩
  exact ⟨mem_univ _, mem_closedBall_zero_iff.2 (norm_tubeChart_le (mem_closedBall_zero_iff.1 hζ))⟩

theorem tubeStage_subset_stageT (n : ℕ) : tubeStage n ⊆ stageT := by
  induction n with
  | zero => exact subset_rfl
  | succ n ih => exact (image_mono ih).trans (tubeChart_mapsTo_stageT.image_subset)

theorem tubeStage_succ_subset (n : ℕ) : tubeStage (n + 1) ⊆ tubeStage n := by
  induction n with
  | zero => exact tubeChart_mapsTo_stageT.image_subset
  | succ n ih => exact image_mono ih

/-! ### The generic slice -/

/-- **The generic constant-angle slice of the actual tube consists of exactly two meridian disks.** -/
theorem slice_generic {θ₀ : ℝ} (h1 : 15 / 128 + 33 / 4096 < θ₀) (h2 : θ₀ < 2 * π - 15 / 128 - 33 / 4096) :
    tubeChart '' stageT ∩ {x | x.1 = (θ₀ : Real.Angle)} =
      tubeChart '' ({(((θ₀ + 3 * π - 3 / 4) / 4 : ℝ) : Real.Angle)} ×ˢ closedBall (0 : ℂ) 2) ∪
        tubeChart '' ({(((9 * π - 3 / 4 - θ₀) / 4 : ℝ) : Real.Angle)} ×ˢ closedBall (0 : ℂ) 2) := by
  have hπ := pi_gt'
  have hπ4 := pi_lt'
  set sI := (θ₀ + 3 * π - 3 / 4) / 4 with hsI
  set sIII := (9 * π - 3 / 4 - θ₀) / 4 with hsIII
  have hsI1 : sW4 < sI := by rw [hsI]; unfold sW4; linarith
  have hsI2 : sI < sW1 := by rw [hsI]; unfold sW1; linarith
  have hsIII1 : sW2 < sIII := by rw [hsIII]; unfold sW2; linarith
  have hsIII2 : sIII < sW3 := by rw [hsIII]; unfold sW3; linarith
  ext x
  constructor
  · rintro ⟨⟨⟨u, ζ⟩, ⟨-, hζ⟩, rfl⟩, hang⟩
    have hζ' : ‖ζ‖ ≤ 2 := mem_closedBall_zero_iff.1 hζ
    have hu : u = ((sOf u : ℝ) : Real.Angle) := (coe_sOf u).symm
    change (tubeChart (u, ζ)).1 = (θ₀ : Real.Angle) at hang
    rw [hu] at hang ⊢
    rcases sOf_cases u with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩
    · -- arc I
      rw [tubeChart_arcI_fst a1 a2] at hang
      obtain ⟨b1, b2⟩ := ΘI_mem a1 a2
      rcases coe_eq_cases hang (by linarith) (by linarith) with e | e | e
      · exfalso; linarith
      · left
        have : sOf u = sI := by rw [hsI, ← e]; unfold ΘI; ring
        exact ⟨((sOf u : ℝ), ζ), ⟨by rw [this]; exact mem_singleton _, hζ⟩, rfl⟩
      · exfalso; linarith
    · -- hook A: the angle is in `θA + [0, 33/4096]`
      obtain ⟨δ, hδ0, hδ1, hδ⟩ := tubeChart_hookA_angle a1 a2 hζ'
      rw [hδ] at hang
      rcases coe_eq_cases hang (by linarith) (by linarith) with e | e | e <;> exfalso <;> linarith
    · -- arc III
      rw [tubeChart_arcIII_fst a1 a2] at hang
      obtain ⟨b1, b2⟩ := ΘIII_mem a1 a2
      rcases coe_eq_cases hang (by linarith) (by linarith) with e | e | e
      · exfalso; linarith
      · right
        have : sOf u = sIII := by rw [hsIII, ← e]; unfold ΘIII; ring
        exact ⟨((sOf u : ℝ), ζ), ⟨by rw [this]; exact mem_singleton _, hζ⟩, rfl⟩
      · exfalso; linarith
    · -- hook B: the angle is in `θB - [0, 33/4096]`
      obtain ⟨δ, hδ0, hδ1, hδ⟩ := tubeChart_hookB_angle a1 a2 hζ'
      rw [hδ] at hang
      rcases coe_eq_cases hang (by linarith) (by linarith) with e | e | e <;> exfalso <;> linarith
  · rintro (⟨⟨u, ζ⟩, ⟨hu, hζ⟩, rfl⟩ | ⟨⟨u, ζ⟩, ⟨hu, hζ⟩, rfl⟩)
    · rw [mem_singleton_iff] at hu
      subst hu
      refine ⟨⟨_, ⟨mem_univ _, hζ⟩, rfl⟩, ?_⟩
      show (tubeChart ((sI : Real.Angle), ζ)).1 = (θ₀ : Real.Angle)
      rw [tubeChart_arcI_fst hsI1 hsI2]
      congr 1
      rw [hsI]; unfold ΘI; ring
    · rw [mem_singleton_iff] at hu
      subst hu
      refine ⟨⟨_, ⟨mem_univ _, hζ⟩, rfl⟩, ?_⟩
      show (tubeChart ((sIII : Real.Angle), ζ)).1 = (θ₀ : Real.Angle)
      rw [tubeChart_arcIII_fst hsIII1 hsIII2]
      congr 1
      rw [hsIII]; unfold ΘIII; ring

/-! ### The hatched disk A against the next stage -/

/-- **Hatched disk A (normal radius 2) meets the next stage in exactly two meridian disks.** -/
theorem hatchA_inter_stage :
    ({(cA : Real.Angle)} ×ˢ closedBall (0 : ℂ) 2) ∩ tubeStage 1 =
      tubeChart '' ({(((9 * π / 8 - 15 / 64) : ℝ) : Real.Angle)} ×ˢ closedBall (0 : ℂ) 2) ∪
        tubeChart '' ({(((15 * π / 8 - 9 / 64) : ℝ) : Real.Angle)} ×ˢ closedBall (0 : ℂ) 2) := by
  have hπ := pi_gt'
  have hπ4 := pi_lt'
  have hslice := slice_generic (θ₀ := cA) (by rw [cA_eq]; linarith) (by rw [cA_eq]; linarith)
  have e1 : (cA + 3 * π - 3 / 4) / 4 = 9 * π / 8 - 15 / 64 := by rw [cA_eq]; ring
  have e2 : (9 * π - 3 / 4 - cA) / 4 = 15 * π / 8 - 9 / 64 := by rw [cA_eq]; ring
  rw [e1, e2] at hslice
  rw [← hslice]
  ext x
  constructor
  · rintro ⟨⟨hx1, -⟩, hx2⟩
    exact ⟨hx2, hx1⟩
  · rintro ⟨hx2, hx1⟩
    exact ⟨⟨hx1, (tubeStage_subset_stageT 1 hx2).2⟩, hx2⟩

/-- The two child parameters are again generic angles (so the next slices are again given by `slice_generic`). -/
theorem hatchA_children_generic :
    (15 / 128 + 33 / 4096 < 9 * π / 8 - 15 / 64 ∧ 9 * π / 8 - 15 / 64 < 2 * π - 15 / 128 - 33 / 4096) ∧
      (15 / 128 + 33 / 4096 < 15 * π / 8 - 9 / 64 - 2 * π + 2 * π ∧
        15 * π / 8 - 9 / 64 < 2 * π - 15 / 128 - 33 / 4096) := by
  have hπ := pi_gt'
  have hπ4 := pi_lt'
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end Poincare4D.BingShrinking.Whitehead
