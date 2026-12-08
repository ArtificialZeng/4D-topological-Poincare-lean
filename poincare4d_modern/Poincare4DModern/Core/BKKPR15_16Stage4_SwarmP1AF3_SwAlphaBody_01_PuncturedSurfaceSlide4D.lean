import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_05C_Stage2FullCaps4D

/-!
# Path Alpha V3B Punctured-Surface `b_B`-Clear Slide Engine (`SwAlphaBody_01`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwAlphaBody_01_PuncturedSurfaceSlide4D`)

Upgrades `BdyV2_05C`'s `SmoothModelSurfaceStage4D` slide-path / normal-collar engines from frozen
`V3` (global `openBody ∩ v6StepDKbB = ∅`) to unobstructed **`V3B`** (`SwAlphaBodyV3BStageClear`),
matching the exact 4-field invariant from board `#229`/`#231`/`#236`/`#238` (with `3/4 ≤ ‖u‖` on
`hOuter_clear` so both `BdyV2_05B` and `ofMultiPuncturedBase` match cleanly!):

1. **Section 1 — Punctured-Base & Punctured-Torus Path-Avoidance Toolbox**:
   - `swAlphaBodyOpenPuncturedBase`, `swAlphaBodyClosedBase`: open/closed punctured 2-disk base.
   - `swAlphaBody_puncturedBase_path_avoiding_balls`: connects any two points in
     `swAlphaBodyOpenPuncturedBase g \ ⋃ i, closedBall (c_b i) (r_b i)` via `S32C_03`.
   - `swAlphaBody_convex_patch_exit_ray` & `swAlphaBody_puncturedBase_path_avoiding_convex_patches`:
     connects any two points in `swAlphaBodyOpenPuncturedBase g \ ⋃ i, K_b i` for ANY finite family
     of compact convex interior obstacles `K_b i ⊆ ball (c_b i) (r_b i)` (closed 2-disks, closed
     boxes `U_bad`, closed 1D segments `Γ_±`, points) via closest-point ray exit + ball detour!
   - `swAlphaBody_puncturedTorus_path_avoiding_balls`: universal-cover detour on `torusPunctured2D`
     connecting any point off finitely many pairwise-disjoint closed angle-balls to `torusPuncturedBdry`.
2. **Section 2 — Per-Stage `V3B` Interface (`SwAlphaBodyV3BStageClear`) & `A_clean` Guard Trim**:
   - `SwAlphaBodyV3BStageClear`: 4 minimal fields (`hTor_clear`, `hOuter_clear` on `3/4 ≤ ‖u‖ < 1`,
     `hFiber_iff`, `hPath_clear`), with `SwAlphaBodyV3BStageClear.seam_clear` derived via `seam_glue`.
   - Constructors `swAlphaBodyV3BStageClear_of_v3`, `swAlphaBodyV3BStageClear_of_convex_bad_sets`,
     `swAlphaBodyV3BStageClear_of_local_exit_balls`.
   - `swAlphaBody_base_v3b_clean_trim`: trims `A_base` to compact `A_clean` + guard `B_guard_bB`
     disjoint from `K_f` (`= f '' parabLens2D`), so `baseMap (A_clean × ClosedD2)` is 100%
     disjoint from `K_bB` (directly enabling `BdyV2_06B1`/`06B2` under `V3B`!).
3. **Section 3 — `V3B`-Upgraded `SmoothModelSurfaceStage4D` Normal-Collar Slide Engines**:
   - `swAlphaBody_surfaceStage_base_slide_v3b`
   - `swAlphaBody_surfaceStage_seam_base_slide_v3b`
   - `swAlphaBody_surfaceStage_torus_slide_v3b`

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with ZERO `sorry`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1200000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff InnerProductSpace BigOperators Classical

/-! ## Section 1: Punctured-Base & Punctured-Torus Path-Avoidance Toolbox -/

section PuncturedSurfacePathToolbox

/-- Open punctured 2-disk base of genus `g`: `‖u‖ < 1` and strictly outside every puncture ball. -/
def swAlphaBodyOpenPuncturedBase (g : ℕ) : Set (Euc 2) :=
  {u : Euc 2 | ‖u‖ < 1 ∧ ∀ j : Fin g, punctureRadius g < ‖u - punctureCenter g j‖}

/-- Closed punctured 2-disk base of genus `g`: `‖u‖ ≤ 1` and outside every open puncture ball. -/
def swAlphaBodyClosedBase (g : ℕ) : Set (Euc 2) :=
  {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin g, punctureRadius g ≤ ‖u - punctureCenter g j‖}

lemma swAlphaBody_punctureCenter_norm_le {g : ℕ} (hg : 1 ≤ g) (j : Fin g) :
    ‖punctureCenter g j‖ ≤ 1 / 8 - 1 / (8 * (g : ℝ)) := by
  have hg' : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_lt : (j.1 : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast j.2
  have hj_nn : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
  have hcx : |-(1 / 8 : ℝ) + (2 * (j.1 : ℝ) + 1) / (8 * (g : ℝ))| ≤ 1 / 8 - 1 / (8 * (g : ℝ)) := by
    rw [abs_le]
    have hlo : 1 / (8 * (g : ℝ)) ≤ (2 * (j.1 : ℝ) + 1) / (8 * (g : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hhi : (2 * (j.1 : ℝ) + 1) / (8 * (g : ℝ)) ≤ (2 * (g : ℝ) - 1) / (8 * (g : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h1 : (2 * (g : ℝ) - 1) / (8 * (g : ℝ)) = 1 / 4 - 1 / (8 * (g : ℝ)) := by
      field_simp [hg'.ne']; ring
    constructor <;> linarith
  have hsq : ‖punctureCenter g j‖ ^ 2 = (-(1 / 8 : ℝ) + (2 * (j.1 : ℝ) + 1) / (8 * (g : ℝ))) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [punctureCenter, Real.norm_eq_abs, sq_abs]
  have hnn : 0 ≤ 1 / 8 - 1 / (8 * (g : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    have : 1 / (8 * (g : ℝ)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hsq_le : ‖punctureCenter g j‖ ^ 2 ≤ (1 / 8 - 1 / (8 * (g : ℝ))) ^ 2 := by
    rw [hsq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcx 2
  nlinarith [norm_nonneg (punctureCenter g j)]

lemma swAlphaBody_punctureCenter_dist_ge {g : ℕ} (hg : 1 ≤ g) {i j : Fin g} (hij : i ≠ j) :
    4 * punctureRadius g ≤ ‖punctureCenter g i - punctureCenter g j‖ := by
  have hg' : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
  have h0 : |(punctureCenter g i - punctureCenter g j) 0| ≤ ‖punctureCenter g i - punctureCenter g j‖ :=
    Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0
  have hdiff : (punctureCenter g i - punctureCenter g j) 0 =
      ((i.1 : ℝ) - (j.1 : ℝ)) / (4 * (g : ℝ)) := by
    simp only [PiLp.sub_apply, punctureCenter, Matrix.cons_val_zero]
    field_simp [hg'.ne']; ring
  have hij_abs : (1 : ℝ) ≤ |(i.1 : ℝ) - (j.1 : ℝ)| := by
    have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with h | h
    · have : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]; linarith
    · have : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]; linarith
  have hlb : 1 / (4 * (g : ℝ)) ≤ |(punctureCenter g i - punctureCenter g j) 0| := by
    rw [hdiff, abs_div, abs_of_pos (show (0 : ℝ) < 4 * (g : ℝ) by positivity)]
    exact div_le_div_of_nonneg_right hij_abs (by positivity)
  have hrad : 4 * punctureRadius g = 1 / (4 * (g : ℝ)) := by
    unfold punctureRadius; field_simp [hg'.ne']; ring
  linarith

lemma swAlphaBody_puncture_in_unit {g : ℕ} (hg : 1 ≤ g) (j : Fin g) :
    ‖punctureCenter g j‖ + punctureRadius g < 1 := by
  have hg' : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := swAlphaBody_punctureCenter_norm_le hg j
  have h2 : punctureRadius g = 1 / (16 * (g : ℝ)) := rfl
  have h3 : 1 / (16 * (g : ℝ)) ≤ 1 / (8 * (g : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  linarith

lemma swAlphaBody_puncture_gap {g : ℕ} (hg : 1 ≤ g) :
    Pairwise fun i j : Fin g =>
      punctureRadius g + punctureRadius g < ‖punctureCenter g i - punctureCenter g j‖ :=
  fun _ _ hij => by linarith [swAlphaBody_punctureCenter_dist_ge hg hij, punctureRadius_pos hg]

lemma swAlphaBodyClosedBase_props (g : ℕ) (hg : 1 ≤ g) :
    IsCompact (swAlphaBodyClosedBase g) ∧
    euc2ProdToEuc4 '' (swAlphaBodyClosedBase g ×ˢ ClosedD2) =
      handleToEuc4 '' puncturedDiscBase g hg := by
  constructor
  · have hEq : swAlphaBodyClosedBase g = {u : Euc 2 | ‖u‖ ≤ 1} ∩
        ⋂ j : Fin g, {u : Euc 2 | punctureRadius g ≤ ‖u - punctureCenter g j‖} := by
      ext u; simp [swAlphaBodyClosedBase]
    have hcl : IsClosed (swAlphaBodyClosedBase g) := by
      rw [hEq]
      exact (isClosed_le continuous_norm continuous_const).inter <|
        isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    exact (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hcl fun _ hu =>
      mem_closedBall_zero_iff.mpr hu.1
  · ext x; constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hup⟩, hv⟩, rfl⟩
      exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), hup, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1.1, p.2.1), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp⟩, p.2.2⟩, rfl⟩

lemma swAlphaBody_euc2Prod_normal_dist (u : Euc 2) (z : BoundaryS1) {r : ℝ} (hr0 : 0 < r) :
    dist (euc2ProdToEuc4 (u, (1 + r) • z.1)) (euc2ProdToEuc4 (u, z.1)) = r := by
  rw [dist_eq_norm]
  have hsub : euc2ProdToEuc4 (u, (1 + r) • z.1) - euc2ProdToEuc4 (u, z.1) =
      euc2ProdToEuc4 (0, r • z.1) := by
    refine (map_sub euc2ProdToEuc4CLM (u, (1 + r) • z.1) (u, z.1)).symm.trans ?_
    apply congrArg euc2ProdToEuc4; apply Prod.ext
    · exact sub_self u
    · change (1 + r) • z.1 - z.1 = r • z.1; rw [add_smul, one_smul, add_sub_cancel_left]
  rw [hsub]
  have hz2 : z.1 0 ^ 2 + z.1 1 ^ 2 = 1 := by
    have h := congrArg (fun a : ℝ => a ^ 2) (norm_eq_one_of_boundaryS1 z)
    rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hsq : ‖euc2ProdToEuc4 (0, r • z.1)‖ ^ 2 = r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [euc2ProdToEuc4, mul_pow]; nlinarith [hz2]
  nlinarith [norm_nonneg (euc2ProdToEuc4 (0, r • z.1)), hr0]

lemma swAlphaBody_euc2Prod_base_dist (u₁ u₂ v : Euc 2) :
    dist (euc2ProdToEuc4 (u₁, v)) (euc2ProdToEuc4 (u₂, v)) = dist u₁ u₂ := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : euc2ProdToEuc4 (u₁, v) - euc2ProdToEuc4 (u₂, v) = euc2ProdToEuc4 (u₁ - u₂, 0) := by
    refine (map_sub euc2ProdToEuc4CLM (u₁, v) (u₂, v)).symm.trans ?_
    apply congrArg euc2ProdToEuc4; exact Prod.ext rfl (sub_self v)
  rw [hsub]
  have hsq : ‖euc2ProdToEuc4 (u₁ - u₂, 0)‖ ^ 2 = ‖u₁ - u₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (euc2ProdToEuc4 (u₁ - u₂, 0)), norm_nonneg (u₁ - u₂)]

lemma swAlphaBody_torusThickMap_normal_dist_le (θ φ z : BoundaryS1) {r : ℝ} (hr0 : 0 < r) :
    dist (torusThickMap θ.1 φ.1 ((1 + r) • z.1)) (torusThickMap θ.1 φ.1 z.1) ≤ (1 / 2 : ℝ) * r := by
  rw [dist_eq_norm]; unfold torusThickMap
  have hsub := (map_sub euc2ProdToEuc4CLM
    ((1 + (1 / 4 : ℝ) * ((1 + r) • z.1) 0) • θ.1, (1 + (1 / 4 : ℝ) * ((1 + r) • z.1) 1) • φ.1)
    ((1 + (1 / 4 : ℝ) * z.1 0) • θ.1, (1 + (1 / 4 : ℝ) * z.1 1) • φ.1)).symm
  change ‖euc2ProdToEuc4 _ - euc2ProdToEuc4 _‖ ≤ _
  rw [show euc2ProdToEuc4 ((1 + (1 / 4 : ℝ) * ((1 + r) • z.1) 0) • θ.1,
        (1 + (1 / 4 : ℝ) * ((1 + r) • z.1) 1) • φ.1) -
      euc2ProdToEuc4 ((1 + (1 / 4 : ℝ) * z.1 0) • θ.1,
        (1 + (1 / 4 : ℝ) * z.1 1) • φ.1) =
      euc2ProdToEuc4 (((1 / 4 : ℝ) * r * z.1 0) • θ.1,
        ((1 / 4 : ℝ) * r * z.1 1) • φ.1) by
    refine hsub.trans (congrArg euc2ProdToEuc4 (Prod.ext ?_ ?_)) <;>
      (change _ - _ = _; rw [← sub_smul]; congr 1; simp [PiLp.smul_apply, smul_eq_mul]; ring)]
  have hsq : ∀ a b : Euc 2, ‖euc2ProdToEuc4 (a, b)‖ ≤ ‖a‖ + ‖b‖ := fun a b => by
    have h : ‖euc2ProdToEuc4 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
    nlinarith [norm_nonneg (euc2ProdToEuc4 (a, b)), norm_nonneg a, norm_nonneg b]
  have h1 := hsq (((1 / 4 : ℝ) * r * z.1 0) • θ.1) (((1 / 4 : ℝ) * r * z.1 1) • φ.1)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    norm_eq_one_of_boundaryS1 θ, norm_eq_one_of_boundaryS1 φ, mul_one, mul_one,
    abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_pos hr0] at h1
  have c0 : |z.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z.1 0).trans_eq (norm_eq_one_of_boundaryS1 z)
  have c1 : |z.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z.1 1).trans_eq (norm_eq_one_of_boundaryS1 z)
  nlinarith [hr0]

/-- Concatenate two continuous paths `α, β : C(unitInterval, X)` with `α 1 = β 0`. -/
def swAlphaBodyConcatPath {X : Type*} [TopologicalSpace X]
    (α β : C(unitInterval, X)) (h : α 1 = β 0) : C(unitInterval, X) :=
  let s1 : unitInterval → unitInterval := fun t =>
    ⟨min 1 (2 * t.1), ⟨le_min zero_le_one (by linarith [t.2.1]), min_le_left _ _⟩⟩
  let s2 : unitInterval → unitInterval := fun t =>
    ⟨max 0 (2 * t.1 - 1), ⟨le_max_left _ _, max_le zero_le_one (by linarith [t.2.2])⟩⟩
  have hs1 : Continuous s1 := Continuous.subtype_mk (continuous_const.min (continuous_const.mul continuous_subtype_val)) _
  have hs2 : Continuous s2 := Continuous.subtype_mk (continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const)) _
  ⟨fun t => if t.1 ≤ (1 / 2 : ℝ) then α (s1 t) else β (s2 t), by
    refine Continuous.if_le (α.continuous.comp hs1) (β.continuous.comp hs2)
      continuous_subtype_val continuous_const ?_
    intro t ht
    have h1 : s1 t = 1 := Subtype.ext (by change min 1 (2 * t.1) = 1; rw [ht]; norm_num)
    have h2 : s2 t = 0 := Subtype.ext (by change max 0 (2 * t.1 - 1) = 0; rw [ht]; norm_num)
    rw [h1, h2, h]⟩

lemma swAlphaBodyConcatPath_props {X : Type*} [TopologicalSpace X]
    (α β : C(unitInterval, X)) (h : α 1 = β 0) :
    swAlphaBodyConcatPath α β h 0 = α 0 ∧
    swAlphaBodyConcatPath α β h 1 = β 1 ∧
    ∀ t : unitInterval, (∃ s : unitInterval, swAlphaBodyConcatPath α β h t = α s) ∨
      (∃ s : unitInterval, swAlphaBodyConcatPath α β h t = β s) := by
  refine ⟨?_, ?_, fun t => ?_⟩
  · change (if (0 : ℝ) ≤ 1 / 2 then α _ else β _) = α 0
    rw [ite_eq_left (by norm_num)]; congr 1; exact Subtype.ext (by norm_num)
  · change (if (1 : ℝ) ≤ 1 / 2 then α _ else β _) = β 1
    rw [ite_eq_right (by norm_num)]; congr 1; exact Subtype.ext (by norm_num)
  · change (∃ s, (if t.1 ≤ 1 / 2 then α _ else β _) = α s) ∨
      (∃ s, (if t.1 ≤ 1 / 2 then α _ else β _) = β s)
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩

/-- Reverse a continuous path `α : C(unitInterval, X)`. -/
def swAlphaBodyRevPath {X : Type*} [TopologicalSpace X] (α : C(unitInterval, X)) : C(unitInterval, X) :=
  ⟨fun t => α ⟨1 - t.1, ⟨by linarith [t.2.2], by linarith [t.2.1]⟩⟩,
   α.continuous.comp (Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _)⟩

lemma swAlphaBodyRevPath_props {X : Type*} [TopologicalSpace X] (α : C(unitInterval, X)) :
    swAlphaBodyRevPath α 0 = α 1 ∧
    swAlphaBodyRevPath α 1 = α 0 ∧
    ∀ t : unitInterval, ∃ s : unitInterval, swAlphaBodyRevPath α t = α s := by
  refine ⟨?_, ?_, fun t => ⟨_, rfl⟩⟩
  · change α ⟨1 - 0, _⟩ = α 1; congr 1; exact Subtype.ext (by norm_num)
  · change α ⟨1 - 1, _⟩ = α 0; congr 1; exact Subtype.ext (by norm_num)

/-- **Punctured-Base Path Avoiding Pairwise-Disjoint Closed 2-Disks**:
Any two points of `swAlphaBodyOpenPuncturedBase g \ ⋃ i, closedBall (c_b i) (r_b i)` are connected
by a continuous path staying strictly inside `swAlphaBodyOpenPuncturedBase g \ ⋃ i, closedBall (c_b i) (r_b i)`! -/
theorem swAlphaBody_puncturedBase_path_avoiding_balls
    {g n : ℕ} (hg : 1 ≤ g)
    {c_b : Fin n → Euc 2} {r_b : Fin n → ℝ}
    (hrb0 : ∀ i, 0 < r_b i)
    (hrb_in : ∀ i, ‖c_b i‖ + r_b i < 1)
    (hrb_pw : Pairwise fun i k : Fin n => r_b i + r_b k < ‖c_b i - c_b k‖)
    (hrb_punc : ∀ (i : Fin n) (j : Fin g), r_b i + punctureRadius g < ‖c_b i - punctureCenter g j‖)
    {u₀ u₁ : Euc 2}
    (hu₀ : u₀ ∈ swAlphaBodyOpenPuncturedBase g) (hu₁ : u₁ ∈ swAlphaBodyOpenPuncturedBase g)
    (hu₀_b : ∀ i, r_b i < ‖u₀ - c_b i‖) (hu₁_b : ∀ i, r_b i < ‖u₁ - c_b i‖) :
    ∃ α : C(unitInterval, Euc 2),
      α 0 = u₀ ∧ α 1 = u₁ ∧
      ∀ t : unitInterval, α t ∈ swAlphaBodyOpenPuncturedBase g ∧ ∀ i : Fin n, r_b i < ‖α t - c_b i‖ := by
  let e : Fin g ⊕ Fin n ≃ Fin (g + n) := finSumFinEquiv
  let cAll : Fin (g + n) → Euc 2 := fun k => Sum.elim (punctureCenter g) c_b (e.symm k)
  let rAll : Fin (g + n) → ℝ := fun k => Sum.elim (fun _ => punctureRadius g) r_b (e.symm k)
  have hρ0 : ∀ k : Fin (g + n), 0 < rAll k := fun k => by
    dsimp only [rAll]; cases e.symm k with
    | inl j => exact punctureRadius_pos hg
    | inr i => exact hrb0 i
  have hin : ∀ k : Fin (g + n), ‖cAll k‖ + rAll k < 1 := fun k => by
    dsimp only [cAll, rAll]; cases e.symm k with
    | inl j => exact swAlphaBody_puncture_in_unit hg j
    | inr i => exact hrb_in i
  have hgap : Pairwise fun k₁ k₂ : Fin (g + n) => rAll k₁ + rAll k₂ < ‖cAll k₁ - cAll k₂‖ := by
    intro k₁ k₂ hne
    have hsym_ne : e.symm k₁ ≠ e.symm k₂ := fun h => hne (e.symm.injective h)
    dsimp only [cAll, rAll]
    cases h1 : e.symm k₁ with
    | inl j₁ =>
      cases h2 : e.symm k₂ with
      | inl j₂ =>
        have hjn : j₁ ≠ j₂ := fun h => hsym_ne (by rw [h1, h2, h])
        exact swAlphaBody_puncture_gap hg hjn
      | inr i₂ =>
        rw [norm_sub_rev, add_comm]; exact hrb_punc i₂ j₁
    | inr i₁ =>
      cases h2 : e.symm k₂ with
      | inl j₂ => exact hrb_punc i₁ j₂
      | inr i₂ =>
        have hin' : i₁ ≠ i₂ := fun h => hsym_ne (by rw [h1, h2, h])
        exact hrb_pw hin'
  have hx0_out : ∀ k : Fin (g + n), rAll k < ‖u₀ - cAll k‖ := fun k => by
    dsimp only [cAll, rAll]; cases e.symm k with
    | inl j => exact hu₀.2 j
    | inr i => exact hu₀_b i
  have hx1_out : ∀ k : Fin (g + n), rAll k < ‖u₁ - cAll k‖ := fun k => by
    dsimp only [cAll, rAll]; cases e.symm k with
    | inl j => exact hu₁.2 j
    | inr i => exact hu₁_b i
  obtain ⟨α, hα0, hα1, hα_ok⟩ :=
    s32c_puncturedDisk_path_avoiding_balls hρ0 hin hgap hu₀.1 hu₁.1 hx0_out hx1_out
  refine ⟨α, hα0, hα1, fun t => ⟨⟨(hα_ok t).1, fun j => ?_⟩, fun i => ?_⟩⟩
  · have h := (hα_ok t).2 (e (Sum.inl j))
    simpa [cAll, rAll, e.symm_apply_apply] using h
  · have h := (hα_ok t).2 (e (Sum.inr i))
    simpa [cAll, rAll, e.symm_apply_apply] using h

/-- **Closest-Point Ray Exit from Any Compact Convex Interior Patch**:
Given a compact convex obstacle `C ⊆ ball c_0 r_0` and any point `u₀ ∈ closedBall c_0 r_0 \ C`,
constructs a straight-ray continuous exit path `β` from `u₀` to a point `u_exit` on `sphere c_0 r_out`
(`r_0 < r_out`) staying strictly inside `closedBall c_0 r_out \ C`! -/
theorem swAlphaBody_convex_patch_exit_ray
    {C : Set (Euc 2)} (hC_cpt : IsCompact C) (hC_conv : Convex ℝ C)
    {c_0 : Euc 2} {r_0 r_out : ℝ} (hr0 : 0 < r_0) (hrout : r_0 < r_out)
    (_hC_sub : C ⊆ Metric.ball c_0 r_0)
    {u₀ : Euc 2} (hu₀_in : u₀ ∈ Metric.closedBall c_0 r_0) (hu₀_not : u₀ ∉ C) :
    ∃ (u_exit : Euc 2) (β : C(unitInterval, Euc 2)),
      β 0 = u₀ ∧ β 1 = u_exit ∧ ‖u_exit - c_0‖ = r_out ∧
      ∀ t : unitInterval, β t ∈ Metric.closedBall c_0 r_out ∧ β t ∉ C := by
  by_cases hne : C.Nonempty
  · obtain ⟨p₀, hp₀C, hp₀_min⟩ :=
      hC_cpt.exists_isMinOn hne (continuous_const.dist continuous_id).continuousOn
    let d : Euc 2 := u₀ - p₀
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr fun h => hu₀_not (h ▸ hp₀C)
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
    have hobtuse : ∀ q ∈ C, inner ℝ d (q - p₀) ≤ 0 := fun q hqC => by
      by_contra hpos; push Not at hpos
      let θ : ℝ := min 1 (inner ℝ d (q - p₀) / (‖q - p₀‖ ^ 2 + 1))
      have hθ0 : 0 < θ := lt_min zero_lt_one (div_pos hpos (by positivity))
      have hθ1 : θ ≤ 1 := min_le_left _ _
      have hθ_le : θ ≤ inner ℝ d (q - p₀) / (‖q - p₀‖ ^ 2 + 1) := min_le_right _ _
      let pθ : Euc 2 := (1 - θ) • p₀ + θ • q
      have hpθ_C : pθ ∈ C := hC_conv hp₀C hqC (by linarith) hθ0.le (by ring)
      have hmin_le : ‖d‖ ≤ ‖u₀ - pθ‖ := by
        have hm : dist u₀ p₀ ≤ dist u₀ pθ := hp₀_min hpθ_C
        rwa [dist_eq_norm, dist_eq_norm] at hm
      have hsub : u₀ - pθ = d - θ • (q - p₀) := by dsimp only [pθ, d]; module
      have hsq_le : ‖d‖ ^ 2 ≤ ‖d - θ • (q - p₀)‖ ^ 2 := by
        rw [← hsub]; exact pow_le_pow_left₀ (norm_nonneg _) hmin_le 2
      have hrhs : ‖d - θ • (q - p₀)‖ ^ 2 = ‖d‖ ^ 2 - 2 * θ * inner ℝ d (q - p₀) + θ ^ 2 * ‖q - p₀‖ ^ 2 := by
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hθ0.le, mul_pow]; ring
      rw [hrhs] at hsq_le
      have hmul : θ * (‖q - p₀‖ ^ 2 + 1) ≤ inner ℝ d (q - p₀) :=
        (le_div_iff₀ (show (0 : ℝ) < ‖q - p₀‖ ^ 2 + 1 by positivity)).mp hθ_le
      nlinarith [sq_nonneg ‖q - p₀‖, hθ0, hθ1, hmul]
    have hray_av : ∀ s : ℝ, 0 ≤ s → u₀ + s • d ∉ C := fun s hs0 hmem => by
      have hobt := hobtuse _ hmem
      have hdiff : (u₀ + s • d) - p₀ = (1 + s) • d := by dsimp only [d]; module
      rw [hdiff, inner_smul_right, real_inner_self_eq_norm_sq] at hobt
      have : 0 < (1 + s) * ‖d‖ ^ 2 := by positivity
      linarith
    let g : ℝ → ℝ := fun s => ‖u₀ + s • d - c_0‖
    have hg_c : Continuous g := ((continuous_const.add (continuous_id.smul continuous_const)).sub continuous_const).norm
    let s_hi : ℝ := (r_out + r_0 + 1) / ‖d‖
    have hshi_pos : 0 < s_hi := div_pos (by linarith) hd_pos
    have hg0 : g 0 < r_out := by
      dsimp only [g]; simp only [zero_smul, add_zero]
      exact lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu₀_in) hrout
    have hghi : r_out < g s_hi := by
      dsimp only [g]
      have htri := norm_sub_norm_le (s_hi • d) (c_0 - u₀)
      have hrew : s_hi • d - (c_0 - u₀) = u₀ + s_hi • d - c_0 := by abel
      rw [hrew, norm_smul, Real.norm_of_nonneg hshi_pos.le,
        show s_hi * ‖d‖ = r_out + r_0 + 1 from div_mul_cancel₀ _ hd_pos.ne',
        norm_sub_rev c_0 u₀] at htri
      have hu0_le : ‖u₀ - c_0‖ ≤ r_0 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu₀_in
      linarith
    let S : Set ℝ := {s ∈ Set.Icc (0 : ℝ) s_hi | r_out ≤ g s}
    have hS_cl : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hg_c)
    have hS_ne : S.Nonempty := ⟨s_hi, ⟨hshi_pos.le, le_rfl⟩, hghi.le⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hs => hs.1.1⟩
    let s_star : ℝ := sInf S
    have hs_mem : s_star ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
    have hs_pos : 0 < s_star := lt_of_le_of_ne hs_mem.1.1 fun h => by
      have : r_out ≤ g 0 := h ▸ hs_mem.2; linarith
    have hs_lt : ∀ s : ℝ, 0 ≤ s → s < s_star → g s < r_out := fun s hs0 hslt => by
      by_contra hge; push Not at hge
      have hmem : s ∈ S := ⟨⟨hs0, hslt.le.trans hs_mem.1.2⟩, hge⟩
      linarith [csInf_le hS_bdd hmem]
    have hg_eq : g s_star = r_out := by
      apply le_antisymm _ hs_mem.2
      by_contra hgt; push Not at hgt
      obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hg_c) s_star hgt
      let s' : ℝ := s_star - min (s_star / 2) (δ / 2)
      have hs'0 : 0 ≤ s' := by dsimp only [s']; linarith [min_le_left (s_star / 2) (δ / 2)]
      have hs'lt : s' < s_star := by
        dsimp only [s']; linarith [lt_min (half_pos hs_pos) (half_pos hδ0)]
      have hdist : dist s' s_star < δ := by
        rw [Real.dist_eq, show s' - s_star = -(min (s_star / 2) (δ / 2)) by dsimp only [s']; ring,
          abs_neg, abs_of_pos (lt_min (half_pos hs_pos) (half_pos hδ0))]
        linarith [min_le_right (s_star / 2) (δ / 2)]
      have hgt' : r_out < g s' := hδ (Metric.mem_ball.mpr hdist)
      linarith [hgt', hs_lt s' hs'0 hs'lt]
    let β : C(unitInterval, Euc 2) :=
      ⟨fun t => u₀ + (t.1 * s_star) • d,
       continuous_const.add ((continuous_subtype_val.mul continuous_const).smul continuous_const)⟩
    refine ⟨u₀ + s_star • d, β, by change u₀ + ((0 : ℝ) * s_star) • d = u₀; simp,
      by change u₀ + ((1 : ℝ) * s_star) • d = _; simp, hg_eq, fun t => ⟨?_, ?_⟩⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      change g (t.1 * s_star) ≤ r_out
      by_cases ht1 : (t : ℝ) = 1
      · rw [ht1, one_mul, hg_eq]
      · have hlt : t.1 * s_star < s_star := by
          have : t.1 < 1 := lt_of_le_of_ne t.2.2 ht1
          nlinarith [hs_pos]
        exact (hs_lt (t.1 * s_star) (mul_nonneg t.2.1 hs_pos.le) hlt).le
    · exact hray_av (t.1 * s_star) (mul_nonneg t.2.1 hs_pos.le)
  · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne
    let e₀ : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
    have he₀ : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₀]
      nlinarith [norm_nonneg e₀]
    let u_exit : Euc 2 := c_0 + r_out • e₀
    have hu_exit : ‖u_exit - c_0‖ = r_out := by
      dsimp only [u_exit]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith), he₀, mul_one]
    let β : C(unitInterval, Euc 2) :=
      ⟨fun t => (1 - t.1) • u₀ + t.1 • u_exit,
       ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
         (continuous_subtype_val.smul continuous_const)⟩
    refine ⟨u_exit, β, by change (1 - (0 : ℝ)) • u₀ + (0 : ℝ) • u_exit = u₀; simp,
      by change (1 - (1 : ℝ)) • u₀ + (1 : ℝ) • u_exit = u_exit; simp, hu_exit, fun t => ⟨?_, Set.notMem_empty _⟩⟩
    have h1 : u₀ ∈ Metric.closedBall c_0 r_out := Metric.closedBall_subset_closedBall hrout.le hu₀_in
    have h2 : u_exit ∈ Metric.closedBall c_0 r_out := by rw [Metric.mem_closedBall, dist_eq_norm, hu_exit]
    exact convex_closedBall c_0 r_out h1 h2 (by linarith [t.2.2]) t.2.1 (by ring)

/-- **Punctured-Base Path Avoiding Arbitrary Local-Exit Patches Inside Pairwise-Disjoint Balls**:
General master path-connectivity lemma: if an obstacle `B_bad ⊆ ⋃ i, ball (c_b i) (r_b i)` lies in
pairwise-disjoint interior balls and each ball admits a local `B_bad`-free exit path to an enclosing
enlarged sphere `sphere (c_b i) (r_out i)`, then `swAlphaBodyOpenPuncturedBase g \ B_bad` is
path-connected! -/
theorem swAlphaBody_puncturedBase_path_avoiding_local_exit_patches
    {g n : ℕ} (hg : 1 ≤ g)
    {c_b : Fin n → Euc 2} {r_b r_out : Fin n → ℝ} {B_bad : Set (Euc 2)}
    (hrb0 : ∀ i, 0 < r_b i)
    (hro_gt : ∀ i, r_b i < r_out i)
    (hro_in : ∀ i, ‖c_b i‖ + r_out i < 1)
    (hro_pw : Pairwise fun i k : Fin n => r_out i + r_out k < ‖c_b i - c_b k‖)
    (hro_punc : ∀ (i : Fin n) (j : Fin g), r_out i + punctureRadius g < ‖c_b i - punctureCenter g j‖)
    (hB_sub : B_bad ⊆ ⋃ i : Fin n, Metric.ball (c_b i) (r_b i))
    (hLocalExit : ∀ (i : Fin n) (u : Euc 2),
      u ∈ Metric.closedBall (c_b i) (r_b i) → u ∉ B_bad →
      ∃ (u_exit : Euc 2) (β : C(unitInterval, Euc 2)),
        β 0 = u ∧ β 1 = u_exit ∧ ‖u_exit - c_b i‖ = r_out i ∧
        ∀ t : unitInterval, β t ∈ Metric.closedBall (c_b i) (r_out i) ∧ β t ∉ B_bad)
    {u₀ u₁ : Euc 2}
    (hu₀ : u₀ ∈ swAlphaBodyOpenPuncturedBase g) (hu₁ : u₁ ∈ swAlphaBodyOpenPuncturedBase g)
    (hu₀_B : u₀ ∉ B_bad) (hu₁_B : u₁ ∉ B_bad) :
    ∃ α : C(unitInterval, Euc 2),
      α 0 = u₀ ∧ α 1 = u₁ ∧
      ∀ t : unitInterval, α t ∈ swAlphaBodyOpenPuncturedBase g ∧ α t ∉ B_bad := by
  have hrb_in : ∀ i, ‖c_b i‖ + r_b i < 1 := fun i => by linarith [hro_gt i, hro_in i]
  have hrb_pw : Pairwise fun i k : Fin n => r_b i + r_b k < ‖c_b i - c_b k‖ :=
    fun i k hne => by linarith [hro_pw hne, hro_gt i, hro_gt k]
  have hrb_punc : ∀ (i : Fin n) (j : Fin g), r_b i + punctureRadius g < ‖c_b i - punctureCenter g j‖ :=
    fun i j => by linarith [hro_punc i j, hro_gt i]
  have hexit : ∀ u : Euc 2, u ∈ swAlphaBodyOpenPuncturedBase g → u ∉ B_bad →
      ∃ (u' : Euc 2) (β : C(unitInterval, Euc 2)),
        β 0 = u ∧ β 1 = u' ∧
        u' ∈ swAlphaBodyOpenPuncturedBase g ∧ (∀ i, r_b i < ‖u' - c_b i‖) ∧
        ∀ t : unitInterval, β t ∈ swAlphaBodyOpenPuncturedBase g ∧ β t ∉ B_bad := by
    intro u hu huB
    by_cases hex : ∃ i₀ : Fin n, ‖u - c_b i₀‖ ≤ r_b i₀
    · rcases hex with ⟨i₀, hi₀⟩
      obtain ⟨u', β, hβ0, hβ1, hu'_sp, hβ_ok⟩ :=
        hLocalExit i₀ u (by simpa [Metric.mem_closedBall, dist_eq_norm] using hi₀) huB
      have hball_ok : ∀ x ∈ Metric.closedBall (c_b i₀) (r_out i₀),
          x ∈ swAlphaBodyOpenPuncturedBase g ∧ ∀ k : Fin n, k ≠ i₀ → r_b k < ‖x - c_b k‖ := fun x hx => by
        have hxd : ‖x - c_b i₀‖ ≤ r_out i₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
        refine ⟨⟨?_, fun j => ?_⟩, fun k hki => ?_⟩
        · calc ‖x‖ = ‖c_b i₀ + (x - c_b i₀)‖ := by rw [add_sub_cancel]
            _ ≤ ‖c_b i₀‖ + ‖x - c_b i₀‖ := norm_add_le _ _
            _ ≤ ‖c_b i₀‖ + r_out i₀ := by linarith
            _ < 1 := hro_in i₀
        · have htri := norm_sub_norm_le (c_b i₀ - punctureCenter g j) (c_b i₀ - x)
          rw [show (c_b i₀ - punctureCenter g j) - (c_b i₀ - x) = x - punctureCenter g j by abel,
            norm_sub_rev (c_b i₀) x] at htri
          linarith [hro_punc i₀ j]
        · have htri := norm_sub_norm_le (c_b i₀ - c_b k) (c_b i₀ - x)
          rw [show (c_b i₀ - c_b k) - (c_b i₀ - x) = x - c_b k by abel,
            norm_sub_rev (c_b i₀) x] at htri
          linarith [hro_pw hki.symm, hro_gt k]
      have hu'_mem : u' ∈ Metric.closedBall (c_b i₀) (r_out i₀) := by
        rw [Metric.mem_closedBall, dist_eq_norm, hu'_sp]
      refine ⟨u', β, hβ0, hβ1, (hball_ok u' hu'_mem).1, fun k => ?_,
        fun t => ⟨(hball_ok _ (hβ_ok t).1).1, (hβ_ok t).2⟩⟩
      by_cases h : k = i₀
      · subst h; rw [hu'_sp]; exact hro_gt k
      · exact (hball_ok u' hu'_mem).2 k h
    · push Not at hex
      exact ⟨u, ContinuousMap.const unitInterval u, rfl, rfl, hu, hex, fun _ => ⟨hu, huB⟩⟩
  obtain ⟨u₀', β₀, hβ0_0, hβ0_1, hu0'_op, hu0'_b, hβ0_ok⟩ := hexit u₀ hu₀ hu₀_B
  obtain ⟨u₁', β₁, hβ1_0, hβ1_1, hu1'_op, hu1'_b, hβ1_ok⟩ := hexit u₁ hu₁ hu₁_B
  obtain ⟨α_mid, hm0, hm1, hm_ok⟩ :=
    swAlphaBody_puncturedBase_path_avoiding_balls hg hrb0 hrb_in hrb_pw hrb_punc hu0'_op hu1'_op hu0'_b hu1'_b
  let β₁_rev := swAlphaBodyRevPath β₁
  obtain ⟨hr0, hr1, hr_m⟩ := swAlphaBodyRevPath_props β₁
  let α₀₁ := swAlphaBodyConcatPath β₀ α_mid (hβ0_1.trans hm0.symm)
  obtain ⟨h01_0, h01_1, h01_m⟩ := swAlphaBodyConcatPath_props β₀ α_mid (hβ0_1.trans hm0.symm)
  let α := swAlphaBodyConcatPath α₀₁ β₁_rev (h01_1.trans (hm1.trans (hβ1_1.symm.trans hr0.symm)))
  obtain ⟨h0, h1, hm⟩ := swAlphaBodyConcatPath_props α₀₁ β₁_rev
    (h01_1.trans (hm1.trans (hβ1_1.symm.trans hr0.symm)))
  refine ⟨α, h0.trans (h01_0.trans hβ0_0), h1.trans (hr1.trans hβ1_0), fun t => ?_⟩
  rcases hm t with ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [hs]; rcases h01_m s with ⟨τ, hτ⟩ | ⟨τ, hτ⟩
    · rw [hτ]; exact hβ0_ok τ
    · rw [hτ]; refine ⟨(hm_ok τ).1, fun hmB => ?_⟩
      rcases Set.mem_iUnion.mp (hB_sub hmB) with ⟨i, hi⟩
      have hlt : ‖α_mid τ - c_b i‖ < r_b i := by simpa [Metric.mem_ball, dist_eq_norm] using hi
      linarith [(hm_ok τ).2 i]
  · rw [hs]; rcases hr_m s with ⟨τ, hτ⟩; rw [hτ]; exact hβ1_ok τ

/-- **Punctured-Base Path Avoiding Arbitrary Finite Compact Convex Interior Patches**:
Handles closed 2-disks, closed rectangles/boxes `U_bad`, closed 1D segments `Γ_±`, and points
strictly inside pairwise-disjoint closed balls in `swAlphaBodyOpenPuncturedBase g`! -/
theorem swAlphaBody_puncturedBase_path_avoiding_convex_patches
    {g n : ℕ} (hg : 1 ≤ g)
    {c_b : Fin n → Euc 2} {r_b : Fin n → ℝ} {K_b : Fin n → Set (Euc 2)}
    (hrb0 : ∀ i, 0 < r_b i)
    (hrb_in : ∀ i, ‖c_b i‖ + r_b i < 1)
    (hrb_pw : Pairwise fun i k : Fin n => r_b i + r_b k < ‖c_b i - c_b k‖)
    (hrb_punc : ∀ (i : Fin n) (j : Fin g), r_b i + punctureRadius g < ‖c_b i - punctureCenter g j‖)
    (hK_cpt : ∀ i, IsCompact (K_b i))
    (hK_conv : ∀ i, Convex ℝ (K_b i))
    (hK_sub : ∀ i, K_b i ⊆ Metric.ball (c_b i) (r_b i))
    {u₀ u₁ : Euc 2}
    (hu₀ : u₀ ∈ swAlphaBodyOpenPuncturedBase g) (hu₁ : u₁ ∈ swAlphaBodyOpenPuncturedBase g)
    (hu₀_K : ∀ i, u₀ ∉ K_b i) (hu₁_K : ∀ i, u₁ ∉ K_b i) :
    ∃ α : C(unitInterval, Euc 2),
      α 0 = u₀ ∧ α 1 = u₁ ∧
      ∀ t : unitInterval, α t ∈ swAlphaBodyOpenPuncturedBase g ∧ ∀ i : Fin n, α t ∉ K_b i := by
  have hmargin : ∀ i : Fin n, ∃ r_o : ℝ,
      r_b i < r_o ∧ ‖c_b i‖ + r_o < 1 ∧
      (∀ j : Fin g, r_o + punctureRadius g < ‖c_b i - punctureCenter g j‖) ∧
      (∀ k : Fin n, k ≠ i → r_o - r_b i < (‖c_b i - c_b k‖ - (r_b i + r_b k)) / 2) := by
    intro i
    let gp_set : Finset ℝ := Finset.univ.image fun j : Fin g => ‖c_b i - punctureCenter g j‖ - (r_b i + punctureRadius g)
    have hgp_ne : gp_set.Nonempty := ⟨_, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
    have hgp_pos : 0 < gp_set.min' hgp_ne := by
      rcases Finset.mem_image.mp (Finset.min'_mem gp_set hgp_ne) with ⟨j, _, hj⟩
      linarith [hrb_punc i j]
    let bk_set : Finset ℝ := (Finset.univ.erase i).image fun k : Fin n => (‖c_b i - c_b k‖ - (r_b i + r_b k)) / 2
    let δ_bk : ℝ := if h : bk_set.Nonempty then bk_set.min' h else 1
    have hδbk_pos : 0 < δ_bk := by
      dsimp only [δ_bk]; split_ifs with h
      · rcases Finset.mem_image.mp (Finset.min'_mem bk_set h) with ⟨k, hk, hke⟩
        linarith [hrb_pw (Finset.mem_erase.mp hk).1.symm]
      · exact zero_lt_one
    let δ : ℝ := min (min (1 - (‖c_b i‖ + r_b i)) (gp_set.min' hgp_ne)) δ_bk / 2
    have hδ0 : 0 < δ := by
      have h1 : 0 < 1 - (‖c_b i‖ + r_b i) := by linarith [hrb_in i]
      positivity
    refine ⟨r_b i + δ, by linarith, ?_, fun j => ?_, fun k hki => ?_⟩
    · have : δ ≤ (1 - (‖c_b i‖ + r_b i)) / 2 :=
        div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
      linarith [hrb_in i]
    · have hmem : ‖c_b i - punctureCenter g j‖ - (r_b i + punctureRadius g) ∈ gp_set :=
        Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
      have : δ ≤ gp_set.min' hgp_ne / 2 :=
        div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
      linarith [Finset.min'_le _ _ hmem]
    · have hmem : (‖c_b i - c_b k‖ - (r_b i + r_b k)) / 2 ∈ bk_set :=
        Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩, rfl⟩
      have hne : bk_set.Nonempty := ⟨_, hmem⟩
      have hle : δ_bk ≤ (‖c_b i - c_b k‖ - (r_b i + r_b k)) / 2 := by
        dsimp only [δ_bk]; simp only [hne, ↓reduceDIte]; exact Finset.min'_le _ _ hmem
      have : δ ≤ δ_bk / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      linarith [hδbk_pos]
  choose r_out hro_gt hro_in hro_punc hro_gap using hmargin
  have hro_pw : Pairwise fun i k : Fin n => r_out i + r_out k < ‖c_b i - c_b k‖ := fun i k hik => by
    have h1 := hro_gap i k hik.symm
    have h2 := hro_gap k i hik
    rw [norm_sub_rev (c_b k) (c_b i)] at h2
    linarith
  obtain ⟨α, h0, h1, hok⟩ := swAlphaBody_puncturedBase_path_avoiding_local_exit_patches hg
    hrb0 hro_gt hro_in hro_pw hro_punc (B_bad := ⋃ i : Fin n, K_b i)
    (Set.iUnion_mono hK_sub)
    (fun i u hu huB => by
      obtain ⟨u_exit, β, hβ0, hβ1, hu_sp, hβ_ok⟩ := swAlphaBody_convex_patch_exit_ray
        (hK_cpt i) (hK_conv i) (hrb0 i) (hro_gt i) (hK_sub i) hu
        (fun hm => huB (Set.mem_iUnion.mpr ⟨i, hm⟩))
      refine ⟨u_exit, β, hβ0, hβ1, hu_sp, fun t => ⟨(hβ_ok t).1, fun hmU => ?_⟩⟩
      rcases Set.mem_iUnion.mp hmU with ⟨k, hk⟩
      by_cases hki : k = i
      · subst hki; exact (hβ_ok t).2 hk
      · have hlt : ‖β t - c_b k‖ < r_b k := by simpa [Metric.mem_ball, dist_eq_norm] using hK_sub k hk
        have hle : ‖β t - c_b i‖ ≤ r_out i := by simpa [Metric.mem_closedBall, dist_eq_norm] using (hβ_ok t).1
        have htri := norm_sub_norm_le (c_b i - c_b k) (c_b i - β t)
        rw [show (c_b i - c_b k) - (c_b i - β t) = β t - c_b k by abel, norm_sub_rev (c_b i) (β t)] at htri
        linarith [hro_pw (Ne.symm hki), hro_gt k])
    hu₀ hu₁ (fun hm => by rcases Set.mem_iUnion.mp hm with ⟨i, hi⟩; exact hu₀_K i hi)
    (fun hm => by rcases Set.mem_iUnion.mp hm with ⟨i, hi⟩; exact hu₁_K i hi)
  exact ⟨α, h0, h1, fun t => ⟨(hok t).1, fun i hm => (hok t).2 (Set.mem_iUnion.mpr ⟨i, hm⟩)⟩⟩

/-- **Universal-Cover Punctured-Torus Path Avoiding Pairwise-Disjoint Closed Angle-Balls**:
Given `n` angle centers `c_t i ∈ [-π, π]²` and radii `0 < r_t i < π / 4` whose `2π ℤ²`-translates
are pairwise disjoint and avoid `(0, 0)`, ANY `(θ₀, φ₀) ∈ torusPunctured2D` outside all projected
closed balls connects to `torusPuncturedBdry` inside `torusPunctured2D` avoiding all balls! -/
theorem swAlphaBody_puncturedTorus_path_avoiding_balls
    {n : ℕ} {c_t : Fin n → Euc 2} {r_t : Fin n → ℝ}
    (hct_box : ∀ i (k : Fin 2), |(c_t i) k| ≤ Real.pi)
    (hrt0 : ∀ i, 0 < r_t i)
    (hrt_small : ∀ i, r_t i < Real.pi / 4)
    (hct_pw : ∀ (i j : Fin n) (m₀ m₁ : ℤ),
      (i = j → (m₀, m₁) ≠ (0, 0)) →
      r_t i + r_t j < ‖c_t i - (c_t j + WithLp.toLp 2 ![2 * Real.pi * (m₀ : ℝ), 2 * Real.pi * (m₁ : ℝ)])‖)
    (hct_zero : ∀ (i : Fin n) (m₀ m₁ : ℤ),
      r_t i < ‖c_t i + WithLp.toLp 2 ![2 * Real.pi * (m₀ : ℝ), 2 * Real.pi * (m₁ : ℝ)]‖)
    (θ₀ φ₀ : BoundaryS1) (hmem : (θ₀, φ₀) ∈ torusPunctured2D)
    (hnot_hit : ∀ (i : Fin n) (z : Euc 2),
      r2bUnitCircle (z 0) = θ₀ → r2bUnitCircle (z 1) = φ₀ → r_t i < ‖z - c_t i‖) :
    ∃ γ : C(unitInterval, BoundaryS1 × BoundaryS1),
      γ 0 = (θ₀, φ₀) ∧
      γ 1 ∈ torusPuncturedBdry ∧
      (∀ s : unitInterval, γ s ∈ torusPunctured2D) ∧
      (∀ (s : unitInterval) (i : Fin n) (z : Euc 2),
        r2bUnitCircle (z 0) = (γ s).1 → r2bUnitCircle (z 1) = (γ s).2 → r_t i < ‖z - c_t i‖) := by
  classical
  obtain ⟨α₀, hα_lo, hα_hi, hα_eq⟩ := s32c_exists_angle_boundaryS1 θ₀
  obtain ⟨β₀, hβ_lo, hβ_hi, hβ_eq⟩ := s32c_exists_angle_boundaryS1 φ₀
  let x₀ : Euc 2 := WithLp.toLp 2 ![α₀, β₀]
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    have hα0 : α₀ = 0 := by simpa [x₀] using congrArg (fun w : Euc 2 => w 0) h0
    have hβ0 : β₀ = 0 := by simpa [x₀] using congrArg (fun w : Euc 2 => w 1) h0
    have h1 := hmem
    change (1 / 16 : ℝ) ≤ ‖(θ₀ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ₀ : Euc 2) - torusBaseE0‖ ^ 2 at h1
    rw [← hα_eq, ← hβ_eq, hα0, hβ0, s32c_unitCircle_dist_sq_base] at h1
    simp at h1; norm_num at h1
  let shift : Fin 3 × Fin 3 → ℤ × ℤ := fun p => ((p.1.1 : ℤ) - 1, (p.2.1 : ℤ) - 1)
  let shiftVec : ℤ × ℤ → Euc 2 := fun m => WithLp.toLp 2 ![2 * Real.pi * (m.1 : ℝ), 2 * Real.pi * (m.2 : ℝ)]
  let I := Fin n × (Fin 3 × Fin 3)
  let cI : I → Euc 2 := fun q => c_t q.1 + shiftVec (shift q.2)
  let ρI : I → ℝ := fun q => r_t q.1
  have hshift_inj : Function.Injective shift := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have h1 : (a₁.1 : ℤ) = (a₂.1 : ℤ) := by linarith [congrArg Prod.fst h]
    have h2 : (b₁.1 : ℤ) = (b₂.1 : ℤ) := by linarith [congrArg Prod.snd h]
    exact Prod.ext (Fin.ext (Int.ofNat.inj h1)) (Fin.ext (Int.ofNat.inj h2))
  have hI_pw : Pairwise fun q₁ q₂ : I => ρI q₁ + ρI q₂ < ‖cI q₁ - cI q₂‖ := by
    intro q₁ q₂ hne
    let m : ℤ × ℤ := ((shift q₂.2).1 - (shift q₁.2).1, (shift q₂.2).2 - (shift q₁.2).2)
    have hdiff : cI q₁ - cI q₂ = c_t q₁.1 - (c_t q₂.1 + shiftVec m) := by
      ext k; fin_cases k <;> simp [cI, shiftVec, m] <;> ring
    rw [hdiff]
    refine hct_pw q₁.1 q₂.1 m.1 m.2 fun hi => ?_
    intro hm; apply hne; apply Prod.ext hi; apply hshift_inj
    apply Prod.ext <;> [linarith [congrArg Prod.fst hm]; linarith [congrArg Prod.snd hm]]
  have hI_x0 : ∀ q : I, ρI q < ‖x₀ - cI q‖ := fun q => by
    let z : Euc 2 := x₀ - shiftVec (shift q.2)
    have hz0 : r2bUnitCircle (z 0) = θ₀ := by
      have : z 0 = α₀ - (shift q.2).1 * (2 * Real.pi) := by simp [z, x₀, shiftVec]; ring
      rw [this, ← hα_eq]; apply Subtype.ext; ext k; fin_cases k
      · change Real.cos (α₀ - (shift q.2).1 * (2 * Real.pi)) * 1 - Real.sin _ * 0 = Real.cos α₀ * 1 - Real.sin α₀ * 0
        simp [Real.cos_sub_int_mul_two_pi]
      · change Real.sin (α₀ - (shift q.2).1 * (2 * Real.pi)) * 1 + Real.cos _ * 0 = Real.sin α₀ * 1 + Real.cos α₀ * 0
        simp [Real.sin_sub_int_mul_two_pi]
    have hz1 : r2bUnitCircle (z 1) = φ₀ := by
      have : z 1 = β₀ - (shift q.2).2 * (2 * Real.pi) := by simp [z, x₀, shiftVec]; ring
      rw [this, ← hβ_eq]; apply Subtype.ext; ext k; fin_cases k
      · change Real.cos (β₀ - (shift q.2).2 * (2 * Real.pi)) * 1 - Real.sin _ * 0 = Real.cos β₀ * 1 - Real.sin β₀ * 0
        simp [Real.cos_sub_int_mul_two_pi]
      · change Real.sin (β₀ - (shift q.2).2 * (2 * Real.pi)) * 1 + Real.cos _ * 0 = Real.sin β₀ * 1 + Real.cos β₀ * 0
        simp [Real.sin_sub_int_mul_two_pi]
    have hsub : x₀ - cI q = z - c_t q.1 := by dsimp only [z, cI]; abel
    rw [hsub]; exact hnot_hit q.1 z hz0 hz1
  have hI_zero : ∀ q : I, ρI q < ‖(0 : Euc 2) - cI q‖ := fun q => by
    rw [zero_sub, norm_neg]; exact hct_zero q.1 (shift q.2).1 (shift q.2).2
  have hmargin : ∀ q : I, ∃ rq : ℝ,
      ρI q < rq ∧ rq < Real.pi / 4 ∧ rq < ‖x₀ - cI q‖ ∧ rq < ‖(0 : Euc 2) - cI q‖ ∧
      ∀ q' : I, q' ≠ q → rq - ρI q < (‖cI q - cI q'‖ - (ρI q + ρI q')) / 2 := by
    intro q
    let gaps : Finset ℝ := (Finset.univ.erase q).image fun q' => (‖cI q - cI q'‖ - (ρI q + ρI q')) / 2
    let δ_g : ℝ := if h : gaps.Nonempty then gaps.min' h else 1
    have hδg0 : 0 < δ_g := by
      dsimp only [δ_g]; split_ifs with h
      · rcases Finset.mem_image.mp (Finset.min'_mem gaps h) with ⟨q', hq', _⟩
        linarith [hI_pw (Finset.mem_erase.mp hq').1.symm]
      · exact zero_lt_one
    let δ : ℝ := min (min (Real.pi / 4 - ρI q) (min (‖x₀ - cI q‖ - ρI q) (‖(0 : Euc 2) - cI q‖ - ρI q))) δ_g / 2
    have hδ0 : 0 < δ := by
      have h1 : 0 < Real.pi / 4 - ρI q := by linarith [hrt_small q.1]
      have h2 : 0 < ‖x₀ - cI q‖ - ρI q := by linarith [hI_x0 q]
      have h3 : 0 < ‖(0 : Euc 2) - cI q‖ - ρI q := by linarith [hI_zero q]
      positivity
    refine ⟨ρI q + δ, by linarith, ?_, ?_, ?_, fun q' hne => ?_⟩
    · have : δ ≤ (Real.pi / 4 - ρI q) / 2 :=
        div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
      linarith [hrt_small q.1]
    · have : δ ≤ (‖x₀ - cI q‖ - ρI q) / 2 :=
        div_le_div_of_nonneg_right ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (by norm_num)
      linarith [hI_x0 q]
    · have : δ ≤ (‖(0 : Euc 2) - cI q‖ - ρI q) / 2 :=
        div_le_div_of_nonneg_right ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (by norm_num)
      linarith [hI_zero q]
    · have hm : (‖cI q - cI q'‖ - (ρI q + ρI q')) / 2 ∈ gaps :=
        Finset.mem_image.mpr ⟨q', Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, rfl⟩
      have hne' : gaps.Nonempty := ⟨_, hm⟩
      have hle : δ_g ≤ (‖cI q - cI q'‖ - (ρI q + ρI q')) / 2 := by
        dsimp only [δ_g]; simp only [hne', ↓reduceDIte]; exact Finset.min'_le _ _ hm
      have : δ ≤ δ_g / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      linarith [hδg0]
  choose r hr_gt hr_pi4 hr_x0 hr_zero hr_gap using hmargin
  have hr_pw : Pairwise fun q₁ q₂ : I => r q₁ + r q₂ < ‖cI q₁ - cI q₂‖ := fun q₁ q₂ hne => by
    have h1 := hr_gap q₁ q₂ hne.symm
    have h2 := hr_gap q₂ q₁ hne
    rw [norm_sub_rev (cI q₂) (cI q₁)] at h2; linarith
  let v : Euc 2 := -x₀
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (neg_ne_zero.mpr hx₀_ne)
  let u_v : Euc 2 := ‖v‖⁻¹ • v
  let n_v : Euc 2 := WithLp.toLp 2 ![-(u_v 1), u_v 0]
  have huv_norm : ‖u_v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have huv_sq : u_v 0 ^ 2 + u_v 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) huv_norm
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hcoord_sq : ∀ s h : ℝ, ‖s • u_v + h • n_v‖ ^ 2 = s ^ 2 + h ^ 2 := fun s h => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, n_v, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [huv_sq]
  have hdecomp : ∀ w : Euc 2, w = (inner ℝ w u_v) • u_v + (inner ℝ w n_v) • n_v := fun w => by
    ext k; fin_cases k
    · change w 0 = inner ℝ w u_v * u_v 0 + inner ℝ w n_v * n_v 0
      simp only [n_v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]; linear_combination -(w 0) * huv_sq
    · change w 1 = inner ℝ w u_v * u_v 1 + inner ℝ w n_v * n_v 1
      simp only [n_v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]; linear_combination -(w 1) * huv_sq
  let L : ℝ → Euc 2 := fun t => (1 - t) • x₀
  have hL_c : Continuous L := (continuous_const.sub continuous_id).smul continuous_const
  let s_fn : I → ℝ → ℝ := fun q t => inner ℝ (L t - cI q) u_v
  let h_val : I → ℝ := fun q => inner ℝ (x₀ - cI q) n_v
  have h_const : ∀ (q : I) (t : ℝ), inner ℝ (L t - cI q) n_v = h_val q := fun q t => by
    have hdiff : L t - cI q = (x₀ - cI q) + (t * ‖v‖) • u_v := by
      dsimp only [L, u_v, v]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ hv_pos.ne', mul_one]; module
    have horth : inner ℝ u_v n_v = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [n_v]; ring
    rw [hdiff, inner_add_left, inner_smul_left]; simp [horth, h_val]
  let sgn : I → ℝ := fun q => if 0 ≤ h_val q then 1 else -1
  have hsgn_sq : ∀ q, sgn q ^ 2 = 1 := fun q => by dsimp only [sgn]; split_ifs <;> norm_num
  have hsgn_mul : ∀ q, sgn q * |h_val q| = h_val q := fun q => by
    dsimp only [sgn]; split_ifs with h0
    · rw [one_mul, abs_of_nonneg h0]
    · rw [abs_of_neg (not_le.mp h0)]; ring
  let α_q : I → ℝ → Euc 2 := fun q t =>
    cI q + s_fn q t • u_v + (sgn q * Real.sqrt (max (h_val q ^ 2) (r q ^ 2 - s_fn q t ^ 2))) • n_v
  have hαq_c : ∀ q, Continuous (α_q q) := fun q => by
    have hs_c : Continuous (s_fn q) := (hL_c.sub continuous_const).inner continuous_const
    exact (continuous_const.add (hs_c.smul continuous_const)).add
      ((continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_const.max (continuous_const.sub (hs_c.pow 2))))).smul continuous_const)
  have hαq_eq_L : ∀ (q : I) (t : ℝ), r q ≤ ‖L t - cI q‖ → α_q q t = L t := fun q t hge => by
    have hnsq : ‖L t - cI q‖ ^ 2 = s_fn q t ^ 2 + h_val q ^ 2 := by
      have hd := hdecomp (L t - cI q); rw [h_const q t] at hd; conv_lhs => rw [hd]; exact hcoord_sq _ _
    have hmax : max (h_val q ^ 2) (r q ^ 2 - s_fn q t ^ 2) = h_val q ^ 2 := by
      apply max_eq_left; have hr0 : 0 ≤ r q := (hrt0 q.1).le.trans (hr_gt q).le; nlinarith
    dsimp only [α_q]; rw [hmax, Real.sqrt_sq_eq_abs, hsgn_mul q]
    have hd := hdecomp (L t - cI q); rw [h_const q t] at hd
    calc cI q + s_fn q t • u_v + h_val q • n_v = cI q + (s_fn q t • u_v + h_val q • n_v) := add_assoc _ _ _
      _ = cI q + (L t - cI q) := by rw [← hd]
      _ = L t := add_sub_cancel _ _
  have hαq_sp : ∀ (q : I) (t : ℝ), ‖L t - cI q‖ < r q → ‖α_q q t - cI q‖ = r q := fun q t hlt => by
    have hnsq : ‖L t - cI q‖ ^ 2 = s_fn q t ^ 2 + h_val q ^ 2 := by
      have hd := hdecomp (L t - cI q); rw [h_const q t] at hd; conv_lhs => rw [hd]; exact hcoord_sq _ _
    have hr0 : 0 < r q := (hrt0 q.1).trans (hr_gt q)
    have hmax : max (h_val q ^ 2) (r q ^ 2 - s_fn q t ^ 2) = r q ^ 2 - s_fn q t ^ 2 := by
      apply max_eq_right; nlinarith [norm_nonneg (L t - cI q)]
    have hnn : 0 ≤ r q ^ 2 - s_fn q t ^ 2 := by nlinarith [sq_nonneg (h_val q), norm_nonneg (L t - cI q)]
    have hsub : α_q q t - cI q = s_fn q t • u_v + (sgn q * Real.sqrt (r q ^ 2 - s_fn q t ^ 2)) • n_v := by
      dsimp only [α_q]; rw [hmax]; abel
    have hsq : ‖α_q q t - cI q‖ ^ 2 = r q ^ 2 := by
      rw [hsub, hcoord_sq, mul_pow, hsgn_sq q, one_mul, Real.sq_sqrt hnn]; ring
    nlinarith [norm_nonneg (α_q q t - cI q), hr0]
  let αFun : ℝ → Euc 2 := fun t => L t + ∑ q : I, (α_q q t - L t)
  have hα_c : Continuous αFun :=
    hL_c.add (continuous_finsetSum _ fun q _ => (hαq_c q).sub hL_c)
  have hα0 : αFun 0 = x₀ := by
    have hL0 : L 0 = x₀ := by simp [L]
    dsimp only [αFun]; rw [hL0, Finset.sum_eq_zero fun q _ => by
      rw [← hL0, hαq_eq_L q 0 (by rw [hL0]; exact (hr_x0 q).le), hL0, sub_self], add_zero]
  have hα1 : αFun 1 = 0 := by
    have hL1 : L 1 = 0 := by simp [L]
    dsimp only [αFun]; rw [hL1, Finset.sum_eq_zero fun q _ => by
      rw [← hL1, hαq_eq_L q 1 (by rw [hL1]; exact (hr_zero q).le), hL1, sub_self], add_zero]
  have hα_props : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∀ q : I, ρI q < ‖αFun t - cI q‖) ∧ ‖αFun t - L t‖ < Real.pi / 2 := fun t _ => by
    by_cases hex : ∃ q₀ : I, ‖L t - cI q₀‖ < r q₀
    · rcases hex with ⟨q₀, hq₀⟩
      have hoth : ∀ q : I, q ≠ q₀ → α_q q t - L t = 0 := fun q hne => by
        have hge : r q ≤ ‖L t - cI q‖ := by
          have htri := norm_sub_norm_le (cI q₀ - cI q) (cI q₀ - L t)
          rw [show (cI q₀ - cI q) - (cI q₀ - L t) = L t - cI q by abel, norm_sub_rev (cI q₀) (L t)] at htri
          linarith [hr_pw hne.symm]
        rw [hαq_eq_L q t hge, sub_self]
      have hEq : αFun t = α_q q₀ t := by
        dsimp only [αFun]
        rw [Finset.sum_eq_single q₀ (fun q _ h => hoth q h) (fun h => (h (Finset.mem_univ _)).elim)]; abel
      rw [hEq]; have hsp := hαq_sp q₀ t hq₀
      refine ⟨fun q => ?_, ?_⟩
      · by_cases h : q = q₀
        · subst h; rw [hsp]; exact hr_gt q
        · have htri := norm_sub_norm_le (cI q - cI q₀) (α_q q₀ t - cI q₀)
          rw [show (cI q - cI q₀) - (α_q q₀ t - cI q₀) = cI q - α_q q₀ t by abel,
            norm_sub_rev (cI q) (α_q q₀ t), hsp] at htri
          linarith [hr_pw h, hr_gt q]
      · calc ‖α_q q₀ t - L t‖ = ‖(α_q q₀ t - cI q₀) + (cI q₀ - L t)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖α_q q₀ t - cI q₀‖ + ‖cI q₀ - L t‖ := norm_add_le _ _
          _ = r q₀ + ‖L t - cI q₀‖ := by rw [hsp, norm_sub_rev]
          _ < r q₀ + r q₀ := by linarith
          _ < Real.pi / 2 := by linarith [hr_pi4 q₀]
    · push Not at hex
      have hEq : αFun t = L t := by
        dsimp only [αFun]; rw [Finset.sum_eq_zero fun q _ => by rw [hαq_eq_L q t (hex q), sub_self], add_zero]
      rw [hEq]; refine ⟨fun q => (hr_gt q).trans_le (hex q), by rw [sub_self, norm_zero]; positivity⟩
  have hα_all_Z : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (i : Fin n) (m₀ m₁ : ℤ),
      r_t i < ‖αFun t - (c_t i + shiftVec (m₀, m₁))‖ := fun t ht i m₀ m₁ => by
    by_cases hbox : (-1 : ℤ) ≤ m₀ ∧ m₀ ≤ 1 ∧ (-1 : ℤ) ≤ m₁ ∧ m₁ ≤ 1
    · rcases hbox with ⟨h0l, h0h, h1l, h1h⟩
      let a : Fin 3 := ⟨(m₀ + 1).toNat, by omega⟩
      let b : Fin 3 := ⟨(m₁ + 1).toNat, by omega⟩
      have hsh : shift (a, b) = (m₀, m₁) := by dsimp only [shift, a, b]; apply Prod.ext <;> omega
      have h := (hα_props t ht).1 (i, (a, b))
      simpa [cI, ρI, hsh] using h
    · have hbig : (2 : ℝ) * Real.pi ≤ ‖L t - (c_t i + shiftVec (m₀, m₁))‖ := by
        have hLt_box : ∀ k : Fin 2, |(L t) k| ≤ Real.pi := fun k => by
          change |(1 - t) * x₀ k| ≤ Real.pi
          rw [abs_mul, abs_of_nonneg (by linarith [ht.2])]
          have hx : |x₀ k| ≤ Real.pi := by
            fin_cases k
            · simpa [x₀] using abs_le.mpr ⟨hα_lo, hα_hi⟩
            · simpa [x₀] using abs_le.mpr ⟨hβ_lo, hβ_hi⟩
          nlinarith [ht.1, ht.2, abs_nonneg (x₀ k), Real.pi_pos]
        have h2 : (m₀ ≤ -2 ∨ 2 ≤ m₀) ∨ (m₁ ≤ -2 ∨ 2 ≤ m₁) := by omega
        rcases h2 with h2 | h2
        · have hge : (4 : ℝ) * Real.pi ≤ |2 * Real.pi * (m₀ : ℝ)| := by
            have hm : (2 : ℝ) ≤ |(m₀ : ℝ)| := by
              rcases h2 with h | h
              · have : (m₀ : ℝ) ≤ -2 := by exact_mod_cast h
                rw [abs_of_neg (by linarith)]; linarith
              · have : (2 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast h
                rw [abs_of_nonneg (by linarith)]; linarith
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]; nlinarith [Real.pi_pos]
          have hc0 := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (L t - (c_t i + shiftVec (m₀, m₁))) 0
          have htri := abs_sub_abs_le_abs_sub (2 * Real.pi * (m₀ : ℝ)) ((L t) 0 - (c_t i) 0)
          have hrew : 2 * Real.pi * (m₀ : ℝ) - ((L t) 0 - (c_t i) 0) =
              -((L t - (c_t i + shiftVec (m₀, m₁))) 0) := by simp [shiftVec]; ring
          rw [hrew, abs_neg] at htri
          have hsum : |(L t) 0 - (c_t i) 0| ≤ 2 * Real.pi := by
            linarith [abs_sub ((L t) 0) ((c_t i) 0), hLt_box 0, hct_box i 0]
          linarith
        · have hge : (4 : ℝ) * Real.pi ≤ |2 * Real.pi * (m₁ : ℝ)| := by
            have hm : (2 : ℝ) ≤ |(m₁ : ℝ)| := by
              rcases h2 with h | h
              · have : (m₁ : ℝ) ≤ -2 := by exact_mod_cast h
                rw [abs_of_neg (by linarith)]; linarith
              · have : (2 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast h
                rw [abs_of_nonneg (by linarith)]; linarith
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]; nlinarith [Real.pi_pos]
          have hc1 := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (L t - (c_t i + shiftVec (m₀, m₁))) 1
          have htri' := abs_sub_abs_le_abs_sub (2 * Real.pi * (m₁ : ℝ)) ((L t) 1 - (c_t i) 1)
          have hrew : 2 * Real.pi * (m₁ : ℝ) - ((L t) 1 - (c_t i) 1) =
              -((L t - (c_t i + shiftVec (m₀, m₁))) 1) := by simp [shiftVec]; ring
          rw [hrew, abs_neg] at htri'
          have hsum : |(L t) 1 - (c_t i) 1| ≤ 2 * Real.pi := by
            linarith [abs_sub ((L t) 1) ((c_t i) 1), hLt_box 1, hct_box i 1]
          linarith
      have htri := norm_sub_norm_le (L t - (c_t i + shiftVec (m₀, m₁))) (L t - αFun t)
      rw [show (L t - (c_t i + shiftVec (m₀, m₁))) - (L t - αFun t) = αFun t - (c_t i + shiftVec (m₀, m₁)) by abel,
        norm_sub_rev (L t) (αFun t)] at htri
      linarith [(hα_props t ht).2, hrt_small i, Real.pi_pos]
  let Qfn : ℝ → ℝ := fun t =>
    ‖(r2bUnitCircle ((αFun t) 0) : Euc 2) - torusBaseE0‖ ^ 2 +
    ‖(r2bUnitCircle ((αFun t) 1) : Euc 2) - torusBaseE0‖ ^ 2
  have hQ_c : Continuous Qfn :=
    ((((continuous_subtype_val.comp (r2bUnitCircle_continuous.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hα_c))).sub continuous_const).norm.pow 2).add
     (((continuous_subtype_val.comp (r2bUnitCircle_continuous.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hα_c))).sub continuous_const).norm.pow 2))
  have hQ0 : (1 / 16 : ℝ) ≤ Qfn 0 := by
    dsimp only [Qfn]; rw [hα0]
    change (1 / 16 : ℝ) ≤ ‖(r2bUnitCircle α₀ : Euc 2) - torusBaseE0‖ ^ 2 +
      ‖(r2bUnitCircle β₀ : Euc 2) - torusBaseE0‖ ^ 2
    rw [hα_eq, hβ_eq]; exact hmem
  have hQ1 : Qfn 1 = 0 := by
    dsimp only [Qfn]; rw [hα1]; simp only [PiLp.zero_apply]
    rw [s32c_unitCircle_dist_sq_base]; simp
  let S_hit : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | Qfn t ≤ 1 / 16}
  have hShit_cl : IsClosed S_hit := isClosed_Icc.inter (isClosed_le hQ_c continuous_const)
  have hShit_ne : S_hit.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [hQ1]; norm_num⟩
  have hShit_bdd : BddBelow S_hit := ⟨0, fun _ ht => ht.1.1⟩
  let t_star : ℝ := sInf S_hit
  have ht_mem : t_star ∈ S_hit := hShit_cl.csInf_mem hShit_ne hShit_bdd
  have hQ_gt : ∀ t : ℝ, 0 ≤ t → t < t_star → (1 / 16 : ℝ) < Qfn t := fun t ht0 htlt => by
    by_contra hle; push Not at hle
    linarith [csInf_le hShit_bdd (show t ∈ S_hit from ⟨⟨ht0, htlt.le.trans ht_mem.1.2⟩, hle⟩)]
  have hQ_star : Qfn t_star = 1 / 16 := by
    apply le_antisymm ht_mem.2
    by_cases h0 : t_star = 0
    · rw [h0]; exact hQ0
    · have htpos : 0 < t_star := lt_of_le_of_ne ht_mem.1.1 (Ne.symm h0)
      by_contra hlt; push Not at hlt
      obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp (isOpen_lt hQ_c continuous_const) t_star hlt
      let t' : ℝ := t_star - min (t_star / 2) (δ / 2)
      have ht'0 : 0 ≤ t' := by dsimp only [t']; linarith [min_le_left (t_star / 2) (δ / 2)]
      have ht'lt : t' < t_star := by dsimp only [t']; linarith [lt_min (half_pos htpos) (half_pos hδ0)]
      have hdist : dist t' t_star < δ := by
        rw [Real.dist_eq, show t' - t_star = -(min (t_star / 2) (δ / 2)) by dsimp only [t']; ring,
          abs_neg, abs_of_pos (lt_min (half_pos htpos) (half_pos hδ0))]
        linarith [min_le_right (t_star / 2) (δ / 2)]
      have hlt' : Qfn t' < 1 / 16 := hδ (Metric.mem_ball.mpr hdist)
      linarith [hlt', hQ_gt t' ht'0 ht'lt]
  have hmul_c : Continuous (fun s : unitInterval => s.1 * t_star) :=
    continuous_subtype_val.mul continuous_const
  have hγ0_c : Continuous (fun s : unitInterval => r2bUnitCircle ((αFun (s.1 * t_star)) 0)) :=
    r2bUnitCircle_continuous.comp (show Continuous (fun s : unitInterval => (αFun (s.1 * t_star)) 0) from
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (hα_c.comp hmul_c))
  have hγ1_c : Continuous (fun s : unitInterval => r2bUnitCircle ((αFun (s.1 * t_star)) 1)) :=
    r2bUnitCircle_continuous.comp (show Continuous (fun s : unitInterval => (αFun (s.1 * t_star)) 1) from
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (hα_c.comp hmul_c))
  let γ : C(unitInterval, BoundaryS1 × BoundaryS1) :=
    ⟨fun s => (r2bUnitCircle ((αFun (s.1 * t_star)) 0), r2bUnitCircle ((αFun (s.1 * t_star)) 1)),
     hγ0_c.prodMk hγ1_c⟩
  have hunit_eq_int : ∀ a b : ℝ, r2bUnitCircle a = r2bUnitCircle b →
      ∃ m : ℤ, b - a = 2 * Real.pi * (m : ℝ) := fun a b hab => by
    have hc : Real.cos a = Real.cos b := by
      have h0 := congrArg (fun w : BoundaryS1 => (w : Euc 2) 0) hab
      simpa [(bdyV2_r2bUnitCircle_coords a).1, (bdyV2_r2bUnitCircle_coords b).1] using h0
    have hs : Real.sin a = Real.sin b := by
      have h1 := congrArg (fun w : BoundaryS1 => (w : Euc 2) 1) hab
      simpa [(bdyV2_r2bUnitCircle_coords a).2, (bdyV2_r2bUnitCircle_coords b).2] using h1
    have hcos_sub : Real.cos (b - a) = 1 := by
      rw [Real.cos_sub, ← hc, ← hs]; nlinarith [Real.cos_sq_add_sin_sq a]
    have hsin_sub : Real.sin (b - a) = 0 := by
      rw [Real.sin_sub, ← hc, ← hs]; ring
    have hexp : Complex.exp (((b - a : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_sub, hsin_sub]
      simp
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp
    have hm' : ((b - a : ℝ) : ℂ) * Complex.I = ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I := by
      rw [hm]; push_cast; ring
    have hre := congrArg Complex.re (mul_right_cancel₀ Complex.I_ne_zero hm')
    simp only [Complex.ofReal_re] at hre
    exact ⟨m, hre⟩
  refine ⟨γ, ?_, ?_, fun s => ?_, fun s i z hz0 hz1 => ?_⟩
  · change (r2bUnitCircle ((αFun ((0 : ℝ) * t_star)) 0),
      r2bUnitCircle ((αFun ((0 : ℝ) * t_star)) 1)) = (θ₀, φ₀)
    rw [zero_mul, hα0]
    exact Prod.ext (by simpa [x₀] using hα_eq) (by simpa [x₀] using hβ_eq)
  · change Qfn ((1 : ℝ) * t_star) = 1 / 16; rw [one_mul]; exact hQ_star
  · change (1 / 16 : ℝ) ≤ Qfn (s.1 * t_star)
    by_cases hs1 : s.1 * t_star = t_star
    · rw [hs1, hQ_star]
    · have hlt : s.1 * t_star < t_star := lt_of_le_of_ne (mul_le_of_le_one_left ht_mem.1.1 s.2.2) hs1
      exact (hQ_gt (s.1 * t_star) (mul_nonneg s.2.1 ht_mem.1.1) hlt).le
  · obtain ⟨m₀, hm₀⟩ := hunit_eq_int (z 0) ((αFun (s.1 * t_star)) 0) hz0
    obtain ⟨m₁, hm₁⟩ := hunit_eq_int (z 1) ((αFun (s.1 * t_star)) 1) hz1
    have hz_eq : z - c_t i = αFun (s.1 * t_star) - (c_t i + shiftVec (m₀, m₁)) := by
      ext k; fin_cases k
      · simp [shiftVec]; linarith
      · simp [shiftVec]; linarith
    rw [hz_eq]
    exact hα_all_Z (s.1 * t_star)
      ⟨mul_nonneg s.2.1 ht_mem.1.1, (mul_le_of_le_one_left ht_mem.1.1 s.2.2).trans ht_mem.1.2⟩ i m₀ m₁

end PuncturedSurfacePathToolbox

/-! ## Section 2: Per-Stage `V3B` Avoidance Interface (`SwAlphaBodyV3BStageClear`) & `A_clean` Guard Trim -/

section V3BStageInterface

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Per-Stage `V3B` `K_bB`-Avoidance Invariant (`SwAlphaBodyV3BStageClear`)**:
Minimal 4-field unobstructed weakening of frozen `V3`'s global `Disjoint (st \ ∂) K_bB`
(board `#229`/`#231`/`#236`/`#238`):
1. `hTor_clear`: all genus tori `st.torusMap j₂` avoid `K_bB` (automatically implies seam clearance!);
2. `hOuter_clear`: outer base collar `{3/4 ≤ ‖u‖ < 1} × ClosedD2` avoids `K_bB` (matches `BdyV2_05B`
   seam-collar anchor caps at `t ∈ [t_lo, t_hi] ⊆ (0, 1/4]` AND `ofMultiPuncturedBase`!);
3. `hFiber_iff`: on the open base (`‖u‖ < 1`, outside open puncture balls), `K_bB`-membership is
   independent of the normal fiber `v ∈ ClosedD2`;
4. `hPath_clear`: the `K_bB`-clear open punctured base is path-connected. -/
structure SwAlphaBodyV3BStageClear
    {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b) (K_bB : Set M) : Prop where
  hTor_clear : ∀ j₂ : Fin st.toThickened.genus,
    Disjoint (st.torusMap j₂ '' modelPuncturedTorus4D) K_bB
  hOuter_clear : ∀ (u : Euc 2) (v : ClosedD2),
    (3 / 4 : ℝ) ≤ ‖u‖ → ‖u‖ < 1 →
      st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ K_bB
  hFiber_iff : ∀ (u : Euc 2),
    ‖u‖ < 1 →
    (∀ j₂ : Fin st.toThickened.genus,
      punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) →
    ∀ v : ClosedD2,
      st.baseMap (euc2ProdToEuc4 (u, v.1)) ∈ K_bB ↔
        st.baseMap (euc2ProdToEuc4 (u, 0)) ∈ K_bB
  hPath_clear : ∀ (u₀ u₁ : Euc 2),
    u₀ ∈ swAlphaBodyOpenPuncturedBase st.toThickened.genus →
    u₁ ∈ swAlphaBodyOpenPuncturedBase st.toThickened.genus →
    st.baseMap (euc2ProdToEuc4 (u₀, 0)) ∉ K_bB →
    st.baseMap (euc2ProdToEuc4 (u₁, 0)) ∉ K_bB →
    ∃ α : C(unitInterval, Euc 2),
      α 0 = u₀ ∧ α 1 = u₁ ∧
      ∀ s : unitInterval,
        α s ∈ swAlphaBodyOpenPuncturedBase st.toThickened.genus ∧
        st.baseMap (euc2ProdToEuc4 (α s, 0)) ∉ K_bB

/-- Automatic puncture-seam clearance from `SwAlphaBodyV3BStageClear.hTor_clear` + `st.seam_glue`. -/
lemma SwAlphaBodyV3BStageClear.seam_clear
    {K' : Set M} {b : FramedDiskBoundary M K'}
    {st : SmoothModelSurfaceStage4D b} {K_bB : Set M}
    (hV3B : SwAlphaBodyV3BStageClear st K_bB)
    (j₂ : Fin st.toThickened.genus) (e_rad : BoundaryS1) (v : ClosedD2) :
    st.baseMap (euc2ProdToEuc4
      (punctureCenter st.toThickened.genus j₂ + punctureRadius st.toThickened.genus • e_rad.1,
       v.1)) ∉ K_bB := by
  let pat : attachingRegion := ⟨(boundaryS1ToD2 e_rad, v), e_rad.2⟩
  have hgl := st.seam_glue j₂ pat
  change st.baseMap (euc2ProdToEuc4
      (punctureCenter st.toThickened.genus j₂ + punctureRadius st.toThickened.genus • e_rad.1, v.1)) =
    st.torusMap j₂ (torusThickMap (st.seamParam j₂ e_rad).1.1.1 (st.seamParam j₂ e_rad).1.2.1 v.1) at hgl
  rw [hgl]
  exact Set.disjoint_left.mp (hV3B.hTor_clear j₂)
    ⟨_, ⟨((st.seamParam j₂ e_rad).1, v), ⟨le_of_eq (st.seamParam j₂ e_rad).2.symm, trivial⟩, rfl⟩, rfl⟩

lemma swAlphaBody_stage_basePt_not_bdry {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b) {p : StandardHandle}
    (hp : p ∈ puncturedDiscBase st.toThickened.genus st.genus_pos) (hplt : ‖(p.1 : Euc 2)‖ < 1) :
    st.baseMap (handleToEuc4 p) ∉ Set.range b.map := by
  rintro ⟨q, hq⟩
  have hq_pb := bdyV2_outerHalf_mem_puncturedDiscBase st.genus_pos (p := q.1)
    (by rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num)
  have hEq := st.injOn_base ⟨p, hp, rfl⟩ ⟨q.1, hq_pb, rfl⟩ (hq.symm.trans (st.agrees_b q).symm)
  have h1 := congrArg (fun w => ‖(euc4ToEuc2Prod w).1‖) hEq
  simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
  rw [mem_sphere_zero_iff_norm.mp q.2] at h1; linarith

lemma swAlphaBody_stage_basePt_not_torus {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b) {p : StandardHandle}
    (hp : p ∈ puncturedDiscBase st.toThickened.genus st.genus_pos)
    (j₂ : Fin st.toThickened.genus)
    (hout : punctureRadius st.toThickened.genus < ‖(p.1 : Euc 2) - punctureCenter st.toThickened.genus j₂‖) :
    st.baseMap (handleToEuc4 p) ∉ st.torusMap j₂ '' modelPuncturedTorus4D := by
  intro hm
  have hsm : st.baseMap (handleToEuc4 p) ∈
      st.baseMap '' (handleToEuc4 '' punctureSeam st.toThickened.genus j₂) := by
    rw [← st.base_inter_torus j₂]; exact ⟨⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩, hm⟩
  rcases hsm with ⟨_, ⟨q, hqs, rfl⟩, hqe⟩
  have hq_pb := punctureSeam_subset_puncturedDiscBase st.genus_pos j₂ hqs
  have hEq := st.injOn_base ⟨q, hq_pb, rfl⟩ ⟨p, hp, rfl⟩ hqe
  have h1 := congrArg (fun w => (euc4ToEuc2Prod w).1) hEq
  simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
  rw [← h1] at hout
  linarith [show ‖(q.1 : Euc 2) - punctureCenter st.toThickened.genus j₂‖ =
    punctureRadius st.toThickened.genus from hqs]

lemma swAlphaBody_stage_torusPt_not_bdry {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b) (j₂ : Fin st.toThickened.genus)
    {z : Euc4} (hz : z ∈ modelPuncturedTorus4D) :
    st.torusMap j₂ z ∉ Set.range b.map := by
  rintro ⟨q, hq⟩
  have hq_pb := bdyV2_outerHalf_mem_puncturedDiscBase st.genus_pos (p := q.1)
    (by rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num)
  have hsm : st.torusMap j₂ z ∈
      st.baseMap '' (handleToEuc4 '' punctureSeam st.toThickened.genus j₂) := by
    rw [← st.base_inter_torus j₂]
    exact ⟨⟨handleToEuc4 q.1, ⟨q.1, hq_pb, rfl⟩, (st.agrees_b q).trans hq⟩, ⟨z, hz, rfl⟩⟩
  rcases hsm with ⟨_, ⟨p, hps, rfl⟩, hpe⟩
  have hp_pb := punctureSeam_subset_puncturedDiscBase st.genus_pos j₂ hps
  have hEq := st.injOn_base ⟨p, hp_pb, rfl⟩ ⟨q.1, hq_pb, rfl⟩
    (hpe.trans (hq.symm.trans (st.agrees_b q).symm))
  have h1 := congrArg (fun w => ‖(euc4ToEuc2Prod w).1‖) hEq
  simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
  have hlt := punctureBall_norm_lt_quarter st.genus_pos j₂ (le_of_eq hps)
  rw [h1, mem_sphere_zero_iff_norm.mp q.2] at hlt; linarith

/-- Every classical `V3` stage (`Disjoint (st \ ∂) K_bB`) automatically satisfies `SwAlphaBodyV3BStageClear`. -/
theorem swAlphaBodyV3BStageClear_of_v3
    {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b) {K_bB : Set M}
    (hV3 : Disjoint (st.toThickened.thickening \ Set.range b.map) K_bB) :
    SwAlphaBodyV3BStageClear st K_bB where
  hTor_clear j₂ := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hkb
    exact Set.disjoint_left.mp hV3
      ⟨by rw [st.thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, z, hz, rfl⟩),
       swAlphaBody_stage_torusPt_not_bdry st j₂ hz⟩ hkb
  hOuter_clear u v hu1 hu2 hkb := by
    let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu2.le⟩, v)
    have hpb : p ∈ puncturedDiscBase st.toThickened.genus st.genus_pos :=
      bdyV2_outerHalf_mem_puncturedDiscBase st.genus_pos (p := p) (by linarith)
    exact Set.disjoint_left.mp hV3
      ⟨by rw [st.thickening_eq]; exact Or.inl ⟨handleToEuc4 p, ⟨p, hpb, rfl⟩, rfl⟩,
       swAlphaBody_stage_basePt_not_bdry st hpb hu2⟩ hkb
  hFiber_iff u hu1 hup v := by
    let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩, v)
    let p0 : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hp : p ∈ puncturedDiscBase st.toThickened.genus st.genus_pos := hup
    have hp0 : p0 ∈ puncturedDiscBase st.toThickened.genus st.genus_pos := hup
    have hn1 : st.baseMap (handleToEuc4 p) ∉ K_bB := fun hkb =>
      Set.disjoint_left.mp hV3
        ⟨by rw [st.thickening_eq]; exact Or.inl ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩,
         swAlphaBody_stage_basePt_not_bdry st hp hu1⟩ hkb
    have hn0 : st.baseMap (handleToEuc4 p0) ∉ K_bB := fun hkb =>
      Set.disjoint_left.mp hV3
        ⟨by rw [st.thickening_eq]; exact Or.inl ⟨handleToEuc4 p0, ⟨p0, hp0, rfl⟩, rfl⟩,
         swAlphaBody_stage_basePt_not_bdry st hp0 hu1⟩ hkb
    exact ⟨fun h => (hn1 h).elim, fun h => (hn0 h).elim⟩
  hPath_clear u₀ u₁ hu₀ hu₁ _ _ := by
    obtain ⟨α, h0, h1, hok⟩ := s32c_puncturedDisk_path_avoiding_balls
      (fun _ => punctureRadius_pos st.genus_pos) (swAlphaBody_puncture_in_unit st.genus_pos)
      (swAlphaBody_puncture_gap st.genus_pos) hu₀.1 hu₁.1 hu₀.2 hu₁.2
    refine ⟨α, h0, h1, fun s => ⟨hok s, fun hkb => ?_⟩⟩
    let p0 : StandardHandle := (⟨α s, mem_closedBall_zero_iff.mpr (hok s).1.le⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩)
    have hpb : p0 ∈ puncturedDiscBase st.toThickened.genus st.genus_pos := fun j => ((hok s).2 j).le
    exact Set.disjoint_left.mp hV3
      ⟨by rw [st.thickening_eq]; exact Or.inl ⟨handleToEuc4 p0, ⟨p0, hpb, rfl⟩, rfl⟩,
       swAlphaBody_stage_basePt_not_bdry st hpb (hok s).1⟩ hkb

/-- **Convex-Patch Constructor for `SwAlphaBodyV3BStageClear`**:
Whenever `st`'s open-base `K_bB`-hits coincide with a finite union of compact convex interior
patches `K_b i ⊆ ball (c_b i) (r_b i)` inside `{‖u‖ < 3/4}` (off all punctures), `SwAlphaBodyV3BStageClear`
holds unconditionally! -/
theorem swAlphaBodyV3BStageClear_of_convex_bad_sets
    {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b) {K_bB : Set M}
    {n : ℕ} {c_b : Fin n → Euc 2} {r_b : Fin n → ℝ} {K_b : Fin n → Set (Euc 2)}
    (hrb0 : ∀ i, 0 < r_b i)
    (hrb_34 : ∀ i, ‖c_b i‖ + r_b i < 3 / 4)
    (hrb_pw : Pairwise fun i k : Fin n => r_b i + r_b k < ‖c_b i - c_b k‖)
    (hrb_punc : ∀ (i : Fin n) (j : Fin st.toThickened.genus),
      r_b i + punctureRadius st.toThickened.genus < ‖c_b i - punctureCenter st.toThickened.genus j‖)
    (hK_cpt : ∀ i, IsCompact (K_b i))
    (hK_conv : ∀ i, Convex ℝ (K_b i))
    (hK_sub : ∀ i, K_b i ⊆ Metric.ball (c_b i) (r_b i))
    (hTor_clear : ∀ j₂ : Fin st.toThickened.genus,
      Disjoint (st.torusMap j₂ '' modelPuncturedTorus4D) K_bB)
    (hFiber_iff : ∀ (u : Euc 2), ‖u‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) →
      ∀ v : ClosedD2,
        st.baseMap (euc2ProdToEuc4 (u, v.1)) ∈ K_bB ↔ st.baseMap (euc2ProdToEuc4 (u, 0)) ∈ K_bB)
    (hHit_iff_K : ∀ u : Euc 2, u ∈ swAlphaBodyOpenPuncturedBase st.toThickened.genus →
      (st.baseMap (euc2ProdToEuc4 (u, 0)) ∈ K_bB ↔ ∃ i : Fin n, u ∈ K_b i)) :
    SwAlphaBodyV3BStageClear st K_bB where
  hTor_clear := hTor_clear
  hOuter_clear u v hu1 hu2 hkb := by
    have hup : ∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus < ‖u - punctureCenter st.toThickened.genus j₂‖ := fun j₂ => by
      by_contra hle; push Not at hle
      linarith [punctureBall_norm_lt_quarter st.genus_pos j₂ hle]
    have h0 := (hFiber_iff u hu2 (fun j₂ => (hup j₂).le) v).mp hkb
    obtain ⟨i, hi⟩ := (hHit_iff_K u ⟨hu2, hup⟩).mp h0
    have hlt : ‖u - c_b i‖ < r_b i := by simpa [Metric.mem_ball, dist_eq_norm] using hK_sub i hi
    have hnorm : ‖u‖ ≤ ‖c_b i‖ + ‖u - c_b i‖ := by
      calc ‖u‖ = ‖c_b i + (u - c_b i)‖ := by rw [add_sub_cancel]
        _ ≤ ‖c_b i‖ + ‖u - c_b i‖ := norm_add_le _ _
    linarith [hrb_34 i]
  hFiber_iff := hFiber_iff
  hPath_clear u₀ u₁ hu₀ hu₁ hu0_cl hu1_cl := by
    obtain ⟨α, h0, h1, hok⟩ := swAlphaBody_puncturedBase_path_avoiding_convex_patches st.genus_pos
      hrb0 (fun i => by linarith [hrb_34 i]) hrb_pw hrb_punc hK_cpt hK_conv hK_sub hu₀ hu₁
      (fun i hi => hu0_cl ((hHit_iff_K u₀ hu₀).mpr ⟨i, hi⟩))
      (fun i hi => hu1_cl ((hHit_iff_K u₁ hu₁).mpr ⟨i, hi⟩))
    exact ⟨α, h0, h1, fun s => ⟨(hok s).1, fun hkb => by
      obtain ⟨i, hi⟩ := (hHit_iff_K (α s) (hok s).1).mp hkb
      exact (hok s).2 i hi⟩⟩

/-- **Local-Exit Ball Constructor for `SwAlphaBodyV3BStageClear`**:
Works for ANY (possibly curved / non-convex!) `K_bB`-hit locus inside pairwise-disjoint interior
balls `ball (c_b i) (r_b i) ⊆ ball 0 (3/4)` as long as each ball admits a local `K_bB`-free exit
path to an enlarged sphere `sphere (c_b i) (r_out i)`! -/
theorem swAlphaBodyV3BStageClear_of_local_exit_balls
    {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b) {K_bB : Set M}
    {n : ℕ} {c_b : Fin n → Euc 2} {r_b r_out : Fin n → ℝ}
    (hrb0 : ∀ i, 0 < r_b i)
    (hro_gt : ∀ i, r_b i < r_out i)
    (hro_34 : ∀ i, ‖c_b i‖ + r_out i < 3 / 4)
    (hro_pw : Pairwise fun i k : Fin n => r_out i + r_out k < ‖c_b i - c_b k‖)
    (hro_punc : ∀ (i : Fin n) (j : Fin st.toThickened.genus),
      r_out i + punctureRadius st.toThickened.genus < ‖c_b i - punctureCenter st.toThickened.genus j‖)
    (hTor_clear : ∀ j₂ : Fin st.toThickened.genus,
      Disjoint (st.torusMap j₂ '' modelPuncturedTorus4D) K_bB)
    (hFiber_iff : ∀ (u : Euc 2), ‖u‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) →
      ∀ v : ClosedD2,
        st.baseMap (euc2ProdToEuc4 (u, v.1)) ∈ K_bB ↔ st.baseMap (euc2ProdToEuc4 (u, 0)) ∈ K_bB)
    (hHit_sub : ∀ u : Euc 2, u ∈ swAlphaBodyOpenPuncturedBase st.toThickened.genus →
      st.baseMap (euc2ProdToEuc4 (u, 0)) ∈ K_bB → ∃ i : Fin n, u ∈ Metric.ball (c_b i) (r_b i))
    (hLocalExit : ∀ (i : Fin n) (u : Euc 2),
      u ∈ Metric.closedBall (c_b i) (r_b i) →
      st.baseMap (euc2ProdToEuc4 (u, 0)) ∉ K_bB →
      ∃ (u_exit : Euc 2) (β : C(unitInterval, Euc 2)),
        β 0 = u ∧ β 1 = u_exit ∧ ‖u_exit - c_b i‖ = r_out i ∧
        ∀ t : unitInterval, β t ∈ Metric.closedBall (c_b i) (r_out i) ∧
          st.baseMap (euc2ProdToEuc4 (β t, 0)) ∉ K_bB) :
    SwAlphaBodyV3BStageClear st K_bB where
  hTor_clear := hTor_clear
  hOuter_clear u v hu1 hu2 hkb := by
    have hup : ∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus < ‖u - punctureCenter st.toThickened.genus j₂‖ := fun j₂ => by
      by_contra hle; push Not at hle
      linarith [punctureBall_norm_lt_quarter st.genus_pos j₂ hle]
    have h0 := (hFiber_iff u hu2 (fun j₂ => (hup j₂).le) v).mp hkb
    obtain ⟨i, hi⟩ := hHit_sub u ⟨hu2, hup⟩ h0
    have hlt : ‖u - c_b i‖ < r_b i := by simpa [Metric.mem_ball, dist_eq_norm] using hi
    have hnorm : ‖u‖ ≤ ‖c_b i‖ + ‖u - c_b i‖ := by
      calc ‖u‖ = ‖c_b i + (u - c_b i)‖ := by rw [add_sub_cancel]
        _ ≤ ‖c_b i‖ + ‖u - c_b i‖ := norm_add_le _ _
    linarith [hro_34 i, hro_gt i]
  hFiber_iff := hFiber_iff
  hPath_clear u₀ u₁ hu₀ hu₁ hu0_cl hu1_cl := by
    let B_bad : Set (Euc 2) :=
      {u ∈ swAlphaBodyOpenPuncturedBase st.toThickened.genus | st.baseMap (euc2ProdToEuc4 (u, 0)) ∈ K_bB}
    obtain ⟨α, h0, h1, hok⟩ := swAlphaBody_puncturedBase_path_avoiding_local_exit_patches st.genus_pos
      hrb0 hro_gt (fun i => by linarith [hro_34 i]) hro_pw hro_punc (B_bad := B_bad)
      (fun u hu => Set.mem_iUnion.mpr (hHit_sub u hu.1 hu.2))
      (fun i u hu huB => by
        have hu_op : u ∈ swAlphaBodyOpenPuncturedBase st.toThickened.genus := by
          have hle : ‖u - c_b i‖ ≤ r_b i := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
          refine ⟨?_, fun j => ?_⟩
          · calc ‖u‖ = ‖c_b i + (u - c_b i)‖ := by rw [add_sub_cancel]
              _ ≤ ‖c_b i‖ + ‖u - c_b i‖ := norm_add_le _ _
              _ < 1 := by linarith [hro_34 i, hro_gt i]
          · have htri := norm_sub_norm_le (c_b i - punctureCenter st.toThickened.genus j) (c_b i - u)
            rw [show (c_b i - punctureCenter st.toThickened.genus j) - (c_b i - u) =
                u - punctureCenter st.toThickened.genus j by abel, norm_sub_rev (c_b i) u] at htri
            linarith [hro_punc i j, hro_gt i]
        obtain ⟨u_exit, β, hβ0, hβ1, hu_sp, hβ_ok⟩ := hLocalExit i u hu (fun hkb => huB ⟨hu_op, hkb⟩)
        exact ⟨u_exit, β, hβ0, hβ1, hu_sp, fun t => ⟨(hβ_ok t).1, fun h => (hβ_ok t).2 h.2⟩⟩)
      hu₀ hu₁ (fun h => hu0_cl h.2) (fun h => hu1_cl h.2)
    exact ⟨α, h0, h1, fun s => ⟨(hok s).1, fun hkb => (hok s).2 ⟨(hok s).1, hkb⟩⟩⟩

/-- **`#229` Compact `A_clean` / `B_guard_bB` Guard Trim for `BdyV2_06B1`/`06B2` under `V3B`**:
Given `hV3B : SwAlphaBodyV3BStageClear st K_bB`, closed `K_bB`, compact `K_f` (`= f '' parabLens2D`)
disjoint from `K_bB`, and a compact interior base region `A_base ⊆ {u ∈ swAlphaBodyClosedBase g | ‖u‖ < 1}`,
splits `A_base` into compact `A_clean` and compact `B_guard_bB` such that:
1. `A_base \ A_clean ⊆ B_guard_bB`,
2. `K_f` is **completely disjoint** from `st.baseMap '' (euc2ProdToEuc4 '' (B_guard_bB ×ˢ ClosedD2))`,
3. `st.baseMap '' (euc2ProdToEuc4 '' (A_clean ×ˢ ClosedD2))` is **100% disjoint from `K_bB`**,
4. every `u ∈ A_clean` satisfies `st.baseMap (euc2ProdToEuc4 (u, 0)) ∉ K_bB`! -/
theorem swAlphaBody_base_v3b_clean_trim
    {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b)
    {K_bB K_f : Set M} {A_base : Set (Euc 2)}
    (hV3B : SwAlphaBodyV3BStageClear st K_bB)
    (hKbB_cl : IsClosed K_bB)
    (hKf_cpt : IsCompact K_f)
    (hKf_disj_bB : Disjoint K_f K_bB)
    (hAbase_cpt : IsCompact A_base)
    (hAbase_sub : ∀ u ∈ A_base, ‖u‖ < 1 ∧
      ∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) :
    ∃ (η_bB : ℝ) (S_bad A_clean B_guard_bB : Set (Euc 2)),
      0 < η_bB ∧
      IsCompact S_bad ∧ IsCompact A_clean ∧ IsCompact B_guard_bB ∧
      S_bad ⊆ A_base ∧ A_clean ⊆ A_base ∧ B_guard_bB ⊆ A_base ∧
      A_base \ A_clean ⊆ B_guard_bB ∧
      Disjoint K_f (st.baseMap '' (euc2ProdToEuc4 '' (B_guard_bB ×ˢ ClosedD2))) ∧
      Disjoint (st.baseMap '' (euc2ProdToEuc4 '' (A_clean ×ˢ ClosedD2))) K_bB ∧
      (∀ u ∈ A_clean, st.baseMap (euc2ProdToEuc4 (u, 0)) ∉ K_bB) := by
  let S_bad : Set (Euc 2) := {u ∈ A_base | st.baseMap (euc2ProdToEuc4 (u, 0)) ∈ K_bB}
  have hAbase_dom : ∀ u ∈ A_base, ∀ v ∈ ClosedD2, euc2ProdToEuc4 (u, v) ∈ st.baseOpenDom := by
    intro u hu v hv
    let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (hAbase_sub u hu).1.le⟩, ⟨v, hv⟩)
    exact st.base_subset_dom ⟨p, (hAbase_sub u hu).2, rfl⟩
  have hSbad_cpt : IsCompact S_bad := by
    have hcl_in : ∃ t : Set (Euc 2), IsClosed t ∧ S_bad = A_base ∩ t := by
      have hopen : IsOpen (st.baseOpenDom ∩ st.baseMap ⁻¹' K_bBᶜ) :=
        st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage st.isOpen_baseOpenDom hKbB_cl.isOpen_compl
      let U : Set (Euc 2) := (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) ⁻¹'
        (st.baseOpenDom ∩ st.baseMap ⁻¹' K_bBᶜ)
      have hU_open : IsOpen U := hopen.preimage (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
      refine ⟨Uᶜ, hU_open.isClosed_compl, ?_⟩
      ext u; simp only [S_bad, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, U,
        Set.mem_preimage, not_and, not_not]
      constructor
      · rintro ⟨hu, hkb⟩; exact ⟨hu, fun _ => hkb⟩
      · rintro ⟨hu, h⟩; exact ⟨hu, h (hAbase_dom u hu 0 (mem_closedBall_self zero_le_one))⟩
    rcases hcl_in with ⟨t, ht_cl, hEq⟩
    rw [hEq]
    exact hAbase_cpt.inter_right ht_cl
  let S_bad_4D : Set Euc4 := euc2ProdToEuc4 '' (S_bad ×ˢ ClosedD2)
  have hSbad4_cpt : IsCompact S_bad_4D :=
    (hSbad_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hSbad4_sub : S_bad_4D ⊆ st.baseOpenDom ∩ st.baseMap ⁻¹' K_fᶜ := by
    rintro _ ⟨⟨u, v⟩, ⟨⟨huA, huB⟩, hv⟩, rfl⟩
    refine ⟨hAbase_dom u huA v hv, fun hkf => ?_⟩
    have hkb : st.baseMap (euc2ProdToEuc4 (u, v)) ∈ K_bB :=
      (hV3B.hFiber_iff u (hAbase_sub u huA).1 (hAbase_sub u huA).2 ⟨v, hv⟩).mpr huB
    exact Set.disjoint_left.mp hKf_disj_bB hkf hkb
  obtain ⟨r_g, hrg0, hrg_sub⟩ := hSbad4_cpt.exists_thickening_subset_open
    (st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage st.isOpen_baseOpenDom hKf_cpt.isClosed.isOpen_compl)
    hSbad4_sub
  let η_bB : ℝ := r_g / 2
  have hη0 : 0 < η_bB := half_pos hrg0
  let B_guard_bB : Set (Euc 2) := A_base ∩ Metric.cthickening η_bB S_bad
  let A_clean : Set (Euc 2) := A_base \ Metric.thickening (η_bB / 2) S_bad
  have hBguard_cpt : IsCompact B_guard_bB := hAbase_cpt.inter_right Metric.isClosed_cthickening
  have hAclean_cpt : IsCompact A_clean := hAbase_cpt.diff Metric.isOpen_thickening
  refine ⟨η_bB, S_bad, A_clean, B_guard_bB, hη0, hSbad_cpt, hAclean_cpt, hBguard_cpt,
    fun _ h => h.1, Set.sdiff_subset, Set.inter_subset_left, ?_, ?_, ?_, ?_⟩
  · rintro u ⟨huA, hunC⟩
    refine ⟨huA, ?_⟩
    have hth : u ∈ Metric.thickening (η_bB / 2) S_bad := by
      by_contra hnot; exact hunC ⟨huA, hnot⟩
    exact Metric.thickening_subset_cthickening η_bB S_bad
      (Metric.thickening_mono (by linarith) S_bad hth)
  · rw [Set.disjoint_left]
    rintro _ hkf ⟨_, ⟨⟨u, v⟩, ⟨⟨_, huC⟩, hv⟩, rfl⟩, rfl⟩
    have hth : u ∈ Metric.thickening r_g S_bad :=
      Metric.cthickening_subset_thickening' hrg0 (by dsimp only [η_bB]; linarith) S_bad huC
    rcases Metric.mem_thickening_iff.mp hth with ⟨u₀, hu₀, hdist⟩
    have h4 : euc2ProdToEuc4 (u, v) ∈ Metric.thickening r_g S_bad_4D :=
      Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u₀, v), ⟨(u₀, v), ⟨hu₀, hv⟩, rfl⟩, by
        rw [swAlphaBody_euc2Prod_base_dist]; exact hdist⟩
    exact (hrg_sub h4).2 hkf
  · rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨⟨u, v⟩, ⟨⟨huA, hunTh⟩, hv⟩, rfl⟩, rfl⟩ hkb
    have hu0 : st.baseMap (euc2ProdToEuc4 (u, 0)) ∈ K_bB :=
      (hV3B.hFiber_iff u (hAbase_sub u huA).1 (hAbase_sub u huA).2 ⟨v, hv⟩).mp hkb
    exact hunTh (Metric.self_subset_thickening (half_pos hη0) S_bad ⟨huA, hu0⟩)
  · intro u ⟨huA, hunTh⟩ hu0
    exact hunTh (Metric.self_subset_thickening (half_pos hη0) S_bad ⟨huA, hu0⟩)

end V3BStageInterface

/-! ## Section 3: `V3B`-Upgraded `SmoothModelSurfaceStage4D` Normal-Collar Slide Engines -/

section V3BSurfaceStageSlides

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **`V3B` Generic Open-Base Slide** on any `SmoothModelSurfaceStage4D` between any two `K_bB`-clear
points `u₀, u₁` in the open punctured disc, avoiding `K_avoid ∪ K_bB ∪ st.toThickened.thickening`
inside `U_shell` for all small normal radii `0 < r ≤ r₀`! -/
theorem swAlphaBody_surfaceStage_base_slide_v3b
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    {K_avoid K_bB U_shell : Set M}
    (hK_cl : IsClosed K_avoid) (hKbB_cl : IsClosed K_bB) (hU_open : IsOpen U_shell)
    (hSt_shell : st.toThickened.thickening ⊆ U_shell)
    (hOpen_avoid : Disjoint (st.toThickened.thickening \ Set.range b.map) K_avoid)
    (hV3B : SwAlphaBodyV3BStageClear st K_bB)
    {u₀ u₁ : Euc 2}
    (hu₀_lt : ‖u₀‖ < 1) (hu₁_lt : ‖u₁‖ < 1)
    (hu₀_out : ∀ j : Fin st.toThickened.genus,
      punctureRadius st.toThickened.genus < ‖u₀ - punctureCenter st.toThickened.genus j‖)
    (hu₁_out : ∀ j : Fin st.toThickened.genus,
      punctureRadius st.toThickened.genus < ‖u₁ - punctureCenter st.toThickened.genus j‖)
    (hu₀_nobB : st.baseMap (euc2ProdToEuc4 (u₀, 0)) ∉ K_bB)
    (hu₁_nobB : st.baseMap (euc2ProdToEuc4 (u₁, 0)) ∉ K_bB) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∃ H : C(unitInterval × BoundaryS1, M),
          (∀ z : BoundaryS1, H (0, z) = st.baseMap (euc2ProdToEuc4 (u₀, (1 + r) • z.1))) ∧
          (∀ z : BoundaryS1, H (1, z) = st.baseMap (euc2ProdToEuc4 (u₁, (1 + r) • z.1))) ∧
          Disjoint (Set.range H) (K_avoid ∪ K_bB ∪ st.toThickened.thickening) ∧
          Set.range H ⊆ U_shell := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  obtain ⟨α, hα0, hα1, hα_ok⟩ :=
    hV3B.hPath_clear u₀ u₁ ⟨hu₀_lt, hu₀_out⟩ ⟨hu₁_lt, hu₁_out⟩ hu₀_nobB hu₁_nobB
  have hPB_cpt : IsCompact (handleToEuc4 '' puncturedDiscBase st.toThickened.genus st.genus_pos) :=
    (isCompact_puncturedDiscBase _ _).image (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨r_inj, hrinj0, _, hrinj⟩ := r2b_injOn_open_nhds_of_compact
    st.isOpen_baseOpenDom hPB_cpt st.base_subset_dom
    st.contMDiffOn_baseMap st.bij_fderiv_baseMap st.injOn_base
  let K_tor : Set M := ⋃ j₂ : Fin st.toThickened.genus, st.torusMap j₂ '' modelPuncturedTorus4D
  have hKtor_cl : IsClosed K_tor := isClosed_iUnion_of_finite fun j₂ =>
    (s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      ((st.contMDiffOn_torusMap j₂).continuousOn.mono (st.torus_subset_dom j₂))).isClosed
  let U_M : Set M := U_shell ∩ (K_avoid ∪ K_bB)ᶜ ∩ K_torᶜ
  let U_E : Set Euc4 := st.baseOpenDom ∩ st.baseMap ⁻¹' U_M
  have hUE_open : IsOpen U_E := st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage
    st.isOpen_baseOpenDom ((hU_open.inter (hK_cl.union hKbB_cl).isOpen_compl).inter hKtor_cl.isOpen_compl)
  let φ : unitInterval × ClosedD2 → Euc4 := fun q => euc2ProdToEuc4 (α q.1, q.2.1)
  have hφ_c : Continuous φ := euc2ProdToEuc4CLM.continuous.comp
    ((α.continuous.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have hSub : φ '' Set.univ ⊆ U_E := by
    rintro _ ⟨⟨s, v⟩, _, rfl⟩
    let p : StandardHandle := (⟨α s, mem_closedBall_zero_iff.mpr (hα_ok s).1.1.le⟩, v)
    have hp_pb : p ∈ puncturedDiscBase st.toThickened.genus st.genus_pos :=
      fun j₂ => ((hα_ok s).1.2 j₂).le
    have hp_th : st.baseMap (handleToEuc4 p) ∈ st.toThickened.thickening := by
      rw [st.thickening_eq]; exact Or.inl ⟨handleToEuc4 p, ⟨p, hp_pb, rfl⟩, rfl⟩
    refine ⟨st.base_subset_dom ⟨p, hp_pb, rfl⟩, ⟨⟨hSt_shell hp_th, fun hm => hm.elim
      (Set.disjoint_left.mp hOpen_avoid ⟨hp_th, swAlphaBody_stage_basePt_not_bdry st hp_pb (hα_ok s).1.1⟩)
      (fun hkb => (hα_ok s).2 ((hV3B.hFiber_iff (α s) (hα_ok s).1.1 (fun j₂ => ((hα_ok s).1.2 j₂).le) v).mp hkb))⟩, ?_⟩⟩
    intro hmt; rcases Set.mem_iUnion.mp hmt with ⟨j₂, hj₂⟩
    exact swAlphaBody_stage_basePt_not_torus st hp_pb j₂ ((hα_ok s).1.2 j₂) hj₂
  obtain ⟨r_u, hru0, hru_sub⟩ := (isCompact_univ.image hφ_c).exists_thickening_subset_open hUE_open hSub
  refine ⟨min (r_u / 2) (r_inj / 2), lt_min (half_pos hru0) (half_pos hrinj0), fun r hr0 hrle => ?_⟩
  have hmem_UE : ∀ (s : unitInterval) (z : BoundaryS1),
      euc2ProdToEuc4 (α s, (1 + r) • z.1) ∈ U_E := fun s z =>
    hru_sub (Metric.mem_thickening_iff.mpr ⟨φ (s, boundaryS1ToD2 z), ⟨_, trivial, rfl⟩, by
      change dist (euc2ProdToEuc4 (α s, (1 + r) • z.1)) (euc2ProdToEuc4 (α s, z.1)) < r_u
      rw [swAlphaBody_euc2Prod_normal_dist (α s) z hr0]
      linarith [hrle.trans (min_le_left _ _)]⟩)
  let H : C(unitInterval × BoundaryS1, M) :=
    ⟨fun q => st.baseMap (euc2ProdToEuc4 (α q.1, (1 + r) • q.2.1)),
     st.contMDiffOn_baseMap.continuousOn.comp_continuous
       (euc2ProdToEuc4CLM.continuous.comp
         ((α.continuous.comp continuous_fst).prodMk
           ((continuous_subtype_val.comp continuous_snd).const_smul (1 + r))))
       fun q => (hmem_UE q.1 q.2).1⟩
  refine ⟨H, fun z => by change st.baseMap (euc2ProdToEuc4 (α 0, (1 + r) • z.1)) = _; rw [hα0],
    fun z => by change st.baseMap (euc2ProdToEuc4 (α 1, (1 + r) • z.1)) = _; rw [hα1], ?_,
    by rintro _ ⟨⟨s, z⟩, rfl⟩; exact (hmem_UE s z).2.1.1⟩
  rw [Set.disjoint_left]; rintro _ ⟨⟨s, z⟩, rfl⟩ hm
  rcases hm with (hK | hKb) | hTh
  · exact (hmem_UE s z).2.1.2 (Or.inl hK)
  · exact (hmem_UE s z).2.1.2 (Or.inr hKb)
  · rw [st.thickening_eq] at hTh
    rcases hTh with ⟨_, ⟨q, hq_pb, rfl⟩, hqe⟩ | htor
    · let p₀ : StandardHandle :=
        (⟨α s, mem_closedBall_zero_iff.mpr (hα_ok s).1.1.le⟩, boundaryS1ToD2 z)
      have hp₀_pb : p₀ ∈ puncturedDiscBase st.toThickened.genus st.genus_pos :=
        fun j₂ => ((hα_ok s).1.2 j₂).le
      have hEq := hrinj
        (Metric.mem_thickening_iff.mpr ⟨handleToEuc4 p₀, ⟨p₀, hp₀_pb, rfl⟩, by
          change dist (euc2ProdToEuc4 (α s, (1 + r) • z.1)) (euc2ProdToEuc4 (α s, z.1)) < r_inj
          rw [swAlphaBody_euc2Prod_normal_dist (α s) z hr0]; linarith [hrle.trans (min_le_right _ _)]⟩)
        (Metric.self_subset_thickening hrinj0 _ ⟨q, hq_pb, rfl⟩) hqe.symm
      have h2 := congrArg (fun w => ‖(euc4ToEuc2Prod w).2‖) hEq
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h2
      rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one] at h2
      linarith [mem_closedBall_zero_iff.mp q.2.2]
    · exact (hmem_UE s z).2.2 htor

/-- **`V3B` Generic Base-Side Seam Slide** on any `SmoothModelSurfaceStage4D` from ANY seam point
`u_s = punctureCenter g j₂ + punctureRadius g • e_rad` to a `K_bB`-clear open-base anchor `u_anc`,
avoiding `K_avoid ∪ K_bB ∪ st.toThickened.thickening` inside `U_shell`! -/
theorem swAlphaBody_surfaceStage_seam_base_slide_v3b
    [SecondCountableTopology M]
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    (j₂ : Fin st.toThickened.genus) (e_rad : BoundaryS1)
    {K_avoid K_bB U_shell : Set M}
    (hK_cl : IsClosed K_avoid) (hKbB_cl : IsClosed K_bB) (hU_open : IsOpen U_shell)
    (hSt_shell : st.toThickened.thickening ⊆ U_shell)
    (hOpen_avoid : Disjoint (st.toThickened.thickening \ Set.range b.map) K_avoid)
    (hV3B : SwAlphaBodyV3BStageClear st K_bB)
    {u_anc : Euc 2} (hu_lt : ‖u_anc‖ < 1)
    (hu_out : ∀ j : Fin st.toThickened.genus,
      punctureRadius st.toThickened.genus < ‖u_anc - punctureCenter st.toThickened.genus j‖)
    (hu_anc_nobB : st.baseMap (euc2ProdToEuc4 (u_anc, 0)) ∉ K_bB) :
    let u_s : Euc 2 := punctureCenter st.toThickened.genus j₂ + punctureRadius st.toThickened.genus • e_rad.1
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∃ H : C(unitInterval × BoundaryS1, M),
          (∀ z : BoundaryS1, H (0, z) = st.baseMap (euc2ProdToEuc4 (u_s, (1 + r) • z.1))) ∧
          (∀ z : BoundaryS1, H (1, z) = st.baseMap (euc2ProdToEuc4 (u_anc, (1 + r) • z.1))) ∧
          Disjoint (Set.range H) (K_avoid ∪ K_bB ∪ st.toThickened.thickening) ∧
          Set.range H ⊆ U_shell := by
  intro u_s
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let g := st.toThickened.genus
  let ρ := punctureRadius g
  let c := punctureCenter g
  have hρ0 : 0 < ρ := punctureRadius_pos st.genus_pos
  have her : ‖e_rad.1‖ = 1 := norm_eq_one_of_boundaryS1 e_rad
  have hSeg_geom : ∀ t : ℝ, 0 ≤ t → t ≤ ρ →
      let u_t := c j₂ + (ρ + t) • e_rad.1
      ‖u_t‖ < 1 ∧ ‖u_t - c j₂‖ = ρ + t ∧ ∀ j₃ : Fin g, j₃ ≠ j₂ → ρ < ‖u_t - c j₃‖ := fun t ht0 htle => by
    have hnorm : ‖c j₂ + (ρ + t) • e_rad.1‖ < 1 := by
      calc ‖c j₂ + (ρ + t) • e_rad.1‖ ≤ ‖c j₂‖ + ‖(ρ + t) • e_rad.1‖ := norm_add_le _ _
        _ = ‖c j₂‖ + (ρ + t) := by rw [norm_smul, Real.norm_of_nonneg (by linarith), her, mul_one]
        _ ≤ (1 / 8 - 1 / (8 * (g : ℝ))) + 2 * ρ := by linarith [swAlphaBody_punctureCenter_norm_le st.genus_pos j₂]
        _ = 1 / 8 := by
            have hgp := st.genus_pos; have hg' : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
            change (1 / 8 - 1 / (8 * (g : ℝ))) + 2 * (1 / (16 * (g : ℝ))) = 1 / 8
            field_simp [hg'.ne']; ring
        _ < 1 := by norm_num
    have hd_self : ‖(c j₂ + (ρ + t) • e_rad.1) - c j₂‖ = ρ + t := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith), her, mul_one]
    refine ⟨hnorm, hd_self, fun j₃ hne => ?_⟩
    have hgap := swAlphaBody_punctureCenter_dist_ge st.genus_pos hne.symm
    have htri := norm_sub_norm_le (c j₂ - c j₃) (-((ρ + t) • e_rad.1))
    rw [sub_neg_eq_add, show (c j₂ - c j₃) + (ρ + t) • e_rad.1 = (c j₂ + (ρ + t) • e_rad.1) - c j₃ by abel,
      norm_neg, norm_smul, Real.norm_of_nonneg (by linarith), her, mul_one] at htri
    linarith
  have hpt_eq : ∀ t : ℝ, u_s + t • e_rad.1 = c j₂ + (ρ + t) • e_rad.1 := fun t => by
    show (c j₂ + ρ • e_rad.1) + t • e_rad.1 = c j₂ + (ρ + t) • e_rad.1
    rw [add_smul, add_assoc]
  -- 1. Seam radial strip avoiding `st.torusMap j₂ '' modelPuncturedTorus4D`:
  obtain ⟨t_str, ε_str, htstr0, htstr_le, hεstr0, hStrip⟩ :=
    bdyV2_seam_radial_strip_avoids_torus st.isOpen_baseOpenDom (st.isOpen_torusOpenDom j₂)
      st.contMDiffOn_baseMap (st.contMDiffOn_torusMap j₂)
      st.bij_fderiv_baseMap (st.bij_fderiv_torusMap j₂)
      (st.torus_subset_dom j₂) (st.injOn_torus j₂) hρ0 her (seamParam := st.seamParam j₂)
      (fun α v => by
        let pat : attachingRegion := ⟨(boundaryS1ToD2 α, v), α.2⟩
        have hpb : punctureSeamMap g st.genus_pos j₂ pat ∈ puncturedDiscBase g st.genus_pos :=
          punctureSeam_subset_puncturedDiscBase st.genus_pos j₂ (by
            change ‖(c j₂ + ρ • α.1) - c j₂‖ = ρ
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ0.le,
              norm_eq_one_of_boundaryS1, mul_one])
        exact ⟨st.base_subset_dom ⟨_, hpb, rfl⟩, st.seam_glue j₂ pat⟩)
      hρ0
      (fun t ht0 htle v => by
        obtain ⟨hn, hds, hfo⟩ := hSeg_geom t ht0.le htle
        let p : StandardHandle := (⟨c j₂ + (ρ + t) • e_rad.1, mem_closedBall_zero_iff.mpr hn.le⟩, v)
        have hpb : p ∈ puncturedDiscBase g st.genus_pos := fun j₃ => by
          by_cases h : j₃ = j₂
          · subst h; change ρ ≤ ‖(c j₃ + (ρ + t) • e_rad.1) - c j₃‖; linarith [hds]
          · exact (hfo j₃ h).le
        exact ⟨st.base_subset_dom ⟨p, hpb, rfl⟩,
          swAlphaBody_stage_basePt_not_torus st hpb j₂ (by change ρ < _; linarith [hds])⟩)
  -- 1b. Positive `t_bB > 0` where `{u_s + t • e_rad | 0 ≤ t ≤ t_bB} × ClosedD2` avoids `K_bB`:
  let S_seam4 : Set Euc4 := (fun v : ClosedD2 => euc2ProdToEuc4 (u_s, v.1)) '' Set.univ
  have hSseam_cpt : IsCompact S_seam4 :=
    isCompact_univ.image (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk continuous_subtype_val))
  have hSseam_sub : S_seam4 ⊆ st.baseOpenDom ∩ st.baseMap ⁻¹' K_bBᶜ := by
    rintro _ ⟨v, _, rfl⟩
    obtain ⟨hn, hds, hfo⟩ := hSeg_geom 0 le_rfl hρ0.le
    let p : StandardHandle := (⟨u_s, mem_closedBall_zero_iff.mpr (by rw [← add_zero u_s, ← zero_smul ℝ e_rad.1, hpt_eq]; exact hn.le)⟩, v)
    have hpb : p ∈ puncturedDiscBase g st.genus_pos := fun j₃ => by
      change ρ ≤ ‖u_s - c j₃‖
      have : u_s = c j₂ + (ρ + 0) • e_rad.1 := by rw [← hpt_eq 0, zero_smul, add_zero]
      rw [this]
      by_cases h : j₃ = j₂
      · subst h; linarith [hds]
      · exact (hfo j₃ h).le
    exact ⟨st.base_subset_dom ⟨p, hpb, rfl⟩, hV3B.seam_clear j₂ e_rad v⟩
  obtain ⟨r_sbB, hrsbB0, hrsbB_sub⟩ := hSseam_cpt.exists_thickening_subset_open
    (st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage st.isOpen_baseOpenDom hKbB_cl.isOpen_compl)
    hSseam_sub
  let t₀ : ℝ := min t_str (r_sbB / 2)
  have ht0_pos : 0 < t₀ := lt_min htstr0 (half_pos hrsbB0)
  have ht0_le_str : t₀ ≤ t_str := min_le_left _ _
  have ht0_le : t₀ ≤ ρ := ht0_le_str.trans htstr_le
  have hseg_nobB : ∀ (t : ℝ), 0 ≤ t → t ≤ t₀ → ∀ v : ClosedD2,
      st.baseMap (euc2ProdToEuc4 (u_s + t • e_rad.1, v.1)) ∉ K_bB := fun t ht0 htle v => by
    have hmem : euc2ProdToEuc4 (u_s + t • e_rad.1, v.1) ∈ Metric.thickening r_sbB S_seam4 := by
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u_s, v.1), ⟨v, trivial, rfl⟩, ?_⟩
      rw [swAlphaBody_euc2Prod_base_dist, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht0, her, mul_one]
      linarith [htle.trans (min_le_right _ _)]
    exact (hrsbB_sub hmem).2
  -- 2. Compact strip avoids `K_avoid ∪ K_bB ∪ ⋃ j₃ ≠ j₂, torusMap j₃`, stays in `U_shell`, injective on `baseMap`:
  have hPB_cpt : IsCompact (handleToEuc4 '' puncturedDiscBase g st.genus_pos) :=
    (isCompact_puncturedDiscBase _ _).image (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨r_inj, hrinj0, _, hrinj⟩ := r2b_injOn_open_nhds_of_compact
    st.isOpen_baseOpenDom hPB_cpt st.base_subset_dom
    st.contMDiffOn_baseMap st.bij_fderiv_baseMap st.injOn_base
  let K_othTor : Set M := ⋃ (j₃ : Fin g) (_ : j₃ ≠ j₂), st.torusMap j₃ '' modelPuncturedTorus4D
  have hKoth_cl : IsClosed K_othTor := isClosed_iUnion_of_finite fun j₃ =>
    isClosed_iUnion_of_finite fun _ =>
      (s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        ((st.contMDiffOn_torusMap j₃).continuousOn.mono (st.torus_subset_dom j₃))).isClosed
  let U_E : Set Euc4 := st.baseOpenDom ∩ st.baseMap ⁻¹' (U_shell ∩ (K_avoid ∪ K_bB)ᶜ ∩ K_othTorᶜ)
  have hUE_open : IsOpen U_E := st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage
    st.isOpen_baseOpenDom ((hU_open.inter (hK_cl.union hKbB_cl).isOpen_compl).inter hKoth_cl.isOpen_compl)
  let φ : Set.Icc (0 : ℝ) t₀ × ClosedD2 → Euc4 := fun q => euc2ProdToEuc4 (u_s + q.1.1 • e_rad.1, q.2.1)
  have hφ_c : Continuous φ := euc2ProdToEuc4CLM.continuous.comp
    ((continuous_const.add ((continuous_subtype_val.comp continuous_fst).smul continuous_const)).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have hSub : φ '' Set.univ ⊆ U_E := by
    rintro _ ⟨⟨⟨t, ht0, htle⟩, v⟩, _, rfl⟩
    obtain ⟨hn, hds, hfo⟩ := hSeg_geom t ht0 (htle.trans ht0_le)
    let p : StandardHandle := (⟨u_s + t • e_rad.1, mem_closedBall_zero_iff.mpr (by rw [hpt_eq]; exact hn.le)⟩, v)
    have hpb : p ∈ puncturedDiscBase g st.genus_pos := fun j₃ => by
      change ρ ≤ ‖(u_s + t • e_rad.1) - c j₃‖; rw [hpt_eq]
      by_cases h : j₃ = j₂
      · subst h; linarith [hds]
      · exact (hfo j₃ h).le
    have hth : st.baseMap (handleToEuc4 p) ∈ st.toThickened.thickening := by
      rw [st.thickening_eq]; exact Or.inl ⟨handleToEuc4 p, ⟨p, hpb, rfl⟩, rfl⟩
    refine ⟨st.base_subset_dom ⟨p, hpb, rfl⟩, ⟨⟨hSt_shell hth, fun hm => hm.elim
      (Set.disjoint_left.mp hOpen_avoid ⟨hth, swAlphaBody_stage_basePt_not_bdry st hpb
        (by change ‖u_s + t • e_rad.1‖ < 1; rw [hpt_eq]; exact hn)⟩)
      (hseg_nobB t ht0 htle v)⟩, ?_⟩⟩
    intro hm; rcases Set.mem_iUnion.mp hm with ⟨j₃, hj₃⟩; rcases Set.mem_iUnion.mp hj₃ with ⟨hne, hmt⟩
    exact swAlphaBody_stage_basePt_not_torus st hpb j₃
      (by change ρ < ‖(u_s + t • e_rad.1) - c j₃‖; rw [hpt_eq]; exact hfo j₃ hne) hmt
  have : CompactSpace (Set.Icc (0 : ℝ) t₀) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨r_u, hru0, hru_sub⟩ := (isCompact_univ.image hφ_c).exists_thickening_subset_open hUE_open hSub
  -- 3. `V3B` open-base slide from `u_s + t₀ • e_rad` to `u_anc`:
  obtain ⟨hn_out, hds_out, hfo_out⟩ := hSeg_geom t₀ ht0_pos.le ht0_le
  obtain ⟨r_b, hrb0, hBase⟩ := swAlphaBody_surfaceStage_base_slide_v3b st
    hK_cl hKbB_cl hU_open hSt_shell hOpen_avoid hV3B
    (u₀ := u_s + t₀ • e_rad.1) (u₁ := u_anc)
    (by rw [hpt_eq]; exact hn_out) hu_lt
    (fun j₃ => by
      change ρ < ‖(u_s + t₀ • e_rad.1) - c j₃‖; rw [hpt_eq]
      by_cases h : j₃ = j₂
      · subst h; linarith [hds_out]
      · exact hfo_out j₃ h)
    hu_out (hseg_nobB t₀ ht0_pos.le le_rfl ⟨0, mem_closedBall_self zero_le_one⟩) hu_anc_nobB
  refine ⟨min (min ε_str (r_u / 2)) (min (r_inj / 2) r_b),
    lt_min (lt_min hεstr0 (half_pos hru0)) (lt_min (half_pos hrinj0) hrb0), fun r hr0 hrle => ?_⟩
  have hr_str : r ≤ ε_str := hrle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr_u : r ≤ r_u / 2 := hrle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr_inj : r ≤ r_inj / 2 := hrle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_b : r ≤ r_b := hrle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmem_UE : ∀ (s : unitInterval) (z : BoundaryS1),
      euc2ProdToEuc4 (u_s + ((s : ℝ) * t₀) • e_rad.1, (1 + r) • z.1) ∈ U_E := fun s z =>
    hru_sub (Metric.mem_thickening_iff.mpr
      ⟨φ (⟨(s : ℝ) * t₀, mul_nonneg s.2.1 ht0_pos.le, mul_le_of_le_one_left ht0_pos.le s.2.2⟩,
        boundaryS1ToD2 z), ⟨_, trivial, rfl⟩, by
        change dist (euc2ProdToEuc4 (u_s + ((s : ℝ) * t₀) • e_rad.1, (1 + r) • z.1))
          (euc2ProdToEuc4 (u_s + ((s : ℝ) * t₀) • e_rad.1, z.1)) < r_u
        rw [swAlphaBody_euc2Prod_normal_dist _ z hr0]; linarith⟩)
  let H_rad : C(unitInterval × BoundaryS1, M) :=
    ⟨fun q => st.baseMap (euc2ProdToEuc4 (u_s + ((q.1 : ℝ) * t₀) • e_rad.1, (1 + r) • q.2.1)),
     st.contMDiffOn_baseMap.continuousOn.comp_continuous
       (euc2ProdToEuc4CLM.continuous.comp
         ((continuous_const.add (((continuous_subtype_val.comp continuous_fst).mul continuous_const).smul
           continuous_const)).prodMk ((continuous_subtype_val.comp continuous_snd).const_smul (1 + r))))
       fun q => (hmem_UE q.1 q.2).1⟩
  obtain ⟨H_b, hHb0, hHb1, hHb_av, hHb_sh⟩ := hBase r hr0 hr_b
  have hgl : ∀ z : BoundaryS1, H_rad (1, z) = H_b (0, z) := fun z => by
    rw [hHb0 z]; change st.baseMap (euc2ProdToEuc4 (u_s + (((1 : unitInterval) : ℝ) * t₀) • e_rad.1, _)) = _
    simp
  let H := bdyV2ConcatHomotopy H_rad H_b hgl
  obtain ⟨hH0, hH1, hH_mem⟩ := bdyV2ConcatHomotopy_props H_rad H_b hgl
  refine ⟨H, fun z => by rw [hH0 z]; change st.baseMap (euc2ProdToEuc4 (u_s + (((0 : unitInterval) : ℝ) * t₀) • e_rad.1, _)) = _; simp,
    fun z => (hH1 z).trans (hHb1 z), ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨⟨s, z⟩, rfl⟩ hm
    rcases hH_mem s z with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
    · dsimp only at hτ; rw [← hτ] at hm
      rcases hm with (hK | hKb) | hTh
      · exact (hmem_UE τ z).2.1.2 (Or.inl hK)
      · exact (hmem_UE τ z).2.1.2 (Or.inr hKb)
      · rw [st.thickening_eq] at hTh
        rcases hTh with ⟨_, ⟨q, hq_pb, rfl⟩, hqe⟩ | htor
        · have ht0' : 0 ≤ (τ : ℝ) * t₀ := mul_nonneg τ.2.1 ht0_pos.le
          have htle' : (τ : ℝ) * t₀ ≤ t₀ := mul_le_of_le_one_left ht0_pos.le τ.2.2
          obtain ⟨hn', hds', hfo'⟩ := hSeg_geom ((τ : ℝ) * t₀) ht0' (htle'.trans ht0_le)
          let p₀ : StandardHandle :=
            (⟨u_s + ((τ : ℝ) * t₀) • e_rad.1, mem_closedBall_zero_iff.mpr (by rw [hpt_eq]; exact hn'.le)⟩,
             boundaryS1ToD2 z)
          have hp₀_pb : p₀ ∈ puncturedDiscBase g st.genus_pos := fun j₃ => by
            change ρ ≤ ‖(u_s + ((τ : ℝ) * t₀) • e_rad.1) - c j₃‖; rw [hpt_eq]
            by_cases h : j₃ = j₂
            · subst h; linarith [hds']
            · exact (hfo' j₃ h).le
          have hEq := hrinj
            (Metric.mem_thickening_iff.mpr ⟨handleToEuc4 p₀, ⟨p₀, hp₀_pb, rfl⟩, by
              change dist (euc2ProdToEuc4 (u_s + ((τ : ℝ) * t₀) • e_rad.1, (1 + r) • z.1))
                (euc2ProdToEuc4 (u_s + ((τ : ℝ) * t₀) • e_rad.1, z.1)) < r_inj
              rw [swAlphaBody_euc2Prod_normal_dist _ z hr0]; linarith⟩)
            (Metric.self_subset_thickening hrinj0 _ ⟨q, hq_pb, rfl⟩) hqe.symm
          have h2 := congrArg (fun w => ‖(euc4ToEuc2Prod w).2‖) hEq
          simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h2
          rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one] at h2
          linarith [mem_closedBall_zero_iff.mp q.2.2]
        · rcases Set.mem_iUnion.mp htor with ⟨j₃, hj₃⟩
          by_cases h : j₃ = j₂
          · rw [h] at hj₃
            change st.baseMap (euc2ProdToEuc4 (u_s + ((τ : ℝ) * t₀) • e_rad.1, (1 + r) • z.1)) ∈ _ at hj₃
            exact (hStrip ((τ : ℝ) * t₀) (mul_nonneg τ.2.1 ht0_pos.le)
              ((mul_le_of_le_one_left ht0_pos.le τ.2.2).trans ht0_le_str) r hr0 hr_str z).2 hj₃
          · exact (hmem_UE τ z).2.2 (Set.mem_iUnion.mpr ⟨j₃, Set.mem_iUnion.mpr ⟨h, hj₃⟩⟩)
    · dsimp only at hτ; rw [← hτ] at hm; exact Set.disjoint_left.mp hHb_av ⟨(τ, z), rfl⟩ hm
  · rintro _ ⟨⟨s, z⟩, rfl⟩
    rcases hH_mem s z with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
    · dsimp only at hτ; rw [← hτ]; exact (hmem_UE τ z).2.1.1
    · dsimp only at hτ; rw [← hτ]; exact hHb_sh ⟨(τ, z), rfl⟩

/-- **`V3B` Generic Torus-to-Base Slide** on any `SmoothModelSurfaceStage4D` from ANY point
`(θ₀, φ₀) ∈ torusPunctured2D` on `st.torusMap j₂` to a `K_bB`-clear open-base anchor `u_anc`,
avoiding `K_avoid ∪ K_bB ∪ st.toThickened.thickening` inside `U_shell` for all small `0 < r ≤ r₀`! -/
theorem swAlphaBody_surfaceStage_torus_slide_v3b
    [SecondCountableTopology M]
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    (j₂ : Fin st.toThickened.genus) (θ₀ φ₀ : BoundaryS1) (hmem : (θ₀, φ₀) ∈ torusPunctured2D)
    {K_avoid K_bB U_shell : Set M}
    (hK_cl : IsClosed K_avoid) (hKbB_cl : IsClosed K_bB) (hU_open : IsOpen U_shell)
    (hSt_shell : st.toThickened.thickening ⊆ U_shell)
    (hOpen_avoid : Disjoint (st.toThickened.thickening \ Set.range b.map) K_avoid)
    (hV3B : SwAlphaBodyV3BStageClear st K_bB)
    {u_anc : Euc 2} (hu_lt : ‖u_anc‖ < 1)
    (hu_out : ∀ j : Fin st.toThickened.genus,
      punctureRadius st.toThickened.genus < ‖u_anc - punctureCenter st.toThickened.genus j‖)
    (hu_anc_nobB : st.baseMap (euc2ProdToEuc4 (u_anc, 0)) ∉ K_bB) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∃ H : C(unitInterval × BoundaryS1, M),
          (∀ z : BoundaryS1, H (0, z) = st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + r) • z.1))) ∧
          (∀ z : BoundaryS1, H (1, z) = st.baseMap (euc2ProdToEuc4 (u_anc, (1 + r) • z.1))) ∧
          Disjoint (Set.range H) (K_avoid ∪ K_bB ∪ st.toThickened.thickening) ∧
          Set.range H ⊆ U_shell := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let g := st.toThickened.genus
  let ρ := punctureRadius g
  let c := punctureCenter g
  have hρ0 : 0 < ρ := punctureRadius_pos st.genus_pos
  obtain ⟨_, _, _, γ, _, _, _, _, _, _, _, _, _, hγ0, hγ1, hγ_mem⟩ :=
    s32c_puncturedTorus_path_to_seam θ₀ φ₀ hmem
  let e_rad : BoundaryS1 := (st.seamParam j₂).symm ⟨γ 1, hγ1⟩
  have hse_eq : (st.seamParam j₂ e_rad).1 = γ 1 := congrArg Subtype.val ((st.seamParam j₂).apply_symm_apply _)
  let u_s : Euc 2 := c j₂ + ρ • e_rad.1
  obtain ⟨hAret_cpt, hAret_eq⟩ := swAlphaBodyClosedBase_props g st.genus_pos
  have hF_dom : euc2ProdToEuc4 '' (swAlphaBodyClosedBase g ×ˢ ClosedD2) ⊆ st.baseOpenDom :=
    hAret_eq ▸ st.base_subset_dom
  have hF_inj : Set.InjOn st.baseMap (euc2ProdToEuc4 '' (swAlphaBodyClosedBase g ×ˢ ClosedD2)) :=
    hAret_eq ▸ st.injOn_base
  have hseam_in_A : ∀ z : BoundaryS1, c j₂ + ρ • z.1 ∈ swAlphaBodyClosedBase g := fun z => by
    have hd : ‖(c j₂ + ρ • z.1) - c j₂‖ = ρ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ0.le, norm_eq_one_of_boundaryS1, mul_one]
    refine ⟨(punctureBall_norm_lt_quarter st.genus_pos j₂ hd.le).le.trans (by norm_num), fun j₃ => ?_⟩
    by_cases h : j₃ = j₂
    · subst h; exact hd.ge
    · have hgap := swAlphaBody_punctureCenter_dist_ge st.genus_pos (Ne.symm h)
      have htri := norm_sub_norm_le (c j₂ - c j₃) (-(ρ • z.1))
      rw [sub_neg_eq_add, show (c j₂ - c j₃) + ρ • z.1 = (c j₂ + ρ • z.1) - c j₃ by abel,
        norm_neg, norm_smul, Real.norm_of_nonneg hρ0.le, norm_eq_one_of_boundaryS1, mul_one] at htri
      linarith
  have hseam_glue_v : ∀ (z : BoundaryS1) (v : Euc 2), ‖v‖ ≤ 1 →
      st.baseMap (euc2ProdToEuc4 (c j₂ + ρ • z.1, v)) =
        st.torusMap j₂ (torusThickMap (st.seamParam j₂ z).1.1.1 (st.seamParam j₂ z).1.2.1 v) :=
    fun z v hv => st.seam_glue j₂ ⟨(boundaryS1ToD2 z, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), z.2⟩
  -- 1. Torus normal shell avoids entire base thickening:
  obtain ⟨ε_nb, hεnb0, hNB⟩ := s32c_torus_normal_shell_avoids_base
    st.isOpen_baseOpenDom (st.isOpen_torusOpenDom j₂)
    st.contMDiffOn_baseMap (st.contMDiffOn_torusMap j₂)
    st.bij_fderiv_baseMap (st.bij_fderiv_torusMap j₂)
    hAret_cpt hF_dom hF_inj (st.torus_subset_dom j₂) (st.injOn_torus j₂) (st.seamParam j₂)
    hρ0 (fun _ hu => hu.2 j₂) hseam_in_A hseam_glue_v
    (by
      rw [hAret_eq, st.base_inter_torus j₂]
      rintro _ ⟨_, ⟨p, hps, rfl⟩, rfl⟩
      have hpb := punctureSeam_subset_puncturedDiscBase st.genus_pos j₂ hps
      exact ⟨euc2ProdToEuc4 (p.1.1, p.2.1),
        ⟨(p.1.1, p.2.1), ⟨⟨⟨mem_closedBall_zero_iff.mp p.1.2, hpb⟩, hps⟩, p.2.2⟩, rfl⟩, rfl⟩)
    (fun z => ⟨ρ, hρ0, fun t ht0 htle => by
      have hz1 : ‖z.1‖ = 1 := norm_eq_one_of_boundaryS1 z
      refine ⟨?_, fun j₃ => ?_⟩
      · calc ‖c j₂ + (ρ + t) • z.1‖ ≤ ‖c j₂‖ + ‖(ρ + t) • z.1‖ := norm_add_le _ _
          _ = ‖c j₂‖ + (ρ + t) := by rw [norm_smul, Real.norm_of_nonneg (by linarith), hz1, mul_one]
          _ ≤ (1 / 8 - 1 / (8 * (g : ℝ))) + 2 * ρ := by linarith [swAlphaBody_punctureCenter_norm_le st.genus_pos j₂]
          _ = 1 / 8 := by
              have hgp := st.genus_pos; have hg' : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
              change (1 / 8 - 1 / (8 * (g : ℝ))) + 2 * (1 / (16 * (g : ℝ))) = 1 / 8
              field_simp [hg'.ne']; ring
          _ ≤ 1 := by norm_num
      · by_cases h : j₃ = j₂
        · subst h; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith), hz1, mul_one]; linarith
        · have hgap := swAlphaBody_punctureCenter_dist_ge st.genus_pos (Ne.symm h)
          have htri := norm_sub_norm_le (c j₂ - c j₃) (-((ρ + t) • z.1))
          rw [sub_neg_eq_add, show (c j₂ - c j₃) + (ρ + t) • z.1 = (c j₂ + (ρ + t) • z.1) - c j₃ by abel,
            norm_neg, norm_smul, Real.norm_of_nonneg (by linarith), hz1, mul_one] at htri
          linarith⟩)
  -- 2. Injective collar + open avoidance for `st.torusMap j₂` against `(K_avoid ∪ K_bB) ∪ K_othTor`:
  obtain ⟨r_G, hrG0, _, hrG_inj⟩ := r2b_injOn_open_nhds_of_compact
    (st.isOpen_torusOpenDom j₂) s32c_isCompact_modelPuncturedTorus4D (st.torus_subset_dom j₂)
    (st.contMDiffOn_torusMap j₂) (st.bij_fderiv_torusMap j₂) (st.injOn_torus j₂)
  let K_othTor : Set M := ⋃ (j₃ : Fin g) (_ : j₃ ≠ j₂), st.torusMap j₃ '' modelPuncturedTorus4D
  have hKoth_cl : IsClosed K_othTor := isClosed_iUnion_of_finite fun j₃ =>
    isClosed_iUnion_of_finite fun _ =>
      (s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        ((st.contMDiffOn_torusMap j₃).continuousOn.mono (st.torus_subset_dom j₃))).isClosed
  let K_av_tor : Set M := K_avoid ∪ K_bB
  have hKav_cl : IsClosed K_av_tor := hK_cl.union hKbB_cl
  let U_G : Set Euc4 := st.torusOpenDom j₂ ∩ st.torusMap j₂ ⁻¹' (U_shell ∩ (K_av_tor ∪ K_othTor)ᶜ)
  have hUG_open : IsOpen U_G := (st.contMDiffOn_torusMap j₂).continuousOn.isOpen_inter_preimage
    (st.isOpen_torusOpenDom j₂) (hU_open.inter (hKav_cl.union hKoth_cl).isOpen_compl)
  have hMod_sub_UG : modelPuncturedTorus4D ⊆ U_G := fun z hz => by
    have hth : st.torusMap j₂ z ∈ st.toThickened.thickening := by
      rw [st.thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, z, hz, rfl⟩)
    refine ⟨st.torus_subset_dom j₂ hz, hSt_shell hth, fun hm => hm.elim
      (fun hkb => hkb.elim
        (Set.disjoint_left.mp hOpen_avoid ⟨hth, swAlphaBody_stage_torusPt_not_bdry st j₂ hz⟩)
        (Set.disjoint_left.mp (hV3B.hTor_clear j₂) ⟨z, hz, rfl⟩)) fun ho => ?_⟩
    rcases Set.mem_iUnion.mp ho with ⟨j₃, hj₃⟩; rcases Set.mem_iUnion.mp hj₃ with ⟨hne, hmt⟩
    exact Set.disjoint_left.mp (st.torus_pw_disjoint hne.symm) ⟨z, hz, rfl⟩ hmt
  obtain ⟨r_u, hru0, hru_sub⟩ := s32c_isCompact_modelPuncturedTorus4D.exists_thickening_subset_open
    hUG_open hMod_sub_UG
  -- 3. Seam normal-fiber homotopy `H₂`:
  have hmatch : ∀ v : ClosedD2, st.baseMap (euc2ProdToEuc4 (u_s, v.1)) =
      st.torusMap j₂ (torusThickMap (γ 1).1.1 (γ 1).2.1 v.1) := fun v => by
    rw [hseam_glue_v e_rad v.1 (mem_closedBall_zero_iff.mp v.2), hse_eq]
  obtain ⟨ε_nh, hεnh0, hNH⟩ := bdyV2_seam_normal_homotopy_clear
    st.isOpen_baseOpenDom (st.isOpen_torusOpenDom j₂)
    st.contMDiffOn_baseMap (st.contMDiffOn_torusMap j₂)
    st.bij_fderiv_baseMap (st.bij_fderiv_torusMap j₂)
    hAret_cpt hF_dom hF_inj (st.torus_subset_dom j₂) (st.injOn_torus j₂)
    hγ1 (hseam_in_A e_rad) hmatch (hKav_cl.union hKoth_cl) hU_open
    (fun w => by
      change st.baseMap (euc2ProdToEuc4 (u_s, (boundaryS1ToD2 w).1)) ∉ _ ∧
        st.baseMap (euc2ProdToEuc4 (u_s, (boundaryS1ToD2 w).1)) ∈ _
      rw [hmatch (boundaryS1ToD2 w)]
      have hm := hMod_sub_UG ⟨(γ 1, boundaryS1ToD2 w), ⟨hγ_mem 1, trivial⟩, rfl⟩
      exact ⟨hm.2.2, hm.2.1⟩)
  -- 4. `V3B` base-side seam slide `H₃`:
  obtain ⟨ε_sb, hεsb0, hSB⟩ := swAlphaBody_surfaceStage_seam_base_slide_v3b st j₂ e_rad
    hK_cl hKbB_cl hU_open hSt_shell hOpen_avoid hV3B hu_lt hu_out hu_anc_nobB
  refine ⟨min (1 : ℝ) (min (min ε_nb (min r_G r_u)) (min ε_nh ε_sb)),
    lt_min zero_lt_one (lt_min (lt_min hεnb0 (lt_min hrG0 hru0)) (lt_min hεnh0 hεsb0)), fun r hr0 hrle => ?_⟩
  have hr_one : r ≤ 1 := hrle.trans (min_le_left _ _)
  have hrle' := hrle.trans (min_le_right _ _)
  have hr_nb : r ≤ ε_nb := hrle'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr_G : r ≤ r_G := hrle'.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hr_u : r ≤ r_u := hrle'.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hr_nh : r ≤ ε_nh := hrle'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_sb : r ≤ ε_sb := hrle'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmem_UG : ∀ (s : unitInterval) (z : BoundaryS1),
      torusThickMap (γ s).1.1 (γ s).2.1 ((1 + r) • z.1) ∈ U_G := fun s z =>
    hru_sub (Metric.mem_thickening_iff.mpr
      ⟨torusThickMap (γ s).1.1 (γ s).2.1 z.1, ⟨(γ s, boundaryS1ToD2 z), ⟨hγ_mem s, trivial⟩, rfl⟩,
       lt_of_le_of_lt (swAlphaBody_torusThickMap_normal_dist_le (γ s).1 (γ s).2 z hr0) (by linarith)⟩)
  let H₁ : C(unitInterval × BoundaryS1, M) :=
    ⟨fun q => st.torusMap j₂ (torusThickMap (γ q.1).1.1 (γ q.1).2.1 ((1 + r) • q.2.1)),
     (st.contMDiffOn_torusMap j₂).continuousOn.comp_continuous
       (s32c_torusThickMap_continuous.comp
         ((((continuous_subtype_val.comp (continuous_fst.comp (γ.continuous.comp continuous_fst))).prodMk
           (continuous_subtype_val.comp (continuous_snd.comp (γ.continuous.comp continuous_fst))))).prodMk
           ((continuous_subtype_val.comp continuous_snd).const_smul (1 + r))))
       fun q => (hmem_UG q.1 q.2).1⟩
  obtain ⟨H₂, hH20, hH21, hH2_av, hH2_sh⟩ := hNH r hr0 hr_nh
  obtain ⟨H₃, hH30, hH31, hH3_av, hH3_sh⟩ := hSB r hr0 hr_sb
  let H₁₂ := bdyV2ConcatHomotopy H₁ H₂ (fun z => (hH20 z).symm)
  obtain ⟨h12_0, h12_1, h12_m⟩ := bdyV2ConcatHomotopy_props H₁ H₂ (fun z => (hH20 z).symm)
  let H := bdyV2ConcatHomotopy H₁₂ H₃ (fun z => (h12_1 z).trans ((hH21 z).trans (hH30 z).symm))
  obtain ⟨hH0, hH1, hH_m⟩ := bdyV2ConcatHomotopy_props H₁₂ H₃
    (fun z => (h12_1 z).trans ((hH21 z).trans (hH30 z).symm))
  refine ⟨H, fun z => (hH0 z).trans ((h12_0 z).trans
    (congrArg (fun q : BoundaryS1 × BoundaryS1 =>
      st.torusMap j₂ (torusThickMap q.1.1 q.2.1 ((1 + r) • z.1))) hγ0)),
    fun z => (hH1 z).trans (hH31 z), ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨⟨s, z⟩, rfl⟩ hm
    rcases hH_m s z with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
    · dsimp only at hτ; rw [← hτ] at hm
      rcases h12_m τ z with ⟨σ, _, hσ⟩ | ⟨σ, _, hσ⟩
      · dsimp only at hσ; rw [← hσ] at hm
        rcases hm with hKav | hTh
        · exact (hmem_UG σ z).2.2 (Or.inl hKav)
        · rw [st.thickening_eq] at hTh
          rcases hTh with hB | hT
          · rw [← hAret_eq] at hB; exact (hNB (γ σ) (hγ_mem σ) z r hr0 hr_nb).2 hB
          · rcases Set.mem_iUnion.mp hT with ⟨j₃, hj₃⟩
            by_cases h : j₃ = j₂
            · subst h; rcases hj₃ with ⟨w, hw, hwe⟩
              have hEq := hrG_inj
                (Metric.mem_thickening_iff.mpr ⟨torusThickMap (γ σ).1.1 (γ σ).2.1 z.1,
                  ⟨(γ σ, boundaryS1ToD2 z), ⟨hγ_mem σ, trivial⟩, rfl⟩,
                  lt_of_le_of_lt (swAlphaBody_torusThickMap_normal_dist_le (γ σ).1 (γ σ).2 z hr0) (by linarith)⟩)
                (Metric.self_subset_thickening hrG0 _ hw) hwe.symm
              rcases hw with ⟨⟨q', v'⟩, _, rfl⟩
              have hgt : ∀ i : Fin 2, -4 < ((1 + r) • z.1) i := fun i => by
                have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 + r) • z.1) i)
                rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one] at h1
                linarith [(abs_le.mp h1).1, hr_one]
              have hgt' : ∀ i : Fin 2, -4 < v'.1 i := fun i => by
                have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v'.1 i).trans
                  (mem_closedBall_zero_iff.mp v'.2)
                linarith [(abs_le.mp h1).1]
              have hU1 := (r2bTorusUnpack_torusThickMap (θ := (γ σ).1) (φ := (γ σ).2) (hgt 0) (hgt 1)).2.1
              have hU2 := (r2bTorusUnpack_torusThickMap (θ := q'.1) (φ := q'.2) (hgt' 0) (hgt' 1)).2.1
              have hv := congrArg (fun a => ‖r2bTorusUnpackV a‖) hEq
              rw [hU1, hU2, norm_smul, Real.norm_of_nonneg (by linarith),
                norm_eq_one_of_boundaryS1, mul_one] at hv
              linarith [mem_closedBall_zero_iff.mp v'.2]
            · exact (hmem_UG σ z).2.2 (Or.inr (Set.mem_iUnion.mpr ⟨j₃, Set.mem_iUnion.mpr ⟨h, hj₃⟩⟩))
      · dsimp only at hσ; rw [← hσ] at hm
        refine Set.disjoint_left.mp hH2_av ⟨(σ, z), rfl⟩ ?_
        rcases hm with hKav | hTh
        · exact Or.inl (Or.inl (Or.inl hKav))
        · rw [st.thickening_eq] at hTh
          rcases hTh with hB | hT
          · rw [← hAret_eq] at hB; exact Or.inl (Or.inr hB)
          · rcases Set.mem_iUnion.mp hT with ⟨j₃, hj₃⟩
            by_cases h : j₃ = j₂
            · subst h; exact Or.inr hj₃
            · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j₃, Set.mem_iUnion.mpr ⟨h, hj₃⟩⟩)))
    · dsimp only at hτ; rw [← hτ] at hm; exact Set.disjoint_left.mp hH3_av ⟨(τ, z), rfl⟩ hm
  · rintro _ ⟨⟨s, z⟩, rfl⟩
    rcases hH_m s z with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
    · dsimp only at hτ; rw [← hτ]
      rcases h12_m τ z with ⟨σ, _, hσ⟩ | ⟨σ, _, hσ⟩
      · dsimp only at hσ; rw [← hσ]; exact (hmem_UG σ z).2.1
      · dsimp only at hσ; rw [← hσ]; exact hH2_sh ⟨(σ, z), rfl⟩
    · dsimp only at hτ; rw [← hτ]; exact hH3_sh ⟨(τ, z), rfl⟩

end V3BSurfaceStageSlides

#print axioms swAlphaBody_puncturedBase_path_avoiding_balls
#print axioms swAlphaBody_convex_patch_exit_ray
#print axioms swAlphaBody_puncturedBase_path_avoiding_local_exit_patches
#print axioms swAlphaBody_puncturedBase_path_avoiding_convex_patches
#print axioms swAlphaBody_puncturedTorus_path_avoiding_balls
#print axioms swAlphaBodyV3BStageClear_of_v3
#print axioms swAlphaBodyV3BStageClear_of_convex_bad_sets
#print axioms swAlphaBodyV3BStageClear_of_local_exit_balls
#print axioms swAlphaBody_base_v3b_clean_trim
#print axioms swAlphaBody_surfaceStage_base_slide_v3b
#print axioms swAlphaBody_surfaceStage_seam_base_slide_v3b
#print axioms swAlphaBody_surfaceStage_torus_slide_v3b

end Poincare4DModern.Core
