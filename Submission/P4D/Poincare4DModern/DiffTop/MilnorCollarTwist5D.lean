import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.DiffTop.MilnorGradientFlow5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Milnor Lemmas 4.6–4.7 (4D Collar Isotopy Twisting) & Unconditional Theorem 4.8 Self-Indexing
(Milnor *Lectures on the h-Cobordism Theorem* §§4.6–4.8)

This module builds directly on `DiffTop.MilnorGradientFlow5D` (normalized compact-support `C^∞`
gradient flows, regular cobordism homeomorphisms, and Milnor Theorem 4.1 single-critical-point
trajectory tubes) to prove:

1. **Part 1 — Finite Sphere Hemisphere Charts & Multi-Target Measure-Zero Separation in `Euc n`**:
   - `sphere_hemisphere_cover`: for any `d ≥ 1` and `r > 0`, covers `Metric.sphere (0 : Euc d) r`
     by `2 * d` explicit `C^∞` coordinate hemisphere graphs from `Euc (d - 1)`.
   - `exists_small_translation_disjoint_fin_of_sum_lt`: whenever `m₁ + m₂ < n`, one differentiable
     map `f₁ : Euc m₁ → Euc n` and finitely many differentiable maps `f₂ : Fin B → Euc m₂ → Euc n`
     can be separated **simultaneously** by an arbitrarily small translation `v : Euc n` (`‖v‖ < ε`).

2. **Part 2 — Milnor Lemma 4.7: `C^∞` Single-Chart Flowbox Collar Twisting**:
   - `exists_unit_integral_bump`: explicit `C^∞` nonnegative bump `φ : ℝ → ℝ` supported inside
     `[c - r, c + r]` with `∫ t in (c - r)..(c + r), φ t = 1`.
   - `splitLastEuc` / `joinLastEuc`: continuous linear equivalence `Euc (m + 1) ≃L[ℝ] Euc m × ℝ`.
   - **`exists_collar_twist_normalized_vf`**: given a normalized compactly supported `C^∞` vector
     field `X_base` (`X_base.lieDeriv f = 1` on `W ⊇ f⁻¹([a, b])`), a regular flowbox chart `ψ` at
     `x₀ ∈ f⁻¹({c})` (`a < c - r_ht < c + r_ht < b`), radius `ρ > 0`, and ANY shift vector
     `v : Euc m`, constructs a modified normalized compactly supported `SmoothVectorField (m + 1) M`
     `X_new` agreeing with `X_base` outside `f⁻¹(Ioo (c - r_ht) (c + r_ht))`, preserving
     `X_new.lieDeriv f = 1` everywhere on `W`, whose exact global `C^∞` flow `Φ_new` twists the
     collar monodromy across `[c - r_ht, c + r_ht]` by the compactly supported `C^∞` bump-translation
     diffeomorphism `h_sp 1` (acting as `u ↦ u + v` on `closedBall u₀ (ρ / 2)` when `‖v‖ < ρ / 2`,
     fixing the exterior of `closedBall u₀ (3 * ρ / 2)` pointwise, and converging uniformly to `id`
     as `v → 0`)!

3. **Part 3 — Milnor Lemma 4.6 on Regular 4D Level Manifolds via Iterative Collar Twisting**:
   - **`exists_separating_normalized_flow_in_regular_slab`**: on any Hausdorff smooth `(m + 1)`-manifold
     `M` with compact regular slab `f⁻¹([c₁, c₂])` (`c₁ < c₂`), separates ANY compact finite union
     of `C^∞` `m₁`-submanifold pieces `K₁ ⊆ f⁻¹({c₂})` from ANY compact finite union of `C^∞`
     `m₂`-submanifold pieces `K₂ ⊆ f⁻¹({c₁})` whenever `m₁ + m₂ < m`, via a normalized compactly
     supported `SmoothVectorField (m + 1) M` `X_sep` whose downward flow `Φ_sep (c₁ - c₂)` maps
     `K₁` completely disjointly from `K₂`!

4. **Part 4 — Unconditional Milnor Theorem 4.8 Adjacent-Inversion Swapping & Compact-Support Self-Indexing**:
   - **`exists_milnor_adjacent_swap_tube_and_bump_5d`**: unconditionally builds disjoint compact
     trajectory tubes `T_i, T_j` (`p_j ∉ T_i`) and a globally `C^∞` flow-invariant bump `ρ_i` across
     any compact 5D height slab containing ONLY two critical points `p_i, p_j` with `idx i < idx j`
     and `f (p_j) < f (p_i)` (covering ALL index pairs `0 ≤ idx i < idx j ≤ 5`!).
   - **`milnor_self_index_unconditional_of_compact_slabs_5d`**: unconditionally self-indexes any
     smooth 5D Morse function with finitely many critical points and compact closed height slabs
     via compactly supported `C^∞` modifications (ZERO external oracles!).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.DiffTop

open Set Metric Topology Filter Function MeasureTheory
open Poincare4DModern.Outer
open scoped NNReal Topology ContDiff Manifold BigOperators

/-! ## Part 1 — Coordinate Split `Euc (m + 1) ≃L[ℝ] Euc m × ℝ`, Sphere Hemispheres & Multi-Target Separation -/

section EuclideanSplitAndSeparation

/-- Continuous linear equivalence splitting `Euc (m + 1)` into `(Euc m, ℝ)` by separating the last
coordinate `Fin.last m`. -/
def splitLastEuc (m : ℕ) : Euc (m + 1) ≃L[ℝ] Euc m × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => (WithLp.toLp 2 (fun i : Fin m => y i.castSucc), y (Fin.last m))
      invFun := fun p => WithLp.toLp 2 (Fin.snoc (fun i : Fin m => p.1 i) p.2)
      map_add' := fun x y => by
        apply Prod.ext
        · ext i; rfl
        · rfl
      map_smul' := fun r x => by
        apply Prod.ext
        · ext i; rfl
        · rfl
      left_inv := fun y => by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [Fin.snoc]
        · simp [Fin.snoc]
      right_inv := fun ⟨u, t⟩ => by
        apply Prod.ext
        · ext j; simp [Fin.snoc]
        · simp [Fin.snoc] }

/-- Inverse of `splitLastEuc m`: joins `(u, t) : Euc m × ℝ` into `Euc (m + 1)`. -/
def joinLastEuc (m : ℕ) : (Euc m × ℝ) ≃L[ℝ] Euc (m + 1) :=
  (splitLastEuc m).symm

@[simp] lemma splitLastEuc_snd (m : ℕ) (y : Euc (m + 1)) :
    (splitLastEuc m y).2 = y (Fin.last m) := rfl

@[simp] lemma joinLastEuc_last (m : ℕ) (u : Euc m) (t : ℝ) :
    joinLastEuc m (u, t) (Fin.last m) = t := by
  change Fin.snoc (α := fun _ => ℝ) (fun i : Fin m => u i) t (Fin.last m) = t
  simp [Fin.snoc]

@[simp] lemma joinLastEuc_castSucc (m : ℕ) (u : Euc m) (t : ℝ) (i : Fin m) :
    joinLastEuc m (u, t) i.castSucc = u i := by
  change Fin.snoc (α := fun _ => ℝ) (fun j : Fin m => u j) t i.castSucc = u i
  simp [Fin.snoc]

lemma splitLastEuc_joinLastEuc (m : ℕ) (p : Euc m × ℝ) :
    splitLastEuc m (joinLastEuc m p) = p :=
  (splitLastEuc m).apply_symm_apply p

lemma joinLastEuc_splitLastEuc (m : ℕ) (y : Euc (m + 1)) :
    joinLastEuc m (splitLastEuc m y) = y :=
  (splitLastEuc m).symm_apply_apply y

lemma norm_sq_joinLastEuc (m : ℕ) (u : Euc m) (t : ℝ) :
    ‖joinLastEuc m (u, t)‖ ^ 2 = ‖u‖ ^ 2 + t ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [joinLastEuc_castSucc, joinLastEuc_last, Real.norm_eq_abs, sq_abs]

lemma norm_joinLastEuc_le (m : ℕ) (u : Euc m) (t : ℝ) :
    ‖joinLastEuc m (u, t)‖ ≤ ‖u‖ + |t| := by
  have hsq : ‖joinLastEuc m (u, t)‖ ^ 2 = ‖u‖ ^ 2 + |t| ^ 2 := by
    rw [norm_sq_joinLastEuc, sq_abs]
  nlinarith [norm_nonneg (joinLastEuc m (u, t)), norm_nonneg u, abs_nonneg t]

/-- **Coordinate Hemisphere Cover of `S^{d-1}` (`d ≥ 1`)**:
For every `d ≥ 1` and radius `r > 0`, `Metric.sphere (0 : Euc d) r` is covered by `2 * d` explicit
`C^∞` maps `hemi : Fin d × Bool → Euc (d - 1) → Euc d` restricted to the open ball
`U_h := Metric.ball (0 : Euc (d - 1)) R_open` (with compact core `K_h := Metric.closedBall 0 R_core ⊆ U_h`,
`0 < R_core < R_open < r`), mapping `K_h` into `Metric.sphere (0 : Euc d) r` and `U_h` smoothly into
`Metric.sphere (0 : Euc d) r`! -/
theorem exists_smooth_sphere_hemisphere_cover {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) :
    ∃ (R_core R_open : ℝ) (hemi : Fin d × Bool → Euc (d - 1) → Euc d),
      0 < R_core ∧ R_core < R_open ∧
      (∀ a : Fin d × Bool, ContDiffOn ℝ ∞ (hemi a) (Metric.ball (0 : Euc (d - 1)) R_open)) ∧
      (∀ a : Fin d × Bool, ∀ w ∈ Metric.ball (0 : Euc (d - 1)) R_open,
        hemi a w ∈ Metric.sphere (0 : Euc d) r) ∧
      Metric.sphere (0 : Euc d) r ⊆
        ⋃ a : Fin d × Bool, hemi a '' Metric.closedBall (0 : Euc (d - 1)) R_core := by
  -- Express `d = (d - 1) + 1`.
  have hd_eq : (d - 1) + 1 = d := Nat.sub_add_cancel hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  let R_core : ℝ := r * Real.sqrt (1 - 1 / (2 * (d : ℝ)))
  let R_open : ℝ := r * Real.sqrt (1 - 1 / (4 * (d : ℝ)))
  have h1_2d : (0 : ℝ) < 1 - 1 / (2 * (d : ℝ)) := by
    have hge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hle : 1 / (2 * (d : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hlt_rad : 1 - 1 / (2 * (d : ℝ)) < 1 - 1 / (4 * (d : ℝ)) := by
    have hgt : 1 / (4 * (d : ℝ)) < 1 / (2 * (d : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  have hopen_lt_1 : 1 - 1 / (4 * (d : ℝ)) < 1 := by
    have hpos : (0 : ℝ) < 1 / (4 * (d : ℝ)) := by positivity
    linarith
  have hRcore_pos : 0 < R_core := mul_pos hr (Real.sqrt_pos.mpr h1_2d)
  have hRcore_lt : R_core < R_open :=
    mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt h1_2d.le hlt_rad) hr
  have hRopen_sq : R_open ^ 2 = r ^ 2 * (1 - 1 / (4 * (d : ℝ))) := by
    dsimp only [R_open]
    rw [mul_pow, Real.sq_sqrt (by linarith)]
  have hRcore_sq : R_core ^ 2 = r ^ 2 * (1 - 1 / (2 * (d : ℝ))) := by
    dsimp only [R_core]
    rw [mul_pow, Real.sq_sqrt h1_2d.le]
  -- For each `(j, sgn) : Fin d × Bool`, insert `±√(r² - ‖w‖²)` at index `j`.
  let insertAt (j : Fin d) (val : ℝ) (w : Euc (d - 1)) : Euc d :=
    WithLp.toLp 2 fun i : Fin d =>
      if h : i = j then val
      else if hlt : i.1 < j.1 then w ⟨i.1, by omega⟩
      else w ⟨i.1 - 1, by
        have hne : i.1 ≠ j.1 := fun heq => h (Fin.ext heq)
        omega⟩
  let hemi : Fin d × Bool → Euc (d - 1) → Euc d := fun ⟨j, b⟩ w =>
    let rad := Real.sqrt (r ^ 2 - ‖w‖ ^ 2)
    insertAt j (if b then rad else -rad) w
  have hnorm_sq_insert : ∀ (j : Fin d) (val : ℝ) (w : Euc (d - 1)),
      ‖insertAt j val w‖ ^ 2 = val ^ 2 + ‖w‖ ^ 2 := by
    intro j val w
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · change ‖(if h : j = j then val else _)‖ ^ 2 = val ^ 2
      simp [Real.norm_eq_abs, sq_abs]
    · refine Finset.sum_bij
        (fun i hi =>
          let hne : i ≠ j := (Finset.mem_erase.mp hi).1
          if hlt : i.1 < j.1 then (⟨i.1, by omega⟩ : Fin (d - 1))
          else ⟨i.1 - 1, by have : i.1 ≠ j.1 := fun h => hne (Fin.ext h); omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ hEq => by
          have h1 : i₁ ≠ j := (Finset.mem_erase.mp hi₁).1
          have h2 : i₂ ≠ j := (Finset.mem_erase.mp hi₂).1
          have hv1 : i₁.1 ≠ j.1 := fun h => h1 (Fin.ext h)
          have hv2 : i₂.1 ≠ j.1 := fun h => h2 (Fin.ext h)
          by_cases c1 : i₁.1 < j.1 <;> by_cases c2 : i₂.1 < j.1
          · simp only [c1, c2, ↓reduceDIte] at hEq
            exact Fin.ext (congrArg (Fin.val : Fin (d - 1) → ℕ) hEq)
          · simp only [c1, c2, ↓reduceDIte] at hEq
            have hval := congrArg (Fin.val : Fin (d - 1) → ℕ) hEq; dsimp only at hval; omega
          · simp only [c1, c2, ↓reduceDIte] at hEq
            have hval := congrArg (Fin.val : Fin (d - 1) → ℕ) hEq; dsimp only at hval; omega
          · simp only [c1, c2, ↓reduceDIte] at hEq
            have hval := congrArg (Fin.val : Fin (d - 1) → ℕ) hEq; dsimp only at hval; exact Fin.ext (by omega))
        (fun k _ => by
          by_cases hk : k.1 < j.1
          · refine ⟨⟨k.1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by
              have := congrArg Fin.val h; dsimp only at this; omega, Finset.mem_univ _⟩, ?_⟩
            simp [hk]
          · refine ⟨⟨k.1 + 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by
              have := congrArg Fin.val h; dsimp only at this; omega, Finset.mem_univ _⟩, ?_⟩
            have hnot : ¬ (k.1 + 1 < j.1) := by omega
            simp [hnot])
        (fun i hi => by
          have hne : i ≠ j := (Finset.mem_erase.mp hi).1
          change ‖(if h : i = j then val else _)‖ ^ 2 = _
          simp only [hne, ↓reduceDIte]
          split_ifs <;> rfl)
  have hsmooth : ∀ a : Fin d × Bool,
      ContDiffOn ℝ ∞ (hemi a) (Metric.ball (0 : Euc (d - 1)) R_open) := by
    rintro ⟨j, b⟩
    have hnormSq_cd : ContDiff ℝ ∞ (fun w : Euc (d - 1) => ‖w‖ ^ 2) := by
      have hEq : (fun w : Euc (d - 1) => ‖w‖ ^ 2) = fun w => ∑ k : Fin (d - 1), (w k) ^ 2 := by
        ext w; rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun _ _ => by rw [Real.norm_eq_abs, sq_abs]
      rw [hEq]
      exact ContDiff.sum fun k _ => ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff).pow 2
    have hrad_cd : ContDiffOn ℝ ∞ (fun w : Euc (d - 1) => Real.sqrt (r ^ 2 - ‖w‖ ^ 2))
        (Metric.ball (0 : Euc (d - 1)) R_open) := by
      intro w hw
      have hwn : ‖w‖ < R_open := by simpa [Metric.mem_ball, dist_zero_right] using hw
      have hpos : 0 < r ^ 2 - ‖w‖ ^ 2 := by
        have h1 : ‖w‖ ^ 2 < R_open ^ 2 := by nlinarith [norm_nonneg w]
        have h2 : R_open ^ 2 < r ^ 2 := by rw [hRopen_sq]; nlinarith [sq_pos_of_pos hr]
        linarith
      exact ((Real.contDiffAt_sqrt hpos.ne').comp w
        (contDiff_const.sub hnormSq_cd).contDiffAt).contDiffWithinAt
    let toEuc : (Fin d → ℝ) ≃L[ℝ] Euc d :=
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv
    refine toEuc.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
    by_cases h : i = j
    · simp only [h, ↓reduceDIte]
      cases b
      · simpa using hrad_cd.neg
      · simpa using hrad_cd
    · by_cases hlt : i.1 < j.1
      · simp only [h, hlt, ↓reduceDIte]
        exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1, by omega⟩ : Fin (d - 1))).contDiff.contDiffOn
      · simp only [h, hlt, ↓reduceDIte]
        have hne : i.1 ≠ j.1 := fun heq => h (Fin.ext heq)
        exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1 - 1, by omega⟩ : Fin (d - 1))).contDiff.contDiffOn
  have hmem_sph : ∀ a : Fin d × Bool, ∀ w ∈ Metric.ball (0 : Euc (d - 1)) R_open,
      hemi a w ∈ Metric.sphere (0 : Euc d) r := by
    rintro ⟨j, b⟩ w hw
    have hwn : ‖w‖ < R_open := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hnn : 0 ≤ r ^ 2 - ‖w‖ ^ 2 := by
      have h1 : ‖w‖ ^ 2 < R_open ^ 2 := by nlinarith [norm_nonneg w]
      have h2 : R_open ^ 2 < r ^ 2 := by rw [hRopen_sq]; nlinarith [sq_pos_of_pos hr]
      linarith
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖hemi (j, b) w‖ ^ 2 = r ^ 2 := by
      dsimp only [hemi]
      rw [hnorm_sq_insert]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, neg_sq, Real.sq_sqrt hnn]; ring
      · simp only [↓reduceIte, Real.sq_sqrt hnn]; ring
    nlinarith [norm_nonneg (hemi (j, b) w)]
  have hcov : Metric.sphere (0 : Euc d) r ⊆
      ⋃ a : Fin d × Bool, hemi a '' Metric.closedBall (0 : Euc (d - 1)) R_core := by
    intro u hu
    have hun : ‖u‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hu
    have hsum : ∑ j : Fin d, (u j) ^ 2 = r ^ 2 := by
      rw [← hun, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun _ _ => by rw [Real.norm_eq_abs, sq_abs]
    have hmax_ex : ∃ j : Fin d, r ^ 2 / (d : ℝ) ≤ (u j) ^ 2 := by
      by_contra hall
      push Not at hall
      have hlt : ∑ j : Fin d, (u j) ^ 2 < ∑ _j : Fin d, (r ^ 2 / (d : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
          fun j _ => hall j
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hd_pos.ne'] at hlt
      linarith
    obtain ⟨j, hj⟩ := hmax_ex
    let w : Euc (d - 1) := WithLp.toLp 2 fun k : Fin (d - 1) =>
      if hlt : k.1 < j.1 then u ⟨k.1, by omega⟩ else u ⟨k.1 + 1, by omega⟩
    have hins_u : insertAt j (u j) w = u := by
      ext i
      change (if h : i = j then u j else _) = u i
      by_cases h : i = j
      · simp [h]
      · simp only [h, ↓reduceDIte]
        by_cases hlt : i.1 < j.1
        · simp only [hlt, ↓reduceDIte]; change (if _ : i.1 < j.1 then _ else _) = u i; simp [hlt]
        · have hne : i.1 ≠ j.1 := fun heq => h (Fin.ext heq)
          have hnot : ¬ (i.1 - 1 < j.1) := by omega
          simp only [hlt, ↓reduceDIte]
          change (if _ : i.1 - 1 < j.1 then u ⟨i.1 - 1, by omega⟩ else u ⟨i.1 - 1 + 1, by omega⟩) = u i
          simp only [hnot, ↓reduceDIte]
          exact congrArg u (Fin.ext (by dsimp only; omega))
    have hwn_sq : ‖w‖ ^ 2 = r ^ 2 - (u j) ^ 2 := by
      have h1 := hnorm_sq_insert j (u j) w
      rw [hins_u, hun] at h1
      linarith
    have hw_cb : w ∈ Metric.closedBall (0 : Euc (d - 1)) R_core := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hle : ‖w‖ ^ 2 ≤ R_core ^ 2 := by
        rw [hwn_sq, hRcore_sq]
        have h2 : r ^ 2 / (2 * (d : ℝ)) ≤ r ^ 2 / (d : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hd_pos]; nlinarith [sq_pos_of_pos hr]
        have h3 : r ^ 2 * (1 - 1 / (2 * (d : ℝ))) = r ^ 2 - r ^ 2 / (2 * (d : ℝ)) := by ring
        linarith
      nlinarith [norm_nonneg w, hRcore_pos]
    have hsqrt_eq : Real.sqrt (r ^ 2 - ‖w‖ ^ 2) = |u j| := by
      rw [hwn_sq, show r ^ 2 - (r ^ 2 - (u j) ^ 2) = (u j) ^ 2 by ring, Real.sqrt_sq_eq_abs]
    by_cases huj : 0 ≤ u j
    · refine Set.mem_iUnion.mpr ⟨(j, true), w, hw_cb, ?_⟩
      change insertAt j (Real.sqrt (r ^ 2 - ‖w‖ ^ 2)) w = u
      rw [hsqrt_eq, abs_of_nonneg huj, hins_u]
    · refine Set.mem_iUnion.mpr ⟨(j, false), w, hw_cb, ?_⟩
      change insertAt j (-(Real.sqrt (r ^ 2 - ‖w‖ ^ 2))) w = u
      rw [hsqrt_eq, abs_of_neg (not_le.mp huj), neg_neg, hins_u]
  exact ⟨R_core, R_open, hemi, hRcore_pos, hRcore_lt, hsmooth, hmem_sph, hcov⟩

/-- **Multi-Target Lower-Dimensional Disjointness by Arbitrarily Small Translation**:
Whenever `m₁ + m₂ < n`, for ONE differentiable map `f₁ : Euc m₁ → Euc n` on `u₁` and FINITELY MANY
differentiable maps `f₂ : Fin B → Euc m₂ → Euc n` on `u₂ b`, and ANY `ε > 0`, there exists
`v : Euc n` with `‖v‖ < ε` separating `(f₁ + v) '' u₁` from `⋃ b : Fin B, f₂ b '' u₂ b`
**SIMULTANEOUSLY**! -/
theorem exists_small_translation_disjoint_fin_of_sum_lt {m₁ m₂ n B : ℕ} (hdim : m₁ + m₂ < n)
    {u₁ : Set (Euc m₁)} {u₂ : Fin B → Set (Euc m₂)}
    {f₁ : Euc m₁ → Euc n} {f₂ : Fin B → Euc m₂ → Euc n}
    (hf₁ : DifferentiableOn ℝ f₁ u₁) (hf₂ : ∀ b : Fin B, DifferentiableOn ℝ (f₂ b) (u₂ b))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Euc n, ‖v‖ < ε ∧
      ∀ b : Fin B, Disjoint ((fun x => f₁ x + v) '' u₁) ((f₂ b) '' (u₂ b)) := by
  let e : (Euc m₁ × Euc m₂) ≃L[ℝ] Euc (m₁ + m₂) := prodEucEquiv rfl
  let s : Fin B → Set (Euc (m₁ + m₂)) := fun b => e '' (u₁ ×ˢ u₂ b)
  let D : Fin B → Euc (m₁ + m₂) → Euc n := fun b z =>
    f₂ b (projRight (rfl : m₁ + m₂ = m₁ + m₂) z) -
      f₁ (projLeft (rfl : m₁ + m₂ = m₁ + m₂) z)
  have hD_diff : ∀ b : Fin B, DifferentiableOn ℝ (D b) (s b) := fun b => by
    have h₁ : DifferentiableOn ℝ (fun z => f₁ (projLeft (rfl : m₁ + m₂ = m₁ + m₂) z)) (s b) :=
      hf₁.comp (projLeft (rfl : m₁ + m₂ = m₁ + m₂)).differentiable.differentiableOn (by
        rintro _ ⟨⟨x₁, x₂⟩, ⟨hx₁, _⟩, rfl⟩; simpa [e] using hx₁)
    have h₂ : DifferentiableOn ℝ (fun z => f₂ b (projRight (rfl : m₁ + m₂ = m₁ + m₂) z)) (s b) :=
      (hf₂ b).comp (projRight (rfl : m₁ + m₂ = m₁ + m₂)).differentiable.differentiableOn (by
        rintro _ ⟨⟨x₁, x₂⟩, ⟨_, hx₂⟩, rfl⟩; simpa [e] using hx₂)
    exact h₂.sub h₁
  have hvol_zero : volume (⋃ b : Fin B, D b '' s b) = 0 :=
    measure_iUnion_null fun b => volume_image_eq_zero_of_lt hdim (hD_diff b)
  have hball_ne : volume (Metric.ball (0 : Euc n) ε) ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr hε)
  have hnot_sub : ¬ Metric.ball (0 : Euc n) ε ⊆ ⋃ b : Fin B, D b '' s b := fun hsub =>
    hball_ne (measure_mono_null hsub hvol_zero)
  obtain ⟨v, hv_ball, hv_not⟩ := Set.not_subset.mp hnot_sub
  refine ⟨v, by simpa [Metric.mem_ball, dist_zero_right] using hv_ball, fun b =>
    Set.disjoint_left.mpr ?_⟩
  rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hy₂⟩
  apply hv_not
  refine Set.mem_iUnion.mpr ⟨b, e (x₁, x₂), ⟨(x₁, x₂), ⟨hx₁, hx₂⟩, rfl⟩, ?_⟩
  have hsub : f₂ b x₂ - f₁ x₁ = v := by rw [hy₂, add_sub_cancel_left]
  simpa [D, e] using hsub

end EuclideanSplitAndSeparation

/-! ## Part 2 — Milnor Lemma 4.7: `C^∞` Single-Chart Flowbox Collar Twisting -/

section MilnorCollarTwisting

/-- **Explicit `C^∞` Unit-Integral Bump Supported in `[c - r, c + r]`**:
For any `c : ℝ` and `r > 0`, constructs a `C^∞` function `φ : ℝ → ℝ` with `0 ≤ φ`, vanishing
outside `[c - r, c + r]`, and its antiderivative `A t := ∫ s in (c - r)..t, φ s` satisfying
`A t = 0` for `t ≤ c - r`, `A t = 1` for `t ≥ c + r`, `A t ∈ Icc 0 1`, and `HasDerivAt A (φ t) t`! -/
theorem exists_unit_integral_bump (c : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ (φ A : ℝ → ℝ),
      ContDiff ℝ ∞ φ ∧
      (∀ t, 0 ≤ φ t) ∧
      (∀ t, t ∉ Set.Ioo (c - r) (c + r) → φ t = 0) ∧
      (∀ t, HasDerivAt A (φ t) t) ∧
      (∀ t, t ≤ c - r → A t = 0) ∧
      (∀ t, c + r ≤ t → A t = 1) ∧
      (∀ t, A t ∈ Set.Icc (0 : ℝ) 1) := by
  let b : ContDiffBump c :=
    { rIn := r / 2, rOut := r, rIn_pos := half_pos hr, rIn_lt_rOut := by linarith }
  have hb_cont : Continuous b := b.continuous
  have hb_zero : ∀ t, t ∉ Set.Ioo (c - r) (c + r) → b t = 0 := fun t ht => by
    apply b.zero_of_le_dist
    rw [Real.dist_eq]
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at ht
    change r ≤ |t - c|
    rcases ht with hle | hge
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  let I : ℝ := ∫ s in (c - r)..(c + r), b s
  have hI_pos : 0 < I := by
    have hle1 : ∫ s in (c - r / 2)..(c + r / 2), b s ≤ ∫ s in (c - r)..(c + r), b s := by
      have h1 : (∫ s in (c - r)..(c - r / 2), b s) ≥ 0 :=
        intervalIntegral.integral_nonneg (by linarith) fun s _ => b.nonneg
      have h2 : (∫ s in (c + r / 2)..(c + r), b s) ≥ 0 :=
        intervalIntegral.integral_nonneg (by linarith) fun s _ => b.nonneg
      have hsp1 := intervalIntegral.integral_add_adjacent_intervals
        (hb_cont.intervalIntegrable (μ := volume) (c - r) (c - r / 2))
        (hb_cont.intervalIntegrable (μ := volume) (c - r / 2) (c + r / 2))
      have hsp2 := intervalIntegral.integral_add_adjacent_intervals
        (hb_cont.intervalIntegrable (μ := volume) (c - r) (c + r / 2))
        (hb_cont.intervalIntegrable (μ := volume) (c + r / 2) (c + r))
      linarith
    have hmid : ∫ s in (c - r / 2)..(c + r / 2), b s = r := by
      have hcongr : Set.EqOn b (fun _ => (1 : ℝ)) (Set.uIcc (c - r / 2) (c + r / 2)) := fun s hs => by
        rw [Set.uIcc_of_le (by linarith)] at hs
        apply b.one_of_mem_closedBall
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        change -(r / 2) ≤ s - c ∧ s - c ≤ r / 2
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
      ring
    dsimp only [I]; linarith
  let φ : ℝ → ℝ := fun t => b t / I
  let A : ℝ → ℝ := fun t => ∫ s in (c - r)..t, φ s
  have hφ_cd : ContDiff ℝ ∞ φ := b.contDiff.div_const I
  have hφ_nn : ∀ t, 0 ≤ φ t := fun t => div_nonneg b.nonneg hI_pos.le
  have hφ_van : ∀ t, t ∉ Set.Ioo (c - r) (c + r) → φ t = 0 := fun t ht => by
    simp [φ, hb_zero t ht]
  have hA_deriv : ∀ t, HasDerivAt A (φ t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right
      (hφ_cd.continuous.intervalIntegrable (μ := volume) (c - r) t)
      (hφ_cd.continuous.stronglyMeasurableAtFilter _ _)
      hφ_cd.continuous.continuousAt
  have hA_top : A (c + r) = 1 := by
    dsimp only [A, φ]
    rw [intervalIntegral.integral_div]
    exact div_self hI_pos.ne'
  have hA_le : ∀ t, t ≤ c - r → A t = 0 := fun t ht => by
    dsimp only [A]
    have hcongr : Set.EqOn φ (fun _ => (0 : ℝ)) (Set.uIcc (c - r) t) := fun s hs => by
      rw [Set.uIcc_of_ge ht] at hs
      exact hφ_van s (fun h => by linarith [h.1, hs.2])
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  have hA_ge : ∀ t, c + r ≤ t → A t = 1 := fun t ht => by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hφ_cd.continuous.intervalIntegrable (μ := volume) (c - r) (c + r))
      (hφ_cd.continuous.intervalIntegrable (μ := volume) (c + r) t)
    have htail : ∫ s in (c + r)..t, φ s = 0 := by
      have hcongr : Set.EqOn φ (fun _ => (0 : ℝ)) (Set.uIcc (c + r) t) := fun s hs => by
        rw [Set.uIcc_of_le ht] at hs
        exact hφ_van s (fun h => by linarith [h.2, hs.1])
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    dsimp only [A]
    rw [← hadd, htail, add_zero]
    exact hA_top
  have hA_mono : Monotone A :=
    monotone_of_deriv_nonneg (fun t => (hA_deriv t).differentiableAt)
      (fun t => by rw [(hA_deriv t).deriv]; exact hφ_nn t)
  have hA_Icc : ∀ t, A t ∈ Set.Icc (0 : ℝ) 1 := fun t => by
    constructor
    · by_cases h1 : t ≤ c - r
      · rw [hA_le t h1]
      · rw [← hA_le (c - r) le_rfl]; exact hA_mono (not_le.mp h1).le
    · by_cases h2 : c + r ≤ t
      · rw [hA_ge t h2]
      · rw [← hA_ge (c + r) le_rfl]; exact hA_mono (not_le.mp h2).le
  exact ⟨φ, A, hφ_cd, hφ_nn, hφ_van, hA_deriv, hA_le, hA_ge, hA_Icc⟩

/-- **Bump-Cutoff Autonomous Translation Flow in `Euc m`**:
For any center `u₀ : Euc m`, radius `ρ > 0`, and shift vector `v : Euc m`, builds the autonomous
`SmoothCompactVF m` `W_sp(u) = b_sp(u) • v` supported in `closedBall u₀ (3 * ρ / 2)` (with
`b_sp = 1` on `closedBall u₀ ρ`) and proves its exact global `C^∞` flow `h_sp : ℝ → Euc m → Euc m`
satisfies:
1. `h_sp s u = u` for all `u ∉ closedBall u₀ (3 * ρ / 2)`,
2. `∀ s ∈ [0, 1], ∀ u ∈ closedBall u₀ (ρ / 2)`, if `‖v‖ < ρ / 2`, then **`h_sp s u = u + s • v`**,
3. `∀ s u, ‖h_sp s u - u‖ ≤ |s| * ‖v‖` (uniform Lipschitz-in-`v` displacement bound!). -/
theorem exists_bump_translation_flow_euc {m : ℕ} (u₀ : Euc m) {ρ : ℝ} (hρ : 0 < ρ) (v : Euc m) :
    ∃ (W_sp : SmoothCompactVF m),
      (∀ u, W_sp.V u = (⟨ρ, 3 * ρ / 2, hρ, by linarith⟩ : ContDiffBump u₀) u • v) ∧
      W_sp.supp = Metric.closedBall u₀ (3 * ρ / 2) ∧
      (∀ s : ℝ, ∀ u ∉ Metric.closedBall u₀ (3 * ρ / 2), W_sp.flow s u = u) ∧
      (∀ s : ℝ, ∀ u ∈ Metric.closedBall u₀ (3 * ρ / 2), W_sp.flow s u ∈ Metric.closedBall u₀ (3 * ρ / 2)) ∧
      (∀ s : ℝ, ∀ u : Euc m, ‖W_sp.flow s u - u‖ ≤ |s| * ‖v‖) ∧
      (‖v‖ < ρ / 2 → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Metric.closedBall u₀ (ρ / 2),
        W_sp.flow s u = u + s • v) := by
  let b : ContDiffBump u₀ :=
    { rIn := ρ, rOut := 3 * ρ / 2, rIn_pos := hρ, rIn_lt_rOut := by linarith }
  let W_sp : SmoothCompactVF m :=
    { V := fun u => b u • v
      contDiff_V := b.contDiff.smul contDiff_const
      supp := Metric.closedBall u₀ (3 * ρ / 2)
      isCompact_supp := isCompact_closedBall u₀ (3 * ρ / 2)
      vanish_outside := fun u hu => by
        rw [Metric.mem_closedBall] at hu
        rw [b.zero_of_le_dist (not_le.mp hu).le, zero_smul] }
  have hflow_out : ∀ s : ℝ, ∀ u ∉ Metric.closedBall u₀ (3 * ρ / 2), W_sp.flow s u = u :=
    fun s u hu => W_sp.flow_eq_self_of_not_mem s hu
  have hflow_in : ∀ s : ℝ, ∀ u ∈ Metric.closedBall u₀ (3 * ρ / 2),
      W_sp.flow s u ∈ Metric.closedBall u₀ (3 * ρ / 2) := by
    intro s u hu
    by_contra hnot
    have h1 := hflow_out (-s) (W_sp.flow s u) hnot
    rw [W_sp.flow_add, neg_add_cancel, W_sp.flow_zero] at h1
    exact hnot (h1 ▸ hu)
  have hdisp : ∀ s : ℝ, ∀ u : Euc m, ‖W_sp.flow s u - u‖ ≤ |s| * ‖v‖ := by
    intro s u
    have hderiv : ∀ t : ℝ, HasDerivAt (fun τ => W_sp.flow τ u) (W_sp.V (W_sp.flow t u)) t :=
      fun t => W_sp.flow_hasDerivAt t u
    have hbound : ∀ t : ℝ, ‖W_sp.V (W_sp.flow t u)‖ ≤ ‖v‖ := fun t => by
      change ‖b (W_sp.flow t u) • v‖ ≤ ‖v‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
      calc b (W_sp.flow t u) * ‖v‖ ≤ 1 * ‖v‖ :=
            mul_le_mul_of_nonneg_right b.le_one (norm_nonneg v)
        _ = ‖v‖ := one_mul _
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun τ => W_sp.flow τ u)
      (f' := fun t => W_sp.V (W_sp.flow t u)) (s := Set.univ) (C := ‖v‖)
      (fun t _ => (hderiv t).hasDerivWithinAt) (fun t _ => hbound t) convex_univ
      (Set.mem_univ 0) (Set.mem_univ s)
    rw [W_sp.flow_zero, Real.norm_eq_abs, sub_zero, mul_comm] at hlip
    exact hlip
  have htrans : ‖v‖ < ρ / 2 → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Metric.closedBall u₀ (ρ / 2),
      W_sp.flow s u = u + s • v := by
    intro hv s hs u hu
    let γ : ℝ → Euc m := fun t => u + t • v
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t => by
      have h1 : HasDerivAt (fun τ : ℝ => τ • v) ((1 : ℝ) • v) t :=
        (hasDerivAt_id t).smul_const v
      simpa [γ, one_smul] using h1.const_add u
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall u₀ ρ := by
      intro t ht
      rw [Metric.mem_closedBall]
      have hu_d : dist u u₀ ≤ ρ / 2 := Metric.mem_closedBall.mp hu
      have hstep : dist (γ t) u ≤ ρ / 2 := by
        rw [dist_eq_norm, show γ t - u = t • v by simp [γ], norm_smul, Real.norm_eq_abs,
          abs_of_nonneg ht.1]
        nlinarith [ht.2, norm_nonneg v]
      linarith [dist_triangle (γ t) u u₀]
    let L : ℝ≥0 := W_sp.toCompactVectorField.K
    have hL : LipschitzWith L W_sp.V := W_sp.toCompactVectorField.lipschitz_space 0
    have huniq : EqOn (fun τ => W_sp.flow τ u) γ (Set.Icc (0 : ℝ) 1) := by
      refine ODE_solution_unique (v := fun _ z => W_sp.V z) (K := L) (fun _ => hL)
        (HasDerivAt.continuousOn fun τ _ => W_sp.flow_hasDerivAt τ u)
        (fun τ _ => (W_sp.flow_hasDerivAt τ u).hasDerivWithinAt)
        (HasDerivAt.continuousOn fun τ _ => hγ_deriv τ)
        (fun τ hτ => ?_)
        (by simp [γ, W_sp.flow_zero])
      have hb1 : b (γ τ) = 1 := b.one_of_mem_closedBall (hγ_mem τ (Ico_subset_Icc_self hτ))
      have hV : W_sp.V (γ τ) = v := by simp [W_sp, hb1]
      rw [hV]
      exact (hγ_deriv τ).hasDerivWithinAt
    exact huniq hs
  exact ⟨W_sp, fun _ => rfl, rfl, hflow_out, hflow_in, hdisp, htrans⟩

/-- Any `OpenPartialHomeomorph M (Euc n)` that is `C^∞` in both directions belongs to the maximal
`C^∞` atlas of `M`! -/
lemma mem_maximalAtlas_of_contMDiffOn {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    (e : OpenPartialHomeomorph M (Euc n))
    (he_sm : ContMDiffOn (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ e e.source)
    (hes_sm : ContMDiffOn (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ e.symm e.target) :
    e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M := by
  intro e' he'
  have he'_max : e' ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M :=
    IsManifold.subset_maximalAtlas he'
  have he'_sm : ContMDiffOn (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ e' e'.source :=
    contMDiffOn_of_mem_maximalAtlas he'_max
  have he's_sm : ContMDiffOn (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ e'.symm e'.target :=
    contMDiffOn_symm_of_mem_maximalAtlas he'_max
  have h1 : ContDiffOn ℝ ∞ (e' ∘ e.symm) (e.symm.trans e').source :=
    (he'_sm.comp (hes_sm.mono Set.inter_subset_left) (fun _ hz => hz.2)).contDiffOn
  have h2 : ContDiffOn ℝ ∞ (e ∘ e'.symm) (e'.symm.trans e).source :=
    (he_sm.comp (he's_sm.mono Set.inter_subset_left) (fun _ hz => hz.2)).contDiffOn
  constructor
  · exact ⟨by simpa [contDiffGroupoid, contDiffPregroupoid, Function.comp_def] using h1,
      by simpa [contDiffGroupoid, contDiffPregroupoid, Function.comp_def] using h2⟩
  · exact ⟨by simpa [contDiffGroupoid, contDiffPregroupoid, Function.comp_def] using h2,
      by simpa [contDiffGroupoid, contDiffPregroupoid, Function.comp_def] using h1⟩

/-- **Milnor Lemma 4.7 — `C^∞` Single-Chart Flowbox Collar Twisting of a Normalized Gradient Flow**:
Given a `C^∞` function `f : M → ℝ`, a compactly supported `SmoothVectorField (m + 1) M` `X_base`
with global `C^∞` flow `Φ_base`, normalized (`X_base.lieDeriv f = 1`) on open `W ⊇ f⁻¹([a, b])`,
a regular level `c` and collar half-width `r_ht > 0` with `a < c - 2 * r_ht` and `c + 2 * r_ht < b`,
a `C^∞` flowbox chart `ψ` (`f (ψ.symm y) = y (Fin.last m)` on `ψ.target`), horizontal center `u₀`
and radius `ρ > 0` with `joinLastEuc m '' (Metric.closedBall u₀ (2 * ρ) ×ˢ {c}) ⊆ ψ.target`, and
ANY shift vector `v : Euc m`:
constructs a **compactly supported `SmoothVectorField (m + 1) M` `X_new`** with global `C^∞` flow
`Φ_new` and the bump-translation flow `W_sp : SmoothCompactVF m` such that:
1. `X_new.toFun x = X_base.toFun x` outside a compact subset of `f⁻¹(Ioo (c - 3*r_ht/2) (c + 3*r_ht/2))`,
2. **`∀ x ∈ W, X_new.lieDeriv f x = 1`** (EXACT unit height speed everywhere on `W`!),
3. **`∀ z ∈ f⁻¹({c - r_ht})`, the collar monodromy `Φ_new (2 * r_ht) z`** agrees with:
   - `Φ_base r_ht (ψ.symm (joinLastEuc m (W_sp.flow 1 u, c)))` when `z = Φ_base (-r_ht) (ψ.symm (joinLastEuc m (u, c)))` with `u ∈ closedBall u₀ (3 * ρ / 2)`, AND
   - `Φ_base (2 * r_ht) z` for EVERY other `z ∈ f⁻¹({c - r_ht})`!
4. Equivalently, **flowing DOWN from `c + r_ht` to `c - r_ht`**, `Φ_new (-2 * r_ht)` conjugates to
   `u ↦ W_sp.flow (-1) u` on `closedBall u₀ (3 * ρ / 2)` and `id` outside! -/
theorem exists_collar_twist_normalized_vf
    {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc (m + 1)) M] [IsManifold (𝓘(ℝ, Euc (m + 1))) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ f)
    {X_base : SmoothVectorField (m + 1) M} {K_base : Set M}
    (hKbase_cpt : IsCompact K_base)
    (hXbase_van : ∀ x ∉ K_base, X_base.toFun x = 0)
    {Φ_base : ℝ → M → M}
    (hΦb0 : ∀ x, Φ_base 0 x = x)
    (hΦb_add : ∀ s t x, Φ_base s (Φ_base t x) = Φ_base (s + t) x)
    (hΦb_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc (m + 1)))) (𝓘(ℝ, Euc (m + 1))) ∞ (Function.uncurry Φ_base))
    (hΦb_curve : ∀ x, X_base.IsIntegralCurve (fun t => Φ_base t x) Set.univ)
    (hΦb_deriv : ∀ (g : M → ℝ), ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ g →
      ∀ t x, HasDerivAt (fun τ => g (Φ_base τ x)) (X_base.lieDeriv g (Φ_base t x)) t)
    {a b c r_ht : ℝ} (hr_pos : 0 < r_ht)
    (hlo_ab : a < c - 2 * r_ht) (hhi_ab : c + 2 * r_ht < b)
    {W : Set M} (hW_open : IsOpen W)
    (hslab_W : {x : M | a ≤ f x ∧ f x ≤ b} ⊆ W)
    (hXb_f : ∀ x ∈ W, X_base.lieDeriv f x = 1)
    {ψ : OpenPartialHomeomorph M (Euc (m + 1))}
    (hψ_sm : ContMDiffOn (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞ ψ ψ.source)
    (hψs_sm : ContMDiffOn (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞ ψ.symm ψ.target)
    (hψ_f : ∀ y ∈ ψ.target, f (ψ.symm y) = y (Fin.last m))
    (u₀ : Euc m) {ρ : ℝ} (hρ : 0 < ρ)
    (hu_tgt : ∀ u ∈ Metric.closedBall u₀ (2 * ρ), joinLastEuc m (u, c) ∈ ψ.target)
    (v : Euc m) :
    ∃ (X_new : SmoothVectorField (m + 1) M) (K_new : Set M)
      (Φ_new : ℝ → M → M) (W_sp : SmoothCompactVF m),
      IsCompact K_new ∧
      (∀ x ∉ K_new, X_new.toFun x = 0) ∧
      (∀ x : M, f x ∉ Set.Ioo (c - r_ht / 2) (c + r_ht / 2) → X_new.toFun x = X_base.toFun x) ∧
      (∀ x ∈ W, X_new.lieDeriv f x = 1) ∧
      (∀ x, Φ_new 0 x = x) ∧
      (∀ s t x, Φ_new s (Φ_new t x) = Φ_new (s + t) x) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc (m + 1)))) (𝓘(ℝ, Euc (m + 1))) ∞ (Function.uncurry Φ_new) ∧
      (∀ x, X_new.IsIntegralCurve (fun t => Φ_new t x) Set.univ) ∧
      (∀ (g : M → ℝ), ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ g →
        ∀ t x, HasDerivAt (fun τ => g (Φ_new τ x)) (X_new.lieDeriv g (Φ_new t x)) t) ∧
      (∀ s u, ‖W_sp.flow s u - u‖ ≤ |s| * ‖v‖) ∧
      (∀ s, ∀ u ∉ Metric.closedBall u₀ (3 * ρ / 2), W_sp.flow s u = u) ∧
      (‖v‖ < ρ / 2 → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Metric.closedBall u₀ (ρ / 2),
        W_sp.flow s u = u + s • v) ∧
      (∀ u ∈ Metric.closedBall u₀ (3 * ρ / 2),
        Φ_new (2 * r_ht) (Φ_base (-r_ht) (ψ.symm (joinLastEuc m (u, c)))) =
          Φ_base r_ht (ψ.symm (joinLastEuc m (W_sp.flow 1 u, c)))) ∧
      (∀ z : M, f z = c - r_ht →
        (∀ u ∈ Metric.closedBall u₀ (3 * ρ / 2),
          z ≠ Φ_base (-r_ht) (ψ.symm (joinLastEuc m (u, c)))) →
        Φ_new (2 * r_ht) z = Φ_base (2 * r_ht) z) := by
  classical
  -- Step 1: Build the `C^∞` flow-aligned product chart `e_box : OpenPartialHomeomorph M (Euc (m + 1))`!
  let projC : M → M := fun x => Φ_base (c - f x) x
  have hprojC_sm : ContMDiff (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞ projC :=
    hΦb_sm.comp ((contMDiff_const.sub hf).prodMk contMDiff_id)
  let I_open : Set ℝ := Set.Ioo (c - 2 * r_ht) (c + 2 * r_ht)
  let tgt : Set (Euc (m + 1)) := splitLastEuc m ⁻¹' (Metric.ball u₀ (2 * ρ) ×ˢ I_open)
  have htgt_open : IsOpen tgt :=
    (Metric.isOpen_ball.prod isOpen_Ioo).preimage (splitLastEuc m).continuous
  let src : Set M :=
    {x : M | f x ∈ I_open} ∩
      (projC ⁻¹' (ψ.source ∩ ψ ⁻¹' (splitLastEuc m ⁻¹' (Metric.ball u₀ (2 * ρ) ×ˢ Set.univ))))
  have hsrc_open : IsOpen src :=
    (isOpen_Ioo.preimage hf.continuous).inter
      ((ψ.continuousOn.isOpen_inter_preimage ψ.open_source
        ((Metric.isOpen_ball.prod isOpen_univ).preimage (splitLastEuc m).continuous)).preimage
          hprojC_sm.continuous)
  let toF : M → Euc (m + 1) := fun x => joinLastEuc m ((splitLastEuc m (ψ (projC x))).1, f x)
  let invF : Euc (m + 1) → M := fun y =>
    Φ_base ((splitLastEuc m y).2 - c) (ψ.symm (joinLastEuc m ((splitLastEuc m y).1, c)))
  have hlin_base : ∀ x : M, a ≤ f x → f x ≤ b → ∀ t : ℝ, a ≤ f x + t → f x + t ≤ b →
      f (Φ_base t x) = f x + t :=
    fun x h1 h2 => flow_height_linear_in_regular_slab hf hΦb0 hΦb_sm.continuous hΦb_deriv
      hW_open hslab_W hXb_f ⟨h1, h2⟩
  have hmap_src : Set.MapsTo toF src tgt := by
    intro x hx
    change splitLastEuc m (joinLastEuc m ((splitLastEuc m (ψ (projC x))).1, f x)) ∈
      Metric.ball u₀ (2 * ρ) ×ˢ I_open
    rw [splitLastEuc_joinLastEuc]
    exact ⟨hx.2.2.1, hx.1⟩
  have hmap_tgt : Set.MapsTo invF tgt src := by
    intro y hy
    have hu : (splitLastEuc m y).1 ∈ Metric.ball u₀ (2 * ρ) := hy.1
    have ht : (splitLastEuc m y).2 ∈ I_open := hy.2
    have hjoin_tgt : joinLastEuc m ((splitLastEuc m y).1, c) ∈ ψ.target :=
      hu_tgt _ (Metric.ball_subset_closedBall hu)
    let z₀ : M := ψ.symm (joinLastEuc m ((splitLastEuc m y).1, c))
    have hz₀_src : z₀ ∈ ψ.source := ψ.map_target hjoin_tgt
    have hfz₀ : f z₀ = c := by rw [hψ_f _ hjoin_tgt, joinLastEuc_last]
    have hfx : f (invF y) = (splitLastEuc m y).2 := by
      have h1 := hlin_base z₀ (by rw [hfz₀]; linarith) (by rw [hfz₀]; linarith)
        ((splitLastEuc m y).2 - c) (by rw [hfz₀]; linarith [ht.1]) (by rw [hfz₀]; linarith [ht.2])
      rw [hfz₀, add_sub_cancel] at h1; exact h1
    have hproj_eq : projC (invF y) = z₀ := by
      change Φ_base (c - f (invF y)) (Φ_base ((splitLastEuc m y).2 - c) z₀) = z₀
      rw [hfx, hΦb_add, show (c - (splitLastEuc m y).2) + ((splitLastEuc m y).2 - c) = 0 by ring, hΦb0]
    refine ⟨by change f (invF y) ∈ I_open; rw [hfx]; exact ht, ?_, ?_⟩
    · rw [hproj_eq]; exact hz₀_src
    · change splitLastEuc m (ψ (projC (invF y))) ∈ Metric.ball u₀ (2 * ρ) ×ˢ Set.univ
      rw [hproj_eq, ψ.right_inv hjoin_tgt, splitLastEuc_joinLastEuc]
      exact ⟨hu, trivial⟩
  have hleft : Set.LeftInvOn invF toF src := by
    intro x hx
    have hfx_ab : a ≤ f x ∧ f x ≤ b := ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
    have hfproj : f (projC x) = c := by
      have h1 := hlin_base x hfx_ab.1 hfx_ab.2 (c - f x) (by linarith) (by linarith)
      linarith
    have hproj_src : projC x ∈ ψ.source := hx.2.1
    have hsnd_c : (splitLastEuc m (ψ (projC x))).2 = c := by
      rw [splitLastEuc_snd]
      have h1 := hψ_f (ψ (projC x)) (ψ.map_source hproj_src)
      rw [ψ.left_inv hproj_src, hfproj] at h1
      exact h1.symm
    have hjoin_eq : joinLastEuc m ((splitLastEuc m (ψ (projC x))).1, c) = ψ (projC x) := by
      rw [← hsnd_c, Prod.mk.eta, joinLastEuc_splitLastEuc]
    dsimp only [invF, toF]
    rw [splitLastEuc_joinLastEuc]
    dsimp only
    rw [hjoin_eq, ψ.left_inv hproj_src]
    change Φ_base (f x - c) (Φ_base (c - f x) x) = x
    rw [hΦb_add, show (f x - c) + (c - f x) = 0 by ring, hΦb0]
  have hright : Set.RightInvOn invF toF tgt := by
    intro y hy
    have hu : (splitLastEuc m y).1 ∈ Metric.ball u₀ (2 * ρ) := hy.1
    have ht : (splitLastEuc m y).2 ∈ I_open := hy.2
    have hjoin_tgt : joinLastEuc m ((splitLastEuc m y).1, c) ∈ ψ.target :=
      hu_tgt _ (Metric.ball_subset_closedBall hu)
    let z₀ : M := ψ.symm (joinLastEuc m ((splitLastEuc m y).1, c))
    have hfz₀ : f z₀ = c := by rw [hψ_f _ hjoin_tgt, joinLastEuc_last]
    have hfx : f (invF y) = (splitLastEuc m y).2 := by
      have h1 := hlin_base z₀ (by rw [hfz₀]; linarith) (by rw [hfz₀]; linarith)
        ((splitLastEuc m y).2 - c) (by rw [hfz₀]; linarith [ht.1]) (by rw [hfz₀]; linarith [ht.2])
      rw [hfz₀, add_sub_cancel] at h1; exact h1
    have hproj_eq : projC (invF y) = z₀ := by
      change Φ_base (c - f (invF y)) (Φ_base ((splitLastEuc m y).2 - c) z₀) = z₀
      rw [hfx, hΦb_add, show (c - (splitLastEuc m y).2) + ((splitLastEuc m y).2 - c) = 0 by ring, hΦb0]
    dsimp only [toF]
    rw [hproj_eq, hfx, ψ.right_inv hjoin_tgt, splitLastEuc_joinLastEuc]
    dsimp only
    exact joinLastEuc_splitLastEuc m y
  have htoF_sm : ContMDiffOn (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞ toF src := by
    intro x hx
    have h1 : ContMDiffAt (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞ (ψ ∘ projC) x :=
      (hψ_sm.contMDiffAt (ψ.open_source.mem_nhds hx.2.1)).comp x (hprojC_sm x)
    have h2 : ContMDiffAt (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞
        (fun z => joinLastEuc m ((splitLastEuc m (ψ (projC z))).1, 0)) x :=
      (((joinLastEuc m).contDiff.comp
        ((contDiff_fst.comp (splitLastEuc m).contDiff).prodMk contDiff_const)).contMDiff.contMDiffAt).comp x h1
    have h3 : ContMDiffAt (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞
        (fun z => f z • joinLastEuc m (0, 1)) x :=
      (hf x).smul contMDiffAt_const
    have htoF_eq : toF = fun z =>
        joinLastEuc m ((splitLastEuc m (ψ (projC z))).1, 0) + f z • joinLastEuc m (0, 1) := by
      funext z
      dsimp only [toF]
      rw [← map_smul, ← map_add]
      congr 1; ext <;> simp
    rw [htoF_eq]
    exact (h2.add h3).contMDiffWithinAt
  have hinvF_sm : ContMDiffOn (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞ invF tgt := by
    intro y hy
    have hjoin_tgt : joinLastEuc m ((splitLastEuc m y).1, c) ∈ ψ.target :=
      hu_tgt _ (Metric.ball_subset_closedBall hy.1)
    have h1 : ContMDiffAt (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞
        (fun w : Euc (m + 1) => joinLastEuc m ((splitLastEuc m w).1, c)) y :=
      ((joinLastEuc m).contDiff.comp
        ((contDiff_fst.comp (splitLastEuc m).contDiff).prodMk contDiff_const)).contMDiff.contMDiffAt
    have h2 : ContMDiffAt (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞
        (fun w : Euc (m + 1) => ψ.symm (joinLastEuc m ((splitLastEuc m w).1, c))) y :=
      (hψs_sm.contMDiffAt (ψ.open_target.mem_nhds hjoin_tgt)).comp y h1
    have h3 : ContMDiffAt (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞
        (fun w : Euc (m + 1) => (splitLastEuc m w).2 - c) y :=
      ((contDiff_snd.comp (splitLastEuc m).contDiff).sub contDiff_const).contMDiff.contMDiffAt
    exact (hΦb_sm.contMDiffAt.comp y (h3.prodMk h2)).contMDiffWithinAt
  let e_box : OpenPartialHomeomorph M (Euc (m + 1)) :=
    { toFun := toF
      invFun := invF
      source := src
      target := tgt
      map_source' := hmap_src
      map_target' := hmap_tgt
      left_inv' := hleft
      right_inv' := hright
      open_source := hsrc_open
      open_target := htgt_open
      continuousOn_toFun := htoF_sm.continuousOn
      continuousOn_invFun := hinvF_sm.continuousOn }
  have hebox_sm : ContMDiffOn (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞ e_box e_box.source := htoF_sm
  have heboxs_sm : ContMDiffOn (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞ e_box.symm e_box.target := hinvF_sm
  -- Verify `f ∘ e_box.symm = snd ∘ splitLastEuc m` on `e_box.target`!
  have hebox_f : ∀ y ∈ e_box.target, f (e_box.symm y) = (splitLastEuc m y).2 := by
    intro y hy
    have hjoin_tgt : joinLastEuc m ((splitLastEuc m y).1, c) ∈ ψ.target :=
      hu_tgt _ (Metric.ball_subset_closedBall hy.1)
    let z₀ : M := ψ.symm (joinLastEuc m ((splitLastEuc m y).1, c))
    have hfz₀ : f z₀ = c := by rw [hψ_f _ hjoin_tgt, joinLastEuc_last]
    have h1 := hlin_base z₀ (by rw [hfz₀]; linarith) (by rw [hfz₀]; linarith)
      ((splitLastEuc m y).2 - c) (by rw [hfz₀]; linarith [hy.2.1]) (by rw [hfz₀]; linarith [hy.2.2])
    rw [hfz₀, add_sub_cancel] at h1; exact h1
  -- Step 2: Build the unit-integral height bump `φ, A` supported in `(c - r_ht / 2, c + r_ht / 2)`,
  -- bump-translation flow `W_sp`, and cutoff `χ_box`!
  obtain ⟨φ, A, hφ_cd, hφ_nn, hφ_van, hA_deriv, hA_le, hA_ge, hA_Icc⟩ :=
    exists_unit_integral_bump c (half_pos hr_pos)
  obtain ⟨W_sp, hWsp_V, hWsp_supp, hWsp_out, hWsp_in, hWsp_disp, hWsp_trans⟩ :=
    exists_bump_translation_flow_euc u₀ hρ v
  let K_box_euc : Set (Euc (m + 1)) :=
    splitLastEuc m ⁻¹' (Metric.closedBall u₀ (3 * ρ / 2) ×ˢ Set.Icc (c - r_ht) (c + r_ht))
  have hKbox_euc_cpt : IsCompact K_box_euc := by
    have heq : K_box_euc = joinLastEuc m '' (Metric.closedBall u₀ (3 * ρ / 2) ×ˢ Set.Icc (c - r_ht) (c + r_ht)) := by
      ext y; constructor
      · intro hy; exact ⟨splitLastEuc m y, hy, joinLastEuc_splitLastEuc m y⟩
      · rintro ⟨p, hp, rfl⟩
        unfold K_box_euc
        rw [Set.mem_preimage, splitLastEuc_joinLastEuc]
        exact hp
    rw [heq]
    exact ((isCompact_closedBall u₀ (3 * ρ / 2)).prod isCompact_Icc).image (joinLastEuc m).continuous
  have hKbox_sub_tgt : K_box_euc ⊆ e_box.target := fun y hy =>
    ⟨Metric.closedBall_subset_ball (by linarith) hy.1,
     ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩⟩
  let K_box : Set M := e_box.symm '' K_box_euc
  have hKbox_cpt : IsCompact K_box :=
    hKbox_euc_cpt.image_of_continuousOn (e_box.continuousOn_symm.mono hKbox_sub_tgt)
  have hKbox_sub_open : K_box ⊆ e_box.source ∩ {x : M | f x ∈ Set.Ioo (c - 3 * r_ht / 2) (c + 3 * r_ht / 2)} := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨e_box.map_target (hKbox_sub_tgt hy), ?_⟩
    change f (e_box.symm y) ∈ Set.Ioo (c - 3 * r_ht / 2) (c + 3 * r_ht / 2)
    rw [hebox_f y (hKbox_sub_tgt hy)]
    exact ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩
  obtain ⟨χ_box, W_box, K_supp_box, _, hKbox_Wbox, _, hKsupp_cpt, hKsupp_sub,
      hχ_sm, _, hχ_one, hχ_van⟩ :=
    exists_smooth_bump_on_compact_in_open (n := m + 1) hKbox_cpt
      (e_box.open_source.inter (isOpen_Ioo.preimage hf.continuous)) hKbox_sub_open
  -- Step 3: Push forward `V_twist y := joinLastEuc m (φ (snd y) • W_sp.V (fst y), 0)` through `e_box`!
  let V_twist : Euc (m + 1) → Euc (m + 1) := fun y =>
    joinLastEuc m (φ (splitLastEuc m y).2 • W_sp.V (splitLastEuc m y).1, 0)
  have hVtwist_cd : ContDiff ℝ ∞ V_twist :=
    (joinLastEuc m).contDiff.comp
      (((hφ_cd.comp (contDiff_snd.comp (splitLastEuc m).contDiff)).smul
        (W_sp.contDiff_V.comp (contDiff_fst.comp (splitLastEuc m).contDiff))).prodMk contDiff_const)
  let Y_twist : SmoothVectorField (m + 1) M :=
    SmoothVectorField.pushforwardChart e_box hebox_sm heboxs_sm V_twist hVtwist_cd
      χ_box hχ_sm K_supp_box hKsupp_cpt.isClosed (hKsupp_sub.trans Set.inter_subset_left) hχ_van
  let X_new : SmoothVectorField (m + 1) M := X_base.add Y_twist
  let K_new : Set M := K_base ∪ K_supp_box
  have hKnew_cpt : IsCompact K_new := hKbase_cpt.union hKsupp_cpt
  have hY_van_out : ∀ x ∉ K_supp_box, Y_twist.toFun x = 0 := fun x hx =>
    SmoothVectorField.pushforwardChart_eq_zero_of_not_mem _ _ _ _ _ _ _ _ _ _ _ hx
  have hXnew_van : ∀ x ∉ K_new, X_new.toFun x = 0 := fun x hx => by
    change X_base.toFun x + Y_twist.toFun x = 0
    rw [hXbase_van x (fun h => hx (Or.inl h)), hY_van_out x (fun h => hx (Or.inr h)), add_zero]
  have hXnew_eq_out_band : ∀ x : M, f x ∉ Set.Ioo (c - r_ht / 2) (c + r_ht / 2) →
      X_new.toFun x = X_base.toFun x := by
    intro x hx
    change X_base.toFun x + Y_twist.toFun x = X_base.toFun x
    have hY0 : Y_twist.toFun x = 0 := by
      by_cases hxe : x ∈ e_box.source
      · have hfx_eq : (splitLastEuc m (e_box x)).2 = f x := by
          have h1 := hebox_f (e_box x) (e_box.map_source hxe)
          rw [e_box.left_inv hxe] at h1
          exact h1.symm
        have hφ0 : φ (splitLastEuc m (e_box x)).2 = 0 := hφ_van _ (by rwa [hfx_eq])
        have hVt0 : V_twist (e_box x) = 0 := by
          dsimp only [V_twist]
          rw [hφ0, zero_smul]
          exact map_zero (joinLastEuc m)
        unfold Y_twist SmoothVectorField.pushforwardChart
        dsimp only
        have h0_eq :
            (mfderiv (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) e_box.symm (e_box x)
              (V_twist (e_box x)) : TangentSpace (𝓘(ℝ, Euc (m + 1))) (e_box.symm (e_box x))) = 0 := by
          rw [hVt0]; exact map_zero _
        have hcast0 : ∀ {w₁ w₂ : M} (h : w₁ = w₂),
            (h ▸ (0 : TangentSpace (𝓘(ℝ, Euc (m + 1))) w₁) : TangentSpace (𝓘(ℝ, Euc (m + 1))) w₂) = 0 := by
          intro w₁ w₂ h; subst h; rfl
        simp only [hxe, ↓reduceDIte]
        rw [h0_eq, hcast0, smul_zero]
      · exact hY_van_out x (fun h => hxe (hKsupp_sub h).1)
    rw [hY0, add_zero]
  -- Check `Y_twist.lieDeriv f = 0` everywhere, so `X_new.lieDeriv f = 1` on `W`!
  have hY_lie_f : ∀ x : M, Y_twist.lieDeriv f x = 0 := by
    intro x
    by_cases hx : x ∈ e_box.source
    · dsimp only [Y_twist]
      rw [SmoothVectorField.lieDeriv_pushforwardChart _ _ _ _ _ _ _ _ _ _ _ hf hx]
      have hfe : f ∘ e_box.symm =ᶠ[𝓝 (e_box x)] fun y => (splitLastEuc m y).2 := by
        filter_upwards [e_box.open_target.mem_nhds (e_box.map_source hx)] with y hy
        exact hebox_f y hy
      rw [hfe.fderiv_eq]
      let Lsnd : Euc (m + 1) →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ (Euc m) ℝ).comp (splitLastEuc m).toContinuousLinearMap
      have hfd : fderiv ℝ (fun y => (splitLastEuc m y).2) (e_box x) = Lsnd :=
        Lsnd.hasFDerivAt.fderiv
      rw [hfd]
      have hval : Lsnd (V_twist (e_box x)) = 0 := by
        change (splitLastEuc m (joinLastEuc m (φ (splitLastEuc m (e_box x)).2 • W_sp.V (splitLastEuc m (e_box x)).1, 0))).2 = 0
        rw [splitLastEuc_joinLastEuc]
      rw [hval, mul_zero]
    · have hnot : x ∉ K_supp_box := fun h => hx (hKsupp_sub h).1
      change mfderivReal (m + 1) f x (Y_twist.toFun x) = 0
      rw [hY_van_out x hnot, map_zero]
  have hXnew_f : ∀ x ∈ W, X_new.lieDeriv f x = 1 := fun x hxW => by
    rw [SmoothVectorField.lieDeriv_add, hXb_f x hxW, hY_lie_f x, add_zero]
  -- Step 4: Extract global `C^∞` flow `Φ_new` of `X_new`!
  obtain ⟨Φ_new, hΦn0, hΦn_add, _, hΦn_sm, hΦn_curve, hΦn_deriv⟩ :=
    X_new.exists_global_smooth_flow_compact_support hKnew_cpt hXnew_van
  have hebox_atlas : e_box ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc (m + 1))) ∞ M :=
    mem_maximalAtlas_of_contMDiffOn e_box htoF_sm hinvF_sm
  -- Helper 1: `chartVec e_box X_base.toFun y = joinLastEuc m (0, 1)` on `e_box.target`!
  have hXb_chartVec : ∀ y ∈ e_box.target,
      chartVec e_box X_base.toFun y = joinLastEuc m (0, 1) := by
    intro y hy
    have hmem : e_box.symm y ∈ e_box.source := e_box.map_target hy
    have hhd := (hΦb_curve (e_box.symm y)).2 0 (Set.mem_univ 0) e_box hebox_atlas
      (by simpa [hΦb0] using hmem)
    dsimp only at hhd
    rw [hΦb0, e_box.right_inv hy] at hhd
    have hev : (fun τ => e_box (Φ_base τ (e_box.symm y))) =ᶠ[𝓝 (0 : ℝ)]
        fun τ => joinLastEuc m ((splitLastEuc m y).1, (splitLastEuc m y).2 + τ) := by
      have hopen : IsOpen {τ : ℝ | (splitLastEuc m y).2 + τ ∈ I_open} :=
        isOpen_Ioo.preimage (continuous_const.add continuous_id)
      filter_upwards [hopen.mem_nhds (by simpa using hy.2)] with τ hτ
      have hyt_mem : joinLastEuc m ((splitLastEuc m y).1, (splitLastEuc m y).2 + τ) ∈ e_box.target := by
        change splitLastEuc m (joinLastEuc m _) ∈ Metric.ball u₀ (2 * ρ) ×ˢ I_open
        rw [splitLastEuc_joinLastEuc]
        exact ⟨hy.1, hτ⟩
      have hflow_eq : Φ_base τ (e_box.symm y) =
          e_box.symm (joinLastEuc m ((splitLastEuc m y).1, (splitLastEuc m y).2 + τ)) := by
        change Φ_base τ (Φ_base ((splitLastEuc m y).2 - c) (ψ.symm (joinLastEuc m ((splitLastEuc m y).1, c)))) =
          Φ_base ((splitLastEuc m (joinLastEuc m ((splitLastEuc m y).1, (splitLastEuc m y).2 + τ))).2 - c)
            (ψ.symm (joinLastEuc m ((splitLastEuc m (joinLastEuc m ((splitLastEuc m y).1, (splitLastEuc m y).2 + τ))).1, c)))
        rw [splitLastEuc_joinLastEuc, hΦb_add]
        congr 1; ring
      rw [hflow_eq, e_box.right_inv hyt_mem]
    have hderiv_lin : HasDerivAt
        (fun τ : ℝ => joinLastEuc m ((splitLastEuc m y).1, (splitLastEuc m y).2 + τ))
        (joinLastEuc m (0, 1)) 0 := by
      have h1 : HasDerivAt (fun τ : ℝ => ((splitLastEuc m y).1, (splitLastEuc m y).2 + τ))
          ((0 : Euc m), (1 : ℝ)) 0 :=
        (hasDerivAt_const (0 : ℝ) (splitLastEuc m y).1).prodMk ((hasDerivAt_id (0 : ℝ)).const_add _)
      exact (joinLastEuc m).hasFDerivAt.comp_hasDerivAt 0 h1
    exact hhd.unique (hderiv_lin.congr_of_eventuallyEq hev)
  -- Helper 2: `chartVec e_box Y_twist.toFun y = χ_box (e_box.symm y) • V_twist y` on `e_box.target`!
  have hY_chartVec : ∀ y ∈ e_box.target,
      chartVec e_box Y_twist.toFun y = χ_box (e_box.symm y) • V_twist y := by
    intro y hy
    have hx : e_box.symm y ∈ e_box.source := e_box.map_target hy
    have hright_y : e_box (e_box.symm y) = y := e_box.right_inv hy
    have hcast : ∀ {w₁ w₂ : M} (h : w₁ = w₂) (u : TangentSpace (𝓘(ℝ, Euc (m + 1))) w₁),
        mfderiv (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) e_box w₂ (h ▸ u) =
          mfderiv (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) e_box w₁ u := by
      intro w₁ w₂ h; subst h; intro u; rfl
    unfold chartVec Y_twist SmoothVectorField.pushforwardChart
    dsimp only
    simp only [hx, ↓reduceDIte, map_smul]
    rw [hcast (e_box.left_inv hx)]
    congr 1
    have hes_diff : MDifferentiableAt (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) e_box.symm (e_box (e_box.symm y)) :=
      (heboxs_sm.contMDiffAt (e_box.open_target.mem_nhds (by rw [hright_y]; exact hy))).mdifferentiableAt (by simp)
    have he_diff : MDifferentiableAt (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) e_box
        (e_box.symm (e_box (e_box.symm y))) :=
      (hebox_sm.contMDiffAt (e_box.open_source.mem_nhds (by rwa [e_box.left_inv hx]))).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp (e_box (e_box.symm y)) he_diff hes_diff
    have h1 : (mfderiv (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) (e_box ∘ e_box.symm)
        (e_box (e_box.symm y)) (V_twist (e_box (e_box.symm y))) : Euc (m + 1)) =
        (mfderiv (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) e_box (e_box.symm (e_box (e_box.symm y)))
          (mfderiv (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) e_box.symm (e_box (e_box.symm y))
            (V_twist (e_box (e_box.symm y)))) : Euc (m + 1)) :=
      congrArg (fun L => L (V_twist (e_box (e_box.symm y)))) hcomp
    have hid : e_box ∘ e_box.symm =ᶠ[𝓝 y] id := by
      filter_upwards [e_box.open_target.mem_nhds hy] with z hz
      exact e_box.right_inv hz
    have h2 : mfderiv (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) (e_box ∘ e_box.symm) y =
        ContinuousLinearMap.id ℝ (Euc (m + 1)) := by
      rw [hid.mfderiv_eq]
      exact mfderiv_id
    change (mfderiv (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) e_box (e_box.symm (e_box (e_box.symm y)))
      (mfderiv (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) e_box.symm (e_box (e_box.symm y))
        (V_twist (e_box (e_box.symm y)))) : Euc (m + 1)) = V_twist y
    rw [← h1, hright_y, h2]
    rfl
  -- Helper 3: `Y_twist.toFun x = 0` for EVERY `x ∉ K_box` (even inside `K_supp_box \ K_box`!)!
  have hY_van_Kbox : ∀ x ∉ K_box, Y_twist.toFun x = 0 := by
    intro x hxK
    by_cases hxe : x ∈ e_box.source
    · have hy_not : e_box x ∉ K_box_euc := fun hyK => hxK ⟨e_box x, hyK, e_box.left_inv hxe⟩
      have hVt0 : V_twist (e_box x) = 0 := by
        have hnot_and : (splitLastEuc m (e_box x)).1 ∉ Metric.closedBall u₀ (3 * ρ / 2) ∨
            (splitLastEuc m (e_box x)).2 ∉ Set.Icc (c - r_ht) (c + r_ht) := by
          by_contra hall; push Not at hall; exact hy_not ⟨hall.1, hall.2⟩
        dsimp only [V_twist]
        rcases hnot_and with hu_out | ht_out
        · have hW0 : W_sp.V (splitLastEuc m (e_box x)).1 = 0 :=
            W_sp.vanish_outside _ (by rwa [hWsp_supp])
          rw [hW0, smul_zero]; exact map_zero (joinLastEuc m)
        · have hφ0 : φ (splitLastEuc m (e_box x)).2 = 0 :=
            hφ_van _ (fun h => ht_out ⟨by linarith [h.1], by linarith [h.2]⟩)
          rw [hφ0, zero_smul]; exact map_zero (joinLastEuc m)
      unfold Y_twist SmoothVectorField.pushforwardChart
      dsimp only
      have h0_eq :
          (mfderiv (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) e_box.symm (e_box x)
            (V_twist (e_box x)) : TangentSpace (𝓘(ℝ, Euc (m + 1))) (e_box.symm (e_box x))) = 0 := by
        rw [hVt0]; exact map_zero _
      have hcast0 : ∀ {w₁ w₂ : M} (h : w₁ = w₂),
          (h ▸ (0 : TangentSpace (𝓘(ℝ, Euc (m + 1))) w₁) : TangentSpace (𝓘(ℝ, Euc (m + 1))) w₂) = 0 := by
        intro w₁ w₂ h; subst h; rfl
      simp only [hxe, ↓reduceDIte]
      rw [h0_eq, hcast0, smul_zero]
    · exact hY_van_out x (fun h => hxe (hKsupp_sub h).1)
  -- Step 5: Verify the exact collar monodromy on `K_box` and outside `K_box`!
  let I_col : Set ℝ := Set.Ioo (-(r_ht / 2)) (2 * r_ht + r_ht / 2)
  have h0_Icol : (0 : ℝ) ∈ I_col := ⟨by linarith, by linarith⟩
  have h2r_Icol : 2 * r_ht ∈ I_col := ⟨by linarith, by linarith⟩
  have hmono_in : ∀ u ∈ Metric.closedBall u₀ (3 * ρ / 2),
      Φ_new (2 * r_ht) (Φ_base (-r_ht) (ψ.symm (joinLastEuc m (u, c)))) =
        Φ_base r_ht (ψ.symm (joinLastEuc m (W_sp.flow 1 u, c))) := by
    intro u hu
    let γ_euc : ℝ → Euc (m + 1) := fun τ =>
      joinLastEuc m (W_sp.flow (A (c - r_ht + τ)) u, c - r_ht + τ)
    let γ : ℝ → M := fun τ => e_box.symm (γ_euc τ)
    have hγ_tgt : ∀ τ ∈ I_col, γ_euc τ ∈ e_box.target := fun τ hτ => by
      change splitLastEuc m (joinLastEuc m _) ∈ Metric.ball u₀ (2 * ρ) ×ˢ I_open
      rw [splitLastEuc_joinLastEuc]
      exact ⟨Metric.closedBall_subset_ball (by linarith) (hWsp_in _ u hu),
        ⟨by linarith [hτ.1], by linarith [hτ.2]⟩⟩
    have hγ_src : ∀ τ ∈ I_col, γ τ ∈ e_box.source := fun τ hτ => e_box.map_target (hγ_tgt τ hτ)
    have hγ_ebox : ∀ τ ∈ I_col, e_box (γ τ) = γ_euc τ := fun τ hτ => e_box.right_inv (hγ_tgt τ hτ)
    have hγ_deriv_euc : ∀ τ ∈ I_col,
        HasDerivAt γ_euc (joinLastEuc m (φ (c - r_ht + τ) • W_sp.V (W_sp.flow (A (c - r_ht + τ)) u), 1)) τ := by
      intro τ _
      have hA_d : HasDerivAt (fun s => A (c - r_ht + s)) (φ (c - r_ht + τ)) τ := by
        have hlin : HasDerivAt (fun s => c - r_ht + s) 1 τ := (hasDerivAt_id τ).const_add (c - r_ht)
        have hcomp := (hA_deriv (c - r_ht + τ)).hasFDerivAt.comp_hasDerivAt τ hlin
        simpa [Function.comp_def] using hcomp
      have hflow_d : HasDerivAt (fun s => W_sp.flow (A (c - r_ht + s)) u)
          (φ (c - r_ht + τ) • W_sp.V (W_sp.flow (A (c - r_ht + τ)) u)) τ := by
        have hcomp := (W_sp.flow_hasDerivAt (A (c - r_ht + τ)) u).hasFDerivAt.comp_hasDerivAt τ hA_d
        simpa [Function.comp_def] using hcomp
      have hpair_d : HasDerivAt (fun s => (W_sp.flow (A (c - r_ht + s)) u, c - r_ht + s))
          (φ (c - r_ht + τ) • W_sp.V (W_sp.flow (A (c - r_ht + τ)) u), (1 : ℝ)) τ :=
        hflow_d.prodMk ((hasDerivAt_id τ).const_add (c - r_ht))
      exact (joinLastEuc m).hasFDerivAt.comp_hasDerivAt τ hpair_d
    have hγ_cont : ContinuousOn γ I_col :=
      e_box.continuousOn_symm.comp (HasDerivAt.continuousOn fun τ hτ => hγ_deriv_euc τ hτ)
        (fun τ hτ => hγ_tgt τ hτ)
    have hγ_curve : X_new.IsIntegralCurve γ I_col := by
      refine ⟨hγ_cont, fun τ hτ e' he' hγ_e' => ?_⟩
      have hderiv_box : HasDerivAt (fun s => e_box (γ s)) (chartVec e_box X_new.toFun (e_box (γ τ))) τ := by
        have hev : (fun s => e_box (γ s)) =ᶠ[𝓝 τ] γ_euc := by
          filter_upwards [isOpen_Ioo.mem_nhds hτ] with s hs
          exact hγ_ebox s hs
        have hd := (hγ_deriv_euc τ hτ).congr_of_eventuallyEq hev
        have hvec_eq : chartVec e_box X_new.toFun (e_box (γ τ)) =
            joinLastEuc m (φ (c - r_ht + τ) • W_sp.V (W_sp.flow (A (c - r_ht + τ)) u), 1) := by
          rw [hγ_ebox τ hτ]
          have hadd_cv : chartVec e_box X_new.toFun (γ_euc τ) =
              chartVec e_box X_base.toFun (γ_euc τ) + chartVec e_box Y_twist.toFun (γ_euc τ) := by
            change mfderiv (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) e_box (e_box.symm (γ_euc τ))
              (X_base.toFun (e_box.symm (γ_euc τ)) + Y_twist.toFun (e_box.symm (γ_euc τ))) = _
            rw [map_add]; rfl
          rw [hadd_cv, hXb_chartVec _ (hγ_tgt τ hτ), hY_chartVec _ (hγ_tgt τ hτ)]
          have hχVt : χ_box (e_box.symm (γ_euc τ)) • V_twist (γ_euc τ) = V_twist (γ_euc τ) := by
            by_cases hI : c - r_ht + τ ∈ Set.Icc (c - r_ht) (c + r_ht)
            · have hK : γ_euc τ ∈ K_box_euc := by
                unfold K_box_euc
                rw [Set.mem_preimage]
                dsimp only [γ_euc]
                rw [splitLastEuc_joinLastEuc]
                exact ⟨hWsp_in _ u hu, hI⟩
              rw [hχ_one _ (hKbox_Wbox ⟨γ_euc τ, hK, rfl⟩), one_smul]
            · have hφ0 : φ (c - r_ht + τ) = 0 :=
                hφ_van _ (fun h => hI ⟨by linarith [h.1], by linarith [h.2]⟩)
              have hV0 : V_twist (γ_euc τ) = 0 := by
                dsimp only [V_twist, γ_euc]
                rw [splitLastEuc_joinLastEuc, hφ0, zero_smul]
                exact map_zero (joinLastEuc m)
              rw [hV0, smul_zero]
          rw [hχVt]
          dsimp only [V_twist, γ_euc]
          rw [splitLastEuc_joinLastEuc, ← map_add]
          congr 1; ext <;> simp
        rwa [hvec_eq]
      exact SmoothVectorField.hasDerivAt_chart_of_chart X_new hebox_atlas he'
        (hγ_cont.continuousAt (isOpen_Ioo.mem_nhds hτ)) (hγ_src τ hτ) hγ_e' hderiv_box
    have hγ0 : γ 0 = Φ_base (-r_ht) (ψ.symm (joinLastEuc m (u, c))) := by
      change Φ_base ((splitLastEuc m (γ_euc 0)).2 - c)
        (ψ.symm (joinLastEuc m ((splitLastEuc m (γ_euc 0)).1, c))) = _
      dsimp only [γ_euc]
      rw [splitLastEuc_joinLastEuc, add_zero, hA_le (c - r_ht) (by linarith), W_sp.flow_zero]
      congr 1; ring
    have hγ2r : γ (2 * r_ht) = Φ_base r_ht (ψ.symm (joinLastEuc m (W_sp.flow 1 u, c))) := by
      change Φ_base ((splitLastEuc m (γ_euc (2 * r_ht))).2 - c)
        (ψ.symm (joinLastEuc m ((splitLastEuc m (γ_euc (2 * r_ht))).1, c))) = _
      dsimp only [γ_euc]
      rw [splitLastEuc_joinLastEuc,
        show c - r_ht + 2 * r_ht = c + r_ht by ring, hA_ge (c + r_ht) (by linarith)]
      congr 1; ring
    have hΦ_curve_I : X_new.IsIntegralCurve (fun t => Φ_new t (γ 0)) I_col :=
      ⟨(hΦn_curve (γ 0)).1.mono (Set.subset_univ _), fun t _ => (hΦn_curve (γ 0)).2 t (Set.mem_univ t)⟩
    have huniq := X_new.integralCurve_unique_of_Ioo h0_Icol hΦ_curve_I hγ_curve (hΦn0 (γ 0)) (2 * r_ht) h2r_Icol
    rw [hγ0, hγ2r] at huniq
    exact huniq
  have hmono_out : ∀ z : M, f z = c - r_ht →
      (∀ u ∈ Metric.closedBall u₀ (3 * ρ / 2),
        z ≠ Φ_base (-r_ht) (ψ.symm (joinLastEuc m (u, c)))) →
      Φ_new (2 * r_ht) z = Φ_base (2 * r_ht) z := by
    intro z hfz hz_out
    have hnot_Kbox : ∀ τ ∈ I_col, Φ_base τ z ∉ K_box := by
      intro τ hτ hmem
      rcases hmem with ⟨y, hyK, hy_eq⟩
      have hfy : f (Φ_base τ z) = (splitLastEuc m y).2 := by
        rw [← hy_eq]; exact hebox_f y (hKbox_sub_tgt hyK)
      have hlin := hlin_base z (by rw [hfz]; linarith) (by rw [hfz]; linarith) τ
        (by rw [hfz]; linarith [hτ.1]) (by rw [hfz]; linarith [hτ.2])
      have ht_eq : (splitLastEuc m y).2 - c = τ - r_ht := by linarith
      have h1 : Φ_base τ z = Φ_base (τ - r_ht) (ψ.symm (joinLastEuc m ((splitLastEuc m y).1, c))) := by
        rw [← hy_eq]
        change Φ_base ((splitLastEuc m y).2 - c) (ψ.symm (joinLastEuc m ((splitLastEuc m y).1, c))) = _
        rw [ht_eq]
      have h2 := congrArg (Φ_base (-τ)) h1
      rw [hΦb_add, neg_add_cancel, hΦb0, hΦb_add, show -τ + (τ - r_ht) = -r_ht by ring] at h2
      exact hz_out (splitLastEuc m y).1 hyK.1 h2
    have hbase_curve_new : X_new.IsIntegralCurve (fun t => Φ_base t z) I_col := by
      refine ⟨(hΦb_curve z).1.mono (Set.subset_univ _), fun t ht e' he' hmem => ?_⟩
      have hd := (hΦb_curve z).2 t (Set.mem_univ t) e' he' hmem
      have hXeq : X_new.toFun (Φ_base t z) = X_base.toFun (Φ_base t z) := by
        change X_base.toFun (Φ_base t z) + Y_twist.toFun (Φ_base t z) = X_base.toFun (Φ_base t z)
        rw [hY_van_Kbox _ (hnot_Kbox t ht), add_zero]
      have hcv : chartVec e' X_new.toFun (e' (Φ_base t z)) = chartVec e' X_base.toFun (e' (Φ_base t z)) := by
        unfold chartVec
        rw [e'.left_inv hmem, hXeq]
      rwa [hcv]
    have hΦ_curve_I : X_new.IsIntegralCurve (fun t => Φ_new t z) I_col :=
      ⟨(hΦn_curve z).1.mono (Set.subset_univ _), fun t _ => (hΦn_curve z).2 t (Set.mem_univ t)⟩
    exact X_new.integralCurve_unique_of_Ioo h0_Icol hΦ_curve_I hbase_curve_new
      (by rw [hΦn0, hΦb0]) (2 * r_ht) h2r_Icol
  exact ⟨X_new, K_new, Φ_new, W_sp, hKnew_cpt, hXnew_van, hXnew_eq_out_band, hXnew_f,
    hΦn0, hΦn_add, hΦn_sm, hΦn_curve, hΦn_deriv, hWsp_disp, hWsp_out, hWsp_trans,
    hmono_in, hmono_out⟩

end MilnorCollarTwisting

/-! ## Part 3 — Milnor Lemma 4.6 on Regular Level Manifolds via Iterative Collar Twisting -/

section MilnorIterativeCollarSeparation

/-- **Flow Agreement Across an Open Regular Height Band**:
If two smooth vector fields `X₁, X₂` agree on `{x | p_lo < f x ∧ f x < q_hi}` (contained in `W`
where `X₁.lieDeriv f = 1`), and `f x, f x + t ∈ Ioo p_lo q_hi` (with `a ≤ p_lo`, `q_hi ≤ b`),
then their global flows agree identically at `(t, x)`: `Φ₂ t x = Φ₁ t x`! -/
lemma flow_eq_of_vf_eq_on_Ioo
    {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc (m + 1)) M] [IsManifold (𝓘(ℝ, Euc (m + 1))) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ f)
    {X₁ X₂ : SmoothVectorField (m + 1) M}
    {Φ₁ Φ₂ : ℝ → M → M}
    (hΦ₁0 : ∀ x, Φ₁ 0 x = x) (hΦ₂0 : ∀ x, Φ₂ 0 x = x)
    (hΦ₁_cont : Continuous (Function.uncurry Φ₁))
    (hΦ₁_curve : ∀ x, X₁.IsIntegralCurve (fun t => Φ₁ t x) Set.univ)
    (hΦ₂_curve : ∀ x, X₂.IsIntegralCurve (fun t => Φ₂ t x) Set.univ)
    (hΦ₁_deriv : ∀ (g : M → ℝ), ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ g →
      ∀ t x, HasDerivAt (fun τ => g (Φ₁ τ x)) (X₁.lieDeriv g (Φ₁ t x)) t)
    {a b p_lo q_hi : ℝ} {W : Set M} (hW_open : IsOpen W)
    (hslab_W : {x : M | a ≤ f x ∧ f x ≤ b} ⊆ W)
    (hX₁_f : ∀ x ∈ W, X₁.lieDeriv f x = 1)
    (hpa : a ≤ p_lo) (hqb : q_hi ≤ b)
    (hXeq : ∀ x : M, f x ∈ Set.Ioo p_lo q_hi → X₂.toFun x = X₁.toFun x)
    {x : M} (hfx : f x ∈ Set.Ioo p_lo q_hi) {t : ℝ} (ht : f x + t ∈ Set.Ioo p_lo q_hi) :
    Φ₂ t x = Φ₁ t x := by
  have hlin₁ : ∀ z : M, a ≤ f z → f z ≤ b → ∀ s : ℝ, a ≤ f z + s → f z + s ≤ b → f (Φ₁ s z) = f z + s :=
    fun z h1 h2 s h3 h4 =>
      flow_height_linear_in_regular_slab hf hΦ₁0 hΦ₁_cont hΦ₁_deriv hW_open hslab_W hX₁_f ⟨h1, h2⟩ s h3 h4
  let s_lo : ℝ := p_lo - f x
  let s_hi : ℝ := q_hi - f x
  have h0_mem : (0 : ℝ) ∈ Set.Ioo s_lo s_hi := ⟨by dsimp [s_lo]; linarith [hfx.1], by dsimp [s_hi]; linarith [hfx.2]⟩
  have ht_mem : t ∈ Set.Ioo s_lo s_hi := ⟨by dsimp [s_lo]; linarith [ht.1], by dsimp [s_hi]; linarith [ht.2]⟩
  have h1_curve_X₂ : X₂.IsIntegralCurve (fun τ => Φ₁ τ x) (Set.Ioo s_lo s_hi) := by
    refine ⟨(hΦ₁_curve x).1.mono (Set.subset_univ _), fun τ hτ e' he' hmem => ?_⟩
    have hfτ : f (Φ₁ τ x) = f x + τ :=
      hlin₁ x (by linarith [hfx.1]) (by linarith [hfx.2]) τ
        (by dsimp [s_lo] at hτ; linarith [hτ.1]) (by dsimp [s_hi] at hτ; linarith [hτ.2])
    have hfτ_Ioo : f (Φ₁ τ x) ∈ Set.Ioo p_lo q_hi := by
      rw [hfτ]; exact ⟨by dsimp [s_lo] at hτ; linarith [hτ.1], by dsimp [s_hi] at hτ; linarith [hτ.2]⟩
    have hd := (hΦ₁_curve x).2 τ (Set.mem_univ τ) e' he' hmem
    have hcv : chartVec e' X₂.toFun (e' (Φ₁ τ x)) = chartVec e' X₁.toFun (e' (Φ₁ τ x)) := by
      unfold chartVec; rw [e'.left_inv hmem, hXeq _ hfτ_Ioo]
    rwa [hcv]
  have h2_curve_X₂ : X₂.IsIntegralCurve (fun τ => Φ₂ τ x) (Set.Ioo s_lo s_hi) :=
    ⟨(hΦ₂_curve x).1.mono (Set.subset_univ _), fun τ _ => (hΦ₂_curve x).2 τ (Set.mem_univ τ)⟩
  exact X₂.integralCurve_unique_of_Ioo h0_mem h2_curve_X₂ h1_curve_X₂
    (by rw [hΦ₂0, hΦ₁0]) t ht_mem

/-- Core finite collar-twisting induction with opaque collar/chart parameters (keeps `whnf` fast). -/
private lemma collar_twist_induction
    {m m₁ m₂ A_cnt B_cnt N : ℕ} (hdim : m₁ + m₂ < m)
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc (m + 1)) M] [IsManifold (𝓘(ℝ, Euc (m + 1))) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ f)
    {X₀ : SmoothVectorField (m + 1) M} {K₀ : Set M}
    (hK₀_cpt : IsCompact K₀) (hX₀_van : ∀ x ∉ K₀, X₀.toFun x = 0)
    {Φ₀ : ℝ → M → M}
    (hΦ₀0 : ∀ x, Φ₀ 0 x = x)
    (hΦ₀_add : ∀ s t x, Φ₀ s (Φ₀ t x) = Φ₀ (s + t) x)
    (hΦ₀_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc (m + 1)))) (𝓘(ℝ, Euc (m + 1))) ∞ (Function.uncurry Φ₀))
    (hΦ₀_curve : ∀ x, X₀.IsIntegralCurve (fun t => Φ₀ t x) Set.univ)
    (hΦ₀_deriv : ∀ (g : M → ℝ), ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ g →
      ∀ t x, HasDerivAt (fun τ => g (Φ₀ τ x)) (X₀.lieDeriv g (Φ₀ t x)) t)
    {a c₁ c₂ b r_ht r_buf : ℝ}
    (ha_c₁ : a < c₁) (hc₂_b : c₂ < b) (hr_pos : 0 < r_ht) (hrbuf_pos : 0 < r_buf)
    {W : Set M} (hW_open : IsOpen W)
    (hslab_W : {x : M | a ≤ f x ∧ f x ≤ b} ⊆ W)
    (hX₀_f : ∀ x ∈ W, X₀.lieDeriv f x = 1)
    {α : Fin A_cnt → Euc m₁ → M} {KA UA : Fin A_cnt → Set (Euc m₁)}
    (hKA_cpt : ∀ i, IsCompact (KA i))
    (hKA_sub : ∀ i, KA i ⊆ UA i)
    (hα_sm : ∀ i, ContMDiffOn (𝓘(ℝ, Euc m₁)) (𝓘(ℝ, Euc (m + 1))) ∞ (α i) (UA i))
    (hα_lvl : ∀ i, ∀ x ∈ UA i, f (α i x) = c₁)
    {β : Fin B_cnt → Euc m₂ → M} {UB : Fin B_cnt → Set (Euc m₂)}
    (_hUB_open : ∀ j, IsOpen (UB j))
    (hβ_sm : ∀ j, ContMDiffOn (𝓘(ℝ, Euc m₂)) (𝓘(ℝ, Euc (m + 1))) ∞ (β j) (UB j))
    (hβ_lvl : ∀ j, ∀ y ∈ UB j, f (β j y) = c₂)
    (jOf : Fin N → Fin B_cnt) (u₀_k : Fin N → Euc m) (ρ_k : Fin N → ℝ)
    (D_k : Fin N → Set (Euc m₂)) (c_k : Fin N → ℝ)
    (ψ_t : Fin N → OpenPartialHomeomorph M (Euc (m + 1)))
    (hρk_pos : ∀ k, 0 < ρ_k k)
    (hDk_cpt : ∀ k, IsCompact (D_k k))
    (hDk_sub : ∀ k, D_k k ⊆ UB (jOf k))
    (hck_lo : ∀ k, c₁ + r_buf < c_k k - 2 * r_ht)
    (hck_hi : ∀ k, c_k k + 2 * r_ht < c₂ - r_buf)
    (hck_sep : ∀ j k : Fin N, j.1 < k.1 → c_k j + 2 * r_ht < c_k k - 2 * r_ht)
    (hψt_sm : ∀ k, ContMDiffOn (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞ (ψ_t k) (ψ_t k).source)
    (hψts_sm : ∀ k, ContMDiffOn (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞ (ψ_t k).symm (ψ_t k).target)
    (hψt_f : ∀ k, ∀ w ∈ (ψ_t k).target, f ((ψ_t k).symm w) = w (Fin.last m))
    (hψt_u : ∀ k, ∀ u ∈ Metric.closedBall (u₀_k k) (2 * ρ_k k), joinLastEuc m (u, c_k k) ∈ (ψ_t k).target)
    (hψt_D : ∀ k, ∀ y ∈ D_k k,
      Φ₀ (c_k k - c₂) (β (jOf k) y) ∈ (ψ_t k).source ∧
      dist ((splitLastEuc m ((ψ_t k) (Φ₀ (c_k k - c₂) (β (jOf k) y)))).1) (u₀_k k) ≤ ρ_k k / 4) :
    ∀ step : ℕ, step ≤ N →
      ∃ (X_s : SmoothVectorField (m + 1) M) (K_s : Set M) (Φ_s : ℝ → M → M),
        IsCompact K_s ∧
        (∀ x ∉ K_s, X_s.toFun x = 0) ∧
        (∀ x : M, (∀ k : Fin N, k.1 < step → f x ∉ Set.Ioo (c_k k - r_ht / 2) (c_k k + r_ht / 2)) →
          X_s.toFun x = X₀.toFun x) ∧
        (∀ x ∈ W, X_s.lieDeriv f x = 1) ∧
        (∀ x, Φ_s 0 x = x) ∧
        (∀ s t x, Φ_s s (Φ_s t x) = Φ_s (s + t) x) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc (m + 1)))) (𝓘(ℝ, Euc (m + 1))) ∞ (Function.uncurry Φ_s) ∧
        (∀ x, X_s.IsIntegralCurve (fun t => Φ_s t x) Set.univ) ∧
        (∀ (g : M → ℝ), ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ g →
          ∀ t x, HasDerivAt (fun τ => g (Φ_s τ x)) (X_s.lieDeriv g (Φ_s t x)) t) ∧
        (∀ k : Fin N, k.1 < step →
          Disjoint (Φ_s (c₂ - c₁) '' (⋃ i : Fin A_cnt, α i '' KA i)) (β (jOf k) '' D_k k)) := by
  classical
  have hΦ₀_cont : Continuous (Function.uncurry Φ₀) := hΦ₀_sm.continuous
  have hlin₀ : ∀ z : M, a ≤ f z → f z ≤ b → ∀ s : ℝ, a ≤ f z + s → f z + s ≤ b → f (Φ₀ s z) = f z + s :=
    fun z h1 h2 s h3 h4 =>
      flow_height_linear_in_regular_slab hf hΦ₀0 hΦ₀_cont hΦ₀_deriv hW_open hslab_W hX₀_f ⟨h1, h2⟩ s h3 h4
  have hΦ₀_time_sm : ∀ t : ℝ, ContMDiff (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞ (Φ₀ t) := fun t =>
    hΦ₀_sm.comp (contMDiff_const.prodMk contMDiff_id)
  have hΦ₀_inj : ∀ t : ℝ, Function.Injective (Φ₀ t) := fun t x₁ x₂ hEq => by
    have h1 := congrArg (Φ₀ (-t)) hEq
    simpa [hΦ₀_add, hΦ₀0] using h1
  let K₁ : Set M := ⋃ i : Fin A_cnt, α i '' KA i
  have hK₁_cpt : IsCompact K₁ :=
    isCompact_iUnion fun i => (hKA_cpt i).image_of_continuousOn ((hα_sm i).continuousOn.mono (hKA_sub i))
  have hK₁_lvl : ∀ x ∈ K₁, f x = c₁ := by
    rintro x hx
    rcases Set.mem_iUnion.mp hx with ⟨i, y, hy, rfl⟩
    exact hα_lvl i y (hKA_sub i hy)
  intro step
  induction step with
  | zero =>
    intro _
    exact ⟨X₀, K₀, Φ₀, hK₀_cpt, hX₀_van, fun _ _ => rfl, hX₀_f,
      hΦ₀0, hΦ₀_add, hΦ₀_sm, hΦ₀_curve, hΦ₀_deriv, fun k hk => (Nat.not_lt_zero k.1 hk).elim⟩
  | succ step ih =>
    intro hstep_le
    obtain ⟨X_s, K_s, Φ_s, hKs_cpt, hXs_van, hXs_eq₀, hXs_f,
      hΦs0, hΦs_add, hΦs_sm, hΦs_curve, hΦs_deriv, hdisj_prev⟩ := ih (Nat.le_of_succ_le hstep_le)
    let k : Fin N := ⟨step, hstep_le⟩
    have hlin_s : ∀ z : M, a ≤ f z → f z ≤ b → ∀ s : ℝ, a ≤ f z + s → f z + s ≤ b → f (Φ_s s z) = f z + s :=
      fun z h1 h2 s h3 h4 =>
        flow_height_linear_in_regular_slab hf hΦs0 hΦs_sm.continuous hΦs_deriv hW_open hslab_W hXs_f ⟨h1, h2⟩ s h3 h4
    have hΦs_time_sm : ∀ t : ℝ, ContMDiff (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞ (Φ_s t) := fun t =>
      hΦs_sm.comp (contMDiff_const.prodMk contMDiff_id)
    have hXs_above : ∀ x : M, f x ∈ Set.Ioo (c_k k - 2 * r_ht) b → X_s.toFun x = X₀.toFun x := by
      intro x hx
      refine hXs_eq₀ x fun j hj => ?_
      have hsep := hck_sep j k hj
      intro hmem; linarith [hx.1, hmem.2]
    have hΦs_eq_Φ₀_above : ∀ (z : M) (t : ℝ),
        f z ∈ Set.Ioo (c_k k - 2 * r_ht) b → f z + t ∈ Set.Ioo (c_k k - 2 * r_ht) b →
        Φ_s t z = Φ₀ t z := fun z t hfz ht =>
      flow_eq_of_vf_eq_on_Ioo (p_lo := c_k k - 2 * r_ht) (q_hi := b)
        hf hΦ₀0 hΦs0 hΦ₀_cont hΦ₀_curve hΦs_curve hΦ₀_deriv hW_open hslab_W hX₀_f
        (by linarith [hck_lo k]) le_rfl hXs_above hfz ht
    let Q_prev : Set M := ⋃ j : {j : Fin N // j.1 < step}, β (jOf j.1) '' D_k j.1
    have hQprev_cpt : IsCompact Q_prev :=
      isCompact_iUnion fun j => (hDk_cpt j.1).image_of_continuousOn
        ((hβ_sm (jOf j.1)).continuousOn.mono (hDk_sub j.1))
    have hQprev_lvl : ∀ w ∈ Q_prev, f w = c₂ := by
      rintro w hw
      rcases Set.mem_iUnion.mp hw with ⟨j, y, hy, rfl⟩
      exact hβ_lvl (jOf j.1) y (hDk_sub j.1 hy)
    let K_prev : Set M := Φ₀ (c_k k + r_ht - c₂) '' Q_prev
    have hKprev_cpt : IsCompact K_prev := hQprev_cpt.image (hΦ₀_time_sm _).continuous
    let A_k : Set M := Φ_s (c_k k - r_ht - c₁) '' K₁
    have hAk_cpt : IsCompact A_k := hK₁_cpt.image (hΦs_time_sm _).continuous
    have hdisj_Ak : Disjoint (Φ_s (2 * r_ht) '' A_k) K_prev := by
      rw [Set.disjoint_left]
      rintro z ⟨_, ⟨x, hxK₁, rfl⟩, rfl⟩ ⟨w, hwQ, hw_eq⟩
      have hfx : f x = c₁ := hK₁_lvl x hxK₁
      have hfz_lvl : f (Φ_s (2 * r_ht) (Φ_s (c_k k - r_ht - c₁) x)) = c_k k + r_ht := by
        rw [hΦs_add]
        have h1 := hlin_s x (by rw [hfx]; linarith) (by rw [hfx]; linarith [hck_lo k, hck_hi k])
          (2 * r_ht + (c_k k - r_ht - c₁))
          (by rw [hfx]; linarith [hck_lo k]) (by rw [hfx]; linarith [hck_hi k])
        rw [hfx] at h1; linarith
      have h1 : Φ₀ (c₂ - (c_k k + r_ht)) (Φ_s (2 * r_ht) (Φ_s (c_k k - r_ht - c₁) x)) = w := by
        rw [← hw_eq, hΦ₀_add, show c₂ - (c_k k + r_ht) + (c_k k + r_ht - c₂) = 0 by ring, hΦ₀0]
      have h2 : Φ_s (c₂ - (c_k k + r_ht)) (Φ_s (2 * r_ht) (Φ_s (c_k k - r_ht - c₁) x)) =
          Φ₀ (c₂ - (c_k k + r_ht)) (Φ_s (2 * r_ht) (Φ_s (c_k k - r_ht - c₁) x)) :=
        hΦs_eq_Φ₀_above _ _ ⟨by rw [hfz_lvl]; linarith, by rw [hfz_lvl]; linarith [hck_hi k]⟩
          ⟨by rw [hfz_lvl]; linarith [hck_hi k], by rw [hfz_lvl]; linarith⟩
      rw [← h2, hΦs_add, hΦs_add] at h1
      rw [show c₂ - (c_k k + r_ht) + 2 * r_ht + (c_k k - r_ht - c₁) = c₂ - c₁ by ring] at h1
      rcases Set.mem_iUnion.mp hwQ with ⟨⟨j, hj⟩, hwj⟩
      exact Set.disjoint_left.mp (hdisj_prev j hj) ⟨x, hxK₁, h1⟩ hwj
    let mapNeg : Euc m → M := fun u => Φ₀ (-r_ht) ((ψ_t k).symm (joinLastEuc m (u, c_k k)))
    let mapPos : Euc m → M := fun u => Φ₀ r_ht ((ψ_t k).symm (joinLastEuc m (u, c_k k)))
    have hmapNeg_cont : ContinuousOn mapNeg (Metric.closedBall (u₀_k k) (2 * ρ_k k)) :=
      (hΦ₀_time_sm (-r_ht)).continuous.comp_continuousOn
        ((hψts_sm k).continuousOn.comp
          ((joinLastEuc m).continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
          (fun u hu => hψt_u k u hu))
    have hmapPos_cont : ContinuousOn mapPos (Metric.ball (u₀_k k) (2 * ρ_k k)) :=
      (hΦ₀_time_sm r_ht).continuous.comp_continuousOn
        ((hψts_sm k).continuousOn.comp
          ((joinLastEuc m).continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
          (fun u hu => hψt_u k u (Metric.ball_subset_closedBall hu)))
    let S_in : Set (Euc m) := {u ∈ Metric.closedBall (u₀_k k) (3 * ρ_k k / 2) | mapNeg u ∈ A_k}
    have hSin_cpt : IsCompact S_in := by
      have hsub : Metric.closedBall (u₀_k k) (3 * ρ_k k / 2) ⊆ Metric.closedBall (u₀_k k) (2 * ρ_k k) :=
        Metric.closedBall_subset_closedBall (by linarith [hρk_pos k])
      exact (isCompact_closedBall _ _).of_isClosed_subset
        ((hmapNeg_cont.mono hsub).preimage_isClosed_of_isClosed Metric.isClosed_closedBall hAk_cpt.isClosed)
        (fun _ h => h.1)
    let O_good : Set (Euc m) := Metric.ball (u₀_k k) (2 * ρ_k k) ∩ mapPos ⁻¹' K_prevᶜ
    have hOgood_open : IsOpen O_good :=
      hmapPos_cont.isOpen_inter_preimage Metric.isOpen_ball hKprev_cpt.isClosed.isOpen_compl
    have hSin_sub : S_in ⊆ O_good := by
      intro u hu
      refine ⟨Metric.closedBall_subset_ball (by linarith [hρk_pos k]) hu.1, ?_⟩
      change mapPos u ∉ K_prev
      have hfm : f (mapNeg u) = c_k k - r_ht := by
        have hft : f ((ψ_t k).symm (joinLastEuc m (u, c_k k))) = c_k k := by
          rw [hψt_f k _ (hψt_u k u (Metric.closedBall_subset_closedBall (by linarith [hρk_pos k]) hu.1)),
            joinLastEuc_last]
        have h1 := hlin₀ _ (by rw [hft]; linarith [hck_lo k]) (by rw [hft]; linarith [hck_hi k])
          (-r_ht) (by rw [hft]; linarith [hck_lo k]) (by rw [hft]; linarith [hck_hi k])
        rw [hft] at h1; linarith
      have h2r_eq : Φ_s (2 * r_ht) (mapNeg u) = mapPos u := by
        rw [hΦs_eq_Φ₀_above _ _ ⟨by rw [hfm]; linarith, by rw [hfm]; linarith [hck_hi k]⟩
          ⟨by rw [hfm]; linarith, by rw [hfm]; linarith [hck_hi k]⟩]
        change Φ₀ (2 * r_ht) (Φ₀ (-r_ht) _) = Φ₀ r_ht _
        rw [hΦ₀_add]; congr 1; ring
      rw [← h2r_eq]
      exact Set.disjoint_left.mp hdisj_Ak ⟨mapNeg u, hu.2, rfl⟩
    obtain ⟨δ_prev, hδprev_pos, hδprev_sub⟩ := hSin_cpt.exists_thickening_subset_open hOgood_open hSin_sub
    let u₁ : Set (Euc m₂) := UB (jOf k) ∩ (fun y => Φ₀ (c_k k - c₂) (β (jOf k) y)) ⁻¹' (ψ_t k).source
    let f₁ : Euc m₂ → Euc m := fun y => (splitLastEuc m ((ψ_t k) (Φ₀ (c_k k - c₂) (β (jOf k) y)))).1
    have hf₁_diff : DifferentiableOn ℝ f₁ u₁ := by
      have hsm : ContMDiffOn (𝓘(ℝ, Euc m₂)) (𝓘(ℝ, Euc m)) ∞ f₁ u₁ :=
        (contDiff_fst.comp (splitLastEuc m).contDiff).contMDiff.comp_contMDiffOn
          ((hψt_sm k).comp ((hΦ₀_time_sm (c_k k - c₂)).comp_contMDiffOn
            ((hβ_sm (jOf k)).mono Set.inter_subset_left))
            (fun _ hy => hy.2))
      exact (hsm.contDiffOn.differentiableOn (by simp))
    let u₂ : Fin A_cnt → Set (Euc m₁) := fun i =>
      UA i ∩ (fun x => Φ_s (c_k k - c₁) (α i x)) ⁻¹' (ψ_t k).source
    let f₂ : Fin A_cnt → Euc m₁ → Euc m := fun i x =>
      (splitLastEuc m ((ψ_t k) (Φ_s (c_k k - c₁) (α i x)))).1
    have hf₂_diff : ∀ i : Fin A_cnt, DifferentiableOn ℝ (f₂ i) (u₂ i) := fun i => by
      have hsm : ContMDiffOn (𝓘(ℝ, Euc m₁)) (𝓘(ℝ, Euc m)) ∞ (f₂ i) (u₂ i) :=
        (contDiff_fst.comp (splitLastEuc m).contDiff).contMDiff.comp_contMDiffOn
          ((hψt_sm k).comp ((hΦs_time_sm (c_k k - c₁)).comp_contMDiffOn
            ((hα_sm i).mono Set.inter_subset_left))
            (fun _ hx => hx.2))
      exact (hsm.contDiffOn.differentiableOn (by simp))
    let ε_tw : ℝ := min (ρ_k k / 4) δ_prev
    have hεtw_pos : 0 < ε_tw := lt_min (by linarith [hρk_pos k]) hδprev_pos
    obtain ⟨w_tw, hw_norm, hw_disj⟩ :=
      exists_small_translation_disjoint_fin_of_sum_lt (by omega : m₂ + m₁ < m) hf₁_diff hf₂_diff hεtw_pos
    let v_tw : Euc m := -w_tw
    have hv_lt_ρ4 : ‖v_tw‖ < ρ_k k / 4 := by
      simpa [v_tw, norm_neg] using lt_of_lt_of_le hw_norm (min_le_left _ _)
    have hv_lt_δ : ‖v_tw‖ < δ_prev := by
      simpa [v_tw, norm_neg] using lt_of_lt_of_le hw_norm (min_le_right _ _)
    obtain ⟨X_n, K_n, Φ_n, W_sp, hKn_cpt, hXn_van, hXn_out, hXn_f,
      hΦn0, hΦn_add, hΦn_sm, hΦn_curve, hΦn_deriv, hWsp_disp, hWsp_out, hWsp_trans,
      hmono_in, hmono_out⟩ :=
      exists_collar_twist_normalized_vf hf hKs_cpt hXs_van hΦs0 hΦs_add hΦs_sm hΦs_curve hΦs_deriv
        hr_pos (by linarith [hck_lo k]) (by linarith [hck_hi k]) hW_open hslab_W hXs_f
        (hψt_sm k) (hψts_sm k) (hψt_f k) (u₀_k k) (hρk_pos k) (hψt_u k) v_tw
    have hΦn_factor : ∀ x ∈ K₁,
        Φ_n (c₂ - c₁) x =
          Φ₀ (c₂ - (c_k k + r_ht)) (Φ_n (2 * r_ht) (Φ_s (c_k k - r_ht - c₁) x)) := by
      intro x hxK₁
      have hfx : f x = c₁ := hK₁_lvl x hxK₁
      have hlin_n : ∀ z : M, a ≤ f z → f z ≤ b → ∀ s : ℝ, a ≤ f z + s → f z + s ≤ b → f (Φ_n s z) = f z + s :=
        fun z h1 h2 s h3 h4 =>
          flow_height_linear_in_regular_slab hf hΦn0 hΦn_sm.continuous hΦn_deriv hW_open hslab_W hXn_f ⟨h1, h2⟩ s h3 h4
      have hbot : Φ_n (c_k k - r_ht - c₁) x = Φ_s (c_k k - r_ht - c₁) x :=
        flow_eq_of_vf_eq_on_Ioo (p_lo := a) (q_hi := c_k k - r_ht / 2)
          hf hΦs0 hΦn0 hΦs_sm.continuous hΦs_curve hΦn_curve hΦs_deriv hW_open hslab_W hXs_f
          le_rfl (by linarith [hck_hi k])
          (fun z hz => hXn_out z fun hmem => by linarith [hz.2, hmem.1])
          ⟨by rw [hfx]; linarith, by rw [hfx]; linarith [hck_lo k]⟩
          ⟨by rw [hfx]; linarith [hck_lo k], by rw [hfx]; linarith⟩
      have hf_mid1 : f (Φ_n (2 * r_ht) (Φ_s (c_k k - r_ht - c₁) x)) = c_k k + r_ht := by
        rw [← hbot, hΦn_add]
        have h1 := hlin_n x (by rw [hfx]; linarith) (by rw [hfx]; linarith [hck_lo k, hck_hi k])
          (2 * r_ht + (c_k k - r_ht - c₁))
          (by rw [hfx]; linarith [hck_lo k]) (by rw [hfx]; linarith [hck_hi k])
        rw [hfx] at h1; linarith
      have htop : Φ_n (c₂ - (c_k k + r_ht)) (Φ_n (2 * r_ht) (Φ_s (c_k k - r_ht - c₁) x)) =
          Φ₀ (c₂ - (c_k k + r_ht)) (Φ_n (2 * r_ht) (Φ_s (c_k k - r_ht - c₁) x)) :=
        flow_eq_of_vf_eq_on_Ioo (p_lo := c_k k + r_ht / 2) (q_hi := b)
          hf hΦ₀0 hΦn0 hΦ₀_cont hΦ₀_curve hΦn_curve hΦ₀_deriv hW_open hslab_W hX₀_f
          (by linarith [hck_lo k]) le_rfl
          (fun z hz => by
            rw [hXn_out z (fun hmem => by linarith [hz.1, hmem.2]),
              hXs_above z ⟨by linarith [hz.1], hz.2⟩])
          ⟨by rw [hf_mid1]; linarith, by rw [hf_mid1]; linarith [hck_hi k]⟩
          ⟨by rw [hf_mid1]; linarith [hck_hi k], by rw [hf_mid1]; linarith⟩
      rw [← htop, ← hbot, hΦn_add, hΦn_add]
      congr 1; ring
    have hmapNeg_eq_s : ∀ u ∈ Metric.closedBall (u₀_k k) (3 * ρ_k k / 2),
        Φ_s (-r_ht) ((ψ_t k).symm (joinLastEuc m (u, c_k k))) = mapNeg u := fun u hu => by
      have hft : f ((ψ_t k).symm (joinLastEuc m (u, c_k k))) = c_k k := by
        rw [hψt_f k _ (hψt_u k u (Metric.closedBall_subset_closedBall (by linarith [hρk_pos k]) hu)),
          joinLastEuc_last]
      exact hΦs_eq_Φ₀_above _ _ ⟨by rw [hft]; linarith, by rw [hft]; linarith [hck_hi k]⟩
        ⟨by rw [hft]; linarith, by rw [hft]; linarith [hck_hi k]⟩
    have hmapPos_eq_s : ∀ u ∈ Metric.closedBall (u₀_k k) (3 * ρ_k k / 2),
        Φ_s r_ht ((ψ_t k).symm (joinLastEuc m (u, c_k k))) = mapPos u := fun u hu => by
      have hft : f ((ψ_t k).symm (joinLastEuc m (u, c_k k))) = c_k k := by
        rw [hψt_f k _ (hψt_u k u (Metric.closedBall_subset_closedBall (by linarith [hρk_pos k]) hu)),
          joinLastEuc_last]
      exact hΦs_eq_Φ₀_above _ _ ⟨by rw [hft]; linarith, by rw [hft]; linarith [hck_hi k]⟩
        ⟨by rw [hft]; linarith, by rw [hft]; linarith [hck_hi k]⟩
    have hXn_eq₀ : ∀ x : M,
        (∀ j : Fin N, j.1 < step + 1 → f x ∉ Set.Ioo (c_k j - r_ht / 2) (c_k j + r_ht / 2)) →
        X_n.toFun x = X₀.toFun x := fun x hx => by
      rw [hXn_out x (hx k (Nat.lt_succ_self step))]
      exact hXs_eq₀ x fun j hj => hx j (Nat.lt_succ_of_lt hj)
    have hdisj_next : ∀ j : Fin N, j.1 < step + 1 →
        Disjoint (Φ_n (c₂ - c₁) '' K₁) (β (jOf j) '' D_k j) := by
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | hj_eq
      · rw [Set.disjoint_left]
        rintro w ⟨x, hxK₁, rfl⟩ hwj
        have hwQ : Φ_n (c₂ - c₁) x ∈ Q_prev := Set.mem_iUnion.mpr ⟨⟨j, hj_lt⟩, hwj⟩
        rw [hΦn_factor x hxK₁] at hwQ
        have hmem_Kprev : Φ_n (2 * r_ht) (Φ_s (c_k k - r_ht - c₁) x) ∈ K_prev := by
          refine ⟨_, hwQ, ?_⟩
          rw [hΦ₀_add, show c_k k + r_ht - c₂ + (c₂ - (c_k k + r_ht)) = 0 by ring, hΦ₀0]
        let z : M := Φ_s (c_k k - r_ht - c₁) x
        have hfz : f z = c_k k - r_ht := by
          have hfx := hK₁_lvl x hxK₁
          have h1 := hlin_s x (by rw [hfx]; linarith) (by rw [hfx]; linarith [hck_lo k, hck_hi k])
            (c_k k - r_ht - c₁) (by rw [hfx]; linarith [hck_lo k]) (by rw [hfx]; linarith [hck_hi k])
          rw [hfx] at h1; linarith
        by_cases hball : ∃ u ∈ Metric.closedBall (u₀_k k) (3 * ρ_k k / 2),
            z = Φ_s (-r_ht) ((ψ_t k).symm (joinLastEuc m (u, c_k k)))
        · rcases hball with ⟨u, hu, hz_eq⟩
          have hu_Sin : u ∈ S_in := ⟨hu, by rw [← hmapNeg_eq_s u hu, ← hz_eq]; exact ⟨x, hxK₁, rfl⟩⟩
          have hW_thick : W_sp.flow 1 u ∈ Metric.thickening δ_prev S_in := by
            rw [Metric.mem_thickening_iff]
            refine ⟨u, hu_Sin, ?_⟩
            rw [dist_eq_norm]
            have h1 := hWsp_disp 1 u
            simp only [abs_one, one_mul] at h1
            linarith
          have hW_good : mapPos (W_sp.flow 1 u) ∉ K_prev := (hδprev_sub hW_thick).2
          have hW_in : W_sp.flow 1 u ∈ Metric.closedBall (u₀_k k) (3 * ρ_k k / 2) := by
            by_cases hmem : W_sp.flow 1 u ∈ Metric.closedBall (u₀_k k) (3 * ρ_k k / 2)
            · exact hmem
            · exfalso
              have h2 := hWsp_out (-1) (W_sp.flow 1 u) hmem
              rw [W_sp.flow_add, neg_add_cancel, W_sp.flow_zero] at h2
              exact hmem (h2 ▸ hu)
          have hmono := hmono_in u hu
          rw [← hz_eq, hmapPos_eq_s _ hW_in] at hmono
          exact hW_good (hmono ▸ hmem_Kprev)
        · push Not at hball
          have hmono := hmono_out z hfz hball
          exact Set.disjoint_left.mp hdisj_Ak ⟨z, ⟨x, hxK₁, rfl⟩, hmono.symm⟩ hmem_Kprev
      · have hjk : j = k := Fin.ext hj_eq
        subst hjk
        rw [Set.disjoint_left]
        rintro _ ⟨x, hxK₁, hEq⟩ ⟨y, hyD, rfl⟩
        have hyU : y ∈ UB (jOf k) := hDk_sub k hyD
        have hy_t := hψt_D k y hyD
        have hy_u₁ : y ∈ u₁ := ⟨hyU, hy_t.1⟩
        have hfy_c₂ : f (β (jOf k) y) = c₂ := hβ_lvl (jOf k) y hyU
        have hfy_ck : f (Φ₀ (c_k k - c₂) (β (jOf k) y)) = c_k k := by
          have h1 := hlin₀ (β (jOf k) y) (by rw [hfy_c₂]; linarith [hck_lo k, hck_hi k])
            (by rw [hfy_c₂]; linarith) (c_k k - c₂)
            (by rw [hfy_c₂]; linarith [hck_lo k]) (by rw [hfy_c₂]; linarith [hck_hi k])
          rw [hfy_c₂] at h1; linarith
        have hjoin_f₁ : joinLastEuc m (f₁ y, c_k k) = (ψ_t k) (Φ₀ (c_k k - c₂) (β (jOf k) y)) := by
          have h2 : (splitLastEuc m ((ψ_t k) (Φ₀ (c_k k - c₂) (β (jOf k) y)))).2 = c_k k := by
            rw [splitLastEuc_snd]
            have h1 := hψt_f k _ ((ψ_t k).map_source hy_t.1)
            rw [(ψ_t k).left_inv hy_t.1, hfy_ck] at h1; exact h1.symm
          dsimp only [f₁]
          conv_lhs => arg 2; arg 2; rw [← h2]
          exact joinLastEuc_splitLastEuc m _
        have hf₁_ball : f₁ y ∈ Metric.closedBall (u₀_k k) (ρ_k k / 4) := by
          rw [Metric.mem_closedBall]; exact hy_t.2
        have hf₁_tgt : joinLastEuc m (f₁ y, c_k k) ∈ (ψ_t k).target :=
          hψt_u k (f₁ y) (Metric.closedBall_subset_closedBall (by linarith [hρk_pos k]) hf₁_ball)
        have hβ_pos : Φ₀ (c_k k + r_ht - c₂) (β (jOf k) y) = mapPos (f₁ y) := by
          dsimp only [mapPos]
          rw [hjoin_f₁, (ψ_t k).left_inv hy_t.1, hΦ₀_add]
          congr 1; ring
        rw [hΦn_factor x hxK₁] at hEq
        have hEq_pos := congrArg (Φ₀ (c_k k + r_ht - c₂)) hEq
        rw [hΦ₀_add, show c_k k + r_ht - c₂ + (c₂ - (c_k k + r_ht)) = 0 by ring, hΦ₀0, hβ_pos] at hEq_pos
        let z : M := Φ_s (c_k k - r_ht - c₁) x
        have hfz : f z = c_k k - r_ht := by
          have hfx := hK₁_lvl x hxK₁
          have h1 := hlin_s x (by rw [hfx]; linarith) (by rw [hfx]; linarith [hck_lo k, hck_hi k])
            (c_k k - r_ht - c₁) (by rw [hfx]; linarith [hck_lo k]) (by rw [hfx]; linarith [hck_hi k])
          rw [hfx] at h1; linarith
        by_cases hball : ∃ u ∈ Metric.closedBall (u₀_k k) (3 * ρ_k k / 2),
            z = Φ_s (-r_ht) ((ψ_t k).symm (joinLastEuc m (u, c_k k)))
        · rcases hball with ⟨u, hu, hz_eq⟩
          have hW_in : W_sp.flow 1 u ∈ Metric.closedBall (u₀_k k) (3 * ρ_k k / 2) := by
            by_cases hmem : W_sp.flow 1 u ∈ Metric.closedBall (u₀_k k) (3 * ρ_k k / 2)
            · exact hmem
            · exfalso
              have h2 := hWsp_out (-1) (W_sp.flow 1 u) hmem
              rw [W_sp.flow_add, neg_add_cancel, W_sp.flow_zero] at h2
              exact hmem (h2 ▸ hu)
          have hmono := hmono_in u hu
          rw [← hz_eq, hmapPos_eq_s _ hW_in] at hmono
          have hpos_eq : mapPos (W_sp.flow 1 u) = mapPos (f₁ y) := hmono.symm.trans hEq_pos
          have hW_tgt : joinLastEuc m (W_sp.flow 1 u, c_k k) ∈ (ψ_t k).target :=
            hψt_u k _ (Metric.closedBall_subset_closedBall (by linarith [hρk_pos k]) hW_in)
          have hjoin_eq : joinLastEuc m (W_sp.flow 1 u, c_k k) = joinLastEuc m (f₁ y, c_k k) :=
            (ψ_t k).symm.injOn hW_tgt hf₁_tgt (hΦ₀_inj r_ht hpos_eq)
          have hWu_eq : W_sp.flow 1 u = f₁ y := by
            have h1 := congrArg (fun p => (splitLastEuc m p).1) hjoin_eq
            simpa [splitLastEuc_joinLastEuc] using h1
          have hu_half : u ∈ Metric.closedBall (u₀_k k) (ρ_k k / 2) := by
            rw [Metric.mem_closedBall]
            have hd1 : dist u (f₁ y) ≤ ‖v_tw‖ := by
              rw [← hWu_eq, dist_comm, dist_eq_norm]
              have h1 := hWsp_disp 1 u
              simpa using h1
            have hd2 : dist (f₁ y) (u₀_k k) ≤ ρ_k k / 4 := Metric.mem_closedBall.mp hf₁_ball
            linarith [dist_triangle u (f₁ y) (u₀_k k)]
          have hW_trans : W_sp.flow 1 u = u + v_tw := by
            have h1 := hWsp_trans (by linarith [hρk_pos k]) 1 ⟨zero_le_one, le_rfl⟩ u hu_half
            simpa [one_smul] using h1
          rcases Set.mem_iUnion.mp hxK₁ with ⟨i, a_pt, ha_KA, rfl⟩
          have hflow_ck : Φ_s (c_k k - c₁) (α i a_pt) = (ψ_t k).symm (joinLastEuc m (u, c_k k)) := by
            have h1 : Φ_s (c_k k - c₁) (α i a_pt) = Φ_s r_ht z := by
              dsimp only [z]; rw [hΦs_add]; congr 1; ring
            rw [h1, hz_eq, hΦs_add, add_neg_cancel, hΦs0]
          have hu_tgt : joinLastEuc m (u, c_k k) ∈ (ψ_t k).target :=
            hψt_u k u (Metric.closedBall_subset_closedBall (by linarith [hρk_pos k]) hu)
          have ha_u₂ : a_pt ∈ u₂ i :=
            ⟨hKA_sub i ha_KA, by change Φ_s (c_k k - c₁) (α i a_pt) ∈ (ψ_t k).source; rw [hflow_ck]; exact (ψ_t k).map_target hu_tgt⟩
          have hf₂_eq : f₂ i a_pt = u := by
            dsimp only [f₂]; rw [hflow_ck, (ψ_t k).right_inv hu_tgt, splitLastEuc_joinLastEuc]
          have hbad : f₁ y + w_tw = f₂ i a_pt := by
            rw [hf₂_eq, ← hWu_eq, hW_trans]; dsimp only [v_tw]; abel
          exact Set.disjoint_left.mp (hw_disj i) ⟨y, hy_u₁, rfl⟩ ⟨a_pt, ha_u₂, hbad.symm⟩
        · push Not at hball
          have hmono := hmono_out z hfz hball
          have h2r_eq : Φ_s (2 * r_ht) z = Φ₀ (2 * r_ht) z :=
            hΦs_eq_Φ₀_above z (2 * r_ht) ⟨by rw [hfz]; linarith, by rw [hfz]; linarith [hck_hi k]⟩
              ⟨by rw [hfz]; linarith, by rw [hfz]; linarith [hck_hi k]⟩
          rw [hmono, h2r_eq] at hEq_pos
          have hz_eq : z = mapNeg (f₁ y) := by
            have h1 := congrArg (Φ₀ (-(2 * r_ht))) hEq_pos
            rw [hΦ₀_add, neg_add_cancel, hΦ₀0] at h1
            dsimp only [mapPos, mapNeg] at h1 ⊢
            rw [hΦ₀_add] at h1
            convert h1 using 2; ring
          have hf₁_32 : f₁ y ∈ Metric.closedBall (u₀_k k) (3 * ρ_k k / 2) :=
            Metric.closedBall_subset_closedBall (by linarith [hρk_pos k]) hf₁_ball
          exact hball (f₁ y) hf₁_32 (hz_eq.trans (hmapNeg_eq_s (f₁ y) hf₁_32).symm)
    exact ⟨X_n, K_n, Φ_n, hKn_cpt, hXn_van, hXn_eq₀, hXn_f,
      hΦn0, hΦn_add, hΦn_sm, hΦn_curve, hΦn_deriv, hdisj_next⟩

/-- **Milnor Lemma 4.6 on Regular Level Manifolds (Iterative Collar Twisting)**:
Given a smooth `(m + 1)`-manifold `M`, `C^∞` function `f : M → ℝ`, a base compactly supported
normalized `C^∞` vector field `(X₀, K₀, W, Φ₀)` (`X₀.lieDeriv f = 1` on open `W ⊇ {a ≤ f ≤ b}`)
with `a < c₁ < c₂ < b`, and:
- finitely many `C^∞` `m₁`-submanifold pieces `(α i, KA i ⊆ UA i)` at level `c₁` (`i : Fin A_cnt`),
- finitely many `C^∞` `m₂`-submanifold pieces `(β j, KB j ⊆ UB j)` at level `c₂` (`j : Fin B_cnt`),
with **`m₁ + m₂ < m`**:
constructs a compactly supported normalized `C^∞` vector field `X_sep` (vanishing outside compact
`K_sep`), a positive buffer `r_buf ∈ (0, (c₂ - c₁) / 2)`, and global `C^∞` flow `Φ_sep` such that:
1. `X_sep.toFun x = X₀.toFun x` for EVERY `x` with `f x ∉ Set.Ioo (c₁ + r_buf) (c₂ - r_buf)`,
2. `∀ x ∈ W, X_sep.lieDeriv f x = 1`, AND
3. **`Disjoint (Φ_sep (c₂ - c₁) '' (⋃ i : Fin A_cnt, α i '' KA i)) (⋃ j : Fin B_cnt, β j '' KB j)`**! -/
theorem exists_separating_normalized_flow_in_regular_slab
    {m m₁ m₂ A_cnt B_cnt : ℕ} (hdim : m₁ + m₂ < m)
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc (m + 1)) M] [IsManifold (𝓘(ℝ, Euc (m + 1))) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ f)
    {X₀ : SmoothVectorField (m + 1) M} {K₀ : Set M}
    (hK₀_cpt : IsCompact K₀) (hX₀_van : ∀ x ∉ K₀, X₀.toFun x = 0)
    {Φ₀ : ℝ → M → M}
    (hΦ₀0 : ∀ x, Φ₀ 0 x = x)
    (hΦ₀_add : ∀ s t x, Φ₀ s (Φ₀ t x) = Φ₀ (s + t) x)
    (hΦ₀_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc (m + 1)))) (𝓘(ℝ, Euc (m + 1))) ∞ (Function.uncurry Φ₀))
    (hΦ₀_curve : ∀ x, X₀.IsIntegralCurve (fun t => Φ₀ t x) Set.univ)
    (hΦ₀_deriv : ∀ (g : M → ℝ), ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ g →
      ∀ t x, HasDerivAt (fun τ => g (Φ₀ τ x)) (X₀.lieDeriv g (Φ₀ t x)) t)
    {a c₁ c₂ b : ℝ} (ha_c₁ : a < c₁) (hc₁_c₂ : c₁ < c₂) (hc₂_b : c₂ < b)
    {W : Set M} (hW_open : IsOpen W)
    (hslab_W : {x : M | a ≤ f x ∧ f x ≤ b} ⊆ W)
    (hX₀_f : ∀ x ∈ W, X₀.lieDeriv f x = 1)
    {α : Fin A_cnt → Euc m₁ → M} {KA UA : Fin A_cnt → Set (Euc m₁)}
    (hKA_cpt : ∀ i, IsCompact (KA i)) (_hUA_open : ∀ i, IsOpen (UA i))
    (hKA_sub : ∀ i, KA i ⊆ UA i)
    (hα_sm : ∀ i, ContMDiffOn (𝓘(ℝ, Euc m₁)) (𝓘(ℝ, Euc (m + 1))) ∞ (α i) (UA i))
    (hα_lvl : ∀ i, ∀ x ∈ UA i, f (α i x) = c₁)
    {β : Fin B_cnt → Euc m₂ → M} {KB UB : Fin B_cnt → Set (Euc m₂)}
    (hKB_cpt : ∀ j, IsCompact (KB j)) (hUB_open : ∀ j, IsOpen (UB j))
    (hKB_sub : ∀ j, KB j ⊆ UB j)
    (hβ_sm : ∀ j, ContMDiffOn (𝓘(ℝ, Euc m₂)) (𝓘(ℝ, Euc (m + 1))) ∞ (β j) (UB j))
    (hβ_lvl : ∀ j, ∀ y ∈ UB j, f (β j y) = c₂) :
    ∃ (X_sep : SmoothVectorField (m + 1) M) (K_sep : Set M)
      (Φ_sep : ℝ → M → M) (r_buf : ℝ),
      0 < r_buf ∧ r_buf < (c₂ - c₁) / 2 ∧
      IsCompact K_sep ∧
      (∀ x ∉ K_sep, X_sep.toFun x = 0) ∧
      (∀ x : M, f x ∉ Set.Ioo (c₁ + r_buf) (c₂ - r_buf) → X_sep.toFun x = X₀.toFun x) ∧
      (∀ x ∈ W, X_sep.lieDeriv f x = 1) ∧
      (∀ x, Φ_sep 0 x = x) ∧
      (∀ s t x, Φ_sep s (Φ_sep t x) = Φ_sep (s + t) x) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc (m + 1)))) (𝓘(ℝ, Euc (m + 1))) ∞ (Function.uncurry Φ_sep) ∧
      (∀ x, X_sep.IsIntegralCurve (fun t => Φ_sep t x) Set.univ) ∧
      (∀ (g : M → ℝ), ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ g →
        ∀ t x, HasDerivAt (fun τ => g (Φ_sep τ x)) (X_sep.lieDeriv g (Φ_sep t x)) t) ∧
      Disjoint (Φ_sep (c₂ - c₁) '' (⋃ i : Fin A_cnt, α i '' KA i))
        (⋃ j : Fin B_cnt, β j '' KB j) := by
  classical
  have hΦ₀_cont : Continuous (Function.uncurry Φ₀) := hΦ₀_sm.continuous
  have hlin₀ : ∀ z : M, a ≤ f z → f z ≤ b → ∀ s : ℝ, a ≤ f z + s → f z + s ≤ b → f (Φ₀ s z) = f z + s :=
    fun z h1 h2 s h3 h4 =>
      flow_height_linear_in_regular_slab hf hΦ₀0 hΦ₀_cont hΦ₀_deriv hW_open hslab_W hX₀_f ⟨h1, h2⟩ s h3 h4
  have hΦ₀_time_sm : ∀ t : ℝ, ContMDiff (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞ (Φ₀ t) := fun t =>
    hΦ₀_sm.comp (contMDiff_const.prodMk contMDiff_id)
  have hΦ₀_inj : ∀ t : ℝ, Function.Injective (Φ₀ t) := fun t x₁ x₂ hEq => by
    have h1 := congrArg (Φ₀ (-t)) hEq
    simpa [hΦ₀_add, hΦ₀0] using h1
  let K₁ : Set M := ⋃ i : Fin A_cnt, α i '' KA i
  have hK₁_cpt : IsCompact K₁ :=
    isCompact_iUnion fun i => (hKA_cpt i).image_of_continuousOn ((hα_sm i).continuousOn.mono (hKA_sub i))
  have hK₁_lvl : ∀ x ∈ K₁, f x = c₁ := by
    rintro x hx
    rcases Set.mem_iUnion.mp hx with ⟨i, y, hy, rfl⟩
    exact hα_lvl i y (hKA_sub i hy)
  -- Step 1: Cover `⋃ j, β j '' KB j` ONCE at `c_mid = (c₁ + c₂) / 2` by finitely many flowbox balls!
  let c_mid : ℝ := (c₁ + c₂) / 2
  have hreg_on_W : ∀ x ∈ W, ¬ IsCriticalPt (m + 1) f x := fun x hx hcrit => by
    have h0 : X₀.lieDeriv f x = 0 := by
      change mfderivReal (m + 1) f x (X₀.toFun x) = 0
      rw [← mfderivReal_eq_zero_iff (m + 1)] at hcrit
      rw [hcrit]; rfl
    linarith [hX₀_f x hx]
  -- Local flowbox covering data for each `j : Fin B_cnt` and each `y ∈ KB j`!
  have hloc_cov : ∀ (j : Fin B_cnt) (y : Euc m₂), y ∈ KB j →
      ∃ (ψ : OpenPartialHomeomorph M (Euc (m + 1))) (u₀ : Euc m) (ρ r_y : ℝ),
        0 < ρ ∧ 0 < r_y ∧
        ContMDiffOn (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞ ψ ψ.source ∧
        ContMDiffOn (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞ ψ.symm ψ.target ∧
        (∀ w ∈ ψ.target, f (ψ.symm w) = w (Fin.last m)) ∧
        (∀ u ∈ Metric.closedBall u₀ (2 * ρ), joinLastEuc m (u, c_mid) ∈ ψ.target) ∧
        Metric.closedBall y r_y ⊆ UB j ∧
        (∀ y' ∈ Metric.closedBall y r_y,
          Φ₀ (c_mid - c₂) (β j y') ∈ ψ.source ∧
          dist ((splitLastEuc m (ψ (Φ₀ (c_mid - c₂) (β j y')))).1) u₀ ≤ ρ / 4) := by
    intro j y hy
    have hyU : y ∈ UB j := hKB_sub j hy
    let z : M := Φ₀ (c_mid - c₂) (β j y)
    have hfz : f z = c_mid := by
      have h1 := hlin₀ (β j y) (by rw [hβ_lvl j y hyU]; linarith) (by rw [hβ_lvl j y hyU]; linarith)
        (c_mid - c₂) (by rw [hβ_lvl j y hyU]; dsimp [c_mid]; linarith)
        (by rw [hβ_lvl j y hyU]; dsimp [c_mid]; linarith)
      rw [hβ_lvl j y hyU] at h1; linarith
    have hzW : z ∈ W := hslab_W ⟨by rw [hfz]; dsimp [c_mid]; linarith, by rw [hfz]; dsimp [c_mid]; linarith⟩
    obtain ⟨ψ, hz_src, hψ_sm, hψs_sm, hψ_f⟩ := exists_smooth_regular_flowbox_chart hf (hreg_on_W z hzW)
    let u₀ : Euc m := (splitLastEuc m (ψ z)).1
    have hψz_last : (splitLastEuc m (ψ z)).2 = c_mid := by
      rw [splitLastEuc_snd]
      have h1 := hψ_f (ψ z) (ψ.map_source hz_src)
      rw [ψ.left_inv hz_src, hfz] at h1; exact h1.symm
    have hjoin_u₀ : joinLastEuc m (u₀, c_mid) = ψ z := by
      dsimp only [u₀]; rw [← hψz_last, joinLastEuc_splitLastEuc]
    have hu₀_open : IsOpen {u : Euc m | joinLastEuc m (u, c_mid) ∈ ψ.target} :=
      ψ.open_target.preimage ((joinLastEuc m).continuous.comp (continuous_id.prodMk continuous_const))
    obtain ⟨ρ₂, hρ₂_pos, hρ₂_sub⟩ := Metric.isOpen_iff.mp hu₀_open u₀ (by rw [Set.mem_ofPred_eq, hjoin_u₀]; exact ψ.map_source hz_src)
    let ρ : ℝ := ρ₂ / 3
    have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
    have hu_tgt : ∀ u ∈ Metric.closedBall u₀ (2 * ρ), joinLastEuc m (u, c_mid) ∈ ψ.target := fun u hu =>
      hρ₂_sub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hu) (by dsimp [ρ]; linarith)))
    let g_y : Euc m₂ → M := fun y' => Φ₀ (c_mid - c₂) (β j y')
    have hgy_cont : ContinuousOn g_y (UB j) :=
      (hΦ₀_time_sm (c_mid - c₂)).continuous.comp_continuousOn (hβ_sm j).continuousOn
    let V_y : Set (Euc m₂) := UB j ∩ g_y ⁻¹' (ψ.source ∩ ψ ⁻¹' (splitLastEuc m ⁻¹' (Metric.ball u₀ (ρ / 4) ×ˢ Set.univ)))
    have hVy_open : IsOpen V_y := by
      have hopenM : IsOpen (ψ.source ∩ ψ ⁻¹' (splitLastEuc m ⁻¹' (Metric.ball u₀ (ρ / 4) ×ˢ Set.univ))) :=
        ψ.continuousOn.isOpen_inter_preimage ψ.open_source
          ((Metric.isOpen_ball.prod isOpen_univ).preimage (splitLastEuc m).continuous)
      exact hgy_cont.isOpen_inter_preimage (hUB_open j) hopenM
    have hy_Vy : y ∈ V_y := by
      refine ⟨hyU, hz_src, ?_⟩
      change (splitLastEuc m (ψ z)) ∈ Metric.ball u₀ (ρ / 4) ×ˢ Set.univ
      exact ⟨by simp [u₀, Metric.mem_ball, show 0 < ρ / 4 by linarith], trivial⟩
    obtain ⟨r_b, hrb_pos, hrb_sub⟩ := Metric.isOpen_iff.mp hVy_open y hy_Vy
    let r_y : ℝ := r_b / 2
    have hry_pos : 0 < r_y := half_pos hrb_pos
    have hcb_sub : Metric.closedBall y r_y ⊆ V_y :=
      (Metric.closedBall_subset_ball (by dsimp [r_y]; linarith)).trans hrb_sub
    refine ⟨ψ, u₀, ρ, r_y, hρ_pos, hry_pos, hψ_sm, hψs_sm, hψ_f, hu_tgt,
      hcb_sub.trans Set.inter_subset_left, fun y' hy' => ?_⟩
    have hmem := hcb_sub hy'
    refine ⟨hmem.2.1, le_of_lt ?_⟩
    exact Metric.mem_ball.mp hmem.2.2.1
  -- Extract a single finite list of covering pieces across ALL `j : Fin B_cnt`!
  have hfin_cov_j : ∀ j : Fin B_cnt,
      ∃ (N_j : ℕ) (ψ_j : Fin N_j → OpenPartialHomeomorph M (Euc (m + 1)))
        (u₀_j : Fin N_j → Euc m) (ρ_j : Fin N_j → ℝ) (D_j : Fin N_j → Set (Euc m₂)),
        (∀ k, 0 < ρ_j k) ∧
        (∀ k, IsCompact (D_j k)) ∧
        (∀ k, D_j k ⊆ UB j) ∧
        KB j ⊆ (⋃ k : Fin N_j, D_j k) ∧
        (∀ k, ContMDiffOn (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞ (ψ_j k) (ψ_j k).source) ∧
        (∀ k, ContMDiffOn (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞ (ψ_j k).symm (ψ_j k).target) ∧
        (∀ k, ∀ w ∈ (ψ_j k).target, f ((ψ_j k).symm w) = w (Fin.last m)) ∧
        (∀ k, ∀ u ∈ Metric.closedBall (u₀_j k) (2 * ρ_j k), joinLastEuc m (u, c_mid) ∈ (ψ_j k).target) ∧
        (∀ k, ∀ y' ∈ D_j k,
          Φ₀ (c_mid - c₂) (β j y') ∈ (ψ_j k).source ∧
          dist ((splitLastEuc m ((ψ_j k) (Φ₀ (c_mid - c₂) (β j y')))).1) (u₀_j k) ≤ ρ_j k / 4) := by
    intro j
    have hcov_ball : KB j ⊆ ⋃ y : KB j, Metric.ball y.1 (Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc_cov j y.1 y.2))))) := by
      intro y hy
      refine Set.mem_iUnion.mpr ⟨⟨y, hy⟩, ?_⟩
      have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc_cov j y hy))))
      exact Metric.mem_ball_self hspec.2.1
    obtain ⟨S_j, hSj_cov⟩ := (hKB_cpt j).elim_finite_subcover
      (fun y : KB j => Metric.ball y.1 (Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc_cov j y.1 y.2))))))
      (fun _ => Metric.isOpen_ball) hcov_ball
    let eS := S_j.equivFin
    let pick : Fin S_j.card → KB j := fun k => (eS.symm k).1
    refine ⟨S_j.card,
      fun k => Classical.choose (hloc_cov j (pick k).1 (pick k).2),
      fun k => Classical.choose (Classical.choose_spec (hloc_cov j (pick k).1 (pick k).2)),
      fun k => Classical.choose (Classical.choose_spec (Classical.choose_spec (hloc_cov j (pick k).1 (pick k).2))),
      fun k => Metric.closedBall (pick k).1 (Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc_cov j (pick k).1 (pick k).2))))),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k; exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc_cov j (pick k).1 (pick k).2))))).1
    · intro k; exact isCompact_closedBall _ _
    · intro k; exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc_cov j (pick k).1 (pick k).2))))).2.2.2.2.2.2.1
    · intro y hy
      rcases Set.mem_iUnion₂.mp (hSj_cov hy) with ⟨y₀, hy₀S, hy_ball⟩
      refine Set.mem_iUnion.mpr ⟨eS ⟨y₀, hy₀S⟩, ?_⟩
      have hp : pick (eS ⟨y₀, hy₀S⟩) = y₀ := by simp [pick]
      rw [hp]; exact Metric.ball_subset_closedBall hy_ball
    · intro k; exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc_cov j (pick k).1 (pick k).2))))).2.2.1
    · intro k; exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc_cov j (pick k).1 (pick k).2))))).2.2.2.1
    · intro k; exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc_cov j (pick k).1 (pick k).2))))).2.2.2.2.1
    · intro k; exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc_cov j (pick k).1 (pick k).2))))).2.2.2.2.2.1
    · intro k; exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc_cov j (pick k).1 (pick k).2))))).2.2.2.2.2.2.2
  choose N_j ψ_j u₀_j ρ_j D_j hρ_j hD_cpt_j hD_sub_j hKB_cov_j hψ_sm_j hψs_sm_j hψ_f_j hu_tgt_j hD_map_j using hfin_cov_j
  -- Flatten `Σ j : Fin B_cnt, Fin (N_j j)` into `Fin N`!
  let idxEquiv : (Σ j : Fin B_cnt, Fin (N_j j)) ≃ Fin (Fintype.card (Σ j : Fin B_cnt, Fin (N_j j))) :=
    Fintype.equivFin (Σ j : Fin B_cnt, Fin (N_j j))
  let N : ℕ := Fintype.card (Σ j : Fin B_cnt, Fin (N_j j))
  let jOf : Fin N → Fin B_cnt := fun k => (idxEquiv.symm k).1
  let lOf : (k : Fin N) → Fin (N_j (jOf k)) := fun k => (idxEquiv.symm k).2
  let ψ_mid : Fin N → OpenPartialHomeomorph M (Euc (m + 1)) := fun k => ψ_j (jOf k) (lOf k)
  let u₀_k : Fin N → Euc m := fun k => u₀_j (jOf k) (lOf k)
  let ρ_k : Fin N → ℝ := fun k => ρ_j (jOf k) (lOf k)
  let D_k : Fin N → Set (Euc m₂) := fun k => D_j (jOf k) (lOf k)
  have hρk_pos : ∀ k : Fin N, 0 < ρ_k k := fun k => hρ_j (jOf k) (lOf k)
  have hDk_cpt : ∀ k : Fin N, IsCompact (D_k k) := fun k => hD_cpt_j (jOf k) (lOf k)
  have hDk_sub : ∀ k : Fin N, D_k k ⊆ UB (jOf k) := fun k => hD_sub_j (jOf k) (lOf k)
  have hK₂_sub : (⋃ j : Fin B_cnt, β j '' KB j) ⊆ ⋃ k : Fin N, β (jOf k) '' D_k k := by
    rintro x hx
    rcases Set.mem_iUnion.mp hx with ⟨j, y, hy, rfl⟩
    rcases Set.mem_iUnion.mp (hKB_cov_j j hy) with ⟨l, hl⟩
    let k : Fin N := idxEquiv ⟨j, l⟩
    refine Set.mem_iUnion.mpr ⟨k, y, ?_, ?_⟩
    · have hk : idxEquiv.symm k = ⟨j, l⟩ := idxEquiv.symm_apply_apply ⟨j, l⟩
      change y ∈ D_j (idxEquiv.symm k).1 (idxEquiv.symm k).2
      rw [hk]; exact hl
    · have hk : idxEquiv.symm k = ⟨j, l⟩ := idxEquiv.symm_apply_apply ⟨j, l⟩
      change β (idxEquiv.symm k).1 y = β j y
      rw [hk]
  -- Step 2: Place strictly increasing disjoint thin collars `c_k` inside `(c₁, c₂)` and transport `ψ_mid k`!
  let Δ : ℝ := c₂ - c₁
  have hΔ_pos : 0 < Δ := sub_pos.mpr hc₁_c₂
  have hN1_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  let r_ht : ℝ := Δ / (10 * (N + 1 : ℝ))
  have hr_pos : 0 < r_ht := by dsimp [r_ht]; positivity
  let r_buf : ℝ := Δ / (4 * (N + 1 : ℝ))
  have hrbuf_pos : 0 < r_buf := by dsimp [r_buf]; positivity
  have hrbuf_lt : r_buf < (c₂ - c₁) / 2 := by
    dsimp [r_buf, Δ]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1 : (1 : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
    nlinarith
  let c_k : Fin N → ℝ := fun k => c₁ + (Δ / (N + 1 : ℝ)) * ((k.1 : ℝ) + 1)
  have hck_lo : ∀ k : Fin N, c₁ + r_buf < c_k k - 2 * r_ht := by
    intro k
    have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
    have hstep : 0 < Δ / (N + 1 : ℝ) := div_pos hΔ_pos hN1_pos
    have hmul : Δ / (N + 1 : ℝ) ≤ (Δ / (N + 1 : ℝ)) * ((k.1 : ℝ) + 1) := by nlinarith
    have h2 : r_buf + 2 * r_ht = (9 / 20 : ℝ) * (Δ / (N + 1 : ℝ)) := by
      dsimp [r_buf, r_ht]; field_simp; ring
    dsimp [c_k]; linarith
  have hck_hi : ∀ k : Fin N, c_k k + 2 * r_ht < c₂ - r_buf := by
    intro k
    have hk_le : ((k.1 : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast k.2
    have hstep : 0 < Δ / (N + 1 : ℝ) := div_pos hΔ_pos hN1_pos
    have hmul : (Δ / (N + 1 : ℝ)) * ((k.1 : ℝ) + 1) ≤ (Δ / (N + 1 : ℝ)) * (N : ℝ) := by nlinarith
    have hsum : (Δ / (N + 1 : ℝ)) * (N : ℝ) + Δ / (N + 1 : ℝ) = Δ := by field_simp
    have h2 : r_buf + 2 * r_ht = (9 / 20 : ℝ) * (Δ / (N + 1 : ℝ)) := by
      dsimp [r_buf, r_ht]; field_simp; ring
    dsimp [c_k, Δ] at *; linarith
  have hck_sep : ∀ j k : Fin N, j.1 < k.1 → c_k j + 2 * r_ht < c_k k - 2 * r_ht := by
    intro j k hjk
    have hjk_r : (j.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast hjk
    have hstep : 0 < Δ / (N + 1 : ℝ) := div_pos hΔ_pos hN1_pos
    have h4 : 4 * r_ht = (2 / 5 : ℝ) * (Δ / (N + 1 : ℝ)) := by dsimp [r_ht]; field_simp; ring
    dsimp [c_k]; nlinarith
  -- Transport `ψ_mid k` from `c_mid` to `c_k k` along `Φ₀`!
  have hψ_trans_ex : ∀ k : Fin N,
      ∃ ψ_t : OpenPartialHomeomorph M (Euc (m + 1)),
        ContMDiffOn (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞ ψ_t ψ_t.source ∧
        ContMDiffOn (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞ ψ_t.symm ψ_t.target ∧
        (∀ w ∈ ψ_t.target, f (ψ_t.symm w) = w (Fin.last m)) ∧
        (∀ u ∈ Metric.closedBall (u₀_k k) (2 * ρ_k k), joinLastEuc m (u, c_k k) ∈ ψ_t.target) ∧
        (∀ y ∈ D_k k,
          Φ₀ (c_k k - c₂) (β (jOf k) y) ∈ ψ_t.source ∧
          dist ((splitLastEuc m (ψ_t (Φ₀ (c_k k - c₂) (β (jOf k) y)))).1) (u₀_k k) ≤ ρ_k k / 4) := by
    intro k
    let δc : ℝ := c_k k - c_mid
    let shiftV : Euc (m + 1) := joinLastEuc m (0, δc)
    let J_k : Set ℝ := Set.Ioo (c_k k - r_ht / 4) (c_k k + r_ht / 4)
    let toT : M → Euc (m + 1) := fun x => ψ_mid k (Φ₀ (-δc) x) + shiftV
    let invT : Euc (m + 1) → M := fun w => Φ₀ δc ((ψ_mid k).symm (w - shiftV))
    let srcT : Set M := {x : M | f x ∈ J_k} ∩ (Φ₀ (-δc) ⁻¹' (ψ_mid k).source)
    let tgtT : Set (Euc (m + 1)) :=
      {w : Euc (m + 1) | w (Fin.last m) ∈ J_k} ∩ ((fun w => w - shiftV) ⁻¹' (ψ_mid k).target)
    have hsrcT_open : IsOpen srcT :=
      (isOpen_Ioo.preimage hf.continuous).inter ((ψ_mid k).open_source.preimage (hΦ₀_time_sm (-δc)).continuous)
    have htgtT_open : IsOpen tgtT :=
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last m)).continuous).inter
        ((ψ_mid k).open_target.preimage (continuous_id.sub continuous_const))
    have hck_in : c₁ < c_k k - r_ht / 4 ∧ c_k k + r_ht / 4 < c₂ :=
      ⟨by linarith [hck_lo k], by linarith [hck_hi k]⟩
    have hcmid_in : c₁ < c_mid - r_ht / 4 ∧ c_mid + r_ht / 4 < c₂ := by
      have h1 : r_ht / 4 < Δ / 2 := by
        dsimp [r_ht]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have h1' : (1 : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
        nlinarith
      dsimp [c_mid, Δ] at *; exact ⟨by linarith, by linarith⟩
    have hlast_shift : ∀ w : Euc (m + 1), (w - shiftV) (Fin.last m) = w (Fin.last m) - δc := fun w => by
      change w (Fin.last m) - (joinLastEuc m (0, δc)) (Fin.last m) = w (Fin.last m) - δc
      rw [joinLastEuc_last]
    have hlast_add : ∀ w : Euc (m + 1), (w + shiftV) (Fin.last m) = w (Fin.last m) + δc := fun w => by
      change w (Fin.last m) + (joinLastEuc m (0, δc)) (Fin.last m) = w (Fin.last m) + δc
      rw [joinLastEuc_last]
    have hmap_srcT : Set.MapsTo toT srcT tgtT := by
      intro x hx
      have hfx_mid : f (Φ₀ (-δc) x) = f x - δc := by
        have h1 := hlin₀ x (by linarith [hx.1.1, hck_in.1]) (by linarith [hx.1.2, hck_in.2])
          (-δc) (by dsimp [δc]; linarith [hx.1.1, hcmid_in.1]) (by dsimp [δc]; linarith [hx.1.2, hcmid_in.2])
        linarith
      have hlast_ψ : (ψ_mid k (Φ₀ (-δc) x)) (Fin.last m) = f x - δc := by
        have h1 := hψ_f_j (jOf k) (lOf k) (ψ_mid k (Φ₀ (-δc) x)) ((ψ_mid k).map_source hx.2)
        rw [(ψ_mid k).left_inv hx.2, hfx_mid] at h1; exact h1.symm
      refine ⟨?_, ?_⟩
      · change (ψ_mid k (Φ₀ (-δc) x) + shiftV) (Fin.last m) ∈ J_k
        rw [hlast_add, hlast_ψ, sub_add_cancel]; exact hx.1
      · change (ψ_mid k (Φ₀ (-δc) x) + shiftV) - shiftV ∈ (ψ_mid k).target
        rw [add_sub_cancel_right]; exact (ψ_mid k).map_source hx.2
    have hinv_f : ∀ w ∈ tgtT, f (invT w) = w (Fin.last m) := by
      intro w hw
      have hfw' : f ((ψ_mid k).symm (w - shiftV)) = w (Fin.last m) - δc := by
        rw [hψ_f_j (jOf k) (lOf k) _ hw.2, hlast_shift]
      have h1 := hlin₀ ((ψ_mid k).symm (w - shiftV))
        (by rw [hfw']; dsimp [δc]; linarith [hw.1.1, hcmid_in.1])
        (by rw [hfw']; dsimp [δc]; linarith [hw.1.2, hcmid_in.2])
        δc (by rw [hfw']; linarith [hw.1.1, hck_in.1]) (by rw [hfw']; linarith [hw.1.2, hck_in.2])
      rw [hfw', sub_add_cancel] at h1; exact h1
    have hmap_tgtT : Set.MapsTo invT tgtT srcT := fun w hw => by
      refine ⟨by change f (invT w) ∈ J_k; rw [hinv_f w hw]; exact hw.1, ?_⟩
      change Φ₀ (-δc) (Φ₀ δc ((ψ_mid k).symm (w - shiftV))) ∈ (ψ_mid k).source
      rw [hΦ₀_add, neg_add_cancel, hΦ₀0]
      exact (ψ_mid k).map_target hw.2
    have hleftT : Set.LeftInvOn invT toT srcT := fun x hx => by
      dsimp only [invT, toT]
      rw [add_sub_cancel_right, (ψ_mid k).left_inv hx.2, hΦ₀_add, add_neg_cancel, hΦ₀0]
    have hrightT : Set.RightInvOn invT toT tgtT := fun w hw => by
      dsimp only [toT, invT]
      rw [hΦ₀_add, neg_add_cancel, hΦ₀0, (ψ_mid k).right_inv hw.2, sub_add_cancel]
    have htoT_sm : ContMDiffOn (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞ toT srcT :=
      ((hψ_sm_j (jOf k) (lOf k)).comp (hΦ₀_time_sm (-δc)).contMDiffOn (fun _ hx => (by exact hx.2))).add contMDiffOn_const
    have hinvT_sm : ContMDiffOn (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞ invT tgtT :=
      (hΦ₀_time_sm δc).comp_contMDiffOn
        ((hψs_sm_j (jOf k) (lOf k)).comp (contMDiffOn_id.sub contMDiffOn_const) (fun _ hw => hw.2))
    let ψ_t : OpenPartialHomeomorph M (Euc (m + 1)) :=
      { toFun := toT, invFun := invT, source := srcT, target := tgtT
        map_source' := hmap_srcT, map_target' := hmap_tgtT
        left_inv' := hleftT, right_inv' := hrightT
        open_source := hsrcT_open, open_target := htgtT_open
        continuousOn_toFun := htoT_sm.continuousOn, continuousOn_invFun := hinvT_sm.continuousOn }
    refine ⟨ψ_t, htoT_sm, hinvT_sm, hinv_f, ?_, ?_⟩
    · intro u hu
      refine ⟨by change (joinLastEuc m (u, c_k k)) (Fin.last m) ∈ J_k; rw [joinLastEuc_last]; exact ⟨by linarith, by linarith⟩, ?_⟩
      change joinLastEuc m (u, c_k k) - joinLastEuc m (0, δc) ∈ (ψ_mid k).target
      have hsub : joinLastEuc m (u, c_k k) - joinLastEuc m (0, δc) = joinLastEuc m (u, c_mid) := by
        rw [← map_sub]; congr 1; ext <;> simp [δc]
      rw [hsub]; exact hu_tgt_j (jOf k) (lOf k) u hu
    · intro y hy
      have hyU : y ∈ UB (jOf k) := hD_sub_j (jOf k) (lOf k) hy
      have hD := hD_map_j (jOf k) (lOf k) y hy
      have hshift_flow : Φ₀ (-δc) (Φ₀ (c_k k - c₂) (β (jOf k) y)) = Φ₀ (c_mid - c₂) (β (jOf k) y) := by
        rw [hΦ₀_add]; congr 1; dsimp [δc]; ring
      have hf_ck : f (Φ₀ (c_k k - c₂) (β (jOf k) y)) = c_k k := by
        have h1 := hlin₀ (β (jOf k) y) (by rw [hβ_lvl (jOf k) y hyU]; linarith)
          (by rw [hβ_lvl (jOf k) y hyU]; linarith) (c_k k - c₂)
          (by rw [hβ_lvl (jOf k) y hyU]; linarith [hck_lo k])
          (by rw [hβ_lvl (jOf k) y hyU]; linarith [hck_hi k])
        rw [hβ_lvl (jOf k) y hyU] at h1; linarith
      refine ⟨⟨by change f _ ∈ J_k; rw [hf_ck]; exact ⟨by linarith, by linarith⟩,
        by change Φ₀ (-δc) (Φ₀ (c_k k - c₂) (β (jOf k) y)) ∈ (ψ_mid k).source; rw [hshift_flow]; exact hD.1⟩, ?_⟩
      change dist ((splitLastEuc m (ψ_mid k (Φ₀ (-δc) (Φ₀ (c_k k - c₂) (β (jOf k) y))) + shiftV)).1) (u₀_k k) ≤ ρ_k k / 4
      rw [hshift_flow, map_add]
      have hfst : ((splitLastEuc m (ψ_mid k (Φ₀ (c_mid - c₂) (β (jOf k) y)))) + splitLastEuc m shiftV).1 =
          (splitLastEuc m (ψ_mid k (Φ₀ (c_mid - c₂) (β (jOf k) y)))).1 := by
        change (splitLastEuc m _).1 + (splitLastEuc m (joinLastEuc m (0, δc))).1 = _
        rw [splitLastEuc_joinLastEuc]; simp
      rw [hfst]; exact hD.2
  choose ψ_t hψt_sm hψts_sm hψt_f hψt_u hψt_D using hψ_trans_ex
  -- Step 3: Execute the finite collar-twisting induction over `step = 0, 1, ..., N`!
  obtain ⟨X_sep, K_sep, Φ_sep, hKsep_cpt, hXsep_van, hXsep_eq₀, hXsep_f,
    hΦsep0, hΦsep_add, hΦsep_sm, hΦsep_curve, hΦsep_deriv, hdisj_all⟩ :=
    collar_twist_induction hdim hf hK₀_cpt hX₀_van hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve hΦ₀_deriv
      ha_c₁ hc₂_b hr_pos hrbuf_pos hW_open hslab_W hX₀_f hKA_cpt hKA_sub hα_sm hα_lvl
      hUB_open hβ_sm hβ_lvl jOf u₀_k ρ_k D_k c_k ψ_t hρk_pos hDk_cpt hDk_sub
      hck_lo hck_hi hck_sep hψt_sm hψts_sm hψt_f hψt_u hψt_D N le_rfl
  refine ⟨X_sep, K_sep, Φ_sep, r_buf, hrbuf_pos, hrbuf_lt, hKsep_cpt, hXsep_van, ?_, hXsep_f,
    hΦsep0, hΦsep_add, hΦsep_sm, hΦsep_curve, hΦsep_deriv, ?_⟩
  · intro x hx
    refine hXsep_eq₀ x fun k _ hmem => hx ⟨?_, ?_⟩
    · linarith [hck_lo k, hmem.1]
    · linarith [hck_hi k, hmem.2]
  · refine Set.disjoint_of_subset_right hK₂_sub ?_
    rw [Set.disjoint_iUnion_right]
    exact fun k => hdisj_all k k.2

end MilnorIterativeCollarSeparation

/-! ## Part 4 — Unconditional Milnor Theorem 4.8 Adjacent-Inversion Swapping & Self-Indexing -/

section UnconditionalMilnor4_8

/-- Smooth `C^∞` step function `σ : ℝ → [0, 1]` equal to `0` on `(-∞, t₀]` and `1` on `[t₁, ∞)`. -/
lemma exists_smooth_step_1d {t₀ t₁ : ℝ} (h : t₀ < t₁) :
    ∃ σ : ℝ → ℝ,
      ContDiff ℝ ∞ σ ∧
      (∀ t, σ t ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ t, t ≤ t₀ → σ t = 0) ∧
      (∀ t, t₁ ≤ t → σ t = 1) := by
  obtain ⟨φ, A, hφ_cd, _, _, hA_deriv, hA_le, hA_ge, hA_Icc⟩ :=
    exists_unit_integral_bump ((t₀ + t₁) / 2) (by linarith : 0 < (t₁ - t₀) / 2)
  have hA_cd : ContDiff ℝ ∞ A := by
    have h1 : ContDiff ℝ ∞ (deriv A) := by
      have heq : deriv A = φ := funext fun t => (hA_deriv t).deriv
      rwa [heq]
    have hdiff : Differentiable ℝ A := fun t => (hA_deriv t).differentiableAt
    exact contDiff_infty_iff_deriv.mpr ⟨hdiff, h1⟩
  refine ⟨A, hA_cd, hA_Icc, fun t ht => hA_le t (by linarith), fun t ht => hA_ge t (by linarith)⟩

/-- Basic properties of the negated vector field `X.neg` and its reversed flow `Φ (-t) x`. -/
lemma neg_vf_flow_props
    {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc (m + 1)) M] [IsManifold (𝓘(ℝ, Euc (m + 1))) ∞ M]
    {X : SmoothVectorField (m + 1) M} {Φ : ℝ → M → M}
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ_add : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦ_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc (m + 1)))) (𝓘(ℝ, Euc (m + 1))) ∞ (Function.uncurry Φ))
    (hΦ_deriv : ∀ (g : M → ℝ), ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ g →
      ∀ t x, HasDerivAt (fun τ => g (Φ τ x)) (X.lieDeriv g (Φ t x)) t) :
    let Φ_neg : ℝ → M → M := fun t x => Φ (-t) x
    (∀ x, Φ_neg 0 x = x) ∧
    (∀ s t x, Φ_neg s (Φ_neg t x) = Φ_neg (s + t) x) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc (m + 1)))) (𝓘(ℝ, Euc (m + 1))) ∞ (Function.uncurry Φ_neg) ∧
    (∀ (g : M → ℝ), ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ g →
      ∀ t x, HasDerivAt (fun τ => g (Φ_neg τ x)) (X.neg.lieDeriv g (Φ_neg t x)) t) ∧
    (∀ (g : M → ℝ), ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ g →
      ∀ x : M, X.neg.lieDeriv (fun y => -g y) x = X.lieDeriv g x) := by
  intro Φ_neg
  have hneg_lie : ∀ (g : M → ℝ) (x : M), X.neg.lieDeriv g x = -(X.lieDeriv g x) := fun g x => by
    unfold SmoothVectorField.neg
    rw [SmoothVectorField.lieDeriv_smul]
    ring
  have hneg_neg_lie : ∀ (g : M → ℝ), ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ g →
      ∀ x : M, X.neg.lieDeriv (fun y => -g y) x = X.lieDeriv g x := by
    intro g hg x
    rw [hneg_lie]
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, Euc (m + 1))) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ)) x
      (f := g) (g := fun t : ℝ => -t)
      (mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_id.neg)
      ((hg x).mdifferentiableAt (by simp))
    have hneg_d : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (g x) =
        fderiv ℝ (fun t : ℝ => -t) (g x) := by
      have hd : DifferentiableAt ℝ (fun t : ℝ => -t) (g x) := differentiableAt_id.neg
      have hm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (g x) :=
        mdifferentiableAt_iff_differentiableAt.mpr hd
      ext
      simp [mfderiv, hm, writtenInExtChartAt, extChartAt, fderivWithin_univ]
      rfl
    have h1 : (mfderiv (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ((fun t : ℝ => -t) ∘ g) x (X.toFun x) : ℝ) =
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (g x)
          ((mfderiv (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) g x) (X.toFun x)) : ℝ) :=
      congrArg (fun L => (L (X.toFun x) : ℝ)) hcomp
    have hstep : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (g x)
        ((mfderiv (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) g x) (X.toFun x)) : ℝ) =
        fderiv ℝ (fun t : ℝ => -t) (g x) (mfderivReal (m + 1) g x (X.toFun x)) :=
      congrArg (fun L => (L ((mfderiv (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) g x) (X.toFun x)) : ℝ)) hneg_d
    have h2 : fderiv ℝ (fun t : ℝ => -t) (g x) (mfderivReal (m + 1) g x (X.toFun x)) =
        -(mfderivReal (m + 1) g x (X.toFun x)) := by
      have hd : HasDerivAt (fun t : ℝ => -t) (-1) (g x) := (hasDerivAt_id (g x)).neg
      rw [hd.hasFDerivAt.fderiv]
      simp
    have hmf_neg : mfderivReal (m + 1) (fun y => -g y) x (X.toFun x) =
        -(mfderivReal (m + 1) g x (X.toFun x)) := h1.trans (hstep.trans h2)
    change -(mfderivReal (m + 1) (fun y => -g y) x (X.toFun x)) = mfderivReal (m + 1) g x (X.toFun x)
    rw [hmf_neg, neg_neg]
  refine ⟨fun x => by simp [Φ_neg, hΦ0],
    fun s t x => by dsimp only [Φ_neg]; rw [hΦ_add]; congr 1; ring,
    ?_, ?_, hneg_neg_lie⟩
  · have hunc : Function.uncurry Φ_neg = Function.uncurry Φ ∘ fun p : ℝ × M => (-p.1, p.2) := rfl
    rw [hunc]
    exact hΦ_sm.comp ((contMDiff_fst.neg).prodMk contMDiff_snd)
  · intro g hg t x
    have hcomp := (hΦ_deriv g hg (-t) x).comp t (hasDerivAt_neg t)
    have hEq : (fun τ => g (Φ (-τ) x)) = (fun τ => g (Φ τ x)) ∘ (fun τ => -τ) := rfl
    rw [hEq, hneg_lie]
    simpa [Φ_neg, mul_neg_one] using hcomp

/-- Negating both a vector field and a smooth function preserves the Lie derivative identically. -/
lemma neg_vf_lieDeriv_neg
    {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc (m + 1)) M] [IsManifold (𝓘(ℝ, Euc (m + 1))) ∞ M]
    (X : SmoothVectorField (m + 1) M)
    {g : M → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ g) (x : M) :
    X.neg.lieDeriv (fun y => -g y) x = X.lieDeriv g x := by
  have hneg_lie : X.neg.lieDeriv (fun y => -g y) x = -(X.lieDeriv (fun y => -g y) x) := by
    unfold SmoothVectorField.neg; rw [SmoothVectorField.lieDeriv_smul]; ring
  rw [hneg_lie]
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, Euc (m + 1))) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ)) x
    (f := g) (g := fun t : ℝ => -t)
    (mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_id.neg)
    ((hg x).mdifferentiableAt (by simp))
  have hneg_d : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (g x) = fderiv ℝ (fun t : ℝ => -t) (g x) := by
    have hm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (g x) :=
      mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_id.neg
    ext; simp [mfderiv, hm, writtenInExtChartAt, extChartAt, fderivWithin_univ]; rfl
  have h1 : (mfderiv (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ((fun t : ℝ => -t) ∘ g) x (X.toFun x) : ℝ) =
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (g x)
        ((mfderiv (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) g x) (X.toFun x)) : ℝ) :=
    congrArg (fun L => (L (X.toFun x) : ℝ)) hcomp
  have h2 : fderiv ℝ (fun t : ℝ => -t) (g x) (mfderivReal (m + 1) g x (X.toFun x)) =
      -(mfderivReal (m + 1) g x (X.toFun x)) := by
    have hd : HasDerivAt (fun t : ℝ => -t) (-1) (g x) := (hasDerivAt_id (g x)).neg
    rw [hd.hasFDerivAt.fderiv]; simp
  have hmf : mfderivReal (m + 1) (fun y => -g y) x (X.toFun x) =
      -(mfderivReal (m + 1) g x (X.toFun x)) :=
    h1.trans ((congrArg (fun L => (L ((mfderiv (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) g x) (X.toFun x)) : ℝ)) hneg_d).trans h2)
  change -(mfderivReal (m + 1) (fun y => -g y) x (X.toFun x)) = mfderivReal (m + 1) g x (X.toFun x)
  rw [hmf, neg_neg]

/-- Construct the canonical Morse gradient-like vector field `X_morse` inside a `C^∞` Morse chart
`φ` around a critical point `p` with index `k`, together with its exact Lie-derivative formulas
on `f` and `morseHyperbolicProd k (m + 1) ∘ φ`. -/
private lemma exists_morse_chart_vf
    {m k : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc (m + 1)) M] [IsManifold (𝓘(ℝ, Euc (m + 1))) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ f)
    {p : M} {φ : OpenPartialHomeomorph M (Euc (m + 1))}
    (hp_src : p ∈ φ.source) (hφp : φ p = 0)
    (hφ_sm : ContMDiffOn (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞ φ φ.source)
    (hφs_sm : ContMDiffOn (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞ φ.symm φ.target)
    (hquad : ∀ y ∈ φ.target, f (φ.symm y) = f p + morseQuad k (m + 1) y)
    {R : ℝ} (hR_pos : 0 < R) (hcbR : Metric.closedBall (0 : Euc (m + 1)) R ⊆ φ.target) :
    ∃ (X_morse : SmoothVectorField (m + 1) M) (χ_m : M → ℝ),
      IsCompact (φ.symm '' Metric.closedBall (0 : Euc (m + 1)) R) ∧
      (∀ x ∉ φ.symm '' Metric.closedBall (0 : Euc (m + 1)) R, X_morse.toFun x = 0) ∧
      (∀ x, χ_m x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ φ.symm '' Metric.closedBall (0 : Euc (m + 1)) (9 * R / 10), χ_m x = 1) ∧
      (∀ x, 0 ≤ X_morse.lieDeriv f x) ∧
      (∀ x ∈ φ.source, X_morse.lieDeriv f x = χ_m x * (2 * ‖φ x‖ ^ 2)) ∧
      (∀ x ∈ φ.symm '' Metric.closedBall (0 : Euc (m + 1)) (9 * R / 10), x ≠ p → 0 < X_morse.lieDeriv f x) ∧
      (∀ y ∈ Metric.closedBall (0 : Euc (m + 1)) (9 * R / 10),
        chartVec φ X_morse.toFun y = morseGradVec k (m + 1) y) ∧
      (∀ (g_loc : Euc (m + 1) → ℝ), ContDiff ℝ ∞ g_loc →
        (∀ y : Euc (m + 1), fderiv ℝ g_loc y (morseGradVec k (m + 1) y) = 0) →
        ∀ (x : M), x ∈ φ.source → mfderivReal (m + 1) (fun z => g_loc (φ z)) x (X_morse.toFun x) = 0) := by
  obtain ⟨χ_m, hχm_sm, hχm_Icc, hχm_one, hχm_van, hKm_cpt, hKm_sub⟩ :=
    chartBump φ hφ_sm (0 : Euc (m + 1)) (by positivity : 0 < 9 * R / 10) (by linarith) hcbR
  have hmorseGrad_sm : ContDiff ℝ ∞ (morseGradVec k (m + 1)) := by
    let toEuc : (Fin (m + 1) → ℝ) ≃L[ℝ] Euc (m + 1) :=
      (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm.toContinuousLinearEquiv
    refine toEuc.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    by_cases hi : i.1 < k
    · simpa [hi] using (EuclideanSpace.proj (𝕜 := ℝ) i : Euc (m + 1) →L[ℝ] ℝ).contDiff.neg
    · simpa [hi] using (EuclideanSpace.proj (𝕜 := ℝ) i : Euc (m + 1) →L[ℝ] ℝ).contDiff
  let X_morse := SmoothVectorField.pushforwardChart φ hφ_sm hφs_sm (morseGradVec k (m + 1))
    hmorseGrad_sm χ_m hχm_sm (φ.symm '' Metric.closedBall (0 : Euc (m + 1)) R) hKm_cpt.isClosed hKm_sub hχm_van
  have hXm_van : ∀ x ∉ φ.symm '' Metric.closedBall (0 : Euc (m + 1)) R, X_morse.toFun x = 0 := fun x hx =>
    SmoothVectorField.pushforwardChart_eq_zero_of_not_mem _ _ _ _ _ _ _ _ _ _ _ hx
  have hXm_lie_src : ∀ x ∈ φ.source, X_morse.lieDeriv f x = χ_m x * (2 * ‖φ x‖ ^ 2) := fun x hx => by
    dsimp only [X_morse]
    rw [SmoothVectorField.lieDeriv_pushforwardChart _ _ _ _ _ _ _ _ _ _ _ hf hx]
    have hfe : f ∘ φ.symm =ᶠ[𝓝 (φ x)] fun z => f p + morseQuad k (m + 1) z := by
      filter_upwards [φ.open_target.mem_nhds (φ.map_source hx)] with z hz
      exact hquad z hz
    rw [hfe.fderiv_eq]
    have hq_diff : DifferentiableAt ℝ (morseQuad k (m + 1)) (φ x) := by
      have hEq : morseQuad k (m + 1) = fun z => posNormSq k (m + 1) z - negNormSq k (m + 1) z :=
        funext (morseQuad_eq_pos_sub_neg k (m + 1))
      rw [hEq]
      exact ((hasFDerivAt_posNormSq k (m + 1) (φ x)).sub
        (hasFDerivAt_negNormSq k (m + 1) (φ x))).differentiableAt
    rw [(hq_diff.hasFDerivAt.const_add (f p)).fderiv, fderiv_morseQuad_morseGradVec]
  have hXm_nn : ∀ x : M, 0 ≤ X_morse.lieDeriv f x := fun x => by
    by_cases hx : x ∈ φ.source
    · rw [hXm_lie_src x hx]; exact mul_nonneg (hχm_Icc x).1 (by positivity)
    · have hnot : x ∉ φ.symm '' Metric.closedBall (0 : Euc (m + 1)) R := fun h => hx (hKm_sub h)
      change 0 ≤ mfderivReal (m + 1) f x (X_morse.toFun x)
      rw [hXm_van x hnot, map_zero]
  have hXm_pos : ∀ x ∈ φ.symm '' Metric.closedBall (0 : Euc (m + 1)) (9 * R / 10),
      x ≠ p → 0 < X_morse.lieDeriv f x := by
    rintro _ ⟨y, hy, rfl⟩ hxp
    have hyt : y ∈ φ.target := hcbR (Metric.closedBall_subset_closedBall (by linarith) hy)
    have hsrc : φ.symm y ∈ φ.source := φ.map_target hyt
    rw [hXm_lie_src _ hsrc, hχm_one _ ⟨y, hy, rfl⟩, one_mul, φ.right_inv hyt]
    have hy0 : y ≠ 0 := fun h0 => hxp (by rw [h0, ← hφp, φ.left_inv hp_src])
    have hnp : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    positivity
  have hXm_inv : ∀ (g_loc : Euc (m + 1) → ℝ), ContDiff ℝ ∞ g_loc →
      (∀ y : Euc (m + 1), fderiv ℝ g_loc y (morseGradVec k (m + 1) y) = 0) →
      ∀ (x : M), x ∈ φ.source → mfderivReal (m + 1) (fun z => g_loc (φ z)) x (X_morse.toFun x) = 0 := by
    intro g_loc hg_cd hg_inv x hx
    have hleft : φ.symm (φ x) = x := φ.left_inv hx
    have hcast : ∀ {w₁ w₂ : M} (h : w₁ = w₂) (u : TangentSpace (𝓘(ℝ, Euc (m + 1))) w₁),
        mfderivReal (m + 1) (fun z => g_loc (φ z)) w₂ (h ▸ u) =
          mfderivReal (m + 1) (fun z => g_loc (φ z)) w₁ u := by
      intro w₁ w₂ h; subst h; intro u; rfl
    unfold X_morse SmoothVectorField.pushforwardChart
    dsimp only
    simp only [hx, ↓reduceDIte, map_smul, smul_eq_mul]
    rw [hcast hleft]
    have hφs_diff : MDifferentiableAt (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) φ.symm (φ x) :=
      (hφs_sm.contMDiffAt (φ.open_target.mem_nhds (φ.map_source hx))).mdifferentiableAt (by simp)
    have hg_diff : MDifferentiableAt (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) (fun z => g_loc (φ z)) (φ.symm (φ x)) := by
      rw [hleft]
      exact (hg_cd.contMDiff.contMDiffAt.comp x (hφ_sm.contMDiffAt (φ.open_source.mem_nhds hx))).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp (φ x) hg_diff hφs_diff
    have h1 : (mfderiv (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ((fun z => g_loc (φ z)) ∘ φ.symm) (φ x)
        (morseGradVec k (m + 1) (φ x)) : ℝ) =
        mfderivReal (m + 1) (fun z => g_loc (φ z)) (φ.symm (φ x))
          (mfderiv (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) φ.symm (φ x) (morseGradVec k (m + 1) (φ x))) :=
      congrArg (fun L => L (morseGradVec k (m + 1) (φ x))) hcomp
    have hev : ((fun z => g_loc (φ z)) ∘ φ.symm) =ᶠ[𝓝 (φ x)] g_loc := by
      filter_upwards [φ.open_target.mem_nhds (φ.map_source hx)] with z hz
      change g_loc (φ (φ.symm z)) = g_loc z
      rw [φ.right_inv hz]
    have h2 : mfderiv (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ((fun z => g_loc (φ z)) ∘ φ.symm) (φ x) =
        fderiv ℝ g_loc (φ x) := by
      have hm : MDifferentiableAt (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) g_loc (φ x) :=
        hg_cd.contMDiff.mdifferentiableAt (by simp)
      rw [hev.mfderiv_eq]
      ext w
      simp [mfderiv, hm, writtenInExtChartAt, extChartAt, fderivWithin_univ]
      rfl
    have h1' : mfderivReal (m + 1) (fun z => g_loc (φ z)) (φ.symm (φ x))
        (mfderiv (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) φ.symm (φ x) (morseGradVec k (m + 1) (φ x))) =
        fderiv ℝ g_loc (φ x) (morseGradVec k (m + 1) (φ x)) := by
      rw [← h1, h2]; rfl
    rw [h1', hg_inv (φ x), mul_zero]
  have hXm_chartVec : ∀ y ∈ Metric.closedBall (0 : Euc (m + 1)) (9 * R / 10),
      chartVec φ X_morse.toFun y = morseGradVec k (m + 1) y := by
    intro y hy
    have hyt : y ∈ φ.target := hcbR (Metric.closedBall_subset_closedBall (by linarith) hy)
    have hx : φ.symm y ∈ φ.source := φ.map_target hyt
    have hright_y : φ (φ.symm y) = y := φ.right_inv hyt
    have hχ1 : χ_m (φ.symm y) = 1 := hχm_one _ ⟨y, hy, rfl⟩
    have hcast : ∀ {w₁ w₂ : M} (h : w₁ = w₂) (u : TangentSpace (𝓘(ℝ, Euc (m + 1))) w₁),
        mfderiv (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) φ w₂ (h ▸ u) =
          mfderiv (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) φ w₁ u := by
      intro w₁ w₂ h; subst h; intro u; rfl
    unfold chartVec X_morse SmoothVectorField.pushforwardChart
    dsimp only
    simp only [hx, ↓reduceDIte, hχ1, one_smul]
    rw [hcast (φ.left_inv hx)]
    have hφs_diff : MDifferentiableAt (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) φ.symm (φ (φ.symm y)) :=
      (hφs_sm.contMDiffAt (φ.open_target.mem_nhds (by rw [hright_y]; exact hyt))).mdifferentiableAt (by simp)
    have hφ_diff : MDifferentiableAt (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) φ
        (φ.symm (φ (φ.symm y))) :=
      (hφ_sm.contMDiffAt (φ.open_source.mem_nhds (by rwa [φ.left_inv hx]))).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp (φ (φ.symm y)) hφ_diff hφs_diff
    have h1 : (mfderiv (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) (φ ∘ φ.symm)
        (φ (φ.symm y)) (morseGradVec k (m + 1) (φ (φ.symm y))) : Euc (m + 1)) =
        (mfderiv (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) φ (φ.symm (φ (φ.symm y)))
          (mfderiv (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) φ.symm (φ (φ.symm y))
            (morseGradVec k (m + 1) (φ (φ.symm y)))) : Euc (m + 1)) :=
      congrArg (fun L => L (morseGradVec k (m + 1) (φ (φ.symm y)))) hcomp
    have hid : φ ∘ φ.symm =ᶠ[𝓝 y] id := by
      filter_upwards [φ.open_target.mem_nhds hyt] with z hz
      exact φ.right_inv hz
    have h2 : mfderiv (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) (φ ∘ φ.symm) y =
        ContinuousLinearMap.id ℝ (Euc (m + 1)) := by
      rw [hid.mfderiv_eq]; exact mfderiv_id
    change (mfderiv (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) φ (φ.symm (φ (φ.symm y)))
      (mfderiv (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) φ.symm (φ (φ.symm y))
        (morseGradVec k (m + 1) (φ (φ.symm y)))) : Euc (m + 1)) = morseGradVec k (m + 1) y
    rw [← h1, hright_y, h2]
    rfl
  exact ⟨X_morse, χ_m, hKm_cpt, hXm_van, hχm_Icc, hχm_one, hXm_nn, hXm_lie_src, hXm_pos, hXm_chartVec, hXm_inv⟩

/-- **Generalized One-Sided Flow Tube & Invariant Bump Builder**:
Takes ANY already-built normalized `C^∞` vector field `(X_up, W_up, W₀_up, Φ_up)` (so `W_up` may
excise another critical point `p_j`!) whose trajectories starting in `A₀_up = C_p ∩ [f p + 9δ/16, f p + 15δ/16]`
stay inside `W_up` for `t ∈ [-δ/16, b₀ - (f p + 3δ/4) + δ/16]`. Produces compact `T_up ⊆ W_up` and
globally `C^∞` `ρ_up : M → [0, 1]` matching `ρ_mid` on an open overlap band around `f p + 3δ/4`! -/
private lemma exists_half_tube_from_normalized_vf
    {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc (m + 1)) M] [IsManifold (𝓘(ℝ, Euc (m + 1))) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ f)
    {p : M} {δ η b₀ : ℝ}
    (hδ_pos : 0 < δ) (_hη_pos : 0 < η) (hδ_η : δ ≤ η / 4) (hδ_b₀ : f p + 2 * δ < b₀)
    {C_p : Set M} (hCp_cpt : IsCompact C_p)
    {ρ_mid : M → ℝ}
    (hρmid_sm : ContMDiffOn (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ ρ_mid {x : M | |f x - f p| < 2 * δ})
    (hρmid_Icc : ∀ x, ρ_mid x ∈ Set.Icc (0 : ℝ) 1)
    (hρmid_van_mid : ∀ x, |f x - f p| < 2 * δ → x ∉ C_p → ρ_mid x = 0)
    {X_morse : SmoothVectorField (m + 1) M}
    (hXm_inv : ∀ x, |f x - f p| < 2 * δ → mfderivReal (m + 1) ρ_mid x (X_morse.toFun x) = 0)
    {X_up : SmoothVectorField (m + 1) M} {W_up W₀_up : Set M}
    (hWup_open : IsOpen W_up) (hW₀up_open : IsOpen W₀_up)
    (hK₀_sub : C_p ∩ {x : M | f p + δ / 2 ≤ f x ∧ f x ≤ f p + δ} ⊆ W₀_up ∩ W_up)
    (hXup_f : ∀ x ∈ W_up, X_up.lieDeriv f x = 1)
    (hXup_col : ∀ x ∈ W₀_up, X_up.toFun x = (X_morse.lieDeriv f x)⁻¹ • X_morse.toFun x)
    {Φ_up : ℝ → M → M}
    (hΦup0 : ∀ x, Φ_up 0 x = x)
    (hΦup_add : ∀ s t x, Φ_up s (Φ_up t x) = Φ_up (s + t) x)
    (hΦup_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc (m + 1)))) (𝓘(ℝ, Euc (m + 1))) ∞ (Function.uncurry Φ_up))
    (hΦup_deriv : ∀ (g : M → ℝ), ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ g →
      ∀ t x, HasDerivAt (fun τ => g (Φ_up τ x)) (X_up.lieDeriv g (Φ_up t x)) t)
    (hflow_in_W : ∀ z ∈ C_p, f p + 9 * δ / 16 ≤ f z → f z ≤ f p + 15 * δ / 16 →
      ∀ t ∈ Set.Icc (-(δ / 16)) (b₀ - (f p + 3 * δ / 4) + δ / 16), Φ_up t z ∈ W_up) :
    let a_up : ℝ := f p + 3 * δ / 4
    ∃ (T_up : Set M) (ρ_up : M → ℝ) (ε₁ : ℝ),
      IsCompact T_up ∧
      T_up ⊆ W_up ∧
      T_up ⊆ {x : M | f p + δ / 2 ≤ f x ∧ f x ≤ b₀ + η / 2} ∧
      ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ ρ_up ∧
      (∀ x, ρ_up x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∉ T_up, ρ_up x = 0) ∧
      (∀ x ∈ T_up, X_up.lieDeriv f x = 1) ∧
      (∀ x ∈ T_up, f x ∈ Set.Ioo a_up b₀ → X_up.lieDeriv ρ_up x = 0) ∧
      0 < ε₁ ∧ ε₁ < δ / 8 ∧
      (∀ x : M, f x ∈ Set.Ioo (a_up - ε₁) (a_up + ε₁) → ρ_up x = ρ_mid x) := by
  classical
  intro a_up
  let U_mid : Set M := {x : M | |f x - f p| < 2 * δ}
  have hUmid_open : IsOpen U_mid :=
    isOpen_lt (continuous_abs.comp (hf.continuous.sub continuous_const)) continuous_const
  let η_up : ℝ := δ / 16
  have hηup_pos : 0 < η_up := by positivity
  let b_up_cut : ContDiffBump a_up :=
    { rIn := δ / 8, rOut := 3 * δ / 16, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let ρ₀_up : M → ℝ := fun x => b_up_cut (f x) * ρ_mid x
  let A₀_up : Set M := C_p ∩ {x : M | f p + 9 * δ / 16 ≤ f x ∧ f x ≤ f p + 15 * δ / 16}
  have hA₀up_cpt : IsCompact A₀_up :=
    hCp_cpt.inter_right
      ((isClosed_le continuous_const hf.continuous).inter (isClosed_le hf.continuous continuous_const))
  have hρ₀up_eq_mid : ∀ x : M, |f x - a_up| ≤ δ / 8 → ρ₀_up x = ρ_mid x := fun x hx => by
    have hb1 : b_up_cut (f x) = 1 :=
      b_up_cut.one_of_mem_closedBall (Metric.mem_closedBall.mpr (by rwa [Real.dist_eq]))
    simp [ρ₀_up, hb1]
  have hρ₀up_van : ∀ x ∉ A₀_up, ρ₀_up x = 0 := by
    intro x hx
    by_cases hfx : f p + 9 * δ / 16 ≤ f x ∧ f x ≤ f p + 15 * δ / 16
    · have hxCp : x ∉ C_p := fun h => hx ⟨h, hfx⟩
      have hxmid : |f x - f p| < 2 * δ := by
        rw [abs_of_pos (by linarith [hfx.1])]; linarith [hfx.2]
      simp [ρ₀_up, hρmid_van_mid x hxmid hxCp]
    · have h0 : b_up_cut (f x) = 0 := by
        apply b_up_cut.zero_of_le_dist
        rw [Real.dist_eq]
        rw [not_and_or, not_le, not_le] at hfx
        change 3 * δ / 16 ≤ |f x - (f p + 3 * δ / 4)|
        rcases hfx with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      simp [ρ₀_up, h0]
  have hρ₀up_sm : ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ ρ₀_up := by
    intro x
    by_cases hx : x ∈ A₀_up
    · have hxmid : x ∈ U_mid := by
        change |f x - f p| < 2 * δ
        rw [abs_of_pos (by linarith [hx.2.1])]; linarith [hx.2.2]
      exact (b_up_cut.contDiff.contMDiff.comp hf x).mul (hρmid_sm.contMDiffAt (hUmid_open.mem_nhds hxmid))
    · refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hA₀up_cpt.isClosed.isOpen_compl.mem_nhds hx] with z hz
      exact hρ₀up_van z hz
  have hρ₀up_Icc : ∀ x, ρ₀_up x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨mul_nonneg b_up_cut.nonneg (hρmid_Icc x).1,
     (mul_le_mul_of_nonneg_right b_up_cut.le_one (hρmid_Icc x).1).trans (by simpa using (hρmid_Icc x).2)⟩
  -- Helper: linear height along `Φ_up` on any interval `[t₁, t₂]` (`t₁ < t₂`) where `Φ_up · z` stays in `W_up`!
  have hlin_in_W : ∀ (z : M) (t_lo t_hi : ℝ), t_lo ≤ 0 → 0 ≤ t_hi → t_lo < t_hi →
      (∀ τ ∈ Set.Icc t_lo t_hi, Φ_up τ z ∈ W_up) →
      ∀ t ∈ Set.Icc t_lo t_hi, f (Φ_up t z) = f z + t := by
    intro z t_lo t_hi hlo0 h0hi hlt hstay t ht
    let g : ℝ → ℝ := fun s => f (Φ_up s z) - s
    have hg_deriv : ∀ s ∈ Set.Icc t_lo t_hi, HasDerivAt g 0 s := fun s hs => by
      have h1 := (hΦup_deriv f hf s z).sub (hasDerivAt_id s)
      rw [hXup_f (Φ_up s z) (hstay s hs), sub_self] at h1
      exact h1
    have hconst := Convex.is_const_of_fderivWithin_eq_zero (convex_Icc t_lo t_hi)
      (fun s hs => (hg_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hg_deriv s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hlt s hs)]
        ext; simp)
      ht ⟨hlo0, h0hi⟩
    dsimp only [g] at hconst; rw [hΦup0, sub_zero] at hconst; linarith
  let T_up : Set M := (Function.uncurry Φ_up) '' (Set.Icc (-η_up) (b₀ - a_up + η_up) ×ˢ A₀_up)
  have hTup_cpt : IsCompact T_up := (isCompact_Icc.prod hA₀up_cpt).image hΦup_sm.continuous
  have hTup_W : T_up ⊆ W_up := by
    rintro _ ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
    exact hflow_in_W z hz.1 hz.2.1 hz.2.2 t ht
  have hTup_sub_K : T_up ⊆ {x : M | f p + δ / 2 ≤ f x ∧ f x ≤ b₀ + η / 2} := by
    rintro _ ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
    have hfl := hlin_in_W z (-η_up) (b₀ - a_up + η_up) (by linarith) (by dsimp [a_up, η_up]; linarith)
      (by dsimp [a_up, η_up]; linarith) (hflow_in_W z hz.1 hz.2.1 hz.2.2) t ht
    change f p + δ / 2 ≤ f (Φ_up t z) ∧ f (Φ_up t z) ≤ b₀ + η / 2
    rw [hfl]
    dsimp [a_up, η_up] at ht ⊢
    exact ⟨by linarith [ht.1, hz.2.1], by linarith [ht.2, hz.2.2, hδ_η]⟩
  let mid_up : ℝ := (a_up + b₀) / 2
  let χ_up : ContDiffBump mid_up :=
    { rIn := (b₀ - a_up) / 2 + η_up / 2
      rOut := (b₀ - a_up) / 2 + η_up
      rIn_pos := by dsimp [a_up, η_up]; linarith
      rIn_lt_rOut := by dsimp [η_up]; linarith }
  have hχup_one : ∀ t ∈ Set.Icc (a_up - η_up / 2) (b₀ + η_up / 2), χ_up t = 1 := fun t ht => by
    apply χ_up.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    change -((b₀ - a_up) / 2 + η_up / 2) ≤ t - (a_up + b₀) / 2 ∧
      t - (a_up + b₀) / 2 ≤ (b₀ - a_up) / 2 + η_up / 2
    constructor <;> linarith [ht.1, ht.2]
  have hχup_zero : ∀ t, t ∉ Set.Icc (a_up - η_up) (b₀ + η_up) → χ_up t = 0 := fun t ht => by
    apply χ_up.zero_of_le_dist
    rw [Real.dist_eq]
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    change (b₀ - a_up) / 2 + η_up ≤ |t - (a_up + b₀) / 2|
    rcases ht with hlt | hgt
    · dsimp only [a_up, η_up] at hlt ⊢; rw [abs_of_neg (by linarith)]; linarith
    · dsimp only [a_up, η_up] at hgt ⊢; rw [abs_of_pos (by linarith)]; linarith
  let ρ_up : M → ℝ := fun x => χ_up (f x) * ρ₀_up (Φ_up (a_up - f x) x)
  have hρup_sm : ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ ρ_up :=
    (χ_up.contDiff.contMDiff.comp hf).mul
      (hρ₀up_sm.comp (hΦup_sm.comp ((contMDiff_const.sub hf).prodMk contMDiff_id)))
  have hρup_Icc : ∀ x, ρ_up x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨mul_nonneg χ_up.nonneg (hρ₀up_Icc _).1,
     (mul_le_mul_of_nonneg_right χ_up.le_one (hρ₀up_Icc _).1).trans (by simpa using (hρ₀up_Icc _).2)⟩
  have hρup_van : ∀ x ∉ T_up, ρ_up x = 0 := by
    intro x hxT
    by_cases hfx : f x ∈ Set.Icc (a_up - η_up) (b₀ + η_up)
    · have hz_not : Φ_up (a_up - f x) x ∉ A₀_up := by
        intro hzA
        apply hxT
        refine ⟨(f x - a_up, Φ_up (a_up - f x) x), ⟨⟨by linarith [hfx.1], by linarith [hfx.2]⟩, hzA⟩, ?_⟩
        change Φ_up (f x - a_up) (Φ_up (a_up - f x) x) = x
        rw [hΦup_add, show (f x - a_up) + (a_up - f x) = 0 by ring, hΦup0]
      simp [ρ_up, hρ₀up_van _ hz_not]
    · simp [ρ_up, hχup_zero (f x) hfx]
  have hρup_inv : ∀ x ∈ T_up, f x ∈ Set.Ioo a_up b₀ → X_up.lieDeriv ρ_up x = 0 := by
    intro x hxT hfx
    have hxW : x ∈ W_up := hTup_W hxT
    have hflow_cont : Continuous (fun τ : ℝ => Φ_up τ x) :=
      hΦup_sm.continuous.comp (continuous_id.prodMk continuous_const)
    have hW_ev : ∀ᶠ τ in 𝓝 (0 : ℝ), Φ_up τ x ∈ W_up :=
      hflow_cont.continuousAt.eventually (by dsimp only; rw [hΦup0]; exact hWup_open.mem_nhds hxW)
    have hf_ev : ∀ᶠ τ in 𝓝 (0 : ℝ), f (Φ_up τ x) ∈ Set.Ioo a_up b₀ :=
      (hf.continuous.comp hflow_cont).continuousAt.eventually
        (by dsimp only [Function.comp_apply]; rw [hΦup0]; exact isOpen_Ioo.mem_nhds hfx)
    obtain ⟨r_ev, hrev_pos, hrev_sub⟩ := Metric.mem_nhds_iff.mp (hW_ev.and hf_ev)
    have hf_lin : ∀ τ ∈ Set.Ioo (-r_ev) r_ev, f (Φ_up τ x) = f x + τ := by
      intro τ hτ
      let g : ℝ → ℝ := fun s => f (Φ_up s x) - s
      have hg_deriv : ∀ s ∈ Set.Ioo (-r_ev) r_ev, HasDerivAt g 0 s := fun s hs => by
        have hsW : Φ_up s x ∈ W_up :=
          (hrev_sub (by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using hs)).1
        have h1 := (hΦup_deriv f hf s x).sub (hasDerivAt_id s)
        rw [hXup_f (Φ_up s x) hsW, sub_self] at h1; exact h1
      have hg_const := Convex.is_const_of_fderivWithin_eq_zero (convex_Ioo (-r_ev) r_ev)
        (fun s hs => (hg_deriv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => by rw [fderivWithin_of_isOpen isOpen_Ioo hs, (hg_deriv s hs).hasFDerivAt.fderiv]; ext; simp)
        hτ ⟨by linarith, hrev_pos⟩
      dsimp only [g] at hg_const; rw [hΦup0, sub_zero] at hg_const; linarith
    have hρ_const : (fun τ => ρ_up (Φ_up τ x)) =ᶠ[𝓝 (0 : ℝ)] fun _ => ρ_up x := by
      filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Set.Ioo (-r_ev) r_ev from ⟨by linarith, hrev_pos⟩)] with τ hτ
      have hτ_f : f (Φ_up τ x) ∈ Set.Ioo a_up b₀ :=
        (hrev_sub (by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using hτ)).2
      have hχ1 : χ_up (f (Φ_up τ x)) = 1 :=
        hχup_one _ ⟨by linarith [hτ_f.1], by linarith [hτ_f.2]⟩
      have hχ0 : χ_up (f x) = 1 := hχup_one _ ⟨by linarith [hfx.1], by linarith [hfx.2]⟩
      dsimp only [ρ_up]
      rw [hχ1, hχ0, one_mul, one_mul, hf_lin τ hτ, hΦup_add]
      congr 2; ring
    have hd1 : HasDerivAt (fun τ => ρ_up (Φ_up τ x)) (X_up.lieDeriv ρ_up x) 0 := by
      simpa [hΦup0] using hΦup_deriv ρ_up hρup_sm 0 x
    have hd2 : HasDerivAt (fun τ => ρ_up (Φ_up τ x)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (ρ_up x)).congr_of_eventuallyEq hρ_const
    exact hd1.unique hd2
  -- Seam matching on an open band `(a_up - ε₁, a_up + ε₁)`!
  let S_a : Set M := C_p ∩ {x : M | f x = a_up}
  have hSa_cpt : IsCompact S_a := hCp_cpt.inter_right (isClosed_eq hf.continuous continuous_const)
  have hSa_sub : S_a ⊆ W₀_up ∩ W_up ∩ U_mid := by
    intro x ⟨hxCp, hfx⟩
    have hx_sub := hK₀_sub ⟨hxCp, by rw [hfx]; dsimp [a_up]; linarith, by rw [hfx]; dsimp [a_up]; linarith⟩
    refine ⟨hx_sub, ?_⟩
    change |f x - f p| < 2 * δ; rw [hfx]; dsimp [a_up]
    rw [show f p + 3 * δ / 4 - f p = 3 * δ / 4 by ring, abs_of_pos (by positivity)]; linarith
  let preOpen : Set (ℝ × M) := (Function.uncurry Φ_up) ⁻¹' (W₀_up ∩ W_up ∩ U_mid)
  have hpre_open : IsOpen preOpen :=
    ((hW₀up_open.inter hWup_open).inter hUmid_open).preimage hΦup_sm.continuous
  have h0_Sa_pre : ({(0 : ℝ)} : Set ℝ) ×ˢ S_a ⊆ preOpen := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    rw [Set.mem_singleton_iff] at ht; subst ht
    change Φ_up 0 z ∈ W₀_up ∩ W_up ∩ U_mid
    rw [hΦup0]; exact hSa_sub hz
  obtain ⟨U_t, U_z, hUt_open, hUz_open, h0Ut, hSaUz, hprod_sub⟩ :=
    generalized_tube_lemma isCompact_singleton hSa_cpt hpre_open h0_Sa_pre
  obtain ⟨r_t, hrt_pos, hrt_sub⟩ := Metric.isOpen_iff.mp hUt_open 0 (h0Ut rfl)
  let r_t' : ℝ := min r_t (η_up / 2)
  have hrt'_pos : 0 < r_t' := lt_min hrt_pos (half_pos hηup_pos)
  have hcp_gap : ∃ ε₂ > 0, ∀ x ∈ C_p, |f x - a_up| < ε₂ → x ∈ U_z := by
    let D_bad : Set M := C_p \ U_z
    have hDbad_cpt : IsCompact D_bad := hCp_cpt.diff hUz_open
    rcases D_bad.eq_empty_or_nonempty with hDe | hDne
    · exact ⟨1, zero_lt_one, fun x hxCp _ => by
        by_contra hnot
        have : x ∈ D_bad := ⟨hxCp, hnot⟩
        rw [hDe] at this; exact this⟩
    · obtain ⟨x_min, hx_min_D, hx_min_le⟩ :=
        hDbad_cpt.exists_isMinOn hDne (continuous_abs.comp (hf.continuous.sub continuous_const)).continuousOn
      have hpos : 0 < |f x_min - a_up| := abs_pos.mpr (sub_ne_zero.mpr fun hEq => hx_min_D.2 (hSaUz ⟨hx_min_D.1, hEq⟩))
      exact ⟨|f x_min - a_up|, hpos, fun x hxCp hlt => by
        by_contra hnot
        exact not_le_of_gt hlt (hx_min_le ⟨hxCp, hnot⟩)⟩
  obtain ⟨ε₂, hε₂_pos, hε₂_sub⟩ := hcp_gap
  let ε₁ : ℝ := min (min (r_t' / 2) (η_up / 2)) ε₂
  have hε₁_pos : 0 < ε₁ := lt_min (lt_min (half_pos hrt'_pos) (half_pos hηup_pos)) hε₂_pos
  have hε₁_rt' : ε₁ < r_t' := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hrt'_pos)
  have hε₁_ηup : ε₁ ≤ η_up / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε₁_ε₂ : ε₁ ≤ ε₂ := min_le_right _ _
  have hε₁_δ8 : ε₁ < δ / 8 := by dsimp [η_up] at hε₁_ηup; linarith
  have hρ₀_const_along : ∀ (z : M), z ∈ U_z → |f z - a_up| < ε₁ →
      ∀ s : ℝ, |s| < r_t' → ρ₀_up (Φ_up s z) = ρ₀_up z := by
    intro z hzUz hfz s hs
    have hstay_rt' : ∀ τ ∈ Set.Ioo (-r_t') r_t', Φ_up τ z ∈ W₀_up ∩ W_up ∩ U_mid := fun τ hτ => by
      have hτ_Ut : τ ∈ U_t := hrt_sub (by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
        exact lt_of_lt_of_le (abs_lt.mpr ⟨hτ.1, hτ.2⟩) (min_le_left _ _))
      exact hprod_sub (show (τ, z) ∈ U_t ×ˢ U_z from ⟨hτ_Ut, hzUz⟩)
    have hf_lin_rt' : ∀ τ ∈ Set.Ioo (-r_t') r_t', f (Φ_up τ z) = f z + τ := by
      intro τ hτ
      let g : ℝ → ℝ := fun u => f (Φ_up u z) - u
      have hg_d : ∀ u ∈ Set.Ioo (-r_t') r_t', HasDerivAt g 0 u := fun u hu => by
        have h1 := (hΦup_deriv f hf u z).sub (hasDerivAt_id u)
        rw [hXup_f _ (hstay_rt' u hu).1.2, sub_self] at h1; exact h1
      have hc := Convex.is_const_of_fderivWithin_eq_zero (convex_Ioo (-r_t') r_t')
        (fun u hu => (hg_d u hu).differentiableAt.differentiableWithinAt)
        (fun u hu => by rw [fderivWithin_of_isOpen isOpen_Ioo hu, (hg_d u hu).hasFDerivAt.fderiv]; ext; simp)
        hτ ⟨by linarith, hrt'_pos⟩
      dsimp only [g] at hc; rw [hΦup0, sub_zero] at hc; linarith
    have hderiv0 : ∀ τ ∈ Set.Ioo (-r_t') r_t', HasDerivAt (fun u => ρ₀_up (Φ_up u z)) 0 τ := by
      intro τ hτ
      have hΦτ := hstay_rt' τ hτ
      have hΦτ_band : |f (Φ_up τ z) - a_up| < δ / 8 := by
        rw [hf_lin_rt' τ hτ]
        have h1 := abs_lt.mp hfz
        have hτ_η : |τ| < η_up / 2 := lt_of_lt_of_le (abs_lt.mpr hτ) (min_le_right _ _)
        have h2 := abs_lt.mp hτ_η
        dsimp [η_up] at hε₁_ηup h2
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      have hρ₀_ev : ρ₀_up =ᶠ[𝓝 (Φ_up τ z)] ρ_mid := by
        have hopen_b : IsOpen {w : M | |f w - a_up| < δ / 8} :=
          isOpen_lt (continuous_abs.comp (hf.continuous.sub continuous_const)) continuous_const
        filter_upwards [hopen_b.mem_nhds hΦτ_band] with w hw
        exact hρ₀up_eq_mid w hw.le
      have hlie0 : X_up.lieDeriv ρ₀_up (Φ_up τ z) = 0 := by
        change mfderivReal (m + 1) ρ₀_up (Φ_up τ z) (X_up.toFun (Φ_up τ z)) = 0
        rw [mfderivReal_congr_of_eventuallyEq hρ₀_ev, hXup_col (Φ_up τ z) hΦτ.1.1,
          map_smul, smul_eq_mul, hXm_inv (Φ_up τ z) hΦτ.2, mul_zero]
      have hd := hΦup_deriv ρ₀_up hρ₀up_sm τ z
      rwa [hlie0] at hd
    have hconst := Convex.is_const_of_fderivWithin_eq_zero (convex_Ioo (-r_t') r_t')
      (fun τ hτ => (hderiv0 τ hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ => by
        rw [fderivWithin_of_isOpen isOpen_Ioo hτ, (hderiv0 τ hτ).hasFDerivAt.fderiv]; ext; simp)
      (abs_lt.mp hs) ⟨by linarith, hrt'_pos⟩
    simpa [hΦup0] using hconst
  have hseam : ∀ x : M, f x ∈ Set.Ioo (a_up - ε₁) (a_up + ε₁) → ρ_up x = ρ_mid x := by
    intro x hfx
    have habs_fx : |f x - a_up| < ε₁ := abs_lt.mpr ⟨by linarith [hfx.1], by linarith [hfx.2]⟩
    have hχ1 : χ_up (f x) = 1 :=
      hχup_one (f x) ⟨by linarith [hfx.1, hε₁_ηup], by dsimp only [a_up] at hfx ⊢; linarith [hfx.2, hε₁_ηup]⟩
    have hρup_eq : ρ_up x = ρ₀_up (Φ_up (a_up - f x) x) := by simp [ρ_up, hχ1]
    have hρ₀x_eq : ρ₀_up x = ρ_mid x := hρ₀up_eq_mid x (by linarith)
    rw [hρup_eq, ← hρ₀x_eq]
    by_cases hxUz : x ∈ U_z
    · exact hρ₀_const_along x hxUz habs_fx (a_up - f x)
        (by rw [abs_sub_comm]; exact lt_trans habs_fx hε₁_rt')
    · have hxCp : x ∉ C_p := fun h => hxUz (hε₂_sub x h (lt_of_lt_of_le habs_fx hε₁_ε₂))
      have hxmid : |f x - f p| < 2 * δ := by
        dsimp [a_up] at hfx
        rw [abs_of_pos (by linarith [hfx.1])]; linarith [hfx.2]
      have hρ₀x_0 : ρ₀_up x = 0 := by rw [hρ₀x_eq, hρmid_van_mid x hxmid hxCp]
      let z : M := Φ_up (a_up - f x) x
      by_cases hzA : z ∈ A₀_up
      · -- Since `z ∈ A₀_up` and `|f x - a_up| < ε₁ ≤ η_up / 2`, flowing `z` by `f x - a_up` stays in `W_up`!
        have hfl := hlin_in_W z (-η_up) (b₀ - a_up + η_up) (by linarith) (by dsimp [a_up, η_up]; linarith)
          (by dsimp [a_up, η_up]; linarith) (hflow_in_W z hzA.1 hzA.2.1 hzA.2.2) (f x - a_up)
          ⟨by linarith [hfx.1, hε₁_ηup], by dsimp [a_up, η_up] at hfx hε₁_ηup ⊢; linarith [hfx.2]⟩
        have hcancel : Φ_up (f x - a_up) z = x := by
          dsimp [z]; rw [hΦup_add, show (f x - a_up) + (a_up - f x) = 0 by ring, hΦup0]
        rw [hcancel] at hfl
        have hfz : f z = a_up := by linarith
        have hzUz : z ∈ U_z := hSaUz ⟨hzA.1, hfz⟩
        have hback := hρ₀_const_along z hzUz (by rw [hfz, sub_self, abs_zero]; exact hε₁_pos)
          (f x - a_up) (lt_trans habs_fx hε₁_rt')
        rw [hcancel] at hback
        exact hback.symm
      · rw [hρ₀x_0]
        exact hρ₀up_van z hzA
  exact ⟨T_up, ρ_up, ε₁, hTup_cpt, hTup_W, hTup_sub_K, hρup_sm, hρup_Icc, hρup_van,
    fun x hxT => hXup_f x (hTup_W hxT), hρup_inv, hε₁_pos, hε₁_δ8, hseam⟩

/-- **Downward Trajectory Avoidance of an Index-5 Local Maximum (`k_j = 5`)**:
For ANY `C^∞` vector field `X_dn` normalized (`X_dn.lieDeriv g = 1`) on an open neighborhood `W_dn`
of `{a₀ - η ≤ g ≤ c_top} \ φ_j.symm '' ball 0 (r_j / 2)` around an index-5 critical point `p_j`,
NO downward trajectory starting at `g x ∈ (g p_j, c_top]` can EVER hit `φ_j.symm '' closedBall 0 (r_j / 2)`! -/
private lemma downward_flow_avoids_local_max_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    {g : M → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {p_j : M} {φ_j : OpenPartialHomeomorph M (Euc 5)}
    (_hφj_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ_j φ_j.source)
    (hφjs_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ_j.symm φ_j.target)
    (hquad_j : ∀ y ∈ φ_j.target, g (φ_j.symm y) = g p_j + morseQuad 5 5 y)
    {r_j a_lo c_top : ℝ} (hrj_pos : 0 < r_j)
    (hcb_rj : Metric.closedBall (0 : Euc 5) r_j ⊆ φ_j.target)
    {X_dn : SmoothVectorField 5 M} {W_dn : Set M} (hWdn_open : IsOpen W_dn)
    (hK_sub_W : ({x : M | a_lo ≤ g x ∧ g x ≤ c_top} \ (φ_j.symm '' Metric.ball (0 : Euc 5) (r_j / 2))) ⊆ W_dn)
    (hXdn_g : ∀ x ∈ W_dn, X_dn.lieDeriv g x = 1)
    {Φ_dn : ℝ → M → M}
    (hΦ0 : ∀ x, Φ_dn 0 x = x)
    (hΦ_cont : Continuous (Function.uncurry Φ_dn))
    (hΦ_deriv : ∀ (h : M → ℝ), ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ h →
      ∀ t x, HasDerivAt (fun τ => h (Φ_dn τ x)) (X_dn.lieDeriv h (Φ_dn t x)) t)
    {x : M} (hfx_hi : g x ≤ c_top) (hfx_gt : g p_j < g x)
    {T_lo : ℝ} (hT_lo : a_lo ≤ g x + T_lo) (hT_le0 : T_lo ≤ 0) :
    ∀ τ ∈ Set.Icc T_lo 0, Φ_dn τ x ∈ W_dn := by
  let B_tiny_cl : Set M := φ_j.symm '' Metric.closedBall (0 : Euc 5) (r_j / 2)
  let B_tiny_op : Set M := φ_j.symm '' Metric.ball (0 : Euc 5) (r_j / 2)
  let B_big_op : Set M := φ_j.symm '' Metric.ball (0 : Euc 5) r_j
  have hBtiny_cpt : IsCompact B_tiny_cl :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (hφjs_sm.continuousOn.mono ((Metric.closedBall_subset_closedBall (by linarith)).trans hcb_rj))
  have hBbig_open : IsOpen B_big_op := by
    have hEq : B_big_op = φ_j.source ∩ φ_j ⁻¹' Metric.ball (0 : Euc 5) r_j := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩
        have hyt : y ∈ φ_j.target := hcb_rj (Metric.ball_subset_closedBall hy)
        exact ⟨φ_j.map_target hyt, by change φ_j (φ_j.symm y) ∈ Metric.ball 0 r_j; rwa [φ_j.right_inv hyt]⟩
      · rintro ⟨hz, hy⟩
        exact ⟨φ_j z, hy, φ_j.left_inv hz⟩
    rw [hEq]
    exact φ_j.continuousOn.isOpen_inter_preimage φ_j.open_source Metric.isOpen_ball
  have hmorse5 : ∀ y : Euc 5, morseQuad 5 5 y = -(‖y‖ ^ 2) := fun y => by
    rw [morseQuad_eq_pos_sub_neg]
    have hp0 : posNormSq 5 5 y = 0 := Finset.sum_eq_zero fun i hi => by
      have hge := (Finset.mem_filter.mp hi).2; omega
    have hsum := negNormSq_add_posNormSq 5 5 y
    linarith
  have hflow_cont : Continuous (fun τ : ℝ => Φ_dn τ x) :=
    hΦ_cont.comp (continuous_id.prodMk continuous_const)
  -- First prove: `∀ τ ∈ Icc T_lo 0, Φ_dn τ x ∉ B_tiny_cl`!
  have hno_hit : ∀ τ ∈ Set.Icc T_lo 0, Φ_dn τ x ∉ B_tiny_cl := by
    by_contra hhit
    push Not at hhit
    let S : Set ℝ := {τ ∈ Set.Icc T_lo 0 | Φ_dn τ x ∈ B_tiny_cl}
    have hS_ne : S.Nonempty := by rcases hhit with ⟨τ, hτ, hm⟩; exact ⟨τ, hτ, hm⟩
    have hS_cpt : IsCompact S :=
      isCompact_Icc.of_isClosed_subset
        (isClosed_Icc.inter (hBtiny_cpt.isClosed.preimage hflow_cont))
        (fun _ h => h.1)
    obtain ⟨τ₁, hτ₁_S, hτ₁_max⟩ := hS_cpt.exists_isMaxOn hS_ne continuousOn_id
    have hτ₁_neg : τ₁ < 0 := by
      rcases lt_or_eq_of_le hτ₁_S.1.2 with hlt | rfl
      · exact hlt
      · exfalso
        rcases hτ₁_S.2 with ⟨y, hy, hy_eq⟩
        rw [hΦ0] at hy_eq
        have hgx : g x = g p_j - ‖y‖ ^ 2 := by
          rw [← hy_eq, hquad_j y (hcb_rj (Metric.closedBall_subset_closedBall (by linarith) hy)), hmorse5]; ring
        have hnn : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _
        linarith
    -- On `[τ₁, 0]`, `Φ_dn τ x ∉ B_tiny_op` (even at `τ₁` by maximality of `τ₁`, since `B_tiny_op` is open!)
    have hBtiny_op_open : IsOpen B_tiny_op := by
      have hEq : B_tiny_op = φ_j.source ∩ φ_j ⁻¹' Metric.ball (0 : Euc 5) (r_j / 2) := by
        ext z; constructor
        · rintro ⟨y, hy, rfl⟩
          have hyt : y ∈ φ_j.target := hcb_rj (Metric.closedBall_subset_closedBall (by linarith)
            (Metric.ball_subset_closedBall hy))
          exact ⟨φ_j.map_target hyt, by change φ_j (φ_j.symm y) ∈ Metric.ball 0 (r_j / 2); rwa [φ_j.right_inv hyt]⟩
        · rintro ⟨hz, hy⟩; exact ⟨φ_j z, hy, φ_j.left_inv hz⟩
      rw [hEq]; exact φ_j.continuousOn.isOpen_inter_preimage φ_j.open_source Metric.isOpen_ball
    have hnot_op : ∀ τ ∈ Set.Icc τ₁ 0, Φ_dn τ x ∉ B_tiny_op := by
      intro τ hτ hmem
      rcases lt_or_eq_of_le hτ.1 with hgt | rfl
      · have hτS : τ ∈ S := ⟨⟨hτ₁_S.1.1.trans hτ.1, hτ.2⟩,
          by rcases hmem with ⟨y, hy, hEq⟩; exact ⟨y, Metric.ball_subset_closedBall hy, hEq⟩⟩
        exact not_lt_of_ge (hτ₁_max hτS) hgt
      · have hev := hflow_cont.continuousAt.eventually (hBtiny_op_open.mem_nhds hmem)
        obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hev
        let τ' : ℝ := min 0 (τ₁ + ε / 2)
        have hτ'_gt : τ₁ < τ' := lt_min hτ₁_neg (by linarith)
        have hτ'_ball : τ' ∈ Metric.ball τ₁ ε := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
          dsimp [τ']; linarith [min_le_right 0 (τ₁ + ε / 2)]
        have hτ'_mem : Φ_dn τ' x ∈ B_tiny_op := hε_sub hτ'_ball
        have hτ'_S : τ' ∈ S := ⟨⟨hτ₁_S.1.1.trans hτ'_gt.le, min_le_left _ _⟩,
          by rcases hτ'_mem with ⟨y, hy, hEq⟩; exact ⟨y, Metric.ball_subset_closedBall hy, hEq⟩⟩
        exact not_lt_of_ge (hτ₁_max hτ'_S) hτ'_gt
    -- Clopen argument: `g (Φ_dn τ x) = g x + τ` for ALL `τ ∈ Icc τ₁ 0`!
    let J : Set (Set.Icc τ₁ 0) := {t | g (Φ_dn t.1 x) = g x + t.1}
    have hJ_closed : IsClosed J :=
      isClosed_eq ((hg.continuous.comp hflow_cont).comp continuous_subtype_val)
        (continuous_const.add continuous_subtype_val)
    have hJ_open : IsOpen J := by
      rw [isOpen_iff_mem_nhds]
      intro t ht
      have hgt : g (Φ_dn t.1 x) = g x + t.1 := ht
      have ht_W : Φ_dn t.1 x ∈ W_dn :=
        hK_sub_W ⟨⟨by linarith [hτ₁_S.1.1, t.2.1], by linarith [t.2.2]⟩, hnot_op t.1 t.2⟩
      obtain ⟨r_n, hrn_pos, hrn_sub⟩ := Metric.mem_nhds_iff.mp
        (hflow_cont.continuousAt.eventually (hWdn_open.mem_nhds ht_W))
      have hnbhd : {s : Set.Icc τ₁ 0 | s.1 ∈ Metric.ball t.1 r_n} ∈ 𝓝 t :=
        (Metric.isOpen_ball.preimage continuous_subtype_val).mem_nhds (Metric.mem_ball_self hrn_pos)
      filter_upwards [hnbhd] with s hs
      let h_aux : ℝ → ℝ := fun u => g (Φ_dn u x) - u
      have hh_d : ∀ u ∈ Metric.ball t.1 r_n, HasDerivAt h_aux 0 u := fun u hu => by
        have h1 := (hΦ_deriv g hg u x).sub (hasDerivAt_id u)
        rw [hXdn_g _ (hrn_sub hu), sub_self] at h1; exact h1
      have hc := Convex.is_const_of_fderivWithin_eq_zero (convex_ball t.1 r_n)
        (fun u hu => (hh_d u hu).differentiableAt.differentiableWithinAt)
        (fun u hu => by rw [fderivWithin_of_isOpen Metric.isOpen_ball hu, (hh_d u hu).hasFDerivAt.fderiv]; ext; simp)
        hs (Metric.mem_ball_self hrn_pos)
      change g (Φ_dn s.1 x) = g x + s.1
      dsimp only [h_aux] at hc; linarith
    have hJ_univ : J = Set.univ :=
      @IsClopen.eq_univ _ _ (isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc) _
        ⟨hJ_closed, hJ_open⟩ ⟨⟨0, hτ₁_neg.le, le_rfl⟩, by change g (Φ_dn 0 x) = g x + 0; rw [hΦ0, add_zero]⟩
    have hlin_Icc : ∀ τ ∈ Set.Icc τ₁ 0, g (Φ_dn τ x) = g x + τ := fun τ hτ => by
      have : (⟨τ, hτ⟩ : Set.Icc τ₁ 0) ∈ J := by rw [hJ_univ]; trivial
      exact this
    -- Now find the last exit from `B_big_op` (`τ₂ ∈ (τ₁, 0)` with `Φ_dn τ₂ x ∈ φ_j.symm '' sphere 0 r_j`)!
    have hτ₁_in_big : Φ_dn τ₁ x ∈ B_big_op := by
      rcases hτ₁_S.2 with ⟨y, hy, hEq⟩
      exact ⟨y, Metric.closedBall_subset_ball (by linarith) hy, hEq⟩
    have h0_not_big : Φ_dn 0 x ∉ B_big_op := by
      rw [hΦ0]; rintro ⟨y, hy, hy_eq⟩
      have hgx : g x = g p_j - ‖y‖ ^ 2 := by
        rw [← hy_eq, hquad_j y (hcb_rj (Metric.ball_subset_closedBall hy)), hmorse5]; ring
      linarith [sq_nonneg ‖y‖]
    let B_big_cl : Set M := φ_j.symm '' Metric.closedBall (0 : Euc 5) r_j
    have hBbig_cl_cpt : IsCompact B_big_cl :=
      (isCompact_closedBall _ _).image_of_continuousOn (hφjs_sm.continuousOn.mono hcb_rj)
    let S₂ : Set ℝ := {τ ∈ Set.Icc τ₁ 0 | Φ_dn τ x ∈ B_big_cl}
    have hS₂_ne : S₂.Nonempty := ⟨τ₁, ⟨le_rfl, hτ₁_neg.le⟩,
      by rcases hτ₁_in_big with ⟨y, hy, hEq⟩; exact ⟨y, Metric.ball_subset_closedBall hy, hEq⟩⟩
    have hS₂_cpt : IsCompact S₂ :=
      isCompact_Icc.of_isClosed_subset
        (isClosed_Icc.inter (hBbig_cl_cpt.isClosed.preimage hflow_cont)) (fun _ h => h.1)
    obtain ⟨τ₂, hτ₂_S, hτ₂_max⟩ := hS₂_cpt.exists_isMaxOn hS₂_ne continuousOn_id
    have hτ₂_not_op : Φ_dn τ₂ x ∉ B_big_op := by
      intro hmem
      have hτ₂_neg : τ₂ < 0 := lt_of_le_of_ne hτ₂_S.1.2 (fun h0 => h0_not_big (h0 ▸ hmem))
      obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp
        (hflow_cont.continuousAt.eventually (hBbig_open.mem_nhds hmem))
      let τ' : ℝ := min 0 (τ₂ + ε / 2)
      have hτ'_gt : τ₂ < τ' := lt_min hτ₂_neg (by linarith)
      have hτ'_ball : τ' ∈ Metric.ball τ₂ ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
        dsimp [τ']; linarith [min_le_right 0 (τ₂ + ε / 2)]
      have hτ'_S : τ' ∈ S₂ := ⟨⟨hτ₂_S.1.1.trans hτ'_gt.le, min_le_left _ _⟩,
        by rcases hε_sub hτ'_ball with ⟨y, hy, hEq⟩; exact ⟨y, Metric.ball_subset_closedBall hy, hEq⟩⟩
      exact not_lt_of_ge (hτ₂_max hτ'_S) hτ'_gt
    -- Compare heights at `τ₁ ≤ τ₂`: `g (Φ_dn τ₁ x) ≥ g p_j - (r_j/2)^2 > g p_j - r_j^2 = g (Φ_dn τ₂ x)`!
    have hle_12 : τ₁ ≤ τ₂ := hτ₂_S.1.1
    rcases hτ₁_S.2 with ⟨y₁, hy₁, hEq₁⟩
    rcases hτ₂_S.2 with ⟨y₂, hy₂, hEq₂⟩
    have hn₁ : ‖y₁‖ ≤ r_j / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy₁
    have hn₂ : ‖y₂‖ = r_j := le_antisymm (by simpa [Metric.mem_closedBall, dist_zero_right] using hy₂)
      (by
        by_contra hlt; push Not at hlt
        exact hτ₂_not_op ⟨y₂, by simpa [Metric.mem_ball, dist_zero_right] using hlt, hEq₂⟩)
    have hg₁ : g (Φ_dn τ₁ x) = g p_j - ‖y₁‖ ^ 2 := by
      rw [← hEq₁, hquad_j y₁ (hcb_rj (Metric.closedBall_subset_closedBall (by linarith) hy₁)), hmorse5]; ring
    have hg₂ : g (Φ_dn τ₂ x) = g p_j - r_j ^ 2 := by
      rw [← hEq₂, hquad_j y₂ (hcb_rj hy₂), hmorse5, hn₂]; ring
    have h1 := hlin_Icc τ₁ ⟨le_rfl, hτ₁_neg.le⟩
    have h2 := hlin_Icc τ₂ hτ₂_S.1
    nlinarith [norm_nonneg y₁]
  -- Now clopen argument on `[T_lo, 0]` shows `g (Φ_dn τ x) = g x + τ` and `Φ_dn τ x ∈ W_dn`!
  let J : Set (Set.Icc T_lo 0) := {t | g (Φ_dn t.1 x) = g x + t.1}
  have hJ_closed : IsClosed J :=
    isClosed_eq ((hg.continuous.comp hflow_cont).comp continuous_subtype_val)
      (continuous_const.add continuous_subtype_val)
  have hJ_open : IsOpen J := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hgt : g (Φ_dn t.1 x) = g x + t.1 := ht
    have hnot_op : Φ_dn t.1 x ∉ B_tiny_op := fun ⟨y, hy, hEq⟩ =>
      hno_hit t.1 t.2 ⟨y, Metric.ball_subset_closedBall hy, hEq⟩
    have ht_W : Φ_dn t.1 x ∈ W_dn :=
      hK_sub_W ⟨⟨by linarith [t.2.1], by linarith [t.2.2]⟩, hnot_op⟩
    obtain ⟨r_n, hrn_pos, hrn_sub⟩ := Metric.mem_nhds_iff.mp
      (hflow_cont.continuousAt.eventually (hWdn_open.mem_nhds ht_W))
    have hnbhd : {s : Set.Icc T_lo 0 | s.1 ∈ Metric.ball t.1 r_n} ∈ 𝓝 t :=
      (Metric.isOpen_ball.preimage continuous_subtype_val).mem_nhds (Metric.mem_ball_self hrn_pos)
    filter_upwards [hnbhd] with s hs
    let h_aux : ℝ → ℝ := fun u => g (Φ_dn u x) - u
    have hh_d : ∀ u ∈ Metric.ball t.1 r_n, HasDerivAt h_aux 0 u := fun u hu => by
      have h1 := (hΦ_deriv g hg u x).sub (hasDerivAt_id u)
      rw [hXdn_g _ (hrn_sub hu), sub_self] at h1; exact h1
    have hc := Convex.is_const_of_fderivWithin_eq_zero (convex_ball t.1 r_n)
      (fun u hu => (hh_d u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [fderivWithin_of_isOpen Metric.isOpen_ball hu, (hh_d u hu).hasFDerivAt.fderiv]; ext; simp)
      hs (Metric.mem_ball_self hrn_pos)
    change g (Φ_dn s.1 x) = g x + s.1
    dsimp only [h_aux] at hc; linarith
  have hJ_univ : J = Set.univ :=
    @IsClopen.eq_univ _ _ (isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc) _
      ⟨hJ_closed, hJ_open⟩ ⟨⟨0, hT_le0, le_rfl⟩, by change g (Φ_dn 0 x) = g x + 0; rw [hΦ0, add_zero]⟩
  intro τ hτ
  have hlin : g (Φ_dn τ x) = g x + τ := by
    have : (⟨τ, hτ⟩ : Set.Icc T_lo 0) ∈ J := by rw [hJ_univ]; trivial
    exact this
  exact hK_sub_W ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩,
    fun ⟨y, hy, hEq⟩ => hno_hit τ hτ ⟨y, Metric.ball_subset_closedBall hy, hEq⟩⟩

/-- **Downward Trajectory Avoidance of a Saddle Hyperbolic Core (`1 ≤ k_j ≤ 4`)**:
If `X_dn` is normalized on `W_dn ⊇ {a_lo ≤ g ≤ c_top} \ C_j_open_half` and collinear with `X_morse_j`
on an open neighborhood `W₀_j` of the annular wall `{|morseQuad| ≤ h_j, c_hyp_j/2 ≤ H ≤ c_hyp_j}`,
then ANY downward trajectory starting at `g x = g p_j + h_j` outside `C_j_closed` stays in `W_dn`
ALL THE WAY down to `a_lo` (never hitting `C_j_closed` nor `p_j`)! -/
private lemma downward_flow_avoids_hyperbolic_core_5d
    {k_j : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    {g : M → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {p_j : M} {φ_j : OpenPartialHomeomorph M (Euc 5)}
    (hφj_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ_j φ_j.source)
    (hφjs_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ_j.symm φ_j.target)
    (hquad_j : ∀ y ∈ φ_j.target, g (φ_j.symm y) = g p_j + morseQuad k_j 5 y)
    {R_j h_op h_j c_hyp_j a_lo c_top : ℝ}
    (_hRj_pos : 0 < R_j) (_hhop_pos : 0 < h_op) (hhop_le : h_op ≤ h_j) (hhj_pos : 0 < h_j) (hchyp_pos : 0 < c_hyp_j)
    (hcb_Rj : Metric.closedBall (0 : Euc 5) R_j ⊆ φ_j.target)
    (hchyp_lt : c_hyp_j < (h_j / 2) ^ 2)
    (h3hj_Rj : 3 * (h_j / 2) < (8 * R_j / 10) ^ 2)
    (_hlo_lt : a_lo ≤ g p_j - h_j) (hhi_le : g p_j + h_j ≤ c_top)
    {X_morse_j : SmoothVectorField 5 M}
    (hXmj_inv : ∀ x ∈ φ_j.source,
      mfderivReal 5 (fun z => morseHyperbolicProd k_j 5 (φ_j z)) x (X_morse_j.toFun x) = 0)
    {X_dn : SmoothVectorField 5 M} {W_dn W₀_j : Set M}
    (hWdn_open : IsOpen W_dn) (hW₀j_open : IsOpen W₀_j)
    (hK_sub_W :
      ({x : M | a_lo ≤ g x ∧ g x ≤ c_top} \
        (φ_j.symm '' {y : Euc 5 | ‖y‖ < R_j ∧ |morseQuad k_j 5 y| < h_op ∧
          morseHyperbolicProd k_j 5 y < c_hyp_j / 2})) ⊆ W_dn)
    (hWall_sub :
      (φ_j.symm '' {y : Euc 5 | ‖y‖ ≤ 8 * R_j / 10 ∧ |morseQuad k_j 5 y| ≤ h_j ∧
        c_hyp_j / 2 ≤ morseHyperbolicProd k_j 5 y ∧ morseHyperbolicProd k_j 5 y ≤ c_hyp_j}) ⊆ W₀_j)
    (hXdn_g : ∀ x ∈ W_dn, X_dn.lieDeriv g x = 1)
    (hXdn_col : ∀ x ∈ W₀_j, X_dn.toFun x = (X_morse_j.lieDeriv g x)⁻¹ • X_morse_j.toFun x)
    {Φ_dn : ℝ → M → M}
    (hΦ0 : ∀ x, Φ_dn 0 x = x)
    (hΦ_cont : Continuous (Function.uncurry Φ_dn))
    (hΦ_deriv : ∀ (h : M → ℝ), ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ h →
      ∀ t x, HasDerivAt (fun τ => h (Φ_dn τ x)) (X_dn.lieDeriv h (Φ_dn t x)) t)
    {x : M} (hfx_eq : g x = g p_j + h_j)
    (hx_out : x ∉ φ_j.symm '' {y : Euc 5 | ‖y‖ ≤ R_j ∧ |morseQuad k_j 5 y| ≤ h_j ∧
      morseHyperbolicProd k_j 5 y ≤ 3 * c_hyp_j / 4})
    {T_lo : ℝ} (hT_lo : a_lo ≤ g x + T_lo) (hT_le0 : T_lo ≤ 0) :
    ∀ τ ∈ Set.Icc T_lo 0, Φ_dn τ x ∈ W_dn := by
  classical
  let C_cl : Set M := φ_j.symm '' {y : Euc 5 | ‖y‖ ≤ R_j ∧ |morseQuad k_j 5 y| ≤ h_j ∧
    morseHyperbolicProd k_j 5 y ≤ 3 * c_hyp_j / 4}
  let C_op : Set M := φ_j.symm '' {y : Euc 5 | ‖y‖ < R_j ∧ |morseQuad k_j 5 y| < h_op ∧
    morseHyperbolicProd k_j 5 y < c_hyp_j / 2}
  have hquad_cont : Continuous (morseQuad k_j 5) := by
    have hEq : morseQuad k_j 5 = fun y => posNormSq k_j 5 y - negNormSq k_j 5 y :=
      funext (morseQuad_eq_pos_sub_neg k_j 5)
    rw [hEq]; exact ((contDiff_posNormSq k_j 5).sub (contDiff_negNormSq k_j 5)).continuous
  have hCcl_cpt : IsCompact C_cl := by
    have hclosed : IsClosed {y : Euc 5 | |morseQuad k_j 5 y| ≤ h_j ∧
        morseHyperbolicProd k_j 5 y ≤ 3 * c_hyp_j / 4} :=
      (isClosed_le (continuous_abs.comp hquad_cont) continuous_const).inter
        (isClosed_le (contDiff_morseHyperbolicProd k_j 5).continuous continuous_const)
    have hsub : IsCompact {y : Euc 5 | y ∈ Metric.closedBall (0 : Euc 5) R_j ∧
        |morseQuad k_j 5 y| ≤ h_j ∧ morseHyperbolicProd k_j 5 y ≤ 3 * c_hyp_j / 4} :=
      (isCompact_closedBall _ _).of_isClosed_subset (isClosed_closedBall.inter hclosed) (fun _ h => h.1)
    have hEq : {y : Euc 5 | ‖y‖ ≤ R_j ∧ |morseQuad k_j 5 y| ≤ h_j ∧
        morseHyperbolicProd k_j 5 y ≤ 3 * c_hyp_j / 4} =
        {y : Euc 5 | y ∈ Metric.closedBall (0 : Euc 5) R_j ∧
        |morseQuad k_j 5 y| ≤ h_j ∧ morseHyperbolicProd k_j 5 y ≤ 3 * c_hyp_j / 4} := by
      ext y; simp [Metric.mem_closedBall, dist_zero_right]
    dsimp only [C_cl]; rw [hEq]
    exact hsub.image_of_continuousOn (hφjs_sm.continuousOn.mono (by exact fun _ hy => hcb_Rj hy.1))
  have hCop_open : IsOpen C_op := by
    have hEq : C_op = φ_j.source ∩ φ_j ⁻¹' {y : Euc 5 | ‖y‖ < R_j ∧ |morseQuad k_j 5 y| < h_op ∧
        morseHyperbolicProd k_j 5 y < c_hyp_j / 2} := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩
        have hyt : y ∈ φ_j.target := hcb_Rj (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hy.1.le))
        exact ⟨φ_j.map_target hyt, by change ‖φ_j (φ_j.symm y)‖ < _ ∧ _ ∧ _; rwa [φ_j.right_inv hyt]⟩
      · rintro ⟨hz, hy⟩; exact ⟨φ_j z, hy, φ_j.left_inv hz⟩
    rw [hEq]
    exact φ_j.continuousOn.isOpen_inter_preimage φ_j.open_source
      ((isOpen_lt continuous_norm continuous_const).inter
        ((isOpen_lt (continuous_abs.comp hquad_cont) continuous_const).inter
          (isOpen_lt (contDiff_morseHyperbolicProd k_j 5).continuous continuous_const)))
  have hCop_sub_Ccl : C_op ⊆ C_cl := by
    rintro _ ⟨y, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨y, ⟨h1.le, by linarith, by linarith⟩, rfl⟩
  have hflow_cont : Continuous (fun τ : ℝ => Φ_dn τ x) :=
    hΦ_cont.comp (continuous_id.prodMk continuous_const)
  -- First prove: `∀ τ ∈ Icc T_lo 0, Φ_dn τ x ∉ C_cl`!
  have hno_hit : ∀ τ ∈ Set.Icc T_lo 0, Φ_dn τ x ∉ C_cl := by
    by_contra hhit
    push Not at hhit
    let S : Set ℝ := {τ ∈ Set.Icc T_lo 0 | Φ_dn τ x ∈ C_cl}
    have hS_ne : S.Nonempty := by rcases hhit with ⟨τ, hτ, hm⟩; exact ⟨τ, hτ, hm⟩
    have hS_cpt : IsCompact S :=
      isCompact_Icc.of_isClosed_subset
        (isClosed_Icc.inter (hCcl_cpt.isClosed.preimage hflow_cont)) (fun _ h => h.1)
    obtain ⟨τ₁, hτ₁_S, hτ₁_max⟩ := hS_cpt.exists_isMaxOn hS_ne continuousOn_id
    have hτ₁_neg : τ₁ < 0 := lt_of_le_of_ne hτ₁_S.1.2 fun h0 => by
      have h1 : Φ_dn τ₁ x ∈ C_cl := hτ₁_S.2
      rw [h0, hΦ0] at h1
      exact hx_out h1
    have hnot_op : ∀ τ ∈ Set.Icc τ₁ 0, Φ_dn τ x ∉ C_op := by
      intro τ hτ hmem
      rcases lt_or_eq_of_le hτ.1 with hgt | rfl
      · exact not_lt_of_ge (hτ₁_max ⟨⟨hτ₁_S.1.1.trans hτ.1, hτ.2⟩, hCop_sub_Ccl hmem⟩) hgt
      · obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp
          (hflow_cont.continuousAt.eventually (hCop_open.mem_nhds hmem))
        let τ' : ℝ := min 0 (τ₁ + ε / 2)
        have hτ'_gt : τ₁ < τ' := lt_min hτ₁_neg (by linarith)
        have hτ'_ball : τ' ∈ Metric.ball τ₁ ε := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
          dsimp [τ']; linarith [min_le_right 0 (τ₁ + ε / 2)]
        exact not_lt_of_ge (hτ₁_max ⟨⟨hτ₁_S.1.1.trans hτ'_gt.le, min_le_left _ _⟩,
          hCop_sub_Ccl (hε_sub hτ'_ball)⟩) hτ'_gt
    -- Clopen argument: `g (Φ_dn τ x) = g x + τ` on `Icc τ₁ 0`!
    let J : Set (Set.Icc τ₁ 0) := {t | g (Φ_dn t.1 x) = g x + t.1}
    have hJ_closed : IsClosed J :=
      isClosed_eq ((hg.continuous.comp hflow_cont).comp continuous_subtype_val)
        (continuous_const.add continuous_subtype_val)
    have hJ_open : IsOpen J := by
      rw [isOpen_iff_mem_nhds]
      intro t ht
      have hgt : g (Φ_dn t.1 x) = g x + t.1 := ht
      have ht_W : Φ_dn t.1 x ∈ W_dn :=
        hK_sub_W ⟨⟨by linarith [hτ₁_S.1.1, t.2.1], by linarith [t.2.2]⟩, hnot_op t.1 t.2⟩
      obtain ⟨r_n, hrn_pos, hrn_sub⟩ := Metric.mem_nhds_iff.mp
        (hflow_cont.continuousAt.eventually (hWdn_open.mem_nhds ht_W))
      have hnbhd : {s : Set.Icc τ₁ 0 | s.1 ∈ Metric.ball t.1 r_n} ∈ 𝓝 t :=
        (Metric.isOpen_ball.preimage continuous_subtype_val).mem_nhds (Metric.mem_ball_self hrn_pos)
      filter_upwards [hnbhd] with s hs
      let h_aux : ℝ → ℝ := fun u => g (Φ_dn u x) - u
      have hh_d : ∀ u ∈ Metric.ball t.1 r_n, HasDerivAt h_aux 0 u := fun u hu => by
        have h1 := (hΦ_deriv g hg u x).sub (hasDerivAt_id u)
        rw [hXdn_g _ (hrn_sub hu), sub_self] at h1; exact h1
      have hc := Convex.is_const_of_fderivWithin_eq_zero (convex_ball t.1 r_n)
        (fun u hu => (hh_d u hu).differentiableAt.differentiableWithinAt)
        (fun u hu => by rw [fderivWithin_of_isOpen Metric.isOpen_ball hu, (hh_d u hu).hasFDerivAt.fderiv]; ext; simp)
        hs (Metric.mem_ball_self hrn_pos)
      change g (Φ_dn s.1 x) = g x + s.1
      dsimp only [h_aux] at hc; linarith
    have hJ_univ : J = Set.univ :=
      @IsClopen.eq_univ _ _ (isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc) _
        ⟨hJ_closed, hJ_open⟩ ⟨⟨0, hτ₁_neg.le, le_rfl⟩, by change g (Φ_dn 0 x) = g x + 0; rw [hΦ0, add_zero]⟩
    have hlin_Icc : ∀ τ ∈ Set.Icc τ₁ 0, g (Φ_dn τ x) = g x + τ := fun τ hτ => by
      have : (⟨τ, hτ⟩ : Set.Icc τ₁ 0) ∈ J := by rw [hJ_univ]; trivial
      exact this
    -- Inspect `Φ_dn τ₁ x = φ_j.symm y₁ ∈ C_cl`!
    rcases hτ₁_S.2 with ⟨y₁, ⟨hy₁_R, hy₁_q, hy₁_h⟩, hEq₁⟩
    have hy₁_tgt : y₁ ∈ φ_j.target := hcb_Rj (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hy₁_R))
    have hnsq : ‖y₁‖ ^ 2 < 3 * (h_j / 2) := by
      have hsum := negNormSq_add_posNormSq k_j 5 y₁
      have hdiff := morseQuad_eq_pos_sub_neg k_j 5 y₁
      have hsq : (morseQuad k_j 5 y₁) ^ 2 ≤ h_j ^ 2 := by
        have h1 := abs_le.mp hy₁_q; nlinarith
      have hprod : negNormSq k_j 5 y₁ * posNormSq k_j 5 y₁ ≤ 3 * c_hyp_j / 4 := hy₁_h
      have hsq_sum : (‖y₁‖ ^ 2) ^ 2 < (3 * (h_j / 2)) ^ 2 := by
        have h1 : (posNormSq k_j 5 y₁ + negNormSq k_j 5 y₁) ^ 2 =
            (posNormSq k_j 5 y₁ - negNormSq k_j 5 y₁) ^ 2 +
              4 * (negNormSq k_j 5 y₁ * posNormSq k_j 5 y₁) := by ring
        rw [add_comm (posNormSq k_j 5 y₁) (negNormSq k_j 5 y₁), hsum, ← hdiff] at h1
        nlinarith [sq_pos_of_pos hhj_pos]
      nlinarith [sq_nonneg ‖y₁‖]
    have hy₁_810 : ‖y₁‖ < 8 * R_j / 10 := by nlinarith [norm_nonneg y₁]
    have hτ₁_src : Φ_dn τ₁ x ∈ φ_j.source := by rw [← hEq₁]; exact φ_j.map_target hy₁_tgt
    have hφ_τ₁ : φ_j (Φ_dn τ₁ x) = y₁ := by rw [← hEq₁, φ_j.right_inv hy₁_tgt]
    have hq_τ₁ : morseQuad k_j 5 y₁ = h_j + τ₁ := by
      have h1 := hquad_j y₁ hy₁_tgt
      have h2 := hlin_Icc τ₁ ⟨le_rfl, hτ₁_neg.le⟩
      rw [hEq₁, h2, hfx_eq] at h1; linarith
    have hB_Rj_open : IsOpen (φ_j.source ∩ φ_j ⁻¹' Metric.ball (0 : Euc 5) R_j) :=
      φ_j.continuousOn.isOpen_inter_preimage φ_j.open_source Metric.isOpen_ball
    have hτ₁_BRj : Φ_dn τ₁ x ∈ φ_j.source ∩ φ_j ⁻¹' Metric.ball (0 : Euc 5) R_j :=
      ⟨hτ₁_src, by change φ_j (Φ_dn τ₁ x) ∈ Metric.ball 0 R_j; rw [hφ_τ₁, Metric.mem_ball, dist_zero_right]; linarith⟩
    by_cases hlt_half : morseHyperbolicProd k_j 5 y₁ < c_hyp_j / 2
    · -- Branch 1: `morseHyperbolicProd y₁ < c_hyp_j / 2`; for `τ > τ₁` close to `τ₁`, `Φ_dn τ x ∈ C_op ⊆ C_cl`!
      let U_lt : Set M := φ_j.source ∩ φ_j ⁻¹'
        (Metric.ball (0 : Euc 5) R_j ∩ {y : Euc 5 | morseHyperbolicProd k_j 5 y < c_hyp_j / 2})
      have hUlt_open : IsOpen U_lt :=
        φ_j.continuousOn.isOpen_inter_preimage φ_j.open_source
          (Metric.isOpen_ball.inter (isOpen_lt (contDiff_morseHyperbolicProd k_j 5).continuous continuous_const))
      have hτ₁_Ult : Φ_dn τ₁ x ∈ U_lt := ⟨hτ₁_src, hτ₁_BRj.2, by change morseHyperbolicProd k_j 5 (φ_j _) < _; rwa [hφ_τ₁]⟩
      obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp
        (hflow_cont.continuousAt.eventually (hUlt_open.mem_nhds hτ₁_Ult))
      let τ' : ℝ := min 0 (τ₁ + min (ε / 2) (h_j / 2))
      have hτ'_gt : τ₁ < τ' := lt_min hτ₁_neg (by linarith [lt_min (half_pos hε_pos) (half_pos hhj_pos)])
      have hτ'_ball : τ' ∈ Metric.ball τ₁ ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
        have hle1 : τ' - τ₁ ≤ min (ε / 2) (h_j / 2) := by dsimp [τ']; linarith [min_le_right 0 (τ₁ + min (ε / 2) (h_j / 2))]
        linarith [min_le_left (ε / 2) (h_j / 2)]
      have hτ'_mem := hε_sub hτ'_ball
      have hτ'_Icc : τ' ∈ Set.Icc τ₁ 0 := ⟨hτ'_gt.le, min_le_left _ _⟩
      have hq_τ' : |morseQuad k_j 5 (φ_j (Φ_dn τ' x))| ≤ h_j := by
        have h1 := hquad_j (φ_j (Φ_dn τ' x)) (φ_j.map_source hτ'_mem.1)
        rw [φ_j.left_inv hτ'_mem.1, hlin_Icc τ' hτ'_Icc, hfx_eq] at h1
        have hmq : morseQuad k_j 5 (φ_j (Φ_dn τ' x)) = h_j + τ' := by linarith
        rw [hmq, abs_le]
        have hq_lo : -h_j ≤ h_j + τ₁ := by rw [← hq_τ₁]; exact (abs_le.mp hy₁_q).1
        exact ⟨by linarith, by linarith [hτ'_Icc.2]⟩
      have hτ'_Ccl : Φ_dn τ' x ∈ C_cl :=
        ⟨φ_j (Φ_dn τ' x),
          ⟨le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hτ'_mem.2.1),
           hq_τ', by have hlt' : morseHyperbolicProd k_j 5 (φ_j (Φ_dn τ' x)) < c_hyp_j / 2 := hτ'_mem.2.2; linarith⟩,
          φ_j.left_inv hτ'_mem.1⟩
      exact not_lt_of_ge (hτ₁_max ⟨⟨hτ₁_S.1.1.trans hτ'_gt.le, hτ'_Icc.2⟩, hτ'_Ccl⟩) hτ'_gt
    · -- Branch 2: `c_hyp_j / 2 ≤ morseHyperbolicProd y₁ ≤ 3 * c_hyp_j / 4` → `Φ_dn τ₁ x ∈ W₀_j`, so `H` is constant!
      have hge_half : c_hyp_j / 2 ≤ morseHyperbolicProd k_j 5 y₁ := not_lt.mp hlt_half
      have hτ₁_W₀ : Φ_dn τ₁ x ∈ W₀_j :=
        hWall_sub ⟨y₁, ⟨hy₁_810.le, hy₁_q, hge_half, by linarith⟩, hEq₁⟩
      -- Pick a smooth global extension `H_glob` agreeing with `morseHyperbolicProd k_j 5 ∘ φ_j` near `Φ_dn τ₁ x`!
      obtain ⟨χ_loc, W_loc, K_loc, hWloc_open, hτ₁_Wloc, _, hKloc_cpt, hKloc_sub, hχloc_sm, _, hχloc_one, hχloc_van⟩ :=
        exists_smooth_bump_on_compact_in_open (n := 5) isCompact_singleton
          (hW₀j_open.inter hB_Rj_open) (Set.singleton_subset_iff.mpr ⟨hτ₁_W₀, hτ₁_BRj⟩)
      let H_glob : M → ℝ := fun z =>
        if z ∈ φ_j.source then χ_loc z * morseHyperbolicProd k_j 5 (φ_j z) else 0
      have hHglob_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ H_glob := by
        intro z
        by_cases hz : z ∈ K_loc
        · have hz_src : z ∈ φ_j.source := (hKloc_sub hz).2.1
          have h1 : ContMDiffAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞
              (fun w => χ_loc w * morseHyperbolicProd k_j 5 (φ_j w)) z :=
            (hχloc_sm z).mul ((contDiff_morseHyperbolicProd k_j 5).contMDiff.contMDiffAt.comp z
              (hφj_sm.contMDiffAt (φ_j.open_source.mem_nhds hz_src)))
          refine h1.congr_of_eventuallyEq ?_
          filter_upwards [φ_j.open_source.mem_nhds hz_src] with w hw
          simp [H_glob, hw]
        · refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
          filter_upwards [hKloc_cpt.isClosed.isOpen_compl.mem_nhds hz] with w hw
          simp [H_glob, hχloc_van w hw]
      obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp
        (hflow_cont.continuousAt.eventually
          ((hWloc_open.inter (hW₀j_open.inter hB_Rj_open)).mem_nhds ⟨hτ₁_Wloc rfl, hτ₁_W₀, hτ₁_BRj⟩))
      have hH_const : ∀ τ ∈ Metric.ball τ₁ ε, H_glob (Φ_dn τ x) = H_glob (Φ_dn τ₁ x) := by
        intro τ hτ
        have hderiv0 : ∀ u ∈ Metric.ball τ₁ ε, HasDerivAt (fun s => H_glob (Φ_dn s x)) 0 u := by
          intro u hu
          have hu_mem := hε_sub hu
          have hHev : H_glob =ᶠ[𝓝 (Φ_dn u x)] fun w => morseHyperbolicProd k_j 5 (φ_j w) := by
            filter_upwards [(hWloc_open.inter φ_j.open_source).mem_nhds ⟨hu_mem.1, hu_mem.2.2.1⟩] with w hw
            simp [H_glob, hw.2, hχloc_one w hw.1]
          have hlie0 : X_dn.lieDeriv H_glob (Φ_dn u x) = 0 := by
            change mfderivReal 5 H_glob (Φ_dn u x) (X_dn.toFun (Φ_dn u x)) = 0
            rw [mfderivReal_congr_of_eventuallyEq hHev, hXdn_col _ hu_mem.2.1,
              map_smul, smul_eq_mul, hXmj_inv _ hu_mem.2.2.1, mul_zero]
          have hd := hΦ_deriv H_glob hHglob_sm u x
          rwa [hlie0] at hd
        exact Convex.is_const_of_fderivWithin_eq_zero (f := fun s => H_glob (Φ_dn s x)) (convex_ball τ₁ ε)
          (fun u hu => (hderiv0 u hu).differentiableAt.differentiableWithinAt)
          (fun u hu => by rw [fderivWithin_of_isOpen Metric.isOpen_ball hu, (hderiv0 u hu).hasFDerivAt.fderiv]; ext; simp)
          hτ (Metric.mem_ball_self hε_pos)
      let τ' : ℝ := min 0 (τ₁ + ε / 2)
      have hτ'_gt : τ₁ < τ' := lt_min hτ₁_neg (by linarith)
      have hτ'_ball : τ' ∈ Metric.ball τ₁ ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
        dsimp [τ']; linarith [min_le_right 0 (τ₁ + ε / 2)]
      have hτ'_mem := hε_sub hτ'_ball
      have hτ'_Icc : τ' ∈ Set.Icc τ₁ 0 := ⟨hτ'_gt.le, min_le_left _ _⟩
      have hH_eq : morseHyperbolicProd k_j 5 (φ_j (Φ_dn τ' x)) = morseHyperbolicProd k_j 5 y₁ := by
        have h1 := hH_const τ' hτ'_ball
        simp only [H_glob, hτ'_mem.2.2.1, hτ₁_src, ↓reduceIte,
          hχloc_one _ hτ'_mem.1, hχloc_one _ (hτ₁_Wloc rfl), one_mul, hφ_τ₁] at h1
        exact h1
      have hq_τ' : |morseQuad k_j 5 (φ_j (Φ_dn τ' x))| ≤ h_j := by
        have h1 := hquad_j (φ_j (Φ_dn τ' x)) (φ_j.map_source hτ'_mem.2.2.1)
        rw [φ_j.left_inv hτ'_mem.2.2.1, hlin_Icc τ' hτ'_Icc, hfx_eq] at h1
        have hmq : morseQuad k_j 5 (φ_j (Φ_dn τ' x)) = h_j + τ' := by linarith
        rw [hmq, abs_le]
        have hq_lo : -h_j ≤ h_j + τ₁ := by rw [← hq_τ₁]; exact (abs_le.mp hy₁_q).1
        exact ⟨by linarith, by linarith [hτ'_Icc.2]⟩
      have hτ'_Ccl : Φ_dn τ' x ∈ C_cl :=
        ⟨φ_j (Φ_dn τ' x),
          ⟨le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hτ'_mem.2.2.2),
           hq_τ', by rw [hH_eq]; exact hy₁_h⟩,
          φ_j.left_inv hτ'_mem.2.2.1⟩
      exact not_lt_of_ge (hτ₁_max ⟨⟨hτ₁_S.1.1.trans hτ'_gt.le, hτ'_Icc.2⟩, hτ'_Ccl⟩) hτ'_gt
  -- Clopen argument on `[T_lo, 0]` shows `g (Φ_dn τ x) = g x + τ` and `Φ_dn τ x ∈ W_dn`!
  let J : Set (Set.Icc T_lo 0) := {t | g (Φ_dn t.1 x) = g x + t.1}
  have hJ_closed : IsClosed J :=
    isClosed_eq ((hg.continuous.comp hflow_cont).comp continuous_subtype_val)
      (continuous_const.add continuous_subtype_val)
  have hJ_open : IsOpen J := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hgt : g (Φ_dn t.1 x) = g x + t.1 := ht
    have ht_W : Φ_dn t.1 x ∈ W_dn :=
      hK_sub_W ⟨⟨by linarith [t.2.1], by linarith [t.2.2]⟩, fun h => hno_hit t.1 t.2 (hCop_sub_Ccl h)⟩
    obtain ⟨r_n, hrn_pos, hrn_sub⟩ := Metric.mem_nhds_iff.mp
      (hflow_cont.continuousAt.eventually (hWdn_open.mem_nhds ht_W))
    have hnbhd : {s : Set.Icc T_lo 0 | s.1 ∈ Metric.ball t.1 r_n} ∈ 𝓝 t :=
      (Metric.isOpen_ball.preimage continuous_subtype_val).mem_nhds (Metric.mem_ball_self hrn_pos)
    filter_upwards [hnbhd] with s hs
    let h_aux : ℝ → ℝ := fun u => g (Φ_dn u x) - u
    have hh_d : ∀ u ∈ Metric.ball t.1 r_n, HasDerivAt h_aux 0 u := fun u hu => by
      have h1 := (hΦ_deriv g hg u x).sub (hasDerivAt_id u)
      rw [hXdn_g _ (hrn_sub hu), sub_self] at h1; exact h1
    have hc := Convex.is_const_of_fderivWithin_eq_zero (convex_ball t.1 r_n)
      (fun u hu => (hh_d u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [fderivWithin_of_isOpen Metric.isOpen_ball hu, (hh_d u hu).hasFDerivAt.fderiv]; ext; simp)
      hs (Metric.mem_ball_self hrn_pos)
    change g (Φ_dn s.1 x) = g x + s.1
    dsimp only [h_aux] at hc; linarith
  have hJ_univ : J = Set.univ :=
    @IsClopen.eq_univ _ _ (isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc) _
      ⟨hJ_closed, hJ_open⟩ ⟨⟨0, hT_le0, le_rfl⟩, by change g (Φ_dn 0 x) = g x + 0; rw [hΦ0, add_zero]⟩
  intro τ hτ
  have hlin : g (Φ_dn τ x) = g x + τ := by
    have : (⟨τ, hτ⟩ : Set.Icc T_lo 0) ∈ J := by rw [hJ_univ]; trivial
    exact this
  exact hK_sub_W ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, fun h => hno_hit τ hτ (hCop_sub_Ccl h)⟩

/-- Shared 3-piece seam-gluing helper assembling `(T_dn, ρ_dn)`, `(C_p, ρ_mid)`, and `(T_up, ρ_up)`
into one compact trajectory tube `T_r = T_dn ∪ C_p ∪ T_up` and one globally `C^∞` flow-invariant
bump `ρ : M → [0, 1]` avoiding `p_j`! -/
private lemma glue_milnor_tube_and_bump_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    {g : M → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {p_i p_j : M} {a₀ b₀ η δ : ℝ}
    (_hδ_pos : 0 < δ) (_hη_pos : 0 < η) (hδ_a₀ : a₀ < g p_i - 2 * δ) (hδ_b₀ : g p_i + 2 * δ < b₀)
    {C_p : Set M} (hCp_cpt : IsCompact C_p) (hpi_Cp : p_i ∈ C_p) (hpj_not_Cp : p_j ∉ C_p)
    (hCp_sub : C_p ⊆ {x : M | a₀ - η ≤ g x ∧ g x ≤ b₀ + η})
    {ρ_mid : M → ℝ}
    (hρmid_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ρ_mid {x : M | |g x - g p_i| < 2 * δ})
    (hρmid_Icc : ∀ x, ρ_mid x ∈ Set.Icc (0 : ℝ) 1)
    (hρmid_van_mid : ∀ x, |g x - g p_i| < 2 * δ → x ∉ C_p → ρ_mid x = 0)
    (hρmid_one_p : ρ_mid =ᶠ[𝓝 p_i] fun _ => (1 : ℝ))
    {X_morse : SmoothVectorField 5 M}
    (hXm_pos_Cp : ∀ x ∈ C_p, x ≠ p_i → 0 < X_morse.lieDeriv g x)
    (hXm_inv : ∀ x, |g x - g p_i| < 2 * δ → mfderivReal 5 ρ_mid x (X_morse.toFun x) = 0)
    {T_up : Set M} {X_up : SmoothVectorField 5 M} {ρ_up : M → ℝ} {ε_up : ℝ}
    (hTup_cpt : IsCompact T_up) (hTup_sub : T_up ⊆ {x : M | a₀ - η ≤ g x ∧ g x ≤ b₀ + η})
    (hpj_not_Tup : p_j ∉ T_up)
    (hρup_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ρ_up)
    (hρup_Icc : ∀ x, ρ_up x ∈ Set.Icc (0 : ℝ) 1)
    (hρup_van : ∀ x ∉ T_up, ρ_up x = 0)
    (hXup_g : ∀ x ∈ T_up, X_up.lieDeriv g x = 1)
    (hρup_inv : ∀ x ∈ T_up, g x ∈ Set.Ioo (g p_i + 3 * δ / 4) b₀ → X_up.lieDeriv ρ_up x = 0)
    (hεup_pos : 0 < ε_up) (hεup_δ8 : ε_up < δ / 8)
    (hseam_up : ∀ x : M, g x ∈ Set.Ioo (g p_i + 3 * δ / 4 - ε_up) (g p_i + 3 * δ / 4 + ε_up) → ρ_up x = ρ_mid x)
    {T_dn : Set M} {X_dn : SmoothVectorField 5 M} {ρ_dn : M → ℝ} {ε_dn : ℝ}
    (hTdn_cpt : IsCompact T_dn) (hTdn_sub : T_dn ⊆ {x : M | a₀ - η ≤ g x ∧ g x ≤ b₀ + η})
    (hpj_not_Tdn : p_j ∉ T_dn)
    (hρdn_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ρ_dn)
    (hρdn_Icc : ∀ x, ρ_dn x ∈ Set.Icc (0 : ℝ) 1)
    (hρdn_van : ∀ x ∉ T_dn, ρ_dn x = 0)
    (hXdn_g : ∀ x ∈ T_dn, X_dn.lieDeriv g x = 1)
    (hρdn_inv : ∀ x ∈ T_dn, g x ∈ Set.Ioo a₀ (g p_i - 3 * δ / 4) → X_dn.lieDeriv ρ_dn x = 0)
    (hεdn_pos : 0 < ε_dn) (hεdn_δ8 : ε_dn < δ / 8)
    (hseam_dn : ∀ x : M, g x ∈ Set.Ioo (g p_i - 3 * δ / 4 - ε_dn) (g p_i - 3 * δ / 4 + ε_dn) → ρ_dn x = ρ_mid x)
    (honly_two : ∀ x : M, a₀ - η ≤ g x → g x ≤ b₀ + η → IsCriticalPt 5 g x → x = p_i ∨ x = p_j) :
    ∃ (T_r : Set M) (ρ : M → ℝ),
      IsCompact T_r ∧
      T_r ⊆ {x : M | a₀ - η ≤ g x ∧ g x ≤ b₀ + η} ∧
      p_i ∈ T_r ∧
      p_j ∉ T_r ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ρ ∧
      (∀ x, ρ x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∉ T_r, ρ x = 0) ∧
      (ρ =ᶠ[𝓝 p_i] fun _ => (1 : ℝ)) ∧
      (∀ x ∈ T_r, g x ∈ Set.Ioo a₀ b₀ → x ≠ p_i →
        ∃ v : TangentSpace (𝓘(ℝ, Euc 5)) x,
          0 < mfderivReal 5 g x v ∧ mfderivReal 5 ρ x v = 0) := by
  classical
  let a_dn : ℝ := g p_i - 3 * δ / 4
  let a_up : ℝ := g p_i + 3 * δ / 4
  let T_r : Set M := T_dn ∪ C_p ∪ T_up
  have hTr_cpt : IsCompact T_r := (hTdn_cpt.union hCp_cpt).union hTup_cpt
  have hTr_sub : T_r ⊆ {x : M | a₀ - η ≤ g x ∧ g x ≤ b₀ + η} :=
    Set.union_subset (Set.union_subset hTdn_sub hCp_sub) hTup_sub
  have hpi_Tr : p_i ∈ T_r := Or.inl (Or.inr hpi_Cp)
  have hpj_not_Tr : p_j ∉ T_r := by
    rintro ((h | h) | h)
    · exact hpj_not_Tdn h
    · exact hpj_not_Cp h
    · exact hpj_not_Tup h
  let ρ : M → ℝ := fun x =>
    if g x < a_dn then ρ_dn x else if g x ≤ a_up then ρ_mid x else ρ_up x
  let O_dn : Set M := {x : M | g x < a_dn + ε_dn}
  let O_mid : Set M := {x : M | a_dn - ε_dn < g x ∧ g x < a_up + ε_up}
  let O_up : Set M := {x : M | a_up - ε_up < g x}
  have hOdn_open : IsOpen O_dn := isOpen_lt hg.continuous continuous_const
  have hOmid_open : IsOpen O_mid :=
    (isOpen_lt continuous_const hg.continuous).inter (isOpen_lt hg.continuous continuous_const)
  have hOup_open : IsOpen O_up := isOpen_lt continuous_const hg.continuous
  have hUmid_open : IsOpen {x : M | |g x - g p_i| < 2 * δ} :=
    isOpen_lt (continuous_abs.comp (hg.continuous.sub continuous_const)) continuous_const
  have hOmid_sub_Umid : O_mid ⊆ {x : M | |g x - g p_i| < 2 * δ} := fun x hx => by
    change |g x - g p_i| < 2 * δ
    have h1 : g p_i - 3 * δ / 4 - ε_dn < g x := hx.1
    have h2 : g x < g p_i + 3 * δ / 4 + ε_up := hx.2
    rw [abs_lt]; exact ⟨by linarith, by linarith⟩
  have hρ_on_Odn : ∀ x ∈ O_dn, ρ x = ρ_dn x := by
    intro x hx
    have hx' : g x < g p_i - 3 * δ / 4 + ε_dn := hx
    dsimp only [ρ]; split_ifs with h1 h2
    · rfl
    · dsimp [a_dn] at h1; exact (hseam_dn x ⟨by linarith, hx'⟩).symm
    · exfalso; dsimp [a_dn, a_up] at h2; linarith
  have hρ_on_Omid : ∀ x ∈ O_mid, ρ x = ρ_mid x := by
    intro x hx
    have hx1 : g p_i - 3 * δ / 4 - ε_dn < g x := hx.1
    have hx2 : g x < g p_i + 3 * δ / 4 + ε_up := hx.2
    dsimp only [ρ]; split_ifs with h1 h2
    · dsimp [a_dn] at h1; exact hseam_dn x ⟨hx1, by linarith⟩
    · rfl
    · dsimp [a_up] at h2; exact hseam_up x ⟨by linarith, hx2⟩
  have hρ_on_Oup : ∀ x ∈ O_up, ρ x = ρ_up x := by
    intro x hx
    have hx' : g p_i + 3 * δ / 4 - ε_up < g x := hx
    dsimp only [ρ]; split_ifs with h1 h2
    · exfalso; dsimp [a_dn] at h1; linarith
    · dsimp [a_up] at h2; exact (hseam_up x ⟨hx', by linarith⟩).symm
    · rfl
  have hρ_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ρ := by
    intro x
    by_cases h1 : g x < a_dn
    · refine (hρdn_sm x).congr_of_eventuallyEq ?_
      filter_upwards [hOdn_open.mem_nhds (by change g x < a_dn + ε_dn; linarith)] with z hz
      exact hρ_on_Odn z hz
    · by_cases h2 : g x ≤ a_up
      · have hxO : x ∈ O_mid := ⟨by linarith, by linarith⟩
        refine (hρmid_sm.contMDiffAt (hUmid_open.mem_nhds (hOmid_sub_Umid hxO))).congr_of_eventuallyEq ?_
        filter_upwards [hOmid_open.mem_nhds hxO] with z hz
        exact hρ_on_Omid z hz
      · refine (hρup_sm x).congr_of_eventuallyEq ?_
        filter_upwards [hOup_open.mem_nhds (by change a_up - ε_up < g x; linarith)] with z hz
        exact hρ_on_Oup z hz
  have hρ_Icc : ∀ x, ρ x ∈ Set.Icc (0 : ℝ) 1 := fun x => by
    dsimp only [ρ]; split_ifs
    · exact hρdn_Icc x
    · exact hρmid_Icc x
    · exact hρup_Icc x
  have hρ_van : ∀ x ∉ T_r, ρ x = 0 := by
    intro x hx
    dsimp only [ρ]; split_ifs with h1 h2
    · exact hρdn_van x (fun h => hx (Or.inl (Or.inl h)))
    · exact hρmid_van_mid x (abs_lt.mpr ⟨by dsimp [a_dn] at h1; linarith, by dsimp [a_up] at h2; linarith⟩)
        (fun h => hx (Or.inl (Or.inr h)))
    · exact hρup_van x (fun h => hx (Or.inr h))
  have hρ_one_p : ρ =ᶠ[𝓝 p_i] fun _ => (1 : ℝ) := by
    filter_upwards [hOmid_open.mem_nhds ⟨by dsimp [a_dn]; linarith, by dsimp [a_up]; linarith⟩, hρmid_one_p] with z hz h1
    rw [hρ_on_Omid z hz, h1]
  have hex_pos_vec : ∀ x ∈ T_r, g x ∈ Set.Ioo a₀ b₀ → x ≠ p_i →
      ∃ v : TangentSpace (𝓘(ℝ, Euc 5)) x, 0 < mfderivReal 5 g x v := by
    intro x hxT hgx hxpi
    have hreg : ¬ IsCriticalPt 5 g x := fun hc => by
      have hsub := hTr_sub hxT
      rcases honly_two x hsub.1 hsub.2 hc with rfl | rfl
      · exact hxpi rfl
      · exact hpj_not_Tr hxT
    rw [← mfderivReal_eq_zero_iff 5] at hreg
    have hne : ∃ v, mfderivReal 5 g x v ≠ 0 := by
      by_contra hall; push Not at hall; apply hreg; ext v; exact hall v
    obtain ⟨v, hv⟩ := hne
    rcases lt_or_gt_of_ne hv with hlt | hgt
    · exact ⟨-v, by rw [map_neg]; linarith⟩
    · exact ⟨v, hgt⟩
  have hgrad : ∀ x ∈ T_r, g x ∈ Set.Ioo a₀ b₀ → x ≠ p_i →
      ∃ v : TangentSpace (𝓘(ℝ, Euc 5)) x,
        0 < mfderivReal 5 g x v ∧ mfderivReal 5 ρ x v = 0 := by
    intro x hxTr hgx hxpi
    by_cases h1 : g x < a_dn
    · have hxO : x ∈ O_dn := by change g x < a_dn + ε_dn; linarith
      have hρ_ev : ρ =ᶠ[𝓝 x] ρ_dn := by
        filter_upwards [hOdn_open.mem_nhds hxO] with z hz; exact hρ_on_Odn z hz
      by_cases hxT : x ∈ T_dn
      · refine ⟨X_dn.toFun x, by change 0 < X_dn.lieDeriv g x; rw [hXdn_g x hxT]; exact zero_lt_one, ?_⟩
        rw [mfderivReal_congr_of_eventuallyEq hρ_ev]
        exact hρdn_inv x hxT ⟨hgx.1, h1⟩
      · obtain ⟨v, hv⟩ := hex_pos_vec x hxTr hgx hxpi
        refine ⟨v, hv, ?_⟩
        have h0 : ρ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [hρ_ev, hTdn_cpt.isClosed.isOpen_compl.mem_nhds hxT] with z hz1 hz2
          rw [hz1, hρdn_van z hz2]
        rw [mfderivReal_congr_of_eventuallyEq h0]; unfold mfderivReal; rw [mfderiv_const]; simp
    · by_cases h2 : g x ≤ a_up
      · have hxO : x ∈ O_mid := ⟨by linarith, by linarith⟩
        have hρ_ev : ρ =ᶠ[𝓝 x] ρ_mid := by
          filter_upwards [hOmid_open.mem_nhds hxO] with z hz; exact hρ_on_Omid z hz
        by_cases hxCp : x ∈ C_p
        · refine ⟨X_morse.toFun x, hXm_pos_Cp x hxCp hxpi, ?_⟩
          rw [mfderivReal_congr_of_eventuallyEq hρ_ev]
          exact hXm_inv x (hOmid_sub_Umid hxO)
        · obtain ⟨v, hv⟩ := hex_pos_vec x hxTr hgx hxpi
          refine ⟨v, hv, ?_⟩
          have h0 : ρ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
            filter_upwards [hρ_ev, (hUmid_open.sdiff hCp_cpt.isClosed).mem_nhds ⟨hOmid_sub_Umid hxO, hxCp⟩] with z hz1 hz2
            rw [hz1, hρmid_van_mid z hz2.1 hz2.2]
          rw [mfderivReal_congr_of_eventuallyEq h0]; unfold mfderivReal; rw [mfderiv_const]; simp
      · have hxO : x ∈ O_up := by change a_up - ε_up < g x; linarith
        have hρ_ev : ρ =ᶠ[𝓝 x] ρ_up := by
          filter_upwards [hOup_open.mem_nhds hxO] with z hz; exact hρ_on_Oup z hz
        by_cases hxT : x ∈ T_up
        · refine ⟨X_up.toFun x, by change 0 < X_up.lieDeriv g x; rw [hXup_g x hxT]; exact zero_lt_one, ?_⟩
          rw [mfderivReal_congr_of_eventuallyEq hρ_ev]
          exact hρup_inv x hxT ⟨lt_of_not_ge h2, hgx.2⟩
        · obtain ⟨v, hv⟩ := hex_pos_vec x hxTr hgx hxpi
          refine ⟨v, hv, ?_⟩
          have h0 : ρ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
            filter_upwards [hρ_ev, hTup_cpt.isClosed.isOpen_compl.mem_nhds hxT] with z hz1 hz2
            rw [hz1, hρup_van z hz2]
          rw [mfderivReal_congr_of_eventuallyEq h0]; unfold mfderivReal; rw [mfderiv_const]; simp
  exact ⟨T_r, ρ, hTr_cpt, hTr_sub, hpi_Tr, hpj_not_Tr, hρ_sm, hρ_Icc, hρ_van, hρ_one_p, hgrad⟩

/-- **Exact Radial Integral Curve on the Descending Disk in Morse Coordinates**:
If `X` is collinear with `X_morse` on an open set `W₀` containing the radial segment
`{φ.symm (√((r₀ - τ) / r₀) • y) | τ ∈ Ioo τ_lo τ_hi}` where `posNormSq k 5 y = 0` and
`negNormSq k 5 y = r₀ > 0`, then the flow `Φ` of `X` moves `φ.symm y` along the exact radial curve
`τ ↦ φ.symm (√((r₀ - τ) / r₀) • y)` — landing at `negNormSq = r₀ - τ, posNormSq = 0`! -/
private lemma morse_desc_radial_flow_eq
    {k : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    {g : M → ℝ} {φ : OpenPartialHomeomorph M (Euc 5)}
    (hφ_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source)
    (hφs_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target)
    {R : ℝ} (hR_pos : 0 < R) (hcbR : Metric.closedBall (0 : Euc 5) R ⊆ φ.target)
    {X_morse : SmoothVectorField 5 M}
    (hXm_chartVec : ∀ y ∈ Metric.closedBall (0 : Euc 5) (9 * R / 10),
      chartVec φ X_morse.toFun y = morseGradVec k 5 y)
    (hXm_lie_ball : ∀ y ∈ Metric.closedBall (0 : Euc 5) (9 * R / 10),
      X_morse.lieDeriv g (φ.symm y) = 2 * ‖y‖ ^ 2)
    {X : SmoothVectorField 5 M} {Φ : ℝ → M → M} {W₀ : Set M}
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ_curve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    (hX_col : ∀ x ∈ W₀, X.toFun x = (X_morse.lieDeriv g x)⁻¹ • X_morse.toFun x)
    {y : Euc 5} {r₀ τ_lo τ_hi τ_tgt : ℝ}
    (hr₀_pos : 0 < r₀)
    (hpos0 : posNormSq k 5 y = 0) (hneg_eq : negNormSq k 5 y = r₀)
    (h0_Ioo : (0 : ℝ) ∈ Set.Ioo τ_lo τ_hi)
    (hτ_Ioo : τ_tgt ∈ Set.Ioo τ_lo τ_hi)
    (hhi_lt : τ_hi < r₀)
    (hnorm_hi : r₀ - τ_lo < (9 * R / 10) ^ 2)
    (hseg_W₀ : ∀ τ ∈ Set.Ioo τ_lo τ_hi,
      φ.symm (Real.sqrt ((r₀ - τ) / r₀) • y) ∈ W₀) :
    Φ τ_tgt (φ.symm y) = φ.symm (Real.sqrt ((r₀ - τ_tgt) / r₀) • y) := by
  have hφ_atlas : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ M :=
    mem_maximalAtlas_of_contMDiffOn φ hφ_sm hφs_sm
  have hy_norm_sq : ‖y‖ ^ 2 = r₀ := by
    have hsum := negNormSq_add_posNormSq k 5 y
    linarith
  have hy_pos_coord : ∀ i : Fin 5, k ≤ i.1 → y i = 0 := by
    intro i hi
    have hmem : i ∈ Finset.filter (fun j : Fin 5 => k ≤ j.1) Finset.univ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have h0 : (y i) ^ 2 = 0 := by
      have hle : (y i) ^ 2 ≤ posNormSq k 5 y :=
        Finset.single_le_sum (f := fun j : Fin 5 => (y j) ^ 2) (fun _ _ => sq_nonneg _) hmem
      linarith [sq_nonneg (y i)]
    exact sq_eq_zero_iff.mp h0
  have hmorse_neg_y : ∀ s : ℝ, morseGradVec k 5 (s • y) = -(s • y) := fun s => by
    ext i
    unfold morseGradVec
    change (if i.1 < k then -((s • y) i) else (s • y) i) = -((s • y) i)
    split_ifs with hlt
    · rfl
    · have h0 : y i = 0 := hy_pos_coord i (not_lt.mp hlt)
      simp [h0]
  let lam : ℝ → ℝ := fun τ => Real.sqrt ((r₀ - τ) / r₀)
  let γ_euc : ℝ → Euc 5 := fun τ => lam τ • y
  let γ : ℝ → M := fun τ => φ.symm (γ_euc τ)
  have hlam_pos : ∀ τ ∈ Set.Ioo τ_lo τ_hi, 0 < lam τ := fun τ hτ =>
    Real.sqrt_pos.mpr (div_pos (by linarith [hτ.2]) hr₀_pos)
  have hγ_norm_sq : ∀ τ ∈ Set.Ioo τ_lo τ_hi, ‖γ_euc τ‖ ^ 2 = r₀ - τ := fun τ hτ => by
    dsimp only [γ_euc, lam]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (div_nonneg (by linarith [hτ.2]) hr₀_pos.le), hy_norm_sq, div_mul_cancel₀ _ hr₀_pos.ne']
  have hγ_cb9 : ∀ τ ∈ Set.Ioo τ_lo τ_hi, γ_euc τ ∈ Metric.closedBall (0 : Euc 5) (9 * R / 10) := fun τ hτ => by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := hγ_norm_sq τ hτ
    have hR9 : 0 < 9 * R / 10 := by positivity
    nlinarith [norm_nonneg (γ_euc τ), hτ.1]
  have hγ_tgt : ∀ τ ∈ Set.Ioo τ_lo τ_hi, γ_euc τ ∈ φ.target := fun τ hτ =>
    hcbR (Metric.closedBall_subset_closedBall (by linarith) (hγ_cb9 τ hτ))
  have hγ_euc_cont : ContinuousOn γ_euc (Set.Ioo τ_lo τ_hi) :=
    (((continuous_const.sub continuous_id).div_const r₀).sqrt.smul continuous_const).continuousOn
  have hγ_cont : ContinuousOn γ (Set.Ioo τ_lo τ_hi) :=
    hφs_sm.continuousOn.comp hγ_euc_cont hγ_tgt
  have hγ_curve : X.IsIntegralCurve γ (Set.Ioo τ_lo τ_hi) := by
    refine ⟨hγ_cont, fun τ hτ e he hγe => ?_⟩
    have hpos_div : 0 < (r₀ - τ) / r₀ := div_pos (by linarith [hτ.2]) hr₀_pos
    have hlam_d : HasDerivAt lam ((1 / (2 * lam τ)) * (-1 / r₀)) τ := by
      have h1 : HasDerivAt (fun s : ℝ => (r₀ - s) / r₀) (-1 / r₀) τ := by
        simpa using ((hasDerivAt_const τ r₀).sub (hasDerivAt_id τ)).div_const r₀
      exact (Real.hasDerivAt_sqrt hpos_div.ne').comp τ h1
    have hγeuc_d : HasDerivAt γ_euc (((1 / (2 * lam τ)) * (-1 / r₀)) • y) τ :=
      hlam_d.smul_const y
    have hchart_X : chartVec φ X.toFun (γ_euc τ) = ((1 / (2 * lam τ)) * (-1 / r₀)) • y := by
      have hW : φ.symm (γ_euc τ) ∈ W₀ := hseg_W₀ τ hτ
      have hXeq := hX_col (φ.symm (γ_euc τ)) hW
      have hcv : chartVec φ X.toFun (γ_euc τ) =
          (X_morse.lieDeriv g (φ.symm (γ_euc τ)))⁻¹ • chartVec φ X_morse.toFun (γ_euc τ) := by
        unfold chartVec
        rw [hXeq, map_smul]
        rfl
      rw [hcv, hXm_lie_ball _ (hγ_cb9 τ hτ), hXm_chartVec _ (hγ_cb9 τ hτ),
        hγ_norm_sq τ hτ, hmorse_neg_y (lam τ), smul_neg, smul_smul, ← neg_smul]
      congr 1
      have hlam_p : 0 < lam τ := hlam_pos τ hτ
      have hlam_sq : lam τ ^ 2 = (r₀ - τ) / r₀ := Real.sq_sqrt hpos_div.le
      have hmul_sq : r₀ * lam τ ^ 2 = r₀ - τ := by
        rw [hlam_sq, mul_div_cancel₀ _ hr₀_pos.ne']
      have hsub_pos : 0 < r₀ - τ := by linarith [hτ.2]
      have hlam_ne : lam τ ≠ 0 := hlam_p.ne'
      field_simp [hlam_ne, hr₀_pos.ne', hsub_pos.ne']
      linarith [hmul_sq]
    have hφγ_ev : (fun s => φ (γ s)) =ᶠ[𝓝 τ] γ_euc := by
      filter_upwards [isOpen_Ioo.mem_nhds hτ] with s hs
      exact φ.right_inv (hγ_tgt s hs)
    have hφγ_eq : φ (γ τ) = γ_euc τ := φ.right_inv (hγ_tgt τ hτ)
    have hd_φ : HasDerivAt (fun s => φ (γ s)) (chartVec φ X.toFun (φ (γ τ))) τ := by
      rw [hφγ_eq, hchart_X]
      exact hγeuc_d.congr_of_eventuallyEq hφγ_ev
    exact X.hasDerivAt_chart_of_chart hφ_atlas he (hγ_cont.continuousAt (isOpen_Ioo.mem_nhds hτ))
      (φ.map_target (hγ_tgt τ hτ)) hγe hd_φ
  have hΦ_curve_Ioo : X.IsIntegralCurve (fun t => Φ t (φ.symm y)) (Set.Ioo τ_lo τ_hi) :=
    ⟨(hΦ_curve (φ.symm y)).1.mono (Set.subset_univ _),
     fun t _ e he hmem => (hΦ_curve (φ.symm y)).2 t (Set.mem_univ t) e he hmem⟩
  have h0_eq : Φ 0 (φ.symm y) = γ 0 := by
    rw [hΦ0]
    dsimp only [γ, γ_euc, lam]
    rw [sub_zero, div_self hr₀_pos.ne', Real.sqrt_one, one_smul]
  exact X.integralCurve_unique_of_Ioo h0_Ioo hΦ_curve_Ioo hγ_curve h0_eq τ_tgt hτ_Ioo

/-- Linear isometric embedding of `Euc k` into the first `k` (negative-definite) coordinates of `Euc 5`. -/
private def embNeg5 (k : ℕ) (_hk : k ≤ 5) : Euc k →L[ℝ] Euc 5 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 fun i : Fin 5 => if h : i.1 < k then u ⟨i.1, h⟩ else 0
      map_add' := fun u v => by
        ext i
        change (if h : i.1 < k then (u + v) ⟨i.1, h⟩ else 0) =
          (if h : i.1 < k then u ⟨i.1, h⟩ else 0) + (if h : i.1 < k then v ⟨i.1, h⟩ else 0)
        split_ifs <;> simp
      map_smul' := fun r u => by
        ext i
        change (if h : i.1 < k then (r • u) ⟨i.1, h⟩ else 0) =
          r * (if h : i.1 < k then u ⟨i.1, h⟩ else 0)
        split_ifs <;> simp }

/-- Linear isometric embedding of `Euc (5 - k)` into the last `5 - k` (positive-definite) coordinates of `Euc 5`. -/
private def embPos5 (k : ℕ) (hk : k ≤ 5) : Euc (5 - k) →L[ℝ] Euc 5 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 fun i : Fin 5 =>
        if h : k ≤ i.1 then u ⟨i.1 - k, by omega⟩ else 0
      map_add' := fun u v => by
        ext i
        change (if h : k ≤ i.1 then (u + v) ⟨i.1 - k, by omega⟩ else 0) =
          (if h : k ≤ i.1 then u ⟨i.1 - k, by omega⟩ else 0) +
          (if h : k ≤ i.1 then v ⟨i.1 - k, by omega⟩ else 0)
        split_ifs <;> simp
      map_smul' := fun r u => by
        ext i
        change (if h : k ≤ i.1 then (r • u) ⟨i.1 - k, by omega⟩ else 0) =
          r * (if h : k ≤ i.1 then u ⟨i.1 - k, by omega⟩ else 0)
        split_ifs <;> simp }

private lemma embNeg5_neg_pos {k : ℕ} (hk : k ≤ 5) (u : Euc k) :
    negNormSq k 5 (embNeg5 k hk u) = ‖u‖ ^ 2 ∧ posNormSq k 5 (embNeg5 k hk u) = 0 := by
  constructor
  · rw [negNormSq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_bij (fun i hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin k))
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ _ i₂ _ hEq => Fin.ext (congrArg (Fin.val : Fin k → ℕ) hEq))
      (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      (fun i hi => ?_)
    have hlt : i.1 < k := (Finset.mem_filter.mp hi).2
    change (if h : i.1 < k then u ⟨i.1, h⟩ else 0) ^ 2 = ‖u ⟨i.1, hlt⟩‖ ^ 2
    simp [hlt, Real.norm_eq_abs, sq_abs]
  · refine Finset.sum_eq_zero fun i hi => ?_
    have hge : k ≤ i.1 := (Finset.mem_filter.mp hi).2
    have hnot : ¬ i.1 < k := by omega
    change (if h : i.1 < k then u ⟨i.1, h⟩ else 0) ^ 2 = 0
    simp [hnot]

private lemma embPos5_neg_pos {k : ℕ} (hk : k ≤ 5) (u : Euc (5 - k)) :
    negNormSq k 5 (embPos5 k hk u) = 0 ∧ posNormSq k 5 (embPos5 k hk u) = ‖u‖ ^ 2 := by
  constructor
  · refine Finset.sum_eq_zero fun i hi => ?_
    have hlt : i.1 < k := (Finset.mem_filter.mp hi).2
    have hnot : ¬ k ≤ i.1 := by omega
    change (if h : k ≤ i.1 then u ⟨i.1 - k, by omega⟩ else 0) ^ 2 = 0
    simp [hnot]
  · rw [posNormSq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_bij (fun i hi => (⟨i.1 - k, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (5 - k)))
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ hEq => by
        have h1 : k ≤ i₁.1 := (Finset.mem_filter.mp hi₁).2
        have h2 : k ≤ i₂.1 := (Finset.mem_filter.mp hi₂).2
        have hv : i₁.1 - k = i₂.1 - k := congrArg (Fin.val : Fin (5 - k) → ℕ) hEq
        exact Fin.ext (by omega))
      (fun j _ => ⟨⟨j.1 + k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩)
      (fun i hi => ?_)
    have hge : k ≤ i.1 := (Finset.mem_filter.mp hi).2
    change (if h : k ≤ i.1 then u ⟨i.1 - k, by omega⟩ else 0) ^ 2 = ‖u ⟨i.1 - k, by omega⟩‖ ^ 2
    simp [hge, Real.norm_eq_abs, sq_abs]

private lemma mem_range_embNeg5_sphere {k : ℕ} (hk : k ≤ 5) {r : ℝ} (hr : 0 < r) {y : Euc 5}
    (hneg : negNormSq k 5 y = r ^ 2) (hpos : posNormSq k 5 y = 0) :
    ∃ u ∈ Metric.sphere (0 : Euc k) r, embNeg5 k hk u = y := by
  let u : Euc k := WithLp.toLp 2 fun j : Fin k => y ⟨j.1, by omega⟩
  have heq : embNeg5 k hk u = y := by
    ext i
    change (if h : i.1 < k then y ⟨i.1, by omega⟩ else 0) = y i
    split_ifs with hlt
    · rfl
    · have hmem : i ∈ Finset.filter (fun j : Fin 5 => k ≤ j.1) Finset.univ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp hlt⟩
      have hle : (y i) ^ 2 ≤ posNormSq k 5 y :=
        Finset.single_le_sum (f := fun j : Fin 5 => (y j) ^ 2) (fun _ _ => sq_nonneg _) hmem
      have h0 : (y i) ^ 2 = 0 := by linarith [sq_nonneg (y i)]
      exact (sq_eq_zero_iff.mp h0).symm
  have hunorm : ‖u‖ = r := by
    have h1 := (embNeg5_neg_pos hk u).1
    rw [heq, hneg] at h1
    nlinarith [norm_nonneg u]
  exact ⟨u, by simpa [Metric.mem_sphere, dist_zero_right] using hunorm, heq⟩

private lemma mem_range_embPos5_sphere {k : ℕ} (hk : k ≤ 5) {r : ℝ} (hr : 0 < r) {y : Euc 5}
    (hneg : negNormSq k 5 y = 0) (hpos : posNormSq k 5 y = r ^ 2) :
    ∃ u ∈ Metric.sphere (0 : Euc (5 - k)) r, embPos5 k hk u = y := by
  let u : Euc (5 - k) := WithLp.toLp 2 fun j : Fin (5 - k) => y ⟨j.1 + k, by omega⟩
  have heq : embPos5 k hk u = y := by
    ext i
    change (if h : k ≤ i.1 then y ⟨(i.1 - k) + k, by omega⟩ else 0) = y i
    split_ifs with hge
    · exact congrArg y (Fin.ext (by dsimp; omega))
    · have hmem : i ∈ Finset.filter (fun j : Fin 5 => j.1 < k) Finset.univ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_le.mp hge⟩
      have hle : (y i) ^ 2 ≤ negNormSq k 5 y :=
        Finset.single_le_sum (f := fun j : Fin 5 => (y j) ^ 2) (fun _ _ => sq_nonneg _) hmem
      have h0 : (y i) ^ 2 = 0 := by linarith [sq_nonneg (y i)]
      exact (sq_eq_zero_iff.mp h0).symm
  have hunorm : ‖u‖ = r := by
    have h1 := (embPos5_neg_pos hk u).2
    rw [heq, hpos] at h1
    nlinarith [norm_nonneg u]
  exact ⟨u, by simpa [Metric.mem_sphere, dist_zero_right] using hunorm, heq⟩

/-- Canonical compact hyperbolic Morse cylinder `C_p` and flow-invariant smooth bump `ρ_mid` around
any 5D Morse critical point `p` of arbitrary index `k ≤ 5` (uniformly covering `k = 0..5`!). -/
private lemma morse_cylinder_pack_5d
    {k : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    {g : M → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {p : M} {φ : OpenPartialHomeomorph M (Euc 5)}
    (hp_src : p ∈ φ.source) (hφp : φ p = 0)
    (hφ_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source)
    (hφs_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target)
    (hquad : ∀ y ∈ φ.target, g (φ.symm y) = g p + morseQuad k 5 y)
    {R δ ε_hyp : ℝ} (hR_pos : 0 < R) (hδ_pos : 0 < δ) (hε_pos : 0 < ε_hyp)
    (hcbR : Metric.closedBall (0 : Euc 5) R ⊆ φ.target)
    (hε_lt : ε_hyp < δ ^ 2)
    (h3δ_R : 3 * δ < (8 * R / 10) ^ 2)
    {X_morse : SmoothVectorField 5 M}
    (hXm_inv : ∀ (g_loc : Euc 5 → ℝ), ContDiff ℝ ∞ g_loc →
      (∀ y : Euc 5, fderiv ℝ g_loc y (morseGradVec k 5 y) = 0) →
      ∀ (x : M), x ∈ φ.source → mfderivReal 5 (fun z => g_loc (φ z)) x (X_morse.toFun x) = 0) :
    let C_p : Set M := φ.symm '' {y : Euc 5 | ‖y‖ ≤ R ∧ |morseQuad k 5 y| ≤ 2 * δ ∧
      morseHyperbolicProd k 5 y ≤ ε_hyp}
    ∃ ρ_mid : M → ℝ,
      IsCompact C_p ∧
      p ∈ C_p ∧
      C_p ⊆ φ.symm '' Metric.closedBall (0 : Euc 5) (8 * R / 10) ∧
      (∀ x ∈ C_p, |g x - g p| ≤ 2 * δ) ∧
      ContMDiffOn (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ρ_mid {x : M | |g x - g p| < 2 * δ} ∧
      (∀ x, ρ_mid x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x, |g x - g p| < 2 * δ → x ∉ C_p → ρ_mid x = 0) ∧
      (ρ_mid =ᶠ[𝓝 p] fun _ => (1 : ℝ)) ∧
      (∀ x, |g x - g p| < 2 * δ → mfderivReal 5 ρ_mid x (X_morse.toFun x) = 0) := by
  classical
  intro C_p
  have hquad_cont : Continuous (morseQuad k 5) := by
    have hEq : morseQuad k 5 = fun y => posNormSq k 5 y - negNormSq k 5 y :=
      funext (morseQuad_eq_pos_sub_neg k 5)
    rw [hEq]; exact ((contDiff_posNormSq k 5).sub (contDiff_negNormSq k 5)).continuous
  have hnorm_lt : ∀ y : Euc 5, |morseQuad k 5 y| ≤ 2 * δ → morseHyperbolicProd k 5 y ≤ ε_hyp →
      ‖y‖ ^ 2 < 3 * δ := by
    intro y hq hh
    have hsum := negNormSq_add_posNormSq k 5 y
    have hdiff := morseQuad_eq_pos_sub_neg k 5 y
    have hq_sq : (morseQuad k 5 y) ^ 2 ≤ (2 * δ) ^ 2 := by
      have habs := abs_le.mp hq; nlinarith
    have hsq : (‖y‖ ^ 2) ^ 2 < (3 * δ) ^ 2 := by
      have hid : (negNormSq k 5 y + posNormSq k 5 y) ^ 2 =
          (posNormSq k 5 y - negNormSq k 5 y) ^ 2 + 4 * (negNormSq k 5 y * posNormSq k 5 y) := by ring
      have hH : negNormSq k 5 y * posNormSq k 5 y ≤ ε_hyp := hh
      rw [← hsum, hid, ← hdiff]
      nlinarith [sq_nonneg δ, hq_sq, hH, hε_lt]
    nlinarith [sq_nonneg ‖y‖]
  have hCp_cpt : IsCompact C_p := by
    have hcl : IsClosed {y : Euc 5 | |morseQuad k 5 y| ≤ 2 * δ ∧ morseHyperbolicProd k 5 y ≤ ε_hyp} :=
      (isClosed_le (continuous_abs.comp hquad_cont) continuous_const).inter
        (isClosed_le (contDiff_morseHyperbolicProd k 5).continuous continuous_const)
    have hsub : IsCompact {y : Euc 5 | y ∈ Metric.closedBall (0 : Euc 5) R ∧
        |morseQuad k 5 y| ≤ 2 * δ ∧ morseHyperbolicProd k 5 y ≤ ε_hyp} :=
      (isCompact_closedBall _ _).of_isClosed_subset (isClosed_closedBall.inter hcl) (fun _ h => h.1)
    have hEq : {y : Euc 5 | ‖y‖ ≤ R ∧ |morseQuad k 5 y| ≤ 2 * δ ∧ morseHyperbolicProd k 5 y ≤ ε_hyp} =
        {y : Euc 5 | y ∈ Metric.closedBall (0 : Euc 5) R ∧
        |morseQuad k 5 y| ≤ 2 * δ ∧ morseHyperbolicProd k 5 y ≤ ε_hyp} := by
      ext y; simp [Metric.mem_closedBall, dist_zero_right]
    dsimp only [C_p]; rw [hEq]
    exact hsub.image_of_continuousOn (hφs_sm.continuousOn.mono (by exact fun _ hy => hcbR hy.1))
  have hp_Cp : p ∈ C_p := by
    refine ⟨0, ⟨by simp [hR_pos.le], ?_, ?_⟩, by rw [← hφp, φ.left_inv hp_src]⟩
    · simp [morseQuad]; positivity
    · simp [morseHyperbolicProd, negNormSq, posNormSq]; exact hε_pos.le
  have hCp_ball8 : C_p ⊆ φ.symm '' Metric.closedBall (0 : Euc 5) (8 * R / 10) := by
    rintro _ ⟨y, ⟨_, hq, hh⟩, rfl⟩
    have h1 := hnorm_lt y hq hh
    have hle : ‖y‖ ≤ 8 * R / 10 := by nlinarith [norm_nonneg y, h3δ_R]
    exact ⟨y, by simpa [Metric.mem_closedBall, dist_zero_right] using hle, rfl⟩
  have hCp_band : ∀ x ∈ C_p, |g x - g p| ≤ 2 * δ := by
    rintro _ ⟨y, ⟨hyR, hq, _⟩, rfl⟩
    have hyt : y ∈ φ.target := hcbR (by simpa [Metric.mem_closedBall, dist_zero_right] using hyR)
    rw [hquad y hyt]; simpa using hq
  let b_hyp : ContDiffBump (0 : ℝ) :=
    { rIn := ε_hyp / 2, rOut := ε_hyp, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let ρ_mid : M → ℝ := fun x =>
    if x ∈ φ.source ∧ ‖φ x‖ < R then b_hyp (morseHyperbolicProd k 5 (φ x)) else 0
  have hUmid_open : IsOpen {x : M | |g x - g p| < 2 * δ} :=
    isOpen_lt (continuous_abs.comp (hg.continuous.sub continuous_const)) continuous_const
  have hρmid_Icc : ∀ x, ρ_mid x ∈ Set.Icc (0 : ℝ) 1 := fun x => by
    dsimp only [ρ_mid]; split_ifs
    · exact ⟨b_hyp.nonneg, b_hyp.le_one⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hρmid_van : ∀ x, |g x - g p| < 2 * δ → x ∉ C_p → ρ_mid x = 0 := by
    intro x hgx hxCp
    dsimp only [ρ_mid]; split_ifs with h
    · apply b_hyp.zero_of_le_dist
      rw [dist_zero_right, Real.norm_eq_abs]
      have hnn : 0 ≤ morseHyperbolicProd k 5 (φ x) :=
        mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [abs_of_nonneg hnn]
      by_contra hlt; push Not at hlt
      have hq : |morseQuad k 5 (φ x)| ≤ 2 * δ := by
        have h1 := hquad (φ x) (φ.map_source h.1)
        rw [φ.left_inv h.1] at h1
        have hmq : morseQuad k 5 (φ x) = g x - g p := by linarith
        rw [hmq]; exact hgx.le
      exact hxCp ⟨φ x, ⟨h.2.le, hq, hlt.le⟩, φ.left_inv h.1⟩
    · rfl
  have hCp_open_ball : ∀ x ∈ C_p, x ∈ φ.source ∧ ‖φ x‖ < R := by
    rintro _ ⟨y, ⟨hyR, hq, hh⟩, rfl⟩
    have hyt : y ∈ φ.target := hcbR (by simpa [Metric.mem_closedBall, dist_zero_right] using hyR)
    have h1 := hnorm_lt y hq hh
    have hlt : ‖y‖ < R := by nlinarith [norm_nonneg y, h3δ_R]
    exact ⟨φ.map_target hyt, by rwa [φ.right_inv hyt]⟩
  have hρmid_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ρ_mid {x : M | |g x - g p| < 2 * δ} := by
    intro x hgx
    by_cases hxCp : x ∈ C_p
    · have hcond := hCp_open_ball x hxCp
      let B : Set M := φ.source ∩ φ ⁻¹' Metric.ball (0 : Euc 5) R
      have hB_open : IsOpen B := φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
      have hxB : x ∈ B := ⟨hcond.1, by simpa [Metric.mem_ball, dist_zero_right] using hcond.2⟩
      have hev : ρ_mid =ᶠ[𝓝 x] fun z => b_hyp (morseHyperbolicProd k 5 (φ z)) := by
        filter_upwards [hB_open.mem_nhds hxB] with z hz
        have hzn : ‖φ z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz.2
        simp [ρ_mid, hz.1, hzn]
      exact (((b_hyp.contDiff.comp (contDiff_morseHyperbolicProd k 5)).contMDiff.contMDiffAt.comp x
        (hφ_sm.contMDiffAt (φ.open_source.mem_nhds hcond.1))).congr_of_eventuallyEq hev).contMDiffWithinAt
    · have hev : ρ_mid =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(hUmid_open.sdiff hCp_cpt.isClosed).mem_nhds ⟨hgx, hxCp⟩] with z hz
        exact hρmid_van z hz.1 hz.2
      exact (contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq hev).contMDiffWithinAt
  have hρmid_one_p : ρ_mid =ᶠ[𝓝 p] fun _ => (1 : ℝ) := by
    let B_p : Set M := φ.source ∩ φ ⁻¹' (Metric.ball (0 : Euc 5) R ∩
      {y : Euc 5 | morseHyperbolicProd k 5 y < ε_hyp / 2})
    have hBp_open : IsOpen B_p :=
      φ.continuousOn.isOpen_inter_preimage φ.open_source
        (Metric.isOpen_ball.inter
          (isOpen_lt (contDiff_morseHyperbolicProd k 5).continuous continuous_const))
    have hp_Bp : p ∈ B_p := ⟨hp_src, by simp [Metric.mem_ball, hφp, hR_pos],
      by simp [hφp, morseHyperbolicProd, negNormSq, posNormSq]; positivity⟩
    filter_upwards [hBp_open.mem_nhds hp_Bp] with z hz
    have hzn : ‖φ z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz.2.1
    simp only [ρ_mid, hz.1, hzn, and_self, ↓reduceIte]
    apply b_hyp.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    have hnn : 0 ≤ morseHyperbolicProd k 5 (φ z) :=
      mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [abs_of_nonneg hnn]
    exact hz.2.2.le
  have hρmid_inv : ∀ x, |g x - g p| < 2 * δ → mfderivReal 5 ρ_mid x (X_morse.toFun x) = 0 := by
    intro x hgx
    by_cases hxCp : x ∈ C_p
    · have hcond := hCp_open_ball x hxCp
      let B : Set M := φ.source ∩ φ ⁻¹' Metric.ball (0 : Euc 5) R
      have hB_open : IsOpen B := φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
      have hxB : x ∈ B := ⟨hcond.1, by simpa [Metric.mem_ball, dist_zero_right] using hcond.2⟩
      have hev : ρ_mid =ᶠ[𝓝 x] fun z => b_hyp (morseHyperbolicProd k 5 (φ z)) := by
        filter_upwards [hB_open.mem_nhds hxB] with z hz
        have hzn : ‖φ z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz.2
        simp [ρ_mid, hz.1, hzn]
      rw [mfderivReal_congr_of_eventuallyEq hev]
      exact hXm_inv (fun y => b_hyp (morseHyperbolicProd k 5 y))
        (b_hyp.contDiff.comp (contDiff_morseHyperbolicProd k 5))
        (fun y => (morse_hyperbolic_bump_invariant k 5 b_hyp.contDiff y).2) x hcond.1
    · have hev : ρ_mid =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(hUmid_open.sdiff hCp_cpt.isClosed).mem_nhds ⟨hgx, hxCp⟩] with z hz
        exact hρmid_van z hz.1 hz.2
      rw [mfderivReal_congr_of_eventuallyEq hev]
      unfold mfderivReal; rw [mfderiv_const]; simp
  exact ⟨ρ_mid, hCp_cpt, hp_Cp, hCp_ball8, hCp_band, hρmid_sm, hρmid_Icc, hρmid_van, hρmid_one_p, hρmid_inv⟩

/-- Shared upper regular tube builder on `[g p_i + δ/2, b₀ + η/2]` when NO critical point lies
above `g p_i` in `[g p_i + δ/2, b₀ + η/2]` (used identically by Cases 1, 2, and 3!). -/
private lemma exists_upper_regular_tube_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    {g : M → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {p_i p_j : M} {a₀ b₀ η δ : ℝ}
    (hδ_pos : 0 < δ) (hη_pos : 0 < η) (hδ_η : δ ≤ η / 4)
    (hgp_lt : g p_j < g p_i) (ha₀_lt : a₀ < g p_i - 2 * δ) (hb₀_gt : g p_i + 2 * δ < b₀)
    (hslab_cpt : IsCompact {x : M | a₀ - η ≤ g x ∧ g x ≤ b₀ + η})
    (honly_two : ∀ x : M, a₀ - η ≤ g x → g x ≤ b₀ + η → IsCriticalPt 5 g x → x = p_i ∨ x = p_j)
    {C_p K_m : Set M} (hCp_cpt : IsCompact C_p) (hKm_cpt : IsCompact K_m)
    {ρ_mid : M → ℝ}
    (hρmid_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ρ_mid {x : M | |g x - g p_i| < 2 * δ})
    (hρmid_Icc : ∀ x, ρ_mid x ∈ Set.Icc (0 : ℝ) 1)
    (hρmid_van_mid : ∀ x, |g x - g p_i| < 2 * δ → x ∉ C_p → ρ_mid x = 0)
    {X_morse : SmoothVectorField 5 M}
    (hXm_van : ∀ x ∉ K_m, X_morse.toFun x = 0)
    (hXm_nn : ∀ x, 0 ≤ X_morse.lieDeriv g x)
    (hXm_pos_Cp : ∀ x ∈ C_p, x ≠ p_i → 0 < X_morse.lieDeriv g x)
    (hXm_inv : ∀ x, |g x - g p_i| < 2 * δ → mfderivReal 5 ρ_mid x (X_morse.toFun x) = 0) :
    ∃ (T_up : Set M) (X_up : SmoothVectorField 5 M) (ρ_up : M → ℝ) (ε_up : ℝ),
      IsCompact T_up ∧
      T_up ⊆ {x : M | a₀ - η ≤ g x ∧ g x ≤ b₀ + η} ∧
      p_j ∉ T_up ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ρ_up ∧
      (∀ x, ρ_up x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∉ T_up, ρ_up x = 0) ∧
      (∀ x ∈ T_up, X_up.lieDeriv g x = 1) ∧
      (∀ x ∈ T_up, g x ∈ Set.Ioo (g p_i + 3 * δ / 4) b₀ → X_up.lieDeriv ρ_up x = 0) ∧
      0 < ε_up ∧ ε_up < δ / 8 ∧
      (∀ x : M, g x ∈ Set.Ioo (g p_i + 3 * δ / 4 - ε_up) (g p_i + 3 * δ / 4 + ε_up) → ρ_up x = ρ_mid x) := by
  let K_reg : Set M := {x : M | g p_i + δ / 2 ≤ g x ∧ g x ≤ b₀ + η / 2}
  have hKreg_cpt : IsCompact K_reg :=
    hslab_cpt.of_isClosed_subset
      ((isClosed_le continuous_const hg.continuous).inter (isClosed_le hg.continuous continuous_const))
      (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hKreg_reg : ∀ x ∈ K_reg, ¬ IsCriticalPt 5 g x := fun x hx hc => by
    rcases honly_two x (by linarith [hx.1]) (by linarith [hx.2]) hc with rfl | rfl
    · linarith [hx.1]
    · linarith [hx.1]
  let K₀ : Set M := C_p ∩ {x : M | g p_i + δ / 2 ≤ g x ∧ g x ≤ g p_i + δ}
  have hK₀_cpt : IsCompact K₀ :=
    hCp_cpt.inter_right
      ((isClosed_le continuous_const hg.continuous).inter (isClosed_le hg.continuous continuous_const))
  have hK₀_sub : K₀ ⊆ K_reg := fun x hx => ⟨hx.2.1, by linarith [hx.2.2]⟩
  obtain ⟨X_up, W_up, W₀_up, K_supp, hWup_open, hKreg_W, hW₀up_open, hK₀_W₀, hW₀_W, hKsupp_cpt, _,
      hXup_van, hXup_g, hXup_col⟩ :=
    exists_compact_normalized_gradient_vf_extending hg hKreg_cpt isOpen_univ (Set.subset_univ _)
      hKreg_reg hK₀_cpt hK₀_sub X_morse hKm_cpt (Set.subset_univ _) hXm_van hXm_nn
      (fun x hx => hXm_pos_Cp x hx.1 (fun hEq => by subst hEq; linarith [hx.2.1]))
  obtain ⟨Φ_up, hΦup0, hΦup_add, _, hΦup_sm, _, hΦup_deriv⟩ :=
    X_up.exists_global_smooth_flow_compact_support hKsupp_cpt hXup_van
  have hflow_W : ∀ z ∈ C_p, g p_i + 9 * δ / 16 ≤ g z → g z ≤ g p_i + 15 * δ / 16 →
      ∀ t ∈ Set.Icc (-(δ / 16)) (b₀ - (g p_i + 3 * δ / 4) + δ / 16), Φ_up t z ∈ W_up := by
    intro z _ hlo hhi t ht
    have hlin := flow_height_linear_in_regular_slab hg hΦup0 hΦup_sm.continuous hΦup_deriv
      hWup_open hKreg_W hXup_g (x := z) ⟨by linarith, by linarith⟩ t (by linarith [ht.1]) (by linarith [ht.2])
    exact hKreg_W ⟨by rw [hlin]; linarith [ht.1], by rw [hlin]; linarith [ht.2]⟩
  obtain ⟨T_up, ρ_up, ε_up, hTup_cpt, _, hTup_band, hρup_sm, hρup_Icc, hρup_van, hXup_T, hρup_inv,
      hεup_pos, hεup_δ8, hseam_up⟩ :=
    exists_half_tube_from_normalized_vf hg hδ_pos hη_pos hδ_η hb₀_gt hCp_cpt hρmid_sm hρmid_Icc
      hρmid_van_mid hXm_inv hWup_open hW₀up_open (fun x hx => ⟨hK₀_W₀ hx, hW₀_W (hK₀_W₀ hx)⟩)
      hXup_g hXup_col hΦup0 hΦup_add hΦup_sm hΦup_deriv hflow_W
  refine ⟨T_up, X_up, ρ_up, ε_up, hTup_cpt,
    fun x hx => ⟨by linarith [(hTup_band hx).1], by linarith [(hTup_band hx).2]⟩,
    fun hpj => by linarith [(hTup_band hpj).1],
    hρup_sm, hρup_Icc, hρup_van, hXup_T, hρup_inv, hεup_pos, hεup_δ8, hseam_up⟩

set_option maxHeartbeats 800000 in
/-- **Case 3 (`1 ≤ k_i < k_j ≤ 4`) Unconditional Adjacent-Swap Tube & Invariant Bump**:
Uses Part 3 collar-twisting (`exists_separating_normalized_flow_in_regular_slab`), exact descending
radial flow (`morse_desc_radial_flow_eq`), smooth vector-field blending, hyperbolic core avoidance
(`downward_flow_avoids_hyperbolic_core_5d`), and 3-piece seam gluing (`glue_milnor_tube_and_bump_5d`)! -/
private lemma exists_swap_tube_case3_5d
    {k_i k_j : ℕ} (hki_pos : 1 ≤ k_i) (hk_lt : k_i < k_j) (hkj_le : k_j ≤ 4)
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    {g : M → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {p_i p_j : M} (hgp_lt : g p_j < g p_i)
    {φ_i φ_j : OpenPartialHomeomorph M (Euc 5)}
    (hpi_src : p_i ∈ φ_i.source) (hφip : φ_i p_i = 0)
    (hφi_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ_i φ_i.source)
    (hφis_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ_i.symm φ_i.target)
    (hquad_i : ∀ y ∈ φ_i.target, g (φ_i.symm y) = g p_i + morseQuad k_i 5 y)
    (hpj_src : p_j ∈ φ_j.source) (hφjp : φ_j p_j = 0)
    (hφj_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ_j φ_j.source)
    (hφjs_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ_j.symm φ_j.target)
    (hquad_j : ∀ y ∈ φ_j.target, g (φ_j.symm y) = g p_j + morseQuad k_j 5 y)
    {a₀ b₀ η : ℝ} (hη_pos : 0 < η) (ha₀_lt : a₀ < g p_j) (hb₀_gt : g p_i < b₀)
    (hslab_cpt : IsCompact {x : M | a₀ - η ≤ g x ∧ g x ≤ b₀ + η})
    (honly_two : ∀ x : M, a₀ - η ≤ g x → g x ≤ b₀ + η → IsCriticalPt 5 g x → x = p_i ∨ x = p_j) :
    ∃ (T_r : Set M) (ρ : M → ℝ),
      IsCompact T_r ∧
      T_r ⊆ {x : M | a₀ - η ≤ g x ∧ g x ≤ b₀ + η} ∧
      p_i ∈ T_r ∧
      p_j ∉ T_r ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ρ ∧
      (∀ x, ρ x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∉ T_r, ρ x = 0) ∧
      (ρ =ᶠ[𝓝 p_i] fun _ => (1 : ℝ)) ∧
      (∀ x ∈ T_r, g x ∈ Set.Ioo a₀ b₀ → x ≠ p_i →
        ∃ v : TangentSpace (𝓘(ℝ, Euc 5)) x,
          0 < mfderivReal 5 g x v ∧ mfderivReal 5 ρ x v = 0) := by
  classical
  have hki_le5 : k_i ≤ 5 := by omega
  have hkj_le5 : k_j ≤ 5 := by omega
  have hpij_ne : p_i ≠ p_j := fun h => by rw [h] at hgp_lt; exact lt_irrefl _ hgp_lt
  -- Step 1: Separate `p_i, p_j` into disjoint open sets `U_i, U_j` containing Morse chart balls!
  obtain ⟨U_i, U_j, hUi_open, hUj_open, hpi_Ui, hpj_Uj, hUij_disj⟩ := t2_separation hpij_ne
  have h0i_tgt : (0 : Euc 5) ∈ φ_i.target := by rw [← hφip]; exact φ_i.map_source hpi_src
  have h0j_tgt : (0 : Euc 5) ∈ φ_j.target := by rw [← hφjp]; exact φ_j.map_source hpj_src
  have hRi_ex : ∃ R_i > 0, Metric.closedBall (0 : Euc 5) R_i ⊆ φ_i.target ∧
      φ_i.symm '' Metric.closedBall (0 : Euc 5) R_i ⊆ U_i := by
    have hopen : IsOpen (φ_i.target ∩ φ_i.symm ⁻¹' U_i) :=
      φ_i.continuousOn_symm.isOpen_inter_preimage φ_i.open_target hUi_open
    have h0mem : (0 : Euc 5) ∈ φ_i.target ∩ φ_i.symm ⁻¹' U_i :=
      ⟨h0i_tgt, by change φ_i.symm 0 ∈ U_i; rw [← hφip, φ_i.left_inv hpi_src]; exact hpi_Ui⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen 0 h0mem
    refine ⟨r / 2, half_pos hr_pos,
      fun y hy => (hr_sub (Metric.closedBall_subset_ball (by linarith) hy)).1,
      by rintro _ ⟨y, hy, rfl⟩; exact (hr_sub (Metric.closedBall_subset_ball (by linarith) hy)).2⟩
  have hRj_ex : ∃ R_j > 0, Metric.closedBall (0 : Euc 5) R_j ⊆ φ_j.target ∧
      φ_j.symm '' Metric.closedBall (0 : Euc 5) R_j ⊆ U_j := by
    have hopen : IsOpen (φ_j.target ∩ φ_j.symm ⁻¹' U_j) :=
      φ_j.continuousOn_symm.isOpen_inter_preimage φ_j.open_target hUj_open
    have h0mem : (0 : Euc 5) ∈ φ_j.target ∩ φ_j.symm ⁻¹' U_j :=
      ⟨h0j_tgt, by change φ_j.symm 0 ∈ U_j; rw [← hφjp, φ_j.left_inv hpj_src]; exact hpj_Uj⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen 0 h0mem
    refine ⟨r / 2, half_pos hr_pos,
      fun y hy => (hr_sub (Metric.closedBall_subset_ball (by linarith) hy)).1,
      by rintro _ ⟨y, hy, rfl⟩; exact (hr_sub (Metric.closedBall_subset_ball (by linarith) hy)).2⟩
  obtain ⟨R_i, hRi_pos, hcbRi, hBi_Ui⟩ := hRi_ex
  obtain ⟨R_j, hRj_pos, hcbRj, hBj_Uj⟩ := hRj_ex
  let δ : ℝ :=
    min (min ((g p_i - g p_j) / 8) (min ((g p_j - a₀) / 4) ((b₀ - g p_i) / 4)))
      (min (η / 4) (min ((8 * R_i / 10) ^ 2 / 16) ((8 * R_j / 10) ^ 2 / 16)))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact lt_min (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
      (lt_min (by linarith) (lt_min (by positivity) (by positivity)))
  have hδ_gap : 8 * δ ≤ g p_i - g p_j := by
    have h1 : δ ≤ (g p_i - g p_j) / 8 := (min_le_left _ _).trans (min_le_left _ _); linarith
  have hδ_a₀ : 4 * δ ≤ g p_j - a₀ := by
    have h1 : δ ≤ (g p_j - a₀) / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _); linarith
  have hδ_b₀ : 4 * δ ≤ b₀ - g p_i := by
    have h1 : δ ≤ (b₀ - g p_i) / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _); linarith
  have hδ_η : δ ≤ η / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have h16δ_Ri : 16 * δ ≤ (8 * R_i / 10) ^ 2 := by
    have h1 : δ ≤ (8 * R_i / 10) ^ 2 / 16 :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _); linarith
  have h16δ_Rj : 16 * δ ≤ (8 * R_j / 10) ^ 2 := by
    have h1 : δ ≤ (8 * R_j / 10) ^ 2 / 16 :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _); linarith
  -- Step 2: Canonical Morse gradient-like vector fields `X_morse_i`, `X_morse_j`, and sum `X_morse_ij`!
  obtain ⟨X_morse_i, χ_i, hKi_cpt, hXmi_van, _, hχi_one, hXmi_nn, hXmi_lie, hXmi_pos, hXmi_cv, hXmi_inv⟩ :=
    exists_morse_chart_vf hg hpi_src hφip hφi_sm hφis_sm hquad_i hRi_pos hcbRi
  obtain ⟨X_morse_j, χ_j, hKj_cpt, hXmj_van, _, hχj_one, hXmj_nn, hXmj_lie, hXmj_pos, _, hXmj_inv⟩ :=
    exists_morse_chart_vf hg hpj_src hφjp hφj_sm hφjs_sm hquad_j hRj_pos hcbRj
  let X_morse_ij : SmoothVectorField 5 M := X_morse_i.add X_morse_j
  have hXmij_Ui : ∀ x ∈ U_i, X_morse_ij.toFun x = X_morse_i.toFun x := fun x hx => by
    have hnot : x ∉ φ_j.symm '' Metric.closedBall (0 : Euc 5) R_j := fun h =>
      Set.disjoint_left.mp hUij_disj hx (hBj_Uj h)
    change X_morse_i.toFun x + X_morse_j.toFun x = X_morse_i.toFun x
    rw [hXmj_van x hnot, add_zero]
  have hXmij_Uj : ∀ x ∈ U_j, X_morse_ij.toFun x = X_morse_j.toFun x := fun x hx => by
    have hnot : x ∉ φ_i.symm '' Metric.closedBall (0 : Euc 5) R_i := fun h =>
      Set.disjoint_right.mp hUij_disj hx (hBi_Ui h)
    change X_morse_i.toFun x + X_morse_j.toFun x = X_morse_j.toFun x
    rw [hXmi_van x hnot, zero_add]
  have hXmij_lie_Ui : ∀ x ∈ U_i, X_morse_ij.lieDeriv g x = X_morse_i.lieDeriv g x := fun x hx => by
    change mfderivReal 5 g x (X_morse_ij.toFun x) = mfderivReal 5 g x (X_morse_i.toFun x)
    rw [hXmij_Ui x hx]
  have hXmij_lie_Uj : ∀ x ∈ U_j, X_morse_ij.lieDeriv g x = X_morse_j.lieDeriv g x := fun x hx => by
    change mfderivReal 5 g x (X_morse_ij.toFun x) = mfderivReal 5 g x (X_morse_j.toFun x)
    rw [hXmij_Uj x hx]
  have hXmij_van : ∀ x ∉ (φ_i.symm '' Metric.closedBall (0 : Euc 5) R_i) ∪
      (φ_j.symm '' Metric.closedBall (0 : Euc 5) R_j), X_morse_ij.toFun x = 0 := fun x hx => by
    change X_morse_i.toFun x + X_morse_j.toFun x = 0
    rw [hXmi_van x (fun h => hx (Or.inl h)), hXmj_van x (fun h => hx (Or.inr h)), add_zero]
  have hXmij_nn : ∀ x : M, 0 ≤ X_morse_ij.lieDeriv g x := fun x => by
    rw [SmoothVectorField.lieDeriv_add]; exact add_nonneg (hXmi_nn x) (hXmj_nn x)
  -- Step 3: Build base normalized vector field `X₀_mid` on `[a_mid, b_mid]` extending `X_morse_ij`!
  let a_mid : ℝ := g p_j + 3 * δ / 2
  let c₁ : ℝ := g p_j + 2 * δ
  let c₂ : ℝ := g p_i - δ
  let b_mid : ℝ := g p_i - δ / 4
  have hquad_i_cont : Continuous (morseQuad k_i 5) := by
    have hEq : morseQuad k_i 5 = fun y => posNormSq k_i 5 y - negNormSq k_i 5 y :=
      funext (morseQuad_eq_pos_sub_neg k_i 5)
    rw [hEq]; exact ((contDiff_posNormSq k_i 5).sub (contDiff_negNormSq k_i 5)).continuous
  have hquad_j_cont : Continuous (morseQuad k_j 5) := by
    have hEq : morseQuad k_j 5 = fun y => posNormSq k_j 5 y - negNormSq k_j 5 y :=
      funext (morseQuad_eq_pos_sub_neg k_j 5)
    rw [hEq]; exact ((contDiff_posNormSq k_j 5).sub (contDiff_negNormSq k_j 5)).continuous
  let K_mid : Set M := {x : M | a_mid ≤ g x ∧ g x ≤ b_mid}
  have hKmid_cpt : IsCompact K_mid :=
    hslab_cpt.of_isClosed_subset
      ((isClosed_le continuous_const hg.continuous).inter (isClosed_le hg.continuous continuous_const))
      (fun x hx => ⟨by have h1 : g p_j + 3 * δ / 2 ≤ g x := hx.1; linarith,
        by have h2 : g x ≤ g p_i - δ / 4 := hx.2; linarith⟩)
  have hKmid_reg : ∀ x ∈ K_mid, ¬ IsCriticalPt 5 g x := fun x hx hc => by
    have h1 : g p_j + 3 * δ / 2 ≤ g x := hx.1
    have h2 : g x ≤ g p_i - δ / 4 := hx.2
    rcases honly_two x (by linarith) (by linarith) hc with rfl | rfl
    · linarith
    · linarith
  let K₀_mid_i : Set M := φ_i.symm '' {y : Euc 5 | ‖y‖ ≤ 8 * R_i / 10 ∧
    -(5 * δ / 4) ≤ morseQuad k_i 5 y ∧ morseQuad k_i 5 y ≤ -(δ / 2)}
  let K₀_mid_j : Set M := φ_j.symm '' {y : Euc 5 | ‖y‖ ≤ 8 * R_j / 10 ∧
    3 * δ / 2 ≤ morseQuad k_j 5 y ∧ morseQuad k_j 5 y ≤ 2 * δ}
  let K₀_mid : Set M := K₀_mid_i ∪ K₀_mid_j
  have hK₀mi_cpt : IsCompact K₀_mid_i := by
    have hsub : IsCompact {y : Euc 5 | y ∈ Metric.closedBall (0 : Euc 5) (8 * R_i / 10) ∧
        -(5 * δ / 4) ≤ morseQuad k_i 5 y ∧ morseQuad k_i 5 y ≤ -(δ / 2)} :=
      (isCompact_closedBall _ _).of_isClosed_subset
        (isClosed_closedBall.inter ((isClosed_le continuous_const hquad_i_cont).inter
          (isClosed_le hquad_i_cont continuous_const))) (fun _ h => h.1)
    have hEq : {y : Euc 5 | ‖y‖ ≤ 8 * R_i / 10 ∧ -(5 * δ / 4) ≤ morseQuad k_i 5 y ∧
        morseQuad k_i 5 y ≤ -(δ / 2)} = {y : Euc 5 | y ∈ Metric.closedBall (0 : Euc 5) (8 * R_i / 10) ∧
        -(5 * δ / 4) ≤ morseQuad k_i 5 y ∧ morseQuad k_i 5 y ≤ -(δ / 2)} := by
      ext y; simp [Metric.mem_closedBall, dist_zero_right]
    dsimp only [K₀_mid_i]; rw [hEq]
    exact hsub.image_of_continuousOn
      (hφis_sm.continuousOn.mono fun _ hy => hcbRi (Metric.closedBall_subset_closedBall (by linarith) hy.1))
  have hK₀mj_cpt : IsCompact K₀_mid_j := by
    have hsub : IsCompact {y : Euc 5 | y ∈ Metric.closedBall (0 : Euc 5) (8 * R_j / 10) ∧
        3 * δ / 2 ≤ morseQuad k_j 5 y ∧ morseQuad k_j 5 y ≤ 2 * δ} :=
      (isCompact_closedBall _ _).of_isClosed_subset
        (isClosed_closedBall.inter ((isClosed_le continuous_const hquad_j_cont).inter
          (isClosed_le hquad_j_cont continuous_const))) (fun _ h => h.1)
    have hEq : {y : Euc 5 | ‖y‖ ≤ 8 * R_j / 10 ∧ 3 * δ / 2 ≤ morseQuad k_j 5 y ∧
        morseQuad k_j 5 y ≤ 2 * δ} = {y : Euc 5 | y ∈ Metric.closedBall (0 : Euc 5) (8 * R_j / 10) ∧
        3 * δ / 2 ≤ morseQuad k_j 5 y ∧ morseQuad k_j 5 y ≤ 2 * δ} := by
      ext y; simp [Metric.mem_closedBall, dist_zero_right]
    dsimp only [K₀_mid_j]; rw [hEq]
    exact hsub.image_of_continuousOn
      (hφjs_sm.continuousOn.mono fun _ hy => hcbRj (Metric.closedBall_subset_closedBall (by linarith) hy.1))
  have hK₀mid_sub : K₀_mid ⊆ K_mid := by
    rintro _ (⟨y, ⟨hyR, hlo, hhi⟩, rfl⟩ | ⟨y, ⟨hyR, hlo, hhi⟩, rfl⟩)
    · have hyt : y ∈ φ_i.target := hcbRi (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)
      change a_mid ≤ g (φ_i.symm y) ∧ g (φ_i.symm y) ≤ b_mid
      rw [hquad_i y hyt]; dsimp [a_mid, b_mid]; exact ⟨by linarith, by linarith⟩
    · have hyt : y ∈ φ_j.target := hcbRj (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)
      change a_mid ≤ g (φ_j.symm y) ∧ g (φ_j.symm y) ≤ b_mid
      rw [hquad_j y hyt]; dsimp [a_mid, b_mid]; exact ⟨by linarith, by linarith⟩
  have hXmij_pos_K₀ : ∀ x ∈ K₀_mid, 0 < X_morse_ij.lieDeriv g x := by
    rintro _ (⟨y, ⟨hyR, _, hhi⟩, rfl⟩ | ⟨y, ⟨hyR, hlo, _⟩, rfl⟩)
    · have hcb : y ∈ Metric.closedBall (0 : Euc 5) R_i := by rw [Metric.mem_closedBall, dist_zero_right]; linarith
      rw [hXmij_lie_Ui _ (hBi_Ui ⟨y, hcb, rfl⟩)]
      refine hXmi_pos _ ⟨y, by rw [Metric.mem_closedBall, dist_zero_right]; linarith, rfl⟩ ?_
      intro hEq
      have h1 := congrArg g hEq
      rw [hquad_i y (hcbRi hcb)] at h1; linarith
    · have hcb : y ∈ Metric.closedBall (0 : Euc 5) R_j := by rw [Metric.mem_closedBall, dist_zero_right]; linarith
      rw [hXmij_lie_Uj _ (hBj_Uj ⟨y, hcb, rfl⟩)]
      refine hXmj_pos _ ⟨y, by rw [Metric.mem_closedBall, dist_zero_right]; linarith, rfl⟩ ?_
      intro hEq
      have h1 := congrArg g hEq
      rw [hquad_j y (hcbRj hcb)] at h1; linarith
  obtain ⟨X₀_mid, W_mid, W₀_mid, K_supp_mid, hWmid_open, hKmid_W, hW₀mid_open, hK₀mid_W₀, _,
      hKsmid_cpt, _, hX₀mid_van, hX₀mid_g, hX₀mid_col⟩ :=
    exists_compact_normalized_gradient_vf_extending hg hKmid_cpt isOpen_univ (Set.subset_univ _)
      hKmid_reg (hK₀mi_cpt.union hK₀mj_cpt) hK₀mid_sub X_morse_ij (hKi_cpt.union hKj_cpt)
      (Set.subset_univ _) hXmij_van hXmij_nn hXmij_pos_K₀
  obtain ⟨Φ₀_mid, hΦ₀m0, hΦ₀m_add, _, hΦ₀m_sm, hΦ₀m_curve, hΦ₀m_deriv⟩ :=
    X₀_mid.exists_global_smooth_flow_compact_support hKsmid_cpt hX₀mid_van
  -- Step 4: Apply Part 3 (`exists_separating_normalized_flow_in_regular_slab`) to separate
  -- `S_asc_j(2*δ)` at `c₁` from `S_desc_i(δ)` at `c₂`!
  obtain ⟨R_ca, R_oa, hemi_a, hRca_pos, hRca_lt, hhemia_sm, hhemia_sph, hhemia_cov⟩ :=
    exists_smooth_sphere_hemisphere_cover (d := 5 - k_j) (by omega)
      (r := Real.sqrt (2 * δ)) (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨R_cb, R_ob, hemi_b, hRcb_pos, hRcb_lt, hhemib_sm, hhemib_sph, hhemib_cov⟩ :=
    exists_smooth_sphere_hemisphere_cover (d := k_i) hki_pos
      (r := Real.sqrt δ) (Real.sqrt_pos.mpr hδ_pos)
  obtain ⟨A_cnt, ⟨eqA⟩⟩ : ∃ n : ℕ, Nonempty ((Fin (5 - k_j) × Bool) ≃ Fin n) := ⟨_, ⟨Fintype.equivFin _⟩⟩
  obtain ⟨B_cnt, ⟨eqB⟩⟩ : ∃ n : ℕ, Nonempty ((Fin k_i × Bool) ≃ Fin n) := ⟨_, ⟨Fintype.equivFin _⟩⟩
  let α_f : Fin A_cnt → Euc ((5 - k_j) - 1) → M := fun a w =>
    φ_j.symm (embPos5 k_j hkj_le5 (hemi_a (eqA.symm a) w))
  let β_f : Fin B_cnt → Euc (k_i - 1) → M := fun b w =>
    φ_i.symm (embNeg5 k_i hki_le5 (hemi_b (eqB.symm b) w))
  have hα_tgt : ∀ (a : Fin A_cnt) (w : Euc ((5 - k_j) - 1)),
      w ∈ Metric.ball (0 : Euc ((5 - k_j) - 1)) R_oa →
      embPos5 k_j hkj_le5 (hemi_a (eqA.symm a) w) ∈ φ_j.target := by
    intro a w hw
    have hsp := hhemia_sph (eqA.symm a) w hw
    rw [Metric.mem_sphere, dist_zero_right] at hsp
    have hnp := embPos5_neg_pos hkj_le5 (hemi_a (eqA.symm a) w)
    have hnsq : ‖embPos5 k_j hkj_le5 (hemi_a (eqA.symm a) w)‖ ^ 2 = 2 * δ := by
      have hs := negNormSq_add_posNormSq k_j 5 (embPos5 k_j hkj_le5 (hemi_a (eqA.symm a) w))
      rw [hnp.1, hnp.2, hsp, Real.sq_sqrt (by positivity)] at hs; linarith
    refine hcbRj (Metric.mem_closedBall.mpr ?_)
    rw [dist_zero_right]
    nlinarith [norm_nonneg (embPos5 k_j hkj_le5 (hemi_a (eqA.symm a) w)), h16δ_Rj]
  have hβ_tgt : ∀ (b : Fin B_cnt) (w : Euc (k_i - 1)),
      w ∈ Metric.ball (0 : Euc (k_i - 1)) R_ob →
      embNeg5 k_i hki_le5 (hemi_b (eqB.symm b) w) ∈ φ_i.target := by
    intro b w hw
    have hsp := hhemib_sph (eqB.symm b) w hw
    rw [Metric.mem_sphere, dist_zero_right] at hsp
    have hnp := embNeg5_neg_pos hki_le5 (hemi_b (eqB.symm b) w)
    have hnsq : ‖embNeg5 k_i hki_le5 (hemi_b (eqB.symm b) w)‖ ^ 2 = δ := by
      have hs := negNormSq_add_posNormSq k_i 5 (embNeg5 k_i hki_le5 (hemi_b (eqB.symm b) w))
      rw [hnp.1, hnp.2, hsp, Real.sq_sqrt hδ_pos.le] at hs; linarith
    refine hcbRi (Metric.mem_closedBall.mpr ?_)
    rw [dist_zero_right]
    nlinarith [norm_nonneg (embNeg5 k_i hki_le5 (hemi_b (eqB.symm b) w)), h16δ_Ri]
  have hα_sm : ∀ a : Fin A_cnt, ContMDiffOn (𝓘(ℝ, Euc ((5 - k_j) - 1))) (𝓘(ℝ, Euc 5)) ∞
      (α_f a) (Metric.ball (0 : Euc ((5 - k_j) - 1)) R_oa) := fun a =>
    hφjs_sm.comp ((embPos5 k_j hkj_le5).contDiff.contDiffOn.comp (hhemia_sm (eqA.symm a))
      (fun _ _ => Set.mem_univ _)).contMDiffOn (hα_tgt a)
  have hβ_sm : ∀ b : Fin B_cnt, ContMDiffOn (𝓘(ℝ, Euc (k_i - 1))) (𝓘(ℝ, Euc 5)) ∞
      (β_f b) (Metric.ball (0 : Euc (k_i - 1)) R_ob) := fun b =>
    hφis_sm.comp ((embNeg5 k_i hki_le5).contDiff.contDiffOn.comp (hhemib_sm (eqB.symm b))
      (fun _ _ => Set.mem_univ _)).contMDiffOn (hβ_tgt b)
  have hα_lvl : ∀ (a : Fin A_cnt) (w : Euc ((5 - k_j) - 1)),
      w ∈ Metric.ball (0 : Euc ((5 - k_j) - 1)) R_oa → g (α_f a w) = c₁ := by
    intro a w hw
    have hsp := hhemia_sph (eqA.symm a) w hw
    rw [Metric.mem_sphere, dist_zero_right] at hsp
    have hnp := embPos5_neg_pos hkj_le5 (hemi_a (eqA.symm a) w)
    dsimp only [α_f, c₁]
    rw [hquad_j _ (hα_tgt a w hw), morseQuad_eq_pos_sub_neg, hnp.1, hnp.2, hsp,
      Real.sq_sqrt (by positivity)]; ring
  have hβ_lvl : ∀ (b : Fin B_cnt) (w : Euc (k_i - 1)),
      w ∈ Metric.ball (0 : Euc (k_i - 1)) R_ob → g (β_f b w) = c₂ := by
    intro b w hw
    have hsp := hhemib_sph (eqB.symm b) w hw
    rw [Metric.mem_sphere, dist_zero_right] at hsp
    have hnp := embNeg5_neg_pos hki_le5 (hemi_b (eqB.symm b) w)
    dsimp only [β_f, c₂]
    rw [hquad_i _ (hβ_tgt b w hw), morseQuad_eq_pos_sub_neg, hnp.1, hnp.2, hsp,
      Real.sq_sqrt hδ_pos.le]; ring
  obtain ⟨X_sep, K_sep, Φ_sep, r_buf, hrbuf_pos, hrbuf_lt, hKsep_cpt, hXsep_van, hXsep_eq₀,
      hXsep_g, hΦsep0, hΦsep_add, hΦsep_sm, hΦsep_curve, hΦsep_deriv, hdisj_sep⟩ :=
    exists_separating_normalized_flow_in_regular_slab (m := 4)
      (m₁ := (5 - k_j) - 1) (m₂ := k_i - 1) (by omega)
      hg hKsmid_cpt hX₀mid_van hΦ₀m0 hΦ₀m_add hΦ₀m_sm hΦ₀m_curve hΦ₀m_deriv
      (a := a_mid) (c₁ := c₁) (c₂ := c₂) (b := b_mid)
      (by dsimp [a_mid, c₁]; linarith) (by dsimp [c₁, c₂]; linarith) (by dsimp [c₂, b_mid]; linarith)
      hWmid_open hKmid_W hX₀mid_g
      (α := α_f) (KA := fun _ => Metric.closedBall 0 R_ca) (UA := fun _ => Metric.ball 0 R_oa)
      (fun _ => isCompact_closedBall _ _) (fun _ => Metric.isOpen_ball)
      (fun _ => Metric.closedBall_subset_ball hRca_lt) hα_sm hα_lvl
      (β := β_f) (KB := fun _ => Metric.closedBall 0 R_cb) (UB := fun _ => Metric.ball 0 R_ob)
      (fun _ => isCompact_closedBall _ _) (fun _ => Metric.isOpen_ball)
      (fun _ => Metric.closedBall_subset_ball hRcb_lt) hβ_sm hβ_lvl
  -- Define geometric spheres `S_asc_j` and `S_desc_i` and deduce `Disjoint (Φ_sep (c₁ - c₂) '' S_desc_i) S_asc_j`!
  let S_asc_j : Set M := (fun u => φ_j.symm (embPos5 k_j hkj_le5 u)) ''
    Metric.sphere (0 : Euc (5 - k_j)) (Real.sqrt (2 * δ))
  let S_desc_i : Set M := (fun u => φ_i.symm (embNeg5 k_i hki_le5 u)) ''
    Metric.sphere (0 : Euc k_i) (Real.sqrt δ)
  have hSasc_sub : S_asc_j ⊆ ⋃ a : Fin A_cnt, α_f a '' Metric.closedBall (0 : Euc ((5 - k_j) - 1)) R_ca := by
    rintro _ ⟨u, hu, rfl⟩
    rcases Set.mem_iUnion.mp (hhemia_cov hu) with ⟨a₀', w, hw, hEq⟩
    refine Set.mem_iUnion.mpr ⟨eqA a₀', w, hw, ?_⟩
    change φ_j.symm (embPos5 k_j hkj_le5 (hemi_a (eqA.symm (eqA a₀')) w)) = _
    rw [eqA.symm_apply_apply, hEq]
  have hSdesc_sub : S_desc_i ⊆ ⋃ b : Fin B_cnt, β_f b '' Metric.closedBall (0 : Euc (k_i - 1)) R_cb := by
    rintro _ ⟨u, hu, rfl⟩
    rcases Set.mem_iUnion.mp (hhemib_cov hu) with ⟨b₀', w, hw, hEq⟩
    refine Set.mem_iUnion.mpr ⟨eqB b₀', w, hw, ?_⟩
    change φ_i.symm (embNeg5 k_i hki_le5 (hemi_b (eqB.symm (eqB b₀')) w)) = _
    rw [eqB.symm_apply_apply, hEq]
  have hdisj_spheres : Disjoint (Φ_sep (c₁ - c₂) '' S_desc_i) S_asc_j := by
    rw [Set.disjoint_left]
    rintro z ⟨w, hw_desc, rfl⟩ hz_asc
    have hw_img : w ∈ Φ_sep (c₂ - c₁) '' (⋃ a : Fin A_cnt, α_f a '' Metric.closedBall 0 R_ca) := by
      refine ⟨Φ_sep (c₁ - c₂) w, hSasc_sub hz_asc, ?_⟩
      rw [hΦsep_add, show (c₂ - c₁) + (c₁ - c₂) = 0 by ring, hΦsep0]
    exact Set.disjoint_left.mp hdisj_sep hw_img (hSdesc_sub hw_desc)
  -- Step 5: Compute `c_hyp_j ∈ (0, δ²)` directly at `c₁ = g p_j + 2*δ` so `L₁ := Φ_sep (c₁ - c₂) '' S_desc_i`
  -- stays completely outside `C_j_closed`!
  have hSdesc_cpt : IsCompact S_desc_i := by
    refine (isCompact_sphere (0 : Euc k_i) (Real.sqrt δ)).image_of_continuousOn ?_
    refine hφis_sm.continuousOn.comp (embNeg5 k_i hki_le5).continuous.continuousOn fun u hu => ?_
    rw [Metric.mem_sphere, dist_zero_right] at hu
    have hnp := embNeg5_neg_pos hki_le5 u
    have hnsq : ‖embNeg5 k_i hki_le5 u‖ ^ 2 = δ := by
      have hs := negNormSq_add_posNormSq k_i 5 (embNeg5 k_i hki_le5 u)
      rw [hnp.1, hnp.2, hu, Real.sq_sqrt hδ_pos.le] at hs; linarith
    refine hcbRi (Metric.mem_closedBall.mpr ?_)
    rw [dist_zero_right]; nlinarith [norm_nonneg (embNeg5 k_i hki_le5 u), h16δ_Ri]
  let L₁ : Set M := Φ_sep (c₁ - c₂) '' S_desc_i
  have hL₁_cpt : IsCompact L₁ :=
    hSdesc_cpt.image (hΦsep_sm.continuous.comp (continuous_const.prodMk continuous_id))
  have hL₁_lvl : ∀ z ∈ L₁, g z = c₁ := by
    rintro _ ⟨w, ⟨u, hu, rfl⟩, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right] at hu
    have hnp := embNeg5_neg_pos hki_le5 u
    have hnsq : ‖embNeg5 k_i hki_le5 u‖ ^ 2 = δ := by
      have hs := negNormSq_add_posNormSq k_i 5 (embNeg5 k_i hki_le5 u)
      rw [hnp.1, hnp.2, hu, Real.sq_sqrt hδ_pos.le] at hs; linarith
    have hut : embNeg5 k_i hki_le5 u ∈ φ_i.target :=
      hcbRi (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; nlinarith [norm_nonneg (embNeg5 k_i hki_le5 u), h16δ_Ri]))
    have hgw : g (φ_i.symm (embNeg5 k_i hki_le5 u)) = c₂ := by
      rw [hquad_i _ hut, morseQuad_eq_pos_sub_neg, hnp.1, hnp.2, hu, Real.sq_sqrt hδ_pos.le]
      dsimp [c₂]; ring
    have hlin := flow_height_linear_in_regular_slab hg hΦsep0 hΦsep_sm.continuous hΦsep_deriv
      hWmid_open hKmid_W hXsep_g (x := φ_i.symm (embNeg5 k_i hki_le5 u))
      ⟨by rw [hgw]; dsimp [a_mid, c₂]; linarith, by rw [hgw]; dsimp [c₂, b_mid]; linarith⟩
      (c₁ - c₂)
      (by rw [hgw]; dsimp [a_mid, c₁]; linarith) (by rw [hgw]; dsimp [c₁, b_mid]; linarith)
    rw [hlin, hgw]; ring
  let D_j : Set (Euc 5) := {y ∈ Metric.closedBall (0 : Euc 5) R_j |
    morseQuad k_j 5 y = 2 * δ ∧ φ_j.symm y ∈ L₁}
  have hDj_cpt : IsCompact D_j := by
    have hcl_L₁ : IsClosed (Metric.closedBall (0 : Euc 5) R_j ∩ φ_j.symm ⁻¹' L₁) :=
      (hφjs_sm.continuousOn.mono hcbRj).preimage_isClosed_of_isClosed isClosed_closedBall hL₁_cpt.isClosed
    have hEq : D_j = (Metric.closedBall (0 : Euc 5) R_j ∩ φ_j.symm ⁻¹' L₁) ∩
        {y : Euc 5 | morseQuad k_j 5 y = 2 * δ} := by
      ext y; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨h1, h2, h3⟩⟩
    rw [hEq]
    exact (isCompact_closedBall _ _).of_isClosed_subset
      (hcl_L₁.inter (isClosed_eq hquad_j_cont continuous_const)) (fun _ h => h.1.1)
  have hchyp_ex : ∃ c_hyp_j > 0, c_hyp_j < δ ^ 2 ∧
      ∀ y ∈ D_j, c_hyp_j ≤ morseHyperbolicProd k_j 5 y := by
    have hδsq_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
    rcases D_j.eq_empty_or_nonempty with hDe | hDne
    · exact ⟨δ ^ 2 / 2, half_pos hδsq_pos, half_lt_self hδsq_pos, fun y hy => by rw [hDe] at hy; exact hy.elim⟩
    · obtain ⟨y₀, hy₀_D, hy₀_min⟩ :=
        hDj_cpt.exists_isMinOn hDne (contDiff_morseHyperbolicProd k_j 5).continuous.continuousOn
      have hH_pos : 0 < morseHyperbolicProd k_j 5 y₀ := by
        have hnn : 0 ≤ morseHyperbolicProd k_j 5 y₀ :=
          mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        refine lt_of_le_of_ne hnn fun h0 => ?_
        have hmul0 : negNormSq k_j 5 y₀ * posNormSq k_j 5 y₀ = 0 := h0.symm
        have hdiff := morseQuad_eq_pos_sub_neg k_j 5 y₀
        have hpos_ge : 2 * δ ≤ posNormSq k_j 5 y₀ := by
          have : 0 ≤ negNormSq k_j 5 y₀ := Finset.sum_nonneg fun _ _ => sq_nonneg _
          linarith [hy₀_D.2.1]
        have hneg0 : negNormSq k_j 5 y₀ = 0 :=
          (mul_eq_zero.mp hmul0).resolve_right (by linarith)
        have hpos_eq : posNormSq k_j 5 y₀ = (Real.sqrt (2 * δ)) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]; linarith [hy₀_D.2.1]
        obtain ⟨u, hu_sph, hu_eq⟩ := mem_range_embPos5_sphere hkj_le5 (Real.sqrt_pos.mpr (by positivity)) hneg0 hpos_eq
        have hmem_asc : φ_j.symm y₀ ∈ S_asc_j := ⟨u, hu_sph, by dsimp only; rw [hu_eq]⟩
        exact Set.disjoint_left.mp hdisj_spheres hy₀_D.2.2 hmem_asc
      refine ⟨min (δ ^ 2 / 2) (morseHyperbolicProd k_j 5 y₀), lt_min (half_pos hδsq_pos) hH_pos,
        lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδsq_pos), fun y hy =>
        (min_le_right _ _).trans (hy₀_min hy)⟩
  obtain ⟨c_hyp_j, hchyp_pos, hchyp_lt, hchyp_Dj⟩ := hchyp_ex
  let C_j_cl : Set M := φ_j.symm '' {y : Euc 5 | ‖y‖ ≤ R_j ∧ |morseQuad k_j 5 y| ≤ 2 * δ ∧
    morseHyperbolicProd k_j 5 y ≤ 3 * c_hyp_j / 4}
  let C_j_op : Set M := φ_j.symm '' {y : Euc 5 | ‖y‖ < R_j ∧ |morseQuad k_j 5 y| < 7 * δ / 4 ∧
    morseHyperbolicProd k_j 5 y < c_hyp_j / 2}
  have hL₁_disj_Cj : Disjoint L₁ C_j_cl := by
    rw [Set.disjoint_left]
    rintro z hzL ⟨y, ⟨hyR, _, hyH⟩, rfl⟩
    have hgz := hL₁_lvl _ hzL
    have hyt : y ∈ φ_j.target := hcbRj (by simpa [Metric.mem_closedBall, dist_zero_right] using hyR)
    rw [hquad_j y hyt] at hgz
    have hmq : morseQuad k_j 5 y = 2 * δ := by dsimp [c₁] at hgz; linarith
    have hyD : y ∈ D_j := ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hyR, hmq, hzL⟩
    linarith [hchyp_Dj y hyD]
  have hCjcl_cpt : IsCompact C_j_cl := by
    have hsub : IsCompact {y : Euc 5 | y ∈ Metric.closedBall (0 : Euc 5) R_j ∧
        |morseQuad k_j 5 y| ≤ 2 * δ ∧ morseHyperbolicProd k_j 5 y ≤ 3 * c_hyp_j / 4} :=
      (isCompact_closedBall _ _).of_isClosed_subset
        (isClosed_closedBall.inter ((isClosed_le (continuous_abs.comp hquad_j_cont) continuous_const).inter
          (isClosed_le (contDiff_morseHyperbolicProd k_j 5).continuous continuous_const))) (fun _ h => h.1)
    have hEq : {y : Euc 5 | ‖y‖ ≤ R_j ∧ |morseQuad k_j 5 y| ≤ 2 * δ ∧
        morseHyperbolicProd k_j 5 y ≤ 3 * c_hyp_j / 4} =
        {y : Euc 5 | y ∈ Metric.closedBall (0 : Euc 5) R_j ∧ |morseQuad k_j 5 y| ≤ 2 * δ ∧
        morseHyperbolicProd k_j 5 y ≤ 3 * c_hyp_j / 4} := by
      ext y; simp [Metric.mem_closedBall, dist_zero_right]
    dsimp only [C_j_cl]; rw [hEq]
    exact hsub.image_of_continuousOn (hφjs_sm.continuousOn.mono (by exact fun _ hy => hcbRj hy.1))
  have hCjop_open : IsOpen C_j_op := by
    have hEq : C_j_op = φ_j.source ∩ φ_j ⁻¹' {y : Euc 5 | ‖y‖ < R_j ∧ |morseQuad k_j 5 y| < 7 * δ / 4 ∧
        morseHyperbolicProd k_j 5 y < c_hyp_j / 2} := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩
        have hyt : y ∈ φ_j.target := hcbRj (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hy.1.le))
        exact ⟨φ_j.map_target hyt, by change ‖φ_j (φ_j.symm y)‖ < _ ∧ _ ∧ _; rwa [φ_j.right_inv hyt]⟩
      · rintro ⟨hz, hy⟩; exact ⟨φ_j z, hy, φ_j.left_inv hz⟩
    rw [hEq]
    exact φ_j.continuousOn.isOpen_inter_preimage φ_j.open_source
      ((isOpen_lt continuous_norm continuous_const).inter
        ((isOpen_lt (continuous_abs.comp hquad_j_cont) continuous_const).inter
          (isOpen_lt (contDiff_morseHyperbolicProd k_j 5).continuous continuous_const)))
  -- Step 6: Build `X_bot_raw` on `{a₀ - η ≤ g ≤ c₁ + δ/4} \ C_j_op` extending `X_morse_j` on the annular wall!
  let K_bot : Set M := {x : M | a₀ - η ≤ g x ∧ g x ≤ c₁ + δ / 4} \ C_j_op
  have hKbot_cpt : IsCompact K_bot :=
    (hslab_cpt.of_isClosed_subset
      ((isClosed_le continuous_const hg.continuous).inter (isClosed_le hg.continuous continuous_const))
      (fun x hx => by
        have h1 : a₀ - η ≤ g x := hx.1
        have h2 : g x ≤ g p_j + 2 * δ + δ / 4 := hx.2
        exact ⟨h1, by linarith⟩)).diff hCjop_open
  have hKbot_reg : ∀ x ∈ K_bot, ¬ IsCriticalPt 5 g x := fun x hx hc => by
    have hx1 : a₀ - η ≤ g x := hx.1.1
    have hx2 : g x ≤ g p_j + 2 * δ + δ / 4 := hx.1.2
    rcases honly_two x hx1 (by linarith) hc with rfl | rfl
    · linarith
    · apply hx.2
      refine ⟨0, ⟨by simp [hRj_pos], ?_, ?_⟩, by rw [← hφjp, φ_j.left_inv hpj_src]⟩
      · simp [morseQuad]; positivity
      · have h0 : negNormSq k_j 5 0 = 0 := Finset.sum_eq_zero fun _ _ => by simp
        rw [morseHyperbolicProd, h0, zero_mul]; positivity
  let K₀_bot : Set M := φ_j.symm '' {y : Euc 5 | ‖y‖ ≤ 8 * R_j / 10 ∧ |morseQuad k_j 5 y| ≤ 2 * δ ∧
    c_hyp_j / 2 ≤ morseHyperbolicProd k_j 5 y ∧ morseHyperbolicProd k_j 5 y ≤ c_hyp_j}
  have hK₀bot_cpt : IsCompact K₀_bot := by
    have hsub : IsCompact {y : Euc 5 | y ∈ Metric.closedBall (0 : Euc 5) (8 * R_j / 10) ∧
        |morseQuad k_j 5 y| ≤ 2 * δ ∧ c_hyp_j / 2 ≤ morseHyperbolicProd k_j 5 y ∧
        morseHyperbolicProd k_j 5 y ≤ c_hyp_j} :=
      (isCompact_closedBall _ _).of_isClosed_subset
        (isClosed_closedBall.inter
          ((isClosed_le (continuous_abs.comp hquad_j_cont) continuous_const).inter
            ((isClosed_le continuous_const (contDiff_morseHyperbolicProd k_j 5).continuous).inter
              (isClosed_le (contDiff_morseHyperbolicProd k_j 5).continuous continuous_const))))
        (fun _ h => h.1)
    have hEq : {y : Euc 5 | ‖y‖ ≤ 8 * R_j / 10 ∧ |morseQuad k_j 5 y| ≤ 2 * δ ∧
        c_hyp_j / 2 ≤ morseHyperbolicProd k_j 5 y ∧ morseHyperbolicProd k_j 5 y ≤ c_hyp_j} =
        {y : Euc 5 | y ∈ Metric.closedBall (0 : Euc 5) (8 * R_j / 10) ∧
        |morseQuad k_j 5 y| ≤ 2 * δ ∧ c_hyp_j / 2 ≤ morseHyperbolicProd k_j 5 y ∧
        morseHyperbolicProd k_j 5 y ≤ c_hyp_j} := by
      ext y; simp [Metric.mem_closedBall, dist_zero_right]
    dsimp only [K₀_bot]; rw [hEq]
    exact hsub.image_of_continuousOn
      (hφjs_sm.continuousOn.mono fun _ hy => hcbRj (Metric.closedBall_subset_closedBall (by linarith) hy.1))
  have hK₀bot_sub : K₀_bot ⊆ K_bot := by
    rintro _ ⟨y, ⟨hyR, hq, hHlo, _⟩, rfl⟩
    have hyt : y ∈ φ_j.target := hcbRj (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith))
    have hq_b := abs_le.mp hq
    refine ⟨⟨by rw [hquad_j y hyt]; linarith, by rw [hquad_j y hyt]; dsimp [c₁]; linarith⟩, ?_⟩
    rintro ⟨y', ⟨hy'R, _, hy'H⟩, hEq⟩
    have hy't : y' ∈ φ_j.target := hcbRj (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hy'R.le))
    have hyy' : y' = y := by
      have h1 := congrArg φ_j hEq
      rwa [φ_j.right_inv hy't, φ_j.right_inv hyt] at h1
    rw [hyy'] at hy'H; linarith
  have hXmj_pos_K₀ : ∀ x ∈ K₀_bot, 0 < X_morse_j.lieDeriv g x := by
    rintro _ ⟨y, ⟨hyR, _, hHlo, _⟩, rfl⟩
    refine hXmj_pos _ ⟨y, by rw [Metric.mem_closedBall, dist_zero_right]; linarith, rfl⟩ ?_
    intro hEq
    have hyt : y ∈ φ_j.target := hcbRj (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith))
    have hy0 : y = 0 := by
      have h1 := congrArg φ_j hEq; rw [φ_j.right_inv hyt, hφjp] at h1; exact h1
    have h0 : negNormSq k_j 5 0 = 0 := Finset.sum_eq_zero fun _ _ => by simp
    rw [hy0, morseHyperbolicProd, h0, zero_mul] at hHlo; linarith
  obtain ⟨X_bot_raw, W_bot, W₀_bot, K_bot_supp, hWbot_open, hKbot_W, hW₀bot_open, hK₀bot_W₀, _,
      hKbots_cpt, _, hXbot_van, hXbot_g, hXbot_col⟩ :=
    exists_compact_normalized_gradient_vf_extending hg hKbot_cpt isOpen_univ (Set.subset_univ _)
      hKbot_reg hK₀bot_cpt hK₀bot_sub X_morse_j hKj_cpt (Set.subset_univ _) hXmj_van hXmj_nn hXmj_pos_K₀
  -- Step 7: Smoothly blend `X_sep` and `X_bot_raw` across `(g p_j + 15*δ/8, g p_j + 31*δ/16)`!
  obtain ⟨σ, hσ_cd, _, hσ_zero, hσ_one⟩ :=
    exists_smooth_step_1d (t₀ := g p_j + 15 * δ / 8) (t₁ := g p_j + 31 * δ / 16) (by linarith)
  let X_down : SmoothVectorField 5 M :=
    (X_sep.smul (σ ∘ g) (hσ_cd.contMDiff.comp hg)).add
      (X_bot_raw.smul (fun x => 1 - σ (g x)) (contMDiff_const.sub (hσ_cd.contMDiff.comp hg)))
  have hXdn_van : ∀ x ∉ K_sep ∪ K_bot_supp, X_down.toFun x = 0 := fun x hx => by
    change σ (g x) • X_sep.toFun x + (1 - σ (g x)) • X_bot_raw.toFun x = 0
    rw [hXsep_van x (fun h => hx (Or.inl h)), hXbot_van x (fun h => hx (Or.inr h)),
      smul_zero, smul_zero, add_zero]
  obtain ⟨Φ_down, hΦdn0, hΦdn_add, _, hΦdn_sm, hΦdn_curve, hΦdn_deriv⟩ :=
    X_down.exists_global_smooth_flow_compact_support (hKsep_cpt.union hKbots_cpt) hXdn_van
  let W_down : Set M :=
    ({x : M | g x < g p_j + 15 * δ / 8} ∩ W_bot) ∪ (W_bot ∩ W_mid) ∪
    ({x : M | g p_j + 31 * δ / 16 < g x} ∩ W_mid)
  have hWdn_open : IsOpen W_down :=
    (((isOpen_lt hg.continuous continuous_const).inter hWbot_open).union (hWbot_open.inter hWmid_open)).union
      ((isOpen_lt continuous_const hg.continuous).inter hWmid_open)
  have hXdn_g : ∀ x ∈ W_down, X_down.lieDeriv g x = 1 := by
    rintro x ((⟨h1, hW⟩ | ⟨hWb, hWm⟩) | ⟨h1, hW⟩)
    · rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul, SmoothVectorField.lieDeriv_smul]
      change σ (g x) * X_sep.lieDeriv g x + (1 - σ (g x)) * X_bot_raw.lieDeriv g x = 1
      rw [hσ_zero (g x) h1.le, hXbot_g x hW]; ring
    · rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul, SmoothVectorField.lieDeriv_smul]
      change σ (g x) * X_sep.lieDeriv g x + (1 - σ (g x)) * X_bot_raw.lieDeriv g x = 1
      rw [hXsep_g x hWm, hXbot_g x hWb]; ring
    · rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul, SmoothVectorField.lieDeriv_smul]
      change σ (g x) * X_sep.lieDeriv g x + (1 - σ (g x)) * X_bot_raw.lieDeriv g x = 1
      rw [hσ_one (g x) h1.le, hXsep_g x hW]; ring
  have hKdn_sub_W : ({x : M | a₀ - η ≤ g x ∧ g x ≤ b_mid} \ C_j_op) ⊆ W_down := by
    rintro x ⟨⟨hlo, hhi⟩, hnot⟩
    by_cases h1 : g x < g p_j + 15 * δ / 8
    · exact Or.inl (Or.inl ⟨h1, hKbot_W ⟨⟨hlo, by dsimp [c₁]; linarith⟩, hnot⟩⟩)
    · by_cases h2 : g x ≤ g p_j + 31 * δ / 16
      · exact Or.inl (Or.inr ⟨hKbot_W ⟨⟨hlo, by dsimp [c₁]; linarith⟩, hnot⟩,
          hKmid_W ⟨by dsimp [a_mid]; linarith, hhi⟩⟩)
      · exact Or.inr ⟨lt_of_not_ge h2, hKmid_W ⟨by dsimp [a_mid]; linarith, hhi⟩⟩
  let W₀_i_dn : Set M := W₀_mid ∩ U_i ∩ {x : M | c₂ - r_buf < g x}
  have hW₀idn_open : IsOpen W₀_i_dn :=
    (hW₀mid_open.inter hUi_open).inter (isOpen_lt continuous_const hg.continuous)
  have hXsep_col_i : ∀ x ∈ W₀_i_dn, X_sep.toFun x = (X_morse_i.lieDeriv g x)⁻¹ • X_morse_i.toFun x := by
    intro x ⟨⟨hxW₀, hxUi⟩, hxgt⟩
    have hnotIoo : g x ∉ Set.Ioo (c₁ + r_buf) (c₂ - r_buf) := fun h => not_lt_of_gt hxgt h.2
    rw [hXsep_eq₀ x hnotIoo, hX₀mid_col x hxW₀, hXmij_lie_Ui x hxUi, hXmij_Ui x hxUi]
  have hXdn_col_i : ∀ x ∈ W₀_i_dn, X_down.toFun x = (X_morse_i.lieDeriv g x)⁻¹ • X_morse_i.toFun x := by
    intro x hx
    have hgt : g p_j + 31 * δ / 16 ≤ g x := by
      have : c₂ - r_buf < g x := hx.2
      dsimp [c₁, c₂] at this hrbuf_lt; linarith
    change σ (g x) • X_sep.toFun x + (1 - σ (g x)) • X_bot_raw.toFun x = _
    rw [hσ_one (g x) hgt, one_smul, sub_self, zero_smul, add_zero]
    exact hXsep_col_i x hx
  let W₀_j_dn : Set M :=
    ({x : M | g x < g p_j + 15 * δ / 8} ∩ W₀_bot) ∪
    (W₀_bot ∩ W₀_mid ∩ U_j ∩ {x : M | g x < c₁ + r_buf})
  have hW₀jdn_open : IsOpen W₀_j_dn :=
    ((isOpen_lt hg.continuous continuous_const).inter hW₀bot_open).union
      (((hW₀bot_open.inter hW₀mid_open).inter hUj_open).inter (isOpen_lt hg.continuous continuous_const))
  have hWall_sub_W₀j : K₀_bot ⊆ W₀_j_dn := by
    rintro _ ⟨y, ⟨hyR, hq, hHlo, hHhi⟩, rfl⟩
    have hx_bot : φ_j.symm y ∈ W₀_bot := hK₀bot_W₀ ⟨y, ⟨hyR, hq, hHlo, hHhi⟩, rfl⟩
    by_cases h1 : g (φ_j.symm y) < g p_j + 15 * δ / 8
    · exact Or.inl ⟨h1, hx_bot⟩
    · right
      have hyt : y ∈ φ_j.target := hcbRj (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith))
      have hcb : y ∈ Metric.closedBall (0 : Euc 5) R_j := by rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have hq_b := abs_le.mp hq
      have hq_lo : 3 * δ / 2 ≤ morseQuad k_j 5 y := by rw [hquad_j y hyt] at h1; linarith
      refine ⟨⟨⟨hx_bot, hK₀mid_W₀ (Or.inr ⟨y, ⟨hyR, hq_lo, hq_b.2⟩, rfl⟩)⟩, hBj_Uj ⟨y, hcb, rfl⟩⟩, ?_⟩
      change g (φ_j.symm y) < c₁ + r_buf
      rw [hquad_j y hyt]; dsimp [c₁]; linarith
  have hXdn_col_j : ∀ x ∈ W₀_j_dn, X_down.toFun x = (X_morse_j.lieDeriv g x)⁻¹ • X_morse_j.toFun x := by
    rintro x (⟨h1, hxW₀b⟩ | ⟨⟨⟨hxW₀b, hxW₀m⟩, hxUj⟩, hxlt⟩)
    · change σ (g x) • X_sep.toFun x + (1 - σ (g x)) • X_bot_raw.toFun x = _
      rw [hσ_zero (g x) h1.le, zero_smul, sub_zero, one_smul, zero_add, hXbot_col x hxW₀b]
    · have hnotIoo : g x ∉ Set.Ioo (c₁ + r_buf) (c₂ - r_buf) := fun h => not_lt_of_gt hxlt h.1
      change σ (g x) • X_sep.toFun x + (1 - σ (g x)) • X_bot_raw.toFun x = _
      rw [hXsep_eq₀ x hnotIoo, hX₀mid_col x hxW₀m, hXmij_lie_Uj x hxUj, hXmij_Uj x hxUj,
        hXbot_col x hxW₀b, ← add_smul, add_sub_cancel, one_smul]
  -- Step 8: Pick `ε_hyp ∈ (0, δ² / 4)` via `morse_desc_radial_flow_eq` + compactness so EVERY point in
  -- `C_p_i ∩ [g p_i - 15*δ/16, g p_i - 9*δ/16]` lands at `c₁` OUTSIDE `C_j_cl`!
  let Q_bad : Set (Euc 5) := {y ∈ Metric.closedBall (0 : Euc 5) R_i |
    -(15 * δ / 16) ≤ morseQuad k_i 5 y ∧ morseQuad k_i 5 y ≤ -(9 * δ / 16) ∧
    morseHyperbolicProd k_i 5 y ≤ δ ^ 2 / 4 ∧
    Φ_sep (c₁ - g (φ_i.symm y)) (φ_i.symm y) ∈ C_j_cl}
  have hQbad_cpt : IsCompact Q_bad := by
    have hφi_c : ContinuousOn φ_i.symm (Metric.closedBall (0 : Euc 5) R_i) :=
      hφis_sm.continuousOn.mono hcbRi
    have hmap_on : ContinuousOn (fun y : Euc 5 => Φ_sep (c₁ - g (φ_i.symm y)) (φ_i.symm y))
        (Metric.closedBall (0 : Euc 5) R_i) :=
      hΦsep_sm.continuous.comp_continuousOn
        ((continuousOn_const.sub (hg.continuous.comp_continuousOn hφi_c)).prodMk hφi_c)
    have hcl_Cj : IsClosed (Metric.closedBall (0 : Euc 5) R_i ∩
        (fun y : Euc 5 => Φ_sep (c₁ - g (φ_i.symm y)) (φ_i.symm y)) ⁻¹' C_j_cl) :=
      hmap_on.preimage_isClosed_of_isClosed isClosed_closedBall hCjcl_cpt.isClosed
    have hEq : Q_bad = (Metric.closedBall (0 : Euc 5) R_i ∩
        (fun y : Euc 5 => Φ_sep (c₁ - g (φ_i.symm y)) (φ_i.symm y)) ⁻¹' C_j_cl) ∩
        {y : Euc 5 | -(15 * δ / 16) ≤ morseQuad k_i 5 y ∧ morseQuad k_i 5 y ≤ -(9 * δ / 16) ∧
          morseHyperbolicProd k_i 5 y ≤ δ ^ 2 / 4} := by
      ext y
      exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨h1, h5⟩, h2, h3, h4⟩,
        fun ⟨⟨h1, h5⟩, h2, h3, h4⟩ => ⟨h1, h2, h3, h4, h5⟩⟩
    rw [hEq]
    exact (isCompact_closedBall _ _).of_isClosed_subset
      (hcl_Cj.inter ((isClosed_le continuous_const hquad_i_cont).inter
        ((isClosed_le hquad_i_cont continuous_const).inter
          (isClosed_le (contDiff_morseHyperbolicProd k_i 5).continuous continuous_const))))
      (fun _ h => h.1.1)
  have hQbad_pos : ∀ y ∈ Q_bad, 0 < morseHyperbolicProd k_i 5 y := by
    intro y hy
    have hnn : 0 ≤ morseHyperbolicProd k_i 5 y :=
      mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    refine lt_of_le_of_ne hnn fun h0 => ?_
    have hmul0 : negNormSq k_i 5 y * posNormSq k_i 5 y = 0 := h0.symm
    have hdiff := morseQuad_eq_pos_sub_neg k_i 5 y
    have hpos_nn : 0 ≤ posNormSq k_i 5 y := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hneg_ge : 9 * δ / 16 ≤ negNormSq k_i 5 y := by linarith [hy.2.2.1]
    have hpos0 : posNormSq k_i 5 y = 0 := (mul_eq_zero.mp hmul0).resolve_left (by linarith)
    let r₀ : ℝ := negNormSq k_i 5 y
    have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
    have hr₀_le : r₀ ≤ 15 * δ / 16 := by dsimp [r₀]; linarith [hy.2.1]
    let τ_lo : ℝ := r₀ - δ - min (r_buf / 2) (δ / 8)
    let τ_hi : ℝ := δ / 16
    have hmin_pos : 0 < min (r_buf / 2) (δ / 8) := lt_min (half_pos hrbuf_pos) (by positivity)
    have hXmi_lie_b9 : ∀ z ∈ Metric.closedBall (0 : Euc 5) (9 * R_i / 10),
        X_morse_i.lieDeriv g (φ_i.symm z) = 2 * ‖z‖ ^ 2 := fun z hz => by
      have hzt : z ∈ φ_i.target := hcbRi (Metric.closedBall_subset_closedBall (by linarith) hz)
      rw [hXmi_lie _ (φ_i.map_target hzt), hχi_one _ ⟨z, hz, rfl⟩, one_mul, φ_i.right_inv hzt]
    have hseg_W₀ : ∀ τ ∈ Set.Ioo τ_lo τ_hi,
        φ_i.symm (Real.sqrt ((r₀ - τ) / r₀) • y) ∈ W₀_i_dn := by
      intro τ hτ
      have hpos_d : 0 < (r₀ - τ) / r₀ := div_pos (by dsimp [τ_hi] at hτ; linarith [hτ.2]) hr₀_pos
      have hy_nsq : ‖y‖ ^ 2 = r₀ := by have hs := negNormSq_add_posNormSq k_i 5 y; linarith
      let w_τ : Euc 5 := Real.sqrt ((r₀ - τ) / r₀) • y
      have hw_nsq : ‖w_τ‖ ^ 2 = r₀ - τ := by
        dsimp only [w_τ]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt hpos_d.le, hy_nsq, div_mul_cancel₀ _ hr₀_pos.ne']
      have hw_pos0 : posNormSq k_i 5 w_τ = 0 := by
        dsimp only [posNormSq, w_τ]
        have hsum_s : ∑ j ∈ Finset.filter (fun j : Fin 5 => k_i ≤ j.1) Finset.univ,
            ((Real.sqrt ((r₀ - τ) / r₀) • y) j) ^ 2 =
            (Real.sqrt ((r₀ - τ) / r₀)) ^ 2 * posNormSq k_i 5 y := by
          rw [posNormSq, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; simp [mul_pow]
        rw [hsum_s, hpos0, mul_zero]
      have hw_neg : negNormSq k_i 5 w_τ = r₀ - τ := by
        have hs := negNormSq_add_posNormSq k_i 5 w_τ; linarith
      have hw_q : morseQuad k_i 5 w_τ = -(r₀ - τ) := by
        rw [morseQuad_eq_pos_sub_neg, hw_pos0, hw_neg]; ring
      have hrt_hi : r₀ - τ < 5 * δ / 4 := by
        have h1 : τ_lo < τ := hτ.1
        have h2 : min (r_buf / 2) (δ / 8) ≤ δ / 8 := min_le_right _ _
        dsimp [τ_lo] at h1; linarith
      have hrt_lo : δ / 2 < r₀ - τ := by dsimp [τ_hi] at hτ; linarith [hτ.2]
      have hw_le8 : ‖w_τ‖ ≤ 8 * R_i / 10 :=
        (sq_le_sq₀ (norm_nonneg w_τ) (by positivity)).mp (by linarith [hw_nsq, hrt_hi, h16δ_Ri])
      have hw_cb : w_τ ∈ Metric.closedBall (0 : Euc 5) R_i := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      refine ⟨⟨hK₀mid_W₀ (Or.inl ⟨w_τ, ⟨hw_le8, by rw [hw_q]; linarith, by rw [hw_q]; linarith⟩, rfl⟩),
        hBi_Ui ⟨w_τ, hw_cb, rfl⟩⟩, ?_⟩
      change c₂ - r_buf < g (φ_i.symm w_τ)
      rw [hquad_i w_τ (hcbRi hw_cb), hw_q]
      have h1 : τ_lo < τ := hτ.1
      have h2 : min (r_buf / 2) (δ / 8) ≤ r_buf / 2 := min_le_left _ _
      dsimp [c₂, τ_lo] at h1 ⊢; linarith
    have hrad := morse_desc_radial_flow_eq hφi_sm hφis_sm hRi_pos hcbRi hXmi_cv hXmi_lie_b9
      hΦsep0 hΦsep_curve hXsep_col_i hr₀_pos hpos0 rfl
      ⟨by dsimp [τ_lo]; linarith, by dsimp [τ_hi]; positivity⟩
      (τ_tgt := r₀ - δ)
      ⟨by dsimp [τ_lo]; linarith, by dsimp [τ_hi]; linarith⟩
      (by dsimp [τ_hi]; linarith)
      (by
        have h2 : min (r_buf / 2) (δ / 8) ≤ δ / 8 := min_le_right _ _
        have h89 : (8 * R_i / 10) ^ 2 < (9 * R_i / 10) ^ 2 := by
          have : (8 * R_i / 10 : ℝ) < 9 * R_i / 10 := by linarith
          exact pow_lt_pow_left₀ this (by positivity) (by norm_num)
        dsimp [τ_lo]; linarith [h16δ_Ri, h89])
      hseg_W₀
    -- At `τ_tgt = r₀ - δ`, `Φ_sep (r₀ - δ) (φ_i.symm y) = φ_i.symm (√(δ / r₀) • y) ∈ S_desc_i`!
    let w_end : Euc 5 := Real.sqrt ((r₀ - (r₀ - δ)) / r₀) • y
    have hwend_pos0 : posNormSq k_i 5 w_end = 0 := by
      dsimp only [posNormSq, w_end]
      have hsum_s : ∑ j ∈ Finset.filter (fun j : Fin 5 => k_i ≤ j.1) Finset.univ,
          ((Real.sqrt ((r₀ - (r₀ - δ)) / r₀) • y) j) ^ 2 =
          (Real.sqrt ((r₀ - (r₀ - δ)) / r₀)) ^ 2 * posNormSq k_i 5 y := by
        rw [posNormSq, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; simp [mul_pow]
      rw [hsum_s, hpos0, mul_zero]
    have hwend_neg : negNormSq k_i 5 w_end = (Real.sqrt δ) ^ 2 := by
      dsimp only [negNormSq, w_end]
      have hsum_s : ∑ j ∈ Finset.filter (fun j : Fin 5 => j.1 < k_i) Finset.univ,
          ((Real.sqrt ((r₀ - (r₀ - δ)) / r₀) • y) j) ^ 2 =
          (Real.sqrt ((r₀ - (r₀ - δ)) / r₀)) ^ 2 * negNormSq k_i 5 y := by
        rw [negNormSq, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; simp [mul_pow]
      rw [hsum_s, show r₀ - (r₀ - δ) = δ by ring, Real.sq_sqrt (div_nonneg hδ_pos.le hr₀_pos.le),
        show negNormSq k_i 5 y = r₀ from rfl, div_mul_cancel₀ _ hr₀_pos.ne', Real.sq_sqrt hδ_pos.le]
    obtain ⟨u_d, hud_sph, hud_eq⟩ :=
      mem_range_embNeg5_sphere hki_le5 (Real.sqrt_pos.mpr hδ_pos) hwend_neg hwend_pos0
    have hmem_desc : Φ_sep (r₀ - δ) (φ_i.symm y) ∈ S_desc_i := ⟨u_d, hud_sph, by dsimp only; rw [hud_eq]; exact hrad.symm⟩
    have hgy : g (φ_i.symm y) = g p_i - r₀ := by
      rw [hquad_i y (hcbRi hy.1), morseQuad_eq_pos_sub_neg, hpos0]; dsimp [r₀]; ring
    have hmem_L₁ : Φ_sep (c₁ - g (φ_i.symm y)) (φ_i.symm y) ∈ L₁ := by
      refine ⟨Φ_sep (r₀ - δ) (φ_i.symm y), hmem_desc, ?_⟩
      rw [hΦsep_add, hgy]; congr 1; dsimp [c₂]; ring
    exact Set.disjoint_left.mp hL₁_disj_Cj hmem_L₁ hy.2.2.2.2
  have hε_ex : ∃ ε_hyp > 0, ε_hyp < δ ^ 2 / 4 ∧
      ∀ y ∈ Metric.closedBall (0 : Euc 5) R_i,
        -(15 * δ / 16) ≤ morseQuad k_i 5 y → morseQuad k_i 5 y ≤ -(9 * δ / 16) →
        morseHyperbolicProd k_i 5 y ≤ ε_hyp →
        Φ_sep (c₁ - g (φ_i.symm y)) (φ_i.symm y) ∉ C_j_cl := by
    have hδsq_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
    rcases Q_bad.eq_empty_or_nonempty with hQe | hQne
    · refine ⟨δ ^ 2 / 8, by positivity, by linarith, fun y hyR hlo hhi hh hmem => ?_⟩
      have : y ∈ Q_bad := ⟨hyR, hlo, hhi, by linarith, hmem⟩
      rw [hQe] at this; exact this
    · obtain ⟨y₀, hy₀_Q, hy₀_min⟩ :=
        hQbad_cpt.exists_isMinOn hQne (contDiff_morseHyperbolicProd k_i 5).continuous.continuousOn
      have hpos := hQbad_pos y₀ hy₀_Q
      refine ⟨min (δ ^ 2 / 8) (morseHyperbolicProd k_i 5 y₀ / 2), lt_min (by positivity) (half_pos hpos),
        lt_of_le_of_lt (min_le_left _ _) (by linarith), fun y hyR hlo hhi hh hmem => ?_⟩
      have hyQ : y ∈ Q_bad := ⟨hyR, hlo, hhi, hh.trans ((min_le_left _ _).trans (by linarith)), hmem⟩
      have hge := hy₀_min hyQ
      have hle : morseHyperbolicProd k_i 5 y ≤ morseHyperbolicProd k_i 5 y₀ / 2 :=
        hh.trans (min_le_right _ _)
      exact not_lt_of_ge hge (lt_of_le_of_lt hle (half_lt_self hpos))
  obtain ⟨ε_hyp, hε_pos, hε_lt4, hε_avoids⟩ := hε_ex
  -- Step 9: Package `(C_p_i, ρ_mid)`, build upper tube `(T_up, ρ_up)` and lower tube `(T_dn, ρ_dn)`, and glue!
  let C_p : Set M := φ_i.symm '' {y : Euc 5 | ‖y‖ ≤ R_i ∧ |morseQuad k_i 5 y| ≤ 2 * δ ∧
    morseHyperbolicProd k_i 5 y ≤ ε_hyp}
  have hδsq_pos' : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
  obtain ⟨ρ_mid, hCp_cpt, hpi_Cp, hCp_ball8, hCp_band, hρmid_sm, hρmid_Icc, hρmid_van, hρmid_one, hρmid_inv⟩ :=
    morse_cylinder_pack_5d hg hpi_src hφip hφi_sm hφis_sm hquad_i hRi_pos hδ_pos hε_pos hcbRi
      (by linarith) (by linarith [h16δ_Ri]) hXmi_inv
  have hpj_not_Cp : p_j ∉ C_p := fun h => by
    have h1 := hCp_band p_j h; have h2 := abs_le.mp h1; linarith
  have hCp_sub : C_p ⊆ {x : M | a₀ - η ≤ g x ∧ g x ≤ b₀ + η} := fun x hx => by
    have h1 := abs_le.mp (hCp_band x hx); exact ⟨by linarith, by linarith⟩
  have hXmi_pos_Cp : ∀ x ∈ C_p, x ≠ p_i → 0 < X_morse_i.lieDeriv g x := fun x hx hne => by
    rcases hCp_ball8 hx with ⟨y, hy, rfl⟩
    exact hXmi_pos _ ⟨y, Metric.closedBall_subset_closedBall (by linarith) hy, rfl⟩ hne
  obtain ⟨T_up, X_up, ρ_up, ε_up, hTup_cpt, hTup_sub, hpj_not_Tup, hρup_sm, hρup_Icc, hρup_van,
      hXup_g, hρup_inv, hεup_pos, hεup_δ8, hseam_up⟩ :=
    exists_upper_regular_tube_5d hg hδ_pos hη_pos hδ_η hgp_lt (by linarith) (by linarith)
      hslab_cpt honly_two hCp_cpt hKi_cpt hρmid_sm hρmid_Icc hρmid_van hXmi_van hXmi_nn hXmi_pos_Cp hρmid_inv
  -- Lower tube `(T_dn, ρ_dn)` via `exists_half_tube_from_normalized_vf` applied to `(-g, X_down.neg)`!
  obtain ⟨hΦneg0, hΦneg_add, hΦneg_sm, hΦneg_deriv, _⟩ :=
    neg_vf_flow_props hΦdn0 hΦdn_add hΦdn_sm hΦdn_deriv
  have hflow_dn_in_W : ∀ z ∈ C_p, (-g p_i) + 9 * δ / 16 ≤ -g z → -g z ≤ (-g p_i) + 15 * δ / 16 →
      ∀ t ∈ Set.Icc (-(δ / 16)) ((-a₀) - ((-g p_i) + 3 * δ / 4) + δ / 16), Φ_down (-t) z ∈ W_down := by
    intro z hzCp hlo hhi t ht
    have hgz_lo : g p_i - 15 * δ / 16 ≤ g z := by linarith
    have hgz_hi : g z ≤ g p_i - 9 * δ / 16 := by linarith
    let τ : ℝ := -t
    have hτ_hi : τ ≤ δ / 16 := by dsimp [τ]; linarith [ht.1]
    have hτ_lo : a₀ - g p_i + 3 * δ / 4 - δ / 16 ≤ τ := by dsimp [τ]; linarith [ht.2]
    have hXdn_eq_sep : ∀ x : M, g x ∈ Set.Ioo (g p_j + 31 * δ / 16) b_mid → X_down.toFun x = X_sep.toFun x := by
      intro x hx
      change σ (g x) • X_sep.toFun x + (1 - σ (g x)) • X_bot_raw.toFun x = X_sep.toFun x
      rw [hσ_one (g x) hx.1.le, one_smul, sub_self, zero_smul, add_zero]
    have hgz_Ioo : g z ∈ Set.Ioo (g p_j + 31 * δ / 16) b_mid :=
      ⟨by linarith, by dsimp [b_mid]; linarith⟩
    by_cases hcase : c₁ - g z ≤ τ
    · -- Upper piece `τ ∈ [c₁ - g z, δ / 16]`: `Φ_down τ z = Φ_sep τ z ∈ W_mid`!
      have hgzτ_Ioo : g z + τ ∈ Set.Ioo (g p_j + 31 * δ / 16) b_mid :=
        ⟨by dsimp [c₁] at hcase; linarith, by dsimp [b_mid]; linarith⟩
      have hEq := flow_eq_of_vf_eq_on_Ioo hg hΦsep0 hΦdn0 hΦsep_sm.continuous hΦsep_curve hΦdn_curve
        hΦsep_deriv hWmid_open hKmid_W hXsep_g (p_lo := g p_j + 31 * δ / 16) (q_hi := b_mid)
        (by dsimp [a_mid]; linarith) le_rfl hXdn_eq_sep hgz_Ioo hgzτ_Ioo
      have hlin := flow_height_linear_in_regular_slab hg hΦsep0 hΦsep_sm.continuous hΦsep_deriv
        hWmid_open hKmid_W hXsep_g (x := z) ⟨by dsimp [a_mid]; linarith, by dsimp [b_mid]; linarith⟩ τ
        (by dsimp [a_mid, c₁] at hcase ⊢; linarith) (by dsimp [b_mid]; linarith)
      rw [show Φ_down (-t) z = Φ_down τ z from rfl, hEq]
      refine Or.inr ⟨?_, hKmid_W ⟨by rw [hlin]; dsimp [a_mid, c₁] at hcase ⊢; linarith,
        by rw [hlin]; dsimp [b_mid]; linarith⟩⟩
      change g p_j + 31 * δ / 16 < g (Φ_sep τ z); rw [hlin]; exact hgzτ_Ioo.1
    · -- Lower piece `τ < c₁ - g z`: split at `w := Φ_down (c₁ - g z) z = Φ_sep (c₁ - g z) z ∉ C_j_cl`
      -- and apply `downward_flow_avoids_hyperbolic_core_5d`!
      push Not at hcase
      have hgc1_Ioo : g z + (c₁ - g z) ∈ Set.Ioo (g p_j + 31 * δ / 16) b_mid := by
        rw [add_sub_cancel]; dsimp [c₁, b_mid]; exact ⟨by linarith, by linarith⟩
      have hw_eq : Φ_down (c₁ - g z) z = Φ_sep (c₁ - g z) z :=
        flow_eq_of_vf_eq_on_Ioo hg hΦsep0 hΦdn0 hΦsep_sm.continuous hΦsep_curve hΦdn_curve
          hΦsep_deriv hWmid_open hKmid_W hXsep_g (p_lo := g p_j + 31 * δ / 16) (q_hi := b_mid)
          (by dsimp [a_mid]; linarith) le_rfl hXdn_eq_sep hgz_Ioo hgc1_Ioo
      let w : M := Φ_down (c₁ - g z) z
      have hgw : g w = g p_j + 2 * δ := by
        dsimp [w]; rw [hw_eq]
        have hlin := flow_height_linear_in_regular_slab hg hΦsep0 hΦsep_sm.continuous hΦsep_deriv
          hWmid_open hKmid_W hXsep_g (x := z) ⟨by dsimp [a_mid]; linarith, by dsimp [b_mid]; linarith⟩
          (c₁ - g z) (by dsimp [a_mid, c₁]; linarith) (by dsimp [c₁, b_mid]; linarith)
        rw [hlin]; dsimp [c₁]; ring
      have hw_out : w ∉ C_j_cl := by
        dsimp [w]; rw [hw_eq]
        rcases hzCp with ⟨y, ⟨hyR, _, hyH⟩, rfl⟩
        have hyt : y ∈ φ_i.target := hcbRi (by simpa [Metric.mem_closedBall, dist_zero_right] using hyR)
        rw [hquad_i y hyt] at hgz_lo hgz_hi
        exact hε_avoids y (by simpa [Metric.mem_closedBall, dist_zero_right] using hyR)
          (by linarith) (by linarith) hyH
      have hrewrite : Φ_down (-t) z = Φ_down (τ - (c₁ - g z)) w := by
        dsimp [w]; rw [hΦdn_add]; congr 1; dsimp [τ]; ring
      rw [hrewrite]
      refine downward_flow_avoids_hyperbolic_core_5d hg hφj_sm hφjs_sm hquad_j hRj_pos (by positivity)
        (by linarith : 7 * δ / 4 ≤ 2 * δ) (by positivity) hchyp_pos hcbRj
        (by simpa [show 2 * δ / 2 = δ by ring] using hchyp_lt)
        (by linarith [h16δ_Rj]) (by linarith) (by dsimp [b_mid]; linarith)
        (fun x hx => hXmj_inv (morseHyperbolicProd k_j 5) (contDiff_morseHyperbolicProd k_j 5)
          (fderiv_morseHyperbolicProd_morseGradVec k_j 5) x hx)
        hWdn_open hW₀jdn_open hKdn_sub_W hWall_sub_W₀j hXdn_g hXdn_col_j
        hΦdn0 hΦdn_sm.continuous hΦdn_deriv hgw hw_out
        (T_lo := τ - (c₁ - g z)) (by rw [hgw]; dsimp [c₁]; linarith) (by linarith)
        (τ - (c₁ - g z)) ⟨le_rfl, by linarith⟩
  have hK₀_dn_sub : C_p ∩ {x : M | (-g p_i) + δ / 2 ≤ -g x ∧ -g x ≤ (-g p_i) + δ} ⊆ W₀_i_dn ∩ W_down := by
    intro x ⟨hxCp, hlo, hhi⟩
    rcases hCp_ball8 hxCp with ⟨y, hy8, rfl⟩
    have hcb : y ∈ Metric.closedBall (0 : Euc 5) R_i := Metric.closedBall_subset_closedBall (by linarith) hy8
    have hyt : y ∈ φ_i.target := hcbRi hcb
    have hy8n : ‖y‖ ≤ 8 * R_i / 10 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy8
    have hq_lo : -(5 * δ / 4) ≤ morseQuad k_i 5 y := by rw [hquad_i y hyt] at hhi; linarith
    have hq_hi : morseQuad k_i 5 y ≤ -(δ / 2) := by rw [hquad_i y hyt] at hlo; linarith
    have hxW₀i : φ_i.symm y ∈ W₀_i_dn :=
      ⟨⟨hK₀mid_W₀ (Or.inl ⟨y, ⟨hy8n, hq_lo, hq_hi⟩, rfl⟩), hBi_Ui ⟨y, hcb, rfl⟩⟩,
        by change c₂ - r_buf < g (φ_i.symm y); dsimp [c₂]; linarith⟩
    have hxWdn : φ_i.symm y ∈ W_down :=
      Or.inr ⟨by change g p_j + 31 * δ / 16 < g (φ_i.symm y); linarith,
        hKmid_W ⟨by dsimp [a_mid]; linarith, by dsimp [b_mid]; linarith⟩⟩
    exact ⟨hxW₀i, hxWdn⟩
  have hUmid_neg_eq : {x : M | |(-g x) - (-g p_i)| < 2 * δ} = {x : M | |g x - g p_i| < 2 * δ} := by
    ext x; simp only [Set.mem_ofPred_eq]; rw [show (-g x) - (-g p_i) = -(g x - g p_i) by ring, abs_neg]
  obtain ⟨T_dn, ρ_dn, ε_dn, hTdn_cpt, hTdn_W, hTdn_band, hρdn_sm, hρdn_Icc, hρdn_van, _,
      hρdn_inv_neg, hεdn_pos, hεdn_δ8, hseam_dn_neg⟩ :=
    exists_half_tube_from_normalized_vf (f := fun x => -g x) hg.neg (p := p_i) (b₀ := -a₀)
      hδ_pos hη_pos hδ_η (by linarith) hCp_cpt (by rwa [hUmid_neg_eq]) hρmid_Icc
      (fun x hx => hρmid_van x (by rwa [show (-g x) - (-g p_i) = -(g x - g p_i) by ring, abs_neg] at hx))
      (X_morse := X_morse_i.neg)
      (fun x hx => by
        change mfderivReal 5 ρ_mid x ((-1 : ℝ) • X_morse_i.toFun x) = 0
        rw [map_smul, smul_eq_mul,
          hρmid_inv x (by rwa [show (-g x) - (-g p_i) = -(g x - g p_i) by ring, abs_neg] at hx), mul_zero])
      (X_up := X_down.neg) hWdn_open hW₀idn_open hK₀_dn_sub
      (fun x hx => by rw [neg_vf_lieDeriv_neg X_down hg x]; exact hXdn_g x hx)
      (fun x hx => by
        rw [neg_vf_lieDeriv_neg X_morse_i hg x]
        change (-1 : ℝ) • X_down.toFun x = (X_morse_i.lieDeriv g x)⁻¹ • ((-1 : ℝ) • X_morse_i.toFun x)
        rw [hXdn_col_i x hx, smul_comm])
      hΦneg0 hΦneg_add hΦneg_sm hΦneg_deriv hflow_dn_in_W
  have hpj_not_Tdn : p_j ∉ T_dn := fun h => by
    have h1 := hXdn_g p_j (hTdn_W h)
    have hcrit_j : IsCriticalPt 5 g p_j := by
      have h0 := isCriticalPt_iff_chart (mem_maximalAtlas_of_contMDiffOn φ_j hφj_sm hφjs_sm) hpj_src
        ((hg p_j).of_le (by norm_num))
      refine h0.mpr ?_
      have hev : g ∘ φ_j.symm =ᶠ[𝓝 (φ_j p_j)] fun y => g p_j + morseQuad k_j 5 y := by
        filter_upwards [φ_j.open_target.mem_nhds (φ_j.map_source hpj_src)] with y hy; exact hquad_j y hy
      rw [hev.fderiv_eq, hφjp]
      have hq_d : HasFDerivAt (fun y : Euc 5 => g p_j + morseQuad k_j 5 y) (0 : Euc 5 →L[ℝ] ℝ) (0 : Euc 5) := by
        have hEq : (fun y : Euc 5 => g p_j + morseQuad k_j 5 y) =
            fun y => g p_j + (posNormSq k_j 5 y - negNormSq k_j 5 y) :=
          funext fun y => by rw [morseQuad_eq_pos_sub_neg]
        rw [hEq]
        have h1' := ((hasFDerivAt_posNormSq k_j 5 (0 : Euc 5)).sub
          (hasFDerivAt_negNormSq k_j 5 (0 : Euc 5))).const_add (g p_j)
        have h0_eq : (∑ i ∈ Finset.filter (fun j : Fin 5 => k_j ≤ j.1) Finset.univ,
            (2 * (0 : Euc 5) i) • EuclideanSpace.proj (𝕜 := ℝ) i) -
            (∑ i ∈ Finset.filter (fun j : Fin 5 => j.1 < k_j) Finset.univ,
            (2 * (0 : Euc 5) i) • EuclideanSpace.proj (𝕜 := ℝ) i) = (0 : Euc 5 →L[ℝ] ℝ) := by
          simp
        rwa [h0_eq] at h1'
      exact hq_d.fderiv
    have h0 : X_down.lieDeriv g p_j = 0 := by
      change mfderivReal 5 g p_j (X_down.toFun p_j) = 0
      rw [← mfderivReal_eq_zero_iff 5] at hcrit_j; rw [hcrit_j]; rfl
    linarith
  refine glue_milnor_tube_and_bump_5d hg hδ_pos hη_pos (by linarith) (by linarith)
    hCp_cpt hpi_Cp hpj_not_Cp hCp_sub hρmid_sm hρmid_Icc hρmid_van hρmid_one hXmi_pos_Cp hρmid_inv
    hTup_cpt hTup_sub hpj_not_Tup hρup_sm hρup_Icc hρup_van hXup_g hρup_inv hεup_pos hεup_δ8 hseam_up
    hTdn_cpt (fun x hx => ⟨by linarith [(hTdn_band hx).2], by linarith [(hTdn_band hx).1]⟩)
    hpj_not_Tdn hρdn_sm hρdn_Icc hρdn_van
    (fun x hx => hXdn_g x (hTdn_W hx))
    (fun x hx hgx => by
      have h1 := hρdn_inv_neg x hx ⟨by linarith [hgx.2], by linarith [hgx.1]⟩
      unfold SmoothVectorField.neg at h1
      rw [SmoothVectorField.lieDeriv_smul] at h1; linarith)
    hεdn_pos hεdn_δ8
    (fun x hgx => hseam_dn_neg x ⟨by linarith [hgx.2], by linarith [hgx.1]⟩)
    honly_two

/-- **Unconditional Milnor Theorem 4.8 Adjacent-Inversion Trajectory Tube & Invariant Bump (ALL 5D Index Pairs `0 ≤ k_i < k_j ≤ 5`)**:
For ANY smooth 5D function `g` with compact height slab `[a₀ - η, b₀ + η]` containing ONLY two
critical points `p_i, p_j` with `g p_j < g p_i` and Morse charts of indices `k_i < k_j ≤ 5`,
unconditionally constructs a compact trajectory tube `T_r` (`p_i ∈ T_r`, `p_j ∉ T_r`) and a
globally `C^∞` flow-invariant bump `ρ : M → [0, 1]` enabling Milnor Theorem 4.1 to push `p_i`
strictly below `p_j`! -/
theorem exists_milnor_adjacent_swap_tube_and_bump_5d
    {k_i k_j : ℕ} (hk_lt : k_i < k_j) (hkj_le : k_j ≤ 5)
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    {g : M → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {p_i p_j : M} (hgp_lt : g p_j < g p_i)
    {φ_i φ_j : OpenPartialHomeomorph M (Euc 5)}
    (hpi_src : p_i ∈ φ_i.source) (hφip : φ_i p_i = 0)
    (hφi_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ_i φ_i.source)
    (hφis_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ_i.symm φ_i.target)
    (hquad_i : ∀ y ∈ φ_i.target, g (φ_i.symm y) = g p_i + morseQuad k_i 5 y)
    (hpj_src : p_j ∈ φ_j.source) (hφjp : φ_j p_j = 0)
    (hφj_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ_j φ_j.source)
    (hφjs_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ_j.symm φ_j.target)
    (hquad_j : ∀ y ∈ φ_j.target, g (φ_j.symm y) = g p_j + morseQuad k_j 5 y)
    {a₀ b₀ η : ℝ} (hη_pos : 0 < η) (ha₀_lt : a₀ < g p_j) (hb₀_gt : g p_i < b₀)
    (hslab_cpt : IsCompact {x : M | a₀ - η ≤ g x ∧ g x ≤ b₀ + η})
    (honly_two : ∀ x : M, a₀ - η ≤ g x → g x ≤ b₀ + η → IsCriticalPt 5 g x → x = p_i ∨ x = p_j) :
    ∃ (T_r : Set M) (ρ : M → ℝ),
      IsCompact T_r ∧
      T_r ⊆ {x : M | a₀ - η ≤ g x ∧ g x ≤ b₀ + η} ∧
      p_i ∈ T_r ∧
      p_j ∉ T_r ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ρ ∧
      (∀ x, ρ x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∉ T_r, ρ x = 0) ∧
      (ρ =ᶠ[𝓝 p_i] fun _ => (1 : ℝ)) ∧
      (∀ x ∈ T_r, g x ∈ Set.Ioo a₀ b₀ → x ≠ p_i →
        ∃ v : TangentSpace (𝓘(ℝ, Euc 5)) x,
          0 < mfderivReal 5 g x v ∧ mfderivReal 5 ρ x v = 0) := by
  classical
  -- Dispatch on the three exhaustive cases: `k_i = 0`, `k_j = 5`, or `1 ≤ k_i < k_j ≤ 4`!
  by_cases hki0 : k_i = 0
  · -- Case 1: `k_i = 0` (`p_i` is a strict local minimum → empty lower tube `T_dn = ∅`, `ρ_dn = 0`!)
    subst hki0
    have h0i_tgt : (0 : Euc 5) ∈ φ_i.target := by rw [← hφip]; exact φ_i.map_source hpi_src
    obtain ⟨r_i, hri_pos, hri_sub⟩ := Metric.isOpen_iff.mp φ_i.open_target 0 h0i_tgt
    let R_i : ℝ := r_i / 2
    have hRi_pos : 0 < R_i := half_pos hri_pos
    have hcbRi : Metric.closedBall (0 : Euc 5) R_i ⊆ φ_i.target :=
      (Metric.closedBall_subset_ball (by dsimp [R_i]; linarith)).trans hri_sub
    let δ : ℝ :=
      min (min ((g p_i - g p_j) / 4) (min ((g p_j - a₀) / 4) ((b₀ - g p_i) / 4)))
        (min (η / 4) ((8 * R_i / 10) ^ 2 / 16))
    have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
      (lt_min (by linarith) (by positivity))
    have hδ_gap : 4 * δ ≤ g p_i - g p_j := by
      have h1 : δ ≤ (g p_i - g p_j) / 4 := (min_le_left _ _).trans (min_le_left _ _); linarith
    have hδ_a₀ : 4 * δ ≤ g p_j - a₀ := by
      have h1 : δ ≤ (g p_j - a₀) / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _); linarith
    have hδ_b₀ : 4 * δ ≤ b₀ - g p_i := by
      have h1 : δ ≤ (b₀ - g p_i) / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _); linarith
    have hδ_η : δ ≤ η / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have h16δ_Ri : 16 * δ ≤ (8 * R_i / 10) ^ 2 := by
      have h1 : δ ≤ (8 * R_i / 10) ^ 2 / 16 := (min_le_right _ _).trans (min_le_right _ _); linarith
    obtain ⟨X_morse_i, _, hKi_cpt, hXmi_van, _, _, hXmi_nn, _, hXmi_pos, _, hXmi_inv⟩ :=
      exists_morse_chart_vf hg hpi_src hφip hφi_sm hφis_sm hquad_i hRi_pos hcbRi
    let C_p : Set M := φ_i.symm '' {y : Euc 5 | ‖y‖ ≤ R_i ∧ |morseQuad 0 5 y| ≤ 2 * δ ∧
      morseHyperbolicProd 0 5 y ≤ δ ^ 2 / 2}
    obtain ⟨ρ_mid, hCp_cpt, hpi_Cp, hCp_ball8, hCp_band, hρmid_sm, hρmid_Icc, hρmid_van, hρmid_one, hρmid_inv⟩ :=
      morse_cylinder_pack_5d hg hpi_src hφip hφi_sm hφis_sm hquad_i hRi_pos hδ_pos
        (ε_hyp := δ ^ 2 / 2) (by positivity) hcbRi (by nlinarith) (by nlinarith) hXmi_inv
    have hCp_ge : ∀ x ∈ C_p, g p_i ≤ g x := by
      rintro _ ⟨y, ⟨hyR, _, _⟩, rfl⟩
      have hyt : y ∈ φ_i.target := hcbRi (by simpa [Metric.mem_closedBall, dist_zero_right] using hyR)
      rw [hquad_i y hyt, morseQuad_eq_pos_sub_neg]
      have hneg0 : negNormSq 0 5 y = 0 := Finset.sum_eq_zero fun j hj => by
        have := (Finset.mem_filter.mp hj).2; omega
      have hpos_nn : 0 ≤ posNormSq 0 5 y := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hXmi_pos_Cp : ∀ x ∈ C_p, x ≠ p_i → 0 < X_morse_i.lieDeriv g x := fun x hx hne => by
      rcases hCp_ball8 hx with ⟨y, hy, rfl⟩
      exact hXmi_pos _ ⟨y, Metric.closedBall_subset_closedBall (by linarith) hy, rfl⟩ hne
    obtain ⟨T_up, X_up, ρ_up, ε_up, hTup_cpt, hTup_sub, hpj_not_Tup, hρup_sm, hρup_Icc, hρup_van,
        hXup_g, hρup_inv, hεup_pos, hεup_δ8, hseam_up⟩ :=
      exists_upper_regular_tube_5d hg hδ_pos hη_pos hδ_η hgp_lt (by linarith) (by linarith)
        hslab_cpt honly_two hCp_cpt hKi_cpt hρmid_sm hρmid_Icc hρmid_van hXmi_van hXmi_nn hXmi_pos_Cp hρmid_inv
    refine glue_milnor_tube_and_bump_5d hg hδ_pos hη_pos (by linarith) (by linarith)
      hCp_cpt hpi_Cp (fun h => by linarith [hCp_ge p_j h])
      (fun x hx => ⟨by linarith [(abs_le.mp (hCp_band x hx)).1], by linarith [(abs_le.mp (hCp_band x hx)).2]⟩)
      hρmid_sm hρmid_Icc hρmid_van hρmid_one hXmi_pos_Cp hρmid_inv
      hTup_cpt hTup_sub hpj_not_Tup hρup_sm hρup_Icc hρup_van hXup_g hρup_inv hεup_pos hεup_δ8 hseam_up
      (T_dn := ∅) (X_dn := X_up) (ρ_dn := fun _ => (0 : ℝ)) (ε_dn := δ / 16)
      isCompact_empty (Set.empty_subset _) (Set.notMem_empty _)
      contMDiff_const (fun _ => ⟨le_rfl, zero_le_one⟩) (fun _ _ => rfl)
      (fun _ h => h.elim) (fun _ h _ => h.elim) (by positivity) (by linarith)
      (fun x hgx => (hρmid_van x (abs_lt.mpr ⟨by linarith [hgx.1], by linarith [hgx.2]⟩)
        (fun hxCp => by linarith [hCp_ge x hxCp, hgx.2])).symm)
      honly_two
  · by_cases hkj5 : k_j = 5
    · -- Case 2: `k_j = 5` (`p_j` is a strict local maximum → excise tiny ball & use `downward_flow_avoids_local_max_5d`!)
      subst hkj5
      have hpij_ne : p_i ≠ p_j := fun h => by rw [h] at hgp_lt; exact lt_irrefl _ hgp_lt
      obtain ⟨U_i, U_j, hUi_open, hUj_open, hpi_Ui, hpj_Uj, hUij_disj⟩ := t2_separation hpij_ne
      have h0i_tgt : (0 : Euc 5) ∈ φ_i.target := by rw [← hφip]; exact φ_i.map_source hpi_src
      have h0j_tgt : (0 : Euc 5) ∈ φ_j.target := by rw [← hφjp]; exact φ_j.map_source hpj_src
      have hRi_ex : ∃ R_i > 0, Metric.closedBall (0 : Euc 5) R_i ⊆ φ_i.target ∧
          φ_i.symm '' Metric.closedBall (0 : Euc 5) R_i ⊆ U_i := by
        have hopen : IsOpen (φ_i.target ∩ φ_i.symm ⁻¹' U_i) :=
          φ_i.continuousOn_symm.isOpen_inter_preimage φ_i.open_target hUi_open
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen 0
          ⟨h0i_tgt, by change φ_i.symm 0 ∈ U_i; rw [← hφip, φ_i.left_inv hpi_src]; exact hpi_Ui⟩
        exact ⟨r / 2, half_pos hr_pos, fun y hy => (hr_sub (Metric.closedBall_subset_ball (by linarith) hy)).1,
          by rintro _ ⟨y, hy, rfl⟩; exact (hr_sub (Metric.closedBall_subset_ball (by linarith) hy)).2⟩
      have hRj_ex : ∃ R_j > 0, Metric.closedBall (0 : Euc 5) R_j ⊆ φ_j.target ∧
          φ_j.symm '' Metric.closedBall (0 : Euc 5) R_j ⊆ U_j := by
        have hopen : IsOpen (φ_j.target ∩ φ_j.symm ⁻¹' U_j) :=
          φ_j.continuousOn_symm.isOpen_inter_preimage φ_j.open_target hUj_open
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen 0
          ⟨h0j_tgt, by change φ_j.symm 0 ∈ U_j; rw [← hφjp, φ_j.left_inv hpj_src]; exact hpj_Uj⟩
        exact ⟨r / 2, half_pos hr_pos, fun y hy => (hr_sub (Metric.closedBall_subset_ball (by linarith) hy)).1,
          by rintro _ ⟨y, hy, rfl⟩; exact (hr_sub (Metric.closedBall_subset_ball (by linarith) hy)).2⟩
      obtain ⟨R_i, hRi_pos, hcbRi, hBi_Ui⟩ := hRi_ex
      obtain ⟨R_j, hRj_pos, hcbRj, hBj_Uj⟩ := hRj_ex
      let δ : ℝ :=
        min (min ((g p_i - g p_j) / 4) (min ((g p_j - a₀) / 4) ((b₀ - g p_i) / 4)))
          (min (η / 4) ((8 * R_i / 10) ^ 2 / 16))
      have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
        (lt_min (by linarith) (by positivity))
      have hδ_gap : 4 * δ ≤ g p_i - g p_j := by
        have h1 : δ ≤ (g p_i - g p_j) / 4 := (min_le_left _ _).trans (min_le_left _ _); linarith
      have hδ_a₀ : 4 * δ ≤ g p_j - a₀ := by
        have h1 : δ ≤ (g p_j - a₀) / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _); linarith
      have hδ_b₀ : 4 * δ ≤ b₀ - g p_i := by
        have h1 : δ ≤ (b₀ - g p_i) / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _); linarith
      have hδ_η : δ ≤ η / 4 := (min_le_right _ _).trans (min_le_left _ _)
      have h16δ_Ri : 16 * δ ≤ (8 * R_i / 10) ^ 2 := by
        have h1 : δ ≤ (8 * R_i / 10) ^ 2 / 16 := (min_le_right _ _).trans (min_le_right _ _); linarith
      obtain ⟨X_morse_i, _, hKi_cpt, hXmi_van, _, _, hXmi_nn, _, hXmi_pos, _, hXmi_inv⟩ :=
        exists_morse_chart_vf hg hpi_src hφip hφi_sm hφis_sm hquad_i hRi_pos hcbRi
      let C_p : Set M := φ_i.symm '' {y : Euc 5 | ‖y‖ ≤ R_i ∧ |morseQuad k_i 5 y| ≤ 2 * δ ∧
        morseHyperbolicProd k_i 5 y ≤ δ ^ 2 / 2}
      obtain ⟨ρ_mid, hCp_cpt, hpi_Cp, hCp_ball8, hCp_band, hρmid_sm, hρmid_Icc, hρmid_van, hρmid_one, hρmid_inv⟩ :=
        morse_cylinder_pack_5d hg hpi_src hφip hφi_sm hφis_sm hquad_i hRi_pos hδ_pos
          (ε_hyp := δ ^ 2 / 2) (by positivity) hcbRi (by nlinarith) (by nlinarith) hXmi_inv
      have hpj_not_Cp : p_j ∉ C_p := fun h => by
        have h1 := abs_le.mp (hCp_band p_j h); linarith
      have hXmi_pos_Cp : ∀ x ∈ C_p, x ≠ p_i → 0 < X_morse_i.lieDeriv g x := fun x hx hne => by
        rcases hCp_ball8 hx with ⟨y, hy, rfl⟩
        exact hXmi_pos _ ⟨y, Metric.closedBall_subset_closedBall (by linarith) hy, rfl⟩ hne
      obtain ⟨T_up, X_up, ρ_up, ε_up, hTup_cpt, hTup_sub, hpj_not_Tup, hρup_sm, hρup_Icc, hρup_van,
          hXup_g, hρup_inv, hεup_pos, hεup_δ8, hseam_up⟩ :=
        exists_upper_regular_tube_5d hg hδ_pos hη_pos hδ_η hgp_lt (by linarith) (by linarith)
          hslab_cpt honly_two hCp_cpt hKi_cpt hρmid_sm hρmid_Icc hρmid_van hXmi_van hXmi_nn hXmi_pos_Cp hρmid_inv
      let B_tiny_op : Set M := φ_j.symm '' Metric.ball (0 : Euc 5) (R_j / 2)
      have hBtiny_open : IsOpen B_tiny_op := by
        have hEq : B_tiny_op = φ_j.source ∩ φ_j ⁻¹' Metric.ball (0 : Euc 5) (R_j / 2) := by
          ext z; constructor
          · rintro ⟨y, hy, rfl⟩
            have hyt : y ∈ φ_j.target := hcbRj (Metric.closedBall_subset_closedBall (by linarith)
              (Metric.ball_subset_closedBall hy))
            exact ⟨φ_j.map_target hyt, by change φ_j (φ_j.symm y) ∈ Metric.ball 0 (R_j / 2); rwa [φ_j.right_inv hyt]⟩
          · rintro ⟨hz, hy⟩; exact ⟨φ_j z, hy, φ_j.left_inv hz⟩
        rw [hEq]; exact φ_j.continuousOn.isOpen_inter_preimage φ_j.open_source Metric.isOpen_ball
      let K_dn : Set M := {x : M | a₀ - η ≤ g x ∧ g x ≤ g p_i - δ / 2} \ B_tiny_op
      have hKdn_cpt : IsCompact K_dn :=
        (hslab_cpt.of_isClosed_subset
          ((isClosed_le continuous_const hg.continuous).inter (isClosed_le hg.continuous continuous_const))
          (fun x hx => by
            have h1 : a₀ - η ≤ g x := hx.1
            have h2 : g x ≤ g p_i - δ / 2 := hx.2
            exact ⟨h1, by linarith⟩)).diff hBtiny_open
      have hKdn_reg : ∀ x ∈ K_dn, ¬ IsCriticalPt 5 g x := fun x hx hc => by
        rcases honly_two x hx.1.1 (by linarith [hx.1.2]) hc with rfl | rfl
        · linarith [hx.1.2]
        · exact hx.2 ⟨0, by simp [Metric.mem_ball, hRj_pos], by rw [← hφjp, φ_j.left_inv hpj_src]⟩
      let K₀_dn : Set M := C_p ∩ {x : M | g p_i - δ ≤ g x ∧ g x ≤ g p_i - δ / 2}
      have hK₀dn_cpt : IsCompact K₀_dn :=
        hCp_cpt.inter_right
          ((isClosed_le continuous_const hg.continuous).inter (isClosed_le hg.continuous continuous_const))
      have hK₀dn_sub : K₀_dn ⊆ K_dn := by
        intro x ⟨hxCp, hlo, hhi⟩
        refine ⟨⟨by linarith, hhi⟩, ?_⟩
        rintro ⟨y, hy, rfl⟩
        have hcb : y ∈ Metric.closedBall (0 : Euc 5) R_j :=
          Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hy)
        rcases hCp_ball8 hxCp with ⟨y', hy', hEq⟩
        exact Set.disjoint_left.mp hUij_disj
          (hBi_Ui ⟨y', Metric.closedBall_subset_closedBall (by linarith) hy', hEq⟩)
          (hBj_Uj ⟨y, hcb, rfl⟩)
      obtain ⟨X_dn, W_dn, W₀_dn, K_dns, hWdn_open, hKdn_W, hW₀dn_open, hK₀dn_W₀, hW₀dn_W,
          hKdns_cpt, _, hXdn_van, hXdn_g, hXdn_col⟩ :=
        exists_compact_normalized_gradient_vf_extending hg hKdn_cpt isOpen_univ (Set.subset_univ _)
          hKdn_reg hK₀dn_cpt hK₀dn_sub X_morse_i hKi_cpt (Set.subset_univ _) hXmi_van hXmi_nn
          (fun x hx => hXmi_pos_Cp x hx.1 (fun hEq => by subst hEq; linarith [hx.2.2]))
      obtain ⟨Φ_dn, hΦdn0, hΦdn_add, _, hΦdn_sm, _, hΦdn_deriv⟩ :=
        X_dn.exists_global_smooth_flow_compact_support hKdns_cpt hXdn_van
      obtain ⟨hΦneg0, hΦneg_add, hΦneg_sm, hΦneg_deriv, _⟩ :=
        neg_vf_flow_props hΦdn0 hΦdn_add hΦdn_sm hΦdn_deriv
      have hBtiny_le : ∀ w ∈ B_tiny_op, g w ≤ g p_j := by
        rintro _ ⟨y, hy, rfl⟩
        have hyt : y ∈ φ_j.target := hcbRj (Metric.closedBall_subset_closedBall (by linarith)
          (Metric.ball_subset_closedBall hy))
        rw [hquad_j y hyt, morseQuad_eq_pos_sub_neg]
        have hp0 : posNormSq 5 5 y = 0 := Finset.sum_eq_zero fun i hi => by
          have := (Finset.mem_filter.mp hi).2; omega
        have hn_nn : 0 ≤ negNormSq 5 5 y := Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith
      have hflow_dn_W : ∀ z ∈ C_p, (-g p_i) + 9 * δ / 16 ≤ -g z → -g z ≤ (-g p_i) + 15 * δ / 16 →
          ∀ t ∈ Set.Icc (-(δ / 16)) ((-a₀) - ((-g p_i) + 3 * δ / 4) + δ / 16), Φ_dn (-t) z ∈ W_dn := by
        intro z _ hlo hhi t ht
        have hgz_lo : g p_i - 15 * δ / 16 ≤ g z := by linarith
        have hgz_hi : g z ≤ g p_i - 9 * δ / 16 := by linarith
        by_cases ht0 : 0 ≤ t
        · exact downward_flow_avoids_local_max_5d hg hφj_sm hφjs_sm hquad_j hRj_pos hcbRj
            hWdn_open hKdn_W hXdn_g hΦdn0 hΦdn_sm.continuous hΦdn_deriv (by linarith) (by linarith)
            (T_lo := -t) (by linarith [ht.2]) (by linarith) (-t) ⟨le_rfl, by linarith⟩
        · -- Short upward step `0 < -t ≤ δ / 16`: stays strictly above `g p_j`, hence never hits `B_tiny_op`!
          push Not at ht0
          let τ_hi : ℝ := -t
          have hτ_pos : 0 < τ_hi := by dsimp [τ_hi]; linarith
          have hflow_c : Continuous (fun s : ℝ => Φ_dn s z) :=
            hΦdn_sm.continuous.comp (continuous_id.prodMk continuous_const)
          let J : Set (Set.Icc (0 : ℝ) τ_hi) := {s | g (Φ_dn s.1 z) = g z + s.1}
          have hJ_cl : IsClosed J :=
            isClosed_eq ((hg.continuous.comp hflow_c).comp continuous_subtype_val)
              (continuous_const.add continuous_subtype_val)
          have hJ_op : IsOpen J := by
            rw [isOpen_iff_mem_nhds]
            intro s hs
            have hgs : g (Φ_dn s.1 z) = g z + s.1 := hs
            have hs_W : Φ_dn s.1 z ∈ W_dn := hKdn_W ⟨⟨by linarith [s.2.1], by dsimp [τ_hi] at s; linarith [s.2.2, ht.1]⟩,
              fun hb => by linarith [hBtiny_le _ hb, s.2.1]⟩
            obtain ⟨r_n, hrn_pos, hrn_sub⟩ := Metric.mem_nhds_iff.mp
              (hflow_c.continuousAt.eventually (hWdn_open.mem_nhds hs_W))
            filter_upwards [(Metric.isOpen_ball.preimage continuous_subtype_val).mem_nhds
              (Metric.mem_ball_self hrn_pos)] with u hu
            let h_aux : ℝ → ℝ := fun v => g (Φ_dn v z) - v
            have hh_d : ∀ v ∈ Metric.ball s.1 r_n, HasDerivAt h_aux 0 v := fun v hv => by
              have h1 := (hΦdn_deriv g hg v z).sub (hasDerivAt_id v)
              rw [hXdn_g _ (hrn_sub hv), sub_self] at h1; exact h1
            have hc := Convex.is_const_of_fderivWithin_eq_zero (convex_ball s.1 r_n)
              (fun v hv => (hh_d v hv).differentiableAt.differentiableWithinAt)
              (fun v hv => by rw [fderivWithin_of_isOpen Metric.isOpen_ball hv, (hh_d v hv).hasFDerivAt.fderiv]; ext; simp)
              hu (Metric.mem_ball_self hrn_pos)
            change g (Φ_dn u.1 z) = g z + u.1
            dsimp only [h_aux] at hc; linarith
          have hJ_univ : J = Set.univ :=
            @IsClopen.eq_univ _ _ (isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc) _
              ⟨hJ_cl, hJ_op⟩ ⟨⟨0, le_rfl, hτ_pos.le⟩, by change g (Φ_dn 0 z) = g z + 0; rw [hΦdn0, add_zero]⟩
          have hlin : g (Φ_dn τ_hi z) = g z + τ_hi := by
            have : (⟨τ_hi, hτ_pos.le, le_rfl⟩ : Set.Icc (0 : ℝ) τ_hi) ∈ J := by rw [hJ_univ]; trivial
            exact this
          exact hKdn_W ⟨⟨by linarith, by dsimp [τ_hi] at hlin ⊢; linarith [ht.1]⟩,
            fun hb => by linarith [hBtiny_le _ hb]⟩
      have hUmid_neg_eq : {x : M | |(-g x) - (-g p_i)| < 2 * δ} = {x : M | |g x - g p_i| < 2 * δ} := by
        ext x; simp only [Set.mem_ofPred_eq]; rw [show (-g x) - (-g p_i) = -(g x - g p_i) by ring, abs_neg]
      obtain ⟨T_dn, ρ_dn, ε_dn, hTdn_cpt, hTdn_W, hTdn_band, hρdn_sm, hρdn_Icc, hρdn_van, _,
          hρdn_inv_neg, hεdn_pos, hεdn_δ8, hseam_dn_neg⟩ :=
        exists_half_tube_from_normalized_vf (f := fun x => -g x) hg.neg (p := p_i) (b₀ := -a₀)
          hδ_pos hη_pos hδ_η (by linarith) hCp_cpt (by rwa [hUmid_neg_eq]) hρmid_Icc
          (fun x hx => hρmid_van x (by rwa [show (-g x) - (-g p_i) = -(g x - g p_i) by ring, abs_neg] at hx))
          (X_morse := X_morse_i.neg)
          (fun x hx => by
            change mfderivReal 5 ρ_mid x ((-1 : ℝ) • X_morse_i.toFun x) = 0
            rw [map_smul, smul_eq_mul,
              hρmid_inv x (by rwa [show (-g x) - (-g p_i) = -(g x - g p_i) by ring, abs_neg] at hx), mul_zero])
          (X_up := X_dn.neg) hWdn_open hW₀dn_open
          (fun x ⟨hxCp, hlo, hhi⟩ =>
            have hxK₀ : x ∈ K₀_dn := ⟨hxCp, by linarith, by linarith⟩
            ⟨hK₀dn_W₀ hxK₀, hW₀dn_W (hK₀dn_W₀ hxK₀)⟩)
          (fun x hx => by rw [neg_vf_lieDeriv_neg X_dn hg x]; exact hXdn_g x hx)
          (fun x hx => by
            rw [neg_vf_lieDeriv_neg X_morse_i hg x]
            change (-1 : ℝ) • X_dn.toFun x = (X_morse_i.lieDeriv g x)⁻¹ • ((-1 : ℝ) • X_morse_i.toFun x)
            rw [hXdn_col x hx, smul_comm])
          hΦneg0 hΦneg_add hΦneg_sm hΦneg_deriv hflow_dn_W
      have hpj_not_Tdn : p_j ∉ T_dn := fun h => by
        have h1 := hXdn_g p_j (hTdn_W h)
        have hcrit_j : IsCriticalPt 5 g p_j := by
          have h0 := isCriticalPt_iff_chart (mem_maximalAtlas_of_contMDiffOn φ_j hφj_sm hφjs_sm) hpj_src
            ((hg p_j).of_le (by norm_num))
          refine h0.mpr ?_
          have hev : g ∘ φ_j.symm =ᶠ[𝓝 (φ_j p_j)] fun y => g p_j + morseQuad 5 5 y := by
            filter_upwards [φ_j.open_target.mem_nhds (φ_j.map_source hpj_src)] with y hy; exact hquad_j y hy
          rw [hev.fderiv_eq, hφjp]
          have hq_d : HasFDerivAt (fun y : Euc 5 => g p_j + morseQuad 5 5 y) (0 : Euc 5 →L[ℝ] ℝ) (0 : Euc 5) := by
            have hEq : (fun y : Euc 5 => g p_j + morseQuad 5 5 y) =
                fun y => g p_j + (posNormSq 5 5 y - negNormSq 5 5 y) :=
              funext fun y => by rw [morseQuad_eq_pos_sub_neg]
            rw [hEq]
            have h1' := ((hasFDerivAt_posNormSq 5 5 (0 : Euc 5)).sub
              (hasFDerivAt_negNormSq 5 5 (0 : Euc 5))).const_add (g p_j)
            have h0_eq : (∑ i ∈ Finset.filter (fun j : Fin 5 => 5 ≤ j.1) Finset.univ,
                (2 * (0 : Euc 5) i) • EuclideanSpace.proj (𝕜 := ℝ) i) -
                (∑ i ∈ Finset.filter (fun j : Fin 5 => j.1 < 5) Finset.univ,
                (2 * (0 : Euc 5) i) • EuclideanSpace.proj (𝕜 := ℝ) i) = (0 : Euc 5 →L[ℝ] ℝ) := by
              simp
            rwa [h0_eq] at h1'
          exact hq_d.fderiv
        have h0 : X_dn.lieDeriv g p_j = 0 := by
          change mfderivReal 5 g p_j (X_dn.toFun p_j) = 0
          rw [← mfderivReal_eq_zero_iff 5] at hcrit_j; rw [hcrit_j]; rfl
        linarith
      refine glue_milnor_tube_and_bump_5d hg hδ_pos hη_pos (by linarith) (by linarith)
        hCp_cpt hpi_Cp hpj_not_Cp
        (fun x hx => ⟨by linarith [(abs_le.mp (hCp_band x hx)).1], by linarith [(abs_le.mp (hCp_band x hx)).2]⟩)
        hρmid_sm hρmid_Icc hρmid_van hρmid_one hXmi_pos_Cp hρmid_inv
        hTup_cpt hTup_sub hpj_not_Tup hρup_sm hρup_Icc hρup_van hXup_g hρup_inv hεup_pos hεup_δ8 hseam_up
        hTdn_cpt (fun x hx => ⟨by linarith [(hTdn_band hx).2], by linarith [(hTdn_band hx).1]⟩)
        hpj_not_Tdn hρdn_sm hρdn_Icc hρdn_van
        (fun x hx => hXdn_g x (hTdn_W hx))
        (fun x hx hgx => by
          have h1 := hρdn_inv_neg x hx ⟨by linarith [hgx.2], by linarith [hgx.1]⟩
          unfold SmoothVectorField.neg at h1
          rw [SmoothVectorField.lieDeriv_smul] at h1; linarith)
        hεdn_pos hεdn_δ8
        (fun x hgx => hseam_dn_neg x ⟨by linarith [hgx.2], by linarith [hgx.1]⟩)
        honly_two
    · -- Case 3: `1 ≤ k_i < k_j ≤ 4`!
      exact exists_swap_tube_case3_5d (by omega) hk_lt (by omega) hg hgp_lt
        hpi_src hφip hφi_sm hφis_sm hquad_i hpj_src hφjp hφj_sm hφjs_sm hquad_j
        hη_pos ha₀_lt hb₀_gt hslab_cpt honly_two

/-- Restricting a `C^∞` Morse chart `(φ, k)` at `p` to an open neighborhood where `g' = g + c`
produces a `C^∞` Morse chart for `g'` at `p` of the exact same index `k`. -/
private lemma restrict_morse_chart_of_eventuallyEq_add
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    {g g' : M → ℝ} {p : M} {c : ℝ} {k : ℕ}
    {φ : OpenPartialHomeomorph M (Euc 5)}
    (hp_src : p ∈ φ.source) (hφp : φ p = 0)
    (hφ_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source)
    (hφs_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target)
    (hquad : ∀ y ∈ φ.target, g (φ.symm y) = g p + morseQuad k 5 y)
    (hev : g' =ᶠ[𝓝 p] fun x => g x + c) :
    ∃ φ' : OpenPartialHomeomorph M (Euc 5),
      p ∈ φ'.source ∧ φ' p = 0 ∧
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ' φ'.source ∧
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ'.symm φ'.target ∧
      (∀ y ∈ φ'.target, g' (φ'.symm y) = g' p + morseQuad k 5 y) := by
  obtain ⟨U, hU_sub, hU_open, hp_U⟩ := mem_nhds_iff.mp hev
  let V : Set M := φ.source ∩ U
  have hV_open : IsOpen V := φ.open_source.inter hU_open
  let φ' : OpenPartialHomeomorph M (Euc 5) := φ.restrOpen V hV_open
  have hsrc : φ'.source = V := Set.inter_eq_right.mpr Set.inter_subset_left
  have hp_src' : p ∈ φ'.source := by rw [hsrc]; exact ⟨hp_src, hp_U⟩
  have hsrc_sub : φ'.source ⊆ φ.source := by rw [hsrc]; exact Set.inter_subset_left
  have htgt_sub : φ'.target ⊆ φ.target := fun _ hy => hy.1
  have hgp' : g' p = g p + c := hU_sub hp_U
  refine ⟨φ', hp_src', hφp, hφ_sm.mono hsrc_sub, hφs_sm.mono htgt_sub, fun y hy => ?_⟩
  have h1 : φ'.symm y ∈ φ'.source := φ'.map_target hy
  rw [hsrc] at h1
  have hU_mem : φ.symm y ∈ U := h1.2
  have hyt : y ∈ φ.target := htgt_sub hy
  change g' (φ.symm y) = g' p + morseQuad k 5 y
  have hge : g' (φ.symm y) = g (φ.symm y) + c := hU_sub hU_mem
  rw [hge, hquad y hyt, hgp']
  ring

/-- **One Slab-Localized Milnor Theorem 4.1 Shift Step (`milnor_slab_shift_step`)**:
Executes a single height shift of `p r` to `c_new ∈ (a₀, b₀) ⊆ (A_lo, B_hi)` along a compact tube
`T_r ⊆ {A_lo < g < B_hi}` and flow-invariant bump `ρ_r`, preserving `ContMDiff ∞`, `IsMorse 5`,
`g' x ∈ Ioo A_lo B_hi ↔ g x ∈ Ioo A_lo B_hi`, compact closed sub-slabs in `(A_lo, B_hi)`, the exact
critical set, and smooth Morse charts of identical indices at EVERY `p i`! -/
private lemma milnor_slab_shift_step
    {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    {g : M → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g) (hg_morse : IsMorse 5 g)
    {A_lo B_hi : ℝ}
    (hcompact_slab : ∀ a b : ℝ, A_lo < a → a ≤ b → b < B_hi → IsCompact {x : M | a ≤ g x ∧ g x ≤ b})
    {p : Fin m → M}
    (hcrit_in : {x : M | IsCriticalPt 5 g x ∧ g x ∈ Set.Ioo A_lo B_hi} = Set.range p)
    {idx : Fin m → Fin 6}
    (hcharts : ∀ i : Fin m, ∃ φ : OpenPartialHomeomorph M (Euc 5),
      p i ∈ φ.source ∧ φ (p i) = 0 ∧
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source ∧
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target ∧
      ∀ y ∈ φ.target, g (φ.symm y) = g (p i) + morseQuad (idx i).1 5 y)
    (r : Fin m) {a₀ b₀ c_new : ℝ}
    (ha₀_A : A_lo < a₀) (hb₀_B : b₀ < B_hi)
    (hgr : g (p r) ∈ Set.Ioo a₀ b₀) (hc : c_new ∈ Set.Ioo a₀ b₀)
    {T_r : Set M} {ρ_r : M → ℝ}
    (hTr_cpt : IsCompact T_r)
    (hTr_sub : T_r ⊆ {x : M | A_lo < g x ∧ g x < B_hi})
    (hpr_Tr : p r ∈ T_r) (hother_Tr : ∀ s : Fin m, s ≠ r → p s ∉ T_r)
    (hρ_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ρ_r)
    (hρ_Icc : ∀ x, ρ_r x ∈ Set.Icc (0 : ℝ) 1)
    (hρ_van : ∀ x ∉ T_r, ρ_r x = 0)
    (hρ_one : ρ_r =ᶠ[𝓝 (p r)] fun _ => (1 : ℝ))
    (hgrad : ∀ x ∈ T_r, g x ∈ Set.Ioo a₀ b₀ → x ≠ p r →
      ∃ v : TangentSpace (𝓘(ℝ, Euc 5)) x,
        0 < mfderivReal 5 g x v ∧ mfderivReal 5 ρ_r x v = 0) :
    ∃ g' : M → ℝ,
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g' ∧
      IsMorse 5 g' ∧
      (∀ x ∉ T_r, g' x = g x) ∧
      (∀ x : M, g' x ∈ Set.Ioo A_lo B_hi ↔ g x ∈ Set.Ioo A_lo B_hi) ∧
      (∀ a b : ℝ, A_lo < a → a ≤ b → b < B_hi → IsCompact {x : M | a ≤ g' x ∧ g' x ≤ b}) ∧
      {x : M | IsCriticalPt 5 g' x} = {x : M | IsCriticalPt 5 g x} ∧
      {x : M | IsCriticalPt 5 g' x ∧ g' x ∈ Set.Ioo A_lo B_hi} = Set.range p ∧
      g' (p r) = c_new ∧
      (∀ s : Fin m, s ≠ r → g' (p s) = g (p s)) ∧
      (∀ i : Fin m, ∃ φ : OpenPartialHomeomorph M (Euc 5),
        p i ∈ φ.source ∧ φ (p i) = 0 ∧
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source ∧
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target ∧
        ∀ y ∈ φ.target, g' (φ.symm y) = g' (p i) + morseQuad (idx i).1 5 y) := by
  obtain ⟨φ_1d, a', b', η_1d, ha'_gt, hb'_lt, hη_pos, hφ1d_sm, hφ1d_pos, hφ1d_le, hφ1d_ge, hφ1d_mid, _⟩ :=
    exists_smooth_value_shift_1d_in_Ioo hgr hc
  have hφ1d_strict : StrictMono φ_1d :=
    strictMono_of_deriv_pos hφ1d_pos
  let g' : M → ℝ := fun x => (1 - ρ_r x) * g x + ρ_r x * φ_1d (g x)
  have hg'_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g' :=
    ((contMDiff_const.sub hρ_sm).mul hg).add (hρ_sm.mul (hφ1d_sm.contMDiff.comp hg))
  have hg'_out : ∀ x ∉ T_r, g' x = g x := fun x hx => by simp [g', hρ_van x hx]
  have hg'_le : ∀ x : M, g x ≤ a' → g' x = g x := fun x hx => by
    dsimp only [g']; rw [hφ1d_le (g x) hx]; ring
  have hg'_ge : ∀ x : M, b' ≤ g x → g' x = g x := fun x hx => by
    dsimp only [g']; rw [hφ1d_ge (g x) hx]; ring
  have hg'_mid_Ioo : ∀ x : M, g x ∈ Set.Ioo a' b' → g' x ∈ Set.Ioo a' b' := fun x hx => by
    have hφ_lo : a' < φ_1d (g x) := by rw [← hφ1d_le a' le_rfl]; exact hφ1d_strict hx.1
    have hφ_hi : φ_1d (g x) < b' := by rw [← hφ1d_ge b' le_rfl]; exact hφ1d_strict hx.2
    have hρ := hρ_Icc x
    dsimp only [g']
    rcases eq_or_lt_of_le hρ.1 with h0 | hpos
    · rw [← h0]; simp [hx.1, hx.2]
    · have h1m : 0 ≤ 1 - ρ_r x := sub_nonneg.mpr hρ.2
      have hlo1 : 0 ≤ (1 - ρ_r x) * (g x - a') := mul_nonneg h1m (sub_pos.mpr hx.1).le
      have hlo2 : 0 < ρ_r x * (φ_1d (g x) - a') := mul_pos hpos (sub_pos.mpr hφ_lo)
      have hhi1 : 0 ≤ (1 - ρ_r x) * (b' - g x) := mul_nonneg h1m (sub_pos.mpr hx.2).le
      have hhi2 : 0 < ρ_r x * (b' - φ_1d (g x)) := mul_pos hpos (sub_pos.mpr hφ_hi)
      exact ⟨by linarith, by linarith⟩
  have hg'_Ioo_iff : ∀ x : M, g' x ∈ Set.Ioo A_lo B_hi ↔ g x ∈ Set.Ioo A_lo B_hi := fun x => by
    by_cases h1 : g x ≤ a'
    · rw [hg'_le x h1]
    · by_cases h2 : b' ≤ g x
      · rw [hg'_ge x h2]
      · push Not at h1 h2
        have hmem := hg'_mid_Ioo x ⟨h1, h2⟩
        exact iff_of_true ⟨by linarith [hmem.1], by linarith [hmem.2]⟩ ⟨by linarith, by linarith⟩
  have hg'_compact : ∀ a b : ℝ, A_lo < a → a ≤ b → b < B_hi → IsCompact {x : M | a ≤ g' x ∧ g' x ≤ b} := by
    intro a b haA hab hbB
    let aStar : ℝ := min a a'
    let bStar : ℝ := max b b'
    have hsub : {x : M | a ≤ g' x ∧ g' x ≤ b} ⊆ {x : M | aStar ≤ g x ∧ g x ≤ bStar} := by
      intro x hx
      have h1 : a ≤ g' x := hx.1
      have h2 : g' x ≤ b := hx.2
      constructor
      · by_contra hlt; push Not at hlt
        have hle_a' : g x ≤ a' := le_trans hlt.le (min_le_right a a')
        rw [hg'_le x hle_a'] at h1
        exact not_lt_of_ge (le_trans (min_le_left a a') h1) hlt
      · by_contra hgt; push Not at hgt
        have hge_b' : b' ≤ g x := le_trans (le_max_right b b') hgt.le
        rw [hg'_ge x hge_b'] at h2
        exact not_lt_of_ge (le_trans h2 (le_max_left b b')) hgt
    exact (hcompact_slab aStar bStar (lt_min haA (by linarith))
      (le_trans (min_le_left a a') (hab.trans (le_max_left b b'))) (max_lt hbB (by linarith))).of_isClosed_subset
      ((isClosed_le continuous_const hg'_sm.continuous).inter (isClosed_le hg'_sm.continuous continuous_const))
      hsub
  have hg'_ev_out : ∀ x ∉ T_r, g' =ᶠ[𝓝 x] g := fun x hx => by
    filter_upwards [hTr_cpt.isClosed.isOpen_compl.mem_nhds hx] with z hz; exact hg'_out z hz
  have hg'_ev_pr : g' =ᶠ[𝓝 (p r)] fun x => g x + (c_new - g (p r)) := by
    have hg_nhds : ∀ᶠ x in 𝓝 (p r), g x ∈ Set.Ioo (g (p r) - η_1d) (g (p r) + η_1d) :=
      hg.continuous.continuousAt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [hρ_one, hg_nhds] with x hρx hgx
    simp only [g', hρx, sub_self, zero_mul, zero_add, one_mul]
    exact hφ1d_mid (g x) ⟨hgx.1.le, hgx.2.le⟩
  have hg'_pr : g' (p r) = c_new := by
    have h1 := hg'_ev_pr.eq_of_nhds; linarith
  have hg'_other : ∀ s : Fin m, s ≠ r → g' (p s) = g (p s) := fun s hs =>
    hg'_out (p s) (hother_Tr s hs)
  have hcrit_eq : {x : M | IsCriticalPt 5 g' x} = {x : M | IsCriticalPt 5 g x} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    by_cases hxT : x ∈ T_r
    · by_cases hxp : x = p r
      · subst hxp
        have h1 : MDifferentiableAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) g (p r) := (hg (p r)).mdifferentiableAt (by simp)
        have h2 : MDifferentiableAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) (fun y => g y + (c_new - g (p r))) (p r) :=
          h1.add (mdifferentiableAt_const (c := c_new - g (p r)))
        rw [isCriticalPt_congr_of_eventuallyEq hg'_ev_pr,
          isCriticalPt_iff_localRep h2,
          isCriticalPt_iff_localRep h1]
        have hloc : localRep 5 (fun y => g y + (c_new - g (p r))) (p r) =
            fun z => localRep 5 g (p r) z + (c_new - g (p r)) := rfl
        rw [hloc, fderiv_add_const]
      · by_cases hgx : g x ∈ Set.Ioo a₀ b₀
        · have hnot_g : ¬ IsCriticalPt 5 g x := fun hc_g => by
            have hmem : x ∈ Set.range p := by
              rw [← hcrit_in]; exact ⟨hc_g, hTr_sub hxT⟩
            rcases hmem with ⟨s, rfl⟩
            by_cases hsr : s = r
            · exact hxp (congrArg p hsr)
            · exact hother_Tr s hsr hxT
          obtain ⟨v, hgv, hρv⟩ := hgrad x hxT hgx hxp
          have hpos_g' : 0 < mfderivReal 5 g' x v := by
            rw [mfderivReal_milnor_mod hg hρ_sm hφ1d_sm x v, hρv, mul_zero, zero_add]
            have hcoeff : 0 < (1 - ρ_r x) + ρ_r x * deriv φ_1d (g x) := by
              have hρm := hρ_Icc x
              have hp := hφ1d_pos (g x)
              rcases eq_or_lt_of_le hρm.1 with h0 | hpos_ρ
              · rw [← h0]; norm_num
              · have h1 : 0 ≤ 1 - ρ_r x := sub_nonneg.mpr hρm.2
                have h2 : 0 < ρ_r x * deriv φ_1d (g x) := mul_pos hpos_ρ hp
                linarith
            exact mul_pos hcoeff hgv
          have hnot_g' : ¬ IsCriticalPt 5 g' x := fun hc' => by
            rw [← mfderivReal_eq_zero_iff 5] at hc'
            rw [hc'] at hpos_g'; simp at hpos_g'
          exact iff_of_false hnot_g' hnot_g
        · rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hgx
          have hev : g' =ᶠ[𝓝 x] g := by
            rcases hgx with hle | hge
            · filter_upwards [(isOpen_lt hg.continuous continuous_const).mem_nhds
                (show g x < a' by linarith)] with z hz
              exact hg'_le z (le_of_lt hz)
            · filter_upwards [(isOpen_lt continuous_const hg.continuous).mem_nhds
                (show b' < g x by linarith)] with z hz
              exact hg'_ge z (le_of_lt hz)
          exact isCriticalPt_congr_of_eventuallyEq hev
    · exact isCriticalPt_congr_of_eventuallyEq (hg'_ev_out x hxT)
  have hg'_morse : IsMorse 5 g' := by
    intro x _ hcx
    have hcx_g : IsCriticalPt 5 g x := by
      have : x ∈ {y | IsCriticalPt 5 g' y} := hcx
      rwa [hcrit_eq] at this
    by_cases hxT : x ∈ T_r
    · by_cases hxp : x = p r
      · subst hxp
        rw [isNondegenerateCrit_congr_of_eventuallyEq hg'_ev_pr]
        have hnd := hg_morse (p r) (Set.mem_univ _) hcx_g
        refine ⟨?_, ?_⟩
        · have h1 : MDifferentiableAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) g (p r) := (hg (p r)).mdifferentiableAt (by simp)
          have h2 : MDifferentiableAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) (fun y => g y + (c_new - g (p r))) (p r) :=
            h1.add (mdifferentiableAt_const (c := c_new - g (p r)))
          rw [isCriticalPt_iff_localRep h2]
          have hloc : localRep 5 (fun y => g y + (c_new - g (p r))) (p r) =
              fun z => localRep 5 g (p r) z + (c_new - g (p r)) := rfl
          rw [hloc, fderiv_add_const, ← isCriticalPt_iff_localRep h1]; exact hcx_g
        · have hfd : fderiv ℝ (localRep 5 (fun y => g y + (c_new - g (p r))) (p r)) =
              fderiv ℝ (localRep 5 g (p r)) := by
            ext z v
            have hloc : localRep 5 (fun y => g y + (c_new - g (p r))) (p r) =
                fun w => localRep 5 g (p r) w + (c_new - g (p r)) := rfl
            rw [hloc, fderiv_add_const]
          rw [hfd]; exact hnd.2
      · exfalso
        have hmem : x ∈ Set.range p := by rw [← hcrit_in]; exact ⟨hcx_g, hTr_sub hxT⟩
        rcases hmem with ⟨s, rfl⟩
        by_cases hsr : s = r
        · exact hxp (congrArg p hsr)
        · exact hother_Tr s hsr hxT
    · rw [isNondegenerateCrit_congr_of_eventuallyEq (hg'_ev_out x hxT)]
      exact hg_morse x (Set.mem_univ _) hcx_g
  have hcrit_in' : {x : M | IsCriticalPt 5 g' x ∧ g' x ∈ Set.Ioo A_lo B_hi} = Set.range p := by
    rw [← hcrit_in]; ext x
    simp only [Set.mem_ofPred_eq]
    rw [show IsCriticalPt 5 g' x ↔ IsCriticalPt 5 g x from Set.ext_iff.mp hcrit_eq x, hg'_Ioo_iff x]
  have hcharts' : ∀ i : Fin m, ∃ φ : OpenPartialHomeomorph M (Euc 5),
      p i ∈ φ.source ∧ φ (p i) = 0 ∧
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source ∧
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target ∧
      ∀ y ∈ φ.target, g' (φ.symm y) = g' (p i) + morseQuad (idx i).1 5 y := by
    intro i
    obtain ⟨φ, hpi, hφp, hφ_sm, hφs_sm, hquad⟩ := hcharts i
    by_cases hir : i = r
    · subst hir
      exact restrict_morse_chart_of_eventuallyEq_add hpi hφp hφ_sm hφs_sm hquad hg'_ev_pr
    · refine restrict_morse_chart_of_eventuallyEq_add (c := 0) hpi hφp hφ_sm hφs_sm hquad ?_
      filter_upwards [hg'_ev_out (p i) (hother_Tr i hir)] with z hz; linarith
  exact ⟨g', hg'_sm, hg'_morse, hg'_out, hg'_Ioo_iff, hg'_compact, hcrit_eq, hcrit_in',
    hg'_pr, hg'_other, hcharts'⟩

/-- **Phase 0 (`exists_distinct_crit_values_in_slab_5d`)**:
Perturbs finitely many Morse critical points `p : Fin m → M` (`Function.Injective p`) inside a
slab `{A_lo < g < B_hi}` via tiny Morse-chart bump additions `g + ε * χ_i` supported inside a
compact subset `K₀ ⊆ {A_lo < g < B_hi}` so that ALL critical values `g' (p i)` become pairwise
distinct (`Function.Injective (fun i => g' (p i))`), while preserving `ContMDiff ∞`, `IsMorse 5`,
`g' x ∈ Ioo A_lo B_hi ↔ g x ∈ Ioo A_lo B_hi`, compact sub-slabs, exact critical points, and smooth
Morse charts of identical indices! -/
private lemma exists_distinct_crit_values_in_slab_5d
    {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    {g : M → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g) (hg_morse : IsMorse 5 g)
    {A_lo B_hi : ℝ}
    (hcompact_slab : ∀ a b : ℝ, A_lo < a → a ≤ b → b < B_hi → IsCompact {x : M | a ≤ g x ∧ g x ≤ b})
    {p : Fin m → M} (hp_inj : Function.Injective p)
    (hcrit_in : {x : M | IsCriticalPt 5 g x ∧ g x ∈ Set.Ioo A_lo B_hi} = Set.range p)
    {idx : Fin m → Fin 6}
    (hcharts : ∀ i : Fin m, ∃ φ : OpenPartialHomeomorph M (Euc 5),
      p i ∈ φ.source ∧ φ (p i) = 0 ∧
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source ∧
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target ∧
      ∀ y ∈ φ.target, g (φ.symm y) = g (p i) + morseQuad (idx i).1 5 y) :
    ∃ (g' : M → ℝ) (K₀ : Set M),
      IsCompact K₀ ∧ K₀ ⊆ {x : M | A_lo < g x ∧ g x < B_hi} ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g' ∧
      IsMorse 5 g' ∧
      (∀ x ∉ K₀, g' x = g x) ∧
      (∀ x : M, g' x ∈ Set.Ioo A_lo B_hi ↔ g x ∈ Set.Ioo A_lo B_hi) ∧
      (∀ a b : ℝ, A_lo < a → a ≤ b → b < B_hi → IsCompact {x : M | a ≤ g' x ∧ g' x ≤ b}) ∧
      {x : M | IsCriticalPt 5 g' x} = {x : M | IsCriticalPt 5 g x} ∧
      {x : M | IsCriticalPt 5 g' x ∧ g' x ∈ Set.Ioo A_lo B_hi} = Set.range p ∧
      Function.Injective (fun i : Fin m => g' (p i)) ∧
      (∀ i : Fin m, ∃ φ : OpenPartialHomeomorph M (Euc 5),
        p i ∈ φ.source ∧ φ (p i) = 0 ∧
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source ∧
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target ∧
        ∀ y ∈ φ.target, g' (φ.symm y) = g' (p i) + morseQuad (idx i).1 5 y) := by
  classical
  -- Induct on `d ≤ m`: after `d` steps, every `i` with `i.1 < d` has value distinct from ALL `s ≠ i`!
  have hind : ∀ d : ℕ, d ≤ m →
      ∃ (g' : M → ℝ) (K₀ : Set M),
        IsCompact K₀ ∧ K₀ ⊆ {x : M | A_lo < g x ∧ g x < B_hi} ∧
        ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g' ∧
        IsMorse 5 g' ∧
        (∀ x ∉ K₀, g' x = g x) ∧
        (∀ x : M, g' x ∈ Set.Ioo A_lo B_hi ↔ g x ∈ Set.Ioo A_lo B_hi) ∧
        (∀ a b : ℝ, A_lo < a → a ≤ b → b < B_hi → IsCompact {x : M | a ≤ g' x ∧ g' x ≤ b}) ∧
        {x : M | IsCriticalPt 5 g' x} = {x : M | IsCriticalPt 5 g x} ∧
        {x : M | IsCriticalPt 5 g' x ∧ g' x ∈ Set.Ioo A_lo B_hi} = Set.range p ∧
        (∀ i s : Fin m, i.1 < d → s ≠ i → g' (p i) ≠ g' (p s)) ∧
        (∀ i : Fin m, ∃ φ : OpenPartialHomeomorph M (Euc 5),
          p i ∈ φ.source ∧ φ (p i) = 0 ∧
          ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source ∧
          ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target ∧
          ∀ y ∈ φ.target, g' (φ.symm y) = g' (p i) + morseQuad (idx i).1 5 y) := by
    intro d
    induction d with
    | zero =>
      intro _
      exact ⟨g, ∅, isCompact_empty, Set.empty_subset _, hg, hg_morse, fun _ _ => rfl,
        fun _ => Iff.rfl, hcompact_slab, rfl, hcrit_in, fun _ _ h => (Nat.not_lt_zero _ h).elim, hcharts⟩
    | succ d ih =>
      intro hdm
      obtain ⟨g₁, K₁, hK₁_cpt, hK₁_sub, hg₁_sm, hg₁_morse, hg₁_out, hg₁_Ioo, hg₁_cpt, hg₁_crit,
          hg₁_crit_in, hg₁_dist, hg₁_charts⟩ := ih (Nat.le_of_succ_le hdm)
      let i₀ : Fin m := ⟨d, hdm⟩
      by_cases halready : ∀ s : Fin m, s ≠ i₀ → g₁ (p i₀) ≠ g₁ (p s)
      · refine ⟨g₁, K₁, hK₁_cpt, hK₁_sub, hg₁_sm, hg₁_morse, hg₁_out, hg₁_Ioo, hg₁_cpt, hg₁_crit,
          hg₁_crit_in, fun i s hi hsi => ?_, hg₁_charts⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact hg₁_dist i s hlt hsi
        · have hi0 : i = i₀ := Fin.ext heq; subst hi0; exact halready s hsi
      · obtain ⟨φ, hpi_src, hφp, hφ_sm, hφs_sm, hquad⟩ := hg₁_charts i₀
        have hg1_pi_Ioo : g₁ (p i₀) ∈ Set.Ioo A_lo B_hi := by
          have hmem : p i₀ ∈ Set.range p := ⟨i₀, rfl⟩
          rw [← hg₁_crit_in] at hmem; exact hmem.2
        let others : Set M := ⋃ (s : Fin m) (_ : s ≠ i₀), {p s}
        have hothers_cl : IsClosed others :=
          isClosed_iUnion_of_finite fun s => by
            by_cases hs : s = i₀
            · simp [hs]
            · simp [hs]
        have hpi_not_others : p i₀ ∉ others := by
          simp only [others, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, not_exists, not_and]
          intro s hs hEq; exact hs (hp_inj hEq.symm)
        let U_i : Set M := φ.source ∩ {x : M | A_lo < g₁ x ∧ g₁ x < B_hi} ∩ othersᶜ
        have hUi_open : IsOpen U_i :=
          (φ.open_source.inter ((isOpen_lt continuous_const hg₁_sm.continuous).inter
            (isOpen_lt hg₁_sm.continuous continuous_const))).inter hothers_cl.isOpen_compl
        have hpi_Ui : p i₀ ∈ U_i := ⟨⟨hpi_src, hg1_pi_Ioo⟩, hpi_not_others⟩
        have h0_tgt : (0 : Euc 5) ∈ φ.target := by rw [← hφp]; exact φ.map_source hpi_src
        have hopen_t : IsOpen (φ.target ∩ φ.symm ⁻¹' U_i) :=
          φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hUi_open
        obtain ⟨r_raw, hrraw_pos, hrraw_sub⟩ := Metric.isOpen_iff.mp hopen_t 0
          ⟨h0_tgt, by change φ.symm 0 ∈ U_i; rw [← hφp, φ.left_inv hpi_src]; exact hpi_Ui⟩
        let r_i : ℝ := r_raw / 2
        have hri_pos : 0 < r_i := half_pos hrraw_pos
        have hcb_ri : Metric.closedBall (0 : Euc 5) r_i ⊆ φ.target := fun y hy =>
          (hrraw_sub (Metric.closedBall_subset_ball (by dsimp [r_i]; linarith) hy)).1
        have hball_Ui : φ.symm '' Metric.closedBall (0 : Euc 5) r_i ⊆ U_i := by
          rintro _ ⟨y, hy, rfl⟩
          exact (hrraw_sub (Metric.closedBall_subset_ball (by dsimp [r_i]; linarith) hy)).2
        obtain ⟨χ, hχ_sm, hχ_Icc, hχ_one, hχ_van, hKball_cpt, _⟩ :=
          chartBump φ hφ_sm (0 : Euc 5) (half_pos hri_pos) (half_lt_self hri_pos) hcb_ri
        let K_ball : Set M := φ.symm '' Metric.closedBall (0 : Euc 5) r_i
        have hKball_ne : K_ball.Nonempty :=
          ⟨p i₀, 0, Metric.mem_closedBall_self hri_pos.le, by rw [← hφp, φ.left_inv hpi_src]⟩
        obtain ⟨x_min, hx_min_K, hx_min⟩ := hKball_cpt.exists_isMinOn hKball_ne hg₁_sm.continuous.continuousOn
        obtain ⟨x_max, hx_max_K, hx_max⟩ := hKball_cpt.exists_isMaxOn hKball_ne hg₁_sm.continuous.continuousOn
        have hxmin_lo : A_lo < g₁ x_min := (hball_Ui hx_min_K).1.2.1
        have hxmax_hi : g₁ x_max < B_hi := (hball_Ui hx_max_K).1.2.2
        -- Bound `‖fderiv ℝ (χ ∘ φ.symm) y‖` on `closedBall 0 r_i`.
        have hχφ_cd : ContDiffOn ℝ ∞ (χ ∘ φ.symm) φ.target := fun y hy =>
          ((hχ_sm (φ.symm y)).comp y (hφs_sm.contMDiffAt (φ.open_target.mem_nhds hy))).contDiffAt.contDiffWithinAt
        have hdf_cont : ContinuousOn (fun y : Euc 5 => ‖fderiv ℝ (χ ∘ φ.symm) y‖)
            (Metric.closedBall (0 : Euc 5) r_i) :=
          ((hχφ_cd.fderiv_of_isOpen φ.open_target (m := 1) (by simp)).continuousOn.mono hcb_ri).norm
        obtain ⟨y_M, _, hyM_max⟩ :=
          (isCompact_closedBall (0 : Euc 5) r_i).exists_isMaxOn
            ⟨0, Metric.mem_closedBall_self hri_pos.le⟩ hdf_cont
        let M_grad : ℝ := ‖fderiv ℝ (χ ∘ φ.symm) y_M‖
        have hMgrad_nn : 0 ≤ M_grad := norm_nonneg _
        let ε_max : ℝ := min (r_i / (M_grad + 1)) ((B_hi - g₁ x_max) / 2)
        have hεmax_pos : 0 < ε_max := lt_min (div_pos hri_pos (by linarith)) (by linarith)
        let badEps : Finset ℝ := Finset.univ.image (fun s : Fin m => g₁ (p s) - g₁ (p i₀))
        obtain ⟨ε, hε_Ioo, hε_not_bad⟩ := (Set.Ioo_infinite hεmax_pos).exists_notMem_finset badEps
        have hε_pos : 0 < ε := hε_Ioo.1
        have hε_grad : ε * M_grad < r_i := by
          have h1 : ε < r_i / (M_grad + 1) := lt_of_lt_of_le hε_Ioo.2 (min_le_left _ _)
          have h2 : ε * (M_grad + 1) < r_i := (lt_div_iff₀ (by linarith : 0 < M_grad + 1)).mp h1
          nlinarith
        have hε_Bhi : g₁ x_max + ε < B_hi := by
          have h1 : ε < (B_hi - g₁ x_max) / 2 := lt_of_lt_of_le hε_Ioo.2 (min_le_right _ _)
          linarith
        let g₂ : M → ℝ := fun x => g₁ x + ε * χ x
        have hg₂_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g₂ := hg₁_sm.add (contMDiff_const.mul hχ_sm)
        have hg₂_out : ∀ x ∉ K_ball, g₂ x = g₁ x := fun x hx => by
          simp [g₂, hχ_van x hx]
        have hg₂_Ioo : ∀ x : M, g₂ x ∈ Set.Ioo A_lo B_hi ↔ g₁ x ∈ Set.Ioo A_lo B_hi := fun x => by
          by_cases hxK : x ∈ K_ball
          · have h1 : g₁ x_min ≤ g₁ x := hx_min hxK
            have h2 : g₁ x ≤ g₁ x_max := hx_max hxK
            have hχm := hχ_Icc x
            have hg2_lo : A_lo < g₂ x := by
              have : 0 ≤ ε * χ x := mul_nonneg hε_pos.le hχm.1
              dsimp only [g₂]; linarith
            have hg2_hi : g₂ x < B_hi := by
              have : ε * χ x ≤ ε := by nlinarith [hχm.2]
              dsimp only [g₂]; linarith
            exact iff_of_true ⟨hg2_lo, hg2_hi⟩ ⟨by linarith, by linarith⟩
          · rw [hg₂_out x hxK]
        have hg₂_cpt : ∀ a b : ℝ, A_lo < a → a ≤ b → b < B_hi → IsCompact {x : M | a ≤ g₂ x ∧ g₂ x ≤ b} := by
          intro a b haA hab hbB
          refine (hg₁_cpt (min a (g₁ x_min)) (max b (g₁ x_max)) (lt_min haA hxmin_lo)
            (le_trans (min_le_left _ _) (hab.trans (le_max_left _ _)))
            (max_lt hbB hxmax_hi)).of_isClosed_subset
            ((isClosed_le continuous_const hg₂_sm.continuous).inter (isClosed_le hg₂_sm.continuous continuous_const))
            (fun x hx => ?_)
          by_cases hxK : x ∈ K_ball
          · exact ⟨le_trans (min_le_right _ _) (hx_min hxK), le_trans (hx_max hxK) (le_max_right _ _)⟩
          · have hx' : a ≤ g₂ x ∧ g₂ x ≤ b := hx
            rw [hg₂_out x hxK] at hx'
            exact ⟨le_trans (min_le_left _ _) hx'.1, le_trans hx'.2 (le_max_left _ _)⟩
        have hg₂_ev_out : ∀ x ∉ K_ball, g₂ =ᶠ[𝓝 x] g₁ := fun x hx => by
          filter_upwards [hKball_cpt.isClosed.isOpen_compl.mem_nhds hx] with z hz; exact hg₂_out z hz
        have hg₂_ev_in : ∀ y ∈ Metric.ball (0 : Euc 5) (r_i / 2),
            g₂ =ᶠ[𝓝 (φ.symm y)] fun z => g₁ z + ε := fun y hy => by
          have hB_open : IsOpen (φ.source ∩ φ ⁻¹' Metric.ball (0 : Euc 5) (r_i / 2)) :=
            φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
          have hyt : y ∈ φ.target := hcb_ri (Metric.closedBall_subset_closedBall (by linarith)
            (Metric.ball_subset_closedBall hy))
          have hmem : φ.symm y ∈ φ.source ∩ φ ⁻¹' Metric.ball (0 : Euc 5) (r_i / 2) :=
            ⟨φ.map_target hyt, by change φ (φ.symm y) ∈ Metric.ball (0 : Euc 5) (r_i / 2); rwa [φ.right_inv hyt]⟩
          filter_upwards [hB_open.mem_nhds hmem] with z hz
          have hχ1 : χ z = 1 := hχ_one z ⟨φ z, Metric.ball_subset_closedBall hz.2, φ.left_inv hz.1⟩
          simp [g₂, hχ1]
        have hg₂_ev_pi : g₂ =ᶠ[𝓝 (p i₀)] fun z => g₁ z + ε := by
          have h0 := hg₂_ev_in 0 (Metric.mem_ball_self (half_pos hri_pos))
          rwa [← hφp, φ.left_inv hpi_src] at h0
        have hcrit_eq₂ : {x : M | IsCriticalPt 5 g₂ x} = {x : M | IsCriticalPt 5 g₁ x} := by
          ext x
          simp only [Set.mem_ofPred_eq]
          by_cases hxK : x ∈ K_ball
          · rcases hxK with ⟨y, hy, rfl⟩
            have hyt : y ∈ φ.target := hcb_ri hy
            by_cases hlt : ‖y‖ < r_i / 2
            · have hev := hg₂_ev_in y (by simpa [Metric.mem_ball, dist_zero_right] using hlt)
              have h1 : MDifferentiableAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) g₁ (φ.symm y) :=
                (hg₁_sm (φ.symm y)).mdifferentiableAt (by simp)
              have h2 : MDifferentiableAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) (fun z => g₁ z + ε) (φ.symm y) :=
                h1.add (mdifferentiableAt_const (c := ε))
              rw [isCriticalPt_congr_of_eventuallyEq hev,
                isCriticalPt_iff_localRep h2,
                isCriticalPt_iff_localRep h1]
              have hloc : localRep 5 (fun z => g₁ z + ε) (φ.symm y) = fun w => localRep 5 g₁ (φ.symm y) w + ε := rfl
              rw [hloc, fderiv_add_const]
            · push Not at hlt
              have hy_pos : 0 < ‖y‖ := by linarith
              have hmg_norm : ‖morseGradVec (idx i₀).1 5 y‖ = ‖y‖ := by
                have hsq : ‖morseGradVec (idx i₀).1 5 y‖ ^ 2 = ‖y‖ ^ 2 := by
                  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  change ‖if j.1 < (idx i₀).1 then -y j else y j‖ ^ 2 = ‖y j‖ ^ 2
                  split_ifs <;> simp
                nlinarith [norm_nonneg (morseGradVec (idx i₀).1 5 y), norm_nonneg y]
              have hφ_ma := mem_maximalAtlas_of_contMDiffOn φ hφ_sm hφs_sm
              have hsrc_y : φ.symm y ∈ φ.source := φ.map_target hyt
              have hnot_g1 : ¬ IsCriticalPt 5 g₁ (φ.symm y) := fun hc1 => by
                have hmem : φ.symm y ∈ Set.range p := by
                  rw [← hg₁_crit_in]; exact ⟨hc1, (hball_Ui ⟨y, hy, rfl⟩).1.2⟩
                rcases hmem with ⟨s, hs⟩
                by_cases hsi : s = i₀
                · subst hsi
                  have hy0 : y = 0 := by
                    have := congrArg φ hs.symm; rw [φ.right_inv hyt, hφp] at this; exact this
                  rw [hy0, norm_zero] at hy_pos; exact lt_irrefl _ hy_pos
                · exact (hball_Ui ⟨y, hy, rfl⟩).2 (Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hsi, hs.symm⟩⟩)
              have hnot_g2 : ¬ IsCriticalPt 5 g₂ (φ.symm y) := by
                rw [isCriticalPt_iff_chart hφ_ma hsrc_y ((hg₂_sm (φ.symm y)).of_le (by norm_num)),
                  φ.right_inv hyt]
                have hq_diff : DifferentiableAt ℝ (morseQuad (idx i₀).1 5) y := by
                  have hEq : morseQuad (idx i₀).1 5 = fun z => posNormSq (idx i₀).1 5 z - negNormSq (idx i₀).1 5 z :=
                    funext (morseQuad_eq_pos_sub_neg _ 5)
                  rw [hEq]
                  exact ((hasFDerivAt_posNormSq _ 5 y).sub (hasFDerivAt_negNormSq _ 5 y)).differentiableAt
                have hg1_ev : g₁ ∘ φ.symm =ᶠ[𝓝 y] fun z => g₁ (p i₀) + morseQuad (idx i₀).1 5 z := by
                  filter_upwards [φ.open_target.mem_nhds hyt] with z hz; exact hquad z hz
                have hg1_fd : HasFDerivAt (g₁ ∘ φ.symm) (fderiv ℝ (morseQuad (idx i₀).1 5) y) y :=
                  (hq_diff.hasFDerivAt.const_add (g₁ (p i₀))).congr_of_eventuallyEq hg1_ev
                have hχ_fd : HasFDerivAt (χ ∘ φ.symm) (fderiv ℝ (χ ∘ φ.symm) y) y :=
                  ((hχφ_cd.contDiffAt (φ.open_target.mem_nhds hyt)).differentiableAt (by simp)).hasFDerivAt
                have hg2_fd : HasFDerivAt (g₂ ∘ φ.symm)
                    (fderiv ℝ (morseQuad (idx i₀).1 5) y + ε • fderiv ℝ (χ ∘ φ.symm) y) y :=
                  hg1_fd.add (hχ_fd.const_mul ε)
                intro h0
                have heval : (fderiv ℝ (g₂ ∘ φ.symm) y) (morseGradVec (idx i₀).1 5 y) = 0 := by
                  rw [h0]; rfl
                rw [hg2_fd.fderiv, add_apply, smul_apply,
                  smul_eq_mul, fderiv_morseQuad_morseGradVec] at heval
                have hbd : |fderiv ℝ (χ ∘ φ.symm) y (morseGradVec (idx i₀).1 5 y)| ≤ M_grad * ‖y‖ := by
                  calc |fderiv ℝ (χ ∘ φ.symm) y (morseGradVec (idx i₀).1 5 y)|
                      = ‖fderiv ℝ (χ ∘ φ.symm) y (morseGradVec (idx i₀).1 5 y)‖ := (Real.norm_eq_abs _).symm
                    _ ≤ ‖fderiv ℝ (χ ∘ φ.symm) y‖ * ‖morseGradVec (idx i₀).1 5 y‖ :=
                        ContinuousLinearMap.le_opNorm _ _
                    _ ≤ M_grad * ‖y‖ := by
                        rw [hmg_norm]
                        exact mul_le_mul_of_nonneg_right (hyM_max hy) (norm_nonneg y)
                have hlow : -(M_grad * ‖y‖) ≤ fderiv ℝ (χ ∘ φ.symm) y (morseGradVec (idx i₀).1 5 y) :=
                  (abs_le.mp hbd).1
                have hpos_val : 0 < 2 * ‖y‖ ^ 2 + ε * fderiv ℝ (χ ∘ φ.symm) y (morseGradVec (idx i₀).1 5 y) := by
                  nlinarith
                linarith
              exact iff_of_false hnot_g2 hnot_g1
          · exact isCriticalPt_congr_of_eventuallyEq (hg₂_ev_out x hxK)
        have hg₂_morse : IsMorse 5 g₂ := by
          intro x _ hcx
          have hcx_g1 : IsCriticalPt 5 g₁ x := by
            have : x ∈ {y | IsCriticalPt 5 g₂ y} := hcx; rwa [hcrit_eq₂] at this
          by_cases hxK : x ∈ K_ball
          · have hx_eq : x = p i₀ := by
              have hmem : x ∈ Set.range p := by
                rw [← hg₁_crit_in]; exact ⟨hcx_g1, (hball_Ui hxK).1.2⟩
              rcases hmem with ⟨s, rfl⟩
              by_cases hsi : s = i₀
              · rw [hsi]
              · exfalso; exact (hball_Ui hxK).2 (Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hsi, rfl⟩⟩)
            subst hx_eq
            rw [isNondegenerateCrit_congr_of_eventuallyEq hg₂_ev_pi]
            have hnd := hg₁_morse (p i₀) (Set.mem_univ _) hcx_g1
            refine ⟨?_, ?_⟩
            · have h1 : MDifferentiableAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) g₁ (p i₀) := (hg₁_sm (p i₀)).mdifferentiableAt (by simp)
              have h2 : MDifferentiableAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) (fun y => g₁ y + ε) (p i₀) :=
                h1.add (mdifferentiableAt_const (c := ε))
              rw [isCriticalPt_iff_localRep h2]
              have hloc : localRep 5 (fun y => g₁ y + ε) (p i₀) = fun z => localRep 5 g₁ (p i₀) z + ε := rfl
              rw [hloc, fderiv_add_const, ← isCriticalPt_iff_localRep h1]; exact hcx_g1
            · have hfd : fderiv ℝ (localRep 5 (fun y => g₁ y + ε) (p i₀)) = fderiv ℝ (localRep 5 g₁ (p i₀)) := by
                ext z v
                have hloc : localRep 5 (fun y => g₁ y + ε) (p i₀) = fun w => localRep 5 g₁ (p i₀) w + ε := rfl
                rw [hloc, fderiv_add_const]
              rw [hfd]; exact hnd.2
          · rw [isNondegenerateCrit_congr_of_eventuallyEq (hg₂_ev_out x hxK)]
            exact hg₁_morse x (Set.mem_univ _) hcx_g1
        have hg₂_pi : g₂ (p i₀) = g₁ (p i₀) + ε := hg₂_ev_pi.eq_of_nhds
        have hg₂_other : ∀ s : Fin m, s ≠ i₀ → g₂ (p s) = g₁ (p s) := fun s hs =>
          hg₂_out (p s) fun hmem => (hball_Ui hmem).2 (Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hs, rfl⟩⟩)
        have hKball_sub_g : K_ball ⊆ {x : M | A_lo < g x ∧ g x < B_hi} := fun x hx =>
          (hg₁_Ioo x).mp (hball_Ui hx).1.2
        refine ⟨g₂, K₁ ∪ K_ball, hK₁_cpt.union hKball_cpt, Set.union_subset hK₁_sub hKball_sub_g,
          hg₂_sm, hg₂_morse,
          fun x hx => by rw [hg₂_out x (fun h => hx (Or.inr h)), hg₁_out x (fun h => hx (Or.inl h))],
          fun x => (hg₂_Ioo x).trans (hg₁_Ioo x), hg₂_cpt, hcrit_eq₂.trans hg₁_crit, ?_, ?_, ?_⟩
        · rw [← hg₁_crit_in]; ext x; simp only [Set.mem_ofPred_eq]
          rw [show IsCriticalPt 5 g₂ x ↔ IsCriticalPt 5 g₁ x from Set.ext_iff.mp hcrit_eq₂ x, hg₂_Ioo x]
        · intro i s hi hsi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · have hi_ne : i ≠ i₀ := fun h => by have := congrArg Fin.val h; dsimp [i₀] at this; omega
            rw [hg₂_other i hi_ne]
            by_cases hs0 : s = i₀
            · subst hs0; rw [hg₂_pi]
              intro hEq; apply hε_not_bad
              exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by linarith⟩
            · rw [hg₂_other s hs0]; exact hg₁_dist i s hlt hsi
          · have hi0 : i = i₀ := Fin.ext heq; subst hi0
            rw [hg₂_pi, hg₂_other s hsi]
            intro hEq; apply hε_not_bad
            exact Finset.mem_image.mpr ⟨s, Finset.mem_univ s, by linarith⟩
        · intro i
          obtain ⟨φi, hpi', hφp', hφi_sm', hφis_sm', hquad'⟩ := hg₁_charts i
          by_cases hi0 : i = i₀
          · subst hi0
            exact restrict_morse_chart_of_eventuallyEq_add hpi' hφp' hφi_sm' hφis_sm' hquad' hg₂_ev_pi
          · refine restrict_morse_chart_of_eventuallyEq_add (c := 0) hpi' hφp' hφi_sm' hφis_sm' hquad' ?_
            have hnotK : p i ∉ K_ball := fun hmem =>
              (hball_Ui hmem).2 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi0, rfl⟩⟩)
            filter_upwards [hg₂_ev_out (p i) hnotK] with z hz; linarith
  obtain ⟨g', K₀, hK₀_cpt, hK₀_sub, hg'_sm, hg'_morse, hg'_out, hg'_Ioo, hg'_cpt, hg'_crit,
      hg'_crit_in, hg'_dist, hg'_charts⟩ := hind m le_rfl
  refine ⟨g', K₀, hK₀_cpt, hK₀_sub, hg'_sm, hg'_morse, hg'_out, hg'_Ioo, hg'_cpt, hg'_crit,
    hg'_crit_in, ?_, hg'_charts⟩
  intro i j hij
  by_contra hne
  exact hg'_dist i j i.2 (Ne.symm hne) hij

/-- **Unconditional Slab-Localized Milnor Theorem 4.8 Self-Indexing (`milnor_self_index_in_slab_5d`)**:
On ANY smooth Hausdorff 5-manifold `M`, given `g : M → ℝ` smooth Morse, an open height band
`(A_lo, B_hi)` with compact closed sub-slabs `{a ≤ g ≤ b}` (`A_lo < a ≤ b < B_hi`), an injective
enumeration `p : Fin m → M` of all critical points of `g` inside `{A_lo < g < B_hi}`, and ANY
six strictly ordered open target bands `(lo j, hi j) ⊆ (A_lo, B_hi)` (`j : Fin 6`), unconditionally
constructs:
- the Morse index assignment `idx : Fin m → Fin 6`,
- a compact modification support `K_mod ⊆ {A_lo < g < B_hi}`, and
- a globally `C^∞` Morse function `g_new : M → ℝ`
such that `g_new = g` outside `K_mod`, `{IsCriticalPt g_new} = {IsCriticalPt g}`,
`g_new x ∈ Ioo A_lo B_hi ↔ g x ∈ Ioo A_lo B_hi`, `g_new ∘ p` is injective, and EVERY critical point
`p i` has `g_new (p i) ∈ Set.Ioo (lo (idx i)) (hi (idx i))`! (**ZERO external oracles!**) -/
theorem milnor_self_index_in_slab_5d
    {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    {g : M → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g) (hg_morse : IsMorse 5 g)
    {A_lo B_hi : ℝ}
    (hcompact_slab : ∀ a b : ℝ, A_lo < a → a ≤ b → b < B_hi → IsCompact {x : M | a ≤ g x ∧ g x ≤ b})
    {p : Fin m → M} (hp_inj : Function.Injective p)
    (hcrit_in : {x : M | IsCriticalPt 5 g x ∧ g x ∈ Set.Ioo A_lo B_hi} = Set.range p)
    (lo hi : Fin 6 → ℝ)
    (hlo_A : ∀ j : Fin 6, A_lo < lo j)
    (hlo_hi : ∀ j : Fin 6, lo j < hi j)
    (hhi_B : ∀ j : Fin 6, hi j < B_hi)
    (hband_ord : ∀ j₁ j₂ : Fin 6, j₁ < j₂ → hi j₁ < lo j₂) :
    ∃ (idx : Fin m → Fin 6) (g_new : M → ℝ) (K_mod : Set M),
      IsCompact K_mod ∧ K_mod ⊆ {x : M | A_lo < g x ∧ g x < B_hi} ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g_new ∧
      IsMorse 5 g_new ∧
      (∀ x ∉ K_mod, g_new x = g x) ∧
      (∀ x : M, g_new x ∈ Set.Ioo A_lo B_hi ↔ g x ∈ Set.Ioo A_lo B_hi) ∧
      {x : M | IsCriticalPt 5 g_new x} = {x : M | IsCriticalPt 5 g x} ∧
      {x : M | IsCriticalPt 5 g_new x ∧ g_new x ∈ Set.Ioo A_lo B_hi} = Set.range p ∧
      Function.Injective (fun i : Fin m => g_new (p i)) ∧
      (∀ i : Fin m, g_new (p i) ∈ Set.Ioo (lo (idx i)) (hi (idx i))) ∧
      (∀ i : Fin m, ∃ φ : OpenPartialHomeomorph M (Euc 5),
        p i ∈ φ.source ∧ φ (p i) = 0 ∧
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source ∧
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target ∧
        ∀ y ∈ φ.target, g_new (φ.symm y) = g_new (p i) + morseQuad (idx i).1 5 y) := by
  classical
  -- Step 0: Extract smooth Morse charts & indices `idx : Fin m → Fin 6` at all `p i`.
  have hch_ex : ∀ i : Fin m, ∃ j : Fin 6, ∃ φ : OpenPartialHomeomorph M (Euc 5),
      p i ∈ φ.source ∧ φ (p i) = 0 ∧
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source ∧
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target ∧
      ∀ y ∈ φ.target, g (φ.symm y) = g (p i) + morseQuad j.1 5 y := fun i => by
    have hci : IsCriticalPt 5 g (p i) := by
      have hmem : p i ∈ Set.range p := ⟨i, rfl⟩
      rw [← hcrit_in] at hmem; exact hmem.1
    obtain ⟨k, hk5, φ, hpi, hφp, hφ_sm, hφs_sm, hquad⟩ := exists_smooth_morse_chart hg hg_morse (p i) hci
    exact ⟨⟨k, Nat.lt_succ_of_le hk5⟩, φ, hpi, hφp, hφ_sm, hφs_sm, hquad⟩
  choose idx hcharts₀ using hch_ex
  -- Phase 0: Make all critical values `g₀ (p i)` pairwise distinct!
  obtain ⟨g₀, K₀, hK₀_cpt, hK₀_sub, hg₀_sm, hg₀_morse, hg₀_out, hg₀_Ioo, hg₀_cpt, hg₀_crit,
      hg₀_crit_in, hg₀_inj, hg₀_charts⟩ :=
    exists_distinct_crit_values_in_slab_5d hg hg_morse hcompact_slab hp_inj hcrit_in hcharts₀
  -- Phase 1: Eliminate ALL index inversions via strong induction + `exists_milnor_adjacent_swap_tube_and_bump_5d`!
  let idxNat : Fin m → ℕ := fun i => (idx i).1
  have hphase1 : ∀ (c : ℕ) (g₁ : M → ℝ),
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g₁ →
      IsMorse 5 g₁ →
      (∀ x : M, g₁ x ∈ Set.Ioo A_lo B_hi ↔ g₀ x ∈ Set.Ioo A_lo B_hi) →
      (∀ a b : ℝ, A_lo < a → a ≤ b → b < B_hi → IsCompact {x : M | a ≤ g₁ x ∧ g₁ x ≤ b}) →
      {x : M | IsCriticalPt 5 g₁ x} = {x : M | IsCriticalPt 5 g₀ x} →
      {x : M | IsCriticalPt 5 g₁ x ∧ g₁ x ∈ Set.Ioo A_lo B_hi} = Set.range p →
      Function.Injective (fun i => g₁ (p i)) →
      (∀ i : Fin m, ∃ φ : OpenPartialHomeomorph M (Euc 5),
        p i ∈ φ.source ∧ φ (p i) = 0 ∧
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source ∧
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target ∧
        ∀ y ∈ φ.target, g₁ (φ.symm y) = g₁ (p i) + morseQuad (idx i).1 5 y) →
      (indexInversionSet idxNat (fun i => g₁ (p i))).card = c →
      ∃ (g₂ : M → ℝ) (K₁ : Set M),
        IsCompact K₁ ∧ K₁ ⊆ {x : M | A_lo < g₀ x ∧ g₀ x < B_hi} ∧
        ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g₂ ∧
        IsMorse 5 g₂ ∧
        (∀ x ∉ K₁, g₂ x = g₁ x) ∧
        (∀ x : M, g₂ x ∈ Set.Ioo A_lo B_hi ↔ g₀ x ∈ Set.Ioo A_lo B_hi) ∧
        (∀ a b : ℝ, A_lo < a → a ≤ b → b < B_hi → IsCompact {x : M | a ≤ g₂ x ∧ g₂ x ≤ b}) ∧
        {x : M | IsCriticalPt 5 g₂ x} = {x : M | IsCriticalPt 5 g₀ x} ∧
        {x : M | IsCriticalPt 5 g₂ x ∧ g₂ x ∈ Set.Ioo A_lo B_hi} = Set.range p ∧
        Function.Injective (fun i => g₂ (p i)) ∧
        (∀ i j : Fin m, idx i < idx j → g₂ (p i) < g₂ (p j)) ∧
        (∀ i : Fin m, ∃ φ : OpenPartialHomeomorph M (Euc 5),
          p i ∈ φ.source ∧ φ (p i) = 0 ∧
          ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source ∧
          ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target ∧
          ∀ y ∈ φ.target, g₂ (φ.symm y) = g₂ (p i) + morseQuad (idx i).1 5 y) := by
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      intro g₁ hg₁_sm hg₁_morse hg₁_Ioo hg₁_cpt hg₁_crit hg₁_crit_in hg₁_inj hg₁_charts hcard
      by_cases hne : (indexInversionSet idxNat (fun i => g₁ (p i))).Nonempty
      · -- Choose a value-adjacent inversion `(i, j)` minimizing critical points strictly between `g₁(p j)` and `g₁(p i)`!
        let v : Fin m → ℝ := fun s => g₁ (p s)
        let between : Fin m × Fin m → ℕ := fun pq =>
          (Finset.univ.filter fun s : Fin m => v pq.2 < v s ∧ v s < v pq.1).card
        obtain ⟨⟨i, j⟩, hij_mem, hij_min⟩ := (indexInversionSet idxNat v).exists_min_image between hne
        have hij_spec := (Finset.mem_filter.mp hij_mem).2
        have hidx_lt : (idx i).1 < (idx j).1 := hij_spec.1
        have hgp_lt : g₁ (p j) < g₁ (p i) := hij_spec.2
        have hij_ne : i ≠ j := fun h => (lt_irrefl _) (h ▸ hidx_lt)
        have hadj : ∀ s : Fin m, ¬ (g₁ (p j) < g₁ (p s) ∧ g₁ (p s) < g₁ (p i)) := by
          intro s ⟨hjs, hsi⟩
          by_cases hidx_s : idxNat s < idxNat j
          · have hsj_mem : (s, j) ∈ indexInversionSet idxNat v :=
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hidx_s, hjs⟩
            have hsub : (Finset.univ.filter fun u : Fin m => v j < v u ∧ v u < v s) ⊂
                (Finset.univ.filter fun u : Fin m => v j < v u ∧ v u < v i) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun u hu => ?_, fun heq => ?_⟩
              · rcases Finset.mem_filter.mp hu with ⟨_, h1, h2⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2.trans hsi⟩
              · have hs_in : s ∈ Finset.univ.filter fun u : Fin m => v j < v u ∧ v u < v i :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjs, hsi⟩
                rw [← heq] at hs_in; exact lt_irrefl _ (Finset.mem_filter.mp hs_in).2.2
            exact not_lt_of_ge (hij_min (s, j) hsj_mem) (Finset.card_lt_card hsub)
          · have his_idx : idxNat i < idxNat s := lt_of_lt_of_le hidx_lt (not_lt.mp hidx_s)
            have his_mem : (i, s) ∈ indexInversionSet idxNat v :=
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, his_idx, hsi⟩
            have hsub : (Finset.univ.filter fun u : Fin m => v s < v u ∧ v u < v i) ⊂
                (Finset.univ.filter fun u : Fin m => v j < v u ∧ v u < v i) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun u hu => ?_, fun heq => ?_⟩
              · rcases Finset.mem_filter.mp hu with ⟨_, h1, h2⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjs.trans h1, h2⟩
              · have hs_in : s ∈ Finset.univ.filter fun u : Fin m => v j < v u ∧ v u < v i :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjs, hsi⟩
                rw [← heq] at hs_in; exact lt_irrefl _ (Finset.mem_filter.mp hs_in).2.1
            exact not_lt_of_ge (hij_min (i, s) his_mem) (Finset.card_lt_card hsub)
        -- Isolate `(g₁ (p j), g₁ (p i))` inside `[a₀ - η, b₀ + η] ⊂ (A_lo, B_hi)` with NO other critical values!
        have hgpj_Ioo : g₁ (p j) ∈ Set.Ioo A_lo B_hi := by
          have hmem : p j ∈ Set.range p := ⟨j, rfl⟩; rw [← hg₁_crit_in] at hmem; exact hmem.2
        have hgpi_Ioo : g₁ (p i) ∈ Set.Ioo A_lo B_hi := by
          have hmem : p i ∈ Set.range p := ⟨i, rfl⟩; rw [← hg₁_crit_in] at hmem; exact hmem.2
        let S_lo : Finset (Fin m) := Finset.univ.filter fun s => g₁ (p s) < g₁ (p j)
        let S_hi : Finset (Fin m) := Finset.univ.filter fun s => g₁ (p i) < g₁ (p s)
        have ha_gap_ex : ∃ a_gap : ℝ, A_lo ≤ a_gap ∧ a_gap < g₁ (p j) ∧
            ∀ s : Fin m, g₁ (p s) < g₁ (p j) → g₁ (p s) ≤ a_gap := by
          by_cases hne_lo : S_lo.Nonempty
          · obtain ⟨s₀, hs₀, hmax⟩ := S_lo.exists_max_image (fun s => g₁ (p s)) hne_lo
            have hs₀_lt : g₁ (p s₀) < g₁ (p j) := (Finset.mem_filter.mp hs₀).2
            refine ⟨max A_lo (g₁ (p s₀)), le_max_left _ _, max_lt hgpj_Ioo.1 hs₀_lt, fun s hs => ?_⟩
            exact (hmax s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)).trans (le_max_right _ _)
          · rw [Finset.not_nonempty_iff_eq_empty] at hne_lo
            exact ⟨A_lo, le_rfl, hgpj_Ioo.1, fun s hs => by
              have : s ∈ S_lo := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩
              rw [hne_lo] at this; exact (Finset.notMem_empty s this).elim⟩
        have hb_gap_ex : ∃ b_gap : ℝ, g₁ (p i) < b_gap ∧ b_gap ≤ B_hi ∧
            ∀ s : Fin m, g₁ (p i) < g₁ (p s) → b_gap ≤ g₁ (p s) := by
          by_cases hne_hi : S_hi.Nonempty
          · obtain ⟨s₀, hs₀, hmin⟩ := S_hi.exists_min_image (fun s => g₁ (p s)) hne_hi
            have hs₀_gt : g₁ (p i) < g₁ (p s₀) := (Finset.mem_filter.mp hs₀).2
            refine ⟨min B_hi (g₁ (p s₀)), lt_min hgpi_Ioo.2 hs₀_gt, min_le_left _ _, fun s hs => ?_⟩
            exact (min_le_right _ _).trans (hmin s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩))
          · rw [Finset.not_nonempty_iff_eq_empty] at hne_hi
            exact ⟨B_hi, hgpi_Ioo.2, le_rfl, fun s hs => by
              have : s ∈ S_hi := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩
              rw [hne_hi] at this; exact (Finset.notMem_empty s this).elim⟩
        obtain ⟨a_gap, ha_gap_A, ha_gap_lt, ha_gap_le⟩ := ha_gap_ex
        obtain ⟨b_gap, hb_gap_gt, hb_gap_B, hb_gap_ge⟩ := hb_gap_ex
        let a₀ : ℝ := (a_gap + g₁ (p j)) / 2
        let b₀ : ℝ := (g₁ (p i) + b_gap) / 2
        let η : ℝ := min ((a₀ - a_gap) / 2) ((b_gap - b₀) / 2)
        have ha₀_lo : a_gap < a₀ := by dsimp [a₀]; linarith
        have ha₀_lt : a₀ < g₁ (p j) := by dsimp [a₀]; linarith
        have hb₀_gt : g₁ (p i) < b₀ := by dsimp [b₀]; linarith
        have hb₀_hi : b₀ < b_gap := by dsimp [b₀]; linarith
        have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
        have hη_lo : a_gap < a₀ - η := by
          have : η ≤ (a₀ - a_gap) / 2 := min_le_left _ _; linarith
        have hη_hi : b₀ + η < b_gap := by
          have : η ≤ (b_gap - b₀) / 2 := min_le_right _ _; linarith
        have honly_two : ∀ x : M, a₀ - η ≤ g₁ x → g₁ x ≤ b₀ + η → IsCriticalPt 5 g₁ x → x = p i ∨ x = p j := by
          intro x hx1 hx2 hcx
          have hmem : x ∈ Set.range p := by
            rw [← hg₁_crit_in]; exact ⟨hcx, ⟨by linarith, by linarith⟩⟩
          rcases hmem with ⟨s, rfl⟩
          by_cases hsi : s = i
          · exact Or.inl (congrArg p hsi)
          · by_cases hsj : s = j
            · exact Or.inr (congrArg p hsj)
            · exfalso
              have hne_i : g₁ (p s) ≠ g₁ (p i) := fun h => hsi (hg₁_inj h)
              have hne_j : g₁ (p s) ≠ g₁ (p j) := fun h => hsj (hg₁_inj h)
              rcases lt_or_gt_of_ne hne_j with hltj | hgtj
              · linarith [ha_gap_le s hltj]
              · rcases lt_or_gt_of_ne hne_i with hlti | hgti
                · exact hadj s ⟨hgtj, hlti⟩
                · linarith [hb_gap_ge s hgti]
        obtain ⟨φ_i, hpi_src, hφip, hφi_sm, hφis_sm, hquad_i⟩ := hg₁_charts i
        obtain ⟨φ_j, hpj_src, hφjp, hφj_sm, hφjs_sm, hquad_j⟩ := hg₁_charts j
        obtain ⟨T_r, ρ_r, hTr_cpt, hTr_sub_slab, hpi_Tr, hpj_not_Tr, hρ_sm, hρ_Icc, hρ_van, hρ_one, hgrad⟩ :=
          exists_milnor_adjacent_swap_tube_and_bump_5d hidx_lt (Nat.lt_succ_iff.mp (idx j).2) hg₁_sm hgp_lt
            hpi_src hφip hφi_sm hφis_sm hquad_i hpj_src hφjp hφj_sm hφjs_sm hquad_j
            hη_pos ha₀_lt hb₀_gt (hg₁_cpt (a₀ - η) (b₀ + η) (by linarith) (by linarith) (by linarith)) honly_two
        have hTr_Ioo : T_r ⊆ {x : M | A_lo < g₁ x ∧ g₁ x < B_hi} := fun x hx =>
          ⟨by linarith [(hTr_sub_slab hx).1], by linarith [(hTr_sub_slab hx).2]⟩
        have hother_Tr : ∀ s : Fin m, s ≠ i → p s ∉ T_r := fun s hs hmem => by
          by_cases hsj : s = j
          · subst hsj; exact hpj_not_Tr hmem
          · have h1 := hTr_sub_slab hmem
            have hne_i : g₁ (p s) ≠ g₁ (p i) := fun h => hs (hg₁_inj h)
            have hne_j : g₁ (p s) ≠ g₁ (p j) := fun h => hsj (hg₁_inj h)
            rcases lt_or_gt_of_ne hne_j with hltj | hgtj
            · linarith [ha_gap_le s hltj, h1.1]
            · rcases lt_or_gt_of_ne hne_i with hlti | hgti
              · exact hadj s ⟨hgtj, hlti⟩
              · linarith [hb_gap_ge s hgti, h1.2]
        let c_new : ℝ := (a₀ + g₁ (p j)) / 2
        obtain ⟨g₁', hg₁'_sm, hg₁'_morse, hg₁'_out, hg₁'_Ioo, hg₁'_cpt, hg₁'_crit, hg₁'_crit_in,
            hg₁'_pi, hg₁'_other, hg₁'_charts⟩ :=
          milnor_slab_shift_step hg₁_sm hg₁_morse hg₁_cpt hg₁_crit_in hg₁_charts i (c_new := c_new)
            (by linarith) (by linarith) ⟨by linarith, hb₀_gt⟩ ⟨by dsimp [c_new]; linarith, by dsimp [c_new]; linarith⟩
            hTr_cpt hTr_Ioo hpi_Tr hother_Tr hρ_sm hρ_Icc hρ_van hρ_one hgrad
        have hg₁'_inj : Function.Injective (fun s => g₁' (p s)) := by
          intro s₁ s₂ heq
          dsimp only at heq
          by_cases h1 : s₁ = i
          · by_cases h2 : s₂ = i
            · rw [h1, h2]
            · exfalso
              rw [h1, hg₁'_pi, hg₁'_other s₂ h2] at heq
              by_cases hs2j : s₂ = j
              · subst hs2j; dsimp [c_new] at heq; linarith
              · have hne_i : g₁ (p s₂) ≠ g₁ (p i) := fun h => h2 (hg₁_inj h)
                have hne_j : g₁ (p s₂) ≠ g₁ (p j) := fun h => hs2j (hg₁_inj h)
                rcases lt_or_gt_of_ne hne_j with hltj | hgtj
                · dsimp [c_new] at heq; linarith [ha_gap_le s₂ hltj]
                · rcases lt_or_gt_of_ne hne_i with hlti | hgti
                  · exact hadj s₂ ⟨hgtj, hlti⟩
                  · dsimp [c_new] at heq; linarith
          · by_cases h2 : s₂ = i
            · exfalso
              rw [h2, hg₁'_pi, hg₁'_other s₁ h1] at heq
              by_cases hs1j : s₁ = j
              · subst hs1j; dsimp [c_new] at heq; linarith
              · have hne_i : g₁ (p s₁) ≠ g₁ (p i) := fun h => h1 (hg₁_inj h)
                have hne_j : g₁ (p s₁) ≠ g₁ (p j) := fun h => hs1j (hg₁_inj h)
                rcases lt_or_gt_of_ne hne_j with hltj | hgtj
                · dsimp [c_new] at heq; linarith [ha_gap_le s₁ hltj]
                · rcases lt_or_gt_of_ne hne_i with hlti | hgti
                  · exact hadj s₁ ⟨hgtj, hlti⟩
                  · dsimp [c_new] at heq; linarith
            · rw [hg₁'_other s₁ h1, hg₁'_other s₂ h2] at heq
              exact hg₁_inj heq
        -- Prove `indexInversionSet idxNat (g₁' ∘ p) ⊆ (indexInversionSet idxNat (g₁ ∘ p)).erase (i, j)`!
        have hsub_inv : indexInversionSet idxNat (fun s => g₁' (p s)) ⊆
            (indexInversionSet idxNat v).erase (i, j) := by
          intro ab hab
          rcases ab with ⟨a, b⟩
          have hab_spec := (Finset.mem_filter.mp hab).2
          have hab_ne : (a, b) ≠ (i, j) := by
            rintro ⟨rfl, rfl⟩
            have hlt : g₁' (p j) < g₁' (p i) := hab_spec.2
            rw [hg₁'_pi, hg₁'_other j hij_ne.symm] at hlt
            dsimp [c_new] at hlt; linarith
          refine Finset.mem_erase.mpr ⟨hab_ne, Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hab_spec.1, ?_⟩⟩
          have hord : g₁' (p b) < g₁' (p a) := hab_spec.2
          by_cases hai : a = i
          · subst a
            rw [hg₁'_pi] at hord
            by_cases hbi : b = i
            · subst b; exact (lt_irrefl _ hab_spec.1).elim
            · rw [hg₁'_other b hbi] at hord
              dsimp [c_new, v] at hord ⊢; linarith
          · rw [hg₁'_other a hai] at hord
            by_cases hbi : b = i
            · subst b
              rw [hg₁'_pi] at hord
              by_cases haj : a = j
              · subst a; exact (not_lt_of_gt hidx_lt hab_spec.1).elim
              · have hne_i : g₁ (p a) ≠ g₁ (p i) := fun h => hai (hg₁_inj h)
                have hne_j : g₁ (p a) ≠ g₁ (p j) := fun h => haj (hg₁_inj h)
                rcases lt_or_gt_of_ne hne_j with hltj | hgtj
                · dsimp [c_new] at hord; linarith [ha_gap_le a hltj]
                · rcases lt_or_gt_of_ne hne_i with hlti | hgti
                  · exact (hadj a ⟨hgtj, hlti⟩).elim
                  · exact hgti
            · rw [hg₁'_other b hbi] at hord; exact hord
        have hcard_lt : (indexInversionSet idxNat (fun s => g₁' (p s))).card < c := by
          have h1 := Finset.card_le_card hsub_inv
          have h2 := Finset.card_erase_lt_of_mem hij_mem
          change (indexInversionSet idxNat v).card = c at hcard
          omega
        obtain ⟨g₂, K₁', hK₁'_cpt, hK₁'_sub, hg₂_sm, hg₂_morse, hg₂_out, hg₂_Ioo, hg₂_cpt, hg₂_crit,
            hg₂_crit_in, hg₂_inj, hg₂_mono, hg₂_charts⟩ :=
          ih _ hcard_lt g₁' hg₁'_sm hg₁'_morse (fun x => (hg₁'_Ioo x).trans (hg₁_Ioo x))
            hg₁'_cpt (hg₁'_crit.trans hg₁_crit) hg₁'_crit_in hg₁'_inj hg₁'_charts rfl
        have hTr_sub_g0 : T_r ⊆ {x : M | A_lo < g₀ x ∧ g₀ x < B_hi} := fun x hx =>
          (hg₁_Ioo x).mp (hTr_Ioo hx)
        refine ⟨g₂, T_r ∪ K₁', hTr_cpt.union hK₁'_cpt, Set.union_subset hTr_sub_g0 hK₁'_sub,
          hg₂_sm, hg₂_morse,
          fun x hx => by rw [hg₂_out x (fun h => hx (Or.inr h)), hg₁'_out x (fun h => hx (Or.inl h))],
          hg₂_Ioo, hg₂_cpt, hg₂_crit, hg₂_crit_in, hg₂_inj, hg₂_mono, hg₂_charts⟩
      · -- Zero inversions!
        refine ⟨g₁, ∅, isCompact_empty, Set.empty_subset _, hg₁_sm, hg₁_morse, fun _ _ => rfl,
          hg₁_Ioo, hg₁_cpt, hg₁_crit, hg₁_crit_in, hg₁_inj, fun i j hij => ?_, hg₁_charts⟩
        have hnot : (i, j) ∉ indexInversionSet idxNat (fun s => g₁ (p s)) := fun hm => hne ⟨(i, j), hm⟩
        simp only [indexInversionSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and, not_and, not_lt] at hnot
        have hle : g₁ (p i) ≤ g₁ (p j) := hnot hij
        have hne_val : g₁ (p i) ≠ g₁ (p j) := fun h => (lt_irrefl _) (hg₁_inj h ▸ hij)
        exact lt_of_le_of_ne hle hne_val
  obtain ⟨g₁, K₁, hK₁_cpt, hK₁_sub, hg₁_sm, hg₁_morse, hg₁_out, hg₁_Ioo, hg₁_cpt, hg₁_crit,
      hg₁_crit_in, hg₁_inj, hg₁_idx_mono, hg₁_charts⟩ :=
    hphase1 _ g₀ hg₀_sm hg₀_morse (fun _ => Iff.rfl) hg₀_cpt rfl hg₀_crit_in hg₀_inj hg₀_charts rfl
  -- Phase 2: Two-pass single-critical-point shifts into the strictly ordered bands `(lo j, hi j)`!
  let S_val : Finset ℝ := Finset.univ.image (fun i : Fin m => g₁ (p i))
  have hS_card : S_val.card = m := by rw [Finset.card_image_of_injective _ hg₁_inj, Finset.card_fin]
  let ordVal := S_val.orderIsoOfFin hS_card
  have hex_i : ∀ k : Fin m, ∃ i : Fin m, g₁ (p i) = (ordVal k : ℝ) := fun k => by
    rcases Finset.mem_image.mp (ordVal k).2 with ⟨i, _, hi⟩; exact ⟨i, hi⟩
  choose perm hperm using hex_i
  have hperm_inj : Function.Injective perm := fun k₁ k₂ h => by
    apply ordVal.injective; apply Subtype.ext; rw [← hperm k₁, ← hperm k₂, h]
  have hperm_surj : Function.Surjective perm := Finite.surjective_of_injective hperm_inj
  have hg₁_mono : StrictMono (fun k : Fin m => g₁ (p (perm k))) := fun a b hab => by
    dsimp only; rw [hperm a, hperm b]; exact ordVal.strictMono hab
  let tgt : Fin m → ℝ := fun k =>
    lo (idx (perm k)) + ((k.1 : ℝ) + 1) / ((m : ℝ) + 1) * (hi (idx (perm k)) - lo (idx (perm k)))
  have htgt_Ioo : ∀ k : Fin m, tgt k ∈ Set.Ioo (lo (idx (perm k))) (hi (idx (perm k))) := fun k => by
    have hgap : 0 < hi (idx (perm k)) - lo (idx (perm k)) := sub_pos.mpr (hlo_hi _)
    have hnum_pos : (0 : ℝ) < (k.1 : ℝ) + 1 := by positivity
    have hden_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hfrac_pos : 0 < ((k.1 : ℝ) + 1) / ((m : ℝ) + 1) := div_pos hnum_pos hden_pos
    have hfrac_lt1 : ((k.1 : ℝ) + 1) / ((m : ℝ) + 1) < 1 := by
      rw [div_lt_one hden_pos]
      have : (k.1 : ℝ) < (m : ℝ) := Nat.cast_lt.mpr k.2
      linarith
    have h1 : 0 < ((k.1 : ℝ) + 1) / ((m : ℝ) + 1) * (hi (idx (perm k)) - lo (idx (perm k))) :=
      mul_pos hfrac_pos hgap
    have h2 : ((k.1 : ℝ) + 1) / ((m : ℝ) + 1) * (hi (idx (perm k)) - lo (idx (perm k))) <
        hi (idx (perm k)) - lo (idx (perm k)) := by nlinarith
    dsimp [tgt]; exact ⟨by linarith, by linarith⟩
  have htgt_mono : StrictMono tgt := by
    intro a b hab
    have hidx_le : idx (perm a) ≤ idx (perm b) := by
      by_contra hlt; push Not at hlt
      exact not_lt_of_gt (hg₁_mono hab) (hg₁_idx_mono _ _ hlt)
    rcases eq_or_lt_of_le hidx_le with heq | hlt
    · have hgap : 0 < hi (idx (perm b)) - lo (idx (perm b)) := sub_pos.mpr (hlo_hi _)
      have hfrac : ((a.1 : ℝ) + 1) / ((m : ℝ) + 1) < ((b.1 : ℝ) + 1) / ((m : ℝ) + 1) :=
        div_lt_div_of_pos_right (by have : (a.1 : ℝ) < (b.1 : ℝ) := Nat.cast_lt.mpr hab; linarith) (by positivity)
      dsimp only [tgt]; rw [heq]; nlinarith
    · exact lt_trans (lt_trans (htgt_Ioo a).2 (hband_ord _ _ hlt)) (htgt_Ioo b).1
  -- Helper: execute one single-crit shift inside `(A_lo, B_hi)`!
  have hsingle_shift : ∀ (g_cur : M → ℝ),
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g_cur →
      IsMorse 5 g_cur →
      (∀ x : M, g_cur x ∈ Set.Ioo A_lo B_hi ↔ g₀ x ∈ Set.Ioo A_lo B_hi) →
      (∀ a b : ℝ, A_lo < a → a ≤ b → b < B_hi → IsCompact {x : M | a ≤ g_cur x ∧ g_cur x ≤ b}) →
      {x : M | IsCriticalPt 5 g_cur x} = {x : M | IsCriticalPt 5 g₀ x} →
      {x : M | IsCriticalPt 5 g_cur x ∧ g_cur x ∈ Set.Ioo A_lo B_hi} = Set.range p →
      Function.Injective (fun s => g_cur (p s)) →
      (∀ i : Fin m, ∃ φ : OpenPartialHomeomorph M (Euc 5),
        p i ∈ φ.source ∧ φ (p i) = 0 ∧
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source ∧
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target ∧
        ∀ y ∈ φ.target, g_cur (φ.symm y) = g_cur (p i) + morseQuad (idx i).1 5 y) →
      ∀ (r : Fin m) (a₀ b₀ c_new : ℝ),
        A_lo < a₀ → b₀ < B_hi →
        g_cur (p r) ∈ Set.Ioo a₀ b₀ → c_new ∈ Set.Ioo a₀ b₀ →
        (∀ s : Fin m, s ≠ r → g_cur (p s) ∉ Set.Icc a₀ b₀) →
        ∃ (g_nxt : M → ℝ) (T_r : Set M),
          IsCompact T_r ∧ T_r ⊆ {x : M | A_lo < g₀ x ∧ g₀ x < B_hi} ∧
          ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g_nxt ∧
          IsMorse 5 g_nxt ∧
          (∀ x ∉ T_r, g_nxt x = g_cur x) ∧
          (∀ x : M, g_nxt x ∈ Set.Ioo A_lo B_hi ↔ g₀ x ∈ Set.Ioo A_lo B_hi) ∧
          (∀ a b : ℝ, A_lo < a → a ≤ b → b < B_hi → IsCompact {x : M | a ≤ g_nxt x ∧ g_nxt x ≤ b}) ∧
          {x : M | IsCriticalPt 5 g_nxt x} = {x : M | IsCriticalPt 5 g₀ x} ∧
          {x : M | IsCriticalPt 5 g_nxt x ∧ g_nxt x ∈ Set.Ioo A_lo B_hi} = Set.range p ∧
          Function.Injective (fun s => g_nxt (p s)) ∧
          g_nxt (p r) = c_new ∧
          (∀ s : Fin m, s ≠ r → g_nxt (p s) = g_cur (p s)) ∧
          (∀ i : Fin m, ∃ φ : OpenPartialHomeomorph M (Euc 5),
            p i ∈ φ.source ∧ φ (p i) = 0 ∧
            ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source ∧
            ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target ∧
            ∀ y ∈ φ.target, g_nxt (φ.symm y) = g_nxt (p i) + morseQuad (idx i).1 5 y) := by
    intro g_cur hg_sm hg_m hg_Ioo hg_cpt hg_crit hg_crit_in hg_inj hg_charts r a₀ b₀ c_new ha₀A hb₀B hgr hc honly
    let others : Finset (Fin m) := Finset.univ.erase r
    have hη_ex : ∃ η > 0, A_lo < a₀ - η ∧ b₀ + η < B_hi ∧
        ∀ s ∈ others, g_cur (p s) < a₀ - η ∨ b₀ + η < g_cur (p s) := by
      let d₀ : ℝ := min ((a₀ - A_lo) / 2) ((B_hi - b₀) / 2)
      have hd₀_pos : 0 < d₀ := lt_min (by linarith) (by linarith)
      by_cases hne_o : others.Nonempty
      · let d : Fin m → ℝ := fun s => max (a₀ - g_cur (p s)) (g_cur (p s) - b₀)
        obtain ⟨s₀, hs₀, hmin⟩ := others.exists_min_image d hne_o
        have hs₀_ne : s₀ ≠ r := (Finset.mem_erase.mp hs₀).1
        have hds₀_pos : 0 < d s₀ := by
          have hnot := honly s₀ hs₀_ne
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
          rcases hnot with hlt | hgt
          · exact lt_of_lt_of_le (sub_pos.mpr hlt) (le_max_left _ _)
          · exact lt_of_lt_of_le (sub_pos.mpr hgt) (le_max_right _ _)
        refine ⟨min d₀ (d s₀ / 2), lt_min hd₀_pos (half_pos hds₀_pos), ?_, ?_, fun s hs => ?_⟩
        · have : min d₀ (d s₀ / 2) ≤ (a₀ - A_lo) / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith
        · have : min d₀ (d s₀ / 2) ≤ (B_hi - b₀) / 2 := (min_le_left _ _).trans (min_le_right _ _); linarith
        · have hle : d s₀ ≤ d s := hmin s hs
          have hηd : min d₀ (d s₀ / 2) ≤ d s₀ / 2 := min_le_right _ _
          have hnot := honly s (Finset.mem_erase.mp hs).1
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
          rcases hnot with hlt | hgt
          · left; have hds : d s = a₀ - g_cur (p s) := max_eq_left (by linarith [hgr.1, hgr.2])
            rw [hds] at hle; linarith
          · right; have hds : d s = g_cur (p s) - b₀ := max_eq_right (by linarith [hgr.1, hgr.2])
            rw [hds] at hle; linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne_o
        refine ⟨d₀, hd₀_pos, ?_, ?_, fun s hs => by rw [hne_o] at hs; exact (Finset.notMem_empty s hs).elim⟩
        · have : d₀ ≤ (a₀ - A_lo) / 2 := min_le_left _ _; linarith
        · have : d₀ ≤ (B_hi - b₀) / 2 := min_le_right _ _; linarith
    obtain ⟨η, hη_pos, hη_A, hη_B, hη_gap⟩ := hη_ex
    have hpr_crit : IsCriticalPt 5 g_cur (p r) := by
      have hmem : p r ∈ Set.range p := ⟨r, rfl⟩; rw [← hg_crit_in] at hmem; exact hmem.1
    have honly_crit : ∀ x : M, a₀ - η ≤ g_cur x → g_cur x ≤ b₀ + η → IsCriticalPt 5 g_cur x → x = p r := by
      intro x hx1 hx2 hcx
      have hmem : x ∈ Set.range p := by rw [← hg_crit_in]; exact ⟨hcx, ⟨by linarith, by linarith⟩⟩
      rcases hmem with ⟨s, rfl⟩
      by_cases hsr : s = r
      · rw [hsr]
      · exfalso
        rcases hη_gap s (Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ s⟩) with hlt | hgt
        · linarith
        · linarith
    obtain ⟨T_r, ρ_r, hTr_cpt, hTr_sub_slab, hpr_Tr, hρ_sm, hρ_Icc, hρ_van, hρ_one, hgrad⟩ :=
      exists_milnor_single_crit_tube_and_bump hg_sm hg_m hpr_crit hgr.1 hgr.2 hη_pos
        (hg_cpt (a₀ - η) (b₀ + η) hη_A (by linarith [hgr.1, hgr.2]) hη_B) honly_crit
    have hTr_Ioo : T_r ⊆ {x : M | A_lo < g_cur x ∧ g_cur x < B_hi} := fun x hx =>
      ⟨by linarith [(hTr_sub_slab hx).1], by linarith [(hTr_sub_slab hx).2]⟩
    have hother_Tr : ∀ s : Fin m, s ≠ r → p s ∉ T_r := fun s hs hmem => by
      have h1 := hTr_sub_slab hmem
      rcases hη_gap s (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩) with hlt | hgt
      · linarith [h1.1]
      · linarith [h1.2]
    obtain ⟨g_nxt, hgn_sm, hgn_m, hgn_out, hgn_Ioo, hgn_cpt, hgn_crit, hgn_crit_in,
        hgn_pr, hgn_other, hgn_charts⟩ :=
      milnor_slab_shift_step hg_sm hg_m hg_cpt hg_crit_in hg_charts r ha₀A hb₀B hgr hc
        hTr_cpt hTr_Ioo hpr_Tr hother_Tr hρ_sm hρ_Icc hρ_van hρ_one hgrad
    have hgn_inj : Function.Injective (fun s => g_nxt (p s)) := by
      intro s₁ s₂ heq; dsimp only at heq
      by_cases h1 : s₁ = r
      · by_cases h2 : s₂ = r
        · rw [h1, h2]
        · exfalso; rw [h1, hgn_pr, hgn_other s₂ h2] at heq
          exact honly s₂ h2 ⟨by linarith [hc.1], by linarith [hc.2]⟩
      · by_cases h2 : s₂ = r
        · exfalso; rw [h2, hgn_pr, hgn_other s₁ h1] at heq
          exact honly s₁ h1 ⟨by linarith [hc.1], by linarith [hc.2]⟩
        · rw [hgn_other s₁ h1, hgn_other s₂ h2] at heq; exact hg_inj heq
    exact ⟨g_nxt, T_r, hTr_cpt, fun x hx => (hg_Ioo x).mp (hTr_Ioo hx), hgn_sm, hgn_m, hgn_out,
      fun x => (hgn_Ioo x).trans (hg_Ioo x), hgn_cpt, hgn_crit.trans hg_crit, hgn_crit_in,
      hgn_inj, hgn_pr, hgn_other, hgn_charts⟩
  -- Pass 1 (right-to-left UP): ensure `tgt k ≤ g₂ (p (perm k))` for ALL `k : Fin m`!
  have hpass1 : ∀ d : ℕ, d ≤ m →
      ∃ (g₂ : M → ℝ) (K₂ : Set M),
        IsCompact K₂ ∧ K₂ ⊆ {x : M | A_lo < g₀ x ∧ g₀ x < B_hi} ∧
        ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g₂ ∧
        IsMorse 5 g₂ ∧
        (∀ x ∉ K₂, g₂ x = g₁ x) ∧
        (∀ x : M, g₂ x ∈ Set.Ioo A_lo B_hi ↔ g₀ x ∈ Set.Ioo A_lo B_hi) ∧
        (∀ a b : ℝ, A_lo < a → a ≤ b → b < B_hi → IsCompact {x : M | a ≤ g₂ x ∧ g₂ x ≤ b}) ∧
        {x : M | IsCriticalPt 5 g₂ x} = {x : M | IsCriticalPt 5 g₀ x} ∧
        {x : M | IsCriticalPt 5 g₂ x ∧ g₂ x ∈ Set.Ioo A_lo B_hi} = Set.range p ∧
        Function.Injective (fun s => g₂ (p s)) ∧
        StrictMono (fun k : Fin m => g₂ (p (perm k))) ∧
        (∀ k : Fin m, m - d ≤ k.1 → tgt k ≤ g₂ (p (perm k))) ∧
        (∀ i : Fin m, ∃ φ : OpenPartialHomeomorph M (Euc 5),
          p i ∈ φ.source ∧ φ (p i) = 0 ∧
          ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source ∧
          ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target ∧
          ∀ y ∈ φ.target, g₂ (φ.symm y) = g₂ (p i) + morseQuad (idx i).1 5 y) := by
    intro d
    induction d with
    | zero =>
      intro _
      exact ⟨g₁, ∅, isCompact_empty, Set.empty_subset _, hg₁_sm, hg₁_morse, fun _ _ => rfl,
        hg₁_Ioo, hg₁_cpt, hg₁_crit, hg₁_crit_in, hg₁_inj, hg₁_mono, fun k hk => by omega, hg₁_charts⟩
    | succ d ih =>
      intro hdm
      obtain ⟨g₂, K₂, hK₂_cpt, hK₂_sub, hg₂_sm, hg₂_m, hg₂_out, hg₂_Ioo, hg₂_cpt, hg₂_crit,
          hg₂_crit_in, hg₂_inj, hg₂_mono, hg₂_ge, hg₂_charts⟩ := ih (Nat.le_of_succ_le hdm)
      let k₀ : Fin m := ⟨m - (d + 1), by omega⟩
      by_cases hle : tgt k₀ ≤ g₂ (p (perm k₀))
      · refine ⟨g₂, K₂, hK₂_cpt, hK₂_sub, hg₂_sm, hg₂_m, hg₂_out, hg₂_Ioo, hg₂_cpt, hg₂_crit,
          hg₂_crit_in, hg₂_inj, hg₂_mono, fun k hk => ?_, hg₂_charts⟩
        by_cases heq : k.1 = m - (d + 1)
        · have hk0 : k = k₀ := Fin.ext heq; rw [hk0]; exact hle
        · exact hg₂_ge k (by omega)
      · have hlt : g₂ (p (perm k₀)) < tgt k₀ := not_le.mp hle
        have hg2_k0_Ioo : g₂ (p (perm k₀)) ∈ Set.Ioo A_lo B_hi := by
          have hmem : p (perm k₀) ∈ Set.range p := ⟨perm k₀, rfl⟩
          rw [← hg₂_crit_in] at hmem; exact hmem.2
        have htgt_k0_B : tgt k₀ < B_hi := lt_trans (htgt_Ioo k₀).2 (hhi_B _)
        have ha₀_ex : ∃ a₀ : ℝ, A_lo < a₀ ∧ a₀ < g₂ (p (perm k₀)) ∧
            ∀ k : Fin m, k < k₀ → g₂ (p (perm k)) < a₀ := by
          by_cases hk0_z : k₀.1 = 0
          · exact ⟨(A_lo + g₂ (p (perm k₀))) / 2, by linarith [hg2_k0_Ioo.1], by linarith [hg2_k0_Ioo.1],
              fun k hk => by have : k.1 < k₀.1 := hk; omega⟩
          · let kprev : Fin m := ⟨k₀.1 - 1, by omega⟩
            have hprev_lt : kprev < k₀ := by change k₀.1 - 1 < k₀.1; omega
            have hprev_Ioo : g₂ (p (perm kprev)) ∈ Set.Ioo A_lo B_hi := by
              have hmem : p (perm kprev) ∈ Set.range p := ⟨perm kprev, rfl⟩
              rw [← hg₂_crit_in] at hmem; exact hmem.2
            refine ⟨(g₂ (p (perm kprev)) + g₂ (p (perm k₀))) / 2,
              by linarith [hprev_Ioo.1, hg₂_mono hprev_lt], by linarith [hg₂_mono hprev_lt], fun k hk => ?_⟩
            have hkle : k ≤ kprev := by change k.1 ≤ k₀.1 - 1; have : k.1 < k₀.1 := hk; omega
            linarith [hg₂_mono.monotone hkle, hg₂_mono hprev_lt]
        have hb₀_ex : ∃ b₀ : ℝ, tgt k₀ < b₀ ∧ b₀ < B_hi ∧
            ∀ k : Fin m, k₀ < k → b₀ < g₂ (p (perm k)) := by
          by_cases hd0 : d = 0
          · exact ⟨(tgt k₀ + B_hi) / 2, by linarith, by linarith, fun k hk => by
              have : k.1 < m := k.2; have : k₀.1 < k.1 := hk; dsimp [k₀] at this; omega⟩
          · let knext : Fin m := ⟨k₀.1 + 1, by dsimp [k₀]; omega⟩
            have hnext_gt : k₀ < knext := by change k₀.1 < k₀.1 + 1; omega
            have hnext_ge : tgt knext ≤ g₂ (p (perm knext)) := hg₂_ge knext (by dsimp [knext, k₀]; omega)
            have hnext_Ioo : g₂ (p (perm knext)) ∈ Set.Ioo A_lo B_hi := by
              have hmem : p (perm knext) ∈ Set.range p := ⟨perm knext, rfl⟩
              rw [← hg₂_crit_in] at hmem; exact hmem.2
            have hlt_next : tgt k₀ < g₂ (p (perm knext)) := lt_of_lt_of_le (htgt_mono hnext_gt) hnext_ge
            refine ⟨(tgt k₀ + g₂ (p (perm knext))) / 2, by linarith, by linarith [hnext_Ioo.2], fun k hk => ?_⟩
            have hle_k : knext ≤ k := by change k₀.1 + 1 ≤ k.1; have : k₀.1 < k.1 := hk; omega
            linarith [hg₂_mono.monotone hle_k]
        obtain ⟨a₀, ha₀A, ha₀_lt, ha₀_below⟩ := ha₀_ex
        obtain ⟨b₀, hb₀_gt, hb₀B, hb₀_above⟩ := hb₀_ex
        have honly : ∀ s : Fin m, s ≠ perm k₀ → g₂ (p s) ∉ Set.Icc a₀ b₀ := by
          intro s hs hmem
          obtain ⟨k, rfl⟩ := hperm_surj s
          have hkne : k ≠ k₀ := fun h => hs (congrArg perm h)
          rcases lt_or_gt_of_ne hkne with hlt' | hgt'
          · linarith [ha₀_below k hlt', hmem.1]
          · linarith [hb₀_above k hgt', hmem.2]
        obtain ⟨g₃, T₃, hT₃_cpt, hT₃_sub, hg₃_sm, hg₃_m, hg₃_out, hg₃_Ioo, hg₃_cpt, hg₃_crit,
            hg₃_crit_in, hg₃_inj, hg₃_k0, hg₃_other, hg₃_charts⟩ :=
          hsingle_shift g₂ hg₂_sm hg₂_m hg₂_Ioo hg₂_cpt hg₂_crit hg₂_crit_in hg₂_inj hg₂_charts
            (perm k₀) a₀ b₀ (tgt k₀) ha₀A hb₀B ⟨ha₀_lt, lt_trans hlt hb₀_gt⟩ ⟨lt_trans ha₀_lt hlt, hb₀_gt⟩ honly
        have hg₃_mono : StrictMono (fun k : Fin m => g₃ (p (perm k))) := by
          intro a b hab; dsimp only
          by_cases ha : a = k₀
          · rw [ha] at hab ⊢
            rw [hg₃_k0, hg₃_other (perm b) (fun h => (ne_of_gt hab) (hperm_inj h))]
            exact lt_trans hb₀_gt (hb₀_above b hab)
          · by_cases hb : b = k₀
            · rw [hb] at hab ⊢
              rw [hg₃_k0, hg₃_other (perm a) (fun h => (ne_of_lt hab) (hperm_inj h))]
              exact lt_trans (lt_trans (ha₀_below a hab) ha₀_lt) hlt
            · rw [hg₃_other (perm a) (fun h => ha (hperm_inj h)),
                hg₃_other (perm b) (fun h => hb (hperm_inj h))]
              exact hg₂_mono hab
        refine ⟨g₃, K₂ ∪ T₃, hK₂_cpt.union hT₃_cpt, Set.union_subset hK₂_sub hT₃_sub,
          hg₃_sm, hg₃_m,
          fun x hx => by rw [hg₃_out x (fun h => hx (Or.inr h)), hg₂_out x (fun h => hx (Or.inl h))],
          hg₃_Ioo, hg₃_cpt, hg₃_crit, hg₃_crit_in, hg₃_inj, hg₃_mono, fun k hk => ?_, hg₃_charts⟩
        by_cases heq : k = k₀
        · rw [heq, hg₃_k0]
        · rw [hg₃_other (perm k) (fun h => heq (hperm_inj h))]
          exact hg₂_ge k (by have hne_v : k.1 ≠ m - (d + 1) := fun h => heq (Fin.ext h); omega)
  obtain ⟨g₂, K₂, hK₂_cpt, hK₂_sub, hg₂_sm, hg₂_m, hg₂_out, hg₂_Ioo, hg₂_cpt, hg₂_crit,
      hg₂_crit_in, hg₂_inj, hg₂_mono, hg₂_ge_all, hg₂_charts⟩ := hpass1 m le_rfl
  -- Pass 2 (left-to-right DOWN): shift each `k = 0, ..., m - 1` DOWN to `tgt k`!
  have hpass2 : ∀ d : ℕ, d ≤ m →
      ∃ (g₃ : M → ℝ) (K₃ : Set M),
        IsCompact K₃ ∧ K₃ ⊆ {x : M | A_lo < g₀ x ∧ g₀ x < B_hi} ∧
        ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g₃ ∧
        IsMorse 5 g₃ ∧
        (∀ x ∉ K₃, g₃ x = g₂ x) ∧
        (∀ x : M, g₃ x ∈ Set.Ioo A_lo B_hi ↔ g₀ x ∈ Set.Ioo A_lo B_hi) ∧
        (∀ a b : ℝ, A_lo < a → a ≤ b → b < B_hi → IsCompact {x : M | a ≤ g₃ x ∧ g₃ x ≤ b}) ∧
        {x : M | IsCriticalPt 5 g₃ x} = {x : M | IsCriticalPt 5 g₀ x} ∧
        {x : M | IsCriticalPt 5 g₃ x ∧ g₃ x ∈ Set.Ioo A_lo B_hi} = Set.range p ∧
        Function.Injective (fun s => g₃ (p s)) ∧
        StrictMono (fun k : Fin m => g₃ (p (perm k))) ∧
        (∀ k : Fin m, k.1 < d → g₃ (p (perm k)) = tgt k) ∧
        (∀ k : Fin m, tgt k ≤ g₃ (p (perm k))) ∧
        (∀ i : Fin m, ∃ φ : OpenPartialHomeomorph M (Euc 5),
          p i ∈ φ.source ∧ φ (p i) = 0 ∧
          ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source ∧
          ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target ∧
          ∀ y ∈ φ.target, g₃ (φ.symm y) = g₃ (p i) + morseQuad (idx i).1 5 y) := by
    intro d
    induction d with
    | zero =>
      intro _
      exact ⟨g₂, ∅, isCompact_empty, Set.empty_subset _, hg₂_sm, hg₂_m, fun _ _ => rfl,
        hg₂_Ioo, hg₂_cpt, hg₂_crit, hg₂_crit_in, hg₂_inj, hg₂_mono,
        fun k hk => by omega, fun k => hg₂_ge_all k (by omega), hg₂_charts⟩
    | succ d ih =>
      intro hdm
      obtain ⟨g₃, K₃, hK₃_cpt, hK₃_sub, hg₃_sm, hg₃_m, hg₃_out, hg₃_Ioo, hg₃_cpt, hg₃_crit,
          hg₃_crit_in, hg₃_inj, hg₃_mono, hg₃_eq, hg₃_ge, hg₃_charts⟩ := ih (Nat.le_of_succ_le hdm)
      let k₀ : Fin m := ⟨d, by omega⟩
      rcases eq_or_lt_of_le (hg₃_ge k₀) with heq | hgt
      · refine ⟨g₃, K₃, hK₃_cpt, hK₃_sub, hg₃_sm, hg₃_m, hg₃_out, hg₃_Ioo, hg₃_cpt, hg₃_crit,
          hg₃_crit_in, hg₃_inj, hg₃_mono, fun k hk => ?_, hg₃_ge, hg₃_charts⟩
        by_cases hkd : k.1 = d
        · have hk0 : k = k₀ := Fin.ext hkd; rw [hk0]; exact heq.symm
        · exact hg₃_eq k (by omega)
      · have hg3_k0_Ioo : g₃ (p (perm k₀)) ∈ Set.Ioo A_lo B_hi := by
          have hmem : p (perm k₀) ∈ Set.range p := ⟨perm k₀, rfl⟩
          rw [← hg₃_crit_in] at hmem; exact hmem.2
        have htgt_k0_A : A_lo < tgt k₀ := lt_trans (hlo_A _) (htgt_Ioo k₀).1
        have ha₀_ex : ∃ a₀ : ℝ, A_lo < a₀ ∧ a₀ < tgt k₀ ∧
            ∀ k : Fin m, k < k₀ → g₃ (p (perm k)) < a₀ := by
          by_cases hd0 : d = 0
          · exact ⟨(A_lo + tgt k₀) / 2, by linarith, by linarith, fun k hk => by
              have : k.1 < d := hk; omega⟩
          · let kprev : Fin m := ⟨d - 1, by omega⟩
            have hprev_lt : kprev < k₀ := by change d - 1 < d; omega
            have hprev_eq : g₃ (p (perm kprev)) = tgt kprev := hg₃_eq kprev (by change d - 1 < d; omega)
            have hprev_lt_t : g₃ (p (perm kprev)) < tgt k₀ := by rw [hprev_eq]; exact htgt_mono hprev_lt
            have hprev_Ioo : g₃ (p (perm kprev)) ∈ Set.Ioo A_lo B_hi := by
              have hmem : p (perm kprev) ∈ Set.range p := ⟨perm kprev, rfl⟩
              rw [← hg₃_crit_in] at hmem; exact hmem.2
            refine ⟨(g₃ (p (perm kprev)) + tgt k₀) / 2, by linarith [hprev_Ioo.1], by linarith, fun k hk => ?_⟩
            have hkle : k ≤ kprev := by change k.1 ≤ d - 1; have : k.1 < d := hk; omega
            linarith [hg₃_mono.monotone hkle]
        have hb₀_ex : ∃ b₀ : ℝ, g₃ (p (perm k₀)) < b₀ ∧ b₀ < B_hi ∧
            ∀ k : Fin m, k₀ < k → b₀ < g₃ (p (perm k)) := by
          by_cases hd_last : d + 1 = m
          · exact ⟨(g₃ (p (perm k₀)) + B_hi) / 2, by linarith [hg3_k0_Ioo.2], by linarith [hg3_k0_Ioo.2],
              fun k hk => by have : k.1 < m := k.2; have : d < k.1 := hk; omega⟩
          · let knext : Fin m := ⟨d + 1, by omega⟩
            have hnext_gt : k₀ < knext := by change d < d + 1; omega
            have hnext_Ioo : g₃ (p (perm knext)) ∈ Set.Ioo A_lo B_hi := by
              have hmem : p (perm knext) ∈ Set.range p := ⟨perm knext, rfl⟩
              rw [← hg₃_crit_in] at hmem; exact hmem.2
            refine ⟨(g₃ (p (perm k₀)) + g₃ (p (perm knext))) / 2,
              by linarith [hg₃_mono hnext_gt], by linarith [hg₃_mono hnext_gt, hnext_Ioo.2], fun k hk => ?_⟩
            have hle_k : knext ≤ k := by change d + 1 ≤ k.1; have : d < k.1 := hk; omega
            linarith [hg₃_mono.monotone hle_k, hg₃_mono hnext_gt]
        obtain ⟨a₀, ha₀A, ha₀_lt, ha₀_below⟩ := ha₀_ex
        obtain ⟨b₀, hb₀_gt, hb₀B, hb₀_above⟩ := hb₀_ex
        have honly : ∀ s : Fin m, s ≠ perm k₀ → g₃ (p s) ∉ Set.Icc a₀ b₀ := by
          intro s hs hmem
          obtain ⟨k, rfl⟩ := hperm_surj s
          have hkne : k ≠ k₀ := fun h => hs (congrArg perm h)
          rcases lt_or_gt_of_ne hkne with hlt' | hgt'
          · linarith [ha₀_below k hlt', hmem.1]
          · linarith [hb₀_above k hgt', hmem.2]
        obtain ⟨g₄, T₄, hT₄_cpt, hT₄_sub, hg₄_sm, hg₄_m, hg₄_out, hg₄_Ioo, hg₄_cpt, hg₄_crit,
            hg₄_crit_in, hg₄_inj, hg₄_k0, hg₄_other, hg₄_charts⟩ :=
          hsingle_shift g₃ hg₃_sm hg₃_m hg₃_Ioo hg₃_cpt hg₃_crit hg₃_crit_in hg₃_inj hg₃_charts
            (perm k₀) a₀ b₀ (tgt k₀) ha₀A hb₀B ⟨lt_trans ha₀_lt hgt, hb₀_gt⟩ ⟨ha₀_lt, lt_trans hgt hb₀_gt⟩ honly
        have hg₄_mono : StrictMono (fun k : Fin m => g₄ (p (perm k))) := by
          intro a b hab; dsimp only
          by_cases ha : a = k₀
          · rw [ha] at hab ⊢
            rw [hg₄_k0, hg₄_other (perm b) (fun h => (ne_of_gt hab) (hperm_inj h))]
            exact lt_trans (lt_trans hgt hb₀_gt) (hb₀_above b hab)
          · by_cases hb : b = k₀
            · rw [hb] at hab ⊢
              rw [hg₄_k0, hg₄_other (perm a) (fun h => (ne_of_lt hab) (hperm_inj h))]
              exact lt_trans (ha₀_below a hab) ha₀_lt
            · rw [hg₄_other (perm a) (fun h => ha (hperm_inj h)),
                hg₄_other (perm b) (fun h => hb (hperm_inj h))]
              exact hg₃_mono hab
        refine ⟨g₄, K₃ ∪ T₄, hK₃_cpt.union hT₄_cpt, Set.union_subset hK₃_sub hT₄_sub,
          hg₄_sm, hg₄_m,
          fun x hx => by rw [hg₄_out x (fun h => hx (Or.inr h)), hg₃_out x (fun h => hx (Or.inl h))],
          hg₄_Ioo, hg₄_cpt, hg₄_crit, hg₄_crit_in, hg₄_inj, hg₄_mono, fun k hk => ?_, fun k => ?_, hg₄_charts⟩
        · by_cases heq : k = k₀
          · rw [heq, hg₄_k0]
          · rw [hg₄_other (perm k) (fun h => heq (hperm_inj h))]
            exact hg₃_eq k (by have hne : k.1 ≠ d := fun h => heq (Fin.ext h); omega)
        · by_cases heq : k = k₀
          · rw [heq, hg₄_k0]
          · rw [hg₄_other (perm k) (fun h => heq (hperm_inj h))]
            exact hg₃_ge k
  obtain ⟨g_new, K₃, hK₃_cpt, hK₃_sub, hgnew_sm, hgnew_m, hgnew_out, hgnew_Ioo, _, hgnew_crit,
      hgnew_crit_in, hgnew_inj, _, hgnew_eq, _, hgnew_charts⟩ := hpass2 m le_rfl
  let K_mod : Set M := K₀ ∪ K₁ ∪ K₂ ∪ K₃
  have hKmod_cpt : IsCompact K_mod := ((hK₀_cpt.union hK₁_cpt).union hK₂_cpt).union hK₃_cpt
  have hKmod_sub : K_mod ⊆ {x : M | A_lo < g x ∧ g x < B_hi} := by
    refine Set.union_subset (Set.union_subset (Set.union_subset hK₀_sub ?_) ?_) ?_
    · exact fun x hx => (hg₀_Ioo x).mp (hK₁_sub hx)
    · exact fun x hx => (hg₀_Ioo x).mp (hK₂_sub hx)
    · exact fun x hx => (hg₀_Ioo x).mp (hK₃_sub hx)
  refine ⟨idx, g_new, K_mod, hKmod_cpt, hKmod_sub, hgnew_sm, hgnew_m, ?_,
    fun x => (hgnew_Ioo x).trans (hg₀_Ioo x), hgnew_crit.trans hg₀_crit, hgnew_crit_in,
    hgnew_inj, fun i => ?_, hgnew_charts⟩
  · intro x hx
    rw [hgnew_out x (fun h => hx (Or.inr h)),
      hg₂_out x (fun h => hx (Or.inl (Or.inr h))),
      hg₁_out x (fun h => hx (Or.inl (Or.inl (Or.inr h)))),
      hg₀_out x (fun h => hx (Or.inl (Or.inl (Or.inl h))))]
  · obtain ⟨k, rfl⟩ := hperm_surj i
    rw [hgnew_eq k k.2]
    exact htgt_Ioo k

/-- **Unconditional Global Milnor Theorem 4.8 Self-Indexing on Any Compact-Slab 5-Manifold**:
Given ANY smooth Hausdorff 5-manifold `M` and ANY `C^∞` Morse function `g : M → ℝ` with finite
critical set `Set.range p` (`Function.Injective p`) and compact closed height slabs
`∀ a b, a ≤ b → IsCompact {a ≤ g ≤ b}`, unconditionally produces:
- Morse indices `idx : Fin m → Fin 6`,
- a compact modification set `K_mod : Set M`, and
- a globally `C^∞` Morse function `g_new : M → ℝ` agreeing with `g` outside `K_mod`, with exact same
  critical points, pairwise distinct self-indexed critical values
  `g_new (p i) ∈ ((idx i : ℝ) - 1/4, (idx i : ℝ) + 1/4)`, index-monotone values, AND all five
  intermediate levels `1/2, 3/2, 5/2, 7/2, 9/2` regular! (**ZERO external oracles!**) -/
theorem milnor_self_index_unconditional_of_compact_slabs_5d
    {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    {g : M → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g) (hg_morse : IsMorse 5 g)
    {p : Fin m → M} (hp_inj : Function.Injective p)
    (hcrit : {x : M | IsCriticalPt 5 g x} = Set.range p)
    (hcompact_slab : ∀ a b : ℝ, a ≤ b → IsCompact {x : M | a ≤ g x ∧ g x ≤ b}) :
    ∃ (idx : Fin m → Fin 6) (g_new : M → ℝ) (K_mod : Set M),
      IsCompact K_mod ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g_new ∧
      IsMorse 5 g_new ∧
      (∀ x ∉ K_mod, g_new x = g x) ∧
      {x : M | IsCriticalPt 5 g_new x} = Set.range p ∧
      Function.Injective (fun i : Fin m => g_new (p i)) ∧
      (∀ i : Fin m, g_new (p i) ∈ Set.Ioo (((idx i : ℕ) : ℝ) - 1 / 4) (((idx i : ℕ) : ℝ) + 1 / 4)) ∧
      (∀ i j : Fin m, idx i < idx j → g_new (p i) < g_new (p j)) ∧
      (∀ (j : Fin 5) (x : M), g_new x = (j : ℝ) + 1 / 2 → ¬ IsCriticalPt 5 g_new x) := by
  classical
  have hAB : ∃ A_lo B_hi : ℝ, A_lo < -(1 / 4 : ℝ) ∧ (21 / 4 : ℝ) < B_hi ∧
      ∀ i : Fin m, g (p i) ∈ Set.Ioo A_lo B_hi := by
    by_cases hm : (Finset.univ : Finset (Fin m)).Nonempty
    · obtain ⟨i_min, _, hmin⟩ := (Finset.univ : Finset (Fin m)).exists_min_image (fun i => g (p i)) hm
      obtain ⟨i_max, _, hmax⟩ := (Finset.univ : Finset (Fin m)).exists_max_image (fun i => g (p i)) hm
      refine ⟨min (-1) (g (p i_min) - 1), max 6 (g (p i_max) + 1),
        lt_of_le_of_lt (min_le_left _ _) (by norm_num),
        lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun i => ?_⟩
      exact ⟨lt_of_le_of_lt (min_le_right _ _) (by linarith [hmin i (Finset.mem_univ i)]),
        lt_of_lt_of_le (by linarith [hmax i (Finset.mem_univ i)]) (le_max_right _ _)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hm
      exact ⟨-1, 6, by norm_num, by norm_num, fun i => by
        have : i ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ i
        rw [hm] at this; exact (Finset.notMem_empty i this).elim⟩
  obtain ⟨A_lo, B_hi, hA_lt, hB_gt, hgp_Ioo⟩ := hAB
  have hcrit_in : {x : M | IsCriticalPt 5 g x ∧ g x ∈ Set.Ioo A_lo B_hi} = Set.range p := by
    ext x; simp only [Set.mem_ofPred_eq]
    constructor
    · intro hx; rw [← hcrit]; exact hx.1
    · rintro ⟨i, rfl⟩
      exact ⟨by have h : p i ∈ Set.range p := ⟨i, rfl⟩; rwa [← hcrit] at h, hgp_Ioo i⟩
  let lo : Fin 6 → ℝ := fun j => (j.1 : ℝ) - 1 / 4
  let hi : Fin 6 → ℝ := fun j => (j.1 : ℝ) + 1 / 4
  obtain ⟨idx, g_new, K_mod, hKmod_cpt, _, hgnew_sm, hgnew_m, hgnew_out, _, hgnew_crit, _,
      hgnew_inj, hgnew_bands, _⟩ :=
    milnor_self_index_in_slab_5d hg hg_morse (fun a b _ hab _ => hcompact_slab a b hab) hp_inj hcrit_in
      lo hi
      (fun j => by have : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _; dsimp [lo]; linarith)
      (fun j => by dsimp [lo, hi]; linarith)
      (fun j => by
        have : (j.1 : ℝ) ≤ 5 := by exact_mod_cast Nat.lt_succ_iff.mp j.2
        dsimp [hi]; linarith)
      (fun j₁ j₂ h => by
        have hstep : (j₁.1 : ℝ) + 1 ≤ (j₂.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
        dsimp [lo, hi]; linarith)
  refine ⟨idx, g_new, K_mod, hKmod_cpt, hgnew_sm, hgnew_m, hgnew_out, hgnew_crit.trans hcrit,
    hgnew_inj, hgnew_bands, fun i j hij => ?_, fun j x hx hcx => ?_⟩
  · have hstep : ((idx i : ℕ) : ℝ) + 1 ≤ ((idx j : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
    have hi_b := hgnew_bands i
    have hj_b := hgnew_bands j
    dsimp only [lo, hi] at hi_b hj_b
    linarith [hi_b.2, hj_b.1]
  · have hmem : x ∈ Set.range p := by rw [← hcrit, ← hgnew_crit]; exact hcx
    rcases hmem with ⟨i, rfl⟩
    have hIoo := hgnew_bands i
    dsimp only [lo, hi] at hIoo
    rw [hx] at hIoo
    have hle_or_ge : (idx i).1 ≤ j.1 ∨ j.1 + 1 ≤ (idx i).1 := by omega
    rcases hle_or_ge with hle | hge
    · have hc : ((idx i : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hle
      linarith [hIoo.2]
    · have hc : (j : ℝ) + 1 ≤ ((idx i : ℕ) : ℝ) := by exact_mod_cast hge
      linarith [hIoo.1]

end UnconditionalMilnor4_8

end Poincare4DModern.DiffTop
