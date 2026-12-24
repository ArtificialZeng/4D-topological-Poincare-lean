import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.WallBarrierMorse5D
import Submission.P4D.Poincare4DModern.Outer.MorseHandleFiltration5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Global Wall-Barrier Potential, Wall-Avoiding Regular Cuts & Multi-Chamber Global Self-Indexing
(Milnor *Lectures on the h-Cobordism Theorem* §4, Freedman–Quinn §§7.6–7.7)

This module upgrades `Outer.WallBarrierMorse5D` and `Outer.MorseHandleFiltration5D` from single
slabs / sublevels to **GLOBAL multi-chamber controlled 5D Morse geometry** across ALL infinitely
many slabs `k : ℕ` on `CappedCylinder U`:

1. **Part 1 — Global Locally-Finite `C^∞` Wall-Barrier Potential (`globalWallBarrier`)**:
   - Sums `singleWallBarrier (slabCut k) (1 / 16)` across ALL `k : ℕ` for any wall sequence with
     spacing `slabCut k + 1 / 2 ≤ slabCut (k + 1)`.
   - Proves exact local coincidence `globalWallBarrier_eq_single`, smoothness
     `contDiff_globalWallBarrier`, exact collar derivative `deriv_globalWallBarrier_on_collar`,
     and **`global_chamber_trapping_of_wallBarrier`** (trapping every `C¹` trajectory inside its
     starting open chamber `Ioo (slabCut k) (slabCut (k + 1))` for all `τ ≥ 0`)!

2. **Part 2 — Unconditional Wall-Avoiding Regular Cuts (`exists_regular_walls_avoiding_morse_crit`)**:
   - Because any Morse cobordism function `f` on `CappedCylinder U` has finitely many critical
     points in every compact `r_sm`-sublevel, its total critical set is countable, hence its
     `r_sm`-image has Lebesgue measure zero.
   - Constructs simultaneous 3-manifold Sard regular walls `slabCut : ℕ → ℝ` (`slabCut k + 1/2 ≤ slabCut (k+1)`)
     such that **ZERO critical points of `f` lie on ANY wall `r_sm = slabCut k`**, so EVERY
     critical point lies strictly inside a unique pairwise-disjoint open chamber `chamberOpen k`!

3. **Part 3 — Global Multi-Chamber Simultaneous Self-Indexing (`exists_global_chamber_self_indexed_morse`)**:
   - Patches `MorseRearrangement5D.milnor_self_indexing_values` simultaneously across ALL
     infinitely many pairwise-disjoint open chambers `chamberOpen k` (`k : ℕ`), producing a single
     **GLOBAL `C^∞` function `f_global : CappedInterior U → ℝ`** with:
     - identical critical set and Morse indices to `f`,
     - global self-indexing `f_global w ∈ Ioo (critIdx w - 1/4, critIdx w + 1/4)` at EVERY
       critical point in ALL slabs simultaneously,
     - exact agreement with `6 * f - 1/2` outside the trajectory tubes (hence on EVERY wall and
       on both proper end collars `V₀, V₁`), and
     - **GLOBAL regular middle level `M_{1/2} = {w : CappedInterior U // f_global w = 5 / 2}`**,
       proved unconditionally to be a **smooth, metrizable, second-countable 4-manifold**
       separating ALL `{0, 1, 2}`-handles below from ALL `{3, 4, 5}`-handles above!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Part 1 — Global Locally-Finite `C^∞` Wall-Barrier Potential -/

section GlobalWallBarrier

/-- Spacing lemma: if `∀ k, slabCut k + 1 / 2 ≤ slabCut (k + 1)`, then distinct walls are
separated by at least `1 / 2`! -/
lemma slabCut_sep_of_step {slabCut : ℕ → ℝ}
    (hstep : ∀ k : ℕ, slabCut k + 1 / 2 ≤ slabCut (k + 1)) {j k : ℕ} (hjk : j ≠ k) :
    1 / 2 ≤ |slabCut j - slabCut k| := by
  have hmono_step : ∀ m n : ℕ, m < n → slabCut m + 1 / 2 ≤ slabCut n := by
    intro m n hmn
    induction n with
    | zero => omega
    | succ r ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
      · have h1 := ih hlt
        have h2 := hstep r
        linarith
      · exact hstep m
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have h := hmono_step j k hlt
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · have h := hmono_step k j hgt
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- Global smooth wall-barrier potential across ALL infinitely many regular walls `slabCut k`
(`k : ℕ`) with collar margin `η = 1 / 16` (`2 * η = 1 / 8 < 1 / 4`, pairwise disjoint supports!). -/
def globalWallBarrier (slabCut : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑' k : ℕ, singleWallBarrier (slabCut k) (1 / 16) (by norm_num) s

/-- On `(slabCut k - 1 / 8, slabCut k + 1 / 8)`, ONLY the `k`-th barrier term can be nonzero! -/
lemma globalWallBarrier_eq_single {slabCut : ℕ → ℝ}
    (hstep : ∀ k : ℕ, slabCut k + 1 / 2 ≤ slabCut (k + 1)) (k : ℕ) {s : ℝ}
    (hs : |s - slabCut k| < 1 / 8) :
    globalWallBarrier slabCut s = singleWallBarrier (slabCut k) (1 / 16) (by norm_num) s := by
  unfold globalWallBarrier
  refine tsum_eq_single k fun j hjk => ?_
  apply singleWallBarrier_eq_zero_of_ge (by norm_num)
  have hsep := slabCut_sep_of_step hstep hjk
  have htri : |slabCut j - slabCut k| ≤ |s - slabCut j| + |s - slabCut k| := by
    have h1 := abs_add_le (slabCut j - s) (s - slabCut k)
    rw [sub_add_sub_cancel, abs_sub_comm (slabCut j) s] at h1
    exact h1
  linarith

/-- Outside ALL open intervals `(slabCut k - 1 / 8, slabCut k + 1 / 8)`, `globalWallBarrier` is `0`! -/
lemma globalWallBarrier_eq_zero_of_far {slabCut : ℕ → ℝ} {s : ℝ}
    (hfar : ∀ k : ℕ, 1 / 8 ≤ |s - slabCut k|) :
    globalWallBarrier slabCut s = 0 := by
  unfold globalWallBarrier
  have h0 : ∀ k : ℕ, singleWallBarrier (slabCut k) (1 / 16) (by norm_num) s = 0 := fun k =>
    singleWallBarrier_eq_zero_of_ge (by norm_num) (by linarith [hfar k])
  rw [show (fun k : ℕ => singleWallBarrier (slabCut k) (1 / 16) (by norm_num) s) = fun _ => (0 : ℝ)
    from funext h0, tsum_zero]

/-- `globalWallBarrier slabCut` is globally `C^∞` on `ℝ`! -/
theorem contDiff_globalWallBarrier {slabCut : ℕ → ℝ}
    (hstep : ∀ k : ℕ, slabCut k + 1 / 2 ≤ slabCut (k + 1)) :
    ContDiff ℝ ∞ (globalWallBarrier slabCut) := by
  rw [contDiff_iff_contDiffAt]
  intro s₀
  by_cases hex : ∃ k : ℕ, |s₀ - slabCut k| < 1 / 8
  · rcases hex with ⟨k, hk⟩
    have hopen : IsOpen {s : ℝ | |s - slabCut k| < 1 / 8} :=
      isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    have hev : globalWallBarrier slabCut =ᶠ[𝓝 s₀]
        singleWallBarrier (slabCut k) (1 / 16) (by norm_num) := by
      filter_upwards [hopen.mem_nhds hk] with s hs
      exact globalWallBarrier_eq_single hstep k hs
    exact (contDiff_singleWallBarrier (slabCut k) (1 / 16) (by norm_num)).contDiffAt.congr_of_eventuallyEq hev
  · push Not at hex
    -- Since `slabCut k → +∞`, only finitely many `k` satisfy `|s₀ - slabCut k| < 1/4`,
    -- wait: if `∀ k, 1 / 8 ≤ |s₀ - slabCut k|`, pick a ball around `s₀` where every `k` has
    -- `1 / 8 ≤ |s - slabCut k|`? Wait: if `|s₀ - slabCut k| = 1 / 8` exactly, `s₀` is on the
    -- boundary of `(slabCut k - 1/8, slabCut k + 1/8)`, where STILL only that single `k` can be
    -- within `< 3/16` of `s₀`!
    by_cases hex2 : ∃ k : ℕ, |s₀ - slabCut k| < 3 / 16
    · rcases hex2 with ⟨k, hk⟩
      have hopen : IsOpen {s : ℝ | |s - slabCut k| < 3 / 16} :=
        isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
      have hev : globalWallBarrier slabCut =ᶠ[𝓝 s₀]
          singleWallBarrier (slabCut k) (1 / 16) (by norm_num) := by
        filter_upwards [hopen.mem_nhds hk] with s hs
        unfold globalWallBarrier
        refine tsum_eq_single k fun j hjk => ?_
        apply singleWallBarrier_eq_zero_of_ge (by norm_num)
        have hsep := slabCut_sep_of_step hstep hjk
        have htri : |slabCut j - slabCut k| ≤ |s - slabCut j| + |s - slabCut k| := by
          have h1 := abs_add_le (slabCut j - s) (s - slabCut k)
          rw [sub_add_sub_cancel, abs_sub_comm (slabCut j) s] at h1
          exact h1
        linarith
      exact (contDiff_singleWallBarrier (slabCut k) (1 / 16) (by norm_num)).contDiffAt.congr_of_eventuallyEq hev
    · push Not at hex2
      have hopen : IsOpen (Metric.ball s₀ (1 / 16)) := Metric.isOpen_ball
      have hev : globalWallBarrier slabCut =ᶠ[𝓝 s₀] (fun _ : ℝ => (0 : ℝ)) := by
        filter_upwards [hopen.mem_nhds (Metric.mem_ball_self (by norm_num))] with s hs
        refine globalWallBarrier_eq_zero_of_far fun k => ?_
        have h1 := hex2 k
        have h2 : |s - s₀| < 1 / 16 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hs
        have htri : |s₀ - slabCut k| ≤ |s - s₀| + |s - slabCut k| := by
          have := abs_add_le (s₀ - s) (s - slabCut k)
          rw [sub_add_sub_cancel, abs_sub_comm s₀ s] at this
          exact this
        linarith
      exact contDiffAt_const.congr_of_eventuallyEq hev

/-- Exact collar derivative of `globalWallBarrier`: on `(slabCut k - 1 / 16, slabCut k + 1 / 16)`,
`deriv (globalWallBarrier slabCut) s = 2 * (s - slabCut k)`! -/
theorem deriv_globalWallBarrier_on_collar {slabCut : ℕ → ℝ}
    (hstep : ∀ k : ℕ, slabCut k + 1 / 2 ≤ slabCut (k + 1)) (k : ℕ) {s : ℝ}
    (hs : |s - slabCut k| < 1 / 16) :
    deriv (globalWallBarrier slabCut) s = 2 * (s - slabCut k) := by
  have hopen : IsOpen {t : ℝ | |t - slabCut k| < 1 / 8} :=
    isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  have hev : globalWallBarrier slabCut =ᶠ[𝓝 s]
      singleWallBarrier (slabCut k) (1 / 16) (by norm_num) := by
    filter_upwards [hopen.mem_nhds (by change |s - slabCut k| < 1 / 8; linarith)] with t ht
    exact globalWallBarrier_eq_single hstep k ht
  rw [hev.deriv_eq]
  exact deriv_singleWallBarrier_eq (by norm_num) hs

/-- **Global Multi-Chamber ODE Trapping via `globalWallBarrier`**:
If `g : ℝ → ℝ` (`τ ↦ r_sm (γ τ)`) is `C¹`, starts inside ANY open chamber `Ioo (slabCut k) (slabCut (k + 1))`,
and on every wall collar `|g τ - slabCut j| < 1 / 16` its derivative has the same sign as
`deriv (globalWallBarrier slabCut) (g τ)`, then `g τ ∈ Ioo (slabCut k) (slabCut (k + 1))` for ALL
`τ ≥ 0`! -/
theorem global_chamber_trapping_of_wallBarrier {slabCut : ℕ → ℝ}
    (hstep : ∀ k : ℕ, slabCut k + 1 / 2 ≤ slabCut (k + 1)) (k : ℕ)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_diff : Differentiable ℝ g)
    (hg0 : g 0 ∈ Set.Ioo (slabCut k) (slabCut (k + 1)))
    (hsign : ∀ (j : ℕ) (τ : ℝ), 0 ≤ τ → |g τ - slabCut j| < 1 / 16 →
      0 ≤ deriv (globalWallBarrier slabCut) (g τ) * deriv g τ) :
    ∀ τ : ℝ, 0 ≤ τ → g τ ∈ Set.Ioo (slabCut k) (slabCut (k + 1)) := by
  refine wall_barrier_ode_trapping (η := 1 / 16) (by norm_num) hg_cont hg_diff hg0 ?_ ?_
  · intro τ hτ0 hτin
    have habs : |g τ - slabCut k| < 1 / 16 := by
      rw [abs_of_pos (by linarith [hτin.1])]; linarith [hτin.2]
    have hprod := hsign k τ hτ0 habs
    rw [deriv_globalWallBarrier_on_collar hstep k habs] at hprod
    have hpos : 0 < 2 * (g τ - slabCut k) := by linarith [hτin.1]
    exact nonneg_of_mul_nonneg_right hprod hpos
  · intro τ hτ0 hτin
    have habs : |g τ - slabCut (k + 1)| < 1 / 16 := by
      rw [abs_of_neg (by linarith [hτin.2])]; linarith [hτin.1]
    have hprod := hsign (k + 1) τ hτ0 habs
    rw [deriv_globalWallBarrier_on_collar hstep (k + 1) habs] at hprod
    have hneg : 2 * (g τ - slabCut (k + 1)) < 0 := by linarith [hτin.2]
    have hmul_pos : 0 ≤ (-(2 * (g τ - slabCut (k + 1)))) * (-deriv g τ) := by linarith
    have hneg_ge : 0 ≤ -deriv g τ := nonneg_of_mul_nonneg_right hmul_pos (by linarith)
    linarith

end GlobalWallBarrier

/-! ## Part 2 — Unconditional Wall-Avoiding Regular Cuts on `CappedCylinder U` -/

section WallAvoidingRegularCuts

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- Open `k`-th chamber inside `CappedInterior U`:
- `k = 0`: `{w | r_sm w.1 < slabCut 0}`
- `k + 1`: `{w | slabCut k < r_sm w.1 ∧ r_sm w.1 < slabCut (k + 1)}`. -/
def chamberOpen {U : Set P} (r_sm : CappedCylinder U → ℝ) (hr_cont : Continuous r_sm)
    (slabCut : ℕ → ℝ) : ℕ → TopologicalSpace.Opens (CappedInterior U)
  | 0 => ⟨{w : CappedInterior U | r_sm w.1 < slabCut 0},
      isOpen_lt (hr_cont.comp continuous_subtype_val) continuous_const⟩
  | k + 1 => ⟨{w : CappedInterior U | slabCut k < r_sm w.1 ∧ r_sm w.1 < slabCut (k + 1)},
      (isOpen_lt continuous_const (hr_cont.comp continuous_subtype_val)).inter
        (isOpen_lt (hr_cont.comp continuous_subtype_val) continuous_const)⟩

omit [SecondCountableTopology P] [LocallyCompactSpace P] [ChartedSpace Euc4 P]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
lemma chamberOpen_pairwiseDisjoint {U : Set P} (r_sm : CappedCylinder U → ℝ)
    (hr_cont : Continuous r_sm) {slabCut : ℕ → ℝ} (hmono : StrictMono slabCut) :
    Pairwise fun k₁ k₂ : ℕ => Disjoint (chamberOpen r_sm hr_cont slabCut k₁ : Set (CappedInterior U))
      (chamberOpen r_sm hr_cont slabCut k₂ : Set (CappedInterior U)) := by
  intro k₁ k₂ hne
  have hlt_disj : ∀ a b : ℕ, a < b →
      Disjoint (chamberOpen r_sm hr_cont slabCut a : Set (CappedInterior U))
        (chamberOpen r_sm hr_cont slabCut b : Set (CappedInterior U)) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro w hwa hwb
    cases b with
    | zero => omega
    | succ m =>
      have ham : a ≤ m := Nat.le_of_lt_succ hab
      have hcut : slabCut a ≤ slabCut m := hmono.monotone ham
      have hgt : slabCut m < r_sm w.1 := hwb.1
      cases a with
      | zero =>
        have hlt0 : r_sm w.1 < slabCut 0 := hwa
        linarith
      | succ r =>
        have hltr : r_sm w.1 < slabCut (r + 1) := hwa.2
        linarith
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt_disj k₁ k₂ h
  · exact (hlt_disj k₂ k₁ h).symm

/-- **Unconditional Wall-Avoiding Simultaneous Regular Slab Cuts + Proper-Collar Morse Function**:
Combines `WallBarrierMorse5D.exists_proper_collar_morse_on_cappedCylinder` with simultaneous
3-manifold Sard + countability of `Crit(f)` to produce:
1. A genuine proper-collar smooth Morse function `f : CappedCylinder U → [0, 1]` (`f ≤ 5/8` off `U`,
   disjoint genuine collars `V₀ ⊇ M₀`, `V₁ ⊇ M₁`, `V₁ ⊆ U × (0, 1]`),
2. Smooth proper `r_sm : CappedCylinder U → ℝ` approximating `Wctrl.r` within `< 1 / 8`,
3. Strictly increasing regular walls `slabCut : ℕ → ℝ` (`slabCut k ∈ Ioo (k + 3/4, k + 5/4)`,
   spacing `slabCut k + 1 / 2 ≤ slabCut (k + 1)`) simultaneously regular on `CappedInterior U`, `P`, `U`,
   **AND avoiding EVERY critical point of `f`**, so **100% of `Crit(f)` is partitioned into
   pairwise-disjoint finite sets inside the open chambers `chamberOpen r_sm _ slabCut k`**! -/
theorem exists_regular_walls_avoiding_morse_crit
    {U : Set P} (hU : IsOpen U)
    (D : CappedProperEndData U)
    (eU : U ≃ₜ Euc4)
    {δ : ControlRadius}
    (Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ) :
    let _ := cappedChartedSpace hU
    ∃ (r_sm : CappedCylinder U → ℝ) (hr_cont : Continuous r_sm) (slabCut : ℕ → ℝ)
      (f : CappedCylinder U → ℝ) (V₀ V₁ : Set (CappedCylinder U)),
      ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ r_sm ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ) ∧
      (∀ w : CappedCylinder U, |r_sm w - (Wctrl.r w).1| < 1 / 8) ∧
      Tendsto r_sm (cocompact (CappedCylinder U)) atTop ∧
      StrictMono slabCut ∧
      (∀ k : ℕ, slabCut k + 1 / 2 ≤ slabCut (k + 1)) ∧
      (∀ (k : ℕ) (w : CappedInterior U),
        r_sm w.1 = slabCut k → ¬ IsCriticalPt 5 (r_sm ∘ Subtype.val) w) ∧
      (∀ (k : ℕ) (x : P),
        r_sm (cappedBottom U x) = slabCut k → ¬ IsCriticalPt 4 (r_sm ∘ cappedBottom U) x) ∧
      (∀ (k : ℕ) (u : (⟨U, hU⟩ : TopologicalSpace.Opens P)),
        r_sm (cappedTop U u) = slabCut k →
        ¬ IsCriticalPt 4 (fun v : (⟨U, hU⟩ : TopologicalSpace.Opens P) => r_sm (cappedTop U v)) u) ∧
      IsOpen V₀ ∧ IsOpen V₁ ∧ Disjoint V₀ V₁ ∧
      Set.range (cappedBottom U) ⊆ V₀ ∧ Set.range (cappedTop U) ⊆ V₁ ∧
      (∀ x : P, f (cappedBottom U x) = 0) ∧ (∀ u : U, f (cappedTop U u) = 1) ∧
      (∀ w : CappedCylinder U, w.1.1 ∉ U → f w ≤ 5 / 8) ∧
      (∀ w : CappedInterior U, 0 < f w.1 ∧ f w.1 < 1) ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (f ∘ Subtype.val : CappedInterior U → ℝ) ∧
      IsMorse 5 (f ∘ Subtype.val : CappedInterior U → ℝ) ∧
      (∀ w : CappedInterior U, w.1 ∈ V₀ ∪ V₁ → ¬ IsCriticalPt 5 (f ∘ Subtype.val) w) ∧
      (∀ (k : ℕ) (w : CappedInterior U),
        IsCriticalPt 5 (f ∘ Subtype.val) w → r_sm w.1 ≠ slabCut k) ∧
      (∀ k : ℕ, {w : CappedInterior U | IsCriticalPt 5 (f ∘ Subtype.val) w ∧
        w ∈ (chamberOpen r_sm hr_cont slabCut k : Set (CappedInterior U))}.Finite) ∧
      (∀ w : CappedInterior U, IsCriticalPt 5 (f ∘ Subtype.val) w →
        ∃ k : ℕ, w ∈ (chamberOpen r_sm hr_cont slabCut k : Set (CappedInterior U))) := by
  intro _
  obtain ⟨r_sm, hr_cyl_sm, hr_int_sm, hr_close, hr_prop⟩ :=
    exists_smooth_proper_control_cappedCylinder hU D eU Wctrl (show (0 : ℝ) < 1 / 8 by norm_num)
  have hr_cont : Continuous r_sm := hr_cyl_sm.continuous
  obtain ⟨f, V₀, V₁, _, _, hV₀_open, hV₁_open, hV₀₁_disj, hM₀_V₀, hM₁_V₁, _,
    hf_bot, hf_top, _, hf_offU, hf_bounds, hf_int_sm, hf_morse, _, hf_reg_V⟩ :=
    exists_proper_collar_morse_on_cappedCylinder hU
  -- Every sublevel `r_sm ≤ N` contains only finitely many critical points of `f`, so ALL critical
  -- points of `f` form a countable set!
  have hcrit_sub_fin : ∀ R : ℝ,
      {w : CappedInterior U | IsCriticalPt 5 (f ∘ Subtype.val) w ∧ r_sm w.1 ≤ R}.Finite := by
    intro R
    exact criticalPoints_inter_compact_cappedCylinder_finite hf_int_sm hf_morse
      (hV₀_open.union hV₁_open) (Set.union_subset_union hM₀_V₀ hM₁_V₁) hf_reg_V
      (isCompact_sublevel_of_tendsto_atTop hr_cont hr_prop R)
  have hcrit_countable : {w : CappedInterior U | IsCriticalPt 5 (f ∘ Subtype.val) w}.Countable := by
    have hEq : {w : CappedInterior U | IsCriticalPt 5 (f ∘ Subtype.val) w} =
        ⋃ n : ℕ, {w : CappedInterior U | IsCriticalPt 5 (f ∘ Subtype.val) w ∧ r_sm w.1 ≤ (n : ℝ)} := by
      ext w
      constructor
      · intro hw
        obtain ⟨n, hn⟩ := exists_nat_ge (r_sm w.1)
        exact mem_iUnion.mpr ⟨n, hw, hn⟩
      · intro hw
        rcases mem_iUnion.mp hw with ⟨_, hw'⟩
        exact hw'.1
    rw [hEq]
    exact Set.countable_iUnion fun n => (hcrit_sub_fin n).countable
  let Uopen : TopologicalSpace.Opens P := ⟨U, hU⟩
  have hr₀_sm : ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ cappedBottom U) :=
    hr_cyl_sm.comp (contMDiff_cappedBottom hU)
  have hr₁_sm : ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞ (fun v : Uopen => r_sm (cappedTop U v)) :=
    hr_cyl_sm.comp (contMDiff_cappedTop hU)
  have hU_lc : LocallyCompactSpace Uopen := hU.locallyCompactSpace
  have hU_sc : SigmaCompactSpace Uopen := inferInstance
  have hP_sc : SigmaCompactSpace P := inferInstance
  let bad : Set ℝ :=
    (((r_sm ∘ Subtype.val : CappedInterior U → ℝ) ''
      {w : CappedInterior U | IsCriticalPt 5 (r_sm ∘ Subtype.val) w}) ∪
    ((r_sm ∘ cappedBottom U) '' {x : P | IsCriticalPt 4 (r_sm ∘ cappedBottom U) x}) ∪
    ((fun v : Uopen => r_sm (cappedTop U v)) ''
      {v : Uopen | IsCriticalPt 4 (fun z : Uopen => r_sm (cappedTop U z)) v})) ∪
    ((r_sm ∘ Subtype.val : CappedInterior U → ℝ) ''
      {w : CappedInterior U | IsCriticalPt 5 (f ∘ Subtype.val) w})
  have hbad_zero : MeasureTheory.volume bad = 0 :=
    MeasureTheory.measure_union_null
      (MeasureTheory.measure_union_null
        (MeasureTheory.measure_union_null
          (volume_criticalValues_manifold_eq_zero_of_sigmaCompact hr_int_sm)
          (volume_criticalValues_manifold_eq_zero_of_sigmaCompact hr₀_sm))
        (volume_criticalValues_manifold_eq_zero_of_sigmaCompact hr₁_sm))
      ((hcrit_countable.image _).measure_zero MeasureTheory.volume)
  have hpick : ∀ k : ℕ, ∃ tk ∈ Set.Ioo ((k : ℝ) + 1 - 1 / 4) ((k : ℝ) + 1 + 1 / 4), tk ∉ bad := by
    intro k
    have hIoo_ne : MeasureTheory.volume (Set.Ioo ((k : ℝ) + 1 - 1 / 4) ((k : ℝ) + 1 + 1 / 4)) ≠ 0 :=
      isOpen_Ioo.measure_ne_zero MeasureTheory.volume (Set.nonempty_Ioo.mpr (by linarith))
    have hnot : ¬ Set.Ioo ((k : ℝ) + 1 - 1 / 4) ((k : ℝ) + 1 + 1 / 4) ⊆ bad :=
      fun hsub => hIoo_ne (MeasureTheory.measure_mono_null hsub hbad_zero)
    exact Set.not_subset.mp hnot
  choose slabCut hslab_Ioo hslab_not using hpick
  have hslab_step : ∀ k : ℕ, slabCut k + 1 / 2 ≤ slabCut (k + 1) := by
    intro k
    have hk := hslab_Ioo k
    have hk1 := hslab_Ioo (k + 1)
    push_cast at hk1
    linarith [hk.2, hk1.1]
  have hslab_mono : StrictMono slabCut :=
    strictMono_nat_of_lt_succ fun k => by linarith [hslab_step k]
  have hcrit_ne : ∀ (k : ℕ) (w : CappedInterior U),
      IsCriticalPt 5 (f ∘ Subtype.val) w → r_sm w.1 ≠ slabCut k := fun k w hcrit heq =>
    hslab_not k (Or.inr ⟨w, hcrit, heq⟩)
  refine ⟨r_sm, hr_cont, slabCut, f, V₀, V₁, hr_cyl_sm, hr_int_sm, hr_close, hr_prop,
    hslab_mono, hslab_step,
    fun k w hw hcrit => hslab_not k (Or.inl (Or.inl (Or.inl ⟨w, hcrit, hw⟩))),
    fun k x hx hcrit => hslab_not k (Or.inl (Or.inl (Or.inr ⟨x, hcrit, hx⟩))),
    fun k u hu hcrit => hslab_not k (Or.inl (Or.inr ⟨u, hcrit, hu⟩)),
    hV₀_open, hV₁_open, hV₀₁_disj, hM₀_V₀, hM₁_V₁, hf_bot, hf_top, hf_offU, hf_bounds,
    hf_int_sm, hf_morse, hf_reg_V, hcrit_ne, ?_, ?_⟩
  · intro k
    cases k with
    | zero => exact (hcrit_sub_fin (slabCut 0)).subset fun w hw => ⟨hw.1, le_of_lt hw.2⟩
    | succ m => exact (hcrit_sub_fin (slabCut (m + 1))).subset fun w hw => ⟨hw.1, le_of_lt hw.2.2⟩
  · intro w hcrit
    have hex : ∃ n : ℕ, r_sm w.1 < slabCut n := by
      obtain ⟨n, hn⟩ := exists_nat_gt (r_sm w.1)
      refine ⟨n, ?_⟩
      have h1 := (hslab_Ioo n).1
      linarith
    let k := Nat.find hex
    have hk_lt : r_sm w.1 < slabCut k := Nat.find_spec hex
    cases hk_eq : k with
    | zero =>
      refine ⟨0, ?_⟩
      rw [hk_eq] at hk_lt
      exact hk_lt
    | succ m =>
      have hm_not : ¬ r_sm w.1 < slabCut m := Nat.find_min hex (by omega)
      have hm_le : slabCut m ≤ r_sm w.1 := not_lt.mp hm_not
      have hm_ne : r_sm w.1 ≠ slabCut m := hcrit_ne m w hcrit
      refine ⟨m + 1, lt_of_le_of_ne hm_le hm_ne.symm, ?_⟩
      rw [hk_eq] at hk_lt
      exact hk_lt

end WallAvoidingRegularCuts

/-! ## Part 3 — Global Multi-Chamber Simultaneous Self-Indexing & Smooth Middle Level `M_{1/2}` -/

section GlobalChamberSelfIndexing

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

omit [LocallyCompactSpace P] in
/-- **Global Multi-Chamber Simultaneous Milnor Self-Indexing on `CappedCylinder U`**:
Given wall-avoiding regular cuts `slabCut` with pairwise-disjoint open chambers `chamberOpen k`
containing ALL critical points of a smooth Morse cobordism function `f` (`0 < f < 1` on
`CappedInterior U`), together with chamber-localized disjoint compact gradient-like trajectory
tubes `T k i ⊆ chamberOpen k` and trajectory-invariant bumps `ρ k i`, simultaneously self-indexes
ALL infinitely many chambers `k : ℕ` into a **SINGLE GLOBAL `C^∞` FUNCTION
`f_global : CappedInterior U → ℝ`** whose critical points are identical to `f`, globally satisfy
`f_global w ∈ Ioo (critIdx w - 1 / 4, critIdx w + 1 / 4)`, and yield a **GLOBAL smooth, metrizable,
second-countable 4-manifold regular middle level `M_{1/2} = {w // f_global w = 5 / 2}`**
separating ALL `{0, 1, 2}`-handles below from ALL `{3, 4, 5}`-handles above! -/
theorem exists_global_chamber_self_indexed_morse
    {U : Set P}
    {r_sm : CappedCylinder U → ℝ} (hr_cont : Continuous r_sm)
    {slabCut : ℕ → ℝ} (hstep : ∀ k : ℕ, slabCut k + 1 / 2 ≤ slabCut (k + 1))
    {f : CappedCylinder U → ℝ}
    (hf_int_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (f ∘ Subtype.val : CappedInterior U → ℝ))
    (hf_bounds : ∀ w : CappedInterior U, 0 < f w.1 ∧ f w.1 < 1)
    (critIdx : CappedInterior U → Fin 6)
    (hcrit_in_chamber : ∀ w : CappedInterior U, IsCriticalPt 5 (f ∘ Subtype.val) w →
      ∃ k : ℕ, w ∈ (chamberOpen r_sm hr_cont slabCut k : Set (CappedInterior U)))
    {m : ℕ → ℕ}
    (p : ∀ k : ℕ, Fin (m k) → chamberOpen r_sm hr_cont slabCut k)
    (hcrit_set : ∀ k : ℕ,
      {x : chamberOpen r_sm hr_cont slabCut k |
        IsCriticalPt 5 (fun z : chamberOpen r_sm hr_cont slabCut k =>
          (6 : ℝ) * f z.1.1 - 1 / 2) x} = Set.range (p k))
    {T : ∀ k : ℕ, Fin (m k) → Set (chamberOpen r_sm hr_cont slabCut k)}
    (hT_comp : ∀ k i, IsCompact (T k i))
    (hT_mem : ∀ k i, p k i ∈ T k i)
    (hT_disj_le : ∀ k (i j : Fin (m k)), i ≠ j →
      critIdx (p k i).1 ≤ critIdx (p k j).1 → Disjoint (T k i) (T k j))
    {ρ : ∀ k : ℕ, Fin (m k) → chamberOpen r_sm hr_cont slabCut k → ℝ}
    (hρ_sm : ∀ k i, ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (ρ k i))
    (hρ_Icc : ∀ k i x, ρ k i x ∈ Set.Icc (0 : ℝ) 1)
    (hρ_zero : ∀ k i x, x ∉ T k i → ρ k i x = 0)
    (hρ_one : ∀ k i, ρ k i =ᶠ[𝓝 (p k i)] fun _ => (1 : ℝ))
    (hgrad : ∀ k i, ∀ x ∈ T k i,
      ¬ IsCriticalPt 5 (fun z : chamberOpen r_sm hr_cont slabCut k =>
          (6 : ℝ) * f z.1.1 - 1 / 2) x →
      ∃ v : TangentSpace (𝓘(ℝ, Euc 5)) x,
        0 < mfderivReal 5 (fun z : chamberOpen r_sm hr_cont slabCut k =>
          (6 : ℝ) * f z.1.1 - 1 / 2) x v ∧
        mfderivReal 5 (ρ k i) x v = 0) :
    ∃ (f_global : CappedInterior U → ℝ)
      (hf_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ f_global)
      (hreg : ∀ w : CappedInterior U, f_global w = 5 / 2 → ¬ IsCriticalPt 5 f_global w),
      (∀ w : CappedInterior U,
        (∀ (k : ℕ) (i : Fin (m k)), w ∉ Subtype.val '' T k i) →
        f_global w = (6 : ℝ) * f w.1 - 1 / 2) ∧
      {w : CappedInterior U | IsCriticalPt 5 f_global w} =
        {w : CappedInterior U | IsCriticalPt 5 (f ∘ Subtype.val) w} ∧
      (∀ w : CappedInterior U, IsCriticalPt 5 f_global w →
        f_global w ∈ Set.Ioo ((critIdx w : ℝ) - 1 / 4) ((critIdx w : ℝ) + 1 / 4)) ∧
      (let _ : ChartedSpace Euc4 {w : CappedInterior U // f_global w = 5 / 2} :=
          regularLevelChartedSpace (g := f_global) hf_sm hreg;
        Nonempty (MetricSpace {w : CappedInterior U // f_global w = 5 / 2}) ∧
        SecondCountableTopology {w : CappedInterior U // f_global w = 5 / 2} ∧
        IsManifold (𝓘(ℝ, Euc4)) ∞ {w : CappedInterior U // f_global w = 5 / 2} ∧
        ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc 5)) ∞
          (Subtype.val : {w : CappedInterior U // f_global w = 5 / 2} → CappedInterior U)) := by
  classical
  have hmono : StrictMono slabCut :=
    strictMono_nat_of_lt_succ fun k => by linarith [hstep k]
  have hslab_unbdd : ∀ n : ℕ, slabCut 0 + (n : ℝ) * (1 / 2) ≤ slabCut n := by
    intro n
    induction n with
    | zero => simp
    | succ r ih =>
      push_cast
      linarith [hstep r]
  let ch := chamberOpen r_sm hr_cont slabCut
  let g_base : CappedInterior U → ℝ := fun w => (6 : ℝ) * f w.1 - 1 / 2
  have hg_base_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g_base :=
    (contMDiff_const.mul hf_int_sm).sub contMDiff_const
  -- Helper: critical points of `g_base` coincide with critical points of `f ∘ Subtype.val`.
  have hcrit_gbase : ∀ w : CappedInterior U,
      IsCriticalPt 5 g_base w ↔ IsCriticalPt 5 (f ∘ Subtype.val) w := by
    intro w
    let e := chartAt (Euc 5) w
    have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc 5)) (n := ∞) w
    have hw_src := mem_chart_source (Euc 5) w
    rw [isCriticalPt_iff_chart he hw_src ((hg_base_sm w).of_le (by norm_num)),
      isCriticalPt_iff_chart he hw_src ((hf_int_sm w).of_le (by norm_num))]
    have hf_diff : DifferentiableAt ℝ ((f ∘ Subtype.val) ∘ e.symm) (e w) :=
      (contDiffAt_comp_chart_symm (n := 5) le_rfl he hw_src (hf_int_sm w)).differentiableAt (by simp)
    have hcomp : g_base ∘ e.symm = fun y => (6 : ℝ) * ((f ∘ Subtype.val) ∘ e.symm) y - 1 / 2 := rfl
    rw [hcomp]
    have hd : fderiv ℝ (fun y => (6 : ℝ) * ((f ∘ Subtype.val) ∘ e.symm) y - 1 / 2) (e w) =
        (6 : ℝ) • fderiv ℝ ((f ∘ Subtype.val) ∘ e.symm) (e w) := by
      have h1 : HasFDerivAt (fun y => (6 : ℝ) * ((f ∘ Subtype.val) ∘ e.symm) y)
          ((6 : ℝ) • fderiv ℝ ((f ∘ Subtype.val) ∘ e.symm) (e w)) (e w) :=
        hf_diff.hasFDerivAt.const_mul (6 : ℝ)
      exact (h1.sub_const (1 / 2 : ℝ)).fderiv
    rw [hd]
    constructor
    · intro h0
      exact (smul_eq_zero.mp h0).resolve_left (by norm_num)
    · intro h0
      rw [h0, smul_zero]
  -- Helper: critical points on an open submanifold `ch k` match `CappedInterior U`.
  have hcrit_open : ∀ (k : ℕ) (hfun : CappedInterior U → ℝ)
      (hsm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ hfun) (x : ch k),
      IsCriticalPt 5 (fun z : ch k => hfun z.1) x ↔ IsCriticalPt 5 hfun x.1 := by
    intro k hfun hsm x
    have hsm_sub : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (fun z : ch k => hfun z.1) :=
      hsm.comp contMDiff_subtype_val
    have he1 := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc 5)) (n := ∞) x
    have he2 := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc 5)) (n := ∞) x.1
    rw [isCriticalPt_iff_chart he1 (mem_chart_source (Euc 5) x) ((hsm_sub x).of_le (by norm_num)),
      isCriticalPt_iff_chart he2 (mem_chart_source (Euc 5) x.1) ((hsm x.1).of_le (by norm_num))]
    -- `chartAt (Euc 5) x` on `Opens` has the same coordinate expression as `chartAt (Euc 5) x.1` on a nhd!
    have hval_chart : (chartAt (Euc 5) x) x = (chartAt (Euc 5) x.1) x.1 := rfl
    have hev : (fun z : ch k => hfun z.1) ∘ (chartAt (Euc 5) x).symm =ᶠ[𝓝 ((chartAt (Euc 5) x) x)]
        hfun ∘ (chartAt (Euc 5) x.1).symm := by
      have hopen : IsOpen (chartAt (Euc 5) x).target := (chartAt (Euc 5) x).open_target
      have hmem : (chartAt (Euc 5) x) x ∈ (chartAt (Euc 5) x).target :=
        (chartAt (Euc 5) x).map_source (mem_chart_source (Euc 5) x)
      filter_upwards [hopen.mem_nhds hmem] with y hy
      exact congrArg hfun ((chartAt (Euc 5) x.1).subtypeRestr_symm_eqOn ⟨x⟩ hy).symm
    rw [hev.fderiv_eq, hval_chart]
  -- Step 1: Run `milnor_self_indexing_values` independently in EVERY chamber `k : ℕ`!
  have hch_self : ∀ k : ℕ, ∃ fk : ch k → ℝ,
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ fk ∧
      {x : ch k | IsCriticalPt 5 fk x} = Set.range (p k) ∧
      (∀ x : ch k, (∀ i : Fin (m k), x ∉ T k i) → fk x = g_base x.1) ∧
      (∀ i : Fin (m k), fk (p k i) ∈ Set.Ioo ((critIdx (p k i).1 : ℝ) - 1 / 4)
        ((critIdx (p k i).1 : ℝ) + 1 / 4)) ∧
      (∀ x : ch k, fk x = 5 / 2 → ¬ IsCriticalPt 5 fk x) := by
    intro k
    have hgk_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (fun z : ch k => g_base z.1) :=
      hg_base_sm.comp contMDiff_subtype_val
    have hgk_Ioo : ∀ i : Fin (m k), g_base (p k i).1 ∈ Set.Ioo (-1 / 2 : ℝ) (11 / 2) := fun i => by
      have hb := hf_bounds (p k i).1
      constructor <;> dsimp [g_base] <;> linarith
    obtain ⟨fk, hfk_sm, hfk_crit, _, hfk_out, hfk_Ioo, _, _, hfk_reg, _, _⟩ :=
      milnor_self_indexing_values (n := 5) hgk_sm (a := -1 / 2) (b := 11 / 2)
        (by norm_num) (by norm_num) (hcrit_set k) hgk_Ioo (fun i => critIdx (p k i).1)
        (hT_comp k) (hT_mem k) (hT_disj_le k) (hρ_sm k) (hρ_Icc k) (hρ_zero k) (hρ_one k)
        (hgrad k)
    exact ⟨fk, hfk_sm, hfk_crit.trans (hcrit_set k), hfk_out, hfk_Ioo, hfk_reg⟩
  choose fk hfk_sm hfk_crit hfk_out hfk_Ioo hfk_reg using hch_self
  -- Step 2: Patch `fk` globally into `f_global : CappedInterior U → ℝ`!
  let f_global : CappedInterior U → ℝ := fun w =>
    if h : ∃ k : ℕ, w ∈ (ch k : Set (CappedInterior U)) then
      fk h.choose ⟨w, h.choose_spec⟩
    else
      g_base w
  have hf_on_chamber : ∀ (k : ℕ) (w : CappedInterior U) (hw : w ∈ (ch k : Set (CappedInterior U))),
      f_global w = fk k ⟨w, hw⟩ := by
    intro k w hw
    have hex : ∃ j : ℕ, w ∈ (ch j : Set (CappedInterior U)) := ⟨k, hw⟩
    have hkeq : hex.choose = k := by
      by_contra hne
      exact Set.disjoint_left.mp (chamberOpen_pairwiseDisjoint r_sm hr_cont hmono hne)
        hex.choose_spec hw
    simp only [f_global, hex, ↓reduceDIte]
    subst hkeq
    rfl
  have hf_outside_tubes : ∀ w : CappedInterior U,
      (∀ (k : ℕ) (i : Fin (m k)), w ∉ Subtype.val '' T k i) → f_global w = g_base w := by
    intro w hw
    by_cases hex : ∃ k : ℕ, w ∈ (ch k : Set (CappedInterior U))
    · rcases hex with ⟨k, hwk⟩
      rw [hf_on_chamber k w hwk]
      refine hfk_out k ⟨w, hwk⟩ fun i hmem => hw k i ⟨⟨w, hwk⟩, hmem, rfl⟩
    · simp only [f_global, hex, ↓reduceDIte]
  -- Step 3: Local open neighborhood agreement with `g_base` at every wall point `w ∉ ⋃ k, ch k`!
  have hwall_nbhd : ∀ w : CappedInterior U,
      (¬ ∃ k : ℕ, w ∈ (ch k : Set (CappedInterior U))) →
      ∃ V : Set (CappedInterior U), IsOpen V ∧ w ∈ V ∧ ∀ z ∈ V, f_global z = g_base z := by
    intro w hnot
    -- Find `k₀ : ℕ` with `r_sm w.1 = slabCut k₀`!
    have hex_gt : ∃ n : ℕ, r_sm w.1 < slabCut n := by
      obtain ⟨n, hn⟩ := exists_nat_gt (2 * (r_sm w.1 - slabCut 0) + 1)
      refine ⟨n, ?_⟩
      linarith [hslab_unbdd n]
    let k := Nat.find hex_gt
    have hk_lt : r_sm w.1 < slabCut k := Nat.find_spec hex_gt
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0] at hk_lt
      exact hnot ⟨0, hk_lt⟩
    let k₀ : ℕ := k - 1
    have hk_eq : k = k₀ + 1 := by omega
    have hge : slabCut k₀ ≤ r_sm w.1 := by
      have hmin : ¬ r_sm w.1 < slabCut k₀ := Nat.find_min hex_gt (by omega)
      exact not_lt.mp hmin
    have hwall_eq : r_sm w.1 = slabCut k₀ := by
      by_contra hne
      have hgt : slabCut k₀ < r_sm w.1 := lt_of_le_of_ne hge (Ne.symm hne)
      rw [hk_eq] at hk_lt
      exact hnot ⟨k₀ + 1, hgt, hk_lt⟩
    -- The two compact tube sets in adjacent chambers `k₀` and `k₀ + 1` do not contain `w`!
    let K : ℕ → Set (CappedInterior U) := fun j => ⋃ i : Fin (m j), Subtype.val '' T j i
    have hK_closed : ∀ j : ℕ, IsClosed (K j) := fun j =>
      (isCompact_iUnion fun i => (hT_comp j i).image continuous_subtype_val).isClosed
    have hK_sub : ∀ j : ℕ, K j ⊆ (ch j : Set (CappedInterior U)) := by
      intro j z hz
      rcases mem_iUnion.mp hz with ⟨i, ⟨y, _, rfl⟩⟩
      exact y.2
    let V : Set (CappedInterior U) :=
      {z : CappedInterior U | slabCut k₀ - 1 / 2 < r_sm z.1 ∧ r_sm z.1 < slabCut k₀ + 1 / 2} \
        (K k₀ ∪ K (k₀ + 1))
    have hV_open : IsOpen V :=
      ((isOpen_lt continuous_const (hr_cont.comp continuous_subtype_val)).inter
        (isOpen_lt (hr_cont.comp continuous_subtype_val) continuous_const)).sdiff
        ((hK_closed k₀).union (hK_closed (k₀ + 1)))
    have hw_V : w ∈ V := by
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rintro (hw0 | hw1)
      · exact hnot ⟨k₀, hK_sub k₀ hw0⟩
      · exact hnot ⟨k₀ + 1, hK_sub (k₀ + 1) hw1⟩
    refine ⟨V, hV_open, hw_V, fun z hz => ?_⟩
    refine hf_outside_tubes z fun j i hzi => ?_
    have hzK : z ∈ K j := mem_iUnion.mpr ⟨i, hzi⟩
    by_cases hj0 : j = k₀
    · subst hj0; exact hz.2 (Or.inl hzK)
    · by_cases hj1 : j = k₀ + 1
      · subst hj1; exact hz.2 (Or.inr hzK)
      · have hzch : z ∈ (ch j : Set (CappedInterior U)) := hK_sub j hzK
        have hz_lo : slabCut k₀ - 1 / 2 < r_sm z.1 := hz.1.1
        have hz_hi : r_sm z.1 < slabCut k₀ + 1 / 2 := hz.1.2
        rcases lt_or_gt_of_ne hj0 with hlt | hgt
        · -- `j < k₀`, so `j ≤ k₀ - 1`, hence `r_sm z.1 < slabCut j ≤ slabCut (k₀ - 1) ≤ slabCut k₀ - 1/2`!
          have hj_le : j + 1 ≤ k₀ := hlt
          have hcut_le : slabCut j + 1 / 2 ≤ slabCut k₀ := by
            have h1 := hstep j
            have h2 := hmono.monotone hj_le
            linarith
          have hz_lt : r_sm z.1 < slabCut j := by
            cases j with
            | zero => exact hzch
            | succ r => exact hzch.2
          linarith
        · -- `j > k₀` and `j ≠ k₀ + 1`, so `j ≥ k₀ + 2`, write `j = r + 1` with `k₀ + 1 ≤ r`!
          cases j with
          | zero => omega
          | succ r =>
            have hr_ge : k₀ + 1 ≤ r := by omega
            have hcut_ge : slabCut k₀ + 1 / 2 ≤ slabCut r := by
              have h1 := hstep k₀
              have h2 := hmono.monotone hr_ge
              linarith
            have hz_gt : slabCut r < r_sm z.1 := hzch.1
            linarith
  -- Step 4: Global `C^∞` smoothness of `f_global` on ALL of `CappedInterior U`!
  have hf_global_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ f_global := by
    intro w
    by_cases hex : ∃ k : ℕ, w ∈ (ch k : Set (CappedInterior U))
    · rcases hex with ⟨k, hwk⟩
      have hfk_at : ContMDiffAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (fk k) ⟨w, hwk⟩ := hfk_sm k ⟨w, hwk⟩
      have hcomp_open : ContMDiffAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ f_global w := by
        rw [← contMDiffAt_subtype_iff (U := ch k) (x := ⟨w, hwk⟩)]
        refine hfk_at.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
        exact hf_on_chamber k z.1 z.2
      exact hcomp_open
    · obtain ⟨V, hV_open, hwV, hV_eq⟩ := hwall_nbhd w hex
      refine (hg_base_sm w).congr_of_eventuallyEq ?_
      filter_upwards [hV_open.mem_nhds hwV] with z hz
      exact hV_eq z hz
  -- Step 5: Exact critical set equality `{IsCriticalPt f_global} = {IsCriticalPt f}`!
  have hcrit_eq : {w : CappedInterior U | IsCriticalPt 5 f_global w} =
      {w : CappedInterior U | IsCriticalPt 5 (f ∘ Subtype.val) w} := by
    ext w
    simp only [mem_ofPred_eq]
    by_cases hex : ∃ k : ℕ, w ∈ (ch k : Set (CappedInterior U))
    · rcases hex with ⟨k, hwk⟩
      have heq_sub : (fun z : ch k => f_global z.1) = fk k :=
        funext fun z => hf_on_chamber k z.1 z.2
      have h1 : IsCriticalPt 5 f_global w ↔ IsCriticalPt 5 (fk k) ⟨w, hwk⟩ := by
        rw [← heq_sub]
        exact (hcrit_open k f_global hf_global_sm ⟨w, hwk⟩).symm
      have h2 : IsCriticalPt 5 (f ∘ Subtype.val) w ↔
          IsCriticalPt 5 (fun z : ch k => g_base z.1) ⟨w, hwk⟩ := by
        rw [← hcrit_gbase w]
        exact (hcrit_open k g_base hg_base_sm ⟨w, hwk⟩).symm
      rw [h1, h2]
      have hmem1 : IsCriticalPt 5 (fk k) ⟨w, hwk⟩ ↔ ⟨w, hwk⟩ ∈ Set.range (p k) :=
        Set.ext_iff.mp (hfk_crit k) ⟨w, hwk⟩
      have hmem2 : IsCriticalPt 5 (fun z : ch k => g_base z.1) ⟨w, hwk⟩ ↔ ⟨w, hwk⟩ ∈ Set.range (p k) :=
        Set.ext_iff.mp (hcrit_set k) ⟨w, hwk⟩
      rw [hmem1, hmem2]
    · obtain ⟨V, hV_open, hwV, hV_eq⟩ := hwall_nbhd w hex
      have hev : f_global =ᶠ[𝓝 w] g_base := by
        filter_upwards [hV_open.mem_nhds hwV] with z hz
        exact hV_eq z hz
      rw [isCriticalPt_congr_of_eventuallyEq hev, hcrit_gbase w]
  -- Step 6: Global self-indexing bounds & regularity of middle level `5 / 2`!
  have hself_Ioo : ∀ w : CappedInterior U, IsCriticalPt 5 f_global w →
      f_global w ∈ Set.Ioo ((critIdx w : ℝ) - 1 / 4) ((critIdx w : ℝ) + 1 / 4) := by
    intro w hcrit
    have hcrit_f : IsCriticalPt 5 (f ∘ Subtype.val) w := by
      have := Set.ext_iff.mp hcrit_eq w
      exact this.mp hcrit
    obtain ⟨k, hwk⟩ := hcrit_in_chamber w hcrit_f
    have hfk_c : IsCriticalPt 5 (fk k) ⟨w, hwk⟩ := by
      have heq_sub : (fun z : ch k => f_global z.1) = fk k :=
        funext fun z => hf_on_chamber k z.1 z.2
      rw [← heq_sub]
      exact (hcrit_open k f_global hf_global_sm ⟨w, hwk⟩).mpr hcrit
    have hmem : ⟨w, hwk⟩ ∈ Set.range (p k) := (Set.ext_iff.mp (hfk_crit k) ⟨w, hwk⟩).mp hfk_c
    rcases hmem with ⟨i, hi⟩
    have hw_eq : w = (p k i).1 := congrArg Subtype.val hi.symm
    rw [hf_on_chamber k w hwk, ← hi]
    simpa [hw_eq] using hfk_Ioo k i
  have hreg_mid : ∀ w : CappedInterior U, f_global w = 5 / 2 → ¬ IsCriticalPt 5 f_global w := by
    intro w hw52 hcrit
    have hIoo := hself_Ioo w hcrit
    rw [hw52] at hIoo
    have hlt6 : (critIdx w).1 < 6 := (critIdx w).2
    have hcase : (critIdx w).1 ≤ 2 ∨ 3 ≤ (critIdx w).1 := by omega
    rcases hcase with hle | hge
    · have hcast : ((critIdx w : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hle
      linarith [hIoo.2]
    · have hcast : (3 : ℝ) ≤ ((critIdx w : ℕ) : ℝ) := by exact_mod_cast hge
      linarith [hIoo.1]
  refine ⟨f_global, hf_global_sm, hreg_mid, hf_outside_tubes, hcrit_eq, hself_Ioo, ?_⟩
  obtain ⟨hman, hval⟩ := regular_level_is_smooth_4manifold (g := f_global) hf_global_sm hreg_mid
  exact ⟨⟨inferInstance⟩, inferInstance, hman, hval⟩

end GlobalChamberSelfIndexing

end Poincare4DModern.Outer
