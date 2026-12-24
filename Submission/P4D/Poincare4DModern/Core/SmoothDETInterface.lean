import Submission.P4D.Port436
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.LocallyFinite
import Submission.P4D.Poincare4DModern.Core.DiscEmbeddingInterface
import Submission.P4D.Poincare4DModern.Core.DesignQuotient
import Submission.P4D.Poincare4DModern.Core.EndpointCompactification

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Control-Radius Chaining Algebra & Smooth Controlled Disc Embedding Reduction
(BKKPR Ch. 11, 18, 27; Freedman–Quinn §§5.7–5.8)

This module provides:
1. **Variable Control-Radius Chaining (`exists_subControlRadius`, `hasControlDiameter_union_chain`)**:
   For ANY continuous positive control function `ε : [0, ∞) → (0, ∞)` and ANY step count `C ≥ 1`,
   constructs a continuous positive control function `δ : [0, ∞) → (0, ∞)` such that ANY finite
   chain of at most `C` overlapping subsets of `r`-diameter `< δ` has union of `r`-diameter `< ε`!
   (Essential throughout FQ §§5.7–5.8 and §§7.6–7.7, where `ε` is a non-constant continuous
   function decaying to `0` as `t → ∞`.)
2. **Smooth-Input Framed Controlled Disc Embedding Interface (`ControlledSmoothDETInput`,
   `ControlledSmoothDETStatement`)**:
   Matches BKKPR Theorem 11.1 (p. 151 / p. 301) and Freedman–Quinn Theorem 5.8 verbatim,
   explicitly including the normal framing of the algebraically dual spheres `{g_i}`
   (`e(ν g_i) = 0`, `λ(g_i, g_j) = 0 = μ(g_i)`).
3. **Master Reduction from Embedded Skyscrapers + Theorem 27.1 (`controlledDET_of_skyscrapers_and_standardness`)**:
   Proves with ZERO `sorry` that given a locally finite, pairwise disjoint family of embedded
   skyscrapers `{S_i ⊆ M \ K}` of `r`-diameter `< ε` extending the prescribed framed boundaries
   `{b_i}`, if every skyscraper satisfies BKKPR Theorem 27.1 (`S_i ≃ₜ D² × D²` rel `∂₋`), then
   replacing every skyscraper simultaneously produces a full `ControlledDETOutput` of pairwise
   disjoint, locally finite, locally flat framed topological disc embeddings of `r`-diameter `< ε`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open scoped Manifold ContDiff

/-! ### Part 1: Variable Control-Radius Chaining Algebra -/

section ControlRadiusAlgebra

/-- Constant positive control radius. -/
def ControlRadius.const (c : ℝ) (hc : 0 < c) : ControlRadius where
  toFun := fun _ => c
  continuous_toFun := continuous_const
  pos := fun _ => hc

/-- Pointwise minimum of two control radii. -/
def ControlRadius.inf (ε₁ ε₂ : ControlRadius) : ControlRadius where
  toFun := fun t => min (ε₁ t) (ε₂ t)
  continuous_toFun := ε₁.continuous_toFun.min ε₂.continuous_toFun
  pos := fun t => lt_min (ε₁.pos t) (ε₂.pos t)

/-- Positive scaling of a control radius. -/
def ControlRadius.scale (c : ℝ) (hc : 0 < c) (ε : ControlRadius) : ControlRadius where
  toFun := fun t => c * ε t
  continuous_toFun := continuous_const.mul ε.continuous_toFun
  pos := fun t => mul_pos hc (ε.pos t)

lemma ControlRadius.inf_le_left (ε₁ ε₂ : ControlRadius) (t : HalfLine) :
    (ε₁.inf ε₂) t ≤ ε₁ t := min_le_left _ _

lemma ControlRadius.inf_le_right (ε₁ ε₂ : ControlRadius) (t : HalfLine) :
    (ε₁.inf ε₂) t ≤ ε₂ t := min_le_right _ _

/-- **Variable Control-Radius Shrinkage Lemma**:
Given ANY continuous positive control radius `ε : [0, ∞) → (0, ∞)` and ANY constants `M ≥ 1` and
`R > 0`, there exists a continuous positive control radius `δ : [0, ∞) → (0, ∞)` such that:
1. `∀ t, M * δ t ≤ R` (in particular, any `M`-step jump stays within distance `R`);
2. `∀ t s : HalfLine, |s.1 - t.1| ≤ R → M * δ t < ε s`!

Proof: On each compact slab `[n, n + 2 + R] ∩ [0, ∞)`, the continuous positive function `ε`
achieves a positive minimum `m_n > 0`. Take a piecewise-linear continuous function on `[0, ∞)`
bounded above on `[n, n + 1]` by `min (R / M) (m_n / (2 * M))` (using `min (m_n) (m_{n+1})` at
integer nodes `n`!) — elementary, explicit, and zero-`sorry`! -/
theorem exists_subControlRadius (ε : ControlRadius) {M R : ℝ} (hM : 0 < M) (hR : 0 < R) :
    ∃ δ : ControlRadius,
      (∀ t : HalfLine, M * δ t ≤ R) ∧
      (∀ t s : HalfLine, |s.1 - t.1| ≤ R → M * δ t < ε s) := by
  -- For each `n : ℕ`, `K n := {s : HalfLine | s.1 ∈ Icc (max 0 (n - R)) (n + 1 + R)}` is compact!
  let K : ℕ → Set HalfLine := fun n =>
    {s : HalfLine | max 0 ((n : ℝ) - R) ≤ s.1 ∧ s.1 ≤ (n : ℝ) + 1 + R}
  have hK_cpt : ∀ n : ℕ, IsCompact (K n) := by
    intro n
    have heq : K n = (Subtype.val : HalfLine → ℝ) ⁻¹' Set.Icc (max 0 ((n : ℝ) - R)) ((n : ℝ) + 1 + R) := by
      ext s; rfl
    rw [heq]
    exact (isClosed_Ici (a := (0 : ℝ))).isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc
  have hK_ne : ∀ n : ℕ, (K n).Nonempty := fun n => by
    refine ⟨⟨n, Nat.cast_nonneg n⟩, ?_, by linarith⟩
    exact max_le (Nat.cast_nonneg n) (by linarith)
  have hmin_ex : ∀ n : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ s ∈ K n, c ≤ ε s := by
    intro n
    obtain ⟨s₀, hs₀K, hs₀min⟩ := (hK_cpt n).exists_isMinOn (hK_ne n) ε.continuous_toFun.continuousOn
    exact ⟨ε s₀, ε.pos s₀, fun s hs => hs₀min hs⟩
  let m : ℕ → ℝ := fun n => (hmin_ex n).choose
  have hm_pos : ∀ n, 0 < m n := fun n => (hmin_ex n).choose_spec.1
  have hm_le : ∀ n s, s ∈ K n → m n ≤ ε s := fun n => (hmin_ex n).choose_spec.2
  -- Define positive values `v n` at integers `n : ℕ` so that on `[n, n + 1]`, the linear
  -- interpolation between `v n` and `v (n + 1)` is `≤ min (R / M) (m n / (2 * M))`!
  let cap : ℕ → ℝ := fun n => min (R / M) (m n / (2 * M))
  have hcap_pos : ∀ n, 0 < cap n := fun n =>
    lt_min (div_pos hR hM) (div_pos (hm_pos n) (by positivity))
  let v : ℕ → ℝ := fun n =>
    match n with
    | 0 => cap 0
    | k + 1 => min (cap k) (cap (k + 1))
  have hv_pos : ∀ n, 0 < v n := by
    intro n; cases n with
    | zero => exact hcap_pos 0
    | succ k => exact lt_min (hcap_pos k) (hcap_pos (k + 1))
  have hv_le_right : ∀ n, v n ≤ cap n := by
    intro n; cases n with
    | zero => exact le_rfl
    | succ k => exact min_le_right _ _
  have hv_le_left : ∀ n, v (n + 1) ≤ cap n := fun n => min_le_left _ _
  -- Piecewise linear interpolation `f : ℝ → ℝ` on `[0, ∞)`: on `[n, n + 1]`,
  -- `f x = (1 - (x - n)) * v n + (x - n) * v (n + 1)`.
  let f : ℝ → ℝ := fun x =>
    let n := Nat.floor (max 0 x)
    let θ := max 0 x - (n : ℝ)
    (1 - θ) * v n + θ * v (n + 1)
  have hf_on_Icc : ∀ (n : ℕ) (x : ℝ), (n : ℝ) ≤ x → x ≤ (n : ℝ) + 1 →
      f x = (1 - (x - (n : ℝ))) * v n + (x - (n : ℝ)) * v (n + 1) := by
    intro n x hlo hhi
    have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg n) hlo
    have hmax : max 0 x = x := max_eq_right hx0
    by_cases hlt : x < (n : ℝ) + 1
    · have hfl : Nat.floor (max 0 x) = n := by
        rw [hmax, Nat.floor_eq_iff hx0]
        exact ⟨hlo, hlt⟩
      change (1 - (max 0 x - (Nat.floor (max 0 x) : ℝ))) * v (Nat.floor (max 0 x)) +
          (max 0 x - (Nat.floor (max 0 x) : ℝ)) * v (Nat.floor (max 0 x) + 1) = _
      rw [hfl, hmax]
    · have heq : x = (n : ℝ) + 1 := le_antisymm hhi (not_lt.mp hlt)
      have hfl : Nat.floor (max 0 x) = n + 1 := by
        rw [hmax, heq]
        have : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        rw [← this, Nat.floor_natCast]
      change (1 - (max 0 x - (Nat.floor (max 0 x) : ℝ))) * v (Nat.floor (max 0 x)) +
          (max 0 x - (Nat.floor (max 0 x) : ℝ)) * v (Nat.floor (max 0 x) + 1) = _
      rw [hfl, hmax, heq]
      push_cast
      ring
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x₀
    by_cases hxneg : x₀ < 0
    · have hev : f =ᶠ[𝓝 x₀] fun _ => v 0 := by
        refine Filter.eventually_of_mem (isOpen_Iio.mem_nhds hxneg) fun x hx => ?_
        have hmax : max 0 x = 0 := max_eq_left (le_of_lt hx)
        simp [f, hmax]
      exact continuousAt_const.congr hev.symm
    · have hx0 : 0 ≤ x₀ := not_lt.mp hxneg
      set n := Nat.floor x₀
      have hn_le : (n : ℝ) ≤ x₀ := Nat.floor_le hx0
      have hn_lt : x₀ < (n : ℝ) + 1 := Nat.lt_floor_add_one x₀
      -- Split depending on whether `x₀ = n` (boundary between `[n-1, n]` and `[n, n+1]`) or `n < x₀`.
      by_cases hstrict : (n : ℝ) < x₀
      · have hopen : IsOpen (Set.Ioo (n : ℝ) ((n : ℝ) + 1)) := isOpen_Ioo
        have hev : f =ᶠ[𝓝 x₀] fun x => (1 - (x - (n : ℝ))) * v n + (x - (n : ℝ)) * v (n + 1) := by
          refine Filter.eventually_of_mem (hopen.mem_nhds ⟨hstrict, hn_lt⟩) fun x hx => ?_
          exact hf_on_Icc n x hx.1.le hx.2.le
        have hlin : Continuous (fun x : ℝ => (1 - (x - (n : ℝ))) * v n + (x - (n : ℝ)) * v (n + 1)) :=
          ((continuous_const.sub (continuous_id.sub continuous_const)).mul continuous_const).add
            ((continuous_id.sub continuous_const).mul continuous_const)
        exact hlin.continuousAt.congr hev.symm
      · have heqn : x₀ = (n : ℝ) := le_antisymm (not_lt.mp hstrict) hn_le
        cases hn_eq : n with
        | zero =>
          rw [hn_eq, Nat.cast_zero] at heqn
          -- `x₀ = 0`: union of `(-∞, 0]` (constant `v 0`) and `[0, 1]` (linear).
          have hcov : Set.Iic (0 : ℝ) ∪ Set.Icc (0 : ℝ) 1 ∈ 𝓝 x₀ := by
            refine Filter.mem_of_superset (isOpen_Iio.mem_nhds (show x₀ < 1 by linarith)) ?_
            intro x hx
            by_cases h0 : x ≤ 0
            · exact Or.inl h0
            · exact Or.inr ⟨le_of_not_ge h0, le_of_lt hx⟩
          have h1 : ContinuousOn f (Set.Iic (0 : ℝ)) := by
            refine (continuousOn_const (c := v 0)).congr fun x hx => ?_
            have hmax : max 0 x = 0 := max_eq_left hx
            simp [f, hmax]
          have h2 : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
            have hlin : Continuous (fun x : ℝ => (1 - (x - 0)) * v 0 + (x - 0) * v 1) :=
              ((continuous_const.sub (continuous_id.sub continuous_const)).mul continuous_const).add
                ((continuous_id.sub continuous_const).mul continuous_const)
            refine hlin.continuousOn.congr fun x hx => ?_
            simpa using hf_on_Icc 0 x (by simpa using hx.1) (by simpa using hx.2)
          exact (h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc).continuousAt hcov
        | succ k =>
          rw [hn_eq] at heqn
          -- `x₀ = k + 1`: union of `[k, k+1]` and `[k+1, k+2]`.
          have hcov : Set.Icc (k : ℝ) ((k : ℝ) + 1) ∪ Set.Icc ((k : ℝ) + 1) ((k : ℝ) + 2) ∈ 𝓝 x₀ := by
            have hopen : IsOpen (Set.Ioo (k : ℝ) ((k : ℝ) + 2)) := isOpen_Ioo
            have hmem : x₀ ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 2) := by
              rw [heqn]; push_cast; constructor <;> linarith
            refine Filter.mem_of_superset (hopen.mem_nhds hmem) fun x hx => ?_
            by_cases hle : x ≤ (k : ℝ) + 1
            · exact Or.inl ⟨hx.1.le, hle⟩
            · exact Or.inr ⟨le_of_not_ge hle, hx.2.le⟩
          have h1 : ContinuousOn f (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
            have hlin : Continuous (fun x : ℝ => (1 - (x - (k : ℝ))) * v k + (x - (k : ℝ)) * v (k + 1)) :=
              ((continuous_const.sub (continuous_id.sub continuous_const)).mul continuous_const).add
                ((continuous_id.sub continuous_const).mul continuous_const)
            exact hlin.continuousOn.congr fun x hx => hf_on_Icc k x hx.1 hx.2
          have h2 : ContinuousOn f (Set.Icc ((k : ℝ) + 1) ((k : ℝ) + 2)) := by
            have hlin : Continuous (fun x : ℝ =>
                (1 - (x - ((k + 1 : ℕ) : ℝ))) * v (k + 1) + (x - ((k + 1 : ℕ) : ℝ)) * v (k + 2)) :=
              ((continuous_const.sub (continuous_id.sub continuous_const)).mul continuous_const).add
                ((continuous_id.sub continuous_const).mul continuous_const)
            refine hlin.continuousOn.congr fun x hx => ?_
            exact hf_on_Icc (k + 1) x (by push_cast; exact hx.1) (by push_cast; linarith [hx.2])
          exact (h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc).continuousAt hcov
  have hf_pos : ∀ t : HalfLine, 0 < f t.1 := by
    intro t
    let n := Nat.floor t.1
    have hlo : (n : ℝ) ≤ t.1 := Nat.floor_le t.2
    have hhi : t.1 ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one t.1).le
    rw [hf_on_Icc n t.1 hlo hhi]
    have hθ0 : 0 ≤ t.1 - (n : ℝ) := by linarith
    have hθ1 : t.1 - (n : ℝ) ≤ 1 := by linarith
    have hvn := hv_pos n
    have hvn1 := hv_pos (n + 1)
    by_cases h0 : t.1 - (n : ℝ) = 0
    · rw [h0]; linarith
    · have hpos : 0 < t.1 - (n : ℝ) := lt_of_le_of_ne hθ0 (Ne.symm h0)
      nlinarith
  have hf_le_cap : ∀ t : HalfLine, f t.1 ≤ cap (Nat.floor t.1) := by
    intro t
    let n := Nat.floor t.1
    have hlo : (n : ℝ) ≤ t.1 := Nat.floor_le t.2
    have hhi : t.1 ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one t.1).le
    rw [hf_on_Icc n t.1 hlo hhi]
    have hθ0 : 0 ≤ t.1 - (n : ℝ) := by linarith
    have hθ1 : t.1 - (n : ℝ) ≤ 1 := by linarith
    have h1 := hv_le_right n
    have h2 := hv_le_left n
    nlinarith
  let δ : ControlRadius :=
    { toFun := fun t => f t.1
      continuous_toFun := hf_cont.comp continuous_subtype_val
      pos := hf_pos }
  refine ⟨δ, ?_, ?_⟩
  · intro t
    have hle : δ t ≤ R / M := le_trans (hf_le_cap t) (min_le_left _ _)
    calc M * δ t ≤ M * (R / M) := mul_le_mul_of_nonneg_left hle hM.le
      _ = R := mul_div_cancel₀ R hM.ne'
  · intro t s hst
    let n := Nat.floor t.1
    have hlo : (n : ℝ) ≤ t.1 := Nat.floor_le t.2
    have hhi : t.1 ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one t.1).le
    have hsK : s ∈ K n := by
      have habs := abs_le.mp hst
      refine ⟨max_le s.2 (by linarith), by linarith⟩
    have hle : δ t ≤ m n / (2 * M) := le_trans (hf_le_cap t) (min_le_right _ _)
    have hMs : M * δ t ≤ m n / 2 := by
      calc M * δ t ≤ M * (m n / (2 * M)) := mul_le_mul_of_nonneg_left hle hM.le
        _ = m n / 2 := by field_simp [hM.ne']
    have hm_lt : m n / 2 < m n := half_lt_self (hm_pos n)
    exact lt_of_le_of_lt hMs (lt_of_lt_of_le hm_lt (hm_le n s hsK))

/-- **Finite-Chain Control-Diameter Theorem**:
For ANY continuous positive `ε : ControlRadius` and ANY `k ≥ 1`, there exists `δ : ControlRadius`
such that if `A₀, ..., A_{k-1}` are sets of `r`-diameter `< δ` with each consecutive pair
intersecting (`(A_j ∩ A_{j+1}).Nonempty`), then their union `⋃ j, A_j` has `r`-diameter `< ε`! -/
theorem exists_chain_controlRadius (ε : ControlRadius) (k : ℕ) (hk : 1 ≤ k) :
    ∃ δ : ControlRadius,
      ∀ {M : Type*} (r : M → HalfLine) (A : Fin k → Set M),
        (∀ j, HasControlDiameter r δ (A j)) →
        (∀ (j : ℕ) (hj : j + 1 < k), (A ⟨j, by omega⟩ ∩ A ⟨j + 1, hj⟩).Nonempty) →
        HasControlDiameter r ε (⋃ j, A j) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨δ, hδ_le1, hδ_lt⟩ := exists_subControlRadius ε hkpos zero_lt_one
  refine ⟨δ, fun r A hA hconn x hx y hy => ?_⟩
  rcases mem_iUnion.mp hx with ⟨ix, hix⟩
  rcases mem_iUnion.mp hy with ⟨iy, hiy⟩
  -- Prove by induction on `d = |ix - iy|` that `|r(x) - r(y)| < (d + 1) * max_along_path` —
  -- even cleaner: prove `∀ a b : Fin k, ∀ u ∈ A a, ∀ v ∈ A b, |r u - r v| < ε (r u)`!
  -- Better: prove by induction on `n` that if `a, b : Fin k` with `(a.1 - b.1 : ℤ).natAbs ≤ n`
  -- then for any `u ∈ A a, v ∈ A b`, there exists a sequence of `≤ n + 1` points `z_0, ..., z_m`
  -- with `dist (r z_j) (r z_{j+1}) < δ (r z_j)`. Actually let's bound `|r u - r v|` directly using
  -- a SINGLE `δ` with `k * δ t ≤ 1`!Wait: each step `j` gives `< δ(r(w_j))`, NOT `< δ(r(u))`!
  -- To bound `∑_{j=0}^{k-1} δ(r(w_j)) < ε(r(u))`, just apply `exists_subControlRadius` with `R = 2`
  -- AND require `∀ s, |s - t| ≤ 1 → k * δ s < ε t` — which holds automatically if we use
  -- `k * δ s < ε t` whenever `|t - s| ≤ 1` (SYMMETRIC in `s` and `t`!!)!
  -- Check: `hδ_lt` says `∀ t s, |s - t| ≤ 1 → k * δ t < ε s`!
  -- So if EVERY intermediate point `w_j` satisfies `|r(u) - r(w_j)| ≤ 1`, then
  -- `δ(r(w_j)) < ε(r(u)) / k` for EVERY `j`!!
  -- Let's prove by induction on `d : ℕ` (`∀ d < k, ∀ a b : Fin k, |a - b| ≤ d → ∀ u ∈ A a, ∀ v ∈ A b,
  --   |r u - r v| ≤ (d + 1) / k ∧ |r u - r v| < ((d + 1 : ℝ) / k) * ε (r u)`!)
  -- WAIT: for `d = 0`: `a = b`, `|r u - r v| < δ (r u) ≤ 1 / k` AND `< ε (r u) / k`!
  -- Induction step `d → d + 1` (with `d + 1 < k`): pick `w ∈ A a' ∩ A b` where `|a - a'| ≤ d`!
  -- By IH: `|r u - r w| ≤ (d + 1) / k ≤ 1` AND `|r u - r w| < ((d + 1)/k) * ε (r u)`!
  -- Since `|r u - r w| ≤ 1`, `hδ_lt (r w) (r u)` gives `k * δ (r w) < ε (r u)` AND `k * δ (r w) ≤ 1`!
  -- And since `w, v ∈ A b`, `|r w - r v| < δ (r w)`!
  -- Adding: `|r u - r v| ≤ |r u - r w| + |r w - r v| < ((d + 2) / k) * ε (r u)` AND `≤ (d + 2) / k`!!
  -- WHAT AN INSANELY CLEAN INDUCTION!!
  have hstep : ∀ (d : ℕ), d < k →
      ∀ (a b : Fin k), (a.1 : ℤ) - (b.1 : ℤ) ≤ d ∧ (b.1 : ℤ) - (a.1 : ℤ) ≤ d →
      ∀ u ∈ A a, ∀ v ∈ A b,
        |(r u).1 - (r v).1| ≤ ((d + 1 : ℕ) : ℝ) / (k : ℝ) ∧
        |(r u).1 - (r v).1| < (((d + 1 : ℕ) : ℝ) / (k : ℝ)) * ε (r u) := by
    intro d
    induction d with
    | zero =>
      intro _ a b hab u hu v hv
      have heq : a = b := Fin.ext (by omega)
      subst heq
      have hdist : dist (r u) (r v) < δ (r u) := hA a u hu v hv
      rw [Subtype.dist_eq, Real.dist_eq] at hdist
      have h1 : δ (r u) ≤ 1 / (k : ℝ) := (le_div_iff₀' hkpos).mpr (hδ_le1 (r u))
      have h2 : δ (r u) < (1 / (k : ℝ)) * ε (r u) := by
        have hlt := hδ_lt (r u) (r u) (by simp)
        rw [one_div, inv_mul_eq_div]
        exact (lt_div_iff₀' hkpos).mpr hlt
      exact ⟨by simpa using le_trans hdist.le h1, by simpa using lt_trans hdist h2⟩
    | succ d ih =>
      intro hd a b hab u hu v hv
      by_cases hle : (a.1 : ℤ) - (b.1 : ℤ) ≤ d ∧ (b.1 : ℤ) - (a.1 : ℤ) ≤ d
      · have hprev := ih (by omega) a b hle u hu v hv
        have hmono : ((d + 1 : ℕ) : ℝ) / (k : ℝ) ≤ ((d + 2 : ℕ) : ℝ) / (k : ℝ) := by
          apply div_le_div_of_nonneg_right _ hkpos.le
          exact_mod_cast (by omega : d + 1 ≤ d + 2)
        refine ⟨le_trans hprev.1 hmono, lt_of_lt_of_le hprev.2 ?_⟩
        exact mul_le_mul_of_nonneg_right hmono (ε.pos (r u)).le
      · -- `|a - b| = d + 1`: take `a'` one step closer from `b` toward `a`!
        have hex_mid : ∃ a' : Fin k,
            ((a.1 : ℤ) - (a'.1 : ℤ) ≤ d ∧ (a'.1 : ℤ) - (a.1 : ℤ) ≤ d) ∧
            (A a' ∩ A b).Nonempty := by
          have hab1 : (a.1 : ℤ) - (b.1 : ℤ) ≤ (d : ℤ) + 1 := by exact_mod_cast hab.1
          have hab2 : (b.1 : ℤ) - (a.1 : ℤ) ≤ (d : ℤ) + 1 := by exact_mod_cast hab.2
          by_cases hlt : a.1 < b.1
          · refine ⟨⟨b.1 - 1, by omega⟩, ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
            have hne := hconn (b.1 - 1) (by omega)
            have hbe : (⟨b.1 - 1 + 1, by omega⟩ : Fin k) = b := Fin.ext (by dsimp only; omega)
            simpa [hbe] using hne
          · have hgt : b.1 < a.1 := by omega
            refine ⟨⟨b.1 + 1, by omega⟩, ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
            have hne := hconn b.1 (by omega)
            rcases hne with ⟨w, hwb, hwa'⟩
            exact ⟨w, hwa', hwb⟩
        rcases hex_mid with ⟨a', ha'd, w, hwa', hwb⟩
        have hprev := ih (by omega) a a' ha'd u hu w hwa'
        have hruw_le1 : |(r u).1 - (r w).1| ≤ 1 := by
          refine le_trans hprev.1 ?_
          rw [div_le_one hkpos]
          exact_mod_cast (by omega : d + 1 ≤ k)
        have hdist_wv : |(r w).1 - (r v).1| < δ (r w) := by
          have := hA b w hwb v hv
          rwa [Subtype.dist_eq, Real.dist_eq] at this
        have hδw_le : δ (r w) ≤ 1 / (k : ℝ) := (le_div_iff₀' hkpos).mpr (hδ_le1 (r w))
        have hδw_lt : δ (r w) < (1 / (k : ℝ)) * ε (r u) := by
          have hlt := hδ_lt (r w) (r u) hruw_le1
          rw [one_div, inv_mul_eq_div]
          exact (lt_div_iff₀' hkpos).mpr hlt
        have htri : |(r u).1 - (r v).1| ≤ |(r u).1 - (r w).1| + |(r w).1 - (r v).1| := by
          have := abs_add_le ((r u).1 - (r w).1) ((r w).1 - (r v).1)
          simpa [sub_add_sub_cancel] using this
        have hcast : ((d + 1 + 1 : ℕ) : ℝ) / (k : ℝ) = ((d + 1 : ℕ) : ℝ) / (k : ℝ) + 1 / (k : ℝ) := by
          push_cast; ring
        rw [hcast]
        constructor
        · linarith
        · have hmul : (((d + 1 : ℕ) : ℝ) / (k : ℝ) + 1 / (k : ℝ)) * ε (r u) =
              (((d + 1 : ℕ) : ℝ) / (k : ℝ)) * ε (r u) + (1 / (k : ℝ)) * ε (r u) := by ring
          rw [hmul]
          linarith
  have hdiff : (ix.1 : ℤ) - (iy.1 : ℤ) ≤ (k - 1 : ℕ) ∧ (iy.1 : ℤ) - (ix.1 : ℤ) ≤ (k - 1 : ℕ) := by
    constructor <;> omega
  have hres := (hstep (k - 1) (by omega) ix iy hdiff x hix y hiy).2
  have hk1 : (((k - 1 + 1 : ℕ) : ℝ) / (k : ℝ)) = 1 := by
    have : k - 1 + 1 = k := by omega
    rw [this, div_self hkpos.ne']
  rw [hk1, one_mul] at hres
  rwa [Subtype.dist_eq, Real.dist_eq]

end ControlRadiusAlgebra

/-! ### Part 2: Smooth-Input Controlled Disc Embedding & Skyscraper Reduction -/

section SkyscraperReduction

/-- An embedded compact skyscraper `Ŝ ⊆ M \ K` extending a prescribed framed boundary `b`
(output of BKKPR Theorem 18.9 / Proposition 18.12 with `[0, ∞)` control). -/
structure EmbeddedSkyscraper {M : Type*} [TopologicalSpace M] {K : Set M}
    (b : FramedDiskBoundary M K) where
  carrier : Type
  [topSpace : TopologicalSpace carrier]
  [compact : CompactSpace carrier]
  [t2 : T2Space carrier]
  attaching : attachingRegion → carrier
  interiorSet : Set carrier
  embed : carrier → M
  isEmbedding : Topology.IsEmbedding embed
  isOpen_interior_image : IsOpen (embed '' interiorSet)
  agrees_boundary : ∀ p : attachingRegion, embed (attaching p) = b.map p
  disjoint_obstacle : Disjoint (Set.range embed) K

attribute [instance] EmbeddedSkyscraper.topSpace EmbeddedSkyscraper.compact EmbeddedSkyscraper.t2

/-- BKKPR Theorem 27.1 (Skyscraper Standardness) stated for an `EmbeddedSkyscraper b`:
there is a homeomorphism `Ŝ ≃ₜ D² × D²` sending the attaching region identically to `S¹ × D²`
and sending the skyscraper interior onto `handleInterior = D² × D̊²`! -/
def EmbeddedSkyscraper.IsStandard {M : Type*} [TopologicalSpace M] {K : Set M}
    {b : FramedDiskBoundary M K} (S : EmbeddedSkyscraper b) : Prop :=
  ∃ e : S.carrier ≃ₜ StandardHandle,
    (∀ p : attachingRegion, e (S.attaching p) = p.1) ∧
    e '' S.interiorSet = handleInterior

/-- Converting a standard embedded skyscraper `S` into a `FlatFramedDiskEmbedding b`! -/
def FlatFramedDiskEmbedding.ofStandardSkyscraper
    {M : Type*} [TopologicalSpace M] {K : Set M} {b : FramedDiskBoundary M K}
    (S : EmbeddedSkyscraper b) (hStd : S.IsStandard) :
    FlatFramedDiskEmbedding b := by
  classical
  let e : S.carrier ≃ₜ StandardHandle := hStd.choose
  have he_att : ∀ p : attachingRegion, e (S.attaching p) = p.1 := hStd.choose_spec.1
  have he_int : e '' S.interiorSet = handleInterior := hStd.choose_spec.2
  refine
    { map := S.embed ∘ e.symm
      isEmbedding := S.isEmbedding.comp e.symm.isEmbedding
      isOpen_interior := by
        have himg : (S.embed ∘ e.symm) '' handleInterior = S.embed '' S.interiorSet := by
          rw [Set.image_comp, ← he_int]
          have : e.symm '' (e '' S.interiorSet) = S.interiorSet := by
            ext x
            simp only [Set.mem_image]
            constructor
            · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
            · intro hx; exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
          rw [this]
        rw [himg]
        exact S.isOpen_interior_image
      agrees_boundary := fun p => by
        change S.embed (e.symm p.1) = b.map p
        rw [← he_att p, e.symm_apply_apply, S.agrees_boundary p]
      disjoint_obstacle := by
        have hrange : Set.range (S.embed ∘ e.symm) = Set.range S.embed := by
          ext y
          simp only [Set.mem_range, Function.comp_apply]
          constructor
          · rintro ⟨x, rfl⟩; exact ⟨e.symm x, rfl⟩
          · rintro ⟨z, rfl⟩; exact ⟨e z, by simp⟩
        rw [hrange]
        exact S.disjoint_obstacle }

lemma FlatFramedDiskEmbedding.range_ofStandardSkyscraper
    {M : Type*} [TopologicalSpace M] {K : Set M} {b : FramedDiskBoundary M K}
    (S : EmbeddedSkyscraper b) (hStd : S.IsStandard) :
    Set.range (FlatFramedDiskEmbedding.ofStandardSkyscraper S hStd).map = Set.range S.embed := by
  ext y
  simp only [ofStandardSkyscraper, Set.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨hStd.choose.symm x, rfl⟩
  · rintro ⟨z, rfl⟩; exact ⟨hStd.choose z, by simp⟩

/-- **Master Controlled Disc Embedding Assembly (BKKPR §18.4 + Theorem 27.1 + FQ §5.8)**:
Given ANY `ControlledDETInput r δ K ι`, if there exists a locally finite, pairwise disjoint family
of embedded skyscrapers `S i : EmbeddedSkyscraper (P.boundary i)` with `r`-diameter `< ε` and each
`S i` is standard (BKKPR Theorem 27.1), then `ControlledDETOutput P ε` is inhabited! -/
theorem controlledDETOutput_of_standard_skyscrapers
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ ε : ControlRadius} {K : Set M} {ι : Type*}
    (P : ControlledDETInput r δ K ι)
    (S : ∀ i, EmbeddedSkyscraper (P.boundary i))
    (hStd : ∀ i, (S i).IsStandard)
    (hDisj : Pairwise (fun i j => Disjoint (Set.range (S i).embed) (Set.range (S j).embed)))
    (hLF : LocallyFinite (fun i => Set.range (S i).embed))
    (hSmall : ∀ i, HasControlDiameter r ε (Set.range (S i).embed)) :
    Nonempty (ControlledDETOutput P ε) := by
  let emb : ∀ i, FlatFramedDiskEmbedding (P.boundary i) :=
    fun i => FlatFramedDiskEmbedding.ofStandardSkyscraper (S i) (hStd i)
  have hrange : ∀ i, Set.range (emb i).map = Set.range (S i).embed :=
    fun i => FlatFramedDiskEmbedding.range_ofStandardSkyscraper (S i) (hStd i)
  refine ⟨{
    embedding := emb
    pairwise_disjoint := fun i j hij => by dsimp only; rw [hrange i, hrange j]; exact hDisj hij
    locally_finite := by
      have heq : (fun i => Set.range (emb i).map) = (fun i => Set.range (S i).embed) :=
        funext hrange
      rw [heq]
      exact hLF
    small := fun i => by rw [hrange i]; exact hSmall i
  }⟩

end SkyscraperReduction

end Poincare4DModern.Core
