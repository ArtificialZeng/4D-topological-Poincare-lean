import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.SmoothCappedCylinder5D
import Submission.P4D.Poincare4DModern.DiffTop.MorseRearrangement5D
import Mathlib.Analysis.Calculus.BumpFunction.Basic

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# `C^∞` Morse Lemma, Hyperbolic Flow-Invariant Bumps & Height-Localized Milnor Shifting
(Milnor *Lectures on the h-Cobordism Theorem* §§2–4)

This module constructs the exact `C^∞` local and flowbox differential-topological ingredients
needed to discharge trajectory-invariance (`0 < mfderivReal n f x v ∧ mfderivReal n ρ x v = 0`)
in Milnor's Rearrangement Theorem (`MorseRearrangement5D.milnor_theorem_4_1_critical_value_shift`
and `ChamberMorseHandlebody5D.exists_global_chamber_self_indexed_morse`):

1. **Part 1 — Exact Hyperbolic Trajectory-Invariant Bumps in `n`-Dimensional Morse Coordinates**:
   - Defines `negNormSq k n y`, `posNormSq k n y`, the exact radial Morse gradient-like vector
     `morseGradVec k n y` (`-y_i` for `i < k`, `+y_i` for `k ≤ i`), and the hyperbolic invariant
     `morseHyperbolicProd k n y = negNormSq k n y * posNormSq k n y`.
   - Proves **EXACTLY** for ALL `k, n : ℕ` and ALL `y : Euc n`:
     - **`fderiv_morseQuad_morseGradVec`**: `fderiv ℝ (morseQuad k n) y (morseGradVec k n y) = 2 * ‖y‖ ^ 2`,
     - **`fderiv_morseHyperbolicProd_morseGradVec`**:
       `fderiv ℝ (morseHyperbolicProd k n) y (morseGradVec k n y) = 0` IDENTICALLY EVERYWHERE,
     - **`morse_hyperbolic_bump_invariant`**: for ANY `C^∞` cutoff `b : ℝ → ℝ`,
       `ρ_loc y := b (morseHyperbolicProd k n y)` is `C^∞` and satisfies
       `fderiv ℝ ρ_loc y (morseGradVec k n y) = 0` IDENTICALLY EVERYWHERE.

2. **Part 2 — Height-Localized Milnor Theorem 4.1 (`milnor_theorem_4_1_height_localized`)**:
   - Upgrades `MorseRearrangement5D.milnor_theorem_4_1_critical_value_shift` so that
     `0 < mfderivReal n f x v ∧ mfderivReal n ρ_p x v = 0` is ONLY required on the height slab
     `x ∈ T_p ∧ f x ∈ Ioo a₀ b₀` (where `f p, c_new ∈ Ioo a₀ b₀ ⊆ Ioo a b`).

3. **Part 3 — `C^∞` Morse Lemma on `ℝⁿ` and General Smooth `n`-Manifolds**:
   - Upgrades `TubularAndMorse.hadamard_quadratic_critical`, `exists_smooth_congruence_diag`, and
     `morse_lemma` from `C¹` to **`C^∞`**:
     - **`hadamard_quadratic_critical_smooth`** (`ContDiffOn ℝ ∞`),
     - **`exists_smooth_congruence_diag_smooth`** (`ContDiffOn ℝ ∞`),
     - **`morse_lemma_smooth`** (`ContDiffOn ℝ ∞ φ U ∧ ContDiffOn ℝ ∞ ψ V`),
     - **`exists_smooth_morse_chart`** on ANY smooth `n`-manifold `M`
       (`ContMDiffOn ... ∞ φ φ.source ∧ ContMDiffOn ... ∞ φ.symm φ.target`).

4. **Part 4 — `C^∞` Morse-Chart Hyperbolic Bump Lift & Regular Flowbox Transport**:
   - **`exists_morse_chart_invariant_bump`**: on ANY smooth `n`-manifold `M`, at ANY critical point
     `p` of a `C^∞` Morse function `f`, constructs a **`C^∞` Morse chart `φ`** and an explicit
     **`C^∞` hyperbolic bump `ρ_loc`** on `φ.source` satisfying `ρ_loc =ᶠ[𝓝 p] 1` and
     `∀ x ∈ φ.source, x ≠ p → ∃ v, 0 < mfderivReal n f x v ∧ mfderivReal n ρ_loc x v = 0`!
   - **`flowbox_transport_invariant_bump`**: along ANY `C^∞` flowbox chart straightening `f` to
     the last coordinate (`f (ψ.symm y) = y (Fin.last m)`), ANY `C^∞` bump depending only on the
     transverse coordinates `(y 0, ..., y (m-1))` satisfies `mfderivReal (m + 1) f x v = 1 > 0`
     and `mfderivReal (m + 1) ρ x v = 0` everywhere on `ψ.source`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.DiffTop

open Set Metric Topology Filter Function
open Poincare4DModern.Outer
open scoped Manifold ContDiff BigOperators Matrix Matrix.Norms.Operator

/-! ## Part 1 — Exact Hyperbolic Trajectory-Invariant Bumps in Morse Coordinates -/

section MorseHyperbolicInvariant

/-- Sum of squares of the `k` negative-index coordinates `i < k`. -/
def negNormSq (k n : ℕ) (y : Euc n) : ℝ :=
  ∑ i : Fin n with i.1 < k, (y i) ^ 2

/-- Sum of squares of the `n - k` positive-index coordinates `k ≤ i`. -/
def posNormSq (k n : ℕ) (y : Euc n) : ℝ :=
  ∑ i : Fin n with k ≤ i.1, (y i) ^ 2

/-- Hyperbolic product invariant `H_{k,n}(y) = ‖y_-‖² · ‖y_+‖²`, constant along all gradient
trajectories of `morseQuad k n`. -/
def morseHyperbolicProd (k n : ℕ) (y : Euc n) : ℝ :=
  negNormSq k n y * posNormSq k n y

/-- Exact linear Morse gradient-like vector field `v_{k,n}(y) = (-y_-, +y_+)`. -/
def morseGradVec (k n : ℕ) (y : Euc n) : Euc n :=
  WithLp.toLp 2 fun i : Fin n => if i.1 < k then -(y i) else y i

lemma morseQuad_eq_pos_sub_neg (k n : ℕ) (y : Euc n) :
    morseQuad k n y = posNormSq k n y - negNormSq k n y := by
  unfold morseQuad posNormSq negNormSq
  ring

lemma negNormSq_add_posNormSq (k n : ℕ) (y : Euc n) :
    negNormSq k n y + posNormSq k n y = ‖y‖ ^ 2 := by
  unfold negNormSq posNormSq
  rw [EuclideanSpace.norm_sq_eq]
  have hpart : (∑ i : Fin n with i.1 < k, (y i) ^ 2) + (∑ i : Fin n with k ≤ i.1, (y i) ^ 2) =
      ∑ i : Fin n, (y i) ^ 2 := by
    have hcomp : Finset.filter (fun i : Fin n => k ≤ i.1) Finset.univ =
        Finset.filter (fun i : Fin n => ¬ i.1 < k) Finset.univ := by
      ext i; simp [not_lt]
    rw [hcomp, Finset.sum_filter_add_sum_filter_not]
  rw [hpart]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

lemma contDiff_negNormSq (k n : ℕ) : ContDiff ℝ ∞ (negNormSq k n) := by
  unfold negNormSq
  exact ContDiff.sum fun i _ => ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).pow 2

lemma contDiff_posNormSq (k n : ℕ) : ContDiff ℝ ∞ (posNormSq k n) := by
  unfold posNormSq
  exact ContDiff.sum fun i _ => ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).pow 2

lemma contDiff_morseHyperbolicProd (k n : ℕ) : ContDiff ℝ ∞ (morseHyperbolicProd k n) :=
  (contDiff_negNormSq k n).mul (contDiff_posNormSq k n)

lemma hasFDerivAt_coord_sq (n : ℕ) (i : Fin n) (y : Euc n) :
    HasFDerivAt (fun z : Euc n => (z i) ^ 2)
      ((2 * y i) • (EuclideanSpace.proj (𝕜 := ℝ) i : Euc n →L[ℝ] ℝ)) y := by
  have h1 : HasFDerivAt (fun z : Euc n => z i) (EuclideanSpace.proj (𝕜 := ℝ) i) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) i : Euc n →L[ℝ] ℝ).hasFDerivAt
  have h2 := h1.pow 2
  convert h2 using 1
  ext v
  simp

lemma hasFDerivAt_negNormSq (k n : ℕ) (y : Euc n) :
    HasFDerivAt (negNormSq k n)
      (∑ i : Fin n with i.1 < k, (2 * y i) • (EuclideanSpace.proj (𝕜 := ℝ) i : Euc n →L[ℝ] ℝ)) y := by
  have h := HasFDerivAt.fun_sum (u := Finset.filter (fun i : Fin n => i.1 < k) Finset.univ)
    fun i _ => hasFDerivAt_coord_sq n i y
  exact h

lemma hasFDerivAt_posNormSq (k n : ℕ) (y : Euc n) :
    HasFDerivAt (posNormSq k n)
      (∑ i : Fin n with k ≤ i.1, (2 * y i) • (EuclideanSpace.proj (𝕜 := ℝ) i : Euc n →L[ℝ] ℝ)) y := by
  have h := HasFDerivAt.fun_sum (u := Finset.filter (fun i : Fin n => k ≤ i.1) Finset.univ)
    fun i _ => hasFDerivAt_coord_sq n i y
  exact h

lemma fderiv_negNormSq_morseGradVec (k n : ℕ) (y : Euc n) :
    fderiv ℝ (negNormSq k n) y (morseGradVec k n y) = -(2 * negNormSq k n y) := by
  rw [(hasFDerivAt_negNormSq k n y).fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  unfold negNormSq
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hlt : i.1 < k := (Finset.mem_filter.mp hi).2
  change 2 * y i * (if i.1 < k then -(y i) else y i) = -(2 * (y i) ^ 2)
  simp [hlt]
  ring

lemma fderiv_posNormSq_morseGradVec (k n : ℕ) (y : Euc n) :
    fderiv ℝ (posNormSq k n) y (morseGradVec k n y) = 2 * posNormSq k n y := by
  rw [(hasFDerivAt_posNormSq k n y).fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  unfold posNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hge : k ≤ i.1 := (Finset.mem_filter.mp hi).2
  have hnot : ¬ i.1 < k := not_lt.mpr hge
  change 2 * y i * (if i.1 < k then -(y i) else y i) = 2 * (y i) ^ 2
  simp [hnot]
  ring

/-- **Exact Morse Quadratic Directional Derivative**:
`d(morseQuad k n)_y (morseGradVec k n y) = 2 * ‖y‖² > 0` for every `y ≠ 0`! -/
theorem fderiv_morseQuad_morseGradVec (k n : ℕ) (y : Euc n) :
    fderiv ℝ (morseQuad k n) y (morseGradVec k n y) = 2 * ‖y‖ ^ 2 := by
  have hEq : morseQuad k n = fun z => posNormSq k n z - negNormSq k n z :=
    funext (morseQuad_eq_pos_sub_neg k n)
  rw [hEq]
  have hd := (hasFDerivAt_posNormSq k n y).sub (hasFDerivAt_negNormSq k n y)
  have hfd : fderiv ℝ (fun z => posNormSq k n z - negNormSq k n z) y =
      fderiv ℝ (posNormSq k n) y - fderiv ℝ (negNormSq k n) y := by
    rw [(hasFDerivAt_posNormSq k n y).fderiv, (hasFDerivAt_negNormSq k n y).fderiv]
    exact hd.fderiv
  rw [hfd, sub_apply, fderiv_posNormSq_morseGradVec,
    fderiv_negNormSq_morseGradVec]
  linarith [negNormSq_add_posNormSq k n y]

/-- **Exact Hyperbolic Product Flow Invariance**:
`d(‖y_-‖² · ‖y_+‖²)_y (morseGradVec k n y) = 0` IDENTICALLY EVERYWHERE! -/
theorem fderiv_morseHyperbolicProd_morseGradVec (k n : ℕ) (y : Euc n) :
    fderiv ℝ (morseHyperbolicProd k n) y (morseGradVec k n y) = 0 := by
  have hd := (hasFDerivAt_negNormSq k n y).mul (hasFDerivAt_posNormSq k n y)
  have hfd : fderiv ℝ (morseHyperbolicProd k n) y =
      negNormSq k n y • fderiv ℝ (posNormSq k n) y +
      posNormSq k n y • fderiv ℝ (negNormSq k n) y := by
    rw [(hasFDerivAt_negNormSq k n y).fderiv, (hasFDerivAt_posNormSq k n y).fderiv]
    exact hd.fderiv
  rw [hfd, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    fderiv_negNormSq_morseGradVec, fderiv_posNormSq_morseGradVec]
  ring

/-- **Exact Hyperbolic Trajectory-Invariant Bump in Morse Coordinates**:
For ANY smooth 1D cutoff `b : ℝ → ℝ`, `ρ_loc y := b (morseHyperbolicProd k n y)` is `C^∞` and
satisfies `d(ρ_loc)_y (morseGradVec k n y) = 0` IDENTICALLY EVERYWHERE! -/
theorem morse_hyperbolic_bump_invariant (k n : ℕ) {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (y : Euc n) :
    ContDiff ℝ ∞ (fun z : Euc n => b (morseHyperbolicProd k n z)) ∧
    fderiv ℝ (fun z : Euc n => b (morseHyperbolicProd k n z)) y (morseGradVec k n y) = 0 := by
  refine ⟨hb.comp (contDiff_morseHyperbolicProd k n), ?_⟩
  have h1 : DifferentiableAt ℝ b (morseHyperbolicProd k n y) :=
    hb.contDiffAt.differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (morseHyperbolicProd k n) y :=
    (contDiff_morseHyperbolicProd k n).contDiffAt.differentiableAt (by simp)
  have hcomp := fderiv_comp y h1 h2
  change fderiv ℝ (b ∘ morseHyperbolicProd k n) y (morseGradVec k n y) = 0
  rw [hcomp, ContinuousLinearMap.comp_apply, fderiv_morseHyperbolicProd_morseGradVec, map_zero]

end MorseHyperbolicInvariant

/-! ## Part 2 — Height-Localized Milnor Theorem 4.1 -/

section HeightLocalizedMilnor

private lemma isCriticalPt_add_const_iff' {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] {f : M → ℝ} (c : ℝ) {x : M}
    (hf : MDifferentiableAt (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) f x) :
    IsCriticalPt n (fun y => f y + c) x ↔ IsCriticalPt n f x := by
  have hfc : MDifferentiableAt (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) (fun y => f y + c) x :=
    hf.add (mdifferentiableAt_const (c := c))
  rw [isCriticalPt_iff_localRep hfc, isCriticalPt_iff_localRep hf]
  have hloc : localRep n (fun y => f y + c) x = fun z => localRep n f x z + c := rfl
  rw [hloc, fderiv_add_const]

private lemma isNondegenerateCrit_add_const_iff' {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] {f : M → ℝ} (c : ℝ) {x : M}
    (hf : MDifferentiableAt (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) f x) :
    IsNondegenerateCrit n (fun y => f y + c) x ↔ IsNondegenerateCrit n f x := by
  unfold IsNondegenerateCrit
  rw [isCriticalPt_add_const_iff' c hf]
  have hfd : fderiv ℝ (localRep n (fun y => f y + c) x) = fderiv ℝ (localRep n f x) := by
    ext z v
    have hloc : localRep n (fun y => f y + c) x = fun w => localRep n f x w + c := rfl
    rw [hloc, fderiv_add_const]
  rw [hfd]

/-- **Height-Localized Milnor Theorem 4.1 (`milnor_theorem_4_1_height_localized`)**:
Identical conclusions to `MorseRearrangement5D.milnor_theorem_4_1_critical_value_shift`, EXCEPT
that the gradient-like trajectory-invariance condition `hgrad_like` is ONLY required on the
height-localized slab `x ∈ T_p ∧ f x ∈ Ioo a₀ b₀` (where `f p, c_new ∈ Ioo a₀ b₀ ⊆ Ioo a b`)! -/
theorem milnor_theorem_4_1_height_localized {n : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ f)
    {a b a₀ b₀ c_new : ℝ} {p q : M}
    (ha₀ : a ≤ a₀) (hb₀ : b₀ ≤ b)
    (hfp : f p ∈ Ioo a₀ b₀) (hc : c_new ∈ Ioo a₀ b₀)
    {T_p T_q : Set M} (hTp_comp : IsCompact T_p) (hdisj : Disjoint T_p T_q)
    (hq_mem : q ∈ T_q) (hTp_crit : ∀ x ∈ T_p, f x ∈ Ioo a₀ b₀ → IsCriticalPt n f x → x = p)
    {ρ_p : M → ℝ} (hρ_sm : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ ρ_p)
    (hρ_Icc : ∀ x, ρ_p x ∈ Icc (0 : ℝ) 1)
    (hρ_zero : ∀ x ∉ T_p, ρ_p x = 0)
    (hρ_one_p : ρ_p =ᶠ[𝓝 p] fun _ => (1 : ℝ))
    (hgrad_like : ∀ x ∈ T_p, f x ∈ Ioo a₀ b₀ → ¬ IsCriticalPt n f x →
      ∃ v : TangentSpace (𝓘(ℝ, Euc n)) x, 0 < mfderivReal n f x v ∧ mfderivReal n ρ_p x v = 0) :
    ∃ f_mod : M → ℝ,
      ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ f_mod ∧
      f_mod p = c_new ∧
      f_mod q = f q ∧
      (∀ x ∈ T_q, f_mod x = f x) ∧
      (∀ x ∉ T_p, f_mod x = f x) ∧
      (∃ a' b', a < a' ∧ b' < b ∧ ∀ x : M, (f x ≤ a' ∨ b' ≤ f x) → f_mod x = f x) ∧
      {x : M | IsCriticalPt n f_mod x} = {x : M | IsCriticalPt n f x} ∧
      (∀ x : M, IsNondegenerateCrit n f_mod x ↔ IsNondegenerateCrit n f x) := by
  obtain ⟨φ, a', b', η, ha', hb', _, hφ_sm, hφ_pos, hφ_le, hφ_ge, hφ_mid, _⟩ :=
    exists_smooth_value_shift_1d_in_Ioo hfp hc
  let f_mod : M → ℝ := fun x => (1 - ρ_p x) * f x + ρ_p x * φ (f x)
  have hf_mod_sm : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ f_mod :=
    ((contMDiff_const.sub hρ_sm).mul hf).add (hρ_sm.mul (hφ_sm.contMDiff.comp hf))
  have hf_mod_out : ∀ x ∉ T_p, f_mod x = f x := fun x hx => by
    simp [f_mod, hρ_zero x hx]
  have hf_mod_Tq : ∀ x ∈ T_q, f_mod x = f x := fun x hx =>
    hf_mod_out x (Set.disjoint_right.mp hdisj hx)
  have hf_mod_ev_out : ∀ x ∉ T_p, f_mod =ᶠ[𝓝 x] f := fun x hx => by
    filter_upwards [hTp_comp.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact hf_mod_out y hy
  have hf_mod_ev_band_out : ∀ x : M, f x ∉ Ioo a₀ b₀ → f_mod =ᶠ[𝓝 x] f := by
    intro x hx
    have hle_or_ge : f x < a' ∨ b' < f x := by
      by_cases h1 : a₀ < f x
      · right
        have h2 : b₀ ≤ f x := not_lt.mp fun hlt => hx ⟨h1, hlt⟩
        linarith
      · left
        have h2 : f x ≤ a₀ := not_lt.mp h1
        linarith
    rcases hle_or_ge with hlt | hgt
    · have hopen : IsOpen {y : M | f y < a'} := isOpen_lt hf.continuous continuous_const
      filter_upwards [hopen.mem_nhds hlt] with y hy
      simp [f_mod, hφ_le (f y) hy.le]; ring
    · have hopen : IsOpen {y : M | b' < f y} := isOpen_lt continuous_const hf.continuous
      filter_upwards [hopen.mem_nhds hgt] with y hy
      simp [f_mod, hφ_ge (f y) hy.le]; ring
  have hf_mod_ev_p : f_mod =ᶠ[𝓝 p] fun x => f x + (c_new - f p) := by
    have hf_nhds : ∀ᶠ x in 𝓝 p, f x ∈ Ioo (f p - η) (f p + η) :=
      hf.continuous.continuousAt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [hρ_one_p, hf_nhds] with x hρx hfx
    simp only [f_mod, hρx, sub_self, zero_mul, zero_add, one_mul]
    exact hφ_mid (f x) ⟨hfx.1.le, hfx.2.le⟩
  have hfp_eq : f_mod p = c_new := by
    have h1 := hf_mod_ev_p.eq_of_nhds
    linarith
  have hgrad_pres : ∀ x : M, ∀ v : TangentSpace (𝓘(ℝ, Euc n)) x,
      0 < mfderivReal n f x v → mfderivReal n ρ_p x v = 0 → 0 < mfderivReal n f_mod x v := by
    intro x v hfv hρv
    rw [mfderivReal_milnor_mod hf hρ_sm hφ_sm x v, hρv, mul_zero, zero_add]
    have hcoeff : 0 < (1 - ρ_p x) + ρ_p x * deriv φ (f x) := by
      have hρ_mem := hρ_Icc x
      have hpos := hφ_pos (f x)
      rcases eq_or_lt_of_le hρ_mem.1 with h0 | hpos_ρ
      · rw [← h0]; norm_num
      · have h1 : 0 ≤ 1 - ρ_p x := sub_nonneg.mpr hρ_mem.2
        have h2 : 0 < ρ_p x * deriv φ (f x) := mul_pos hpos_ρ hpos
        linarith
    exact mul_pos hcoeff hfv
  have hcrit_eq : {x : M | IsCriticalPt n f_mod x} = {x : M | IsCriticalPt n f x} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    by_cases hxTp : x ∈ T_p
    · by_cases hxBand : f x ∈ Ioo a₀ b₀
      · by_cases hxp : x = p
        · subst hxp
          rw [isCriticalPt_congr_of_eventuallyEq hf_mod_ev_p,
            isCriticalPt_add_const_iff' (c_new - f x) ((hf x).mdifferentiableAt (by simp))]
        · have hnot_f : ¬ IsCriticalPt n f x := fun hc_f => hxp (hTp_crit x hxTp hxBand hc_f)
          obtain ⟨v, hfv, hρv⟩ := hgrad_like x hxTp hxBand hnot_f
          have hmod_v : 0 < mfderivReal n f_mod x v := hgrad_pres x v hfv hρv
          have hnot_mod : ¬ IsCriticalPt n f_mod x := by
            intro hcm
            rw [← mfderivReal_eq_zero_iff n] at hcm
            rw [hcm] at hmod_v
            simp at hmod_v
          exact iff_of_false hnot_mod hnot_f
      · exact isCriticalPt_congr_of_eventuallyEq (hf_mod_ev_band_out x hxBand)
    · exact isCriticalPt_congr_of_eventuallyEq (hf_mod_ev_out x hxTp)
  have hnd_iff : ∀ x : M, IsNondegenerateCrit n f_mod x ↔ IsNondegenerateCrit n f x := by
    intro x
    by_cases hxTp : x ∈ T_p
    · by_cases hxBand : f x ∈ Ioo a₀ b₀
      · by_cases hxp : x = p
        · subst hxp
          rw [isNondegenerateCrit_congr_of_eventuallyEq hf_mod_ev_p,
            isNondegenerateCrit_add_const_iff' (c_new - f x) ((hf x).mdifferentiableAt (by simp))]
        · have hnot_f : ¬ IsCriticalPt n f x := fun hc_f => hxp (hTp_crit x hxTp hxBand hc_f)
          have hnot_mod : ¬ IsCriticalPt n f_mod x := by
            intro hcm
            have hmem : x ∈ {y : M | IsCriticalPt n f_mod y} := hcm
            rw [hcrit_eq] at hmem
            exact hnot_f hmem
          exact iff_of_false (fun h => hnot_mod h.1) (fun h => hnot_f h.1)
      · exact isNondegenerateCrit_congr_of_eventuallyEq (hf_mod_ev_band_out x hxBand)
    · exact isNondegenerateCrit_congr_of_eventuallyEq (hf_mod_ev_out x hxTp)
  refine ⟨f_mod, hf_mod_sm, hfp_eq, hf_mod_Tq q hq_mem, hf_mod_Tq, hf_mod_out,
    ⟨a', b', lt_of_le_of_lt ha₀ ha', lt_of_lt_of_le hb' hb₀, fun x hx => ?_⟩, hcrit_eq, hnd_iff⟩
  rcases hx with hle | hge
  · simp [f_mod, hφ_le (f x) hle]; ring
  · simp [f_mod, hφ_ge (f x) hge]; ring

end HeightLocalizedMilnor

/-! ## Part 3 — `C^∞` Morse Lemma on `ℝⁿ` and General Smooth `n`-Manifolds -/

section SmoothMorseLemma

/-- **`C^∞` Quadratic Hadamard Lemma at a Critical Point**:
If `f : ℝⁿ → ℝ` is `C^∞` on `B(0, r)` (`0 < r`) with `f 0 = 0` and `Df(0) = 0`, then there
exists a symmetric-matrix-valued **`C^∞`** map `H : ℝⁿ → Matrix (Fin n) (Fin n) ℝ` on `B(0, r)`
such that `f x = ∑ i, ∑ j, x i * H x i j * x j` on `B(0, r)` and `H 0 = (1/2) • Hess f(0)`. -/
theorem hadamard_quadratic_critical_smooth
    {n : ℕ} {r : ℝ} (hr : 0 < r) {f : Euc n → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Metric.ball (0 : Euc n) r))
    (hf0 : f 0 = 0) (hdf0 : fderiv ℝ f 0 = 0) :
    ∃ H : Euc n → Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, ContDiffOn ℝ ∞ (fun x => H x i j) (Metric.ball (0 : Euc n) r)) ∧
      (∀ x ∈ Metric.ball (0 : Euc n) r, (H x).IsSymm) ∧
      (∀ x ∈ Metric.ball (0 : Euc n) r, f x = ∑ i : Fin n, ∑ j : Fin n, x i * H x i j * x j) ∧
      (∀ i j, H 0 i j = (1 / 2 : ℝ) * hessianMatrix f 0 i j) := by
  let g : Fin n → Euc n → ℝ := fun i x =>
    ∫ t in (0 : ℝ)..1, fderiv ℝ f (t • x) (EuclideanSpace.single i (1 : ℝ))
  let Ω : Set (Euc n × ℝ) := {p : Euc n × ℝ | p.2 • p.1 ∈ Metric.ball (0 : Euc n) r}
  have hΩ_open : IsOpen Ω := Metric.isOpen_ball.preimage (continuous_snd.smul continuous_fst)
  have hballΩ : Metric.ball (0 : Euc n) r ×ˢ Set.Icc (0 : ℝ) 1 ⊆ Ω := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    change t • x ∈ Metric.ball (0 : Euc n) r
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right ht.2 (norm_nonneg x)) hx
  have hf_fd : ContDiffOn ℝ ∞ (fderiv ℝ f) (Metric.ball (0 : Euc n) r) :=
    hf.fderiv_of_isOpen Metric.isOpen_ball (by simp)
  have hg_cd : ∀ i, ContDiffOn ℝ ∞ (g i) (Metric.ball (0 : Euc n) r) := fun i =>
    contDiffOn_intervalIntegral_zero_one_infty Metric.isOpen_ball hΩ_open hballΩ
      ((hf_fd.comp (contDiff_snd.smul contDiff_fst).contDiffOn (fun _ hp => hp)).clm_apply
        contDiffOn_const)
  have hg0 : ∀ i, g i 0 = 0 := fun i => by simp [g, hdf0]
  have hf_rep : ∀ x ∈ Metric.ball (0 : Euc n) r, f x = ∑ i : Fin n, x i * g i x := by
    intro x hx
    have hline : ∀ t ∈ Set.uIcc (0 : ℝ) 1, t • x ∈ Metric.ball (0 : Euc n) r := fun t ht =>
      smul_mem_ball_of_mem_Icc hx (by rwa [Set.uIcc_of_le zero_le_one] at ht)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => f (s • x)) (fderiv ℝ f (t • x) x) t := by
      intro t ht
      have hdiff : HasFDerivAt f (fderiv ℝ f (t • x)) (t • x) :=
        ((hf.contDiffAt (Metric.isOpen_ball.mem_nhds (hline t ht))).differentiableAt
          (by simp)).hasFDerivAt
      exact hdiff.comp_hasDerivAt t (by simpa using (hasDerivAt_id t).smul_const x)
    have hcont_deriv : ContinuousOn (fun t : ℝ => fderiv ℝ f (t • x) x) (Set.uIcc 0 1) :=
      (ContinuousLinearMap.apply ℝ ℝ x).continuous.comp_continuousOn
        (hf_fd.continuousOn.comp (continuousOn_id.smul continuousOn_const) hline)
    have hfx : f x = ∫ t in (0 : ℝ)..1, fderiv ℝ f (t • x) x := by
      simpa [hf0] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        hcont_deriv.intervalIntegrable).symm
    rw [hfx]
    have hsum_eq : ∀ t : ℝ, fderiv ℝ f (t • x) x =
        ∑ i : Fin n, x i * fderiv ℝ f (t • x) (EuclideanSpace.single i (1 : ℝ)) := by
      intro t
      nth_rw 2 [euc_eq_sum_single x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
    simp_rw [hsum_eq]
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _
    · intro i _
      exact (continuousOn_const.mul
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.comp_continuousOn
          (hf_fd.continuousOn.comp (continuousOn_id.smul continuousOn_const) hline))).intervalIntegrable
  have hg_fderiv0 : ∀ i j,
      fderiv ℝ (g i) 0 (EuclideanSpace.single j (1 : ℝ)) = (1 / 2 : ℝ) * hessianMatrix f 0 i j := by
    intro i j
    let φ : Euc n → ℝ := fun y => fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))
    have hφ_c1 : ContDiffOn ℝ 1 φ (Metric.ball (0 : Euc n) r) :=
      (hf_fd.of_le (by simp)).clm_apply contDiffOn_const
    let F : Euc n × ℝ → ℝ := fun p => φ (p.2 • p.1)
    have hF_c1 : ContDiffOn ℝ 1 F Ω :=
      hφ_c1.comp (contDiff_snd.smul contDiff_fst).contDiffOn (fun _ hp => hp)
    have hfd_g : HasFDerivAt (g i)
        (∫ t in (0 : ℝ)..1, (fderiv ℝ F (0, t)).comp (ContinuousLinearMap.inl ℝ (Euc n) ℝ)) 0 :=
      hasFDerivAt_intervalIntegral_zero_one hΩ_open hballΩ hF_c1 (Metric.mem_ball_self hr)
    have hF_inl : ∀ t : ℝ,
        ((fderiv ℝ F (0, t)).comp (ContinuousLinearMap.inl ℝ (Euc n) ℝ)) =
          t • fderiv ℝ φ 0 := by
      intro t
      have hφ_diff : HasFDerivAt φ (fderiv ℝ φ 0) ((fun p : Euc n × ℝ => p.2 • p.1) ((0 : Euc n), t)) := by
        simpa using
          ((hφ_c1.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).differentiableAt
            one_ne_zero).hasFDerivAt
      have hsmul_diff : HasFDerivAt (fun p : Euc n × ℝ => p.2 • p.1)
          (t • ContinuousLinearMap.fst ℝ (Euc n) ℝ) ((0 : Euc n), t) := by
        have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : Euc n), t))).smul
          (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : Euc n), t)))
        convert h using 1
        apply ContinuousLinearMap.ext
        rintro ⟨u, s⟩
        simp
      have hF_diff : HasFDerivAt F ((fderiv ℝ φ 0).comp (t • ContinuousLinearMap.fst ℝ (Euc n) ℝ))
          ((0 : Euc n), t) := by
        exact HasFDerivAt.comp ((0 : Euc n), t) hφ_diff hsmul_diff
      rw [hF_diff.fderiv]
      apply ContinuousLinearMap.ext
      intro u
      simp
    rw [hfd_g.fderiv]
    simp_rw [hF_inl]
    have hlin : (∫ t in (0 : ℝ)..1, t • fderiv ℝ φ 0) (EuclideanSpace.single j (1 : ℝ)) =
        ∫ t in (0 : ℝ)..1, (t • fderiv ℝ φ 0) (EuclideanSpace.single j (1 : ℝ)) := by
      have hint : IntervalIntegrable (fun t : ℝ => t • fderiv ℝ φ 0) MeasureTheory.volume 0 1 :=
        (continuous_id.smul continuous_const).continuousOn.intervalIntegrable
      exact (ContinuousLinearMap.intervalIntegral_comp_comm
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))) hint).symm
    rw [hlin]
    simp only [smul_apply, smul_eq_mul]
    rw [intervalIntegral.integral_mul_const, integral_id]
    simp [hessianMatrix, φ]
  have hstep2 : ∀ i, ∃ h_i : Fin n → Euc n → ℝ,
      (∀ j, ContDiffOn ℝ ∞ (h_i j) (Metric.ball (0 : Euc n) r)) ∧
      (∀ x ∈ Metric.ball (0 : Euc n) r, g i x = ∑ j : Fin n, x j * h_i j x) ∧
      (∀ j, h_i j 0 = fderiv ℝ (g i) 0 (EuclideanSpace.single j (1 : ℝ))) :=
    fun i => hadamard_lemma_smooth hr (hg_cd i) (hg0 i)
  choose h hh_cd hh_rep hh0 using hstep2
  let H : Euc n → Matrix (Fin n) (Fin n) ℝ :=
    fun x => Matrix.of fun i j => (h i j x + h j i x) / 2
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact ((hh_cd i j).add (hh_cd j i)).div_const 2
  · intro x _
    ext i j
    simp [H, add_comm]
  · intro x hx
    have h1 : f x = ∑ i : Fin n, ∑ j : Fin n, x i * h i j x * x j := by
      rw [hf_rep x hx]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hh_rep i x hx, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ i : Fin n, ∑ j : Fin n, x i * h j i x * x j =
        ∑ i : Fin n, ∑ j : Fin n, x i * h i j x * x j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h3 : ∑ i : Fin n, ∑ j : Fin n, x i * H x i j * x j =
        ((∑ i : Fin n, ∑ j : Fin n, x i * h i j x * x j) +
          (∑ i : Fin n, ∑ j : Fin n, x i * h j i x * x j)) / 2 := by
      simp only [H, Matrix.of_apply]
      have hterm : ∀ i j : Fin n,
          x i * ((h i j x + h j i x) / 2) * x j =
            (x i * h i j x * x j + x i * h j i x * x j) / 2 := fun i j => by ring
      simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib]
    rw [h3, h2, ← h1]
    ring
  · intro i j
    have hsymm := hessianMatrix_isSymm
      ((hf.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).of_le (by simp))
    have hji : hessianMatrix f 0 j i = hessianMatrix f 0 i j := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm i) j
    simp only [H, Matrix.of_apply, hh0, hg_fderiv0, hji]
    ring

/-- **Local `C^∞` Symmetric Square Root on an Open Neighborhood of `J = morseSignMatrix n p`**:
Upgrades `exists_local_sym_sqrt` to return an open neighborhood `W ∋ Jsub` on which `Φ` is
`ContDiffOn ℝ ∞ Φ W` and satisfies `(Φ A).1 * J * (Φ A).1 = A.1`. -/
private lemma exists_local_sym_sqrt_open (n p : ℕ) :
    let J := morseSignMatrix n p
    ∃ (W : Set (symMatrixSubmodule n)) (Φ : symMatrixSubmodule n → symMatrixSubmodule n),
      IsOpen W ∧ (⟨J, morseSignMatrix_isSymm n p⟩ : symMatrixSubmodule n) ∈ W ∧
      ContDiffOn ℝ ∞ Φ W ∧
      Φ ⟨J, morseSignMatrix_isSymm n p⟩ = ⟨J, morseSignMatrix_isSymm n p⟩ ∧
      ∀ A ∈ W, (Φ A).1 * J * (Φ A).1 = A.1 := by
  let J := morseSignMatrix n p
  have hJ_symm : J.IsSymm := morseSignMatrix_isSymm n p
  have hJJ : J * J = 1 := morseSignMatrix_mul_self n p
  let Jsub : symMatrixSubmodule n := ⟨J, hJ_symm⟩
  let Ψ : symMatrixSubmodule n → symMatrixSubmodule n :=
    fun S => symPartCLM n (S.1 * J * S.1)
  have hΨ_val : ∀ S : symMatrixSubmodule n, (Ψ S).1 = S.1 * J * S.1 := by
    intro S
    refine symPartCLM_of_isSymm ?_
    show (S.1 * J * S.1)ᵀ = S.1 * J * S.1
    rw [Matrix.transpose_mul, Matrix.transpose_mul, S.2.eq, hJ_symm.eq, Matrix.mul_assoc]
  have hΨ_smooth : ContDiff ℝ ∞ Ψ := by
    have hval : ContDiff ℝ ∞ (fun S : symMatrixSubmodule n => S.1) :=
      (symMatrixSubmodule n).subtypeL.contDiff
    exact (symPartCLM n).contDiff.comp ((hval.mul contDiff_const).mul hval)
  let twoCLM : symMatrixSubmodule n ≃L[ℝ] symMatrixSubmodule n :=
    { toLinearEquiv :=
        { toFun := fun X => (2 : ℝ) • X
          invFun := fun X => (1 / 2 : ℝ) • X
          map_add' := fun X Y => smul_add 2 X Y
          map_smul' := fun c X => smul_comm 2 c X
          left_inv := fun X => by simp [smul_smul]
          right_inv := fun X => by simp [smul_smul] }
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hΨ_fderiv : HasFDerivAt Ψ (twoCLM : symMatrixSubmodule n →L[ℝ] symMatrixSubmodule n) Jsub := by
    refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
    have hrem : ∀ X : symMatrixSubmodule n,
        Ψ (Jsub + X) - Ψ Jsub - (twoCLM : symMatrixSubmodule n →L[ℝ] symMatrixSubmodule n) X =
          symPartCLM n (X.1 * J * X.1) := by
      intro X
      apply Subtype.ext
      have h1 : (Ψ (Jsub + X)).1 = (J + X.1) * J * (J + X.1) := hΨ_val (Jsub + X)
      have h2 : (Ψ Jsub).1 = J := by
        rw [hΨ_val]; change J * J * J = J; rw [hJJ, Matrix.one_mul]
      have h3 : (symPartCLM n (X.1 * J * X.1)).1 = X.1 * J * X.1 := by
        refine symPartCLM_of_isSymm ?_
        show (X.1 * J * X.1)ᵀ = X.1 * J * X.1
        rw [Matrix.transpose_mul, Matrix.transpose_mul, X.2.eq, hJ_symm.eq, Matrix.mul_assoc]
      have h4 : ((twoCLM : symMatrixSubmodule n →L[ℝ] symMatrixSubmodule n) X).1 =
          X.1 + X.1 := by
        change ((2 : ℝ) • X).1 = X.1 + X.1
        rw [SetLike.val_smul, two_smul]
      simp only [Submodule.coe_sub, h1, h2, h3, h4]
      rw [add_mul, mul_add, add_mul, add_mul, hJJ, Matrix.one_mul, Matrix.one_mul,
        Matrix.mul_assoc, hJJ, Matrix.mul_one]
      abel
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hpos : 0 < c / (‖J‖ + 1) := div_pos hc (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : symMatrixSubmodule n) hpos] with X hX
    rw [Metric.mem_ball, dist_zero_right] at hX
    have hnorm : ‖symPartCLM n (X.1 * J * X.1)‖ ≤ ‖X‖ * ‖J‖ * ‖X‖ := by
      have h3 : (symPartCLM n (X.1 * J * X.1)).1 = X.1 * J * X.1 := by
        refine symPartCLM_of_isSymm ?_
        show (X.1 * J * X.1)ᵀ = X.1 * J * X.1
        rw [Matrix.transpose_mul, Matrix.transpose_mul, X.2.eq, hJ_symm.eq, Matrix.mul_assoc]
      change ‖(symPartCLM n (X.1 * J * X.1)).1‖ ≤ ‖X.1‖ * ‖J‖ * ‖X.1‖
      rw [h3]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    refine (congrArg norm (hrem X)).trans_le ?_
    calc ‖symPartCLM n (X.1 * J * X.1)‖
      _ ≤ ‖X‖ * ‖J‖ * ‖X‖ := hnorm
      _ ≤ (c / (‖J‖ + 1)) * ‖J‖ * ‖X‖ := by gcongr
      _ ≤ c * ‖X‖ := by
            gcongr
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith [norm_nonneg J]
  have hΨ_J : Ψ Jsub = Jsub := by
    apply Subtype.ext; rw [hΨ_val]; change J * J * J = J; rw [hJJ, Matrix.one_mul]
  let ph := hΨ_smooth.contDiffAt.toOpenPartialHomeomorph Ψ hΨ_fderiv (by simp)
  have hph_coe : (ph : symMatrixSubmodule n → symMatrixSubmodule n) = Ψ := rfl
  let U_reg : Set (symMatrixSubmodule n) := {S ∈ Set.univ | Function.Bijective (fderiv ℝ Ψ S)}
  have hU_reg_open : IsOpen U_reg := by
    have hcont : ContinuousOn (fderiv ℝ Ψ) Set.univ :=
      (hΨ_smooth.fderiv_right (m := (0 : WithTop ℕ∞)) (by simp)).continuous.continuousOn
    exact isOpen_bijective_clm_on isOpen_univ hcont
  let V₀ : Set (symMatrixSubmodule n) := ph.source ∩ U_reg
  have hV₀_open : IsOpen V₀ := ph.open_source.inter hU_reg_open
  have hJ_V₀ : Jsub ∈ V₀ :=
    ⟨hΨ_smooth.contDiffAt.mem_toOpenPartialHomeomorph_source hΨ_fderiv (by simp),
      ⟨mem_univ Jsub, by rw [hΨ_fderiv.fderiv]; exact twoCLM.bijective⟩⟩
  let W : Set (symMatrixSubmodule n) := ph '' V₀
  have hW_open : IsOpen W := ph.isOpen_image_of_subset_source hV₀_open inter_subset_left
  have hJ_W : Jsub ∈ W := ⟨Jsub, hJ_V₀, hΨ_J⟩
  have hsymm_maps : ∀ A ∈ W, ph.symm A ∈ V₀ := by
    rintro A ⟨S, hSV₀, rfl⟩; rw [ph.left_inv hSV₀.1]; exact hSV₀
  have hsymm_sm : ContDiffOn ℝ ∞ ph.symm W := by
    intro A hA
    have hSA : ph.symm A ∈ V₀ := hsymm_maps A hA
    let LA : symMatrixSubmodule n ≃L[ℝ] symMatrixSubmodule n :=
      (LinearEquiv.ofBijective (fderiv ℝ Ψ (ph.symm A)).toLinearMap hSA.2.2).toContinuousLinearEquiv
    have hLA_fd : HasFDerivAt Ψ (LA : symMatrixSubmodule n →L[ℝ] symMatrixSubmodule n) (ph.symm A) := by
      have hLeq : (LA : symMatrixSubmodule n →L[ℝ] symMatrixSubmodule n) = fderiv ℝ Ψ (ph.symm A) :=
        ContinuousLinearMap.ext fun _ => rfl
      rw [hLeq]
      exact (hΨ_smooth.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have hA_tgt : A ∈ ph.target := by
      obtain ⟨S, hSV₀, rfl⟩ := hA; exact ph.map_source hSV₀.1
    exact (ph.contDiffAt_symm hA_tgt hLA_fd hΨ_smooth.contDiffAt).contDiffWithinAt
  have hsymm_J : ph.symm Jsub = Jsub := by
    have h := ph.left_inv hJ_V₀.1
    rwa [hph_coe, hΨ_J] at h
  have hsymm_eq : ∀ A ∈ W, (ph.symm A).1 * J * (ph.symm A).1 = A.1 := by
    intro A hA
    obtain ⟨S, hSV₀, rfl⟩ := hA
    have hinv : Ψ (ph.symm (ph S)) = ph S := ph.right_inv (ph.map_source hSV₀.1)
    have hval := congrArg Subtype.val hinv
    rwa [hΨ_val] at hval
  exact ⟨W, ph.symm, hW_open, hJ_W, hsymm_sm, hsymm_J, hsymm_eq⟩

/-- **`C^∞` Local Congruence of Symmetric Matrices**:
Upgrades `TubularAndMorse.exists_smooth_congruence_diag` from `C¹` to **`C^∞`**. -/
theorem exists_smooth_congruence_diag_smooth
    {n : ℕ} {U₀ : Set (Euc n)} (hU₀ : IsOpen U₀) (h0U₀ : (0 : Euc n) ∈ U₀)
    {H : Euc n → Matrix (Fin n) (Fin n) ℝ}
    (hH_cd : ∀ i j, ContDiffOn ℝ ∞ (fun x => H x i j) U₀)
    (hH_symm : ∀ x ∈ U₀, (H x).IsSymm)
    (hH0_det : (H 0).det ≠ 0) :
    ∃ p ≤ n, ∃ U : Set (Euc n), IsOpen U ∧ (0 : Euc n) ∈ U ∧ U ⊆ U₀ ∧
      ∃ P : Euc n → Matrix (Fin n) (Fin n) ℝ,
        (∀ i j, ContDiffOn ℝ ∞ (fun x => P x i j) U) ∧
        (∀ x ∈ U, (P x).det ≠ 0) ∧
        (∀ x ∈ U, (P x)ᵀ * H x * P x = morseSignMatrix n p) := by
  obtain ⟨p, hp_le, C₀, hC₀_det, hC₀_eq⟩ := exists_congruence_morseSignMatrix (hH_symm 0 h0U₀) hH0_det
  let J := morseSignMatrix n p
  obtain ⟨W, Φ, hW_open, hJ_W, hΦ_sm, hΦ_J, hΦ_eq⟩ := exists_local_sym_sqrt_open n p
  have hH_mat : ContDiffOn ℝ ∞ H U₀ := contDiffOn_matrix_iff.mpr hH_cd
  let A_sym : Euc n → symMatrixSubmodule n := fun x => symPartCLM n (C₀ᵀ * H x * C₀)
  have hA_cd : ContDiffOn ℝ ∞ A_sym U₀ :=
    (symPartCLM n).contDiff.comp_contDiffOn ((contDiffOn_const.mul hH_mat).mul contDiffOn_const)
  have hA_val : ∀ x ∈ U₀, (A_sym x).1 = C₀ᵀ * H x * C₀ := by
    intro x hx
    refine symPartCLM_of_isSymm ?_
    show (C₀ᵀ * H x * C₀)ᵀ = C₀ᵀ * H x * C₀
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (hH_symm x hx).eq, Matrix.mul_assoc]
  have hA0 : A_sym 0 = ⟨morseSignMatrix n p, morseSignMatrix_isSymm n p⟩ := by
    apply Subtype.ext
    rw [hA_val 0 h0U₀]
    exact hC₀_eq
  let S : Euc n → Matrix (Fin n) (Fin n) ℝ := fun x => (Φ (A_sym x)).1
  let U₁ : Set (Euc n) := U₀ ∩ A_sym ⁻¹' W
  have hU₁_open : IsOpen U₁ := hA_cd.continuousOn.isOpen_inter_preimage hU₀ hW_open
  have h0U₁ : (0 : Euc n) ∈ U₁ := ⟨h0U₀, by show A_sym 0 ∈ W; rw [hA0]; exact hJ_W⟩
  have hS_sm : ContDiffOn ℝ ∞ S U₁ :=
    (symMatrixSubmodule n).subtypeL.contDiff.comp_contDiffOn
      (hΦ_sm.comp (hA_cd.mono inter_subset_left) (fun _ hx => hx.2))
  have hS0 : S 0 = J := by
    change (Φ (A_sym 0)).1 = morseSignMatrix n p
    rw [hA0, hΦ_J]
  have hS0_det : (S 0).det ≠ 0 := by
    rw [hS0]; exact morseSignMatrix_det_ne_zero n p
  let U : Set (Euc n) := U₁ ∩ {x | (S x).det ≠ 0}
  have hU_open : IsOpen U :=
    ((contDiff_matrix_det n).continuous.comp_continuousOn hS_sm.continuousOn).isOpen_inter_preimage
      hU₁_open isOpen_ne
  have h0U : (0 : Euc n) ∈ U := ⟨h0U₁, hS0_det⟩
  let P : Euc n → Matrix (Fin n) (Fin n) ℝ := fun x => C₀ * (S x)⁻¹
  have hP_sm : ContDiffOn ℝ ∞ P U := by
    intro x hx
    have hSx : ContDiffAt ℝ ∞ S x := hS_sm.contDiffAt (hU₁_open.mem_nhds hx.1)
    exact (contDiffAt_const.mul ((contDiffAt_matrix_inv hx.2).comp x hSx)).contDiffWithinAt
  refine ⟨p, hp_le, U, hU_open, h0U, fun x hx => hx.1.1, P, contDiffOn_matrix_iff.mp hP_sm, ?_, ?_⟩
  · intro x hx
    have hSdet : (S x).det ≠ 0 := hx.2
    have hSinv_det : (S x)⁻¹.det ≠ 0 := by
      intro h0
      have h1 : ((S x) * (S x)⁻¹).det = 0 := by rw [Matrix.det_mul, h0, mul_zero]
      rw [Matrix.mul_nonsing_inv (S x) (isUnit_iff_ne_zero.mpr hSdet), Matrix.det_one] at h1
      exact one_ne_zero h1
    rw [Matrix.det_mul]
    exact mul_ne_zero hC₀_det hSinv_det
  · intro x hx
    have hSdet : (S x).det ≠ 0 := hx.2
    have hSunit : IsUnit (S x).det := isUnit_iff_ne_zero.mpr hSdet
    have hS_symm : (S x).IsSymm := (Φ (A_sym x)).2
    have hSinv_symm : (S x)⁻¹ᵀ = (S x)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hS_symm.eq]
    have hsq : S x * J * S x = C₀ᵀ * H x * C₀ := by
      rw [← hA_val x hx.1.1]
      exact hΦ_eq (A_sym x) hx.1.2
    calc (P x)ᵀ * H x * P x
      _ = (S x)⁻¹ᵀ * (C₀ᵀ * H x * C₀) * (S x)⁻¹ := by
            simp only [P, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (S x)⁻¹ * (S x * J * S x) * (S x)⁻¹ := by rw [hSinv_symm, hsq]
      _ = ((S x)⁻¹ * S x) * J * (S x * (S x)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = J := by
            rw [Matrix.nonsing_inv_mul _ hSunit, Matrix.mul_nonsing_inv _ hSunit,
              Matrix.one_mul, Matrix.mul_one]

/-- **The `C^∞` Morse Lemma in `ℝⁿ`** (Milnor, *Morse Theory*, Lemma 2.2):
If `f : ℝⁿ → ℝ` is **`C^∞`** on an open neighborhood `U₀` of a non-degenerate critical point `x₀`,
there exist a Morse index `p ≤ n`, open neighborhoods `U ∋ 0` and `V ∋ x₀` (`V ⊆ U₀`), and a
**`C^∞` diffeomorphism** `φ : U ≃ₜ V` (with **`C^∞` inverse `ψ`** and `φ 0 = x₀`) such that
`f (φ y) = f x₀ + morseQuad p n y` for all `y ∈ U`. -/
theorem morse_lemma_smooth
    {n : ℕ} {f : Euc n → ℝ} {x₀ : Euc n} {U₀ : Set (Euc n)}
    (hU₀ : IsOpen U₀) (hx₀U₀ : x₀ ∈ U₀)
    (hf : ContDiffOn ℝ ∞ f U₀)
    (hcrit : fderiv ℝ f x₀ = 0)
    (hnondeg : (hessianMatrix f x₀).det ≠ 0) :
    ∃ p ≤ n, ∃ (U V : Set (Euc n)) (φ ψ : Euc n → Euc n) (e : U ≃ₜ V),
      IsOpen U ∧ (0 : Euc n) ∈ U ∧ IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U₀ ∧
      (∀ u : U, (e u).1 = φ u.1) ∧
      (∀ v : V, (e.symm v).1 = ψ v.1) ∧
      φ 0 = x₀ ∧
      ContDiffOn ℝ ∞ φ U ∧ ContDiffOn ℝ ∞ ψ V ∧
      (∀ y ∈ U, f (φ y) = f x₀ + morseQuad p n y) := by
  obtain ⟨r, hr_pos, hball_sub⟩ := Metric.isOpen_iff.mp hU₀ x₀ hx₀U₀
  let f₀ : Euc n → ℝ := fun z => f (x₀ + z) - f x₀
  have hshift_maps : Set.MapsTo (fun z : Euc n => x₀ + z) (Metric.ball 0 r) U₀ := by
    intro z hz
    apply hball_sub
    simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hf₀_sm : ContDiffOn ℝ ∞ f₀ (Metric.ball (0 : Euc n) r) :=
    (hf.comp (contDiffOn_const.add contDiffOn_id) hshift_maps).sub contDiffOn_const
  have hf₀_0 : f₀ 0 = 0 := by simp [f₀]
  have hf₀_fd : ∀ z ∈ Metric.ball (0 : Euc n) r, fderiv ℝ f₀ z = fderiv ℝ f (x₀ + z) := by
    intro z hz
    have hdiff : HasFDerivAt f (fderiv ℝ f (x₀ + z)) (x₀ + z) :=
      ((hf.contDiffAt (hU₀.mem_nhds (hshift_maps hz))).differentiableAt (by simp)).hasFDerivAt
    have htrans : HasFDerivAt (fun w : Euc n => x₀ + w) (ContinuousLinearMap.id ℝ (Euc n)) z :=
      (hasFDerivAt_id z).const_add x₀
    have hcomp : HasFDerivAt f₀ ((fderiv ℝ f (x₀ + z)).comp (ContinuousLinearMap.id ℝ (Euc n))) z :=
      (hdiff.comp z htrans).sub_const (f x₀)
    simpa using hcomp.fderiv
  have hf₀_crit : fderiv ℝ f₀ 0 = 0 := by
    rw [hf₀_fd 0 (Metric.mem_ball_self hr_pos), add_zero, hcrit]
  have hf₀_hess : hessianMatrix f₀ 0 = hessianMatrix f x₀ := by
    ext i j
    simp only [hessianMatrix, Matrix.of_apply]
    have hev : (fun z => fderiv ℝ f₀ z (EuclideanSpace.single i (1 : ℝ))) =ᶠ[𝓝 (0 : Euc n)]
        (fun z => fderiv ℝ f (x₀ + z) (EuclideanSpace.single i (1 : ℝ))) := by
      filter_upwards [Metric.ball_mem_nhds 0 hr_pos] with z hz
      rw [hf₀_fd z hz]
    rw [hev.fderiv_eq]
    have h1 : ContDiffAt ℝ 1 (fun y => fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))) x₀ := by
      have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) U₀ := hf.fderiv_of_isOpen hU₀ (by simp)
      exact ((hfd.contDiffAt (hU₀.mem_nhds hx₀U₀)).of_le (by simp)).clm_apply contDiffAt_const
    have hdiff : HasFDerivAt (fun y => fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ)))
        (fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))) x₀) (x₀ + 0) := by
      rw [add_zero]
      exact (h1.differentiableAt one_ne_zero).hasFDerivAt
    have htrans : HasFDerivAt (fun z : Euc n => x₀ + z) (ContinuousLinearMap.id ℝ (Euc n)) 0 :=
      (hasFDerivAt_id (0 : Euc n)).const_add x₀
    have hc : HasFDerivAt (fun z : Euc n => fderiv ℝ f (x₀ + z) (EuclideanSpace.single i (1 : ℝ)))
        ((fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))) x₀).comp
          (ContinuousLinearMap.id ℝ (Euc n))) 0 := hdiff.comp (0 : Euc n) htrans
    simpa using congrArg (fun L : Euc n →L[ℝ] ℝ => L (EuclideanSpace.single j (1 : ℝ))) hc.fderiv
  obtain ⟨H, hH_sm, hH_symm, hH_rep, hH0⟩ :=
    hadamard_quadratic_critical_smooth hr_pos hf₀_sm hf₀_0 hf₀_crit
  have hH0_det : (H 0).det ≠ 0 := by
    have hH0_eq : H 0 = (1 / 2 : ℝ) • hessianMatrix f x₀ := by
      ext i j; rw [hH0 i j, hf₀_hess]; simp
    rw [hH0_eq, Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero n (by norm_num)) hnondeg
  obtain ⟨p, hp_le, U₁, hU₁_open, h0U₁, hU₁_ball, P, hP_sm, hP_det, hP_eq⟩ :=
    exists_smooth_congruence_diag_smooth Metric.isOpen_ball (Metric.mem_ball_self hr_pos)
      hH_sm hH_symm hH0_det
  let J := morseSignMatrix n p
  let Q : Euc n → Matrix (Fin n) (Fin n) ℝ := fun z => (P z)⁻¹
  have hQ_sm : ContDiffOn ℝ ∞ Q U₁ := by
    intro z hz
    have hPz : ContDiffAt ℝ ∞ P z :=
      (contDiffOn_matrix_iff.mpr hP_sm).contDiffAt (hU₁_open.mem_nhds hz)
    exact ((contDiffAt_matrix_inv (hP_det z hz)).comp z hPz).contDiffWithinAt
  have hQ_eq : ∀ z ∈ U₁, (Q z)ᵀ * J * Q z = H z := by
    intro z hz
    have hPunit : IsUnit (P z).det := isUnit_iff_ne_zero.mpr (hP_det z hz)
    have hPt : (Q z)ᵀ * (P z)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hPunit, Matrix.transpose_one]
    have hJeq : J = (P z)ᵀ * H z * P z := (hP_eq z hz).symm
    calc (Q z)ᵀ * J * Q z
      _ = (Q z)ᵀ * ((P z)ᵀ * H z * P z) * Q z := by rw [hJeq]
      _ = ((Q z)ᵀ * (P z)ᵀ) * H z * (P z * Q z) := by simp only [Matrix.mul_assoc]
      _ = H z := by rw [hPt, Matrix.mul_nonsing_inv _ hPunit, Matrix.one_mul, Matrix.mul_one]
  let toEuc : (Fin n → ℝ) ≃L[ℝ] Euc n :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv
  let y : Euc n → Euc n := fun z => toEuc (Q z *ᵥ z.ofLp)
  have hy_0 : y 0 = 0 := by ext i; simp [y, toEuc]
  have hy_sm : ContDiffOn ℝ ∞ y U₁ := by
    have hcoord : ∀ i : Fin n, ContDiffOn ℝ ∞ (fun z : Euc n => (Q z *ᵥ z.ofLp) i) U₁ := by
      intro i
      have heq : (fun z : Euc n => (Q z *ᵥ z.ofLp) i) =
          fun z : Euc n => ∑ j : Fin n, Q z i j * z j := by
        ext z; simp [Matrix.mulVec, dotProduct]
      rw [heq]
      refine ContDiffOn.sum fun j _ => ?_
      exact ((contDiffOn_matrix_iff.mp hQ_sm) i j).mul
        (EuclideanSpace.proj j : Euc n →L[ℝ] ℝ).contDiff.contDiffOn
    exact toEuc.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hcoord)
  let L₀ : Euc n ≃L[ℝ] Euc n :=
    (LinearEquiv.ofLinearMap
      { toFun := fun v => toEuc (Q 0 *ᵥ v.ofLp)
        map_add' := fun u v => by ext i; simp [toEuc, Matrix.mulVec_add]
        map_smul' := fun c v => by ext i; simp [toEuc, Matrix.mulVec_smul] }
      { toFun := fun v => toEuc (P 0 *ᵥ v.ofLp)
        map_add' := fun u v => by ext i; simp [toEuc, Matrix.mulVec_add]
        map_smul' := fun c v => by ext i; simp [toEuc, Matrix.mulVec_smul] }
      (by
        ext v i
        change (Q 0 *ᵥ (P 0 *ᵥ v.ofLp)) i = v.ofLp i
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hP_det 0 h0U₁)),
          Matrix.one_mulVec])
      (by
        ext v i
        change (P 0 *ᵥ (Q 0 *ᵥ v.ofLp)) i = v.ofLp i
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hP_det 0 h0U₁)),
          Matrix.one_mulVec])).toContinuousLinearEquiv
  have hy_fderiv0 : HasFDerivAt y (L₀ : Euc n →L[ℝ] Euc n) 0 := by
    have hcoord_fd : HasFDerivAt (fun z : Euc n => Q z *ᵥ z.ofLp)
        (ContinuousLinearMap.pi fun i =>
          ∑ j : Fin n, (Q 0 i j) • (EuclideanSpace.proj j : Euc n →L[ℝ] ℝ)) 0 := by
      rw [hasFDerivAt_pi]
      intro i
      have heq : (fun z : Euc n => (Q z *ᵥ z.ofLp) i) =
          fun z : Euc n => ∑ j : Fin n, Q z i j * z j := by
        ext z; simp [Matrix.mulVec, dotProduct]
      rw [heq]
      refine HasFDerivAt.fun_sum fun j _ => ?_
      have hQij_diff : HasFDerivAt (fun z => Q z i j) (fderiv ℝ (fun z => Q z i j) 0) 0 :=
        (((contDiffOn_matrix_iff.mp hQ_sm i j).contDiffAt
          (hU₁_open.mem_nhds h0U₁)).differentiableAt (by simp)).hasFDerivAt
      have hmul : HasFDerivAt (fun z : Euc n => Q z i j * z j)
          (Q 0 i j • (EuclideanSpace.proj j : Euc n →L[ℝ] ℝ) +
            ((EuclideanSpace.proj j : Euc n →L[ℝ] ℝ) 0) • fderiv ℝ (fun z => Q z i j) 0) 0 :=
        hQij_diff.mul (EuclideanSpace.proj j : Euc n →L[ℝ] ℝ).hasFDerivAt
      simpa using hmul
    have hcomp : HasFDerivAt y
        ((toEuc : (Fin n → ℝ) →L[ℝ] Euc n).comp
          (ContinuousLinearMap.pi fun i =>
            ∑ j : Fin n, (Q 0 i j) • (EuclideanSpace.proj j : Euc n →L[ℝ] ℝ))) 0 :=
      toEuc.hasFDerivAt.comp (0 : Euc n) hcoord_fd
    convert hcomp using 1
    apply ContinuousLinearMap.ext
    intro v; ext i; simp [L₀, toEuc, Matrix.mulVec, dotProduct]
  have hy_cd0 : ContDiffAt ℝ ∞ y 0 := hy_sm.contDiffAt (hU₁_open.mem_nhds h0U₁)
  let ph := hy_cd0.toOpenPartialHomeomorph y hy_fderiv0 (by simp)
  have hph_coe : (ph : Euc n → Euc n) = y := rfl
  let U_reg : Set (Euc n) := {z ∈ U₁ | Function.Bijective (fderiv ℝ y z)}
  have hU_reg_open : IsOpen U_reg :=
    isOpen_bijective_clm_on hU₁_open (hy_sm.fderiv_of_isOpen hU₁_open (m := (0 : WithTop ℕ∞)) (by simp)).continuousOn
  let V₀ : Set (Euc n) := ph.source ∩ U_reg
  have hV₀_open : IsOpen V₀ := ph.open_source.inter hU_reg_open
  have h0V₀ : (0 : Euc n) ∈ V₀ :=
    ⟨hy_cd0.mem_toOpenPartialHomeomorph_source hy_fderiv0 (by simp),
      h0U₁, by rw [hy_fderiv0.fderiv]; exact L₀.bijective⟩
  let U : Set (Euc n) := ph '' V₀
  have hU_open : IsOpen U := ph.isOpen_image_of_subset_source hV₀_open inter_subset_left
  have h0U : (0 : Euc n) ∈ U := ⟨0, h0V₀, hy_0⟩
  let V : Set (Euc n) := (fun z : Euc n => x₀ + z) '' V₀
  have hV_open : IsOpen V := by
    have hpre : V = (fun x : Euc n => x - x₀) ⁻¹' V₀ := by
      ext x; simp only [V, mem_image, mem_preimage]
      exact ⟨by rintro ⟨z, hz, rfl⟩; simpa using hz, fun hx => ⟨x - x₀, hx, by abel⟩⟩
    rw [hpre]; exact hV₀_open.preimage (continuous_id.sub continuous_const)
  have hx₀V : x₀ ∈ V := ⟨0, h0V₀, add_zero x₀⟩
  have hVU₀ : V ⊆ U₀ := by
    rintro _ ⟨z, hzV₀, rfl⟩
    exact hshift_maps (hU₁_ball hzV₀.2.1)
  let φ : Euc n → Euc n := fun u => x₀ + ph.symm u
  let ψ : Euc n → Euc n := fun x => y (x - x₀)
  have hph_left : ∀ z ∈ V₀, ph.symm (y z) = z := fun z hz => by
    simpa [hph_coe] using ph.left_inv hz.1
  have hφ_maps : ∀ u ∈ U, ph.symm u ∈ V₀ := by
    rintro u ⟨z, hzV₀, rfl⟩; rw [ph.left_inv hzV₀.1]; exact hzV₀
  have hφ_maps_V : ∀ u ∈ U, φ u ∈ V := fun u hu => ⟨ph.symm u, hφ_maps u hu, rfl⟩
  have hψ_maps_U : ∀ x ∈ V, ψ x ∈ U := by
    rintro _ ⟨z, hzV₀, rfl⟩; exact ⟨z, hzV₀, by simp [ψ, hph_coe]⟩
  have hleft : Set.LeftInvOn ψ φ U := by
    rintro u ⟨z, hzV₀, rfl⟩; simp only [φ, ψ, hph_coe, add_sub_cancel_left]; rw [hph_left z hzV₀]
  have hright : Set.RightInvOn ψ φ V := by
    rintro _ ⟨z, hzV₀, rfl⟩; simp only [φ, ψ, add_sub_cancel_left]; rw [hph_left z hzV₀]
  have hph_symm_sm : ContDiffOn ℝ ∞ ph.symm U := by
    intro u hu
    have hzu : ph.symm u ∈ V₀ := hφ_maps u hu
    have hy_cdz : ContDiffAt ℝ ∞ y (ph.symm u) :=
      hy_sm.contDiffAt (hU₁_open.mem_nhds hzu.2.1)
    let Lz : Euc n ≃L[ℝ] Euc n :=
      (LinearEquiv.ofBijective (fderiv ℝ y (ph.symm u)).toLinearMap hzu.2.2).toContinuousLinearEquiv
    have hLz_fd : HasFDerivAt y (Lz : Euc n →L[ℝ] Euc n) (ph.symm u) := by
      have hLeq : (Lz : Euc n →L[ℝ] Euc n) = fderiv ℝ y (ph.symm u) :=
        ContinuousLinearMap.ext fun _ => rfl
      rw [hLeq]
      exact (hy_cdz.differentiableAt (by simp)).hasFDerivAt
    have hu_tgt : u ∈ ph.target := by
      obtain ⟨z, hzV₀, rfl⟩ := hu; exact ph.map_source hzV₀.1
    exact (ph.contDiffAt_symm hu_tgt hLz_fd hy_cdz).contDiffWithinAt
  have hφ_sm : ContDiffOn ℝ ∞ φ U := contDiffOn_const.add hph_symm_sm
  have hψ_sm : ContDiffOn ℝ ∞ ψ V := by
    refine hy_sm.comp (contDiffOn_id.sub contDiffOn_const) ?_
    rintro _ ⟨z, hzV₀, rfl⟩; simpa using hzV₀.2.1
  let e : U ≃ₜ V :=
    { toFun := fun u => ⟨φ u.1, hφ_maps_V u.1 u.2⟩
      invFun := fun v => ⟨ψ v.1, hψ_maps_U v.1 v.2⟩
      left_inv := fun u => Subtype.ext (hleft u.2)
      right_inv := fun v => Subtype.ext (hright v.2)
      continuous_toFun := Continuous.subtype_mk hφ_sm.continuousOn.domRestrict _
      continuous_invFun := Continuous.subtype_mk hψ_sm.continuousOn.domRestrict _ }
  have hφ0 : φ 0 = x₀ := by
    have h0' : ph.symm 0 = 0 := by have h := hph_left 0 h0V₀; rwa [hy_0] at h
    simp [φ, h0']
  have hquad : ∀ u ∈ U, f (φ u) = f x₀ + morseQuad p n u := by
    intro u hu
    let z := ph.symm u
    have hzV₀ : z ∈ V₀ := hφ_maps u hu
    have hzU₁ : z ∈ U₁ := hzV₀.2.1
    have hyz : y z = u := by
      obtain ⟨w, hwV₀, rfl⟩ := hu; simp only [z, hph_coe, hph_left w hwV₀]
    have hu_vec : u.ofLp = Q z *ᵥ z.ofLp := by rw [← hyz]; rfl
    have hf₀_val : f₀ z = ∑ i : Fin n, ∑ j : Fin n, z i * H z i j * z j :=
      hH_rep z (hU₁_ball hzU₁)
    have hdot1 : ∑ i : Fin n, ∑ j : Fin n, z i * H z i j * z j = z.ofLp ⬝ᵥ (H z *ᵥ z.ofLp) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hdot2 : z.ofLp ⬝ᵥ (H z *ᵥ z.ofLp) = u.ofLp ⬝ᵥ (J *ᵥ u.ofLp) := by
      rw [← hQ_eq z hzU₁, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← hu_vec]
    have hdot3 : u.ofLp ⬝ᵥ (J *ᵥ u.ofLp) = morseQuad p n u := by
      have hJvec : ∀ i : Fin n, (J *ᵥ u.ofLp) i = (if i.1 < p then (-1 : ℝ) else 1) * u i := fun i => by
        simp [J, morseSignMatrix, Matrix.mulVec_diagonal]
      have hdot_sum : u.ofLp ⬝ᵥ (J *ᵥ u.ofLp) =
          ∑ i : Fin n, (-(if i.1 < p then (u i) ^ 2 else 0) +
            (if p ≤ i.1 then (u i) ^ 2 else 0)) := by
        simp only [dotProduct, hJvec]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hlt : i.1 < p
        · have hge : ¬ p ≤ i.1 := not_le.mpr hlt
          simp [hlt, hge]; ring
        · have hge : p ≤ i.1 := not_lt.mp hlt
          simp [hlt, hge]; ring
      rw [hdot_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.sum_filter, ← Finset.sum_filter]
      unfold morseQuad
      ring
    have hf_sub : f (φ u) - f x₀ = morseQuad p n u := by
      change f₀ z = morseQuad p n u
      rw [hf₀_val, hdot1, hdot2, hdot3]
    linarith
  exact ⟨p, hp_le, U, V, φ, ψ, e, hU_open, h0U, hV_open, hx₀V, hVU₀,
    fun _ => rfl, fun _ => rfl, hφ0, hφ_sm, hψ_sm, hquad⟩

/-- **`C^∞` Morse Chart Theorem on General Smooth `n`-Manifolds**:
At ANY critical point `p` of a `C^∞` Morse function `f : M → ℝ` on ANY smooth `n`-manifold `M`,
there exist a Morse index `k ≤ n` and a **`C^∞` Morse coordinate chart**
`φ : OpenPartialHomeomorph M (Euc n)` (`ContMDiffOn ... ∞ φ φ.source` AND
`ContMDiffOn ... ∞ φ.symm φ.target`) with `p ∈ φ.source`, `φ p = 0`, and
`∀ y ∈ φ.target, f (φ.symm y) = f p + morseQuad k n y`. -/
theorem exists_smooth_morse_chart
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {f : M → ℝ} (hf_sm : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ f)
    (hf_morse : IsMorse n f) (p : M) (hp : IsCriticalPt n f p) :
    ∃ (k : ℕ) (_ : k ≤ n) (φ : OpenPartialHomeomorph M (Euc n)),
      p ∈ φ.source ∧ φ p = 0 ∧
      ContMDiffOn (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ φ φ.source ∧
      ContMDiffOn (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ φ.symm φ.target ∧
      (∀ y ∈ φ.target, f (φ.symm y) = f p + morseQuad k n y) := by
  let e := chartAt (Euc n) p
  have he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas p
  have hp_src : p ∈ e.source := mem_chart_source (Euc n) p
  let x₀ : Euc n := e p
  have hx₀_tgt : x₀ ∈ e.target := e.map_source hp_src
  let h : Euc n → ℝ := f ∘ e.symm
  have hh_sm : ContDiffOn ℝ ∞ h e.target :=
    contDiffOn_comp_chart_symm le_rfl he_max hf_sm
  have hnd := hf_morse p (mem_univ p) hp
  have hnd_e := (isNondegenerateCrit_iff_chart he_max hp_src ((hf_sm p).of_le (by norm_num))).mp hnd
  have hdet : (hessianMatrix h x₀).det ≠ 0 :=
    hessianMatrix_det_ne_zero_of_bijective
      ((hh_sm.contDiffAt (e.open_target.mem_nhds hx₀_tgt)).of_le (by norm_num)) hnd_e.2
  obtain ⟨k, hk_le, U_m, V_m, φ_m, ψ_m, e_m, hUm_open, h0Um, hVm_open, hx₀Vm, hVm_sub,
    he_m_to, he_m_inv, hφm0, hφm_sm, hψm_sm, hquad_m⟩ :=
    morse_lemma_smooth e.open_target hx₀_tgt hh_sm hnd_e.1 hdet
  have hleft_m : ∀ u ∈ U_m, ψ_m (φ_m u) = u := fun u hu => by
    have h1 := congrArg Subtype.val (e_m.symm_apply_apply ⟨u, hu⟩)
    rw [he_m_inv, he_m_to] at h1; exact h1
  have hright_m : ∀ v ∈ V_m, φ_m (ψ_m v) = v := fun v hv => by
    have h1 := congrArg Subtype.val (e_m.apply_symm_apply ⟨v, hv⟩)
    rw [he_m_to, he_m_inv] at h1; exact h1
  have hφm_maps : ∀ u ∈ U_m, φ_m u ∈ V_m := fun u hu => by
    rw [← he_m_to ⟨u, hu⟩]; exact (e_m ⟨u, hu⟩).2
  have hψm_maps : ∀ v ∈ V_m, ψ_m v ∈ U_m := fun v hv => by
    rw [← he_m_inv ⟨v, hv⟩]; exact (e_m.symm ⟨v, hv⟩).2
  let ph_m : OpenPartialHomeomorph (Euc n) (Euc n) :=
    { toFun := ψ_m
      invFun := φ_m
      source := V_m
      target := U_m
      map_source' := hψm_maps
      map_target' := hφm_maps
      left_inv' := hright_m
      right_inv' := hleft_m
      open_source := hVm_open
      open_target := hUm_open
      continuousOn_toFun := hψm_sm.continuousOn
      continuousOn_invFun := hφm_sm.continuousOn }
  let φ : OpenPartialHomeomorph M (Euc n) := e.trans ph_m
  have hφ_tgt : φ.target = U_m := by
    ext y
    simp only [φ, OpenPartialHomeomorph.trans_target, ph_m, Set.mem_inter_iff,
      Set.mem_preimage, and_iff_left_iff_imp]
    intro hy; exact hVm_sub (hφm_maps y hy)
  have hp_φ : p ∈ φ.source := ⟨hp_src, hx₀Vm⟩
  have hφ_p : φ p = 0 := by
    change ψ_m x₀ = 0
    have h1 := hleft_m 0 h0Um
    rwa [hφm0] at h1
  have he_sm : ContMDiffOn (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas he_max
  have hes_sm : ContMDiffOn (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ e.symm e.target :=
    contMDiffOn_symm_of_mem_maximalAtlas he_max
  have hφ_sm : ContMDiffOn (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ φ φ.source :=
    hψm_sm.contMDiffOn.comp (he_sm.mono (by exact fun x hx => hx.1))
      (fun x hx => hx.2)
  have hφs_sm : ContMDiffOn (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ φ.symm φ.target := by
    rw [hφ_tgt]
    exact hes_sm.comp hφm_sm.contMDiffOn (fun y hy => hVm_sub (hφm_maps y hy))
  have hquad : ∀ y ∈ φ.target, f (φ.symm y) = f p + morseQuad k n y := by
    intro y hy
    rw [hφ_tgt] at hy
    have h1 := hquad_m y hy
    have hfx₀ : h x₀ = f p := by simp [h, x₀, e.left_inv hp_src]
    rw [hfx₀] at h1
    exact h1
  exact ⟨k, hk_le, φ, hp_φ, hφ_p, hφ_sm, hφs_sm, hquad⟩

end SmoothMorseLemma

/-! ## Part 4 — `C^∞` Morse-Chart Hyperbolic Bump Lift & Flowbox Transport -/

section MorseChartBumpLift

private lemma mfderivReal_cast {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (f : M → ℝ) {x₁ x₂ : M} (h : x₁ = x₂) (v : TangentSpace (𝓘(ℝ, Euc n)) x₁) :
    mfderivReal n f x₂ (h ▸ v) = mfderivReal n f x₁ v := by
  subst h; rfl

private lemma mfderivReal_comp_euc {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] {f : M → ℝ} {γ : Euc n → M} {y : Euc n}
    (hf : MDifferentiableAt (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) f (γ y))
    (hγ : MDifferentiableAt (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) γ y) (w : Euc n) :
    mfderivReal n f (γ y) (mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) γ y w) =
      fderiv ℝ (f ∘ γ) y w := by
  let wT : TangentSpace (𝓘(ℝ, Euc n)) y := (tangentSpaceCastModel (𝓘(ℝ, Euc n)) y).symm w
  have hwT : (mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) γ y w) =
      (mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) γ y wT) := rfl
  have hcomp : mfderiv (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) (f ∘ γ) y =
      (mfderiv (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) f (γ y)).comp
        (mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) γ y) :=
    mfderiv_comp y hf hγ
  have h1 : mfderivReal n f (γ y) (mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) γ y wT) =
      mfderivReal n (f ∘ γ) y wT := by
    unfold mfderivReal
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hcomp,
      ContinuousLinearMap.comp_apply]
    rfl
  rw [hwT, h1, mfderivReal_eq_localRep (hf.comp y hγ)]
  simp [localRep, wT]

/-- **Exact `C^∞` Morse-Chart Hyperbolic Trajectory-Invariant Bump on ANY Smooth `n`-Manifold**:
Given ANY `C^∞` Morse function `f : M → ℝ` on ANY smooth `n`-manifold `M` and ANY critical point
`p` of `f`, constructs a **`C^∞` Morse chart `φ`** around `p` (index `k ≤ n`) and an explicit
**`C^∞` hyperbolic bump `ρ_loc : M → ℝ`** on `φ.source` with:
- `ρ_loc x ∈ Icc 0 1`, `ρ_loc =ᶠ[𝓝 p] fun _ => 1`,
- `ContMDiffOn (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ ρ_loc φ.source`,
- `∀ x ∈ φ.source, ε_hyp ≤ morseHyperbolicProd k n (φ x) → ρ_loc x = 0`, AND
- **FOR EVERY `x ∈ φ.source` with `x ≠ p`**, there exists `v : TangentSpace (𝓘(ℝ, Euc n)) x` with
  **`0 < mfderivReal n f x v` AND `mfderivReal n ρ_loc x v = 0`**! -/
theorem exists_morse_chart_invariant_bump
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {f : M → ℝ} (hf_sm : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ f)
    (hf_morse : IsMorse n f) (p : M) (hp : IsCriticalPt n f p)
    {ε_hyp : ℝ} (hε : 0 < ε_hyp) :
    ∃ (k : ℕ) (_ : k ≤ n) (φ : OpenPartialHomeomorph M (Euc n)) (ρ_loc : M → ℝ),
      p ∈ φ.source ∧ φ p = 0 ∧
      ContMDiffOn (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ φ φ.source ∧
      ContMDiffOn (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ φ.symm φ.target ∧
      (∀ y ∈ φ.target, f (φ.symm y) = f p + morseQuad k n y) ∧
      ContMDiffOn (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ ρ_loc φ.source ∧
      (∀ x, ρ_loc x ∈ Icc (0 : ℝ) 1) ∧
      (ρ_loc =ᶠ[𝓝 p] fun _ => (1 : ℝ)) ∧
      (∀ x ∈ φ.source, ε_hyp ≤ morseHyperbolicProd k n (φ x) → ρ_loc x = 0) ∧
      (∀ x ∈ φ.source, x ≠ p →
        ∃ v : TangentSpace (𝓘(ℝ, Euc n)) x,
          0 < mfderivReal n f x v ∧ mfderivReal n ρ_loc x v = 0) := by
  obtain ⟨k, hkn, φ, hp_src, hφp, hφ_sm, hφs_sm, hquad⟩ :=
    exists_smooth_morse_chart hf_sm hf_morse p hp
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := ε_hyp / 2
      rOut := ε_hyp
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let ρ_loc : M → ℝ := fun x => b (morseHyperbolicProd k n (φ x))
  have hρ_sm : ContMDiffOn (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ ρ_loc φ.source :=
    (b.contDiff.comp (contDiff_morseHyperbolicProd k n)).contMDiff.comp_contMDiffOn hφ_sm
  have hρ_Icc : ∀ x, ρ_loc x ∈ Icc (0 : ℝ) 1 := fun x => ⟨b.nonneg, b.le_one⟩
  have hρ_one : ρ_loc =ᶠ[𝓝 p] fun _ => (1 : ℝ) := by
    have hcont_at : ContinuousAt (fun x : M => morseHyperbolicProd k n (φ x)) p :=
      (contDiff_morseHyperbolicProd k n).continuous.continuousAt.comp (φ.continuousAt hp_src)
    have hval0 : morseHyperbolicProd k n (φ p) = 0 := by
      rw [hφp]; simp [morseHyperbolicProd, negNormSq, posNormSq]
    have hmem : ∀ᶠ x in 𝓝 p, morseHyperbolicProd k n (φ x) ∈ Metric.ball (0 : ℝ) (ε_hyp / 2) :=
      hcont_at.eventually (Metric.isOpen_ball.mem_nhds
        (by dsimp only; rw [hval0]; exact Metric.mem_ball_self (by positivity)))
    filter_upwards [hmem] with x hx
    exact b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  have hρ_zero : ∀ x ∈ φ.source, ε_hyp ≤ morseHyperbolicProd k n (φ x) → ρ_loc x = 0 := by
    intro x _ hge
    apply b.zero_of_le_dist
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (le_trans hε.le hge)]
    exact hge
  have hgrad : ∀ x ∈ φ.source, x ≠ p →
      ∃ v : TangentSpace (𝓘(ℝ, Euc n)) x,
        0 < mfderivReal n f x v ∧ mfderivReal n ρ_loc x v = 0 := by
    intro x hx hxp
    let y : Euc n := φ x
    have hy_tgt : y ∈ φ.target := φ.map_source hx
    have hy_ne : y ≠ 0 := by
      intro h0
      apply hxp
      have h1 : φ x = φ p := by rw [hφp]; exact h0
      exact φ.injOn hx hp_src h1
    have hφs_diff : MDifferentiableAt (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) φ.symm y :=
      (hφs_sm.contMDiffAt (φ.open_target.mem_nhds hy_tgt)).mdifferentiableAt (by simp)
    have hφ_left : φ.symm y = x := φ.left_inv hx
    let v_raw : TangentSpace (𝓘(ℝ, Euc n)) (φ.symm y) :=
      mfderiv (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) φ.symm y (morseGradVec k n y)
    let v : TangentSpace (𝓘(ℝ, Euc n)) x := hφ_left ▸ v_raw
    have hf_comp_eq : f ∘ φ.symm =ᶠ[𝓝 y] fun z : Euc n => f p + morseQuad k n z := by
      filter_upwards [φ.open_target.mem_nhds hy_tgt] with z hz
      exact hquad z hz
    have hρ_comp_eq : ρ_loc ∘ φ.symm =ᶠ[𝓝 y] fun z : Euc n => b (morseHyperbolicProd k n z) := by
      filter_upwards [φ.open_target.mem_nhds hy_tgt] with z hz
      simp [ρ_loc, φ.right_inv hz]
    have hfv_eq : mfderivReal n f x v = 2 * ‖y‖ ^ 2 := by
      rw [mfderivReal_cast f hφ_left v_raw,
        mfderivReal_comp_euc ((hf_sm (φ.symm y)).mdifferentiableAt (by simp)) hφs_diff,
        hf_comp_eq.fderiv_eq]
      have hadd : fderiv ℝ (fun z : Euc n => f p + morseQuad k n z) y =
          fderiv ℝ (morseQuad k n) y := by
        have hd_q : DifferentiableAt ℝ (morseQuad k n) y := by
          have hEq : morseQuad k n = fun z => posNormSq k n z - negNormSq k n z :=
            funext (morseQuad_eq_pos_sub_neg k n)
          rw [hEq]
          exact ((hasFDerivAt_posNormSq k n y).sub (hasFDerivAt_negNormSq k n y)).differentiableAt
        exact (hd_q.hasFDerivAt.const_add (f p)).fderiv
      rw [hadd, fderiv_morseQuad_morseGradVec]
    have hρv_eq : mfderivReal n ρ_loc x v = 0 := by
      have hρ_diff : MDifferentiableAt (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ρ_loc (φ.symm y) :=
        (hρ_sm.contMDiffAt (φ.open_source.mem_nhds (hφ_left ▸ hx))).mdifferentiableAt (by simp)
      rw [mfderivReal_cast ρ_loc hφ_left v_raw,
        mfderivReal_comp_euc hρ_diff hφs_diff, hρ_comp_eq.fderiv_eq]
      exact (morse_hyperbolic_bump_invariant k n b.contDiff y).2
    refine ⟨v, ?_, hρv_eq⟩
    rw [hfv_eq]
    have hnorm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
    positivity
  exact ⟨k, hkn, φ, ρ_loc, hp_src, hφp, hφ_sm, hφs_sm, hquad, hρ_sm, hρ_Icc, hρ_one, hρ_zero, hgrad⟩

/-- **Regular Flowbox Transport of Trajectory-Invariant Bumps**:
Given a smooth flowbox chart `ψ : OpenPartialHomeomorph M (Euc (m + 1))` straightening `f` to the
last coordinate (`f (ψ.symm y) = y (Fin.last m)` for all `y ∈ ψ.target`), and ANY `C^∞` transverse
function `β : Euc m → ℝ`, the flow-invariant function
`ρ x := β (WithLp.toLp 2 fun i : Fin m => ψ x i.castSucc)`
is `C^∞` on `ψ.source` and satisfies `mfderivReal (m + 1) f x v = 1 > 0` AND
`mfderivReal (m + 1) ρ x v = 0` at EVERY `x ∈ ψ.source`! -/
theorem flowbox_transport_invariant_bump
    {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc (m + 1)) M] [IsManifold (𝓘(ℝ, Euc (m + 1))) ∞ M]
    {f : M → ℝ} (hf_sm : ContMDiff (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ f)
    (ψ : OpenPartialHomeomorph M (Euc (m + 1)))
    (hψ_sm : ContMDiffOn (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞ ψ ψ.source)
    (hψs_sm : ContMDiffOn (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ∞ ψ.symm ψ.target)
    (hstraight : ∀ y ∈ ψ.target, f (ψ.symm y) = y (Fin.last m))
    {β : Euc m → ℝ} (hβ_sm : ContDiff ℝ ∞ β) :
    let projInit : Euc (m + 1) →L[ℝ] Euc m :=
      (LinearMap.mk
        (AddHom.mk (fun y : Euc (m + 1) => WithLp.toLp 2 fun i : Fin m => y i.castSucc)
          (fun _ _ => rfl))
        (fun _ _ => rfl)).toContinuousLinearMap
    let ρ : M → ℝ := fun x => β (projInit (ψ x))
    ContMDiffOn (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ ρ ψ.source ∧
    ∀ x ∈ ψ.source, ∃ v : TangentSpace (𝓘(ℝ, Euc (m + 1))) x,
      mfderivReal (m + 1) f x v = 1 ∧ mfderivReal (m + 1) ρ x v = 0 := by
  intro projInit ρ
  have hρ_sm : ContMDiffOn (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ∞ ρ ψ.source :=
    (hβ_sm.comp projInit.contDiff).contMDiff.comp_contMDiffOn hψ_sm
  refine ⟨hρ_sm, fun x hx => ?_⟩
  let y : Euc (m + 1) := ψ x
  have hy_tgt : y ∈ ψ.target := ψ.map_source hx
  have hψs_diff : MDifferentiableAt (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ψ.symm y :=
    (hψs_sm.contMDiffAt (ψ.open_target.mem_nhds hy_tgt)).mdifferentiableAt (by simp)
  have hψ_left : ψ.symm y = x := ψ.left_inv hx
  let eLast : Euc (m + 1) := EuclideanSpace.single (Fin.last m) (1 : ℝ)
  let v_raw : TangentSpace (𝓘(ℝ, Euc (m + 1))) (ψ.symm y) :=
    mfderiv (𝓘(ℝ, Euc (m + 1))) (𝓘(ℝ, Euc (m + 1))) ψ.symm y eLast
  let v : TangentSpace (𝓘(ℝ, Euc (m + 1))) x := hψ_left ▸ v_raw
  have hf_comp_eq : f ∘ ψ.symm =ᶠ[𝓝 y] fun z : Euc (m + 1) => z (Fin.last m) := by
    filter_upwards [ψ.open_target.mem_nhds hy_tgt] with z hz
    exact hstraight z hz
  have hρ_comp_eq : ρ ∘ ψ.symm =ᶠ[𝓝 y] fun z : Euc (m + 1) => β (projInit z) := by
    filter_upwards [ψ.open_target.mem_nhds hy_tgt] with z hz
    simp [ρ, ψ.right_inv hz]
  have hf_v : mfderivReal (m + 1) f x v = 1 := by
    rw [mfderivReal_cast f hψ_left v_raw,
      mfderivReal_comp_euc ((hf_sm (ψ.symm y)).mdifferentiableAt (by simp)) hψs_diff,
      hf_comp_eq.fderiv_eq]
    change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last m) : Euc (m + 1) →L[ℝ] ℝ) y eLast = 1
    rw [(EuclideanSpace.proj (𝕜 := ℝ) (Fin.last m) : Euc (m + 1) →L[ℝ] ℝ).hasFDerivAt.fderiv]
    simp [eLast]
  have hρ_v : mfderivReal (m + 1) ρ x v = 0 := by
    have hρ_diff : MDifferentiableAt (𝓘(ℝ, Euc (m + 1))) 𝓘(ℝ, ℝ) ρ (ψ.symm y) :=
      (hρ_sm.contMDiffAt (ψ.open_source.mem_nhds (hψ_left ▸ hx))).mdifferentiableAt (by simp)
    rw [mfderivReal_cast ρ hψ_left v_raw,
      mfderivReal_comp_euc hρ_diff hψs_diff, hρ_comp_eq.fderiv_eq]
    have hcomp := fderiv_comp y (hβ_sm.contDiffAt.differentiableAt (by simp))
      projInit.differentiableAt
    change fderiv ℝ (β ∘ projInit) y eLast = 0
    rw [hcomp, ContinuousLinearMap.comp_apply, projInit.hasFDerivAt.fderiv]
    have hzero : projInit eLast = 0 := by
      ext i
      change (EuclideanSpace.single (Fin.last m) (1 : ℝ)) i.castSucc = 0
      simp [EuclideanSpace.single, Fin.castSucc_ne_last]
    rw [hzero, map_zero]
  exact ⟨v, hf_v, hρ_v⟩

end MorseChartBumpLift

end Poincare4DModern.DiffTop
