import Submission.P4D.Port436
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Submission.P4D.Poincare4DModern.DiffTop.SardTransversality

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Compactly Supported Smooth Flows, Ambient Isotopies, Finger Moves, and Whitney Moves

This file develops the core differential-topological machinery needed for 4-dimensional handle
and disc manipulations (following Behrens–Kalmar–Kim–Powell–Ray, *The Disc Embedding Theorem*,
Ch. 11.1 & Ch. 20):

1. **Part 1 — Global Flow of Compactly Supported Vector Fields (`CompactVectorField`)**:
   Global existence, uniqueness, cocycle identity, invertibility, Grönwall Lipschitz bounds,
   joint continuity, support invariance, and the homeomorphism family `flowHomeo` on `Euc n`.
2. **Part 2 — Compactly Supported Point-Push Ambient Isotopies (`AmbientIsotopy`)**:
   Pushing a point along any `C¹` curve in an open set `U ⊆ Euc n` (`exists_point_push_isotopy`),
   and transitivity of compactly supported ambient isotopies on connected open subsets of `Euc n`
   (`exists_ambient_isotopy_moving_point_in_connected_open`).
3. **Part 3 — Explicit Model Finger Move, Model Whitney Move, and Local Topological Whitney Move**:
   In `Euc 4`, an explicit smooth compactly supported ambient isotopy inside `Metric.ball 0 4`
   pushing a sheet `A` across a disjoint sheet `B` to create exactly two transverse intersection
   points `p₊, p₋` of opposite orientation signs (`model_finger_move_4d`), its inverse
   Whitney move canceling `{p₊, p₋}` along the standard Whitney disc (`model_whitney_move_4d`),
   and globalization across any open chart `φ : Euc 4 ↪ M` (`local_topological_whitney_move`).
-/

set_option autoImplicit false

open Function Metric Set Filter
open scoped NNReal Topology ContDiff Matrix

namespace Poincare4DModern.DiffTop

/-! ## Helper Lemmas: Lipschitz Bounds for Compactly Supported `C¹` Maps -/

/-- A `C¹` function between normed spaces that vanishes outside a compact set is globally
Lipschitz continuous. -/
lemma exists_lipschitzWith_of_contDiff_vanish_outside
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {K : Set E} (hf : ContDiff ℝ 1 f) (hK : IsCompact K)
    (hvan : ∀ x ∉ K, f x = 0) :
    ∃ L : ℝ≥0, LipschitzWith L f := by
  have hdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hcont_df : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont_df.continuousOn
  refine ⟨Real.toNNReal (max C 0), lipschitzWith_of_nnnorm_fderiv_le hdiff fun x => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (le_max_right C 0)]
  by_cases hx : x ∈ K
  · exact (hC x hx).trans (le_max_left C 0)
  · have hopen : IsOpen Kᶜ := hK.isClosed.isOpen_compl
    have hev : f =ᶠ[𝓝 x] fun _ => (0 : F) :=
      Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy => hvan y hy
    have hfd : HasFDerivAt f (0 : E →L[ℝ] F) x :=
      (hasFDerivAt_const (0 : F) x).congr_of_eventuallyEq hev
    rw [hfd.fderiv, norm_zero]
    exact le_max_right C 0

/-- Every smooth bump function on `Euc n` is globally Lipschitz continuous. -/
lemma contDiffBump_exists_lipschitzWith {n : ℕ} {c : Euc n} (b : ContDiffBump c) :
    ∃ L : ℝ≥0, LipschitzWith L b :=
  exists_lipschitzWith_of_contDiff_vanish_outside
    (b.contDiff (n := 1))
    (isCompact_closedBall c b.rOut)
    fun x hx => b.zero_of_le_dist (le_of_lt (by simpa [Metric.mem_closedBall] using hx))

/-! ## Part 1: Global Flow of Compactly Supported Time-Dependent Vector Fields -/

/-- A time-dependent vector field on `Euc n` that is continuous in time, uniformly `K`-Lipschitz
in space, globally bounded in norm by `M`, and supported in a compact set `supp`. -/
structure CompactVectorField (n : ℕ) where
  V : ℝ → Euc n → Euc n
  K : ℝ≥0
  M : ℝ≥0
  supp : Set (Euc n)
  isCompact_supp : IsCompact supp
  continuous_time : ∀ x, Continuous (fun t => V t x)
  lipschitz_space : ∀ t, LipschitzWith K (V t)
  norm_le : ∀ t x, ‖V t x‖ ≤ M
  vanish_outside : ∀ t x, x ∉ supp → V t x = 0

namespace CompactVectorField

variable {n : ℕ} (V : CompactVectorField n)

/-- Any `CompactVectorField` satisfies the Picard–Lindelöf hypotheses on an arbitrary symmetric
time interval `[t₀ - R, t₀ + R]` around any `t₀` and any initial point `x₀`. -/
lemma isPicardLindelof_symm (t₀ : ℝ) (x₀ : Euc n) (R : ℝ≥0) :
    IsPicardLindelof V.V
      (tmin := t₀ - (R : ℝ)) (tmax := t₀ + (R : ℝ))
      ⟨t₀, by constructor <;> linarith [R.coe_nonneg]⟩
      x₀ (V.M * R) 0 V.M V.K where
  lipschitzOnWith t _ := (V.lipschitz_space t).lipschitzOnWith
  continuousOn x _ := (V.continuous_time x).continuousOn
  norm_le t _ x _ := V.norm_le t x
  mul_max_le := by
    simp only [NNReal.coe_mul, NNReal.coe_zero, sub_zero, add_sub_cancel_left,
      sub_sub_cancel, max_self, le_rfl]

/-- Existence of a local integral curve on `[t₀ - (k + 1), t₀ + (k + 1)]` for every `k : ℕ`. -/
private lemma exists_local_curve (t₀ : ℝ) (x : Euc n) (k : ℕ) :
    ∃ α : ℝ → Euc n, α t₀ = x ∧
      ∀ t ∈ Icc (t₀ - ((k + 1 : ℕ) : ℝ)) (t₀ + ((k + 1 : ℕ) : ℝ)),
        HasDerivWithinAt α (V.V t (α t))
          (Icc (t₀ - ((k + 1 : ℕ) : ℝ)) (t₀ + ((k + 1 : ℕ) : ℝ))) t := by
  let R : ℝ≥0 := ⟨(k + 1 : ℕ), Nat.cast_nonneg _⟩
  exact (V.isPicardLindelof_symm t₀ x R).exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- Chosen local integral curve on `[t₀ - (k + 1), t₀ + (k + 1)]`. -/
private noncomputable def localCurve (t₀ : ℝ) (x : Euc n) (k : ℕ) : ℝ → Euc n :=
  Classical.choose (V.exists_local_curve t₀ x k)

private lemma localCurve_init (t₀ : ℝ) (x : Euc n) (k : ℕ) :
    V.localCurve t₀ x k t₀ = x :=
  (Classical.choose_spec (V.exists_local_curve t₀ x k)).1

private lemma localCurve_hasDerivAt (t₀ : ℝ) (x : Euc n) (k : ℕ) {t : ℝ}
    (ht : t ∈ Ioo (t₀ - ((k + 1 : ℕ) : ℝ)) (t₀ + ((k + 1 : ℕ) : ℝ))) :
    HasDerivAt (V.localCurve t₀ x k) (V.V t (V.localCurve t₀ x k t)) t := by
  have hspec := (Classical.choose_spec (V.exists_local_curve t₀ x k)).2
  exact (hspec t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

private lemma localCurve_eq_of_le (t₀ : ℝ) (x : Euc n) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {t : ℝ}
    (ht : t ∈ Ioo (t₀ - ((k₁ + 1 : ℕ) : ℝ)) (t₀ + ((k₁ + 1 : ℕ) : ℝ))) :
    V.localCurve t₀ x k₁ t = V.localCurve t₀ x k₂ t := by
  have hk' : ((k₁ + 1 : ℕ) : ℝ) ≤ ((k₂ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hk 1
  have hsub : Ioo (t₀ - ((k₁ + 1 : ℕ) : ℝ)) (t₀ + ((k₁ + 1 : ℕ) : ℝ)) ⊆
      Ioo (t₀ - ((k₂ + 1 : ℕ) : ℝ)) (t₀ + ((k₂ + 1 : ℕ) : ℝ)) := by
    intro s hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have ht₀ : t₀ ∈ Ioo (t₀ - ((k₁ + 1 : ℕ) : ℝ)) (t₀ + ((k₁ + 1 : ℕ) : ℝ)) := by
    have hpos : (0 : ℝ) < ((k₁ + 1 : ℕ) : ℝ) := by positivity
    exact ⟨by linarith, by linarith⟩
  exact ODE_solution_unique_of_mem_Ioo
    (v := V.V) (s := fun _ => Set.univ) (K := V.K)
    (fun s _ => (V.lipschitz_space s).lipschitzOnWith)
    ht₀
    (fun s hs => ⟨V.localCurve_hasDerivAt t₀ x k₁ hs, trivial⟩)
    (fun s hs => ⟨V.localCurve_hasDerivAt t₀ x k₂ (hsub hs), trivial⟩)
    (by rw [V.localCurve_init, V.localCurve_init])
    ht

/-- The unique global flow `Φ t₀ t x` of `V : CompactVectorField n`: the position at time `t`
of the integral curve passing through `x` at time `t₀`. -/
noncomputable def globalFlow (t₀ t : ℝ) (x : Euc n) : Euc n :=
  V.localCurve t₀ x ⌈|t - t₀|⌉₊ t

lemma globalFlow_eq_localCurve (t₀ t : ℝ) (x : Euc n) {k : ℕ}
    (hk : |t - t₀| < ((k + 1 : ℕ) : ℝ)) :
    V.globalFlow t₀ t x = V.localCurve t₀ x k t := by
  unfold globalFlow
  set m := ⌈|t - t₀|⌉₊
  have hm_lt : |t - t₀| < ((m + 1 : ℕ) : ℝ) := by
    have hle : |t - t₀| ≤ (m : ℝ) := Nat.le_ceil |t - t₀|
    push_cast
    linarith
  have ht_m : t ∈ Ioo (t₀ - ((m + 1 : ℕ) : ℝ)) (t₀ + ((m + 1 : ℕ) : ℝ)) := by
    rw [abs_lt] at hm_lt
    exact ⟨by linarith, by linarith⟩
  have ht_k : t ∈ Ioo (t₀ - ((k + 1 : ℕ) : ℝ)) (t₀ + ((k + 1 : ℕ) : ℝ)) := by
    rw [abs_lt] at hk
    exact ⟨by linarith, by linarith⟩
  rcases le_total m k with hmk | hkm
  · exact V.localCurve_eq_of_le t₀ x hmk ht_m
  · exact (V.localCurve_eq_of_le t₀ x hkm ht_k).symm

/-- Initial condition: `Φ t₀ t₀ x = x`. -/
@[simp]
lemma globalFlow_self (t₀ : ℝ) (x : Euc n) : V.globalFlow t₀ t₀ x = x := by
  rw [V.globalFlow_eq_localCurve t₀ t₀ x (k := 0) (by simp)]
  exact V.localCurve_init t₀ x 0

/-- Differential equation: `d/dt (Φ t₀ t x) = V t (Φ t₀ t x)` for all `t ∈ ℝ`. -/
lemma globalFlow_hasDerivAt (t₀ t : ℝ) (x : Euc n) :
    HasDerivAt (fun τ => V.globalFlow t₀ τ x) (V.V t (V.globalFlow t₀ t x)) t := by
  let k : ℕ := ⌈|t - t₀|⌉₊ + 1
  have hlt : |t - t₀| < ((k + 1 : ℕ) : ℝ) := by
    have hle : |t - t₀| ≤ (⌈|t - t₀|⌉₊ : ℝ) := Nat.le_ceil _
    simp only [k]
    push_cast
    linarith
  have ht_mem : t ∈ Ioo (t₀ - ((k + 1 : ℕ) : ℝ)) (t₀ + ((k + 1 : ℕ) : ℝ)) := by
    rw [abs_lt] at hlt
    exact ⟨by linarith, by linarith⟩
  have hev : (fun τ => V.globalFlow t₀ τ x) =ᶠ[𝓝 t] V.localCurve t₀ x k := by
    refine Filter.eventually_of_mem (Ioo_mem_nhds ht_mem.1 ht_mem.2) fun s hs => ?_
    apply V.globalFlow_eq_localCurve t₀ s x
    rw [abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hd := V.localCurve_hasDerivAt t₀ x k ht_mem
  rw [V.globalFlow_eq_localCurve t₀ t x hlt]
  exact hd.congr_of_eventuallyEq hev

/-- Global uniqueness of integral curves of `V`. -/
lemma globalFlow_unique {t₀ : ℝ} {x : Euc n} {γ : ℝ → Euc n}
    (hinit : γ t₀ = x) (hderiv : ∀ t, HasDerivAt γ (V.V t (γ t)) t) :
    γ = fun t => V.globalFlow t₀ t x :=
  ODE_solution_unique_univ (v := V.V) (s := fun _ => Set.univ) (K := V.K)
    (fun t => (V.lipschitz_space t).lipschitzOnWith)
    (fun t => ⟨hderiv t, trivial⟩)
    (fun t => ⟨V.globalFlow_hasDerivAt t₀ t x, trivial⟩)
    (by rw [hinit, V.globalFlow_self])

/-- Cocycle / semigroup identity: `Φ t₁ t₂ (Φ t₀ t₁ x) = Φ t₀ t₂ x`. -/
lemma globalFlow_comp (t₀ t₁ t₂ : ℝ) (x : Euc n) :
    V.globalFlow t₁ t₂ (V.globalFlow t₀ t₁ x) = V.globalFlow t₀ t₂ x := by
  have hfun : (fun τ => V.globalFlow t₀ τ x) = fun τ => V.globalFlow t₁ τ (V.globalFlow t₀ t₁ x) :=
    V.globalFlow_unique rfl (fun τ => V.globalFlow_hasDerivAt t₀ τ x)
  exact (congrFun hfun t₂).symm

/-- Left inverse identity: `Φ t t₀ (Φ t₀ t x) = x`. -/
@[simp]
lemma globalFlow_inv_left (t₀ t : ℝ) (x : Euc n) :
    V.globalFlow t t₀ (V.globalFlow t₀ t x) = x := by
  rw [V.globalFlow_comp, V.globalFlow_self]

/-- Right inverse identity: `Φ t₀ t (Φ t t₀ x) = x`. -/
@[simp]
lemma globalFlow_inv_right (t₀ t : ℝ) (x : Euc n) :
    V.globalFlow t₀ t (V.globalFlow t t₀ x) = x := by
  rw [V.globalFlow_comp, V.globalFlow_self]

/-- Grönwall Lipschitz estimate in the spatial variable `x`. -/
lemma globalFlow_norm_sub_le (t₀ t : ℝ) (x y : Euc n) :
    ‖V.globalFlow t₀ t x - V.globalFlow t₀ t y‖ ≤ Real.exp (V.K * |t - t₀|) * ‖x - y‖ := by
  rcases le_total t₀ t with hle | hle
  · have h := dist_le_of_trajectories_ODE (v := V.V) (K := V.K)
      V.lipschitz_space
      (HasDerivAt.continuousOn fun τ _ => V.globalFlow_hasDerivAt t₀ τ x)
      (fun τ _ => (V.globalFlow_hasDerivAt t₀ τ x).hasDerivWithinAt)
      (HasDerivAt.continuousOn fun τ _ => V.globalFlow_hasDerivAt t₀ τ y)
      (fun τ _ => (V.globalFlow_hasDerivAt t₀ τ y).hasDerivWithinAt)
      (a := t₀) (b := t) (δ := ‖x - y‖)
      (by simp [dist_eq_norm])
      t ⟨hle, le_rfl⟩
    rw [dist_eq_norm, mul_comm] at h
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact h
  · let w : ℝ → Euc n → Euc n := fun τ z => -(V.V (-τ) z)
    have hw : ∀ τ, LipschitzWith V.K (w τ) := fun τ =>
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_eq_norm, dist_eq_norm]
        simp only [w, neg_sub_neg, norm_sub_rev]
        simpa [dist_eq_norm] using (V.lipschitz_space (-τ)).dist_le_mul x y
    have hrev : ∀ z τ, HasDerivAt (fun s => V.globalFlow t₀ (-s) z)
        (w τ (V.globalFlow t₀ (-τ) z)) τ := fun z τ => by
      have h1 := (V.globalFlow_hasDerivAt t₀ (-τ) z).scomp τ (hasDerivAt_neg τ)
      simpa [w, Function.comp_def, neg_one_smul] using h1
    have h := dist_le_of_trajectories_ODE (v := w) (K := V.K)
      hw
      (HasDerivAt.continuousOn fun τ _ => hrev x τ)
      (fun τ _ => (hrev x τ).hasDerivWithinAt)
      (HasDerivAt.continuousOn fun τ _ => hrev y τ)
      (fun τ _ => (hrev y τ).hasDerivWithinAt)
      (a := -t₀) (b := -t) (δ := ‖x - y‖)
      (by simp [dist_eq_norm])
      (-t) ⟨neg_le_neg hle, le_rfl⟩
    simp only [neg_neg, dist_eq_norm, sub_neg_eq_add] at h
    have habs : |t - t₀| = -t + t₀ := by
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      ring
    rw [habs, mul_comm]
    exact h

/-- Lipschitz estimate in the time variable `t`, bounded by `M`. -/
lemma globalFlow_norm_sub_time_le (t₀ t₁ t₂ : ℝ) (x : Euc n) :
    ‖V.globalFlow t₀ t₂ x - V.globalFlow t₀ t₁ x‖ ≤ V.M * |t₂ - t₁| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun τ => V.globalFlow t₀ τ x)
    (f' := fun τ => V.V τ (V.globalFlow t₀ τ x))
    (s := Set.univ) (C := (V.M : ℝ))
    (fun τ _ => (V.globalFlow_hasDerivAt t₀ τ x).hasDerivWithinAt)
    (fun τ _ => V.norm_le τ (V.globalFlow t₀ τ x))
    convex_univ (mem_univ t₁) (mem_univ t₂)
  simpa [Real.norm_eq_abs] using h

/-- Joint perturbation estimate in all three arguments `(t₀, t, x)`. -/
lemma globalFlow_norm_sub_triple_le (t₀ t₀' t t' : ℝ) (x x' : Euc n) :
    ‖V.globalFlow t₀' t' x' - V.globalFlow t₀ t x‖ ≤
      Real.exp (V.K * |t' - t₀'|) * (‖x' - x‖ + V.M * |t₀' - t₀|) + V.M * |t' - t| := by
  have hstep1 : ‖V.globalFlow t₀' t' x' - V.globalFlow t₀ t' x‖ ≤
      Real.exp (V.K * |t' - t₀'|) * (‖x' - x‖ + V.M * |t₀' - t₀|) := by
    rw [← V.globalFlow_comp t₀ t₀' t' x]
    calc ‖V.globalFlow t₀' t' x' - V.globalFlow t₀' t' (V.globalFlow t₀ t₀' x)‖
        ≤ Real.exp (V.K * |t' - t₀'|) * ‖x' - V.globalFlow t₀ t₀' x‖ :=
          V.globalFlow_norm_sub_le t₀' t' x' (V.globalFlow t₀ t₀' x)
      _ ≤ Real.exp (V.K * |t' - t₀'|) * (‖x' - x‖ + V.M * |t₀' - t₀|) := by
          gcongr
          calc ‖x' - V.globalFlow t₀ t₀' x‖
              ≤ ‖x' - x‖ + ‖x - V.globalFlow t₀ t₀' x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ = ‖x' - x‖ + ‖V.globalFlow t₀ t₀' x - V.globalFlow t₀ t₀ x‖ := by
                rw [V.globalFlow_self, norm_sub_rev (V.globalFlow t₀ t₀' x) x]
            _ ≤ ‖x' - x‖ + V.M * |t₀' - t₀| := by
                gcongr
                exact V.globalFlow_norm_sub_time_le t₀ t₀ t₀' x
  calc ‖V.globalFlow t₀' t' x' - V.globalFlow t₀ t x‖
      ≤ ‖V.globalFlow t₀' t' x' - V.globalFlow t₀ t' x‖ +
          ‖V.globalFlow t₀ t' x - V.globalFlow t₀ t x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ Real.exp (V.K * |t' - t₀'|) * (‖x' - x‖ + V.M * |t₀' - t₀|) + V.M * |t' - t| :=
        add_le_add hstep1 (V.globalFlow_norm_sub_time_le t₀ t t' x)

/-- Joint continuity of `(t₀, t, x) ↦ Φ t₀ t x`. -/
lemma globalFlow_continuous_triple :
    Continuous (fun p : (ℝ × ℝ) × Euc n => V.globalFlow p.1.1 p.1.2 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨⟨t₀, t⟩, x⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  let E : ℝ := Real.exp (V.K * (|t - t₀| + 2))
  have hE_pos : 0 < E := Real.exp_pos _
  let δ : ℝ := min 1 (ε / (2 * (E * (1 + V.M) + V.M + 1)))
  have hden_pos : 0 < 2 * (E * (1 + V.M) + V.M + 1) := by positivity
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε hden_pos)
  refine ⟨δ, hδ_pos, ?_⟩
  rintro ⟨⟨t₀', t'⟩, x'⟩ hp
  have hp1 : dist (t₀', t') (t₀, t) < δ := (max_lt_iff.mp hp).1
  have ht₀' : |t₀' - t₀| < δ := by
    simpa [Real.dist_eq] using (max_lt_iff.mp hp1).1
  have ht' : |t' - t| < δ := by
    simpa [Real.dist_eq] using (max_lt_iff.mp hp1).2
  have hx' : ‖x' - x‖ < δ := by
    simpa [dist_eq_norm] using (max_lt_iff.mp hp).2
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have habs_le : |t' - t₀'| ≤ |t - t₀| + 2 := by
    calc |t' - t₀'| = |(t' - t) + (t - t₀) + (t₀ - t₀')| := by ring_nf
      _ ≤ |t' - t| + |t - t₀| + |t₀ - t₀'| := by
          calc |(t' - t) + (t - t₀) + (t₀ - t₀')|
              ≤ |(t' - t) + (t - t₀)| + |t₀ - t₀'| := abs_add_le _ _
            _ ≤ |t' - t| + |t - t₀| + |t₀ - t₀'| := by gcongr; exact abs_add_le _ _
      _ = |t' - t| + |t - t₀| + |t₀' - t₀| := by rw [abs_sub_comm t₀ t₀']
      _ ≤ 1 + |t - t₀| + 1 := by linarith
      _ = |t - t₀| + 2 := by ring
  have hexp_le : Real.exp (V.K * |t' - t₀'|) ≤ E := by
    apply Real.exp_le_exp.mpr
    gcongr
  rw [dist_eq_norm]
  calc ‖V.globalFlow t₀' t' x' - V.globalFlow t₀ t x‖
      ≤ Real.exp (V.K * |t' - t₀'|) * (‖x' - x‖ + V.M * |t₀' - t₀|) + V.M * |t' - t| :=
        V.globalFlow_norm_sub_triple_le t₀ t₀' t t' x x'
    _ ≤ E * (δ + V.M * δ) + V.M * δ := by
        have h1 : ‖x' - x‖ + V.M * |t₀' - t₀| ≤ δ + V.M * δ := by
          have : (0 : ℝ) ≤ V.M := V.M.coe_nonneg
          nlinarith
        have h2 : (0 : ℝ) ≤ ‖x' - x‖ + V.M * |t₀' - t₀| := by positivity
        have h3 : Real.exp (V.K * |t' - t₀'|) * (‖x' - x‖ + V.M * |t₀' - t₀|) ≤
            E * (δ + V.M * δ) :=
          mul_le_mul hexp_le h1 h2 hE_pos.le
        have h4 : (V.M : ℝ) * |t' - t| ≤ V.M * δ := by gcongr
        linarith
    _ = (E * (1 + V.M) + V.M) * δ := by ring
    _ ≤ (E * (1 + V.M) + V.M + 1) * δ := by nlinarith
    _ ≤ (E * (1 + V.M) + V.M + 1) * (ε / (2 * (E * (1 + V.M) + V.M + 1))) := by
        have : 0 ≤ E * (1 + V.M) + V.M + 1 := by positivity
        gcongr
        exact min_le_right _ _
    _ = ε / 2 := by
        have hne : E * (1 + V.M) + V.M + 1 ≠ 0 := by positivity
        field_simp [hne]
    _ < ε := half_lt_self hε

/-- Joint continuity of `(t, x) ↦ Φ t₀ t x`. -/
lemma globalFlow_continuous (t₀ : ℝ) :
    Continuous (fun p : ℝ × Euc n => V.globalFlow t₀ p.1 p.2) :=
  V.globalFlow_continuous_triple.comp
    ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)

/-- Joint continuity of the inverse flow `(t, x) ↦ Φ t t₀ x`. -/
lemma globalFlow_continuous_inv (t₀ : ℝ) :
    Continuous (fun p : ℝ × Euc n => V.globalFlow p.1 t₀ p.2) :=
  V.globalFlow_continuous_triple.comp
    ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)

/-- Points outside `V.supp` are fixed by the flow for all times. -/
lemma globalFlow_eq_self_of_not_mem_supp (t₀ t : ℝ) {x : Euc n} (hx : x ∉ V.supp) :
    V.globalFlow t₀ t x = x := by
  have hfun : (fun _ : ℝ => x) = fun τ => V.globalFlow t₀ τ x :=
    V.globalFlow_unique rfl fun τ => by
      rw [V.vanish_outside τ x hx]
      exact hasDerivAt_const τ x
  exact (congrFun hfun t).symm

/-- The homeomorphism family `flowHomeo V t₀ t : Euc n ≃ₜ Euc n` generated by `V`. -/
noncomputable def flowHomeo (t₀ t : ℝ) : Euc n ≃ₜ Euc n where
  toFun := V.globalFlow t₀ t
  invFun := V.globalFlow t t₀
  left_inv x := V.globalFlow_inv_left t₀ t x
  right_inv x := V.globalFlow_inv_right t₀ t x
  continuous_toFun := (V.globalFlow_continuous t₀).comp (continuous_const.prodMk continuous_id)
  continuous_invFun := (V.globalFlow_continuous t).comp (continuous_const.prodMk continuous_id)

@[simp]
lemma flowHomeo_apply (t₀ t : ℝ) (x : Euc n) :
    V.flowHomeo t₀ t x = V.globalFlow t₀ t x := rfl

@[simp]
lemma flowHomeo_symm (t₀ t : ℝ) :
    (V.flowHomeo t₀ t).symm = V.flowHomeo t t₀ := rfl

lemma flowHomeo_eq_self_of_not_mem_supp (t₀ t : ℝ) {x : Euc n} (hx : x ∉ V.supp) :
    V.flowHomeo t₀ t x = x :=
  V.globalFlow_eq_self_of_not_mem_supp t₀ t hx

end CompactVectorField

/-- **Global Flow Existence & Uniqueness Theorem**:
Every compactly supported, bounded, uniformly spatially Lipschitz time-dependent vector field `V`
on `Euc n` generates a unique global flow `Φ : ℝ → ℝ → Euc n → Euc n` satisfying the initial
condition, ODE, cocycle identity, invertibility, Grönwall Lipschitz bound, joint continuity,
and support invariance. -/
theorem exists_global_flow {n : ℕ} (V : CompactVectorField n) :
    ∃ Φ : ℝ → ℝ → Euc n → Euc n,
      (∀ t₀ x, Φ t₀ t₀ x = x) ∧
      (∀ t₀ t x, HasDerivAt (fun τ => Φ t₀ τ x) (V.V t (Φ t₀ t x)) t) ∧
      (∀ t₀ t₁ t₂ x, Φ t₁ t₂ (Φ t₀ t₁ x) = Φ t₀ t₂ x) ∧
      (∀ t₀ t x, Φ t t₀ (Φ t₀ t x) = x ∧ Φ t₀ t (Φ t t₀ x) = x) ∧
      (∀ t₀ t x y, ‖Φ t₀ t x - Φ t₀ t y‖ ≤ Real.exp (V.K * |t - t₀|) * ‖x - y‖) ∧
      (∀ t₀, Continuous (fun p : ℝ × Euc n => Φ t₀ p.1 p.2)) ∧
      (∀ t₀ t x, x ∉ V.supp → Φ t₀ t x = x) ∧
      (∀ t₀ x (γ : ℝ → Euc n), γ t₀ = x → (∀ t, HasDerivAt γ (V.V t (γ t)) t) →
        ∀ t, γ t = Φ t₀ t x) :=
  ⟨V.globalFlow,
    V.globalFlow_self,
    V.globalFlow_hasDerivAt,
    V.globalFlow_comp,
    fun t₀ t x => ⟨V.globalFlow_inv_left t₀ t x, V.globalFlow_inv_right t₀ t x⟩,
    V.globalFlow_norm_sub_le,
    V.globalFlow_continuous,
    fun t₀ t _ hx => V.globalFlow_eq_self_of_not_mem_supp t₀ t hx,
    fun _ _ _ hinit hderiv t => congrFun (V.globalFlow_unique hinit hderiv) t⟩

/-! ## Part 2: Compactly Supported Ambient Isotopies and Point-Pushing -/

/-- A compactly supported ambient isotopy of `Euc n` supported inside `U`. -/
structure AmbientIsotopy (n : ℕ) (U : Set (Euc n)) where
  homeo : ℝ → Euc n ≃ₜ Euc n
  continuous_apply : Continuous (fun p : ℝ × Euc n => homeo p.1 p.2)
  continuous_symm_apply : Continuous (fun p : ℝ × Euc n => (homeo p.1).symm p.2)
  homeo_zero : homeo 0 = Homeomorph.refl (Euc n)
  exists_compact_support : ∃ K ⊆ U, IsCompact K ∧ ∀ t x, x ∉ K → homeo t x = x

namespace AmbientIsotopy

variable {n : ℕ} {U : Set (Euc n)}

/-- The constant (identity) ambient isotopy. -/
def refl (U : Set (Euc n)) : AmbientIsotopy n U where
  homeo _ := Homeomorph.refl (Euc n)
  continuous_apply := continuous_snd
  continuous_symm_apply := continuous_snd
  homeo_zero := rfl
  exists_compact_support := ⟨∅, empty_subset U, isCompact_empty, fun _ _ _ => rfl⟩

/-- The inverse ambient isotopy `t ↦ (H.homeo t).symm`. -/
def inv (H : AmbientIsotopy n U) : AmbientIsotopy n U where
  homeo t := (H.homeo t).symm
  continuous_apply := H.continuous_symm_apply
  continuous_symm_apply := H.continuous_apply
  homeo_zero := by rw [H.homeo_zero]; rfl
  exists_compact_support := by
    obtain ⟨K, hKU, hKc, hfix⟩ := H.exists_compact_support
    refine ⟨K, hKU, hKc, fun t x hx => ?_⟩
    have h := hfix t x hx
    calc (H.homeo t).symm x = (H.homeo t).symm (H.homeo t x) := by rw [h]
      _ = x := (H.homeo t).symm_apply_apply x

/-- Pointwise-in-time composition of two ambient isotopies supported in `U`:
`(H₂.comp H₁).homeo t x = H₂.homeo t (H₁.homeo t x)`. -/
def comp (H₂ H₁ : AmbientIsotopy n U) : AmbientIsotopy n U where
  homeo t := (H₁.homeo t).trans (H₂.homeo t)
  continuous_apply :=
    H₂.continuous_apply.comp (continuous_fst.prodMk H₁.continuous_apply)
  continuous_symm_apply :=
    H₁.continuous_symm_apply.comp (continuous_fst.prodMk H₂.continuous_symm_apply)
  homeo_zero := by
    ext x
    simp [H₁.homeo_zero, H₂.homeo_zero]
  exists_compact_support := by
    obtain ⟨K₁, hK₁U, hK₁c, hfix₁⟩ := H₁.exists_compact_support
    obtain ⟨K₂, hK₂U, hK₂c, hfix₂⟩ := H₂.exists_compact_support
    refine ⟨K₁ ∪ K₂, union_subset hK₁U hK₂U, hK₁c.union hK₂c, fun t x hx => ?_⟩
    have hx₁ : x ∉ K₁ := fun h => hx (Or.inl h)
    have hx₂ : x ∉ K₂ := fun h => hx (Or.inr h)
    simp [hfix₁ t x hx₁, hfix₂ t x hx₂]

/-- The ambient isotopy generated by a `CompactVectorField` whose support lies in `U`. -/
noncomputable def ofCompactVectorField (V : CompactVectorField n) (hsupp : V.supp ⊆ U) :
    AmbientIsotopy n U where
  homeo t := V.flowHomeo 0 t
  continuous_apply := V.globalFlow_continuous 0
  continuous_symm_apply := V.globalFlow_continuous_inv 0
  homeo_zero := Homeomorph.ext fun x => V.globalFlow_self 0 x
  exists_compact_support :=
    ⟨V.supp, hsupp, V.isCompact_supp, fun t _ hx => V.flowHomeo_eq_self_of_not_mem_supp 0 t hx⟩

end AmbientIsotopy

/-- A compact subset of an open set in `Euc n` admits a uniform positive radius `δ > 0`
such that `closedBall y (2 * δ) ⊆ U` for every `y ∈ K`. -/
private lemma exists_radius_closedBall_subset {n : ℕ} {U K : Set (Euc n)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ K, Metric.closedBall y (2 * δ) ⊆ U := by
  by_cases hKc : Uᶜ.Nonempty
  · by_cases hKne : K.Nonempty
    · have hcont : ContinuousOn (fun y => Metric.infDist y Uᶜ) K :=
        (Metric.continuous_infDist_pt Uᶜ).continuousOn
      obtain ⟨y₀, hy₀K, hy₀min⟩ := hK.exists_isMinOn hKne hcont
      have hpos : 0 < Metric.infDist y₀ Uᶜ := by
        rw [← hU.isClosed_compl.notMem_iff_infDist_pos hKc]
        exact fun h => h (hKU hy₀K)
      refine ⟨Metric.infDist y₀ Uᶜ / 3, by linarith, fun y hy z hz => ?_⟩
      by_contra hzU
      have h1 : Metric.infDist y₀ Uᶜ ≤ Metric.infDist y Uᶜ := hy₀min hy
      have h2 : Metric.infDist y Uᶜ ≤ dist y z := Metric.infDist_le_dist_of_mem hzU
      have h3 : dist y z ≤ 2 * (Metric.infDist y₀ Uᶜ / 3) := by
        rw [dist_comm]
        exact Metric.mem_closedBall.mp hz
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      subst hKne
      exact ⟨1, zero_lt_one, fun _ h => h.elim⟩
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hKc
    subst hKc
    exact ⟨1, zero_lt_one, fun _ _ => Set.subset_univ _⟩

/-- **Compactly Supported Point-Push Ambient Isotopy**:
Given an open set `U ⊆ Euc n` and a `C¹` curve `γ : ℝ → Euc n` mapping `[0, 1]` into `U`,
there exists a compactly supported ambient isotopy `H : AmbientIsotopy n U` pushing `γ 0`
along `γ` for all `t ∈ [0, 1]`. -/
theorem exists_point_push_isotopy {n : ℕ} {U : Set (Euc n)} (hU : IsOpen U)
    {γ : ℝ → Euc n} (hγ : ContDiff ℝ 1 γ) (hγU : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U) :
    ∃ H : AmbientIsotopy n U, ∀ t ∈ Icc (0 : ℝ) 1, H.homeo t (γ 0) = γ t := by
  have hγ_cont : Continuous γ := hγ.continuous
  have hγ'_cont : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have hγ_diff : Differentiable ℝ γ := hγ.differentiable one_ne_zero
  have hK_img : IsCompact (γ '' Icc (0 : ℝ) 1) := isCompact_Icc.image hγ_cont
  have hKU : γ '' Icc (0 : ℝ) 1 ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    exact hγU t ht
  obtain ⟨δ, hδ_pos, hδU⟩ := exists_radius_closedBall_subset hU hK_img hKU
  -- Compact neighborhood of the curve inside `U`
  let K : Set (Euc n) :=
    (fun p : ℝ × Euc n => γ p.1 + p.2) '' (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Euc n) (2 * δ))
  have hK_compact : IsCompact K :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : Euc n) (2 * δ))).image
      ((hγ_cont.comp continuous_fst).add continuous_snd)
  have hK_sub_U : K ⊆ U := by
    rintro x ⟨⟨t, w⟩, ⟨ht, hw⟩, rfl⟩
    apply hδU (γ t) ⟨t, ht, rfl⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  -- Smooth bump function equal to `1` at `0` and supported in `ball 0 (2 * δ)`
  let b : ContDiffBump (0 : Euc n) := ⟨δ, 2 * δ, hδ_pos, by linarith⟩
  obtain ⟨Lb, hLb⟩ := contDiffBump_exists_lipschitzWith b
  -- Bound on `‖deriv γ‖` over `[0, 1]`
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hγ'_cont.continuousOn
  let B : ℝ≥0 := Real.toNNReal (max B₀ 0)
  have hB : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv γ t‖ ≤ B := fun t ht => by
    rw [Real.coe_toNNReal _ (le_max_right B₀ 0)]
    exact (hB₀ t ht).trans (le_max_left B₀ 0)
  -- Clamped curve and velocity defined globally for all `t : ℝ`
  let τ : ℝ → ℝ := fun t => (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
  have hτ_cont : Continuous τ := continuous_subtype_val.comp continuous_projIcc
  have hτ_mem : ∀ t : ℝ, τ t ∈ Icc (0 : ℝ) 1 := fun t => (Set.projIcc (0 : ℝ) 1 zero_le_one t).2
  have hτ_eq : ∀ t ∈ Icc (0 : ℝ) 1, τ t = t := fun t ht => by
    simp [τ, Set.projIcc_of_mem zero_le_one ht]
  let VF : CompactVectorField n := {
    V := fun t x => b (x - γ (τ t)) • deriv γ (τ t)
    K := Lb * B
    M := B
    supp := K
    isCompact_supp := hK_compact
    continuous_time := fun x =>
      (b.continuous.comp (continuous_const.sub (hγ_cont.comp hτ_cont))).smul
        (hγ'_cont.comp hτ_cont)
    lipschitz_space := fun t => LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, NNReal.coe_mul]
      have h1 : |b (x - γ (τ t)) - b (y - γ (τ t))| ≤ Lb * dist x y := by
        have h := hLb.dist_le_mul (x - γ (τ t)) (y - γ (τ t))
        simpa [Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right] using h
      have h2 : ‖deriv γ (τ t)‖ ≤ B := hB (τ t) (hτ_mem t)
      calc |b (x - γ (τ t)) - b (y - γ (τ t))| * ‖deriv γ (τ t)‖
          ≤ (Lb * dist x y) * B := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = (Lb : ℝ) * B * dist x y := by ring
    norm_le := fun t x => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
      calc b (x - γ (τ t)) * ‖deriv γ (τ t)‖
          ≤ 1 * B := mul_le_mul b.le_one (hB (τ t) (hτ_mem t)) (norm_nonneg _) zero_le_one
        _ = B := one_mul _
    vanish_outside := fun t x hx => by
      have hdist : 2 * δ ≤ dist (x - γ (τ t)) 0 := by
        by_contra hlt
        push Not at hlt
        apply hx
        refine ⟨(τ t, x - γ (τ t)), ⟨hτ_mem t, ?_⟩, add_sub_cancel _ _⟩
        simpa [Metric.mem_closedBall] using hlt.le
      have hb0 : b (x - γ (τ t)) = 0 := b.zero_of_le_dist hdist
      simp [hb0]
  }
  refine ⟨AmbientIsotopy.ofCompactVectorField VF hK_sub_U, fun t ht => ?_⟩
  have huniq : EqOn (fun s => VF.globalFlow 0 s (γ 0)) γ (Icc (0 : ℝ) 1) := by
    refine ODE_solution_unique (v := VF.V) (K := VF.K) VF.lipschitz_space
      (HasDerivAt.continuousOn fun s _ => VF.globalFlow_hasDerivAt 0 s (γ 0))
      (fun s _ => (VF.globalFlow_hasDerivAt 0 s (γ 0)).hasDerivWithinAt)
      hγ_cont.continuousOn
      (fun s hs => ?_)
      (by simp)
    have hs_icc : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
    have hV_eq : VF.V s (γ s) = deriv γ s := by
      simp only [VF, hτ_eq s hs_icc, sub_self]
      rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self hδ_pos.le), one_smul]
    rw [hV_eq]
    exact (hγ_diff s).hasDerivAt.hasDerivWithinAt
  exact huniq ht

/-- **Homogeneity of Connected Open Sets in `Euc n`**:
For any connected open set `U ⊆ Euc n` and any two points `p, q ∈ U`, there exists a compactly
supported ambient isotopy `H : AmbientIsotopy n U` with `H.homeo 1 p = q`. -/
theorem exists_ambient_isotopy_moving_point_in_connected_open {n : ℕ} {U : Set (Euc n)}
    (hU : IsOpen U) (hconn : IsConnected U) {p q : Euc n} (hp : p ∈ U) (hq : q ∈ U) :
    ∃ H : AmbientIsotopy n U, H.homeo 1 p = q := by
  let S : Set (Euc n) := {x ∈ U | ∃ H : AmbientIsotopy n U, H.homeo 1 p = x}
  -- Helper: any two points in a ball contained in `U` can be connected by an ambient isotopy
  have hball_move : ∀ {x y : Euc n} {r : ℝ}, Metric.ball x r ⊆ U →
      x ∈ Metric.ball x r → y ∈ Metric.ball x r →
      ∃ H : AmbientIsotopy n U, H.homeo 1 x = y := fun {x y r} hsub hx hy => by
    let γ : ℝ → Euc n := fun t => (1 - t) • x + t • y
    have hγ_cd : ContDiff ℝ 1 γ :=
      ((contDiff_const.sub contDiff_id).smul contDiff_const).add (contDiff_id.smul contDiff_const)
    have hγ_U : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := fun t ht => by
      apply hsub
      exact (convex_ball x r) hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    obtain ⟨H, hH⟩ := exists_point_push_isotopy hU hγ_cd hγ_U
    have h0 : γ 0 = x := by simp [γ]
    have h1 : γ 1 = y := by simp [γ]
    refine ⟨H, ?_⟩
    have := hH 1 ⟨zero_le_one, le_rfl⟩
    rwa [h0, h1] at this
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hxU, H₁, hH₁⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hxU
    refine ⟨r, hr, fun y hy => ⟨hball hy, ?_⟩⟩
    obtain ⟨H₂, hH₂⟩ := hball_move hball (Metric.mem_ball_self hr) hy
    exact ⟨H₂.comp H₁, by simp [AmbientIsotopy.comp, hH₁, hH₂]⟩
  have hUS_open : IsOpen (U \ S) := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hxU, hxS⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hxU
    refine ⟨r, hr, fun y hy => ⟨hball hy, fun hyS => hxS ⟨hxU, ?_⟩⟩⟩
    obtain ⟨_, H₁, hH₁⟩ := hyS
    obtain ⟨H₂, hH₂⟩ := hball_move (x := x) (r := r) hball (Metric.mem_ball_self hr) hy
    exact ⟨H₂.inv.comp H₁, by
      simp only [AmbientIsotopy.comp, AmbientIsotopy.inv, Homeomorph.trans_apply, hH₁]
      rw [← hH₂, Homeomorph.symm_apply_apply]⟩
  have hU_sub : U ⊆ S ∪ (U \ S) := fun x hx => by
    by_cases hxS : x ∈ S
    · exact Or.inl hxS
    · exact Or.inr ⟨hx, hxS⟩
  have hpS : p ∈ S := ⟨hp, AmbientIsotopy.refl U, rfl⟩
  have hU_sub_S : U ⊆ S :=
    hconn.isPreconnected.subset_left_of_subset_union hS_open hUS_open
      (Set.disjoint_left.mpr fun _ hxS h => h.2 hxS)
      hU_sub ⟨p, hp, hpS⟩
  exact (hU_sub_S hq).2

/-! ## Part 3: Explicit Model Finger Move & Model Whitney Move in `ℝ⁴` -/

/-- Construct a point in `Euc 4 = EuclideanSpace ℝ (Fin 4)` from its four coordinates. -/
def mkEuc4 (a b c d : ℝ) : Euc 4 :=
  WithLp.toLp 2 ![a, b, c, d]

@[simp] lemma mkEuc4_zero (a b c d : ℝ) : mkEuc4 a b c d 0 = a := rfl
@[simp] lemma mkEuc4_one (a b c d : ℝ) : mkEuc4 a b c d 1 = b := rfl
@[simp] lemma mkEuc4_two (a b c d : ℝ) : mkEuc4 a b c d 2 = c := rfl
@[simp] lemma mkEuc4_three (a b c d : ℝ) : mkEuc4 a b c d 3 = d := rfl

lemma euc4_ext {x y : Euc 4} (h0 : x 0 = y 0) (h1 : x 1 = y 1)
    (h2 : x 2 = y 2) (h3 : x 3 = y 3) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

lemma norm_sq_euc4 (x : Euc 4) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp [Real.norm_eq_abs, sq_abs]

lemma hasDerivAt_mkEuc4 {f₀ f₁ f₂ f₃ : ℝ → ℝ} {f₀' f₁' f₂' f₃' t : ℝ}
    (h0 : HasDerivAt f₀ f₀' t) (h1 : HasDerivAt f₁ f₁' t)
    (h2 : HasDerivAt f₂ f₂' t) (h3 : HasDerivAt f₃ f₃' t) :
    HasDerivAt (fun s => mkEuc4 (f₀ s) (f₁ s) (f₂ s) (f₃ s)) (mkEuc4 f₀' f₁' f₂' f₃') t := by
  have hpi : HasDerivAt (fun s => ![f₀ s, f₁ s, f₂ s, f₃ s]) ![f₀', f₁', f₂', f₃'] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i <;> assumption
  have hclm := ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t hpi
  exact hclm

lemma contDiff_mkEuc4 {n : ℕ∞} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ f₂ f₃ : E → ℝ}
    (h0 : ContDiff ℝ n f₀) (h1 : ContDiff ℝ n f₁)
    (h2 : ContDiff ℝ n f₂) (h3 : ContDiff ℝ n f₃) :
    ContDiff ℝ n (fun x => mkEuc4 (f₀ x) (f₁ x) (f₂ x) (f₃ x)) := by
  have hpi : ContDiff ℝ n (fun x => ![f₀ x, f₁ x, f₂ x, f₃ x]) := by
    rw [contDiff_pi]
    intro i
    fin_cases i <;> assumption
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.contDiff.comp hpi

/-! ### Exact Analytical Properties of `Real.smoothTransition` -/

private lemma hasDerivAt_expNegInvGlue_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt expNegInvGlue (Real.exp (-x⁻¹) * x⁻¹ ^ 2) x := by
  have h1 : HasDerivAt (fun y : ℝ => Real.exp (-y⁻¹)) (Real.exp (-x⁻¹) * (-( -(x ^ 2)⁻¹))) x :=
    ((hasDerivAt_inv hx.ne').neg).exp
  have h2 : Real.exp (-x⁻¹) * -(-(x ^ 2)⁻¹) = Real.exp (-x⁻¹) * x⁻¹ ^ 2 := by
    rw [neg_neg, inv_pow]
  rw [h2] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  simp [expNegInvGlue, not_le.mpr hy]

/-- Explicit derivative of `Real.smoothTransition` on `(0, 1)`. -/
private lemma hasDerivAt_smoothTransition_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt Real.smoothTransition
      ((Real.exp (-x⁻¹) * x⁻¹ ^ 2 * expNegInvGlue (1 - x) +
        expNegInvGlue x * (Real.exp (-(1 - x)⁻¹) * (1 - x)⁻¹ ^ 2)) /
        (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2) x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hg : HasDerivAt expNegInvGlue (Real.exp (-x⁻¹) * x⁻¹ ^ 2) x :=
    hasDerivAt_expNegInvGlue_of_pos hx.1
  have hh_inner : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
  have hh : HasDerivAt (fun y => expNegInvGlue (1 - y))
      (-(Real.exp (-(1 - x)⁻¹) * (1 - x)⁻¹ ^ 2)) x := by
    have hcomp := (hasDerivAt_expNegInvGlue_of_pos h1x).comp x hh_inner
    simpa [Function.comp_def] using hcomp
  have hdiv := hg.fun_div (hg.fun_add hh) (Real.smoothTransition.pos_denom x).ne'
  have hfun : Real.smoothTransition =
      fun y => expNegInvGlue y / (expNegInvGlue y + expNegInvGlue (1 - y)) := rfl
  rw [hfun]
  convert hdiv using 1
  ring

/-- `Real.smoothTransition` is strictly increasing on `[0, 1]`. -/
lemma strictMonoOn_smoothTransition : StrictMonoOn Real.smoothTransition (Icc (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) Real.smoothTransition.continuous.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_smoothTransition_of_mem_Ioo hx).deriv]
  have hxpos : 0 < x := hx.1
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hg : 0 < expNegInvGlue x := expNegInvGlue.pos_of_pos hxpos
  have hh : 0 < expNegInvGlue (1 - x) := expNegInvGlue.pos_of_pos h1x
  have hnum : 0 < Real.exp (-x⁻¹) * x⁻¹ ^ 2 * expNegInvGlue (1 - x) +
      expNegInvGlue x * (Real.exp (-(1 - x)⁻¹) * (1 - x)⁻¹ ^ 2) := by
    have h1 : 0 < Real.exp (-x⁻¹) * x⁻¹ ^ 2 * expNegInvGlue (1 - x) := by positivity
    have h2 : 0 < expNegInvGlue x * (Real.exp (-(1 - x)⁻¹) * (1 - x)⁻¹ ^ 2) := by positivity
    linarith
  have hden : 0 < (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2 := by positivity
  exact div_pos hnum hden

@[simp]
lemma smoothTransition_half : Real.smoothTransition (1 / 2) = 1 / 2 := by
  unfold Real.smoothTransition
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1]
  have hpos : 0 < expNegInvGlue (1 / 2) := expNegInvGlue.pos_of_pos (by norm_num)
  field_simp [hpos.ne']
  ring

lemma smoothTransition_eq_half_iff {x : ℝ} :
    Real.smoothTransition x = 1 / 2 ↔ x = 1 / 2 := by
  constructor
  · intro hx
    have hgt : 0 < x := by
      by_contra hle
      push Not at hle
      rw [Real.smoothTransition.zero_of_nonpos hle] at hx
      norm_num at hx
    have hlt : x < 1 := by
      by_contra hge
      push Not at hge
      rw [Real.smoothTransition.one_of_one_le hge] at hx
      norm_num at hx
    exact strictMonoOn_smoothTransition.injOn ⟨hgt.le, hlt.le⟩ ⟨by norm_num, by norm_num⟩
      (hx.trans smoothTransition_half.symm)
  · rintro rfl
    exact smoothTransition_half

/-- Exact derivative of `Real.smoothTransition` at `1 / 2` is `2`. -/
lemma hasDerivAt_smoothTransition_half :
    HasDerivAt Real.smoothTransition 2 (1 / 2) := by
  have h := hasDerivAt_smoothTransition_of_mem_Ioo (x := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
  convert h using 1
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hinv : ((1 / 2 : ℝ))⁻¹ = 2 := by norm_num
  have hval : expNegInvGlue (1 / 2) = Real.exp (-2) := by
    simp [expNegInvGlue]
  rw [hsub, hval, hinv]
  have hexp : Real.exp (-2) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hexp]
  ring

/-! ### Explicit Model Finger Move in `ℝ⁴` -/

/-- Standard horizontal 2-plane `A = {x ∈ ℝ⁴ | x₂ = 0 ∧ x₃ = 0}`. -/
def modelSheetA : Set (Euc 4) :=
  {x : Euc 4 | x 2 = 0 ∧ x 3 = 0}

/-- Standard shifted transverse 2-plane `B = {x ∈ ℝ⁴ | x₀ = 0 ∧ x₂ = 1}`. -/
def modelSheetB : Set (Euc 4) :=
  {x : Euc 4 | x 0 = 0 ∧ x 2 = 1}

/-- The two initial model sheets `A` and `B` are completely disjoint. -/
lemma modelSheetA_disjoint_B : Disjoint modelSheetA modelSheetB := by
  rw [Set.disjoint_iff]
  rintro x ⟨⟨hx2, _⟩, ⟨_, hx2'⟩⟩
  linarith

/-- Smooth bump in the `x₂`-direction equal to `1` on `[0, 2]` and supported in `(-1, 3)`. -/
noncomputable def fingerBump2 : ContDiffBump (1 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- Smooth bump in the `x₃`-direction equal to `1` on `[-1/2, 1/2]` and supported in `(-1, 1)`. -/
noncomputable def fingerBump3 : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- Scalar amplitude `β(x₀, x₁, x₃) = 2 * smoothTransition(1 - (x₀² + x₁²)) * χ₃(x₃)`
of the model finger-move vector field. -/
noncomputable def fingerAmplitude (x : Euc 4) : ℝ :=
  2 * Real.smoothTransition (1 - (x 0 ^ 2 + x 1 ^ 2)) * fingerBump3 (x 3)

lemma fingerAmplitude_nonneg (x : Euc 4) : 0 ≤ fingerAmplitude x := by
  unfold fingerAmplitude
  have h1 := Real.smoothTransition.nonneg (1 - (x 0 ^ 2 + x 1 ^ 2))
  have h2 := fingerBump3.nonneg (x := x 3)
  positivity

lemma fingerAmplitude_le_two (x : Euc 4) : fingerAmplitude x ≤ 2 := by
  unfold fingerAmplitude
  have h1 := Real.smoothTransition.le_one (1 - (x 0 ^ 2 + x 1 ^ 2))
  have h2 := fingerBump3.le_one (x := x 3)
  have h1' := Real.smoothTransition.nonneg (1 - (x 0 ^ 2 + x 1 ^ 2))
  have h2' := fingerBump3.nonneg (x := x 3)
  nlinarith

/-- Autonomous smooth vector field generating the model finger move in `ℝ⁴`, pointing purely in
the `x₂`-direction and supported inside `Metric.closedBall 0 (7/2) ⊆ Metric.ball 0 4`. -/
noncomputable def fingerVec (x : Euc 4) : Euc 4 :=
  mkEuc4 0 0 (fingerAmplitude x * fingerBump2 (x 2)) 0

lemma fingerVec_contDiff : ContDiff ℝ 1 fingerVec := by
  unfold fingerVec fingerAmplitude
  have hcoord : ∀ i : Fin 4, ContDiff ℝ 1 (fun x : Euc 4 => x i) := fun i =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp
      (EuclideanSpace.equiv (Fin 4) ℝ).toContinuousLinearMap).contDiff
  have htrans : ContDiff ℝ 1 (fun x : Euc 4 => Real.smoothTransition (1 - (x 0 ^ 2 + x 1 ^ 2))) :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (((hcoord 0).pow 2).add ((hcoord 1).pow 2)))
  have hb3 : ContDiff ℝ 1 (fun x : Euc 4 => fingerBump3 (x 3)) :=
    (fingerBump3.contDiff (n := 1)).comp (hcoord 3)
  have hb2 : ContDiff ℝ 1 (fun x : Euc 4 => fingerBump2 (x 2)) :=
    (fingerBump2.contDiff (n := 1)).comp (hcoord 2)
  exact contDiff_mkEuc4 contDiff_const contDiff_const
    (((contDiff_const.mul htrans).mul hb3).mul hb2) contDiff_const

lemma fingerVec_vanish_outside {x : Euc 4} (hx : x ∉ Metric.closedBall (0 : Euc 4) (7 / 2)) :
    fingerVec x = 0 := by
  have hgt : (7 / 2 : ℝ) < ‖x‖ := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hsq : (49 / 4 : ℝ) < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    rw [← norm_sq_euc4]
    nlinarith [norm_nonneg x]
  have hprod : fingerAmplitude x * fingerBump2 (x 2) = 0 := by
    by_cases h01 : 1 ≤ x 0 ^ 2 + x 1 ^ 2
    · have hst : Real.smoothTransition (1 - (x 0 ^ 2 + x 1 ^ 2)) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      simp [fingerAmplitude, hst]
    · by_cases h3 : 1 ≤ |x 3|
      · have hb3 : fingerBump3 (x 3) = 0 :=
          fingerBump3.zero_of_le_dist (by simpa [fingerBump3, Real.dist_eq] using h3)
        simp [fingerAmplitude, hb3]
      · push Not at h01 h3
        have hx3sq : x 3 ^ 2 < 1 := by nlinarith [sq_abs (x 3), abs_nonneg (x 3)]
        have hx2sq : (41 / 4 : ℝ) < x 2 ^ 2 := by linarith
        have hdist2 : fingerBump2.rOut ≤ dist (x 2) 1 := by
          change (2 : ℝ) ≤ dist (x 2) 1
          rw [Real.dist_eq]
          rcases le_or_gt (x 2) 1 with hle | hgt2
          · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
            nlinarith
          · rw [abs_of_pos (sub_pos.mpr hgt2)]
            nlinarith
        have hb2 : fingerBump2 (x 2) = 0 := fingerBump2.zero_of_le_dist hdist2
        simp [hb2]
  apply euc4_ext <;> simp [fingerVec, hprod]

lemma fingerVec_norm_le (x : Euc 4) : ‖fingerVec x‖ ≤ (2 : ℝ≥0) := by
  have h1 := fingerAmplitude_nonneg x
  have h2 := fingerAmplitude_le_two x
  have h3 := fingerBump2.nonneg (x := x 2)
  have h4 := fingerBump2.le_one (x := x 2)
  have hprod0 : 0 ≤ fingerAmplitude x * fingerBump2 (x 2) := mul_nonneg h1 h3
  have hprod2 : fingerAmplitude x * fingerBump2 (x 2) ≤ 2 := by
    calc fingerAmplitude x * fingerBump2 (x 2) ≤ 2 * 1 := mul_le_mul h2 h4 h3 (by norm_num)
      _ = 2 := mul_one 2
  have hsq : ‖fingerVec x‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [norm_sq_euc4]
    simp only [fingerVec, mkEuc4_zero, mkEuc4_one, mkEuc4_two, mkEuc4_three,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, add_zero]
    nlinarith
  have hle : ‖fingerVec x‖ ≤ (2 : ℝ) := by nlinarith [norm_nonneg (fingerVec x)]
  exact_mod_cast hle

/-- The `CompactVectorField 4` generating the model finger move, supported in
`Metric.closedBall 0 (7/2) ⊆ Metric.ball 0 4`. -/
noncomputable def fingerVectorField : CompactVectorField 4 :=
  let hLip := exists_lipschitzWith_of_contDiff_vanish_outside
    fingerVec_contDiff (isCompact_closedBall (0 : Euc 4) (7 / 2))
    (fun _ hx => fingerVec_vanish_outside hx)
  { V := fun _ => fingerVec
    K := Classical.choose hLip
    M := 2
    supp := Metric.closedBall (0 : Euc 4) (7 / 2)
    isCompact_supp := isCompact_closedBall (0 : Euc 4) (7 / 2)
    continuous_time := fun _ => continuous_const
    lipschitz_space := fun _ => Classical.choose_spec hLip
    norm_le := fun _ x => fingerVec_norm_le x
    vanish_outside := fun _ _ hx => fingerVec_vanish_outside hx }

/-- The compactly supported ambient isotopy of `ℝ⁴` inside `Metric.ball 0 4` performing the
model finger move. -/
noncomputable def fingerIsotopy : AmbientIsotopy 4 (Metric.ball (0 : Euc 4) 4) :=
  AmbientIsotopy.ofCompactVectorField fingerVectorField
    (Metric.closedBall_subset_ball (by norm_num))

/-- Exact closed-form evaluation of `fingerIsotopy` on any point with `x 2 = 0` for `t ∈ [0, 1]`. -/
lemma fingerIsotopy_apply_of_two_eq_zero {x : Euc 4} (hx2 : x 2 = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    fingerIsotopy.homeo t x = mkEuc4 (x 0) (x 1) (t * fingerAmplitude x) (x 3) := by
  let γ : ℝ → Euc 4 := fun s => mkEuc4 (x 0) (x 1) (s * fingerAmplitude x) (x 3)
  have huniq : EqOn (fun s => fingerVectorField.globalFlow 0 s x) γ (Icc (0 : ℝ) 1) := by
    refine ODE_solution_unique (v := fingerVectorField.V) (K := fingerVectorField.K)
      fingerVectorField.lipschitz_space
      (HasDerivAt.continuousOn fun s _ => fingerVectorField.globalFlow_hasDerivAt 0 s x)
      (fun s _ => (fingerVectorField.globalFlow_hasDerivAt 0 s x).hasDerivWithinAt)
      (HasDerivAt.continuousOn fun s _ =>
        hasDerivAt_mkEuc4 (hasDerivAt_const s (x 0)) (hasDerivAt_const s (x 1))
          (by simpa using (hasDerivAt_id s).mul_const (fingerAmplitude x))
          (hasDerivAt_const s (x 3)))
      (fun s hs => ?_)
      ?_
    · have hs_icc : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
      have hamp_eq : fingerAmplitude (γ s) = fingerAmplitude x := by
        simp [fingerAmplitude, γ]
      have hz_mem : s * fingerAmplitude x ∈ Metric.closedBall (1 : ℝ) 1 := by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        have h0 : 0 ≤ s * fingerAmplitude x :=
          mul_nonneg hs_icc.1 (fingerAmplitude_nonneg x)
        have h2 : s * fingerAmplitude x ≤ 2 := by
          calc s * fingerAmplitude x ≤ 1 * 2 :=
                mul_le_mul hs_icc.2 (fingerAmplitude_le_two x) (fingerAmplitude_nonneg x) zero_le_one
            _ = 2 := one_mul 2
        exact ⟨by linarith, by linarith⟩
      have hb2 : fingerBump2 (γ s 2) = 1 :=
        fingerBump2.one_of_mem_closedBall (by simpa [γ, fingerBump2] using hz_mem)
      have hV_eq : fingerVectorField.V s (γ s) = mkEuc4 0 0 (fingerAmplitude x) 0 := by
        change fingerVec (γ s) = mkEuc4 0 0 (fingerAmplitude x) 0
        simp [fingerVec, hamp_eq, hb2]
      rw [hV_eq]
      exact (hasDerivAt_mkEuc4 (hasDerivAt_const s (x 0)) (hasDerivAt_const s (x 1))
        (by simpa using (hasDerivAt_id s).mul_const (fingerAmplitude x))
        (hasDerivAt_const s (x 3))).hasDerivWithinAt
    · rw [fingerVectorField.globalFlow_self]
      apply euc4_ext <;> simp [γ, hx2]
  exact huniq ht

/-- Explicit evaluation of the time-1 finger move on Sheet `A`:
`fingerIsotopy.homeo 1 (u₀, u₁, 0, 0) = (u₀, u₁, 2 * smoothTransition (1 - (u₀² + u₁²)), 0)`. -/
lemma fingerIsotopy_one_on_sheetA {x : Euc 4} (hx : x ∈ modelSheetA) :
    fingerIsotopy.homeo 1 x =
      mkEuc4 (x 0) (x 1) (2 * Real.smoothTransition (1 - (x 0 ^ 2 + x 1 ^ 2))) 0 := by
  have h := fingerIsotopy_apply_of_two_eq_zero hx.1 ⟨zero_le_one, le_rfl⟩
  have hb3 : fingerBump3 (x 3) = 1 := by
    rw [hx.2]
    exact fingerBump3.one_of_mem_closedBall
      (Metric.mem_closedBall_self (by change (0 : ℝ) ≤ 1 / 2; norm_num))
  rw [h, one_mul, fingerAmplitude, hb3, mul_one, hx.2]

/-- The finger-pushed sheet `A' = fingerIsotopy.homeo 1 '' modelSheetA`. -/
noncomputable def modelSheetA' : Set (Euc 4) :=
  fingerIsotopy.homeo 1 '' modelSheetA

/-- The radial coordinate `r₀ = √(1/2)` of the two intersection points `p₊` and `p₋`. -/
noncomputable def fingerRoot : ℝ := Real.sqrt (1 / 2)

lemma fingerRoot_pos : 0 < fingerRoot :=
  Real.sqrt_pos.mpr (by norm_num)

lemma fingerRoot_sq : fingerRoot ^ 2 = 1 / 2 :=
  Real.sq_sqrt (by norm_num)

/-- Positive-sign intersection point `p₊ = (0, +√(1/2), 1, 0)`. -/
noncomputable def fingerPosPt : Euc 4 := mkEuc4 0 fingerRoot 1 0

/-- Negative-sign intersection point `p₋ = (0, -√(1/2), 1, 0)`. -/
noncomputable def fingerNegPt : Euc 4 := mkEuc4 0 (-fingerRoot) 1 0

lemma fingerPosPt_ne_negPt : fingerPosPt ≠ fingerNegPt := by
  intro h
  have h1 := congrArg (fun x : Euc 4 => x 1) h
  simp only [fingerPosPt, fingerNegPt, mkEuc4_one] at h1
  linarith [fingerRoot_pos]

lemma fingerPosPt_mem_ball : fingerPosPt ∈ Metric.ball (0 : Euc 4) 4 := by
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖fingerPosPt‖ ^ 2 < 4 ^ 2 := by
    rw [norm_sq_euc4]
    simp only [fingerPosPt, mkEuc4_zero, mkEuc4_one, mkEuc4_two, mkEuc4_three, fingerRoot_sq]
    norm_num
  nlinarith [norm_nonneg fingerPosPt]

lemma fingerNegPt_mem_ball : fingerNegPt ∈ Metric.ball (0 : Euc 4) 4 := by
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖fingerNegPt‖ ^ 2 < 4 ^ 2 := by
    rw [norm_sq_euc4]
    simp only [fingerNegPt, mkEuc4_zero, mkEuc4_one, mkEuc4_two, mkEuc4_three, neg_sq,
      fingerRoot_sq]
    norm_num
  nlinarith [norm_nonneg fingerNegPt]

/-- Exact intersection locus: `modelSheetA' ∩ modelSheetB = {p₊, p₋}`. -/
lemma modelSheetA'_inter_B :
    modelSheetA' ∩ modelSheetB = {fingerPosPt, fingerNegPt} := by
  ext y
  constructor
  · rintro ⟨⟨x, hxA, rfl⟩, hyB⟩
    have hval := fingerIsotopy_one_on_sheetA hxA
    have hy0 : x 0 = 0 := by
      have := hyB.1
      rw [hval] at this
      simpa using this
    have hy2 : 2 * Real.smoothTransition (1 - (x 0 ^ 2 + x 1 ^ 2)) = 1 := by
      have := hyB.2
      rw [hval] at this
      simpa using this
    have hst : Real.smoothTransition (1 - x 1 ^ 2) = 1 / 2 := by
      rw [hy0] at hy2
      have h0 : (0 : ℝ) ^ 2 + x 1 ^ 2 = x 1 ^ 2 := by ring
      rw [h0] at hy2
      linarith
    have hx1_sq : x 1 ^ 2 = 1 / 2 := by
      have h := smoothTransition_eq_half_iff.mp hst
      linarith
    have hx1_cases : x 1 = fingerRoot ∨ x 1 = -fingerRoot := by
      have hsq : x 1 ^ 2 = fingerRoot ^ 2 := by rw [hx1_sq, fingerRoot_sq]
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    rw [hval, hy2, hy0]
    rcases hx1_cases with hpos | hneg
    · left
      rw [hpos]
      rfl
    · right
      rw [hneg]
      rfl
  · rintro (rfl | rfl)
    · refine ⟨⟨mkEuc4 0 fingerRoot 0 0, ⟨rfl, rfl⟩, ?_⟩, ⟨rfl, rfl⟩⟩
      rw [fingerIsotopy_one_on_sheetA ⟨rfl, rfl⟩]
      simp [fingerPosPt, fingerRoot_sq]
      norm_num
    · refine ⟨⟨mkEuc4 0 (-fingerRoot) 0 0, ⟨rfl, rfl⟩, ?_⟩, ⟨rfl, rfl⟩⟩
      rw [fingerIsotopy_one_on_sheetA ⟨rfl, rfl⟩]
      simp [fingerNegPt, fingerRoot_sq]
      norm_num

/-! ### Transversality and Opposite Orientation Signs at `p₊` and `p₋` -/

/-- Standard parametrization of `modelSheetA`. -/
def paramA (u : ℝ × ℝ) : Euc 4 := mkEuc4 u.1 u.2 0 0

/-- Smooth parametrization of the finger-pushed sheet `modelSheetA'`. -/
noncomputable def paramA' (u : ℝ × ℝ) : Euc 4 :=
  fingerIsotopy.homeo 1 (paramA u)

/-- Standard parametrization of `modelSheetB`. -/
def paramB (v : ℝ × ℝ) : Euc 4 := mkEuc4 0 v.1 1 v.2

lemma paramA'_eq (u : ℝ × ℝ) :
    paramA' u = mkEuc4 u.1 u.2 (2 * Real.smoothTransition (1 - (u.1 ^ 2 + u.2 ^ 2))) 0 := by
  simpa [paramA', paramA] using fingerIsotopy_one_on_sheetA (x := paramA u) ⟨rfl, rfl⟩

lemma range_paramA' : Set.range paramA' = modelSheetA' := by
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨paramA u, ⟨rfl, rfl⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(x 0, x 1), ?_⟩
    show fingerIsotopy.homeo 1 (paramA (x 0, x 1)) = fingerIsotopy.homeo 1 x
    congr 1
    apply euc4_ext <;> simp [paramA, hx.1, hx.2]

lemma range_paramB : Set.range paramB = modelSheetB := by
  ext y
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨rfl, rfl⟩
  · intro hy
    refine ⟨(y 1, y 3), ?_⟩
    apply euc4_ext <;> simp [paramB, hy.1, hy.2]

/-- The 4×4 intersection Jacobian matrix whose columns are the tangent vectors
`∂₁f, ∂₂f, ∂₁g, ∂₂g` of two parametrized 2-sheets `f, g : ℝ × ℝ → Euc 4` at `(u, v)`. -/
noncomputable def intersectionMatrix (f g : ℝ × ℝ → Euc 4) (u v : ℝ × ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    match j with
    | 0 => deriv (fun s => f (s, u.2)) u.1 i
    | 1 => deriv (fun s => f (u.1, s)) u.2 i
    | 2 => deriv (fun s => g (s, v.2)) v.1 i
    | 3 => deriv (fun s => g (v.1, s)) v.2 i

private lemma det_finger_matrix (c : ℝ) :
    Matrix.det (Matrix.of ![![1, 0, 0, 0], ![0, 1, 1, 0], ![0, c, 0, 0], ![0, 0, 0, 1]] :
      Matrix (Fin 4) (Fin 4) ℝ) = -c := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [Matrix.det_fin_three]
  simp [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]

private lemma intersectionMatrix_finger_eq (ε : ℝ) (hε : ε ^ 2 = 1) :
    intersectionMatrix paramA' paramB (0, ε * fingerRoot) (ε * fingerRoot, 0) =
      Matrix.of ![![1, 0, 0, 0], ![0, 1, 1, 0], ![0, -(8 * ε * fingerRoot), 0, 0], ![0, 0, 0, 1]] := by
  have hsq : (ε * fingerRoot) ^ 2 = 1 / 2 := by
    rw [mul_pow, hε, one_mul, fingerRoot_sq]
  have hhalf : 1 - ((0 : ℝ) ^ 2 + (ε * fingerRoot) ^ 2) = 1 / 2 := by
    rw [hsq]; norm_num
  -- Partial derivative of `paramA'` w.r.t. first coordinate at `(0, ε * fingerRoot)`
  have hdA1 : HasDerivAt (fun s => paramA' (s, ε * fingerRoot)) (mkEuc4 1 0 0 0) 0 := by
    have hfun : (fun s => paramA' (s, ε * fingerRoot)) =
        fun s => mkEuc4 s (ε * fingerRoot)
          (2 * Real.smoothTransition (1 - (s ^ 2 + (ε * fingerRoot) ^ 2))) 0 := by
      funext s; exact paramA'_eq (s, ε * fingerRoot)
    rw [hfun]
    have hinner : HasDerivAt (fun s : ℝ => 1 - (s ^ 2 + (ε * fingerRoot) ^ 2)) 0 (0 : ℝ) := by
      have h1 : HasDerivAt (fun s : ℝ => s ^ 2 + (ε * fingerRoot) ^ 2) (2 * (0 : ℝ) ^ 1 + 0) (0 : ℝ) :=
        (hasDerivAt_pow 2 (0 : ℝ)).fun_add (hasDerivAt_const (0 : ℝ) ((ε * fingerRoot) ^ 2))
      have h2 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub h1
      simpa using h2
    have hst : HasDerivAt Real.smoothTransition 2 (1 - ((0 : ℝ) ^ 2 + (ε * fingerRoot) ^ 2)) := by
      rw [hhalf]; exact hasDerivAt_smoothTransition_half
    have hcomp : HasDerivAt
        (fun s : ℝ => 2 * Real.smoothTransition (1 - (s ^ 2 + (ε * fingerRoot) ^ 2))) 0 (0 : ℝ) := by
      have h := (hst.comp (0 : ℝ) hinner).const_mul 2
      simpa [Function.comp_def] using h
    exact hasDerivAt_mkEuc4 (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) _)
      hcomp (hasDerivAt_const (0 : ℝ) 0)
  -- Partial derivative of `paramA'` w.r.t. second coordinate at `(0, ε * fingerRoot)`
  have hdA2 : HasDerivAt (fun s => paramA' (0, s))
      (mkEuc4 0 1 (-(8 * ε * fingerRoot)) 0) (ε * fingerRoot) := by
    have hfun : (fun s => paramA' (0, s)) =
        fun s => mkEuc4 0 s (2 * Real.smoothTransition (1 - ((0 : ℝ) ^ 2 + s ^ 2))) 0 := by
      funext s; exact paramA'_eq (0, s)
    rw [hfun]
    have hinner : HasDerivAt (fun s : ℝ => 1 - ((0 : ℝ) ^ 2 + s ^ 2))
        (-(2 * (ε * fingerRoot))) (ε * fingerRoot) := by
      have h1 : HasDerivAt (fun s : ℝ => (0 : ℝ) ^ 2 + s ^ 2)
          (0 + 2 * (ε * fingerRoot) ^ 1) (ε * fingerRoot) :=
        (hasDerivAt_const (ε * fingerRoot) ((0 : ℝ) ^ 2)).fun_add
          (hasDerivAt_pow 2 (ε * fingerRoot))
      have h2 := (hasDerivAt_const (ε * fingerRoot) (1 : ℝ)).fun_sub h1
      convert h2 using 1
      ring
    have hst : HasDerivAt Real.smoothTransition 2 (1 - ((0 : ℝ) ^ 2 + (ε * fingerRoot) ^ 2)) := by
      rw [hhalf]; exact hasDerivAt_smoothTransition_half
    have hcomp : HasDerivAt
        (fun s : ℝ => 2 * Real.smoothTransition (1 - ((0 : ℝ) ^ 2 + s ^ 2)))
        (-(8 * ε * fingerRoot)) (ε * fingerRoot) := by
      have h := (hst.comp (ε * fingerRoot) hinner).const_mul 2
      simp only [Function.comp_def] at h
      convert h using 1
      ring
    exact hasDerivAt_mkEuc4 (hasDerivAt_const _ 0) (hasDerivAt_id _) hcomp (hasDerivAt_const _ 0)
  -- Partial derivatives of `paramB`
  have hdB1 : HasDerivAt (fun s => paramB (s, 0)) (mkEuc4 0 1 0 0) (ε * fingerRoot) :=
    hasDerivAt_mkEuc4 (hasDerivAt_const _ 0) (hasDerivAt_id _)
      (hasDerivAt_const _ 1) (hasDerivAt_const _ 0)
  have hdB2 : HasDerivAt (fun s => paramB (ε * fingerRoot, s)) (mkEuc4 0 0 0 1) 0 :=
    hasDerivAt_mkEuc4 (hasDerivAt_const _ 0) (hasDerivAt_const _ _)
      (hasDerivAt_const _ 1) (hasDerivAt_id 0)
  ext i j
  fin_cases j <;> fin_cases i <;>
    simp [intersectionMatrix, hdA1.deriv, hdA2.deriv, hdB1.deriv, hdB2.deriv]

/-- The intersection Jacobian determinant at `p₊` is `+8 * √(1/2) > 0`. -/
lemma intersectionMatrix_det_pos :
    Matrix.det (intersectionMatrix paramA' paramB (0, fingerRoot) (fingerRoot, 0)) =
      8 * fingerRoot ∧
    0 < Matrix.det (intersectionMatrix paramA' paramB (0, fingerRoot) (fingerRoot, 0)) := by
  have hM := intersectionMatrix_finger_eq 1 (by norm_num)
  simp only [one_mul, mul_one] at hM
  rw [hM, det_finger_matrix, neg_neg]
  exact ⟨rfl, by linarith [fingerRoot_pos]⟩

/-- The intersection Jacobian determinant at `p₋` is `-8 * √(1/2) < 0`. -/
lemma intersectionMatrix_det_neg :
    Matrix.det (intersectionMatrix paramA' paramB (0, -fingerRoot) (-fingerRoot, 0)) =
      -(8 * fingerRoot) ∧
    Matrix.det (intersectionMatrix paramA' paramB (0, -fingerRoot) (-fingerRoot, 0)) < 0 := by
  have hM := intersectionMatrix_finger_eq (-1) (by norm_num)
  have hring : -(8 * (-1 : ℝ) * fingerRoot) = 8 * fingerRoot := by ring
  simp only [neg_one_mul] at hM
  rw [hring] at hM
  rw [hM, det_finger_matrix]
  exact ⟨rfl, by linarith [fingerRoot_pos]⟩

/-- The standard Whitney disc `W ⊆ Metric.ball 0 4` pairing `p₊` and `p₋` between `A'` and `B`. -/
def modelWhitneyDisc : Set (Euc 4) :=
  {x : Euc 4 | x 0 = 0 ∧ x 3 = 0 ∧ |x 1| ≤ fingerRoot ∧
    1 ≤ x 2 ∧ x 2 ≤ 2 * Real.smoothTransition (1 - x 1 ^ 2)}

lemma fingerPosPt_mem_whitneyDisc : fingerPosPt ∈ modelWhitneyDisc := by
  refine ⟨rfl, rfl, ?_, le_rfl, ?_⟩
  · simp [fingerPosPt, abs_of_pos fingerRoot_pos]
  · simp [fingerPosPt, fingerRoot_sq]
    norm_num

lemma fingerNegPt_mem_whitneyDisc : fingerNegPt ∈ modelWhitneyDisc := by
  refine ⟨rfl, rfl, ?_, le_rfl, ?_⟩
  · simp [fingerNegPt, abs_of_pos fingerRoot_pos]
  · simp [fingerNegPt, fingerRoot_sq]
    norm_num

lemma modelWhitneyDisc_subset_ball : modelWhitneyDisc ⊆ Metric.ball (0 : Euc 4) 4 := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right]
  have hx1_sq : x 1 ^ 2 ≤ 1 / 2 := by
    have h := hx.2.2.1
    rw [← sq_abs]
    nlinarith [abs_nonneg (x 1), fingerRoot_sq]
  have hx2_le : x 2 ≤ 2 := by
    calc x 2 ≤ 2 * Real.smoothTransition (1 - x 1 ^ 2) := hx.2.2.2.2
      _ ≤ 2 * 1 := by gcongr; exact Real.smoothTransition.le_one _
      _ = 2 := mul_one 2
  have hx2_sq : x 2 ^ 2 ≤ 4 := by nlinarith [hx.2.2.2.1]
  have hsq : ‖x‖ ^ 2 < 4 ^ 2 := by
    rw [norm_sq_euc4, hx.1, hx.2.1]
    nlinarith
  nlinarith [norm_nonneg x]

/-- **Model Finger Move in `ℝ⁴` (BKKPR Ch. 11.1)**:
Starting from the disjoint standard 2-planes `modelSheetA` and `modelSheetB`, there exists a
compactly supported ambient isotopy `H : AmbientIsotopy 4 (Metric.ball 0 4)` pushing `modelSheetA`
across `modelSheetB` so that `(H.homeo 1 '' modelSheetA) ∩ modelSheetB = {p₊, p₋}` consists of
two distinct transverse intersection points of opposite orientation signs. -/
theorem model_finger_move_4d :
    Disjoint modelSheetA modelSheetB ∧
    ∃ H : AmbientIsotopy 4 (Metric.ball (0 : Euc 4) 4),
      (H.homeo 1 '' modelSheetA) ∩ modelSheetB = {fingerPosPt, fingerNegPt} ∧
      fingerPosPt ≠ fingerNegPt ∧
      H.homeo 1 (paramA (0, fingerRoot)) = fingerPosPt ∧
      paramB (fingerRoot, 0) = fingerPosPt ∧
      H.homeo 1 (paramA (0, -fingerRoot)) = fingerNegPt ∧
      paramB (-fingerRoot, 0) = fingerNegPt ∧
      0 < Matrix.det
        (intersectionMatrix (fun u => H.homeo 1 (paramA u)) paramB (0, fingerRoot) (fingerRoot, 0)) ∧
      Matrix.det
        (intersectionMatrix (fun u => H.homeo 1 (paramA u)) paramB (0, -fingerRoot) (-fingerRoot, 0)) < 0 :=
  ⟨modelSheetA_disjoint_B,
    fingerIsotopy,
    modelSheetA'_inter_B,
    fingerPosPt_ne_negPt,
    by
      have h := paramA'_eq (0, fingerRoot)
      have h12 : (1 : ℝ) - ((0 : ℝ) ^ 2 + fingerRoot ^ 2) = 1 / 2 := by
        rw [fingerRoot_sq]; norm_num
      change paramA' (0, fingerRoot) = fingerPosPt
      rw [h, h12, smoothTransition_half]
      simp only [fingerPosPt]
      norm_num,
    rfl,
    by
      have h := paramA'_eq (0, -fingerRoot)
      have h12 : (1 : ℝ) - ((0 : ℝ) ^ 2 + (-fingerRoot) ^ 2) = 1 / 2 := by
        rw [neg_sq, fingerRoot_sq]; norm_num
      change paramA' (0, -fingerRoot) = fingerNegPt
      rw [h, h12, smoothTransition_half]
      simp only [fingerNegPt]
      norm_num,
    rfl,
    intersectionMatrix_det_pos.2,
    intersectionMatrix_det_neg.2⟩

/-- **Model Whitney Move in `ℝ⁴` (BKKPR Ch. 20)**:
Starting from the pair `(modelSheetA', modelSheetB)` intersecting transversely at the two
opposite-sign points `p₊, p₋` paired by the standard Whitney disc `modelWhitneyDisc ⊆ ball 0 4`,
the inverse ambient isotopy `H : AmbientIsotopy 4 (Metric.ball 0 4)` fixes `(ball 0 4)ᶜ`
pointwise and moves `modelSheetA'` off `modelSheetB`, canceling both intersection points. -/
theorem model_whitney_move_4d :
    modelSheetA' ∩ modelSheetB = {fingerPosPt, fingerNegPt} ∧
    fingerPosPt ∈ modelWhitneyDisc ∧
    fingerNegPt ∈ modelWhitneyDisc ∧
    modelWhitneyDisc ⊆ Metric.ball (0 : Euc 4) 4 ∧
    ∃ H : AmbientIsotopy 4 (Metric.ball (0 : Euc 4) 4),
      (∀ t x, x ∉ Metric.ball (0 : Euc 4) 4 → H.homeo t x = x) ∧
      H.homeo 1 '' modelSheetA' = modelSheetA ∧
      Disjoint (H.homeo 1 '' modelSheetA') modelSheetB := by
  refine ⟨modelSheetA'_inter_B, fingerPosPt_mem_whitneyDisc, fingerNegPt_mem_whitneyDisc,
    modelWhitneyDisc_subset_ball, fingerIsotopy.inv, ?_, ?_, ?_⟩
  · intro t x hx
    obtain ⟨K, hKU, _, hfix⟩ := fingerIsotopy.inv.exists_compact_support
    exact hfix t x fun hxK => hx (hKU hxK)
  · ext y
    simp only [AmbientIsotopy.inv, modelSheetA', Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      simpa using hx
    · intro hy
      exact ⟨fingerIsotopy.homeo 1 y, ⟨y, hy, rfl⟩, (fingerIsotopy.homeo 1).symm_apply_apply y⟩
  · have hEq : fingerIsotopy.inv.homeo 1 '' modelSheetA' = modelSheetA := by
      ext y
      simp only [AmbientIsotopy.inv, modelSheetA', Set.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        simpa using hx
      · intro hy
        exact ⟨fingerIsotopy.homeo 1 y, ⟨y, hy, rfl⟩, (fingerIsotopy.homeo 1).symm_apply_apply y⟩
    rw [hEq]
    exact modelSheetA_disjoint_B

/-! ### Local Topological Whitney Move in a General Manifold / Hausdorff Space -/

/-- Extending a compactly supported homeomorphism `g : X ≃ₜ X` across an open embedding
`φ : X ↪ M` into a Hausdorff space `M`, fixing `(φ '' K)ᶜ` pointwise. -/
noncomputable def extendHomeoOfOpenEmbedding
    {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] [T2Space M]
    {φ : X → M} (hφ : Topology.IsOpenEmbedding φ)
    (g : X ≃ₜ X) {K : Set X} (hK : IsCompact K) (hfix : ∀ x ∉ K, g x = x) :
    M ≃ₜ M := by
  classical
  let f : M → M := fun y => if hy : y ∈ Set.range φ then φ (g (Classical.choose hy)) else y
  let fInv : M → M := fun y => if hy : y ∈ Set.range φ then φ (g.symm (Classical.choose hy)) else y
  have hf_φ : ∀ x, f (φ x) = φ (g x) := fun x => by
    have hx : φ x ∈ Set.range φ := ⟨x, rfl⟩
    simp only [f, dite_eq_left hx]
    congr 1
    exact congrArg g (hφ.injective (Classical.choose_spec hx))
  have hfInv_φ : ∀ x, fInv (φ x) = φ (g.symm x) := fun x => by
    have hx : φ x ∈ Set.range φ := ⟨x, rfl⟩
    simp only [fInv, dite_eq_left hx]
    congr 1
    exact congrArg g.symm (hφ.injective (Classical.choose_spec hx))
  have hf_out : ∀ y ∉ Set.range φ, f y = y := fun y hy => dite_eq_right hy
  have hfInv_out : ∀ y ∉ Set.range φ, fInv y = y := fun y hy => dite_eq_right hy
  have hfix_symm : ∀ x ∉ K, g.symm x = x := fun x hx => by
    have h := hfix x hx
    calc g.symm x = g.symm (g x) := by rw [h]
      _ = x := g.symm_apply_apply x
  have hcont_aux : ∀ (g' : X ≃ₜ X) (f' : M → M),
      (∀ x ∉ K, g' x = x) →
      (∀ x, f' (φ x) = φ (g' x)) →
      (∀ y ∉ Set.range φ, f' y = y) →
      Continuous f' := fun g' f' hg'fix hf'_φ hf'_out => by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ Set.range φ
    · rcases hy with ⟨x, rfl⟩
      have hopen : IsOpen (Set.range φ) := hφ.isOpen_range
      let e : X ≃ₜ Set.range φ := hφ.isEmbedding.toHomeomorph
      have he_eq : ∀ z : Set.range φ, φ (e.symm z) = z.1 := fun z => by
        rw [← hφ.isEmbedding.toHomeomorph_apply_coe (e.symm z)]
        exact congrArg Subtype.val (e.apply_symm_apply z)
      have hf'_on : ContinuousOn f' (Set.range φ) := by
        have hcomp : Continuous (fun z : Set.range φ => φ (g' (e.symm z))) :=
          hφ.continuous.comp (g'.continuous.comp e.symm.continuous)
        rw [continuousOn_iff_continuous_domRestrict]
        refine hcomp.congr fun z => ?_
        change φ (g' (e.symm z)) = f' z.1
        rw [← he_eq z, hf'_φ]
      exact hf'_on.continuousAt (hopen.mem_nhds ⟨x, rfl⟩)
    · have hclosed : IsClosed (φ '' K) := (hK.image hφ.continuous).isClosed
      have hopen : IsOpen (φ '' K)ᶜ := hclosed.isOpen_compl
      have hy_compl : y ∈ (φ '' K)ᶜ := fun ⟨x, _, hxy⟩ => hy ⟨x, hxy⟩
      have hev : f' =ᶠ[𝓝 y] id := by
        refine Filter.eventually_of_mem (hopen.mem_nhds hy_compl) fun z hz => ?_
        by_cases hz_range : z ∈ Set.range φ
        · rcases hz_range with ⟨x, rfl⟩
          have hxK : x ∉ K := fun hx => hz ⟨x, hx, rfl⟩
          rw [hf'_φ x, hg'fix x hxK, id]
        · exact hf'_out z hz_range
      exact continuousAt_id.congr hev.symm
  refine
    { toFun := f
      invFun := fInv
      left_inv := fun y => by
        by_cases hy : y ∈ Set.range φ
        · rcases hy with ⟨x, rfl⟩
          rw [hf_φ, hfInv_φ, g.symm_apply_apply]
        · rw [hf_out y hy, hfInv_out y hy]
      right_inv := fun y => by
        by_cases hy : y ∈ Set.range φ
        · rcases hy with ⟨x, rfl⟩
          rw [hfInv_φ, hf_φ, g.apply_symm_apply]
        · rw [hfInv_out y hy, hf_out y hy]
      continuous_toFun := hcont_aux g f hfix hf_φ hf_out
      continuous_invFun := hcont_aux g.symm fInv hfix_symm hfInv_φ hfInv_out }

lemma extendHomeoOfOpenEmbedding_apply_chart
    {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] [T2Space M]
    {φ : X → M} (hφ : Topology.IsOpenEmbedding φ)
    (g : X ≃ₜ X) {K : Set X} (hK : IsCompact K) (hfix : ∀ x ∉ K, g x = x) (x : X) :
    extendHomeoOfOpenEmbedding hφ g hK hfix (φ x) = φ (g x) := by
  classical
  change (if hy : φ x ∈ Set.range φ then φ (g (Classical.choose hy)) else φ x) = φ (g x)
  have hx : φ x ∈ Set.range φ := ⟨x, rfl⟩
  rw [dite_eq_left hx]
  congr 1
  exact congrArg g (hφ.injective (Classical.choose_spec hx))

lemma extendHomeoOfOpenEmbedding_apply_outside
    {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] [T2Space M]
    {φ : X → M} (hφ : Topology.IsOpenEmbedding φ)
    (g : X ≃ₜ X) {K : Set X} (hK : IsCompact K) (hfix : ∀ x ∉ K, g x = x)
    {y : M} (hy : y ∉ φ '' K) :
    extendHomeoOfOpenEmbedding hφ g hK hfix y = y := by
  classical
  by_cases hrange : y ∈ Set.range φ
  · rcases hrange with ⟨x, rfl⟩
    rw [extendHomeoOfOpenEmbedding_apply_chart]
    have hxK : x ∉ K := fun hx => hy ⟨x, hx, rfl⟩
    rw [hfix x hxK]
  · change (if h : y ∈ Set.range φ then φ (g (Classical.choose h)) else y) = y
    exact dite_eq_right hrange

/-- **Local Topological Whitney Move**:
Given a Hausdorff space `M`, an open embedding `φ : Euc 4 ↪ M` mapping the model Whitney pair
`(modelSheetA', modelSheetB)` inside `Metric.ball 0 4` to `(S₁ ∩ U, S₂ ∩ U)` where
`U = φ '' Metric.ball 0 4`, there exists a global homeomorphism `h : M ≃ₜ M` fixing `Uᶜ`
pointwise such that `(h '' S₁) ∩ S₂ = (S₁ ∩ S₂) \ {φ p₊, φ p₋}`, canceling the two paired
intersection points without introducing any new intersections. -/
theorem local_topological_whitney_move
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {φ : Euc 4 → M} (hφ : Topology.IsOpenEmbedding φ)
    {S₁ S₂ : Set M}
    (hS₁ : S₁ ∩ (φ '' Metric.ball (0 : Euc 4) 4) =
      φ '' (modelSheetA' ∩ Metric.ball (0 : Euc 4) 4))
    (hS₂ : S₂ ∩ (φ '' Metric.ball (0 : Euc 4) 4) =
      φ '' (modelSheetB ∩ Metric.ball (0 : Euc 4) 4)) :
    ∃ h : M ≃ₜ M,
      (∀ y ∉ φ '' Metric.ball (0 : Euc 4) 4, h y = y) ∧
      (h '' S₁) ∩ S₂ = (S₁ ∩ S₂) \ {φ fingerPosPt, φ fingerNegPt} := by
  obtain ⟨K, hKU, hKc, hfix⟩ := fingerIsotopy.inv.exists_compact_support
  let g : Euc 4 ≃ₜ Euc 4 := fingerIsotopy.inv.homeo 1
  have hg_fix : ∀ x ∉ K, g x = x := hfix 1
  have hg_symm_fix : ∀ x ∉ K, g.symm x = x := fun x hx => by
    calc g.symm x = g.symm (g x) := by rw [hg_fix x hx]
      _ = x := g.symm_apply_apply x
  have hg_ball : ∀ x, g.symm x ∈ Metric.ball (0 : Euc 4) 4 ↔ x ∈ Metric.ball (0 : Euc 4) 4 := by
    intro x
    by_cases hxK : x ∈ K
    · constructor
      · intro _; exact hKU hxK
      · intro _
        by_contra hnot
        have hnotK : g.symm x ∉ K := fun h => hnot (hKU h)
        have heq := hg_fix (g.symm x) hnotK
        rw [g.apply_symm_apply] at heq
        exact hnot (heq ▸ hKU hxK)
    · rw [hg_symm_fix x hxK]
  have hg_A' : g '' modelSheetA' = modelSheetA := by
    ext y
    simp only [g, AmbientIsotopy.inv, modelSheetA', Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      simpa using hx
    · intro hy
      exact ⟨fingerIsotopy.homeo 1 y, ⟨y, hy, rfl⟩, (fingerIsotopy.homeo 1).symm_apply_apply y⟩
  let h : M ≃ₜ M := extendHomeoOfOpenEmbedding hφ g hKc hg_fix
  have hh_out : ∀ y ∉ φ '' Metric.ball (0 : Euc 4) 4, h y = y := fun y hy =>
    extendHomeoOfOpenEmbedding_apply_outside hφ g hKc hg_fix fun hyK =>
      hy (Set.image_mono hKU hyK)
  have hh_symm_out : ∀ y ∉ φ '' Metric.ball (0 : Euc 4) 4, h.symm y = y := fun y hy => by
    calc h.symm y = h.symm (h y) := by rw [hh_out y hy]
      _ = y := h.symm_apply_apply y
  have hh_symm_chart : ∀ x, h.symm (φ x) = φ (g.symm x) := fun x => by
    have h1 := extendHomeoOfOpenEmbedding_apply_chart hφ g hKc hg_fix (g.symm x)
    rw [g.apply_symm_apply] at h1
    exact (h.symm_apply_eq.mpr h1.symm)
  refine ⟨h, hh_out, ?_⟩
  ext y
  by_cases hyU : y ∈ φ '' Metric.ball (0 : Euc 4) 4
  · rcases hyU with ⟨z, hz_ball, rfl⟩
    have hLHS : ¬ (φ z ∈ (h '' S₁) ∩ S₂) := by
      rintro ⟨hyS₁, hyS₂⟩
      have hpre : h.symm (φ z) ∈ S₁ := by
        rcases hyS₁ with ⟨w, hw, hwz⟩
        rw [← hwz, h.symm_apply_apply]
        exact hw
      rw [hh_symm_chart] at hpre
      have hgz_ball : g.symm z ∈ Metric.ball (0 : Euc 4) 4 := (hg_ball z).mpr hz_ball
      have hpre_U : φ (g.symm z) ∈ S₁ ∩ (φ '' Metric.ball (0 : Euc 4) 4) :=
        ⟨hpre, ⟨g.symm z, hgz_ball, rfl⟩⟩
      rw [hS₁] at hpre_U
      rcases hpre_U with ⟨w, ⟨hwA', _⟩, hweq⟩
      have hgzA' : g.symm z ∈ modelSheetA' := hφ.injective hweq ▸ hwA'
      have hzA : z ∈ modelSheetA := by
        rw [← hg_A']
        exact ⟨g.symm z, hgzA', g.apply_symm_apply z⟩
      have hzS₂ : φ z ∈ S₂ ∩ (φ '' Metric.ball (0 : Euc 4) 4) := ⟨hyS₂, ⟨z, hz_ball, rfl⟩⟩
      rw [hS₂] at hzS₂
      rcases hzS₂ with ⟨w', ⟨hw'B, _⟩, hw'eq⟩
      have hzB : z ∈ modelSheetB := hφ.injective hw'eq ▸ hw'B
      exact Set.disjoint_left.mp modelSheetA_disjoint_B hzA hzB
    have hRHS : ¬ (φ z ∈ (S₁ ∩ S₂) \ {φ fingerPosPt, φ fingerNegPt}) := by
      rintro ⟨⟨hzS₁, hzS₂⟩, hnot⟩
      have hz1 : φ z ∈ S₁ ∩ (φ '' Metric.ball (0 : Euc 4) 4) := ⟨hzS₁, ⟨z, hz_ball, rfl⟩⟩
      have hz2 : φ z ∈ S₂ ∩ (φ '' Metric.ball (0 : Euc 4) 4) := ⟨hzS₂, ⟨z, hz_ball, rfl⟩⟩
      rw [hS₁] at hz1
      rw [hS₂] at hz2
      rcases hz1 with ⟨w₁, ⟨hw₁A', _⟩, hw₁eq⟩
      rcases hz2 with ⟨w₂, ⟨hw₂B, _⟩, hw₂eq⟩
      have hz_inter : z ∈ modelSheetA' ∩ modelSheetB :=
        ⟨hφ.injective hw₁eq ▸ hw₁A', hφ.injective hw₂eq ▸ hw₂B⟩
      rw [modelSheetA'_inter_B] at hz_inter
      rcases hz_inter with rfl | rfl
      · exact hnot (Or.inl rfl)
      · exact hnot (Or.inr rfl)
    exact iff_of_false hLHS hRHS
  · have hnot_pts : y ∉ ({φ fingerPosPt, φ fingerNegPt} : Set M) := by
      rintro (rfl | rfl)
      · exact hyU ⟨fingerPosPt, fingerPosPt_mem_ball, rfl⟩
      · exact hyU ⟨fingerNegPt, fingerNegPt_mem_ball, rfl⟩
    have hmem_img : y ∈ h '' S₁ ↔ y ∈ S₁ := by
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hw_out : w ∉ φ '' Metric.ball (0 : Euc 4) 4 := by
          intro hwU
          apply hyU
          rcases hwU with ⟨x, hx, rfl⟩
          rw [extendHomeoOfOpenEmbedding_apply_chart]
          refine ⟨g x, ?_, rfl⟩
          have := (hg_ball (g x)).mp (by simpa using hx)
          exact this
        rwa [hh_out w hw_out]
      · intro hyS₁
        exact ⟨y, hyS₁, hh_out y hyU⟩
    simp only [Set.mem_inter_iff, Set.mem_sdiff, hmem_img, hnot_pts, not_false_eq_true, and_true]

end Poincare4DModern.DiffTop
