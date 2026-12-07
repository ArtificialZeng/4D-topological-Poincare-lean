import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_04C1_Obstruction16Detour4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03B_Stage1ExtAndInv2V3Interface4D

/-!
# Frontier #3 `Sub2.5` — Module S2B_04C: Global 4D Bridge-Disk & Unrestricted Winding Obstruction 16C
(`BKKPR15_16Stage4_SwarmP1AF3_S2B_04C_Obstruction16C_GlobalHomology4D`)

Closes every remaining geometric loophole in Obstruction 16 (`S2B_04B2A_Obstruction16_4D`) and
Obstruction 16B (`05E_04C1_Obstruction16Detour4D`, `Cdx25P1_01_DetourBudgetAndClear4D`):

1. **Section 1 — Elementary `S¹` Angle-Lift & Homotopy-Invariant Winding Number**:
   Self-contained proof (zero heavy imports) that any continuous `2π`-periodic loop
   `f : ℝ → Euc 2 \ {0}` admits a continuous angle lift `θ : [0, 2π] → ℝ` (`f t = ‖f t‖ • unitVec (θ t)`),
   whose net winding `θ (2π) - θ 0` is unique and invariant under continuous homotopies in `Euc 2 \ {0}`,
   and vanishes whenever `f` stays in an open half-plane (`⟨f t, w⟩ > 0`).
2. **Section 2 — Unrestricted All-`ℝ²` Meridian Winding Obstruction (`s2b_obstruction16C_any_loop_hits_T1_bridge_or_slab`)**:
   Drops BOTH the `γ t 0 < 0` restriction AND the `r₂ ≥ 45/64` restriction of `05E_04C1`!
   Proves that **ANY** continuous `2π`-periodic loop `γ : ℝ → Euc 2` with `‖γ t‖ ≤ 8` (`64×` wider than
   `b_B m`, free to wrap around the `+vn₀` side, `+w₂` side, `-w₂` side, or follow ANY path in `‖vn‖ ≤ 8`)
   whose winding around `(0, sin α) ∈ L_T1` is nonzero (e.g., homotopic in `Euc 2 \ {(0, sin α)}` to any
   meridian circle around `T_1`) **MUST** hit `T_1`, full `‖w‖ ≤ 1` `b_B m`, OR
   `SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m`!
3. **Section 3 — Global 4D Compact Bridge Disk `D_tot` (`s2b_obstruction16C_diskBridge_Dtot`)**:
   For **ANY** cap `M_B : SmoothCap4D (b_B m)` (independent of how `M_B` is chosen!) and **ANY**
   Stage-1 `.parallelTorus` `T_1 = (S1.t k).torusMap j '' modelPuncturedTorus4D` on label `m`
   (`0 < α ≤ 1 / 200`), constructs an explicit continuous map `D_tot : ClosedD2 → M` such that:
   - `∀ u : BoundaryS1, D_tot (boundaryS1ToD2 u) ∈ T_1` (ENTIRE boundary `∂D_tot` lies in `T_1`,
     with ZERO puncture exception on all of `S¹_Φ`!),
   - `∀ u : ClosedD2, ‖(u : Euc 2)‖ ≤ 1 / 2 → D_tot u = M_B.disc.core ⟨2 • u, _⟩`,
   - `∀ u : ClosedD2, 1 / 2 ≤ ‖(u : Euc 2)‖ → D_tot u ∈ full b_B m`,
   - `Set.range D_tot ⊆ Set.range M_B.disc.core ∪ full b_B m`.
   Thus in `M \ T_1`, `[D_tot]` is a compact relative 2-cycle whose boundary lies in `T_1`, forcing
   any Case-B boundary torus around `T_1` that avoids `M_B.disc.core` to intersect `full b_B m`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace Classical

/-! ## Section 1: Elementary `S¹` Angle-Lift & Homotopy-Invariant Winding Number -/

section WindingNumberS2B

/-- Closed-cover pasting for `ContinuousOn` (5-line elementary helper). -/
private lemma s2b_continuousOn_union_closed {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} {s t : Set α} (hs : IsClosed s) (ht : IsClosed t)
    (hfs : ContinuousOn f s) (hft : ContinuousOn f t) : ContinuousOn f (s ∪ t) := fun x _ => by
  rw [continuousWithinAt_union]
  refine ⟨?_, ?_⟩
  · by_cases hxs : x ∈ s
    · exact hfs x hxs
    · exact continuousWithinAt_of_notMem_closure (by rwa [hs.closure_eq])
  · by_cases hxt : x ∈ t
    · exact hft x hxt
    · exact continuousWithinAt_of_notMem_closure (by rwa [ht.closure_eq])

/-- Unit vector `(cos θ, sin θ)` in `Euc 2`. -/
def s2bUnitVec (θ : ℝ) : Euc 2 := WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

lemma s2bUnitVec_norm (θ : ℝ) : ‖s2bUnitVec θ‖ = 1 := by
  have hsq : ‖s2bUnitVec θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [s2bUnitVec, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (s2bUnitVec θ)]

lemma s2bUnitVec_add (a b : ℝ) :
    s2bUnitVec (a + b) = rotAngle2D b (s2bUnitVec a) := by
  ext i; fin_cases i <;> simp [s2bUnitVec, rotAngle2D, Real.cos_add, Real.sin_add] <;> ring

lemma s2bUnitVec_eq_iff {a b : ℝ} :
    s2bUnitVec a = s2bUnitVec b ↔ ∃ k : ℤ, a - b = k * (2 * Real.pi) := by
  constructor
  · intro h
    have hc : Real.cos a = Real.cos b := congrArg (fun u : Euc 2 => u 0) h
    have hs : Real.sin a = Real.sin b := congrArg (fun u : Euc 2 => u 1) h
    have hcos_sub : Real.cos (a - b) = Real.cos 0 := by
      rw [Real.cos_sub, Real.cos_zero, hc, hs, ← sq, ← sq]; exact Real.cos_sq_add_sin_sq b
    rcases Real.cos_eq_cos_iff.mp hcos_sub with ⟨k, hk | hk⟩
    · exact ⟨-k, by push_cast; linarith⟩
    · exact ⟨k, by linarith⟩
  · rintro ⟨k, hk⟩
    have ha : a = b + k * (2 * Real.pi) := by linarith
    rw [ha]
    ext i; fin_cases i
    · simp [s2bUnitVec]
    · simp [s2bUnitVec]

/-- Oriented cross-product `u 0 * v 1 - u 1 * v 0` in `Euc 2`. -/
def s2bCross2 (u v : Euc 2) : ℝ := u 0 * v 1 - u 1 * v 0

lemma s2b_unitVec_of_dot_pos {u v : Euc 2} {α : ℝ} (hu : u = s2bUnitVec α)
    (hv : ‖v‖ = 1) (hdot : 0 < u 0 * v 0 + u 1 * v 1) :
    v = s2bUnitVec (α + Real.arcsin (s2bCross2 u v)) := by
  have hu0 : u 0 = Real.cos α := by rw [hu]; rfl
  have hu1 : u 1 = Real.sin α := by rw [hu]; rfl
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq v; rw [Fin.sum_univ_two, hv] at this
    simpa [Real.norm_eq_abs] using this.symm
  have hcs := Real.cos_sq_add_sin_sq α
  set d := u 0 * v 0 + u 1 * v 1
  set c := s2bCross2 u v
  have hcd_sq : d ^ 2 + c ^ 2 = 1 := by
    dsimp only [d, c, s2bCross2]; rw [hu0, hu1]; nlinarith
  have hc_abs : |c| ≤ 1 := by
    have : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg d]
    exact (sq_le_one_iff_abs_le_one c).mp this
  have hcos_arc : Real.cos (Real.arcsin c) = d := by
    have h1 : Real.cos (Real.arcsin c) = Real.sqrt (1 - c ^ 2) := Real.cos_arcsin c
    have h2 : 1 - c ^ 2 = d ^ 2 := by linarith
    rw [h1, h2, Real.sqrt_sq hdot.le]
  have hsin_arc : Real.sin (Real.arcsin c) = c := Real.sin_arcsin (abs_le.mp hc_abs).1 (abs_le.mp hc_abs).2
  ext i; fin_cases i
  · change v 0 = Real.cos (α + Real.arcsin c)
    rw [Real.cos_add, hcos_arc, hsin_arc]
    dsimp only [d, c, s2bCross2]; rw [hu0, hu1]
    have hEq : Real.cos α * (Real.cos α * v 0 + Real.sin α * v 1) -
        Real.sin α * (Real.cos α * v 1 - Real.sin α * v 0) =
        (Real.cos α ^ 2 + Real.sin α ^ 2) * v 0 := by ring
    rw [hEq, hcs, one_mul]
  · change v 1 = Real.sin (α + Real.arcsin c)
    rw [Real.sin_add, hcos_arc, hsin_arc]
    dsimp only [d, c, s2bCross2]; rw [hu0, hu1]
    have hEq : Real.sin α * (Real.cos α * v 0 + Real.sin α * v 1) +
        Real.cos α * (Real.cos α * v 1 - Real.sin α * v 0) =
        (Real.cos α ^ 2 + Real.sin α ^ 2) * v 1 := by ring
    rw [hEq, hcs, one_mul]

lemma s2b_exists_unitVec_angle {v : Euc 2} (hv : ‖v‖ = 1) :
    ∃ α : ℝ, v = s2bUnitVec α := by
  have hsq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq v; rw [Fin.sum_univ_two, hv] at this
    simpa [Real.norm_eq_abs] using this.symm
  have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans_eq hv
  set c := Real.arccos (v 0)
  have hcos : Real.cos c = v 0 := Real.cos_arccos (abs_le.mp hv0).1 (abs_le.mp hv0).2
  have hsin_sq : Real.sin c ^ 2 = v 1 ^ 2 := by
    have := Real.cos_sq_add_sin_sq c; rw [hcos] at this; linarith
  have hsin_nn : 0 ≤ Real.sin c :=
    Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  rcases le_total 0 (v 1) with h1 | h1
  · refine ⟨c, ?_⟩; ext i; fin_cases i
    · exact hcos.symm
    · change v 1 = Real.sin c; nlinarith
  · refine ⟨-c, ?_⟩; ext i; fin_cases i
    · change v 0 = Real.cos (-c); rw [Real.cos_neg]; exact hcos.symm
    · change v 1 = Real.sin (-c); rw [Real.sin_neg]; nlinarith

private lemma s2b_dot_pos_of_norm_sub_lt {u v : Euc 2} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hlt : ‖u - v‖ < 1) : 0 < u 0 * v 0 + u 1 * v 1 := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two, hu] at this
    simpa [Real.norm_eq_abs] using this.symm
  have hv2 : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq v; rw [Fin.sum_univ_two, hv] at this
    simpa [Real.norm_eq_abs] using this.symm
  have hsub2 : (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 < 1 := by
    have h1 : ‖u - v‖ ^ 2 < 1 := by nlinarith [norm_nonneg (u - v)]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using h1
  nlinarith

/-- Any continuous `f : ℝ → Euc 2` nowhere vanishing on `[a, b]` (`a ≤ b`) admits a continuous angle
lift `θ : ℝ → ℝ` on `[a, b]` such that `f t = ‖f t‖ • s2bUnitVec (θ t)`. -/
lemma s2b_exists_angle_lift {a b : ℝ} (hab : a ≤ b) {f : ℝ → Euc 2}
    (hf_cont : ContinuousOn f (Icc a b)) (hf_ne : ∀ t ∈ Icc a b, f t ≠ 0) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc a b) ∧
      ∀ t ∈ Icc a b, f t = ‖f t‖ • s2bUnitVec (θ t) := by
  let u : ℝ → Euc 2 := fun t => ‖f t‖⁻¹ • f t
  have hu_norm : ∀ t ∈ Icc a b, ‖u t‖ = 1 := fun t ht => by
    have hpos : 0 < ‖f t‖ := norm_pos_iff.mpr (hf_ne t ht)
    dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have hu_cont : ContinuousOn u (Icc a b) :=
    (hf_cont.norm.inv₀ fun t ht => norm_ne_zero_iff.mpr (hf_ne t ht)).smul hf_cont
  have hu_unif := isCompact_Icc.uniformContinuousOn_of_continuous hu_cont
  rw [Metric.uniformContinuousOn_iff] at hu_unif
  obtain ⟨δ, hδ0, hδ⟩ := hu_unif 1 zero_lt_one
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  let M : ℕ := max N 1
  have hM0 : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM0
  let step : ℝ := (b - a) / (M : ℝ)
  have hstep_nn : 0 ≤ step := div_nonneg (sub_nonneg.mpr hab) hMpos.le
  have hstep_lt : step < δ := by
    have hNle : (N : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_max_left N 1)
    have h1 : b - a < (M : ℝ) * δ := by
      have := (div_lt_iff₀ hδ0).mp hN
      nlinarith
    exact (div_lt_iff₀ hMpos).mpr (by linarith [h1])
  let pt (k : ℕ) : ℝ := a + (k : ℝ) * step
  have hpt_mono : ∀ k : ℕ, pt k ≤ pt (k + 1) := fun k => by
    dsimp only [pt]; push_cast; nlinarith
  have hpt_le_b : ∀ k : ℕ, k ≤ M → pt k ≤ b := fun k hk => by
    dsimp only [pt, step]
    have hle : (k : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hk
    have h1 : (k : ℝ) * ((b - a) / (M : ℝ)) ≤ (M : ℝ) * ((b - a) / (M : ℝ)) :=
      mul_le_mul_of_nonneg_right hle hstep_nn
    rw [mul_div_cancel₀ _ hMpos.ne'] at h1; linarith
  have hpt_M : pt M = b := by
    dsimp only [pt, step]; rw [mul_div_cancel₀ _ hMpos.ne']; ring
  -- Inductively build continuous angle lifts on `[a, pt k]` for `k ≤ M`:
  have hInd : ∀ k : ℕ, k ≤ M →
      ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc a (pt k)) ∧
        ∀ t ∈ Icc a (pt k), u t = s2bUnitVec (θ t) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : pt 0 = a := by simp [pt]
      obtain ⟨α₀, hα₀⟩ := s2b_exists_unitVec_angle (hu_norm a ⟨le_rfl, hab⟩)
      refine ⟨fun _ => α₀, continuousOn_const, fun t ht => ?_⟩
      rw [h0] at ht
      have hta : t = a := le_antisymm ht.2 ht.1
      rw [hta]; exact hα₀
    | succ k ih =>
      intro hk1
      obtain ⟨θk, hθk_cont, hθk_eq⟩ := ih (Nat.le_of_succ_le hk1)
      let t₀ := pt k
      let t₁ := pt (k + 1)
      have ht0_in : t₀ ∈ Icc a b := ⟨by dsimp only [t₀, pt]; nlinarith, hpt_le_b k (Nat.le_of_succ_le hk1)⟩
      have ht1_le : t₁ ≤ b := hpt_le_b (k + 1) hk1
      let θ_ext : ℝ → ℝ := fun t => θk t₀ + Real.arcsin (s2bCross2 (u t₀) (u t))
      have hθext_cont : ContinuousOn θ_ext (Icc t₀ t₁) := by
        have hc_sub : Icc t₀ t₁ ⊆ Icc a b := fun t ht => ⟨ht0_in.1.trans ht.1, ht.2.trans ht1_le⟩
        have hu_on := hu_cont.mono hc_sub
        have hcross : ContinuousOn (fun t => s2bCross2 (u t₀) (u t)) (Icc t₀ t₁) :=
          (continuousOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hu_on)).sub
            (continuousOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hu_on))
        exact continuousOn_const.add (Real.continuous_arcsin.comp_continuousOn hcross)
      have hθext_eq : ∀ t ∈ Icc t₀ t₁, u t = s2bUnitVec (θ_ext t) := fun t ht => by
        have ht_in : t ∈ Icc a b := ⟨ht0_in.1.trans ht.1, ht.2.trans ht1_le⟩
        have hdist : dist t₀ t < δ := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.1])]
          have hgap : t₁ - t₀ = step := by dsimp only [t₀, t₁, pt]; push_cast; ring
          linarith [ht.2, hgap, hstep_lt]
        have hu_lt : ‖u t₀ - u t‖ < 1 := by
          simpa [dist_eq_norm] using hδ t₀ ht0_in t ht_in hdist
        have hdot := s2b_dot_pos_of_norm_sub_lt (hu_norm t₀ ht0_in) (hu_norm t ht_in) hu_lt
        exact s2b_unitVec_of_dot_pos (hθk_eq t₀ ⟨ht0_in.1, le_rfl⟩) (hu_norm t ht_in) hdot
      have hθext_t0 : θ_ext t₀ = θk t₀ := by
        dsimp only [θ_ext, s2bCross2]; ring_nf; simp [Real.arcsin_zero]
      let θ_new : ℝ → ℝ := fun t => if t ≤ t₀ then θk t else θ_ext t
      have hθnew_cont : ContinuousOn θ_new (Icc a t₁) := by
        have hcov : Icc a t₁ = Icc a t₀ ∪ Icc t₀ t₁ := by
          ext t; constructor
          · intro ht; rcases le_total t t₀ with h | h
            · exact Or.inl ⟨ht.1, h⟩
            · exact Or.inr ⟨h, ht.2⟩
          · rintro (ht | ht)
            · exact ⟨ht.1, ht.2.trans (hpt_mono k)⟩
            · exact ⟨ht0_in.1.trans ht.1, ht.2⟩
        rw [hcov]
        have h1 : ContinuousOn θ_new (Icc a t₀) :=
          hθk_cont.congr fun t ht => by dsimp only [θ_new]; exact ite_eq_left ht.2
        have h2 : ContinuousOn θ_new (Icc t₀ t₁) :=
          hθext_cont.congr fun t ht => by
            dsimp only [θ_new]; split_ifs with hle
            · have heq : t = t₀ := le_antisymm hle ht.1
              rw [heq, hθext_t0]
            · rfl
        exact s2b_continuousOn_union_closed isClosed_Icc isClosed_Icc h1 h2
      refine ⟨θ_new, hθnew_cont, fun t ht => ?_⟩
      dsimp only [θ_new]; split_ifs with hle
      · exact hθk_eq t ⟨ht.1, hle⟩
      · exact hθext_eq t ⟨le_of_not_ge hle, ht.2⟩
  obtain ⟨θ, hθ_cont, hθ_eq⟩ := hInd M le_rfl
  rw [hpt_M] at hθ_cont hθ_eq
  refine ⟨θ, hθ_cont, fun t ht => ?_⟩
  rw [← hθ_eq t ht]
  have hpos : 0 < ‖f t‖ := norm_pos_iff.mpr (hf_ne t ht)
  dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- The net angle change `θ b - θ a` of any continuous angle lift on `[a, b]` is independent of the lift. -/
lemma s2b_angle_lift_diff_unique {a b : ℝ} (hab : a ≤ b) {f : ℝ → Euc 2}
    (hf_ne : ∀ t ∈ Icc a b, f t ≠ 0) {θ₁ θ₂ : ℝ → ℝ}
    (h1c : ContinuousOn θ₁ (Icc a b)) (h2c : ContinuousOn θ₂ (Icc a b))
    (h1 : ∀ t ∈ Icc a b, f t = ‖f t‖ • s2bUnitVec (θ₁ t))
    (h2 : ∀ t ∈ Icc a b, f t = ‖f t‖ • s2bUnitVec (θ₂ t)) :
    θ₁ b - θ₁ a = θ₂ b - θ₂ a := by
  let d : ℝ → ℝ := fun t => θ₁ t - θ₂ t
  have hd_cont : ContinuousOn d (Icc a b) := h1c.sub h2c
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hd_eq : ∀ t ∈ Icc a b, ∃ k : ℤ, d t = k * (2 * Real.pi) := fun t ht => by
    have hpos : 0 < ‖f t‖ := norm_pos_iff.mpr (hf_ne t ht)
    have heq : s2bUnitVec (θ₁ t) = s2bUnitVec (θ₂ t) :=
      smul_right_injective (Euc 2) hpos.ne' ((h1 t ht).symm.trans (h2 t ht))
    exact s2bUnitVec_eq_iff.mp heq
  have hconst : ∀ t ∈ Icc a b, d t = d a := by
    have hclopen_sub : {t ∈ Icc a b | d t = d a} = Icc a b := by
      -- Since `d '' Icc a b` is connected and contained in the discrete lattice `2π ℤ`, it is a singleton!
      have hconn : IsConnected (d '' Icc a b) :=
        (isConnected_Icc hab).image d hd_cont
      have hsub_sing : d '' Icc a b ⊆ {d a} := by
        intro y hy
        by_contra hne
        obtain ⟨t, ht, rfl⟩ := hy
        obtain ⟨k₁, hk₁⟩ := hd_eq a ⟨le_rfl, hab⟩
        obtain ⟨k₂, hk₂⟩ := hd_eq t ht
        have hk_ne : k₂ ≠ k₁ := fun h => hne (by rw [hk₂, hk₁, h]; rfl)
        have hmid_val : ∃ m : ℝ, (m ∈ Set.Ioo (min (d a) (d t)) (max (d a) (d t))) ∧
            ∀ k : ℤ, m ≠ k * (2 * Real.pi) := by
          refine ⟨(k₁ : ℝ) * (2 * Real.pi) + (if k₁ < k₂ then Real.pi else -Real.pi), ?_, ?_⟩
          · split_ifs with hlt
            · have hk12 : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
              rw [hk₁, hk₂, min_eq_left (by nlinarith), max_eq_right (by nlinarith)]
              exact ⟨by linarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
            · have hgt : k₂ < k₁ := lt_of_le_of_ne (not_lt.mp hlt) hk_ne
              have hk21 : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
              rw [hk₁, hk₂, min_eq_right (by nlinarith), max_eq_left (by nlinarith)]
              exact ⟨by nlinarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          · intro k hk
            split_ifs at hk with hlt
            · have h2 : (2 * (k : ℝ) - 2 * (k₁ : ℝ) - 1) * Real.pi = 0 := by linarith
              have h0 := (mul_eq_zero.mp h2).resolve_right Real.pi_ne_zero
              have h3 : (2 * k - 2 * k₁ - 1 : ℤ) = 0 := by
                exact_mod_cast (show ((2 * k - 2 * k₁ - 1 : ℤ) : ℝ) = 0 by push_cast; linarith)
              omega
            · have h2 : (2 * (k : ℝ) - 2 * (k₁ : ℝ) + 1) * Real.pi = 0 := by linarith
              have h0 := (mul_eq_zero.mp h2).resolve_right Real.pi_ne_zero
              have h3 : (2 * k - 2 * k₁ + 1 : ℤ) = 0 := by
                exact_mod_cast (show ((2 * k - 2 * k₁ + 1 : ℤ) : ℝ) = 0 by push_cast; linarith)
              omega
        obtain ⟨m, hm_in, hm_not⟩ := hmid_val
        have hm_mem : m ∈ d '' Icc a b :=
          hconn.isPreconnected.Icc_subset ⟨a, ⟨le_rfl, hab⟩, rfl⟩ ⟨t, ht, rfl⟩
            (by rcases le_total (d a) (d t) with h | h
                · rw [min_eq_left h, max_eq_right h] at hm_in; exact ⟨hm_in.1.le, hm_in.2.le⟩
                · rw [min_eq_right h, max_eq_left h] at hm_in
                  exfalso; exact hconn.isPreconnected.Icc_subset ⟨t, ht, rfl⟩ ⟨a, ⟨le_rfl, hab⟩, rfl⟩
                    ⟨hm_in.1.le, hm_in.2.le⟩ |> fun ⟨s, hs, hsm⟩ =>
                      let ⟨k, hk⟩ := hd_eq s hs; hm_not k (hsm.symm.trans hk))
        obtain ⟨s, hs, hsm⟩ := hm_mem
        obtain ⟨k, hk⟩ := hd_eq s hs
        exact hm_not k (hsm.symm.trans hk)
      ext t; constructor
      · exact fun h => h.1
      · intro ht; exact ⟨ht, hsub_sing ⟨t, ht, rfl⟩⟩
    intro t ht
    have hmem : t ∈ {t ∈ Icc a b | d t = d a} := hclopen_sub.symm ▸ ht
    exact hmem.2
  have hb := hconst b ⟨hab, le_rfl⟩
  dsimp only [d] at hb; linarith

/-- Homotopy invariance of the net angle change `θ(2π) - θ(0)` for closed loops in `Euc 2 \ {0}`. -/
lemma s2b_winding_homotopy_invariant {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
    {F : ℝ × ℝ → Euc 2}
    (hF_cont : ContinuousOn F (Icc s₀ s₁ ×ˢ Icc 0 (2 * Real.pi)))
    (hF_ne : ∀ p ∈ Icc s₀ s₁ ×ˢ Icc 0 (2 * Real.pi), F p ≠ 0)
    (hF_closed : ∀ s ∈ Icc s₀ s₁, F (s, 2 * Real.pi) = F (s, 0))
    {θ₀ θ₁ : ℝ → ℝ}
    (hθ0c : ContinuousOn θ₀ (Icc 0 (2 * Real.pi)))
    (hθ1c : ContinuousOn θ₁ (Icc 0 (2 * Real.pi)))
    (hθ0 : ∀ t ∈ Icc 0 (2 * Real.pi), F (s₀, t) = ‖F (s₀, t)‖ • s2bUnitVec (θ₀ t))
    (hθ1 : ∀ t ∈ Icc 0 (2 * Real.pi), F (s₁, t) = ‖F (s₁, t)‖ • s2bUnitVec (θ₁ t)) :
    θ₀ (2 * Real.pi) - θ₀ 0 = θ₁ (2 * Real.pi) - θ₁ 0 := by
  have h2pi0 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  let U : ℝ × ℝ → Euc 2 := fun p => ‖F p‖⁻¹ • F p
  have hU_norm : ∀ p ∈ Icc s₀ s₁ ×ˢ Icc 0 (2 * Real.pi), ‖U p‖ = 1 := fun p hp => by
    have hpos : 0 < ‖F p‖ := norm_pos_iff.mpr (hF_ne p hp)
    dsimp only [U]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have hU_cont : ContinuousOn U (Icc s₀ s₁ ×ˢ Icc 0 (2 * Real.pi)) :=
    (hF_cont.norm.inv₀ fun p hp => norm_ne_zero_iff.mpr (hF_ne p hp)).smul hF_cont
  have hU_unif := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hU_cont
  rw [Metric.uniformContinuousOn_iff] at hU_unif
  obtain ⟨δ, hδ0, hδ⟩ := hU_unif 1 zero_lt_one
  -- For any `s ∈ Icc s₀ s₁`, assign its unique net angle `W s`:
  have hLift_s (s : ℝ) (hs_in : s ∈ Icc s₀ s₁) :
      ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 (2 * Real.pi)) ∧
        ∀ t ∈ Icc 0 (2 * Real.pi), F (s, t) = ‖F (s, t)‖ • s2bUnitVec (θ t) :=
    s2b_exists_angle_lift h2pi0
      (hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hs_in, ht⟩)
      (fun t ht => hF_ne (s, t) ⟨hs_in, ht⟩)
  -- Local constancy: if `|s - s'| < δ`, then any lifts of `F(s, ·)` and `F(s', ·)` have equal net angle!
  have hLoc : ∀ s ∈ Icc s₀ s₁, ∀ s' ∈ Icc s₀ s₁, |s - s'| < δ →
      ∀ {φ φ' : ℝ → ℝ},
        ContinuousOn φ (Icc 0 (2 * Real.pi)) → ContinuousOn φ' (Icc 0 (2 * Real.pi)) →
        (∀ t ∈ Icc 0 (2 * Real.pi), F (s, t) = ‖F (s, t)‖ • s2bUnitVec (φ t)) →
        (∀ t ∈ Icc 0 (2 * Real.pi), F (s', t) = ‖F (s', t)‖ • s2bUnitVec (φ' t)) →
        φ (2 * Real.pi) - φ 0 = φ' (2 * Real.pi) - φ' 0 := by
    intro s hs_in s' hs'_in hlt φ φ' hφc hφ'c hφ hφ'
    let ψ : ℝ → ℝ := fun t => φ t + Real.arcsin (s2bCross2 (U (s, t)) (U (s', t)))
    have hψc : ContinuousOn ψ (Icc 0 (2 * Real.pi)) := by
      have hUs : ContinuousOn (fun t => U (s, t)) (Icc 0 (2 * Real.pi)) :=
        hU_cont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hs_in, ht⟩
      have hUs' : ContinuousOn (fun t => U (s', t)) (Icc 0 (2 * Real.pi)) :=
        hU_cont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hs'_in, ht⟩
      have hcr : ContinuousOn (fun t => s2bCross2 (U (s, t)) (U (s', t))) (Icc 0 (2 * Real.pi)) :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hUs).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hUs')).sub
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hUs).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hUs'))
      exact hφc.add (Real.continuous_arcsin.comp_continuousOn hcr)
    have hψ : ∀ t ∈ Icc 0 (2 * Real.pi), F (s', t) = ‖F (s', t)‖ • s2bUnitVec (ψ t) := fun t ht => by
      have hdist : dist (s, t) (s', t) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]; exact hlt
      have hUlt : ‖U (s, t) - U (s', t)‖ < 1 := by
        simpa [dist_eq_norm] using hδ (s, t) ⟨hs_in, ht⟩ (s', t) ⟨hs'_in, ht⟩ hdist
      have hdot := s2b_dot_pos_of_norm_sub_lt (hU_norm (s, t) ⟨hs_in, ht⟩) (hU_norm (s', t) ⟨hs'_in, ht⟩) hUlt
      have hUs_eq : U (s, t) = s2bUnitVec (φ t) := by
        have hpos : 0 < ‖F (s, t)‖ := norm_pos_iff.mpr (hF_ne (s, t) ⟨hs_in, ht⟩)
        have h1 := congrArg (fun v : Euc 2 => ‖F (s, t)‖⁻¹ • v) (hφ t ht)
        rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at h1
        exact h1
      have hUs'_eq := s2b_unitVec_of_dot_pos hUs_eq (hU_norm (s', t) ⟨hs'_in, ht⟩) hdot
      rw [← hUs'_eq]
      have hpos : 0 < ‖F (s', t)‖ := norm_pos_iff.mpr (hF_ne (s', t) ⟨hs'_in, ht⟩)
      dsimp only [U]; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have hEq_uniq := s2b_angle_lift_diff_unique h2pi0 (fun t ht => hF_ne (s', t) ⟨hs'_in, ht⟩) hψc hφ'c hψ hφ'
    have hU2pi : U (s, 2 * Real.pi) = U (s, 0) := by dsimp only [U]; rw [hF_closed s hs_in]
    have hU2pi' : U (s', 2 * Real.pi) = U (s', 0) := by dsimp only [U]; rw [hF_closed s' hs'_in]
    have hψ_diff : ψ (2 * Real.pi) - ψ 0 = φ (2 * Real.pi) - φ 0 := by
      dsimp only [ψ]; rw [hU2pi, hU2pi']; ring
    linarith
  -- Step along `N` equal steps from `s₀` to `s₁`:
  obtain ⟨N, hN⟩ := exists_nat_gt ((s₁ - s₀) / δ)
  let M : ℕ := max N 1
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1))
  let step : ℝ := (s₁ - s₀) / (M : ℝ)
  have hstep_nn : 0 ≤ step := div_nonneg (sub_nonneg.mpr hs) hMpos.le
  have hstep_lt : step < δ := by
    have hNle : (N : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_max_left N 1)
    exact (div_lt_iff₀ hMpos).mpr (by have := (div_lt_iff₀ hδ0).mp hN; nlinarith)
  let sk (k : ℕ) : ℝ := s₀ + (k : ℝ) * step
  have hsk_in : ∀ k : ℕ, k ≤ M → sk k ∈ Icc s₀ s₁ := fun k hk => by
    refine ⟨by dsimp only [sk]; nlinarith, ?_⟩
    dsimp only [sk, step]
    have h1 : (k : ℝ) * ((s₁ - s₀) / (M : ℝ)) ≤ (M : ℝ) * ((s₁ - s₀) / (M : ℝ)) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hstep_nn
    rw [mul_div_cancel₀ _ hMpos.ne'] at h1; linarith
  have hInd : ∀ k : ℕ, k ≤ M →
      ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Icc 0 (2 * Real.pi)) →
        (∀ t ∈ Icc 0 (2 * Real.pi), F (sk k, t) = ‖F (sk k, t)‖ • s2bUnitVec (φ t)) →
        θ₀ (2 * Real.pi) - θ₀ 0 = φ (2 * Real.pi) - φ 0 := by
    intro k
    induction k with
    | zero =>
      intro _ φ hφc hφ
      have h0 : sk 0 = s₀ := by simp [sk]
      rw [h0] at hφ
      exact s2b_angle_lift_diff_unique h2pi0 (fun t ht => hF_ne (s₀, t) ⟨⟨le_rfl, hs⟩, ht⟩) hθ0c hφc hθ0 hφ
    | succ k ih =>
      intro hk1 φ hφc hφ
      obtain ⟨φk, hφkc, hφk⟩ := hLift_s (sk k) (hsk_in k (Nat.le_of_succ_le hk1))
      have hstep_abs : |sk k - sk (k + 1)| < δ := by
        have hdiff : sk k - sk (k + 1) = -step := by dsimp only [sk]; push_cast; ring
        rw [hdiff, abs_neg, abs_of_nonneg hstep_nn]; exact hstep_lt
      exact (ih (Nat.le_of_succ_le hk1) hφkc hφk).trans
        (hLoc (sk k) (hsk_in k (Nat.le_of_succ_le hk1)) (sk (k + 1)) (hsk_in (k + 1) hk1)
          hstep_abs hφkc hφc hφk hφ)
  have hskM : sk M = s₁ := by dsimp only [sk, step]; rw [mul_div_cancel₀ _ hMpos.ne']; ring
  exact hInd M le_rfl hθ1c (by rwa [hskM])

/-- A closed loop staying strictly inside the open half-plane `⟨f t, w⟩ > 0` (`‖w‖ = 1`) has zero winding. -/
lemma s2b_winding_zero_of_halfplane {f : ℝ → Euc 2} {w : Euc 2} (hw : ‖w‖ = 1)
    (hf_cont : ContinuousOn f (Icc 0 (2 * Real.pi)))
    (hf_closed : f (2 * Real.pi) = f 0)
    (hf_pos : ∀ t ∈ Icc 0 (2 * Real.pi), 0 < w 0 * f t 0 + w 1 * f t 1)
    {θ : ℝ → ℝ} (hθc : ContinuousOn θ (Icc 0 (2 * Real.pi)))
    (hθ : ∀ t ∈ Icc 0 (2 * Real.pi), f t = ‖f t‖ • s2bUnitVec (θ t)) :
    θ (2 * Real.pi) - θ 0 = 0 := by
  have h2pi0 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hf_ne : ∀ t ∈ Icc 0 (2 * Real.pi), f t ≠ 0 := fun t ht h0 => by
    have := hf_pos t ht; rw [h0] at this; simp at this
  obtain ⟨α, hα⟩ := s2b_exists_unitVec_angle hw
  let u : ℝ → Euc 2 := fun t => ‖f t‖⁻¹ • f t
  let ψ : ℝ → ℝ := fun t => α + Real.arcsin (s2bCross2 w (u t))
  have hu_cont : ContinuousOn u (Icc 0 (2 * Real.pi)) :=
    (hf_cont.norm.inv₀ fun t ht => norm_ne_zero_iff.mpr (hf_ne t ht)).smul hf_cont
  have hψc : ContinuousOn ψ (Icc 0 (2 * Real.pi)) := by
    have hcr : ContinuousOn (fun t => s2bCross2 w (u t)) (Icc 0 (2 * Real.pi)) :=
      (continuousOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hu_cont)).sub
        (continuousOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hu_cont))
    exact continuousOn_const.add (Real.continuous_arcsin.comp_continuousOn hcr)
  have hψ : ∀ t ∈ Icc 0 (2 * Real.pi), f t = ‖f t‖ • s2bUnitVec (ψ t) := fun t ht => by
    have hpos : 0 < ‖f t‖ := norm_pos_iff.mpr (hf_ne t ht)
    have hun : ‖u t‖ = 1 := by
      dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hdot : 0 < w 0 * u t 0 + w 1 * u t 1 := by
      have h1 : w 0 * u t 0 + w 1 * u t 1 = ‖f t‖⁻¹ * (w 0 * f t 0 + w 1 * f t 1) := by
        dsimp only [u]; simp only [PiLp.smul_apply, smul_eq_mul]; ring
      rw [h1]; exact mul_pos (inv_pos.mpr hpos) (hf_pos t ht)
    have heq := s2b_unitVec_of_dot_pos hα hun hdot
    rw [← heq]; dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have huniq := s2b_angle_lift_diff_unique h2pi0 hf_ne hθc hψc hθ hψ
  have hu2pi : u (2 * Real.pi) = u 0 := by dsimp only [u]; rw [hf_closed]
  have hψ0 : ψ (2 * Real.pi) - ψ 0 = 0 := by dsimp only [ψ]; rw [hu2pi]; ring
  linarith

end WindingNumberS2B

/-! ## Section 2: Unrestricted All-`ℝ²` Meridian Winding Obstruction 16C -/

section UnrestrictedMeridianObstruction

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Obstruction 16C — Unrestricted All-`ℝ²` Winding Theorem (`s2b_obstruction16C_any_loop_hits_T1_bridge_or_slab`)**:
Drops BOTH the `γ t 0 < 0` restriction AND the `r₂ ≥ 45/64` restriction of `05E_04C1`!
For **ANY** continuous closed meridian loop `γ : [0, 2π] → Euc 2` with `‖γ t‖ ≤ 8` (`64×` wider
than `b_B m`, allowed to detour arbitrarily through `vn₀ > 0`, `+w₂`, `-w₂`, or anywhere in `‖vn‖ ≤ 8`)
that has nonzero winding around `(0, sin α) ∈ L_T1` (`θ (2π) - θ 0 ≠ 0`), there exists `t₀ ∈ [0, 2π]`
such that `extra05E_04C1_meridianLift Qv m (γ t₀)` collides with:
- the Stage-1 `.parallelTorus` torus `T_1 = (S1.t k).torusMap j '' modelPuncturedTorus4D`, OR
- full `‖w‖ ≤ 1` `b_B m`, OR
- `SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m`! -/
theorem s2b_obstruction16C_any_loop_hits_T1_bridge_or_slab
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g}
    {m : Qv.Q.S.κ} {sgnV1 : Bool} {α ρ : ℝ}
    {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32} {hA hB}
    (hk : S1.kind k j = .parallelTorus m sgnV1 α ρ hα hρ0 hρ hA hB)
    (γ : ℝ → Euc 2)
    (hγ_cont : ContinuousOn γ (Icc 0 (2 * Real.pi)))
    (hγ_closed : γ (2 * Real.pi) = γ 0)
    (hγ_bound : ∀ t ∈ Icc 0 (2 * Real.pi), ‖γ t‖ ≤ 8)
    (θ : ℝ → ℝ) (hθ_cont : ContinuousOn θ (Icc 0 (2 * Real.pi)))
    (hθ_lift : ∀ t ∈ Icc 0 (2 * Real.pi),
      γ t - WithLp.toLp 2 ![(0 : ℝ), Real.sin α] =
        ‖γ t - WithLp.toLp 2 ![(0 : ℝ), Real.sin α]‖ • s2bUnitVec (θ t))
    (hθ_nz : θ (2 * Real.pi) - θ 0 ≠ 0) :
    ∃ t₀ ∈ Icc 0 (2 * Real.pi),
      extra05E_04C1_meridianLift Qv m (γ t₀) ∈
        ((S1.t k).torusMap j '' modelPuncturedTorus4D) ∪
        Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ∪
        SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m := by
  have hKd := hKind k j; rw [hk] at hKd; obtain ⟨hα0, hα200, _, _, _⟩ := hKd
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(abs_le.mp hα).1, Real.two_le_pi], by linarith [(abs_le.mp hα).2, Real.two_le_pi]⟩
  -- Explicit continuous 3-segment barrier path `c : [0, 3] → Euc 2` from `(0, sin α)` to `(-10, 9)`:
  -- [0, 1]: `T_1` chord `(-s * cos α, sin α)`
  -- [1, 2]: `A_bridge ⊂ full b_B m` arc `(-cos ((2 - s) * α), sin ((2 - s) * α))`
  -- [2, 3]: `L_slab ⊂ exactNeckAndSlab` ray `(-1 - 9 * (s - 2), 9 * (s - 2))`
  let c : ℝ → Euc 2 := fun s =>
    if s ≤ 1 then WithLp.toLp 2 ![-s * Real.cos α, Real.sin α]
    else if s ≤ 2 then WithLp.toLp 2 ![-Real.cos ((2 - s) * α), Real.sin ((2 - s) * α)]
    else WithLp.toLp 2 ![-1 - 9 * (s - 2), 9 * (s - 2)]
  have hc_cont : ContinuousOn c (Icc 0 3) := by
    have hc01 : ContinuousOn (fun s : ℝ => (WithLp.toLp 2 ![-s * Real.cos α, Real.sin α] : Euc 2)) (Icc 0 1) :=
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i
        · exact continuous_id.neg.mul continuous_const
        · exact continuous_const)).continuousOn
    have hc12 : ContinuousOn (fun s : ℝ => (WithLp.toLp 2 ![-Real.cos ((2 - s) * α), Real.sin ((2 - s) * α)] : Euc 2)) (Icc 1 2) :=
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i
        · exact (Real.continuous_cos.comp ((continuous_const.sub continuous_id).mul continuous_const)).neg
        · exact Real.continuous_sin.comp ((continuous_const.sub continuous_id).mul continuous_const))).continuousOn
    have hc23 : ContinuousOn (fun s : ℝ => (WithLp.toLp 2 ![-1 - 9 * (s - 2), 9 * (s - 2)] : Euc 2)) (Icc 2 3) :=
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i
        · exact continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const))
        · exact continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    have h1 : ContinuousOn c (Icc 0 1) := hc01.congr fun s hs => by
      dsimp only [c]; exact ite_eq_left hs.2
    have h2 : ContinuousOn c (Icc 1 2) := hc12.congr fun s hs => by
      dsimp only [c]; split_ifs with hle1 hle2
      · have hs1 : s = 1 := le_antisymm hle1 hs.1
        rw [hs1]; ext i; fin_cases i <;> simp <;> norm_num
      · rfl
      · exact (hle2 hs.2).elim
    have h3 : ContinuousOn c (Icc 2 3) := hc23.congr fun s hs => by
      dsimp only [c]; split_ifs with hle1 hle2
      · linarith [hs.1]
      · have hs2 : s = 2 := le_antisymm hle2 hs.1
        rw [hs2]; ext i; fin_cases i <;> simp
      · rfl
    have h02 : ContinuousOn c (Icc 0 2) := by
      have hcov : Icc (0 : ℝ) 2 = Icc 0 1 ∪ Icc 1 2 := by
        ext s; constructor
        · intro h; rcases le_total s 1 with h1 | h1; exact Or.inl ⟨h.1, h1⟩; exact Or.inr ⟨h1, h.2⟩
        · rintro (h | h); exact ⟨h.1, by linarith [h.2]⟩; exact ⟨by linarith [h.1], h.2⟩
      rw [hcov]
      exact s2b_continuousOn_union_closed isClosed_Icc isClosed_Icc h1 h2
    have hcov2 : Icc (0 : ℝ) 3 = Icc 0 2 ∪ Icc 2 3 := by
      ext s; constructor
      · intro h; rcases le_total s 2 with h1 | h1; exact Or.inl ⟨h.1, h1⟩; exact Or.inr ⟨h1, h.2⟩
      · rintro (h | h); exact ⟨h.1, by linarith [h.2]⟩; exact ⟨by linarith [h.1], h.2⟩
    rw [hcov2]
    exact s2b_continuousOn_union_closed isClosed_Icc isClosed_Icc h02 h3
  have hc_mem : ∀ s ∈ Icc (0 : ℝ) 3,
      extra05E_04C1_meridianLift Qv m (c s) ∈
        ((S1.t k).torusMap j '' modelPuncturedTorus4D) ∪
        Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ∪
        SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m := fun s hs => by
    dsimp only [c]; split_ifs with h1 h2
    · left; left
      refine extra05E_04C1_meridianLift_chord_mem_stage1ParTorus Qv hLift S1 hExt hk ?_
      rw [abs_mul, abs_neg, abs_of_nonneg hs.1, abs_of_pos hcos_pos]; nlinarith
    · left; right
      have hβ : |(2 - s) * α| ≤ 1 / 8 := by
        rw [abs_of_nonneg (mul_nonneg (by linarith) hα0.le)]; nlinarith
      exact extra05E_04C1_meridianLift_unit_mem_bB Qv hLift m hβ
    · right
      exact extra05E_04C1_meridianLift_slab_mem_exactNeckAndSlab Qv m (by linarith) (by linarith [hs.2])
  -- By contradiction, if `γ` avoids `range c`, homotopy invariance equates `θ (2π) - θ 0` with `0`!
  by_contra hno
  push Not at hno
  have hF_ne : ∀ p ∈ Icc (0 : ℝ) 3 ×ˢ Icc 0 (2 * Real.pi), γ p.2 - c p.1 ≠ 0 := fun ⟨s, t⟩ ⟨hs, ht⟩ h0 => by
    have heq : γ t = c s := sub_eq_zero.mp h0
    exact hno t ht (heq ▸ hc_mem s hs)
  have hc0 : c 0 = WithLp.toLp 2 ![(0 : ℝ), Real.sin α] := by
    dsimp only [c]; rw [ite_eq_left (by norm_num)]; ext i; fin_cases i <;> simp
  have hc3 : c 3 = WithLp.toLp 2 ![-10, (9 : ℝ)] := by
    dsimp only [c]; rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]; ext i; fin_cases i <;> norm_num
  have h2pi0 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  obtain ⟨θ₃, hθ3c, hθ3⟩ := s2b_exists_angle_lift h2pi0 (f := fun t => γ t - c 3)
    (hγ_cont.sub continuousOn_const) (fun t ht => hF_ne (3, t) ⟨⟨by norm_num, le_rfl⟩, ht⟩)
  have hwind_eq := s2b_winding_homotopy_invariant (by norm_num : (0 : ℝ) ≤ 3)
    (F := fun p : ℝ × ℝ => γ p.2 - c p.1)
    ((hγ_cont.comp continuousOn_snd fun p hp => hp.2).sub (hc_cont.comp continuousOn_fst fun p hp => hp.1))
    hF_ne (fun s _ => by dsimp only; rw [hγ_closed])
    hθ_cont hθ3c (fun t ht => by rw [hc0]; exact hθ_lift t ht) hθ3
  -- At `s = 3`, `c 3 = (-10, 9)` satisfies `‖γ t‖ ≤ 8 < 10`, so `γ t - c 3` stays in `{x 0 > 0}`!
  have hwind3 : θ₃ (2 * Real.pi) - θ₃ 0 = 0 := by
    refine s2b_winding_zero_of_halfplane (f := fun t => γ t - c 3) (w := torusBaseE0) norm_torusBaseE0
      (hγ_cont.sub continuousOn_const) (by rw [hγ_closed]) (fun t ht => ?_) hθ3c hθ3
    rw [hc3]
    have hγ0 : |γ t 0| ≤ 8 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (γ t) (0 : Fin 2)).trans (hγ_bound t ht)
    simp only [torusBaseE0, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [(abs_le.mp hγ0).1]
  exact hθ_nz (hwind_eq.trans hwind3)

end UnrestrictedMeridianObstruction

/-! ## Section 3: Global 4D Compact Bridge Disk `D_tot` (`∂D_tot ⊆ T_1`, `D_tot ⊆ M_B.core ∪ full b_B m`) -/

section GlobalBridgeDisk4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Obstruction 16C — Global 4D Bridge Disk `D_tot` (`s2b_obstruction16C_diskBridge_Dtot`)**:
For **ANY** cap `M_B : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m))`
and **ANY** Stage-1 `.parallelTorus` `(k, j)` targeting label `m`, builds a global continuous 2-disk
`D_tot : ClosedD2 → M` whose ENTIRE boundary `∂D_tot` lies in `T_1 = (S1.t k).torusMap j '' modelPuncturedTorus4D`
(with ZERO puncture exception on all of `S¹_Φ`!) and whose entire image lies in `Set.range M_B.disc.core ∪ full b_B m`! -/
theorem s2b_obstruction16C_diskBridge_Dtot
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g}
    {m : Qv.Q.S.κ} {sgnV1 : Bool} {α ρ : ℝ}
    {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32} {hA hB}
    (hk : S1.kind k j = .parallelTorus m sgnV1 α ρ hα hρ0 hρ hA hB)
    (M_B : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m))) :
    ∃ D_tot : ClosedD2 → M,
      Continuous D_tot ∧
      (∀ u : ClosedD2, (h : ‖(u : Euc 2)‖ ≤ 1 / 2) →
        D_tot u = M_B.disc.core ⟨(2 : ℝ) • u.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith⟩) ∧
      (∀ u : ClosedD2, 1 / 2 ≤ ‖(u : Euc 2)‖ →
        D_tot u ∈ Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map) ∧
      (∀ u : BoundaryS1, D_tot (boundaryS1ToD2 u) ∈ (S1.t k).torusMap j '' modelPuncturedTorus4D) ∧
      Set.range D_tot ⊆ Set.range M_B.disc.core ∪
        Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map := by
  have hKd := hKind k j; rw [hk] at hKd; obtain ⟨hα0, hα200, _, _, _⟩ := hKd
  let b_B := preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)
  -- Helper constructing the outer collar attaching point for `1/2 ≤ ‖u‖ ≤ 1`:
  let attPt (u : ClosedD2) (hu : 1 / 2 ≤ ‖(u : Euc 2)‖) : attachingRegion :=
    let φ : Euc 2 := ‖(u : Euc 2)‖⁻¹ • u.1
    have hφ1 : ‖φ‖ = 1 := by
      have hpos : 0 < ‖(u : Euc 2)‖ := by linarith
      dsimp only [φ]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    let β : ℝ := 2 * (‖(u : Euc 2)‖ - 1 / 2) * α
    have hβ_abs : |8 * β| ≤ 1 := by
      have hu1 : ‖(u : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
      have hβ0 : 0 ≤ β := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hα0.le
      rw [abs_of_nonneg (by linarith)]; dsimp only [β]; nlinarith
    let w : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), -8 * β]
    have hw1 : ‖w‖ ≤ 1 := by
      have hsq : ‖w‖ ^ 2 = (-8 * β) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, Real.norm_eq_abs, sq_abs]
      have h1 : (-8 * β) ^ 2 ≤ 1 := by
        rw [neg_mul, neg_sq]; exact (sq_le_one_iff_abs_le_one (8 * β)).mpr hβ_abs
      nlinarith [norm_nonneg w]
    ⟨(⟨φ, mem_closedBall_zero_iff.mpr hφ1.le⟩, ⟨w, mem_closedBall_zero_iff.mpr hw1⟩),
     mem_sphere_zero_iff_norm.mpr hφ1⟩
  let D_tot : ClosedD2 → M := fun u =>
    if hu : ‖(u : Euc 2)‖ ≤ 1 / 2 then
      M_B.disc.core ⟨(2 : ℝ) • u.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith⟩
    else
      b_B.map (attPt u (le_of_not_ge hu))
  have hD_half (u : ClosedD2) (hu : ‖(u : Euc 2)‖ = 1 / 2) :
      b_B.map (attPt u hu.ge) =
        M_B.disc.core ⟨(2 : ℝ) • u.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith⟩ := by
    rw [← M_B.disc.agrees_boundary (attPt u hu.ge)]
    change M_B.disc.framing (attPt u hu.ge).1 = M_B.disc.framing _
    congr 1; apply Prod.ext
    · apply Subtype.ext; dsimp only [attPt]; rw [hu]; norm_num
    · apply Subtype.ext; dsimp only [attPt]; rw [hu]; ext i; fin_cases i <;> simp
  have hD_cont : Continuous D_tot := by
    let S_in : Set ClosedD2 := {u | ‖(u : Euc 2)‖ ≤ 1 / 2}
    let S_out : Set ClosedD2 := {u | 1 / 2 ≤ ‖(u : Euc 2)‖}
    have hSin_cl : IsClosed S_in := isClosed_le continuous_subtype_val.norm continuous_const
    have hSout_cl : IsClosed S_out := isClosed_le continuous_const continuous_subtype_val.norm
    have hCont_in : ContinuousOn D_tot S_in := by
      let f_in : ClosedD2 → Euc4 := fun u => euc2ProdToEuc4 ((2 : ℝ) • (u.1 : Euc 2), (0 : Euc 2))
      have hfin_cont : Continuous f_in :=
        euc2ProdToEuc4CLM.continuous.comp ((continuous_subtype_val.const_smul (2 : ℝ)).prodMk continuous_const)
      have hmap : ContinuousOn (M_B.disc.extMap ∘ f_in) S_in :=
        (M_B.disc.contMDiff_extMap.continuous.comp hfin_cont).continuousOn
      refine hmap.congr fun u hu => ?_
      have hu' : ‖(u : Euc 2)‖ ≤ 1 / 2 := hu
      dsimp only [D_tot, Function.comp_apply, f_in]; rw [dite_eq_left hu']
      exact (M_B.disc.extMap_eq _).symm
    have hCont_out : ContinuousOn D_tot S_out := by
      let g_norm : ClosedD2 → ℝ := fun u => ‖(u.1 : Euc 2)‖
      have hgn : Continuous g_norm := continuous_norm.comp continuous_subtype_val
      let f1 : ClosedD2 → Euc 2 := fun u => (g_norm u)⁻¹ • (u.1 : Euc 2)
      let f2 : ClosedD2 → Euc 2 := fun u => WithLp.toLp 2 ![(0 : ℝ), -8 * (2 * (g_norm u - 1 / 2) * α)]
      let f_out : ClosedD2 → Euc4 := fun u => euc2ProdToEuc4 (f1 u, f2 u)
      have hf1 : ContinuousOn f1 S_out :=
        (hgn.continuousOn.inv₀ fun u (hu : (1 / 2 : ℝ) ≤ g_norm u) => by linarith).smul
          continuous_subtype_val.continuousOn
      have hf2 : Continuous f2 :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
          fin_cases i
          · exact continuous_const
          · exact continuous_const.mul ((continuous_const.mul (hgn.sub continuous_const)).mul continuous_const))
      have hg_cont : ContinuousOn (M_B.disc.extMap ∘ f_out) S_out :=
        M_B.disc.contMDiff_extMap.continuous.comp_continuousOn
          (euc2ProdToEuc4CLM.continuous.comp_continuousOn (hf1.prodMk hf2.continuousOn))
      refine hg_cont.congr fun u hu => ?_
      have hu' : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖ := hu
      dsimp only [D_tot, Function.comp_apply, f_out, f1, f2, g_norm]
      split_ifs with hle
      · have heq : ‖(u : Euc 2)‖ = 1 / 2 := le_antisymm hle hu'
        rw [← hD_half u heq, ← M_B.disc.agrees_boundary (attPt u hu'), ← M_B.disc.extMap_eq]; rfl
      · rw [← M_B.disc.agrees_boundary (attPt u (le_of_not_ge hle)), ← M_B.disc.extMap_eq]; rfl
    refine continuousOn_univ.mp ?_
    have huniv : (Set.univ : Set ClosedD2) = S_in ∪ S_out := by
      ext u; simp [S_in, S_out, le_total]
    rw [huniv]
    exact s2b_continuousOn_union_closed hSin_cl hSout_cl hCont_in hCont_out
  refine ⟨D_tot, hD_cont, fun u hu => by dsimp only [D_tot]; rw [dite_eq_left hu],
    fun u hu => ?_, fun u => ?_, ?_⟩
  · dsimp only [D_tot]; split_ifs with hle
    · have heq : ‖(u : Euc 2)‖ = 1 / 2 := le_antisymm hle hu
      exact ⟨attPt u hu, hD_half u heq⟩
    · exact ⟨attPt u (le_of_not_ge hle), rfl⟩
  · -- Boundary `u : BoundaryS1` (`‖u‖ = 1`) maps into `(S1.t k).torusMap j '' modelPuncturedTorus4D`!
    have hu1 : ‖(boundaryS1ToD2 u : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hnot : ¬ ‖(boundaryS1ToD2 u : Euc 2)‖ ≤ 1 / 2 := by linarith
    dsimp only [D_tot]; rw [dite_eq_right hnot]
    let φ₀ : Euc 2 := swarmPuncDiskDiffeo2D.toEquiv.symm u.1
    have hφ₀_n : ‖φ₀‖ = 1 := by
      have h1 := norm_swarmPuncDiskDiffeo2D φ₀
      dsimp only [φ₀] at h1 ⊢
      rw [Equiv.apply_symm_apply] at h1
      exact h1.symm.trans (mem_sphere_zero_iff_norm.mp u.2)
    have hQ_gt : (7 / 16 : ℝ) ^ 2 < ‖torusAntiE0 - torusBaseE0‖ ^ 2 + ‖φ₀ - torusBaseE0‖ ^ 2 := by
      have h4 : ‖torusAntiE0 - torusBaseE0‖ ^ 2 = 4 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [torusAntiE0, torusBaseE0]; norm_num
      nlinarith [sq_nonneg ‖φ₀ - torusBaseE0‖]
    let z : Euc4 := torusThickMap torusAntiE0 φ₀ torusAntiE0
    have hz_mod : z ∈ modelPuncturedTorus4D :=
      ⟨((⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩,
         ⟨φ₀, mem_sphere_zero_iff_norm.mpr hφ₀_n⟩),
        ⟨torusAntiE0, mem_closedBall_zero_iff.mpr norm_torusAntiE0.le⟩),
       ⟨by change (1 / 16 : ℝ) ≤ _; nlinarith only [hQ_gt], trivial⟩, rfl⟩
    refine ⟨z, hz_mod, ?_⟩
    have hExt_k := hExt k j; rw [hk] at hExt_k
    obtain ⟨ε_ext, hεext0, hEq_ext⟩ := hExt_k
    have hEq_lift := (hEq_ext ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩
      ⟨φ₀, mem_sphere_zero_iff_norm.mpr hφ₀_n⟩ torusAntiE0 hQ_gt (by rw [norm_torusAntiE0]; linarith)).2
    change (S1.t k).torusMap j z = _ at hEq_lift
    rw [hEq_lift]
    change (Qv.Q.cornerChart m).chart.scaledEmbed (swarmParTorusMap sgnV1 α ρ z) =
      b_B.map (attPt (boundaryS1ToD2 u) (le_of_not_ge hnot))
    rw [hLift.basisB_map_eq m (attPt (boundaryS1ToD2 u) (le_of_not_ge hnot))]
    congr 1
    have hvf : swarmParFlipV1 sgnV1 torusAntiE0 = torusAntiE0 := by
      ext i; fin_cases i
      · exact swarmParFlipV1_apply0 sgnV1 torusAntiE0
      · change (swarmParFlipV1 sgnV1 torusAntiE0) 1 = torusAntiE0 1
        rw [swarmParFlipV1_apply1]; split_ifs <;> simp [torusAntiE0]
    have hvn : normalStripMap α ρ torusAntiE0 = rotAngle2D (-α) torusAntiE0 := by
      have hsd0 : stripDeriv 0 = 1 := by rw [stripDeriv_eq_arcsin_deriv (by simp)]; norm_num
      have hsa0 : stripAngle 0 = 0 := stripAngle_zero
      ext i; fin_cases i
      · change torusAntiE0 0 * Real.cos (α + ρ * stripAngle (torusAntiE0 1)) * stripDeriv (torusAntiE0 1) = _
        simp [torusAntiE0, rotAngle2D, hsa0, hsd0]
      · change Real.sin (α + ρ * stripAngle (torusAntiE0 1)) = _
        simp [torusAntiE0, rotAngle2D, hsa0]
    have hv0 : |torusAntiE0 0| < 2 := by simp [torusAntiE0]
    have hv1 : |torusAntiE0 1| < 2 := by simp [torusAntiE0]
    have hinv_in := torusThickInv_leftInverse_open norm_torusAntiE0 hφ₀_n hv0 hv1
    have hinv_pre := torusThickInv_leftInverse_open
      (by rw [norm_swarmPuncDiskDiffeo2D, norm_torusAntiE0])
      (by rw [norm_swarmPuncDiskDiffeo2D, hφ₀_n]) hv0 hv1
    have hanti_fix : swarmNarrowPinchMap ρ (swarmPuncDiskDiffeo2D.toEquiv torusAntiE0) = torusAntiE0 := by
      have h0 : torusAntiE0 = rotAngle2D 0 torusAntiE0 := (rotAngle2D_zero _).symm
      rw [h0, swarmPuncDiskDiffeo2D_eq_id_near_anti (by norm_num),
        swarmNarrowPinchMap_rotAntiE0 ρ (by norm_num), mul_zero, rotAngle2D_zero]
    have hstrip : swarmParStrip4D sgnV1 α ρ z = torusThickMap torusAntiE0 u.1 (rotAngle2D (-α) torusAntiE0) := by
      unfold swarmParStrip4D swarmNarrowStrip4D swarmParPreMap z
      rw [hinv_in.1, hinv_in.2.1, hinv_in.2.2.1, hvf, hinv_pre.1, hinv_pre.2.1, hinv_pre.2.2.1]
      dsimp only
      rw [thetaPinchScale_eq_rho (by simp [torusAntiE0]; norm_num),
        phiPinchScale_eq_one (by simp [torusAntiE0]), swarmNarrowPinchMap_one,
        hanti_fix, hvn]
      congr 1; dsimp only [φ₀]; exact Equiv.apply_symm_apply _ _
    unfold swarmParTorusMap
    rw [hstrip]
    congr 2
    change torusThickMap torusAntiE0 u.1 (rotAngle2D (-α) torusAntiE0) =
      torusBasisBMap (attPt (boundaryS1ToD2 u) (le_of_not_ge hnot))
    unfold torusBasisBMap; dsimp only [attPt]
    congr 1
    · congr 1
      · simp [rotAngle2D_zero]
      · rw [hu1]; simp [boundaryS1ToD2]
    · congr 1
      change -α = 1 / 8 * (-8 * (2 * (‖(boundaryS1ToD2 u : Euc 2)‖ - 1 / 2) * α))
      rw [hu1]; ring
  · rintro _ ⟨u, rfl⟩
    by_cases hu : ‖(u : Euc 2)‖ ≤ 1 / 2
    · left; dsimp only [D_tot]; rw [dite_eq_left hu]; exact ⟨_, rfl⟩
    · right; dsimp only [D_tot]; rw [dite_eq_right hu]; exact ⟨_, rfl⟩

end GlobalBridgeDisk4D

#print axioms s2b_exists_angle_lift
#print axioms s2b_winding_homotopy_invariant
#print axioms s2b_obstruction16C_any_loop_hits_T1_bridge_or_slab
#print axioms s2b_obstruction16C_diskBridge_Dtot

end Poincare4DModern.Core
