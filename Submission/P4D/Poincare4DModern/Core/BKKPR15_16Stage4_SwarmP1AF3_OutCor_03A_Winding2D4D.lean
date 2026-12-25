import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_OutCor_01_SmoothExteriorTube4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 `Sub2.5` — `OutCor_03A`: Self-Contained 2D Angle-Lift & Winding Homotopy
(`BKKPR15_16Stage4_SwarmP1AF3_OutCor_03A_Winding2D4D`)

Self-contained elementary `S¹` angle-lift and homotopy-invariant winding number in `Euc 2 \ {0}`
for `OutCor_03_CaseB4DLoopObstruction4D`, with zero dependency on uncompiled modules:
- `outCor_continuousOn_union_closed`: closed-cover pasting for `ContinuousOn`,
- `outCorUnitVec`: unit circle vector `(cos θ, sin θ)` in `Euc 2`,
- `outCor_exists_angle_lift`: continuous angle lift on compact `[a, b]`,
- `outCor_angle_lift_diff_unique`: lift-independence of net angle change `θ b - θ a`,
- `outCor_winding_homotopy_invariant`: homotopy invariance for closed loops in `Euc 2 \ {0}`,
- `outCor_winding_zero_of_halfplane`: vanishing winding inside any open half-plane `⟨f t, w⟩ > 0`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Classical

/-- Closed-cover pasting for `ContinuousOn`. -/
lemma outCor_continuousOn_union_closed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {s t : Set X} (hs : IsClosed s) (ht : IsClosed t)
    (hfs : ContinuousOn f s) (hft : ContinuousOn f t) : ContinuousOn f (s ∪ t) := fun x _ => by
  rw [continuousWithinAt_union]
  refine ⟨?_, ?_⟩
  · by_cases hxs : x ∈ s; exact hfs x hxs
    exact continuousWithinAt_of_notMem_closure (by rwa [hs.closure_eq])
  · by_cases hxt : x ∈ t; exact hft x hxt
    exact continuousWithinAt_of_notMem_closure (by rwa [ht.closure_eq])

/-- Unit vector `(cos θ, sin θ)` in `Euc 2`. -/
def outCorUnitVec (θ : ℝ) : Euc 2 := WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

lemma outCorUnitVec_norm (θ : ℝ) : ‖outCorUnitVec θ‖ = 1 := by
  have hsq : ‖outCorUnitVec θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [outCorUnitVec, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (outCorUnitVec θ)]

lemma outCorUnitVec_eq_iff {a b : ℝ} :
    outCorUnitVec a = outCorUnitVec b ↔ ∃ k : ℤ, a - b = k * (2 * Real.pi) := by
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
    rw [ha]; ext i; fin_cases i <;> simp [outCorUnitVec]

/-- Oriented 2D cross product `u 0 * v 1 - u 1 * v 0`. -/
def outCorCross2 (u v : Euc 2) : ℝ := u 0 * v 1 - u 1 * v 0

private lemma outCor_unitVec_of_dot_pos {u v : Euc 2} {α : ℝ} (hu : u = outCorUnitVec α)
    (hv : ‖v‖ = 1) (hdot : 0 < u 0 * v 0 + u 1 * v 1) :
    v = outCorUnitVec (α + Real.arcsin (outCorCross2 u v)) := by
  have hu0 : u 0 = Real.cos α := by rw [hu]; rfl
  have hu1 : u 1 = Real.sin α := by rw [hu]; rfl
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq v; rw [Fin.sum_univ_two, hv] at this
    simpa [Real.norm_eq_abs] using this.symm
  have hcs := Real.cos_sq_add_sin_sq α
  set d := u 0 * v 0 + u 1 * v 1; set c := outCorCross2 u v
  have hcd_sq : d ^ 2 + c ^ 2 = 1 := by dsimp only [d, c, outCorCross2]; rw [hu0, hu1]; nlinarith
  have hc_abs : |c| ≤ 1 := (sq_le_one_iff_abs_le_one c).mp (by nlinarith [sq_nonneg d])
  have hcos_arc : Real.cos (Real.arcsin c) = d := by
    rw [Real.cos_arcsin c, show 1 - c ^ 2 = d ^ 2 by linarith, Real.sqrt_sq hdot.le]
  have hsin_arc : Real.sin (Real.arcsin c) = c := Real.sin_arcsin (abs_le.mp hc_abs).1 (abs_le.mp hc_abs).2
  ext i; fin_cases i
  · change v 0 = Real.cos (α + Real.arcsin c)
    rw [Real.cos_add, hcos_arc, hsin_arc]; dsimp only [d, c, outCorCross2]; rw [hu0, hu1]
    have hEq : Real.cos α * (Real.cos α * v 0 + Real.sin α * v 1) -
        Real.sin α * (Real.cos α * v 1 - Real.sin α * v 0) = (Real.cos α ^ 2 + Real.sin α ^ 2) * v 0 := by ring
    rw [hEq, hcs, one_mul]
  · change v 1 = Real.sin (α + Real.arcsin c)
    rw [Real.sin_add, hcos_arc, hsin_arc]; dsimp only [d, c, outCorCross2]; rw [hu0, hu1]
    have hEq : Real.sin α * (Real.cos α * v 0 + Real.sin α * v 1) +
        Real.cos α * (Real.cos α * v 1 - Real.sin α * v 0) = (Real.cos α ^ 2 + Real.sin α ^ 2) * v 1 := by ring
    rw [hEq, hcs, one_mul]

private lemma outCor_exists_unitVec_angle {v : Euc 2} (hv : ‖v‖ = 1) :
    ∃ α : ℝ, v = outCorUnitVec α := by
  have hsq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq v; rw [Fin.sum_univ_two, hv] at this
    simpa [Real.norm_eq_abs] using this.symm
  have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans_eq hv
  set c := Real.arccos (v 0)
  have hcos : Real.cos c = v 0 := Real.cos_arccos (abs_le.mp hv0).1 (abs_le.mp hv0).2
  have hsin_sq : Real.sin c ^ 2 = v 1 ^ 2 := by have := Real.cos_sq_add_sin_sq c; rw [hcos] at this; linarith
  have hsin_nn : 0 ≤ Real.sin c := Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  rcases le_total 0 (v 1) with h1 | h1
  · refine ⟨c, ?_⟩; ext i; fin_cases i; exact hcos.symm; change v 1 = Real.sin c; nlinarith
  · refine ⟨-c, ?_⟩; ext i; fin_cases i
    · change v 0 = Real.cos (-c); rw [Real.cos_neg]; exact hcos.symm
    · change v 1 = Real.sin (-c); rw [Real.sin_neg]; nlinarith

private lemma outCor_dot_pos_of_norm_sub_lt {u v : Euc 2} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hlt : ‖u - v‖ < 1) : 0 < u 0 * v 0 + u 1 * v 1 := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two, hu] at this; simpa [Real.norm_eq_abs] using this.symm
  have hv2 : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq v; rw [Fin.sum_univ_two, hv] at this; simpa [Real.norm_eq_abs] using this.symm
  have hsub2 : (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 < 1 := by
    have h1 : ‖u - v‖ ^ 2 < 1 := by nlinarith [norm_nonneg (u - v)]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1; simpa [PiLp.sub_apply, Real.norm_eq_abs] using h1
  nlinarith

/-- Any continuous nowhere-vanishing `f : [a, b] → Euc 2` (`a ≤ b`) admits a continuous angle lift. -/
lemma outCor_exists_angle_lift {a b : ℝ} (hab : a ≤ b) {f : ℝ → Euc 2}
    (hf_cont : ContinuousOn f (Icc a b)) (hf_ne : ∀ t ∈ Icc a b, f t ≠ 0) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc a b) ∧
      ∀ t ∈ Icc a b, f t = ‖f t‖ • outCorUnitVec (θ t) := by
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
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1))
  let step : ℝ := (b - a) / (M : ℝ)
  have hstep_nn : 0 ≤ step := div_nonneg (sub_nonneg.mpr hab) hMpos.le
  have hstep_lt : step < δ := by
    have hNle : (N : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_max_left N 1)
    exact (div_lt_iff₀ hMpos).mpr (by have := (div_lt_iff₀ hδ0).mp hN; nlinarith)
  let pt (k : ℕ) : ℝ := a + (k : ℝ) * step
  have hpt_mono : ∀ k : ℕ, pt k ≤ pt (k + 1) := fun k => by dsimp only [pt]; push_cast; nlinarith
  have hpt_le_b : ∀ k : ℕ, k ≤ M → pt k ≤ b := fun k hk => by
    dsimp only [pt, step]
    have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk : (k : ℝ) ≤ M) hstep_nn
    rw [mul_div_cancel₀ _ hMpos.ne'] at h1; linarith
  have hpt_M : pt M = b := by dsimp only [pt, step]; rw [mul_div_cancel₀ _ hMpos.ne']; ring
  have hInd : ∀ k : ℕ, k ≤ M → ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc a (pt k)) ∧
      ∀ t ∈ Icc a (pt k), u t = outCorUnitVec (θ t) := by
    intro k; induction k with
    | zero =>
      intro _; have h0 : pt 0 = a := by simp [pt]
      obtain ⟨α₀, hα₀⟩ := outCor_exists_unitVec_angle (hu_norm a ⟨le_rfl, hab⟩)
      refine ⟨fun _ => α₀, continuousOn_const, fun t ht => ?_⟩
      rw [h0] at ht; rw [le_antisymm ht.2 ht.1]; exact hα₀
    | succ k ih =>
      intro hk1; obtain ⟨θk, hθk_cont, hθk_eq⟩ := ih (Nat.le_of_succ_le hk1)
      let t₀ := pt k; let t₁ := pt (k + 1)
      have ht0_in : t₀ ∈ Icc a b := ⟨by dsimp only [t₀, pt]; nlinarith, hpt_le_b k (Nat.le_of_succ_le hk1)⟩
      have ht1_le : t₁ ≤ b := hpt_le_b (k + 1) hk1
      let θ_ext : ℝ → ℝ := fun t => θk t₀ + Real.arcsin (outCorCross2 (u t₀) (u t))
      have hθext_cont : ContinuousOn θ_ext (Icc t₀ t₁) := by
        have hu_on := hu_cont.mono (by exact fun t ht => ⟨ht0_in.1.trans ht.1, ht.2.trans ht1_le⟩ : Icc t₀ t₁ ⊆ Icc a b)
        exact continuousOn_const.add (Real.continuous_arcsin.comp_continuousOn
          ((continuousOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hu_on)).sub
            (continuousOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hu_on))))
      have hθext_eq : ∀ t ∈ Icc t₀ t₁, u t = outCorUnitVec (θ_ext t) := fun t ht => by
        have ht_in : t ∈ Icc a b := ⟨ht0_in.1.trans ht.1, ht.2.trans ht1_le⟩
        have hdist : dist t₀ t < δ := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.1])]
          have hgap : t₁ - t₀ = step := by dsimp only [t₀, t₁, pt]; push_cast; ring
          linarith [ht.2, hgap, hstep_lt]
        exact outCor_unitVec_of_dot_pos (hθk_eq t₀ ⟨ht0_in.1, le_rfl⟩) (hu_norm t ht_in)
          (outCor_dot_pos_of_norm_sub_lt (hu_norm t₀ ht0_in) (hu_norm t ht_in)
            (by simpa [dist_eq_norm] using hδ t₀ ht0_in t ht_in hdist))
      have hθext_t0 : θ_ext t₀ = θk t₀ := by dsimp only [θ_ext, outCorCross2]; ring_nf; simp [Real.arcsin_zero]
      let θ_new : ℝ → ℝ := fun t => if t ≤ t₀ then θk t else θ_ext t
      have hθnew_cont : ContinuousOn θ_new (Icc a t₁) := by
        have hcov : Icc a t₁ = Icc a t₀ ∪ Icc t₀ t₁ := by
          ext t; constructor; · intro ht; rcases le_total t t₀ with h | h; exact Or.inl ⟨ht.1, h⟩; exact Or.inr ⟨h, ht.2⟩
          · rintro (ht | ht); exact ⟨ht.1, ht.2.trans (hpt_mono k)⟩; exact ⟨ht0_in.1.trans ht.1, ht.2⟩
        rw [hcov]
        refine outCor_continuousOn_union_closed isClosed_Icc isClosed_Icc
          (hθk_cont.congr fun t ht => by dsimp only [θ_new]; exact ite_eq_left ht.2)
          (hθext_cont.congr fun t ht => by dsimp only [θ_new]; split_ifs with hle; rw [le_antisymm hle ht.1, hθext_t0]; rfl)
      refine ⟨θ_new, hθnew_cont, fun t ht => ?_⟩
      dsimp only [θ_new]; split_ifs with hle; exact hθk_eq t ⟨ht.1, hle⟩; exact hθext_eq t ⟨le_of_not_ge hle, ht.2⟩
  obtain ⟨θ, hθ_cont, hθ_eq⟩ := hInd M le_rfl
  rw [hpt_M] at hθ_cont hθ_eq
  refine ⟨θ, hθ_cont, fun t ht => ?_⟩
  rw [← hθ_eq t ht]; have hpos : 0 < ‖f t‖ := norm_pos_iff.mpr (hf_ne t ht)
  dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- Net angle change `θ b - θ a` on `[a, b]` is independent of the choice of continuous angle lift. -/
lemma outCor_angle_lift_diff_unique {a b : ℝ} (hab : a ≤ b) {f : ℝ → Euc 2}
    (hf_ne : ∀ t ∈ Icc a b, f t ≠ 0) {θ₁ θ₂ : ℝ → ℝ}
    (h1c : ContinuousOn θ₁ (Icc a b)) (h2c : ContinuousOn θ₂ (Icc a b))
    (h1 : ∀ t ∈ Icc a b, f t = ‖f t‖ • outCorUnitVec (θ₁ t))
    (h2 : ∀ t ∈ Icc a b, f t = ‖f t‖ • outCorUnitVec (θ₂ t)) :
    θ₁ b - θ₁ a = θ₂ b - θ₂ a := by
  let d : ℝ → ℝ := fun t => θ₁ t - θ₂ t
  have hd_cont : ContinuousOn d (Icc a b) := h1c.sub h2c
  have hd_eq : ∀ t ∈ Icc a b, ∃ k : ℤ, d t = k * (2 * Real.pi) := fun t ht =>
    outCorUnitVec_eq_iff.mp (smul_right_injective (Euc 2) (norm_pos_iff.mpr (hf_ne t ht)).ne'
      ((h1 t ht).symm.trans (h2 t ht)))
  have hconn : IsConnected (d '' Icc a b) := (isConnected_Icc hab).image d hd_cont
  have hconst : d b = d a := by
    by_contra hne
    obtain ⟨k₁, hk₁⟩ := hd_eq a ⟨le_rfl, hab⟩; obtain ⟨k₂, hk₂⟩ := hd_eq b ⟨hab, le_rfl⟩
    have hk_ne : k₂ ≠ k₁ := fun h => hne (by rw [hk₂, hk₁, h])
    let m : ℝ := (k₁ : ℝ) * (2 * Real.pi) + (if k₁ < k₂ then Real.pi else -Real.pi)
    have hm_not : ∀ k : ℤ, m ≠ k * (2 * Real.pi) := fun k hk => by
      dsimp only [m] at hk; split_ifs at hk with hlt
      · have h0 := (mul_eq_zero.mp (show (2 * (k : ℝ) - 2 * (k₁ : ℝ) - 1) * Real.pi = 0 by linarith)).resolve_right Real.pi_ne_zero
        have : (2 * k - 2 * k₁ - 1 : ℤ) = 0 := by exact_mod_cast (show ((2 * k - 2 * k₁ - 1 : ℤ) : ℝ) = 0 by push_cast; linarith)
        omega
      · have h0 := (mul_eq_zero.mp (show (2 * (k : ℝ) - 2 * (k₁ : ℝ) + 1) * Real.pi = 0 by linarith)).resolve_right Real.pi_ne_zero
        have : (2 * k - 2 * k₁ + 1 : ℤ) = 0 := by exact_mod_cast (show ((2 * k - 2 * k₁ + 1 : ℤ) : ℝ) = 0 by push_cast; linarith)
        omega
    have hm_mem : m ∈ d '' Icc a b := by
      by_cases hlt : k₁ < k₂
      · have hk12 : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
        exact hconn.isPreconnected.Icc_subset ⟨a, ⟨le_rfl, hab⟩, rfl⟩ ⟨b, ⟨hab, le_rfl⟩, rfl⟩
          ⟨by dsimp only [m]; rw [ite_eq_left hlt, hk₁]; linarith [Real.pi_pos],
           by dsimp only [m]; rw [ite_eq_left hlt, hk₂]; nlinarith [Real.pi_pos]⟩
      · have hk21 : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr (lt_of_le_of_ne (not_lt.mp hlt) hk_ne)
        exact hconn.isPreconnected.Icc_subset ⟨b, ⟨hab, le_rfl⟩, rfl⟩ ⟨a, ⟨le_rfl, hab⟩, rfl⟩
          ⟨by dsimp only [m]; rw [ite_eq_right hlt, hk₂]; nlinarith [Real.pi_pos],
           by dsimp only [m]; rw [ite_eq_right hlt, hk₁]; linarith [Real.pi_pos]⟩
    obtain ⟨s, hs, hsm⟩ := hm_mem; obtain ⟨k, hk⟩ := hd_eq s hs
    exact hm_not k (hsm.symm.trans hk)
  dsimp only [d] at hconst; linarith

/-- Homotopy invariance of the net angle change `θ(2π) - θ(0)` for closed loops in `Euc 2 \ {0}`. -/
lemma outCor_winding_homotopy_invariant {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) {F : ℝ × ℝ → Euc 2}
    (hF_cont : ContinuousOn F (Icc s₀ s₁ ×ˢ Icc 0 (2 * Real.pi)))
    (hF_ne : ∀ p ∈ Icc s₀ s₁ ×ˢ Icc 0 (2 * Real.pi), F p ≠ 0)
    (hF_closed : ∀ s ∈ Icc s₀ s₁, F (s, 2 * Real.pi) = F (s, 0))
    {θ₀ θ₁ : ℝ → ℝ} (hθ0c : ContinuousOn θ₀ (Icc 0 (2 * Real.pi)))
    (hθ1c : ContinuousOn θ₁ (Icc 0 (2 * Real.pi)))
    (hθ0 : ∀ t ∈ Icc 0 (2 * Real.pi), F (s₀, t) = ‖F (s₀, t)‖ • outCorUnitVec (θ₀ t))
    (hθ1 : ∀ t ∈ Icc 0 (2 * Real.pi), F (s₁, t) = ‖F (s₁, t)‖ • outCorUnitVec (θ₁ t)) :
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
  have hLift_s (s : ℝ) (hs_in : s ∈ Icc s₀ s₁) :
      ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 (2 * Real.pi)) ∧
        ∀ t ∈ Icc 0 (2 * Real.pi), F (s, t) = ‖F (s, t)‖ • outCorUnitVec (θ t) :=
    outCor_exists_angle_lift h2pi0
      (hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hs_in, ht⟩)
      (fun t ht => hF_ne (s, t) ⟨hs_in, ht⟩)
  have hLoc : ∀ s ∈ Icc s₀ s₁, ∀ s' ∈ Icc s₀ s₁, |s - s'| < δ →
      ∀ {φ φ' : ℝ → ℝ}, ContinuousOn φ (Icc 0 (2 * Real.pi)) → ContinuousOn φ' (Icc 0 (2 * Real.pi)) →
        (∀ t ∈ Icc 0 (2 * Real.pi), F (s, t) = ‖F (s, t)‖ • outCorUnitVec (φ t)) →
        (∀ t ∈ Icc 0 (2 * Real.pi), F (s', t) = ‖F (s', t)‖ • outCorUnitVec (φ' t)) →
        φ (2 * Real.pi) - φ 0 = φ' (2 * Real.pi) - φ' 0 := by
    intro s hs_in s' hs'_in hlt φ φ' hφc hφ'c hφ hφ'
    let ψ : ℝ → ℝ := fun t => φ t + Real.arcsin (outCorCross2 (U (s, t)) (U (s', t)))
    have hψc : ContinuousOn ψ (Icc 0 (2 * Real.pi)) := by
      have hUs : ContinuousOn (fun t => U (s, t)) (Icc 0 (2 * Real.pi)) :=
        hU_cont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hs_in, ht⟩
      have hUs' : ContinuousOn (fun t => U (s', t)) (Icc 0 (2 * Real.pi)) :=
        hU_cont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hs'_in, ht⟩
      exact hφc.add (Real.continuous_arcsin.comp_continuousOn
        ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hUs).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hUs')).sub
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hUs).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hUs'))))
    have hψ : ∀ t ∈ Icc 0 (2 * Real.pi), F (s', t) = ‖F (s', t)‖ • outCorUnitVec (ψ t) := fun t ht => by
      have hdist : dist (s, t) (s', t) < δ := by rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]; exact hlt
      have hdot := outCor_dot_pos_of_norm_sub_lt (hU_norm (s, t) ⟨hs_in, ht⟩) (hU_norm (s', t) ⟨hs'_in, ht⟩)
        (by simpa [dist_eq_norm] using hδ (s, t) ⟨hs_in, ht⟩ (s', t) ⟨hs'_in, ht⟩ hdist)
      have hUs_eq : U (s, t) = outCorUnitVec (φ t) := by
        have hpos : 0 < ‖F (s, t)‖ := norm_pos_iff.mpr (hF_ne (s, t) ⟨hs_in, ht⟩)
        have h1 := congrArg (fun v : Euc 2 => ‖F (s, t)‖⁻¹ • v) (hφ t ht)
        rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at h1; exact h1
      rw [← outCor_unitVec_of_dot_pos hUs_eq (hU_norm (s', t) ⟨hs'_in, ht⟩) hdot]
      have hpos : 0 < ‖F (s', t)‖ := norm_pos_iff.mpr (hF_ne (s', t) ⟨hs'_in, ht⟩)
      dsimp only [U]; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have hEq_uniq := outCor_angle_lift_diff_unique h2pi0 (fun t ht => hF_ne (s', t) ⟨hs'_in, ht⟩) hψc hφ'c hψ hφ'
    have hψ_diff : ψ (2 * Real.pi) - ψ 0 = φ (2 * Real.pi) - φ 0 := by
      dsimp only [ψ, U]; rw [hF_closed s hs_in, hF_closed s' hs'_in]; ring
    linarith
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
    have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk : (k : ℝ) ≤ M) hstep_nn
    rw [mul_div_cancel₀ _ hMpos.ne'] at h1; linarith
  have hInd : ∀ k : ℕ, k ≤ M → ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Icc 0 (2 * Real.pi)) →
      (∀ t ∈ Icc 0 (2 * Real.pi), F (sk k, t) = ‖F (sk k, t)‖ • outCorUnitVec (φ t)) →
      θ₀ (2 * Real.pi) - θ₀ 0 = φ (2 * Real.pi) - φ 0 := by
    intro k; induction k with
    | zero =>
      intro _ φ hφc hφ; rw [show sk 0 = s₀ by simp [sk]] at hφ
      exact outCor_angle_lift_diff_unique h2pi0 (fun t ht => hF_ne (s₀, t) ⟨⟨le_rfl, hs⟩, ht⟩) hθ0c hφc hθ0 hφ
    | succ k ih =>
      intro hk1 φ hφc hφ; obtain ⟨φk, hφkc, hφk⟩ := hLift_s (sk k) (hsk_in k (Nat.le_of_succ_le hk1))
      have hstep_abs : |sk k - sk (k + 1)| < δ := by
        rw [show sk k - sk (k + 1) = -step by dsimp only [sk]; push_cast; ring, abs_neg, abs_of_nonneg hstep_nn]; exact hstep_lt
      exact (ih (Nat.le_of_succ_le hk1) hφkc hφk).trans
        (hLoc (sk k) (hsk_in k (Nat.le_of_succ_le hk1)) (sk (k + 1)) (hsk_in (k + 1) hk1) hstep_abs hφkc hφc hφk hφ)
  exact hInd M le_rfl hθ1c (by rwa [show sk M = s₁ by dsimp only [sk, step]; rw [mul_div_cancel₀ _ hMpos.ne']; ring])

/-- Any closed loop staying strictly inside an open half-plane `⟨f t, w⟩ > 0` (`‖w‖ = 1`) has zero winding. -/
lemma outCor_winding_zero_of_halfplane {f : ℝ → Euc 2} {w : Euc 2} (hw : ‖w‖ = 1)
    (hf_cont : ContinuousOn f (Icc 0 (2 * Real.pi))) (hf_closed : f (2 * Real.pi) = f 0)
    (hf_pos : ∀ t ∈ Icc 0 (2 * Real.pi), 0 < w 0 * f t 0 + w 1 * f t 1)
    {θ : ℝ → ℝ} (hθc : ContinuousOn θ (Icc 0 (2 * Real.pi)))
    (hθ : ∀ t ∈ Icc 0 (2 * Real.pi), f t = ‖f t‖ • outCorUnitVec (θ t)) :
    θ (2 * Real.pi) - θ 0 = 0 := by
  have h2pi0 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hf_ne : ∀ t ∈ Icc 0 (2 * Real.pi), f t ≠ 0 := fun t ht h0 => by have := hf_pos t ht; rw [h0] at this; simp at this
  obtain ⟨α, hα⟩ := outCor_exists_unitVec_angle hw
  let u : ℝ → Euc 2 := fun t => ‖f t‖⁻¹ • f t
  let ψ : ℝ → ℝ := fun t => α + Real.arcsin (outCorCross2 w (u t))
  have hu_cont : ContinuousOn u (Icc 0 (2 * Real.pi)) :=
    (hf_cont.norm.inv₀ fun t ht => norm_ne_zero_iff.mpr (hf_ne t ht)).smul hf_cont
  have hψc : ContinuousOn ψ (Icc 0 (2 * Real.pi)) :=
    continuousOn_const.add (Real.continuous_arcsin.comp_continuousOn
      ((continuousOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hu_cont)).sub
        (continuousOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hu_cont))))
  have hψ : ∀ t ∈ Icc 0 (2 * Real.pi), f t = ‖f t‖ • outCorUnitVec (ψ t) := fun t ht => by
    have hpos : 0 < ‖f t‖ := norm_pos_iff.mpr (hf_ne t ht)
    have hun : ‖u t‖ = 1 := by dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hdot : 0 < w 0 * u t 0 + w 1 * u t 1 := by
      rw [show w 0 * u t 0 + w 1 * u t 1 = ‖f t‖⁻¹ * (w 0 * f t 0 + w 1 * f t 1) by
        dsimp only [u]; simp only [PiLp.smul_apply, smul_eq_mul]; ring]
      exact mul_pos (inv_pos.mpr hpos) (hf_pos t ht)
    rw [← outCor_unitVec_of_dot_pos hα hun hdot]; dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have huniq := outCor_angle_lift_diff_unique h2pi0 hf_ne hθc hψc hθ hψ
  have hψ0 : ψ (2 * Real.pi) - ψ 0 = 0 := by dsimp only [ψ, u]; rw [hf_closed]; ring
  linarith

#print axioms outCor_continuousOn_union_closed
#print axioms outCorUnitVec_norm
#print axioms outCorUnitVec_eq_iff
#print axioms outCor_exists_angle_lift
#print axioms outCor_angle_lift_diff_unique
#print axioms outCor_winding_homotopy_invariant
#print axioms outCor_winding_zero_of_halfplane

end Poincare4DModern.Core
