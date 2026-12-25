import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.SimplyConnectedOrientationAndL0Control5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 2B Step 1B — End-Path Controlled Proper Control Map (`Pure23ClosurePart0`)

Provides:
1. `exists_euc4_annulus_path`: explicit continuous path in `Euc4` between any two points of a closed
   annulus `{x : Euc4 | R_lo ≤ ‖x‖ ∧ ‖x‖ ≤ R_hi}`.
2. `ProperControlMapWitness.weakenRadius'`: monotonicity in the control radius `δ ≤ δ_in`.
3. `exists_proper_control_map_cappedCylinder_with_L0_and_endPaths`: upgrades
   `exists_proper_control_map_cappedCylinder_with_L0` to simultaneously expose controlled end-path
   connectivity on BOTH `M₀ = P` (via `D.r₀`, `D.R₀`, `L₀`) and `M₁ = U ≃ₜ Euc4` (via the radial
   exhaustion shells `R n` already constructed inside `exists_proper_control_map_with_extra_homotopy`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContinuousMap

/-! ## Part 1 — Monotonicity of `ProperControlMapWitness` and `Euc4` Annular Paths -/

/-- Monotonicity of `ProperControlMapWitness` under `∀ t, δ t ≤ δ_in t`. -/
def ProperControlMapWitness.weakenRadius' {W : Type*} [TopologicalSpace W]
    {S : SingleEndProperHCobordism W} {δ δ_in : ControlRadius}
    (hδ : ∀ t : HalfLine, δ t ≤ δ_in t)
    (Wctrl : ProperControlMapWitness S δ) :
    ProperControlMapWitness S δ_in where
  r := Wctrl.r
  continuous_r := Wctrl.continuous_r
  proper_r := Wctrl.proper_r
  track_H₀ := fun x s₁ s₂ => lt_of_lt_of_le (Wctrl.track_H₀ x s₁ s₂) (hδ _)
  track_H₁ := fun x s₁ s₂ => lt_of_lt_of_le (Wctrl.track_H₁ x s₁ s₂) (hδ _)
  loop_fill := fun γ => by
    obtain ⟨F, hbdry, hnear⟩ := Wctrl.loop_fill γ
    exact ⟨F, hbdry, fun x => by
      obtain ⟨z, hz⟩ := hnear x
      exact ⟨z, lt_of_lt_of_le hz (hδ _)⟩⟩

/-- Explicit orthogonal partner in `Euc4`: satisfies `‖orthEuc4 y‖ = ‖y‖` and `⟪y, orthEuc4 y⟫ = 0`. -/
private def orthEuc4 (y : Euc4) : Euc4 :=
  WithLp.toLp 2 ![-(y 1), y 0, -(y 3), y 2]

private lemma norm_orthEuc4 (y : Euc4) : ‖orthEuc4 y‖ = ‖y‖ := by
  have hsq : ‖orthEuc4 y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [orthEuc4, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
    ring
  nlinarith [norm_nonneg (orthEuc4 y), norm_nonneg y]

private lemma norm_sq_convex_orthEuc4 (y : Euc4) (t : ℝ) :
    ‖(1 - t) • y + t • orthEuc4 y‖ ^ 2 = ((1 - t) ^ 2 + t ^ 2) * ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [orthEuc4, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
  ring

private lemma sphere_chord_path_euc4 {R : ℝ} (hR : 0 < R) {y₁ y₂ : Euc4}
    (h1 : ‖y₁‖ = R) (h2 : ‖y₂‖ = R) (hsum : y₁ + y₂ ≠ 0) :
    ∃ α : Path y₁ y₂, ∀ s : unitInterval, ‖α s‖ = R := by
  let chord : unitInterval → Euc4 := fun s => (1 - (s : ℝ)) • y₁ + (s : ℝ) • y₂
  have hchord_cont : Continuous chord :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  have hchord_ne : ∀ s : unitInterval, chord s ≠ 0 := by
    intro s h0
    have hnorm : ‖(1 - (s : ℝ)) • y₁‖ = ‖-((s : ℝ) • y₂)‖ := by
      have : (1 - (s : ℝ)) • y₁ = -((s : ℝ) • y₂) := eq_neg_of_add_eq_zero_left h0
      rw [this]
    rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr s.2.2), abs_of_nonneg s.2.1, h1, h2] at hnorm
    have hs_eq : (s : ℝ) = 1 / 2 := by nlinarith
    have hhalf : (1 / 2 : ℝ) • (y₁ + y₂) = 0 := by
      rw [smul_add]
      have : chord s = (1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂ := by
        dsimp only [chord]; rw [hs_eq]; norm_num
      rw [← this, h0]
    exact hsum ((smul_eq_zero.mp hhalf).resolve_left (by norm_num))
  let f : unitInterval → Euc4 := fun s => (R * ‖chord s‖⁻¹) • chord s
  have hf_cont : Continuous f :=
    (continuous_const.mul (hchord_cont.norm.inv₀ fun s => norm_ne_zero_iff.mpr (hchord_ne s))).smul hchord_cont
  refine ⟨{
    toFun := f
    continuous_toFun := hf_cont
    source' := by
      dsimp only [f, chord]; simp [h1, mul_inv_cancel₀ hR.ne']
    target' := by
      dsimp only [f, chord]; simp [h2, mul_inv_cancel₀ hR.ne'] }, fun s => ?_⟩
  change ‖(R * ‖chord s‖⁻¹) • chord s‖ = R
  have hpos : 0 < ‖chord s‖ := norm_pos_iff.mpr (hchord_ne s)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hR (inv_pos.mpr hpos)), mul_assoc,
    inv_mul_cancel₀ hpos.ne', mul_one]

/-- Every closed annulus `{x : Euc4 | R_lo ≤ ‖x‖ ∧ ‖x‖ ≤ R_hi}` (`0 ≤ R_lo ≤ R_hi`) is path-connected. -/
theorem exists_euc4_annulus_path {R_lo R_hi : ℝ} (hlo : 0 ≤ R_lo)
    {x₁ x₂ : Euc4} (hx₁ : R_lo ≤ ‖x₁‖ ∧ ‖x₁‖ ≤ R_hi) (hx₂ : R_lo ≤ ‖x₂‖ ∧ ‖x₂‖ ≤ R_hi) :
    ∃ α : Path x₁ x₂, ∀ s : unitInterval, R_lo ≤ ‖α s‖ ∧ ‖α s‖ ≤ R_hi := by
  by_cases h0 : R_lo = 0
  · subst h0
    refine ⟨{
      toFun := fun s => (1 - (s : ℝ)) • x₁ + (s : ℝ) • x₂
      continuous_toFun := ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
      source' := by simp
      target' := by simp }, fun s => ⟨norm_nonneg _, ?_⟩⟩
    calc ‖(1 - (s : ℝ)) • x₁ + (s : ℝ) • x₂‖
        ≤ ‖(1 - (s : ℝ)) • x₁‖ + ‖(s : ℝ) • x₂‖ := norm_add_le _ _
      _ = (1 - (s : ℝ)) * ‖x₁‖ + (s : ℝ) * ‖x₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr s.2.2), abs_of_nonneg s.2.1]
      _ ≤ (1 - (s : ℝ)) * R_hi + (s : ℝ) * R_hi := by
          gcongr
          · exact sub_nonneg.mpr s.2.2
          · exact hx₁.2
          · exact s.2.1
          · exact hx₂.2
      _ = R_hi := by ring
  · have hR_pos : 0 < R_lo := lt_of_le_of_ne hlo (Ne.symm h0)
    have hx₁_pos : 0 < ‖x₁‖ := lt_of_lt_of_le hR_pos hx₁.1
    have hx₂_pos : 0 < ‖x₂‖ := lt_of_lt_of_le hR_pos hx₂.1
    let y₁ : Euc4 := (R_lo / ‖x₁‖) • x₁
    let y₂ : Euc4 := (R_lo / ‖x₂‖) • x₂
    have hy₁ : ‖y₁‖ = R_lo := by
      dsimp only [y₁]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR_pos hx₁_pos), div_mul_cancel₀ _ hx₁_pos.ne']
    have hy₂ : ‖y₂‖ = R_lo := by
      dsimp only [y₂]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR_pos hx₂_pos), div_mul_cancel₀ _ hx₂_pos.ne']
    let rad₁ : Path x₁ y₁ := {
      toFun := fun s => ((1 - (s : ℝ)) + (s : ℝ) * (R_lo / ‖x₁‖)) • x₁
      continuous_toFun :=
        ((continuous_const.sub continuous_subtype_val).add
          (continuous_subtype_val.mul continuous_const)).smul continuous_const
      source' := by simp
      target' := by simp [y₁] }
    let rad₂ : Path y₂ x₂ := {
      toFun := fun s => ((1 - (s : ℝ)) * (R_lo / ‖x₂‖) + (s : ℝ)) • x₂
      continuous_toFun :=
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          continuous_subtype_val).smul continuous_const
      source' := by simp [y₂]
      target' := by simp }
    have hrad₁ : ∀ s : unitInterval, R_lo ≤ ‖rad₁ s‖ ∧ ‖rad₁ s‖ ≤ R_hi := fun s => by
      change R_lo ≤ ‖((1 - (s : ℝ)) + (s : ℝ) * (R_lo / ‖x₁‖)) • x₁‖ ∧
        ‖((1 - (s : ℝ)) + (s : ℝ) * (R_lo / ‖x₁‖)) • x₁‖ ≤ R_hi
      have hcoef : 0 ≤ (1 - (s : ℝ)) + (s : ℝ) * (R_lo / ‖x₁‖) :=
        add_nonneg (sub_nonneg.mpr s.2.2) (mul_nonneg s.2.1 (div_nonneg hR_pos.le hx₁_pos.le))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoef, add_mul, mul_assoc,
        div_mul_cancel₀ _ hx₁_pos.ne']
      exact ⟨by nlinarith [s.2.1, s.2.2, hx₁.1], by nlinarith [s.2.1, s.2.2, hx₁.1, hx₁.2]⟩
    have hrad₂ : ∀ s : unitInterval, R_lo ≤ ‖rad₂ s‖ ∧ ‖rad₂ s‖ ≤ R_hi := fun s => by
      change R_lo ≤ ‖((1 - (s : ℝ)) * (R_lo / ‖x₂‖) + (s : ℝ)) • x₂‖ ∧
        ‖((1 - (s : ℝ)) * (R_lo / ‖x₂‖) + (s : ℝ)) • x₂‖ ≤ R_hi
      have hcoef : 0 ≤ (1 - (s : ℝ)) * (R_lo / ‖x₂‖) + (s : ℝ) :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr s.2.2) (div_nonneg hR_pos.le hx₂_pos.le)) s.2.1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoef, add_mul, mul_assoc,
        div_mul_cancel₀ _ hx₂_pos.ne']
      exact ⟨by nlinarith [s.2.1, s.2.2, hx₂.1], by nlinarith [s.2.1, s.2.2, hx₂.1, hx₂.2]⟩
    have hsphere : ∃ β : Path y₁ y₂, ∀ s : unitInterval, ‖β s‖ = R_lo := by
      by_cases hsum : y₁ + y₂ = 0
      · let v : Euc4 := orthEuc4 y₁
        have hv : ‖v‖ = R_lo := by rw [norm_orthEuc4, hy₁]
        have hsum1 : y₁ + v ≠ 0 := by
          intro h0
          have hsq := norm_sq_convex_orthEuc4 y₁ (1 / 2)
          have hzero : (1 - (1 / 2 : ℝ)) • y₁ + (1 / 2 : ℝ) • v = 0 := by
            have : (1 - (1 / 2 : ℝ)) • y₁ + (1 / 2 : ℝ) • v = (1 / 2 : ℝ) • (y₁ + v) := by
              rw [smul_add]; norm_num
            rw [this, h0, smul_zero]
          rw [hzero, norm_zero, zero_pow two_ne_zero, hy₁] at hsq
          nlinarith
        have hsum2 : v + y₂ ≠ 0 := by
          intro h0
          have hy2_eq : y₂ = -y₁ := eq_neg_of_add_eq_zero_right hsum
          have hv_eq : v = y₁ := by
            have : v + (-y₁) = 0 := by rwa [← hy2_eq]
            exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using this)
          have hsq := norm_sq_convex_orthEuc4 y₁ (1 / 2)
          have h1 : (1 - (1 / 2 : ℝ)) • y₁ + (1 / 2 : ℝ) • v = y₁ := by
            rw [hv_eq, ← add_smul]; norm_num
          rw [h1, hy₁] at hsq
          nlinarith
        obtain ⟨β₁, hβ₁⟩ := sphere_chord_path_euc4 hR_pos hy₁ hv hsum1
        obtain ⟨β₂, hβ₂⟩ := sphere_chord_path_euc4 hR_pos hv hy₂ hsum2
        refine ⟨β₁.trans β₂, fun s => ?_⟩
        rw [Path.trans_apply]; split_ifs
        · exact hβ₁ _
        · exact hβ₂ _
      · exact sphere_chord_path_euc4 hR_pos hy₁ hy₂ hsum
    obtain ⟨β, hβ⟩ := hsphere
    refine ⟨(rad₁.trans β).trans rad₂, fun s => ?_⟩
    rw [Path.trans_apply]; split_ifs
    · rw [Path.trans_apply]; split_ifs
      · exact hrad₁ _
      · rw [hβ _]; exact ⟨le_rfl, le_trans hx₁.1 hx₁.2⟩
    · exact hrad₂ _

/-! ## Part 2 — Proper Control Map with `L₀` Tracking AND Top-End Radial Shells -/

/-- Upgrades `exists_proper_control_map_with_extra_homotopy` to also return controlled path
connectivity on the top end `P.M₁` (using `P.endHomeo : P.M₁ ≃ₜ Euc4` and `exists_euc4_annulus_path`),
with `δ ≤ 1 / 8` giving uniform slack `1 / 2` on `P.M₁`. -/
theorem exists_proper_control_map_with_extra_homotopy_and_topPaths
    {W B : Type*} [TopologicalSpace W] [T2Space W] [LocallyCompactSpace W]
    [SigmaCompactSpace W] [NormalSpace W]
    [TopologicalSpace B]
    (P : SingleEndProperHCobordism W)
    (ι : C(B, W)) (hι : Topology.IsClosedEmbedding ι)
    (G : C(B × unitInterval, W)) (hG_proper : ∀ K : Set W, IsCompact K → IsCompact (G ⁻¹' K))
    (δ : ControlRadius) (hδ_le : ∀ t : HalfLine, δ t ≤ 1 / 8) :
    ∃ r : W → HalfLine,
      Continuous r ∧
      Filter.Tendsto r (Filter.cocompact W) (Filter.cocompact HalfLine) ∧
      (∀ (x : W) (s₁ s₂ : unitInterval),
        dist (r (P.H₀ (x, s₁))) (r (P.H₀ (x, s₂))) < δ (r (P.H₀ (x, s₁)))) ∧
      (∀ (x : W) (s₁ s₂ : unitInterval),
        dist (r (P.H₁ (x, s₁))) (r (P.H₁ (x, s₂))) < δ (r (P.H₁ (x, s₁)))) ∧
      (∀ (b : B) (s₁ s₂ : unitInterval),
        dist (r (G (b, s₁))) (r (G (b, s₂))) < δ (r (G (b, s₁)))) ∧
      (∀ γ : C(BoundaryS1, W),
        ∃ F : C(ClosedD2, W),
          (∀ z : BoundaryS1, F (boundaryS1ToD2 z) = γ z) ∧
          ∀ x : ClosedD2, ∃ z : BoundaryS1, dist (r (F x)) (r (γ z)) < δ (r (F x))) ∧
      (∀ (u₁ u₂ : P.M₁) (a b : ℝ),
        a ≤ (r u₁.1).1 → (r u₁.1).1 ≤ b →
        a ≤ (r u₂.1).1 → (r u₂.1).1 ≤ b →
        ∃ α : Path u₁ u₂, ∀ s : unitInterval,
          a - 1 / 2 ≤ (r (α s).1).1 ∧ (r (α s).1).1 ≤ b + 1 / 2) := by
  classical
  obtain ⟨t, ht0, ht_strict, ht_tendsto, ht_gap⟩ := exists_control_grid δ 4 (by norm_num)
  have ht_nonneg : ∀ n, 0 ≤ t n := fun n => by rw [← ht0]; exact ht_strict.monotone (Nat.zero_le n)
  let E : CompactExhaustion W := CompactExhaustion.choice W
  have hcover_E : ∀ S : Set W, IsCompact S → ∃ m : ℕ, S ⊆ interior (E m) := by
    intro S hS
    have hcov : S ⊆ ⋃ m, interior (E m) := by
      intro x _
      obtain ⟨m, hm⟩ := mem_iUnion.mp (by rw [E.iUnion_eq]; trivial : x ∈ ⋃ m, E m)
      exact mem_iUnion.mpr ⟨m + 1, E.subset_interior_succ m hm⟩
    obtain ⟨F, hF⟩ := hS.elim_finite_subcover _ (fun _ => isOpen_interior) hcov
    let m₀ : ℕ := F.sup id
    refine ⟨m₀, fun x hx => ?_⟩
    rcases mem_iUnion₂.mp (hF hx) with ⟨m, hmF, hxm⟩
    exact interior_mono (E.subset (Finset.le_sup (f := id) hmF)) hxm
  have hM1_emb : ∀ R : ℝ, IsCompact ((Subtype.val : P.M₁ → W) '' (P.endHomeo ⁻¹' Metric.closedBall 0 R)) := by
    intro R
    have hpre : P.endHomeo ⁻¹' Metric.closedBall 0 R = P.endHomeo.symm '' Metric.closedBall 0 R := by
      ext u; constructor
      · intro hu; exact ⟨P.endHomeo u, hu, P.endHomeo.symm_apply_apply u⟩
      · rintro ⟨x, hx, rfl⟩; simpa using hx
    rw [hpre]
    exact ((isCompact_closedBall (0 : Euc4) R).image P.endHomeo.symm.continuous).image continuous_subtype_val
  have hM1_rad : ∀ K : Set W, IsCompact K → ∀ R : ℝ, ∃ R' : ℝ, R + 1 ≤ R' ∧
      ∀ u : P.M₁, u.1 ∈ K → ‖P.endHomeo u‖ < R' := by
    intro K hK R
    have hK1 : IsCompact ((Subtype.val : P.M₁ → W) ⁻¹' K) :=
      P.isClosed_M₁.isClosedEmbedding_subtypeVal.isCompact_preimage hK
    have himg : IsCompact (P.endHomeo '' ((Subtype.val : P.M₁ → W) ⁻¹' K)) :=
      hK1.image P.endHomeo.continuous
    obtain ⟨C, hC⟩ := himg.isBounded.subset_closedBall (0 : Euc4)
    refine ⟨max (R + 1) (C + 1), le_max_left _ _, fun u hu => ?_⟩
    have hle : ‖P.endHomeo u‖ ≤ C := mem_closedBall_zero_iff.mp (hC ⟨u, hu, rfl⟩)
    exact lt_of_le_of_lt hle (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  let Sfun : ℕ → Set W → ℝ → Set W := fun n Kprev Rprev =>
    E n ∪ Kprev ∪
    (P.H₀ '' (Kprev ×ˢ Set.univ)) ∪
    (P.H₁ '' (Kprev ×ˢ Set.univ)) ∪
    (Prod.fst '' (P.H₀ ⁻¹' Kprev)) ∪
    (Prod.fst '' (P.H₁ ⁻¹' Kprev)) ∪
    ((Subtype.val : P.M₁ → W) '' (P.endHomeo ⁻¹' Metric.closedBall 0 Rprev)) ∪
    (G '' ((ι ⁻¹' Kprev) ×ˢ Set.univ)) ∪
    (ι '' (Prod.fst '' (G ⁻¹' Kprev)))
  have hSfun : ∀ n Kprev, IsCompact Kprev → ∀ Rprev, IsCompact (Sfun n Kprev Rprev) := by
    intro n Kprev hKprev Rprev
    have hB_cpt : IsCompact (ι ⁻¹' Kprev) := hι.isCompact_preimage hKprev
    exact ((((((((E.isCompact n).union hKprev).union
      ((hKprev.prod isCompact_univ).image P.H₀.continuous)).union
      ((hKprev.prod isCompact_univ).image P.H₁.continuous)).union
      ((P.H₀_proper Kprev hKprev).image continuous_fst)).union
      ((P.H₁_proper Kprev hKprev).image continuous_fst)).union
      (hM1_emb Rprev)).union
      ((hB_cpt.prod isCompact_univ).image G.continuous)).union
      (((hG_proper Kprev hKprev).image continuous_fst).image ι.continuous)
  let step : ℕ → {p : Set W × ℝ // IsCompact p.1} → {p : Set W × ℝ // IsCompact p.1} := fun n prev =>
    let m := (hcover_E (Sfun n prev.1.1 prev.1.2) (hSfun n prev.1.1 prev.2 prev.1.2)).choose
    let Knext := E m
    have hKnext : IsCompact Knext := E.isCompact m
    let Rnext := (hM1_rad Knext hKnext prev.1.2).choose
    ⟨(Knext, Rnext), hKnext⟩
  let seq : ℕ → {p : Set W × ℝ // IsCompact p.1} :=
    Nat.rec ⟨(∅, 0), isCompact_empty⟩ step
  let K : ℕ → Set W := fun n => (seq n).1.1
  let R : ℕ → ℝ := fun n => (seq n).1.2
  have hK_cpt : ∀ n, IsCompact (K n) := fun n => (seq n).2
  have hK_closed : ∀ n, IsClosed (K n) := fun n => (hK_cpt n).isClosed
  have hK0 : K 0 = ∅ := rfl
  have hR0 : R 0 = 0 := rfl
  have hstep_sub : ∀ n, Sfun n (K n) (R n) ⊆ interior (K (n + 1)) := fun n =>
    (hcover_E (Sfun n (K n) (R n)) (hSfun n (K n) (hK_cpt n) (R n))).choose_spec
  have hR_succ : ∀ n, R n + 1 ≤ R (n + 1) ∧ ∀ u : P.M₁, u.1 ∈ K (n + 1) → ‖P.endHomeo u‖ < R (n + 1) :=
    fun n => (hM1_rad (K (n + 1)) (hK_cpt (n + 1)) (R n)).choose_spec
  have hR_mono : StrictMono R := strictMono_nat_of_lt_succ fun n => by linarith [(hR_succ n).1]
  have hR_nonneg : ∀ n, 0 ≤ R n := fun n => by rw [← hR0]; exact hR_mono.monotone (Nat.zero_le n)
  have hK_mono_int : ∀ n, K n ⊆ interior (K (n + 1)) := fun n x hx =>
    hstep_sub n (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))))))
  have hK_mono : Monotone K := monotone_nat_of_le_succ fun n =>
    (hK_mono_int n).trans interior_subset
  have hK_cover : (⋃ n, K n) = Set.univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := mem_iUnion.mp (by rw [E.iUnion_eq]; trivial : x ∈ ⋃ n, E n)
    exact ⟨n + 1, interior_subset
      (hstep_sub n (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hn)))))))))⟩
  have hH0_fwd : ∀ n x s, x ∈ K n → P.H₀ (x, s) ∈ interior (K (n + 1)) := fun n x s hx =>
    hstep_sub n (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(x, s), ⟨hx, trivial⟩, rfl⟩)))))))
  have hH1_fwd : ∀ n x s, x ∈ K n → P.H₁ (x, s) ∈ interior (K (n + 1)) := fun n x s hx =>
    hstep_sub n (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(x, s), ⟨hx, trivial⟩, rfl⟩))))))
  have hH0_bwd : ∀ n x s, x ∉ interior (K (n + 1)) → P.H₀ (x, s) ∉ K n := fun n x s hx hmem =>
    hx (hstep_sub n (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(x, s), hmem, rfl⟩))))))
  have hH1_bwd : ∀ n x s, x ∉ interior (K (n + 1)) → P.H₁ (x, s) ∉ K n := fun n x s hx hmem =>
    hx (hstep_sub n (Or.inl (Or.inl (Or.inl (Or.inr ⟨(x, s), hmem, rfl⟩)))))
  have hM1_ball_in : ∀ n (u : P.M₁), ‖P.endHomeo u‖ ≤ R n → u.1 ∈ interior (K (n + 1)) := fun n u hu =>
    hstep_sub n (Or.inl (Or.inl (Or.inr ⟨u, mem_closedBall_zero_iff.mpr hu, rfl⟩)))
  have hG_fwd : ∀ n (b : B) s, ι b ∈ K n → G (b, s) ∈ interior (K (n + 1)) := fun n b s hb =>
    hstep_sub n (Or.inl (Or.inr ⟨(b, s), ⟨hb, trivial⟩, rfl⟩))
  have hG_bwd : ∀ n (b : B) s, ι b ∉ interior (K (n + 1)) → G (b, s) ∉ K n := fun n b s hb hmem =>
    hb (hstep_sub n (Or.inr ⟨b, ⟨(b, s), hmem, rfl⟩, rfl⟩))
  have hM1_in_ball : ∀ n (u : P.M₁), u.1 ∈ K n → ‖P.endHomeo u‖ ≤ R n := by
    intro n u hu
    cases n with
    | zero => exact False.elim (by simp [hK0] at hu)
    | succ n => exact ((hR_succ n).2 u hu).le
  have hurysohn : ∀ n, ∃ φ : C(W, ℝ),
      (∀ x ∈ K n, φ x = 0) ∧
      (∀ x ∈ (interior (K (n + 1)))ᶜ, φ x = 1) ∧
      (∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) := fun n =>
    exists_continuous_zero_one_of_isClosed (hK_closed n) isOpen_interior.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr (hK_mono_int n))
  let φ : ℕ → C(W, ℝ) := fun n => (hurysohn n).choose
  have hφ0 : ∀ n x, x ∈ K n → φ n x = 0 := fun n => (hurysohn n).choose_spec.1
  have hφ1 : ∀ n x, x ∉ interior (K (n + 1)) → φ n x = 1 := fun n => (hurysohn n).choose_spec.2.1
  have hφI : ∀ n x, φ n x ∈ Set.Icc (0 : ℝ) 1 := fun n => (hurysohn n).choose_spec.2.2
  let term : ℕ → W → ℝ := fun n x => (t (n + 1) - t n) * φ n x
  have hterm_zero : ∀ m x, x ∈ K m → ∀ n, m ≤ n → term n x = 0 := fun m x hx n hmn => by
    simp only [term, hφ0 n x (hK_mono hmn hx), mul_zero]
  have hterm_nonneg : ∀ n x, 0 ≤ term n x := fun n x =>
    mul_nonneg (sub_nonneg.mpr (ht_strict.monotone (Nat.le_succ n))) (hφI n x).1
  let rVal : W → ℝ := fun x => ∑' n, term n x
  have hrVal_eq_sum : ∀ m x, x ∈ K m → rVal x = ∑ n ∈ Finset.range m, term n x := fun m x hx =>
    tsum_eq_sum fun n hn => hterm_zero m x hx n (not_lt.mp (Finset.mem_range.not.mp hn))
  have hrVal_nonneg : ∀ x, 0 ≤ rVal x := fun x => by
    obtain ⟨m, hm⟩ := mem_iUnion.mp (by rw [hK_cover]; trivial : x ∈ ⋃ n, K n)
    rw [hrVal_eq_sum m x hm]
    exact Finset.sum_nonneg fun n _ => hterm_nonneg n x
  let r : W → HalfLine := fun x => ⟨rVal x, hrVal_nonneg x⟩
  have hr_le : ∀ m x, x ∈ K m → (r x).1 ≤ t m := by
    intro m x hx; change rVal x ≤ t m; rw [hrVal_eq_sum m x hx]
    calc ∑ n ∈ Finset.range m, (t (n + 1) - t n) * φ n x
        ≤ ∑ n ∈ Finset.range m, (t (n + 1) - t n) * 1 :=
          Finset.sum_le_sum fun n _ =>
            mul_le_mul_of_nonneg_left (hφI n x).2 (sub_nonneg.mpr (ht_strict.monotone (Nat.le_succ n)))
      _ = ∑ n ∈ Finset.range m, (t (n + 1) - t n) := by simp
      _ = t m - t 0 := Finset.sum_range_sub t m
      _ = t m := by rw [ht0, sub_zero]
  have hr_ge : ∀ m x, x ∉ interior (K m) → t m ≤ (r x).1 := by
    intro m x hx; change t m ≤ rVal x
    obtain ⟨M, hM⟩ := mem_iUnion.mp (by rw [hK_cover]; trivial : x ∈ ⋃ n, K n)
    have hleM : m ≤ M := by
      by_contra hlt; push Not at hlt
      exact hx (((hK_mono_int M).trans (interior_mono (hK_mono hlt))) hM)
    rw [hrVal_eq_sum M x hM]
    calc t m = t m - t 0 := by rw [ht0, sub_zero]
      _ = ∑ n ∈ Finset.range m, (t (n + 1) - t n) := (Finset.sum_range_sub t m).symm
      _ = ∑ n ∈ Finset.range m, term n x := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hlt : n + 1 ≤ m := Finset.mem_range.mp hn
          simp only [term, hφ1 n x (fun hmem => hx (interior_mono (hK_mono hlt) hmem)), mul_one]
      _ ≤ ∑ n ∈ Finset.range M, term n x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hleM) fun n _ _ => hterm_nonneg n x
  have hr_cont : Continuous r := by
    refine Continuous.subtype_mk ?_ _
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨m, hm⟩ := mem_iUnion.mp (by rw [hK_cover]; trivial : x ∈ ⋃ n, K n)
    have heq : rVal =ᶠ[𝓝 x] fun y => ∑ n ∈ Finset.range (m + 1), term n y := by
      filter_upwards [isOpen_interior.mem_nhds (hK_mono_int m hm)] with y hy
      exact hrVal_eq_sum (m + 1) y (interior_subset hy)
    rw [continuousAt_congr heq]
    exact (continuous_finsetSum _ fun n _ => continuous_const.mul (φ n).continuous).continuousAt
  have hr_proper : Filter.Tendsto r (Filter.cocompact W) (Filter.cocompact HalfLine) := by
    rw [Filter.hasBasis_cocompact.tendsto_right_iff]
    intro C hC
    change r ⁻¹' Cᶜ ∈ Filter.cocompact W
    rw [Filter.mem_cocompact]
    obtain ⟨B, hB⟩ := hC.isBounded.subset_closedBall (⟨0, le_rfl⟩ : HalfLine)
    obtain ⟨m, hm⟩ := (Filter.tendsto_atTop.mp ht_tendsto (B + 1)).exists
    refine ⟨K m, hK_cpt m, fun x hx hmem => ?_⟩
    have hge : t m ≤ (r x).1 := hr_ge m x (fun hi => hx (interior_subset hi))
    have hle : (r x).1 ≤ B := by
      have h1 : dist (r x) ⟨0, le_rfl⟩ ≤ B := hB hmem
      rw [Subtype.dist_eq, Real.dist_eq] at h1
      simpa [abs_of_nonneg (r x).2] using (show |(r x).1 - 0| ≤ B from h1)
    linarith
  have htrack_pair : ∀ (x₀ : W) (f : unitInterval → W),
      (∀ n s, x₀ ∈ K n → f s ∈ interior (K (n + 1))) →
      (∀ n s, x₀ ∉ interior (K (n + 1)) → f s ∉ K n) →
      ∀ (s₁ s₂ : unitInterval),
        dist (r (f s₁)) (r (f s₂)) < δ (r (f s₁)) := by
    intro x₀ f hfwd hbwd s₁ s₂
    have hex : ∃ n, x₀ ∈ K n := mem_iUnion.mp (by rw [hK_cover]; trivial : x₀ ∈ ⋃ n, K n)
    let n₀ := Nat.find hex
    have hn₀_mem : x₀ ∈ K n₀ := Nat.find_spec hex
    have hn₀_pos : 0 < n₀ := by
      by_contra h0; have : n₀ = 0 := Nat.eq_zero_of_not_pos h0
      rw [this, hK0] at hn₀_mem; exact hn₀_mem
    let lo : ℕ := n₀ - 2
    have hhi_idx : n₀ + 1 ≤ lo + 4 := by omega
    have hbounds : ∀ s : unitInterval, t lo ≤ (r (f s)).1 ∧ (r (f s)).1 ≤ t (lo + 4) := by
      intro s; constructor
      · by_cases h2 : 2 ≤ n₀
        · have hnotK : x₀ ∉ K (n₀ - 1) := Nat.find_min hex (by omega)
          have hnotInt : x₀ ∉ interior (K (lo + 1)) := by
            have heq : lo + 1 = n₀ - 1 := by omega
            rw [heq]; exact fun hi => hnotK (interior_subset hi)
          exact hr_ge lo (f s) (fun hi => hbwd lo s hnotInt (interior_subset hi))
        · have hlo0 : lo = 0 := by omega
          rw [hlo0, ht0]; exact (r _).2
      · exact le_trans (hr_le (n₀ + 1) (f s) (interior_subset (hfwd n₀ s hn₀_mem)))
          (ht_strict.monotone hhi_idx)
    have hb1 := hbounds s₁
    have hb2 := hbounds s₂
    have hgap := ht_gap lo (r (f s₁)) hb1.1 hb1.2
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hstep_le : ∀ n : ℕ, t (n + 4) - t n ≤ 1 / 8 := fun n => by
    have h1 := ht_gap n ⟨t n, ht_nonneg n⟩ le_rfl (ht_strict.monotone (by omega))
    exact le_trans h1.le (hδ_le _)
  refine ⟨r, hr_cont, hr_proper,
    fun x s₁ s₂ => htrack_pair x (fun s => P.H₀ (x, s)) (fun n s => hH0_fwd n x s) (fun n s => hH0_bwd n x s) s₁ s₂,
    fun x s₁ s₂ => htrack_pair x (fun s => P.H₁ (x, s)) (fun n s => hH1_fwd n x s) (fun n s => hH1_bwd n x s) s₁ s₂,
    fun b s₁ s₂ => htrack_pair (ι b) (fun s => G (b, s)) (fun n s => hG_fwd n b s) (fun n s => hG_bwd n b s) s₁ s₂,
    ?_, ?_⟩
  · -- Loop filling:
    intro γ
    let z₀ : BoundaryS1 := ⟨EuclideanSpace.single 0 (1 : ℝ), by rw [mem_sphere_zero_iff_norm]; simp⟩
    have hcomp_r : IsCompact (Set.range fun z : BoundaryS1 => (r (γ z)).1) :=
      isCompact_range (continuous_subtype_val.comp (hr_cont.comp γ.continuous))
    have hne_r : (Set.range fun z : BoundaryS1 => (r (γ z)).1).Nonempty := ⟨(r (γ z₀)).1, mem_range_self z₀⟩
    obtain ⟨_, ⟨zm, rfl⟩, hmin_γ⟩ := hcomp_r.exists_isMinOn hne_r continuousOn_id
    obtain ⟨_, ⟨zM, rfl⟩, hmax_γ⟩ := hcomp_r.exists_isMaxOn hne_r continuousOn_id
    have hex_hi : ∃ n, (r (γ zM)).1 < t n := (Filter.tendsto_atTop.mp ht_tendsto ((r (γ zM)).1 + 1)).exists.imp
      fun n hn => by linarith
    let n_hi := Nat.find hex_hi
    have hnhi_gt : (r (γ zM)).1 < t n_hi := Nat.find_spec hex_hi
    have hnhi_pos : 0 < n_hi := by
      by_contra h0
      have heq : n_hi = 0 := Nat.eq_zero_of_not_pos h0
      rw [heq, ht0] at hnhi_gt
      linarith [(r (γ zM)).2]
    have hnhi_prev : t (n_hi - 1) ≤ (r (γ zM)).1 := not_lt.mp (Nat.find_min hex_hi (by omega))
    have hγ_in_hi : ∀ z : BoundaryS1, γ z ∈ K n_hi := by
      intro z
      by_contra hnot
      have hge := hr_ge n_hi (γ z) (fun hi => hnot (interior_subset hi))
      have hle : (r (γ z)).1 ≤ (r (γ zM)).1 := hmax_γ (mem_range_self z)
      linarith
    have hex_lo : ∃ n, (r (γ zm)).1 < t (n + 1) := by
      obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp ht_tendsto ((r (γ zm)).1 + 1)).exists
      exact ⟨n, lt_of_lt_of_le (by linarith) (ht_strict.monotone (Nat.le_succ n))⟩
    let n_lo := Nat.find hex_lo
    have hnlo_lt : (r (γ zm)).1 < t (n_lo + 1) := Nat.find_spec hex_lo
    have hnlo_ge : t n_lo ≤ (r (γ zm)).1 := by
      by_cases h0 : n_lo = 0
      · rw [h0, ht0]; exact (r (γ zm)).2
      · have hlt : n_lo - 1 < n_lo := by omega
        have hmin' : ¬ (r (γ zm)).1 < t ((n_lo - 1) + 1) := Nat.find_min hex_lo hlt
        have heq : (n_lo - 1) + 1 = n_lo := by omega
        rw [heq] at hmin'
        exact not_lt.mp hmin'
    have hγ_out_lo : ∀ z : BoundaryS1, 1 ≤ n_lo → γ z ∉ K (n_lo - 1) := by
      intro z h1 hmem
      have hle1 : (r (γ z)).1 ≤ t (n_lo - 1) := hr_le (n_lo - 1) (γ z) hmem
      have hlt2 : t (n_lo - 1) < t n_lo := ht_strict (by omega)
      have hle3 : (r (γ zm)).1 ≤ (r (γ z)).1 := hmin_γ (mem_range_self z)
      linarith
    let γ₁ : C(BoundaryS1, P.M₁) :=
      ⟨fun z => ⟨P.H₁ (γ z, 1), P.H₁_one_mem (γ z)⟩,
       Continuous.subtype_mk (P.H₁.continuous.comp (γ.continuous.prodMk continuous_const)) _⟩
    let γEuc : C(BoundaryS1, Euc4) :=
      ⟨fun z => P.endHomeo (γ₁ z), P.endHomeo.continuous.comp γ₁.continuous⟩
    have hγEuc_hi : ∀ z : BoundaryS1, ‖γEuc z‖ ≤ R (n_hi + 1) := fun z =>
      hM1_in_ball (n_hi + 1) (γ₁ z) (interior_subset (hH1_fwd n_hi (γ z) 1 (hγ_in_hi z)))
    let R_lo : ℝ := if 3 ≤ n_lo then R (n_lo - 3) else 0
    have hγEuc_lo : ∀ z : BoundaryS1, R_lo ≤ ‖γEuc z‖ := by
      intro z
      by_cases h3 : 3 ≤ n_lo
      · simp only [R_lo, h3, ↓reduceIte]
        by_contra hlt
        push Not at hlt
        have hin : (γ₁ z).1 ∈ interior (K (n_lo - 2)) := by
          have heq : (n_lo - 3) + 1 = n_lo - 2 := by omega
          rw [← heq]; exact hM1_ball_in (n_lo - 3) (γ₁ z) hlt.le
        have hnotK : γ z ∉ K (n_lo - 1) := hγ_out_lo z (by omega)
        have hnotInt : γ z ∉ interior (K ((n_lo - 2) + 1)) := by
          have heq : (n_lo - 2) + 1 = n_lo - 1 := by omega
          rw [heq]; exact fun hi => hnotK (interior_subset hi)
        exact hH1_bwd (n_lo - 2) (γ z) 1 hnotInt (interior_subset hin)
      · simp only [R_lo, h3, ↓reduceIte]; exact norm_nonneg _
    obtain ⟨Gdisc, hG_bdry, hG_shell⟩ := euc4_shell_loop_extends γEuc hγEuc_lo hγEuc_hi
    let Ffun : ClosedD2 → W := fun x =>
      if hle : ‖(x : Euc2)‖ ≤ 1 / 2 then
        (P.endHomeo.symm (Gdisc ⟨(2 : ℝ) • (x : Euc2), by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
          linarith⟩)).1
      else
        let r0 := ‖(x : Euc2)‖
        have hr0 : (x : Euc2) ≠ 0 := by intro h0; rw [h0, norm_zero] at hle; linarith
        let u : BoundaryS1 := ⟨r0⁻¹ • (x : Euc2), by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos (norm_pos_iff.mpr hr0), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr0)]⟩
        let s : unitInterval := ⟨2 - 2 * r0, ⟨by linarith [norm_le_one_of_closedD2 x], by linarith⟩⟩
        P.H₁ (γ u, s)
    have hFcont : Continuous Ffun := by
      let SA : Set ClosedD2 := {x | ‖(x : Euc2)‖ ≤ 1 / 2}
      let SB : Set ClosedD2 := {x | 1 / 2 ≤ ‖(x : Euc2)‖}
      have hA : IsClosed SA := isClosed_le continuous_subtype_val.norm continuous_const
      have hB : IsClosed SB := isClosed_le continuous_const continuous_subtype_val.norm
      have hAB : SA ∪ SB = Set.univ := by
        ext x; simp only [mem_union, mem_univ, iff_true, SA, SB, mem_ofPred_eq]; exact le_total _ _
      let fA : ClosedD2 → W := fun x =>
        (P.endHomeo.symm (Gdisc ⟨if h : ‖(x : Euc2)‖ ≤ 1 / 2 then (2 : ℝ) • (x : Euc2) else 0, by
          by_cases h : ‖(x : Euc2)‖ ≤ 1 / 2
          · simp only [h, ↓reduceDIte, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
          · simp only [h, ↓reduceDIte]; exact mem_closedBall_self zero_le_one⟩)).1
      have hfA_cont : ContinuousOn fA SA := by
        refine (continuous_subtype_val.comp (P.endHomeo.symm.continuous.comp Gdisc.continuous)).comp_continuousOn ?_
        rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
        refine (continuous_subtype_val.const_smul (2 : ℝ)).continuousOn.congr ?_
        intro x hx
        have hle : ‖(x : Euc2)‖ ≤ 1 / 2 := hx
        change (if h : ‖(x : Euc2)‖ ≤ 1 / 2 then (2 : ℝ) • (x : Euc2) else 0) = (2 : ℝ) • (x : Euc2)
        simp only [hle, ↓reduceDIte]
      have hfA_eq : Set.EqOn Ffun fA SA := fun x hx => by
        have hle : ‖(x : Euc2)‖ ≤ 1 / 2 := hx
        simp only [Ffun, fA, hle, ↓reduceDIte]
      let uB : ClosedD2 → BoundaryS1 := fun x =>
        ⟨if h : (x : Euc2) = 0 then z₀.1 else ‖(x : Euc2)‖⁻¹ • (x : Euc2), by
          by_cases h : (x : Euc2) = 0
          · simp [h]
          · simp only [h, ↓reduceDIte, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
              abs_inv, abs_of_pos (norm_pos_iff.mpr h), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
      let sB : ClosedD2 → unitInterval := fun x =>
        ⟨max 0 (min 1 (2 - 2 * ‖(x : Euc2)‖)), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
      let fB : ClosedD2 → W := fun x => P.H₁ (γ (uB x), sB x)
      have huB_cont : ContinuousOn uB SB := by
        rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
        have hneB : ∀ x ∈ SB, (x : Euc2) ≠ 0 := fun x hx h0 => by
          have : (1 / 2 : ℝ) ≤ ‖(x : Euc2)‖ := hx
          rw [h0, norm_zero] at this; linarith
        exact ((continuous_subtype_val.norm.continuousOn.inv₀
          fun x hx => norm_ne_zero_iff.mpr (hneB x hx)).smul continuous_subtype_val.continuousOn).congr
          fun x hx => by simp [uB, hneB x hx]
      have hsB_cont : Continuous sB := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_const.max (continuous_const.min
          (continuous_const.sub (continuous_const.mul continuous_subtype_val.norm)))
      have hfB_cont : ContinuousOn fB SB :=
        P.H₁.continuous.comp_continuousOn ((γ.continuous.comp_continuousOn huB_cont).prodMk hsB_cont.continuousOn)
      have hfB_eq : Set.EqOn Ffun fB SB := by
        intro x hx
        have hr_ge : (1 / 2 : ℝ) ≤ ‖(x : Euc2)‖ := hx
        have hr_le : ‖(x : Euc2)‖ ≤ 1 := norm_le_one_of_closedD2 x
        have hr0 : (x : Euc2) ≠ 0 := by intro h0; rw [h0, norm_zero] at hr_ge; linarith
        by_cases hle : ‖(x : Euc2)‖ ≤ 1 / 2
        · have heq12 : ‖(x : Euc2)‖ = 1 / 2 := le_antisymm hle hr_ge
          have h2x : (⟨(2 : ℝ) • (x : Euc2), by
              rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith⟩ : ClosedD2) =
              boundaryS1ToD2 (uB x) := by
            ext1; simp [boundaryS1ToD2, uB, hr0, heq12]
          have hs1 : sB x = 1 := by
            ext1; change max 0 (min 1 (2 - 2 * ‖(x : Euc2)‖)) = 1
            rw [heq12]; norm_num
          simp only [Ffun, hle, ↓reduceDIte, fB, hs1]
          rw [h2x, hG_bdry (uB x)]
          change (P.endHomeo.symm (P.endHomeo (γ₁ (uB x)))).1 = P.H₁ (γ (uB x), 1)
          rw [Homeomorph.symm_apply_apply]
          rfl
        · have hs_eq : sB x = ⟨2 - 2 * ‖(x : Euc2)‖, ⟨by linarith, by linarith⟩⟩ := by
            ext1
            change max 0 (min 1 (2 - 2 * ‖(x : Euc2)‖)) = 2 - 2 * ‖(x : Euc2)‖
            have h1 : 2 - 2 * ‖(x : Euc2)‖ ≤ 1 := by linarith
            have h0 : 0 ≤ 2 - 2 * ‖(x : Euc2)‖ := by linarith
            rw [min_eq_right h1, max_eq_right h0]
          simp only [Ffun, hle, ↓reduceDIte, fB, hs_eq, uB, hr0]
      rw [← continuousOn_univ, ← hAB]
      exact (hfA_cont.congr hfA_eq).union_of_isClosed (hfB_cont.congr hfB_eq) hA hB
    refine ⟨⟨Ffun, hFcont⟩, ?_, ?_⟩
    · intro z
      have hz1 : ‖(z : Euc2)‖ = 1 := norm_eq_one_of_boundaryS1 z
      have hnotle : ¬ ‖(boundaryS1ToD2 z : Euc2)‖ ≤ 1 / 2 := by
        change ¬ ‖(z : Euc2)‖ ≤ 1 / 2; linarith
      change Ffun (boundaryS1ToD2 z) = γ z
      simp only [Ffun, hnotle, ↓reduceDIte]
      have hr1 : ‖(boundaryS1ToD2 z : Euc2)‖ = 1 := hz1
      have hu_eq : (⟨‖(boundaryS1ToD2 z : Euc2)‖⁻¹ • (boundaryS1ToD2 z : Euc2), by
          have h0 : (boundaryS1ToD2 z : Euc2) ≠ 0 := by
            intro h; rw [h, norm_zero] at hr1; exact zero_ne_one hr1
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos (norm_pos_iff.mpr h0), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]⟩ : BoundaryS1) = z := by
        ext1; change ‖(z : Euc2)‖⁻¹ • (z : Euc2) = (z : Euc2); rw [hz1, inv_one, one_smul]
      have hs0 : (⟨2 - 2 * ‖(boundaryS1ToD2 z : Euc2)‖, by
          constructor <;> linarith [hr1]⟩ : unitInterval) = 0 := by
        ext1; change 2 - 2 * ‖(z : Euc2)‖ = 0; linarith
      rw [hu_eq, hs0, P.H₁_zero]
    · intro x
      have hF_hi : (r (Ffun x)).1 ≤ t (n_hi + 2) := by
        by_cases hle : ‖(x : Euc2)‖ ≤ 1 / 2
        · simp only [Ffun, hle, ↓reduceDIte]
          set y := Gdisc ⟨(2 : ℝ) • (x : Euc2), by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith⟩
          have hy_le : ‖P.endHomeo (P.endHomeo.symm y)‖ ≤ R (n_hi + 1) := by
            rw [Homeomorph.apply_symm_apply]; exact (hG_shell _).2
          have hin : (P.endHomeo.symm y).1 ∈ K (n_hi + 2) :=
            interior_subset (hM1_ball_in (n_hi + 1) (P.endHomeo.symm y) hy_le)
          exact hr_le (n_hi + 2) _ hin
        · simp only [Ffun, hle, ↓reduceDIte]
          exact le_trans (hr_le (n_hi + 1) _ (interior_subset (hH1_fwd n_hi _ _ (hγ_in_hi _))))
            (ht_strict.monotone (Nat.le_succ _))
      have hF_lo : t (n_lo - 3) ≤ (r (Ffun x)).1 := by
        by_cases h3 : 3 ≤ n_lo
        · by_cases hle : ‖(x : Euc2)‖ ≤ 1 / 2
          · simp only [Ffun, hle, ↓reduceDIte]
            set x2 : ClosedD2 := ⟨(2 : ℝ) • (x : Euc2), by
              rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith⟩
            set y := Gdisc x2
            have hy_ge : R (n_lo - 3) ≤ ‖P.endHomeo (P.endHomeo.symm y)‖ := by
              rw [Homeomorph.apply_symm_apply]
              have h1 := (hG_shell x2).1
              simpa [R_lo, h3] using h1
            by_cases h4 : 4 ≤ n_lo
            · have hnotK : (P.endHomeo.symm y).1 ∉ K (n_lo - 3) := by
                intro hmem
                have heq : (n_lo - 4) + 1 = n_lo - 3 := by omega
                rw [← heq] at hmem
                have hlt := (hR_succ (n_lo - 4)).2 (P.endHomeo.symm y) hmem
                rw [heq] at hlt
                linarith
              exact hr_ge (n_lo - 3) _ (fun hi => hnotK (interior_subset hi))
            · have h0 : n_lo - 3 = 0 := by omega
              rw [h0, ht0]; exact (r _).2
          · simp only [Ffun, hle, ↓reduceDIte]
            refine le_trans (ht_strict.monotone (by omega : n_lo - 3 ≤ n_lo - 2)) ?_
            refine hr_ge (n_lo - 2) _ fun hi => ?_
            refine hH1_bwd (n_lo - 2) _ _ ?_ (interior_subset hi)
            intro hInt
            have heq : (n_lo - 2) + 1 = n_lo - 1 := by omega
            rw [heq] at hInt
            exact hγ_out_lo _ (by omega) (interior_subset hInt)
        · have h0 : n_lo - 3 = 0 := by omega
          rw [h0, ht0]; exact (r _).2
      by_cases hlt_m : (r (Ffun x)).1 < (r (γ zm)).1
      · refine ⟨zm, ?_⟩
        change dist (r (Ffun x)) (r (γ zm)) < δ (r (Ffun x))
        have hidx : n_lo + 1 ≤ (n_lo - 3) + 4 := by omega
        have hF_hi' : (r (Ffun x)).1 ≤ t ((n_lo - 3) + 4) :=
          le_trans (le_trans hlt_m.le hnlo_lt.le) (ht_strict.monotone hidx)
        have hgap := ht_gap (n_lo - 3) (r (Ffun x)) hF_lo hF_hi'
        have hzm_le : (r (γ zm)).1 ≤ t ((n_lo - 3) + 4) :=
          le_trans hnlo_lt.le (ht_strict.monotone hidx)
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      · by_cases hgt_M : (r (γ zM)).1 < (r (Ffun x)).1
        · refine ⟨zM, ?_⟩
          change dist (r (Ffun x)) (r (γ zM)) < δ (r (Ffun x))
          have hidx : n_hi + 2 ≤ (n_hi - 1) + 4 := by omega
          have hF_lo' : t (n_hi - 1) ≤ (r (Ffun x)).1 := le_trans hnhi_prev hgt_M.le
          have hF_hi' : (r (Ffun x)).1 ≤ t ((n_hi - 1) + 4) :=
            le_trans hF_hi (ht_strict.monotone hidx)
          have hgap := ht_gap (n_hi - 1) (r (Ffun x)) hF_lo' hF_hi'
          rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
          exact ⟨by linarith, by linarith⟩
        · have hmem_Icc : (r (Ffun x)).1 ∈ Set.Icc (r (γ zm)).1 (r (γ zM)).1 :=
            ⟨not_lt.mp hlt_m, not_lt.mp hgt_M⟩
          have hS1_conn : IsPreconnected (Set.univ : Set BoundaryS1) := by
            let cp : unitInterval → BoundaryS1 := fun u =>
              ⟨WithLp.toLp 2 ![Real.cos (2 * Real.pi * u.1), Real.sin (2 * Real.pi * u.1)], by
                rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
                simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]⟩
            have hcp_cont : Continuous cp := by
              refine Continuous.subtype_mk ?_ _
              refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
              fin_cases i
              · exact Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)
              · exact Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)
            have hcp_surj : Set.range cp = Set.univ := by
              ext z; simp only [mem_range, mem_univ, iff_true]
              have hz1 : (z.1 0) ^ 2 + (z.1 1) ^ 2 = 1 := by
                have hsq : ‖z.1‖ ^ 2 = 1 := by rw [norm_eq_one_of_boundaryS1 z, one_pow]
                rw [EuclideanSpace.norm_sq_eq] at hsq
                simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hsq
              let w : ℂ := ⟨z.1 0, z.1 1⟩
              have hw : ‖w‖ = 1 := by
                rw [Complex.norm_def, Complex.normSq_apply]
                have : w.re * w.re + w.im * w.im = 1 := by simpa [w, sq] using hz1
                rw [this, Real.sqrt_one]
              let θ := Complex.arg w
              have h2pi : 0 < 2 * Real.pi := by positivity
              let t0 : ℝ := if 0 ≤ θ then θ / (2 * Real.pi) else (θ + 2 * Real.pi) / (2 * Real.pi)
              have ht0 : t0 ∈ Set.Icc (0 : ℝ) 1 := by
                by_cases h : 0 ≤ θ
                · simp only [t0, h, ↓reduceIte, mem_Icc]
                  exact ⟨div_nonneg h h2pi.le, (div_le_one h2pi).mpr (by linarith [Complex.arg_le_pi w, Real.pi_pos])⟩
                · simp only [t0, h, ↓reduceIte, mem_Icc]
                  exact ⟨div_nonneg (by linarith [Complex.neg_pi_lt_arg w]) h2pi.le,
                    (div_le_one h2pi).mpr (by linarith)⟩
              refine ⟨⟨t0, ht0⟩, ?_⟩
              have hcos : Real.cos (2 * Real.pi * t0) = z.1 0 := by
                have h1 : Real.cos θ = z.1 0 := by
                  have := Complex.cos_arg (show w ≠ 0 by intro h; rw [h, norm_zero] at hw; exact zero_ne_one hw)
                  simpa [w, hw] using this
                by_cases h : 0 ≤ θ
                · simp only [t0, h, ↓reduceIte]; rw [mul_div_cancel₀ _ h2pi.ne', h1]
                · simp only [t0, h, ↓reduceIte]; rw [mul_div_cancel₀ _ h2pi.ne', Real.cos_add_two_pi, h1]
              have hsin : Real.sin (2 * Real.pi * t0) = z.1 1 := by
                have h1 : Real.sin θ = z.1 1 := by
                  have := Complex.sin_arg w
                  simpa [w, hw] using this
                by_cases h : 0 ≤ θ
                · simp only [t0, h, ↓reduceIte]; rw [mul_div_cancel₀ _ h2pi.ne', h1]
                · simp only [t0, h, ↓reduceIte]; rw [mul_div_cancel₀ _ h2pi.ne', Real.sin_add_two_pi, h1]
              ext i; fin_cases i
              · simpa [cp] using hcos
              · simpa [cp] using hsin
            rw [← hcp_surj, ← Set.image_univ]
            exact isPreconnected_univ.image cp hcp_cont.continuousOn
          have hIVT := hS1_conn.intermediate_value (mem_univ zm) (mem_univ zM)
            (continuous_subtype_val.comp (hr_cont.comp γ.continuous)).continuousOn hmem_Icc
          rcases hIVT with ⟨z, _, hz⟩
          refine ⟨z, ?_⟩
          change dist (r (Ffun x)) (r (γ z)) < δ (r (Ffun x))
          have hrz : r (γ z) = r (Ffun x) := Subtype.ext hz
          rw [hrz, dist_self]
          exact δ.pos _
  · -- Top-end controlled path connectivity on `P.M₁ ≃ₜ Euc4`:
    intro u₁ u₂ a b hu₁_lo hu₁_hi hu₂_lo hu₂_hi
    have hex_hi : ∃ n, b < t n :=
      (Filter.tendsto_atTop.mp ht_tendsto (b + 1)).exists.imp fun n hn => by linarith
    let n_hi : ℕ := Nat.find hex_hi
    have hnhi_gt : b < t n_hi := Nat.find_spec hex_hi
    have hnhi_prev : 1 ≤ n_hi → t (n_hi - 1) ≤ b := fun h1 =>
      not_lt.mp (Nat.find_min hex_hi (by omega))
    have hu_in_hi : ∀ u : P.M₁, (r u.1).1 ≤ b → ‖P.endHomeo u‖ ≤ R n_hi := fun u hub => by
      have hin : u.1 ∈ K n_hi := by
        by_contra hnot
        have hge := hr_ge n_hi u.1 (fun hi => hnot (interior_subset hi))
        linarith
      exact hM1_in_ball n_hi u hin
    have hex_lo : ∃ n, a < t (n + 1) := by
      obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp ht_tendsto (a + 1)).exists
      exact ⟨n, lt_of_lt_of_le (by linarith) (ht_strict.monotone (Nat.le_succ n))⟩
    let n_lo : ℕ := Nat.find hex_lo
    have hnlo_lt : a < t (n_lo + 1) := Nat.find_spec hex_lo
    have hnlo_ge : 1 ≤ n_lo → t n_lo ≤ a := fun h1 => by
      have hmin' : ¬ a < t ((n_lo - 1) + 1) := Nat.find_min hex_lo (by omega)
      have heq : (n_lo - 1) + 1 = n_lo := by omega
      rw [heq] at hmin'
      exact not_lt.mp hmin'
    let R_min : ℝ := if 2 ≤ n_lo then R (n_lo - 2) else 0
    have hRmin_nonneg : 0 ≤ R_min := by
      dsimp only [R_min]; split_ifs
      · exact hR_nonneg _
      · exact le_rfl
    have hu_ge_lo : ∀ u : P.M₁, a ≤ (r u.1).1 → R_min ≤ ‖P.endHomeo u‖ := fun u hua => by
      dsimp only [R_min]; split_ifs with h2
      · by_contra hlt; push Not at hlt
        have hin : u.1 ∈ K (n_lo - 1) := by
          have heq : (n_lo - 2) + 1 = n_lo - 1 := by omega
          rw [← heq]; exact interior_subset (hM1_ball_in (n_lo - 2) u hlt.le)
        have hle1 : (r u.1).1 ≤ t (n_lo - 1) := hr_le (n_lo - 1) u.1 hin
        have hlt2 : t (n_lo - 1) < t n_lo := ht_strict (by omega)
        have hge3 : t n_lo ≤ a := hnlo_ge (by omega)
        linarith
      · exact norm_nonneg _
    obtain ⟨β, hβ⟩ := exists_euc4_annulus_path hRmin_nonneg
      ⟨hu_ge_lo u₁ hu₁_lo, hu_in_hi u₁ hu₁_hi⟩ ⟨hu_ge_lo u₂ hu₂_lo, hu_in_hi u₂ hu₂_hi⟩
    let α : Path u₁ u₂ := {
      toFun := fun s => P.endHomeo.symm (β s)
      continuous_toFun := P.endHomeo.symm.continuous.comp β.continuous
      source' := by simp [β.source]
      target' := by simp [β.target] }
    refine ⟨α, fun s => ?_⟩
    have hnorm : R_min ≤ ‖P.endHomeo (α s)‖ ∧ ‖P.endHomeo (α s)‖ ≤ R n_hi := by
      change R_min ≤ ‖P.endHomeo (P.endHomeo.symm (β s))‖ ∧ ‖P.endHomeo (P.endHomeo.symm (β s))‖ ≤ R n_hi
      rw [Homeomorph.apply_symm_apply]; exact hβ s
    constructor
    · by_cases h3 : 3 ≤ n_lo
      · have hR_ge : R (n_lo - 2) ≤ ‖P.endHomeo (α s)‖ := by
          have h2 : 2 ≤ n_lo := by omega
          simpa [R_min, h2] using hnorm.1
        have hnotK : (α s).1 ∉ K (n_lo - 2) := by
          intro hmem
          have heq : (n_lo - 3) + 1 = n_lo - 2 := by omega
          rw [← heq] at hmem
          have hlt := (hR_succ (n_lo - 3)).2 (α s) hmem
          rw [heq] at hlt
          linarith
        have hge := hr_ge (n_lo - 2) (α s).1 (fun hi => hnotK (interior_subset hi))
        have hidx : n_lo + 1 ≤ (n_lo - 2) + 4 := by omega
        have hstep := hstep_le (n_lo - 2)
        have hmono : t (n_lo + 1) ≤ t ((n_lo - 2) + 4) := ht_strict.monotone hidx
        linarith
      · have hlo_le : n_lo + 1 ≤ 4 := by omega
        have hmono : t (n_lo + 1) ≤ t 4 := ht_strict.monotone hlo_le
        have hstep0 : t 4 - t 0 ≤ 1 / 8 := hstep_le 0
        rw [ht0, sub_zero] at hstep0
        linarith [(r (α s).1).2]
    · have hin : (α s).1 ∈ K (n_hi + 1) := interior_subset (hM1_ball_in n_hi (α s) hnorm.2)
      have hle := hr_le (n_hi + 1) (α s).1 hin
      by_cases h1 : 1 ≤ n_hi
      · have hprev : t (n_hi - 1) ≤ b := hnhi_prev h1
        have hidx : n_hi + 1 ≤ (n_hi - 1) + 4 := by omega
        have hmono : t (n_hi + 1) ≤ t ((n_hi - 1) + 4) := ht_strict.monotone hidx
        have hstep := hstep_le (n_hi - 1)
        linarith
      · have h0 : n_hi = 0 := by omega
        rw [h0] at hle
        have hmono : t 1 ≤ t 4 := ht_strict.monotone (by omega)
        have hstep0 : t 4 - t 0 ≤ 1 / 8 := hstep_le 0
        rw [ht0, sub_zero] at hstep0
        have hb0 : 0 ≤ b := le_trans (r u₁.1).2 hu₁_hi
        linarith

/-- **Simultaneous `R₀`, `R₁`, `L₀`, AND Top-End Path-Controlled Proper Control Map on `CappedCylinder U`**:
For ANY `δ : ControlRadius` with `∀ t, δ t ≤ 1 / 8`, produces `Wctrl` with:
1. `< δ` bottom homotopy `L₀` tracks, AND
2. `± 1 / 2` top-end path connectivity in `U`! -/
theorem exists_proper_control_map_cappedCylinder_with_L0_and_topPaths
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    {U : Set P} (hU : IsOpen U)
    (D : CappedProperEndData U)
    (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀)
    (δ : ControlRadius) (hδ_le : ∀ t : HalfLine, δ t ≤ 1 / 8) :
    ∃ Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ,
      (∀ (x : P) (t : unitInterval),
        dist (Wctrl.r (cappedBottom U (L₀ (t, x)))) (Wctrl.r (cappedBottom U x)) <
          δ (Wctrl.r (cappedBottom U (L₀ (t, x))))) ∧
      (∀ (u₁ u₂ : U) (a b : ℝ),
        a ≤ (Wctrl.r (cappedTop U u₁)).1 → (Wctrl.r (cappedTop U u₁)).1 ≤ b →
        a ≤ (Wctrl.r (cappedTop U u₂)).1 → (Wctrl.r (cappedTop U u₂)).1 ≤ b →
        ∃ α : Path u₁ u₂, ∀ s : unitInterval,
          a - 1 / 2 ≤ (Wctrl.r (cappedTop U (α s))).1 ∧
          (Wctrl.r (cappedTop U (α s))).1 ≤ b + 1 / 2) := by
  let : LocallyCompactSpace (CappedCylinder U) := (isOpen_cappedCylinder hU).locallyCompactSpace
  have : RegularSpace (CappedCylinder U) := inferInstance
  have : NormalSpace (CappedCylinder U) := inferInstance
  let swap : C(P × unitInterval, unitInterval × P) :=
    ⟨fun p => (p.2, p.1), continuous_snd.prodMk continuous_fst⟩
  let hswap_homeo : (P × unitInterval) ≃ₜ (unitInterval × P) :=
    { toFun := swap
      invFun := fun q => (q.2, q.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := swap.continuous
      continuous_invFun := continuous_snd.prodMk continuous_fst }
  let G : C(P × unitInterval, CappedCylinder U) :=
    (cappedBottom U).comp (L₀.toContinuousMap.comp swap)
  have hbot_cl : Topology.IsClosedEmbedding (cappedBottom U) := by
    have hlinv : Function.LeftInverse (fun w : CappedCylinder U => w.1.1) (cappedBottom U) :=
      fun _ => rfl
    have hind : Topology.IsInducing (cappedBottom U) := by
      refine ⟨le_antisymm (continuous_iff_le_induced.mp (cappedBottom U).continuous) ?_⟩
      intro s hs
      refine ⟨(fun w : CappedCylinder U => w.1.1) ⁻¹' s,
        hs.preimage (continuous_fst.comp continuous_subtype_val), ?_⟩
      ext x; rfl
    exact ⟨⟨hind, hlinv.injective⟩, isClosed_range_cappedBottom U⟩
  have hG_proper : ∀ K : Set (CappedCylinder U), IsCompact K → IsCompact (G ⁻¹' K) := fun K hK =>
    ((hbot_cl.isProperMap.comp hL₀_proper).comp hswap_homeo.isProperMap).isCompact_preimage hK
  obtain ⟨r, hr_cont, hr_prop, hH0, hH1, hG, hloop, htop⟩ :=
    exists_proper_control_map_with_extra_homotopy_and_topPaths
      (singleEndProperHCobordismOfCapped hU D eU) (cappedBottom U) hbot_cl G hG_proper δ hδ_le
  refine ⟨{
    r := r
    continuous_r := hr_cont
    proper_r := hr_prop
    track_H₀ := hH0
    track_H₁ := hH1
    loop_fill := hloop }, fun x t => ?_, fun u₁ u₂ a b hu1l hu1h hu2l hu2h => ?_⟩
  · have hG1 : G (x, 1) = cappedBottom U x := by
      change cappedBottom U (L₀ (1, x)) = cappedBottom U x
      rw [L₀.apply_one]; rfl
    simpa [G, swap, hG1] using hG x t 1
  · let m₁ : (singleEndProperHCobordismOfCapped hU D eU).M₁ := ⟨cappedTop U u₁, u₁, rfl⟩
    let m₂ : (singleEndProperHCobordismOfCapped hU D eU).M₁ := ⟨cappedTop U u₂, u₂, rfl⟩
    obtain ⟨β, hβ⟩ := htop m₁ m₂ a b hu1l hu1h hu2l hu2h
    let α : Path u₁ u₂ := {
      toFun := fun s => (cappedTopHomeoRange U).symm (β s)
      continuous_toFun := (cappedTopHomeoRange U).symm.continuous.comp β.continuous
      source' := by
        rw [β.source]
        exact (cappedTopHomeoRange U).left_inv u₁
      target' := by
        rw [β.target]
        exact (cappedTopHomeoRange U).left_inv u₂ }
    refine ⟨α, fun s => ?_⟩
    have hEq : cappedTop U (α s) = (β s).1 := by
      have h1 := (cappedTopHomeoRange U).right_inv (β s)
      exact congrArg Subtype.val h1
    rw [hEq]
    exact hβ s

#print axioms ProperControlMapWitness.weakenRadius'
#print axioms exists_euc4_annulus_path
#print axioms exists_proper_control_map_with_extra_homotopy_and_topPaths
#print axioms exists_proper_control_map_cappedCylinder_with_L0_and_topPaths

end Poincare4DModern.Outer
