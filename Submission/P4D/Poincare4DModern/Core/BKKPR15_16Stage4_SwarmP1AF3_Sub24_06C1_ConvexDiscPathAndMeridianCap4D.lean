import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_06B_CliffRadPushAndPass1_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3DiscAvoidingArcs4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` — Module 06C1: Convex-Disc Avoiding Paths & Generalized Stage-1 Base Meridian-Cap Builder
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24_06C1_ConvexDiscPathAndMeridianCap4D`)

Provides the two reusable geometric building blocks shared by Pass 2A (clearing all retained bases
preserving narrow shell `K_nar_out`) and Pass 2B (radial neck contraction preserving `K_nar_in`):

1. **`sub24_path_avoiding_balls_and_convex_in_disc`**:
   Given finitely many pairwise-disjoint closed puncture balls `closedBall (c j) (ρ j) ⊂ OpenD2`
   and a smooth embedded 2-disc `D_body : EmbeddedDisc2D` with a compact convex subset
   `S_w ⊆ closedBall 0 r_box` (`0 < r_box < r_ring < 1`) whose `r_ring`-disc lies in `OpenD2`
   disjoint from all puncture balls, joins ANY two points `a, b ∈ OpenD2` outside all puncture
   balls and outside `D_body.φ '' S_w` by a continuous path in `OpenD2` avoiding all puncture balls
   and `D_body.φ '' S_w`.
2. **`sub24_stage1_base_meridian_cap_of_path`** & **`sub24_stage1_base_meridian_cap_avoid_convex`**:
   Generalized path-based Stage-1 base meridian-cap builder directly on the raw base chart
   `F := (S1.B.base l).F (S1.ρ l)` (NO `ownProbe` or graph-shear `Φ` required!), avoiding arbitrary
   closed `K_ext ∪ (S1.T l).stage.toThickened.thickening` inside open `U_shell` (in particular
   avoiding `K_nar_out` / `K_nar_in`, all retained bases, all `.localFill`, and all other
   `.parallelTorus` seams).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical unitInterval

/-! ## Section 1: Rescaled `EmbeddedDisc2D`, Convex Escape Ray & 2D Avoiding Paths -/

section ConvexDiscPaths

/-- Rescale an `EmbeddedDisc2D` by `r ∈ (0, 1]` so its closed `.disc` equals
`D.φ '' Metric.closedBall (0 : Euc 2) r`. -/
def sub24_embeddedDisc2D_rescale (D : EmbeddedDisc2D) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    EmbeddedDisc2D where
  φ := fun u => D.φ (r • u)
  φ_inv := fun y => r⁻¹ • D.φ_inv y
  openImg := D.openImg ∩ D.φ_inv ⁻¹' Metric.ball (0 : Euc 2) (2 * r)
  isOpen_img := D.cd_inv.continuousOn.isOpen_inter_preimage D.isOpen_img Metric.isOpen_ball
  cd_φ := D.cd_φ.comp (contDiff_id.const_smul r).contDiffOn fun u hu => by
    rw [mem_ball_zero_iff] at hu ⊢
    rw [norm_smul, Real.norm_of_nonneg hr0.le]
    nlinarith
  cd_inv := (contDiff_id.const_smul r⁻¹).comp_contDiffOn (D.cd_inv.mono Set.inter_subset_left)
  maps_to := by
    ext y; constructor
    · rintro ⟨u, hu, rfl⟩
      have hru2 : r • u ∈ Metric.ball (0 : Euc 2) 2 := by
        rw [mem_ball_zero_iff] at hu ⊢
        rw [norm_smul, Real.norm_of_nonneg hr0.le]; nlinarith
      refine ⟨D.maps_to ▸ ⟨r • u, hru2, rfl⟩, ?_⟩
      change D.φ_inv (D.φ (r • u)) ∈ Metric.ball (0 : Euc 2) (2 * r)
      rw [D.left_inv _ hru2, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le]
      rw [mem_ball_zero_iff] at hu; nlinarith
    · rintro ⟨hyO, hyB⟩
      have h1 : ‖D.φ_inv y‖ < 2 * r := mem_ball_zero_iff.mp hyB
      refine ⟨r⁻¹ • D.φ_inv y, ?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le),
          inv_mul_lt_iff₀ hr0]
        linarith
      · change D.φ (r • (r⁻¹ • D.φ_inv y)) = y
        rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul, D.right_inv y hyO]
  left_inv := fun u hu => by
    have hru2 : r • u ∈ Metric.ball (0 : Euc 2) 2 := by
      rw [mem_ball_zero_iff] at hu ⊢
      rw [norm_smul, Real.norm_of_nonneg hr0.le]; nlinarith
    rw [D.left_inv _ hru2, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
  right_inv := fun y hy => by
    rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul, D.right_inv y hy.1]

lemma sub24_embeddedDisc2D_rescale_disc (D : EmbeddedDisc2D) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (sub24_embeddedDisc2D_rescale D hr0 hr1).disc = D.φ '' Metric.closedBall (0 : Euc 2) r := by
  ext y; constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨r • u, ?_, rfl⟩
    rw [mem_closedBall_zero_iff] at hu ⊢
    rw [norm_smul, Real.norm_of_nonneg hr0.le]; nlinarith
  · rintro ⟨v, hv, rfl⟩
    refine ⟨r⁻¹ • v, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff] at hv ⊢
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le), inv_mul_le_iff₀ hr0]
      linarith
    · change D.φ (r • (r⁻¹ • v)) = D.φ v
      rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]

/-- Continuous concatenation of two paths `γ₁, γ₂ : C(unitInterval, Euc 2)` with `γ₁ 1 = γ₂ 0`. -/
lemma sub24_path_concat {γ₁ γ₂ : C(unitInterval, Euc 2)} (hjoin : γ₁ 1 = γ₂ 0) :
    ∃ γ : C(unitInterval, Euc 2),
      γ 0 = γ₁ 0 ∧ γ 1 = γ₂ 1 ∧
      ∀ t : unitInterval, γ t ∈ Set.range γ₁ ∪ Set.range γ₂ := by
  let p1 : Path (γ₁ 0) (γ₁ 1) := ⟨γ₁, rfl, rfl⟩
  let p2 : Path (γ₁ 1) (γ₂ 1) := ⟨γ₂, hjoin.symm, rfl⟩
  let p := p1.trans p2
  refine ⟨p.toContinuousMap, p.source, p.target, fun t => ?_⟩
  change p t ∈ Set.range γ₁ ∪ Set.range γ₂
  rw [Path.trans_apply]
  split_ifs
  · exact Or.inl ⟨⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩, rfl⟩
  · exact Or.inr ⟨⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.2]⟩, rfl⟩

/-- Reversal of a continuous path on `unitInterval`. -/
lemma sub24_path_symm (γ : C(unitInterval, Euc 2)) :
    ∃ γ' : C(unitInterval, Euc 2),
      γ' 0 = γ 1 ∧ γ' 1 = γ 0 ∧
      ∀ t : unitInterval, γ' t ∈ Set.range γ := by
  let p : Path (γ 0) (γ 1) := ⟨γ, rfl, rfl⟩
  refine ⟨p.symm.toContinuousMap, p.symm.source, p.symm.target, fun t => ?_⟩
  exact ⟨unitInterval.symm t, rfl⟩

/-- Nearest-point straight-line escape from any `w₀ ∈ closedBall 0 r_ring \ S_w` to `sphere 0 r_ring`
avoiding compact convex `S_w ⊆ closedBall 0 r_box` (`0 < r_box < r_ring`). -/
lemma sub24_convex_escape_to_sphere {r_box r_ring : ℝ}
    (hrbox0 : 0 < r_box) (hrlt : r_box < r_ring)
    {S_w : Set (Euc 2)} (hSw_cpt : IsCompact S_w) (hSw_ne : S_w.Nonempty)
    (hSw_conv : Convex ℝ S_w) (_hSw_sub : S_w ⊆ Metric.closedBall (0 : Euc 2) r_box)
    {w₀ : Euc 2} (hw₀_le : ‖w₀‖ ≤ r_ring) (hw₀_not : w₀ ∉ S_w) :
    ∃ γ : C(unitInterval, Euc 2),
      γ 0 = w₀ ∧ ‖γ 1‖ = r_ring ∧
      ∀ t : unitInterval, ‖γ t‖ ≤ r_ring ∧ γ t ∉ S_w := by
  obtain ⟨w_p, hwp_mem, hwp_min⟩ :=
    hSw_cpt.exists_isMinOn hSw_ne (continuous_const.dist continuous_id).continuousOn
  let d : Euc 2 := w₀ - w_p
  have hd_ne : d ≠ 0 := fun h => hw₀_not ((sub_eq_zero.mp h).symm ▸ hwp_mem)
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  have ha_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos hd_pos
  have hinner_le : ∀ w ∈ S_w, @inner ℝ (Euc 2) _ d (w - w_p) ≤ 0 := by
    intro w hw
    by_contra hgt; push Not at hgt
    let v : Euc 2 := w - w_p
    let ε : ℝ := min 1 (@inner ℝ (Euc 2) _ d v / (‖v‖ ^ 2 + 1))
    have hε0 : 0 < ε := lt_min zero_lt_one (div_pos hgt (by positivity))
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hε_le : ε ≤ @inner ℝ (Euc 2) _ d v / (‖v‖ ^ 2 + 1) := min_le_right _ _
    let w_ε : Euc 2 := (1 - ε) • w_p + ε • w
    have hwε_mem : w_ε ∈ S_w := hSw_conv hwp_mem hw (by linarith) hε0.le (by ring)
    have hsub : w₀ - w_ε = d - ε • v := by dsimp only [w_ε, d, v]; module
    have hnsq : ‖w₀ - w_ε‖ ^ 2 = ‖d‖ ^ 2 - 2 * ε * @inner ℝ (Euc 2) _ d v + ε ^ 2 * ‖v‖ ^ 2 := by
      rw [hsub, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hε0.le]
      ring
    have hmul : ε * (‖v‖ ^ 2 + 1) ≤ @inner ℝ (Euc 2) _ d v :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < ‖v‖ ^ 2 + 1)).mp hε_le
    have hlt_sq : ‖w₀ - w_ε‖ ^ 2 < ‖d‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
    have hlt_d : dist w₀ w_ε < dist w₀ w_p := by
      rw [dist_eq_norm, dist_eq_norm]
      nlinarith [norm_nonneg (w₀ - w_ε), norm_nonneg d]
    exact (not_lt_of_ge (hwp_min hwε_mem)) hlt_d
  have hray_avoid : ∀ t : ℝ, 0 ≤ t → w₀ + t • d ∉ S_w := by
    intro t ht hmem
    have hle := hinner_le (w₀ + t • d) hmem
    have hsub : w₀ + t • d - w_p = (1 + t) • d := by dsimp only [d]; module
    rw [hsub, inner_smul_right, real_inner_self_eq_norm_sq] at hle
    nlinarith
  let b : ℝ := @inner ℝ (Euc 2) _ w₀ d
  let a : ℝ := ‖d‖ ^ 2
  let c : ℝ := r_ring ^ 2 - ‖w₀‖ ^ 2
  have hc0 : 0 ≤ c := by dsimp only [c]; nlinarith [norm_nonneg w₀]
  have hD0 : 0 ≤ b ^ 2 + a * c := by nlinarith [sq_nonneg b]
  let t₁ : ℝ := (-b + Real.sqrt (b ^ 2 + a * c)) / a
  have ht₁0 : 0 ≤ t₁ := by
    dsimp only [t₁]
    refine div_nonneg ?_ ha_pos.le
    have h1 : b ≤ |b| := le_abs_self b
    have h2 : |b| = Real.sqrt (b ^ 2) := (Real.sqrt_sq_eq_abs b).symm
    have h3 : Real.sqrt (b ^ 2) ≤ Real.sqrt (b ^ 2 + a * c) :=
      Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have hnorm1 : ‖w₀ + t₁ • d‖ = r_ring := by
    have hsq : ‖w₀ + t₁ • d‖ ^ 2 = r_ring ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht₁0]
      have hsr : Real.sqrt (b ^ 2 + a * c) ^ 2 = b ^ 2 + a * c := Real.sq_sqrt hD0
      change ‖w₀‖ ^ 2 + 2 * (t₁ * b) + (t₁ * ‖d‖) ^ 2 = r_ring ^ 2
      have hEq : ‖w₀‖ ^ 2 + 2 * (t₁ * b) + (t₁ * ‖d‖) ^ 2 =
          ‖w₀‖ ^ 2 + 2 * b * t₁ + a * t₁ ^ 2 := by dsimp only [a]; ring
      rw [hEq]
      dsimp only [t₁]
      have ha_ne : a ≠ 0 := ha_pos.ne'
      have hquad : 2 * b * ((-b + Real.sqrt (b ^ 2 + a * c)) / a) +
          a * ((-b + Real.sqrt (b ^ 2 + a * c)) / a) ^ 2 = c := by
        field_simp [ha_ne]
        nlinarith [hsr]
      rw [add_assoc, hquad]; dsimp only [c]; ring
    nlinarith [norm_nonneg (w₀ + t₁ • d), hrbox0, hrlt]
  let γ : C(unitInterval, Euc 2) :=
    ⟨fun s => w₀ + ((s : ℝ) * t₁) • d,
      continuous_const.add (((continuous_subtype_val.mul continuous_const)).smul continuous_const)⟩
  refine ⟨γ, by simp [γ], by simpa [γ] using hnorm1, fun s => ⟨?_, ?_⟩⟩
  · have hconv : w₀ + ((s : ℝ) * t₁) • d = (1 - (s : ℝ)) • w₀ + (s : ℝ) • (w₀ + t₁ • d) := by module
    change ‖w₀ + ((s : ℝ) * t₁) • d‖ ≤ r_ring
    rw [hconv]
    calc ‖(1 - (s : ℝ)) • w₀ + (s : ℝ) • (w₀ + t₁ • d)‖
        ≤ ‖(1 - (s : ℝ)) • w₀‖ + ‖(s : ℝ) • (w₀ + t₁ • d)‖ := norm_add_le _ _
      _ = (1 - (s : ℝ)) * ‖w₀‖ + (s : ℝ) * ‖w₀ + t₁ • d‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [s.2.2]),
            Real.norm_of_nonneg s.2.1]
      _ ≤ (1 - (s : ℝ)) * r_ring + (s : ℝ) * r_ring := by
          rw [hnorm1]; nlinarith [s.2.1, s.2.2]
      _ = r_ring := by ring
  · exact hray_avoid ((s : ℝ) * t₁) (mul_nonneg s.2.1 ht₁0)

/-- **2D Path Avoiding Puncture Balls AND a Convex Subset Inside an Embedded Disc**:
Joins any `a, b ∈ OpenD2` outside all `g` puncture balls and outside `D_body.φ '' S_w`
by a continuous path in `OpenD2` avoiding all puncture balls and `D_body.φ '' S_w`! -/
theorem sub24_path_avoiding_balls_and_convex_in_disc {g : ℕ}
    (c : Fin g → Euc 2) (ρ : Fin g → ℝ)
    (hρ0 : ∀ j, 0 < ρ j)
    (hin : ∀ j, ‖c j‖ + ρ j < 1)
    (hgap : Pairwise fun i j => ρ i + ρ j < ‖c i - c j‖)
    (D_body : EmbeddedDisc2D) {r_box r_ring : ℝ}
    (hrbox0 : 0 < r_box) (hrlt : r_box < r_ring) (hrring1 : r_ring < 1)
    {S_w : Set (Euc 2)} (hSw_cpt : IsCompact S_w) (hSw_conv : Convex ℝ S_w)
    (hSw_sub : S_w ⊆ Metric.closedBall (0 : Euc 2) r_box)
    (hRing_sub : D_body.φ '' Metric.closedBall (0 : Euc 2) r_ring ⊆ OpenD2)
    (hRing_disj : ∀ j : Fin g,
      Disjoint (D_body.φ '' Metric.closedBall (0 : Euc 2) r_ring) (Metric.closedBall (c j) (ρ j)))
    {a b : Euc 2}
    (ha1 : ‖a‖ < 1) (hb1 : ‖b‖ < 1)
    (ha_out : ∀ j, ρ j < ‖a - c j‖) (hb_out : ∀ j, ρ j < ‖b - c j‖)
    (ha_notS : a ∉ D_body.φ '' S_w) (hb_notS : b ∉ D_body.φ '' S_w) :
    ∃ α : C(unitInterval, Euc 2),
      α 0 = a ∧ α 1 = b ∧
      ∀ t : unitInterval, ‖α t‖ < 1 ∧ (∀ j, ρ j < ‖α t - c j‖) ∧ α t ∉ D_body.φ '' S_w := by
  classical
  by_cases hSw_ne : S_w.Nonempty
  · let D_box : EmbeddedDisc2D := sub24_embeddedDisc2D_rescale D_body hrbox0 (hrlt.trans hrring1).le
    have hDbox_eq : D_box.disc = D_body.φ '' Metric.closedBall (0 : Euc 2) r_box :=
      sub24_embeddedDisc2D_rescale_disc D_body hrbox0 (hrlt.trans hrring1).le
    have hDbox_sub_ring : D_box.disc ⊆ D_body.φ '' Metric.closedBall (0 : Euc 2) r_ring := by
      rw [hDbox_eq]; exact Set.image_mono (Metric.closedBall_subset_closedBall hrlt.le)
    have hPush_out : ∀ u : Euc 2, ‖u‖ < 1 → (∀ j, ρ j < ‖u - c j‖) → u ∉ D_body.φ '' S_w →
        ∃ (u' : Euc 2) (γ : C(unitInterval, Euc 2)),
          γ 0 = u ∧ γ 1 = u' ∧ u' ∉ D_box.disc ∧
          ∀ t : unitInterval, ‖γ t‖ < 1 ∧ (∀ j, ρ j < ‖γ t - c j‖) ∧ γ t ∉ D_body.φ '' S_w := by
      intro u hu1 hu_out hu_notS
      by_cases huB : u ∈ D_box.disc
      · rw [hDbox_eq] at huB
        rcases huB with ⟨w₀, hw₀_box, rfl⟩
        have hw₀_le : ‖w₀‖ ≤ r_ring := (mem_closedBall_zero_iff.mp hw₀_box).trans hrlt.le
        have hw₀_not : w₀ ∉ S_w := fun h => hu_notS ⟨w₀, h, rfl⟩
        obtain ⟨γ_w, hγ0, hγ1, hγ_ok⟩ :=
          sub24_convex_escape_to_sphere hrbox0 hrlt hSw_cpt hSw_ne hSw_conv hSw_sub hw₀_le hw₀_not
        have hγ_ball2 : ∀ t : unitInterval, γ_w t ∈ Metric.ball (0 : Euc 2) 2 := fun t =>
          mem_ball_zero_iff.mpr (by linarith [(hγ_ok t).1])
        let γ : C(unitInterval, Euc 2) :=
          ⟨fun t => D_body.φ (γ_w t),
            D_body.cd_φ.continuousOn.comp_continuous γ_w.continuous hγ_ball2⟩
        refine ⟨D_body.φ (γ_w 1), γ, by simp [γ, hγ0], rfl, ?_, fun t => ?_⟩
        · rw [hDbox_eq]; rintro ⟨w, hw, hEq⟩
          have hw2 : w ∈ Metric.ball (0 : Euc 2) 2 :=
            mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])
          have hweq : w = γ_w 1 := by
            have := congrArg D_body.φ_inv hEq
            rwa [D_body.left_inv w hw2, D_body.left_inv (γ_w 1) (hγ_ball2 1)] at this
          have hw_le : ‖w‖ ≤ r_box := mem_closedBall_zero_iff.mp hw
          rw [hweq, hγ1] at hw_le; linarith
        · have hmem_ring : γ t ∈ D_body.φ '' Metric.closedBall (0 : Euc 2) r_ring :=
            ⟨γ_w t, mem_closedBall_zero_iff.mpr (hγ_ok t).1, rfl⟩
          refine ⟨mem_ball_zero_iff.mp (hRing_sub hmem_ring), fun j => ?_, ?_⟩
          · by_contra hle; push Not at hle
            exact Set.disjoint_left.mp (hRing_disj j) hmem_ring (by rwa [Metric.mem_closedBall, dist_eq_norm])
          · rintro ⟨w, hw, hEq⟩
            have hw2 : w ∈ Metric.ball (0 : Euc 2) 2 :=
              mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp (hSw_sub hw)])
            have hweq : w = γ_w t := by
              have := congrArg D_body.φ_inv hEq
              change D_body.φ_inv (D_body.φ w) = D_body.φ_inv (D_body.φ (γ_w t)) at this
              rwa [D_body.left_inv w hw2, D_body.left_inv (γ_w t) (hγ_ball2 t)] at this
            exact (hγ_ok t).2 (hweq ▸ hw)
      · exact ⟨u, ContinuousMap.const unitInterval u, rfl, rfl, huB,
          fun _ => ⟨hu1, hu_out, hu_notS⟩⟩
    obtain ⟨a', γ_a, hγa0, hγa1, ha'_notB, hγa_ok⟩ := hPush_out a ha1 ha_out ha_notS
    obtain ⟨b', γ_b, hγb0, hγb1, hb'_notB, hγb_ok⟩ := hPush_out b hb1 hb_out hb_notS
    have ha'_ok := hγa1 ▸ hγa_ok 1
    have hb'_ok := hγb1 ▸ hγb_ok 1
    have hMid : ∃ γ_m : C(unitInterval, Euc 2),
        γ_m 0 = a' ∧ γ_m 1 = b' ∧
        ∀ t : unitInterval, ‖γ_m t‖ < 1 ∧ (∀ j, ρ j < ‖γ_m t - c j‖) ∧ γ_m t ∉ D_body.φ '' S_w := by
      by_cases hab' : a' = b'
      · subst hab'
        exact ⟨ContinuousMap.const unitInterval a', rfl, rfl, fun _ => ha'_ok⟩
      · let D_all : Fin (g + 1) → EmbeddedDisc2D :=
          Fin.snoc (fun j => EmbeddedDisc2D.ofRoundBall (c j) (hρ0 j)) D_box
        have hD_round : ∀ j : Fin g,
            (EmbeddedDisc2D.ofRoundBall (c j) (hρ0 j)).disc = Metric.closedBall (c j) (ρ j) := fun j => by
          ext y; constructor
          · rintro ⟨u, hu, rfl⟩
            change c j + ρ j • u ∈ Metric.closedBall (c j) (ρ j)
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (hρ0 j).le]
            nlinarith [mem_closedBall_zero_iff.mp hu, hρ0 j]
          · intro hy
            rw [Metric.mem_closedBall, dist_eq_norm] at hy
            refine ⟨(ρ j)⁻¹ • (y - c j), ?_, ?_⟩
            · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hρ0 j).le),
                inv_mul_le_iff₀ (hρ0 j)]
              linarith
            · change c j + ρ j • ((ρ j)⁻¹ • (y - c j)) = y
              rw [smul_smul, mul_inv_cancel₀ (hρ0 j).ne', one_smul, add_sub_cancel]
        have hD_sub : ∀ r : Fin (g + 1), (D_all r).disc ⊆ OpenD2 := fun r =>
          Fin.lastCases
            (by simpa [D_all] using hDbox_sub_ring.trans hRing_sub)
            (fun j => by
              simp only [D_all, Fin.snoc_castSucc, hD_round]
              intro y hy
              rw [mem_ball_zero_iff]
              have htri := norm_add_le (c j) (y - c j)
              rw [add_sub_cancel] at htri
              rw [Metric.mem_closedBall, dist_eq_norm] at hy
              linarith [hin j]) r
        have hD_pw : Pairwise fun r₁ r₂ : Fin (g + 1) => Disjoint (D_all r₁).disc (D_all r₂).disc := by
          intro r₁ r₂
          refine Fin.lastCases ?_ (fun j₁ => Fin.lastCases ?_ (fun j₂ => ?_) r₂) r₁
          · refine Fin.lastCases (fun h => False.elim (h rfl)) (fun j₂ _ => ?_) r₂
            simp only [D_all, Fin.snoc_last, Fin.snoc_castSucc, hD_round]
            exact (hRing_disj j₂).mono_left hDbox_sub_ring
          · intro _
            simp only [D_all, Fin.snoc_last, Fin.snoc_castSucc, hD_round]
            exact ((hRing_disj j₁).mono_left hDbox_sub_ring).symm
          · intro hne
            simp only [D_all, Fin.snoc_castSucc, hD_round]
            rw [Set.disjoint_left]; intro y hy1 hy2
            rw [Metric.mem_closedBall, dist_eq_norm] at hy1 hy2
            have htri := norm_add_le (y - c j₂) (c j₁ - y)
            rw [show (y - c j₂) + (c j₁ - y) = c j₁ - c j₂ by abel, norm_sub_rev (c j₁) y] at htri
            linarith [hgap (show j₁ ≠ j₂ from fun h => hne (congrArg Fin.castSucc h))]
        have hD_ab : ∀ r : Fin (g + 1), a' ∉ (D_all r).disc ∧ b' ∉ (D_all r).disc := fun r =>
          Fin.lastCases
            (by simpa [D_all] using ⟨ha'_notB, hb'_notB⟩)
            (fun j => by
              simp only [D_all, Fin.snoc_castSucc, hD_round, Metric.mem_closedBall, dist_eq_norm]
              exact ⟨not_le_of_gt (ha'_ok.2.1 j), not_le_of_gt (hb'_ok.2.1 j)⟩) r
        obtain ⟨Ψ, y_arc, δ, hδ0, hΨ_cd, _, _, hΨ_a, hΨ_b, hΨ_strip⟩ :=
          exists_arc_avoiding_disjoint_closedDiscs_openD2 a' b' hab'
            (mem_ball_zero_iff.mpr ha'_ok.1) (mem_ball_zero_iff.mpr hb'_ok.1)
            Set.finite_empty (Set.notMem_empty a') (Set.notMem_empty b')
            D_all hD_sub hD_pw hD_ab (fun _ => Set.disjoint_empty _)
        let seg : unitInterval → Euc 2 := fun t =>
          WithLp.toLp 2 ![-(1 / 4 : ℝ) + (t : ℝ) / 2, y_arc]
        have hseg_cont : Continuous seg := by
          have h1 : Continuous (fun t : unitInterval => (![-(1 / 4 : ℝ) + (t : ℝ) / 2, y_arc] : Fin 2 → ℝ)) := by
            rw [continuous_pi_iff]; intro k; fin_cases k
            · exact continuous_const.add (continuous_subtype_val.div_const 2)
            · exact continuous_const
          exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp h1
        let γ_m : C(unitInterval, Euc 2) := ⟨fun t => Ψ (seg t), hΨ_cd.continuous.comp hseg_cont⟩
        refine ⟨γ_m, ?_, ?_, fun t => ?_⟩
        · change Ψ (seg 0) = a'
          have h0 : seg 0 = WithLp.toLp 2 ![-(1 / 4 : ℝ), y_arc] := by
            ext k; fin_cases k <;> simp [seg]
          rw [h0, hΨ_a]
        · change Ψ (seg 1) = b'
          have h1 : seg 1 = WithLp.toLp 2 ![(1 / 4 : ℝ), y_arc] := by
            ext k; fin_cases k
            · change -(1 / 4 : ℝ) + (1 : ℝ) / 2 = 1 / 4; norm_num
            · rfl
          rw [h1, hΨ_b]
        · have hs0 : |(seg t) 0| ≤ 1 / 4 + δ := by
            change |-(1 / 4 : ℝ) + (t : ℝ) / 2| ≤ 1 / 4 + δ
            rw [abs_le]; constructor <;> linarith [t.2.1, t.2.2]
          have hs1 : |(seg t) 1 - y_arc| ≤ δ := by
            change |y_arc - y_arc| ≤ δ; rw [sub_self, abs_zero]; exact hδ0.le
          have hst := hΨ_strip (seg t) hs0 hs1
          refine ⟨mem_ball_zero_iff.mp hst.1, fun j => ?_, ?_⟩
          · have hnj := hst.2.2 (Fin.castSucc j)
            simp only [D_all, Fin.snoc_castSucc, hD_round, Metric.mem_closedBall, dist_eq_norm,
              not_le] at hnj
            exact hnj
          · have hnb := hst.2.2 (Fin.last g)
            simp only [D_all, Fin.snoc_last, hDbox_eq] at hnb
            exact fun h => hnb (Set.image_mono hSw_sub h)
    obtain ⟨γ_m, hγm0, hγm1, hγm_ok⟩ := hMid
    obtain ⟨γ_b', hγb'0, hγb'1, hγb'_rng⟩ := sub24_path_symm γ_b
    obtain ⟨γ_12, h12_0, h12_1, h12_rng⟩ := sub24_path_concat (hγa1.trans hγm0.symm)
    obtain ⟨γ_all, hall_0, hall_1, hall_rng⟩ := sub24_path_concat (h12_1.trans (hγm1.trans (hγb1.symm.trans hγb'0.symm)))
    refine ⟨γ_all, hall_0.trans (h12_0.trans hγa0), hall_1.trans (hγb'1.trans hγb0), fun t => ?_⟩
    rcases hall_rng t with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [← hs]
      rcases h12_rng s with ⟨u, hu⟩ | ⟨u, hu⟩
      · exact hu ▸ hγa_ok u
      · exact hu ▸ hγm_ok u
    · rw [← hs]
      rcases hγb'_rng s with ⟨u, hu⟩
      exact hu ▸ hγb_ok u
  · rw [Set.not_nonempty_iff_eq_empty] at hSw_ne
    obtain ⟨α, hα0, hα1, hα_ok⟩ :=
      s32c_puncturedDisk_path_avoiding_balls hρ0 hin hgap ha1 hb1 ha_out hb_out
    exact ⟨α, hα0, hα1, fun t => ⟨(hα_ok t).1, (hα_ok t).2, by simp [hSw_ne]⟩⟩

end ConvexDiscPaths

/-! ## Section 2: Generalized Path-Based Stage-1 Base Meridian-Cap Builder (`Φ = id`) -/

section GeneralizedBaseMeridianCap

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 1200000 in
/-- **Generalized Path-Based Stage-1 Base Meridian-Cap Builder (`sub24_stage1_base_meridian_cap_of_path`)**:
Works directly on the raw base chart `F := (S1.B.base l).F (S1.ρ l)` (NO `ownProbe` / graph-shear `Φ`)
with ANY closed bad base set `B_extra ⊆ Euc 2` avoided by `sph_l.sphere.core` and ANY continuous
path `α` from `u₀` to `sph_l.x_hit.1` staying in `OpenD2 \ (B_extra ∪ ⋃ j, closedBall u_j δ_j)`.
Produces a meridian cap `D_base` avoiding `K_ext ∪ (S1.T l).stage.toThickened.thickening` inside `U_shell`
(reusable in BOTH Pass 2A and Pass 2B!). -/
theorem sub24_stage1_base_meridian_cap_of_path
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (sph_l : S24CRound1SphereOne Qv hLift S1 l ∅)
    {B_extra : Set (Euc 2)} (hBex_cl : IsClosed B_extra)
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range sph_l.sphere.core) K_ext)
    (hSph_shell : Set.range sph_l.sphere.core ⊆ U_shell)
    (hBex_miss_sph : Disjoint
      ((S1.B.base l).F (S1.ρ l) '' (euc2ProdToEuc4 ''
        (({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖} ∩ B_extra) ×ˢ
          Metric.closedBall (0 : Euc 2) 1)))
      (Set.range sph_l.sphere.core))
    (hBase_avoid : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖) →
      u ∉ B_extra →
      ∀ v : ClosedD2, (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∉ K_ext)
    (hRet_shell : S1.B.swarmRetainedBase S1.ρ l ⊆ U_shell)
    {u₀ : Euc 2} (α : C(unitInterval, Euc 2))
    (hα0 : α 0 = u₀) (hα1 : α 1 = sph_l.x_hit.1)
    (hα_good : ∀ t : unitInterval, ‖α t‖ < 1 ∧
      (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖α t - (S1.C l).u j‖) ∧
      α t ∉ B_extra) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ D_base : C(ClosedD2, M),
          (∀ z : BoundaryS1, D_base (boundaryS1ToD2 z) =
            (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u₀, (1 + ε) • z.1))) ∧
          Disjoint (Set.range D_base) (K_ext ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_base ⊆ U_shell := by
  let F := (S1.B.base l).F (S1.ρ l)
  let UF := (S1.B.base l).UF (S1.ρ l)
  have hOK := (S1.B.base l).chartOK (S1.ρ l)
  let A_ret : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖}
  have hAret_cl : IsClosed A_ret := by
    have hEq : A_ret = {u : Euc 2 | ‖u‖ ≤ 1} ∩
        ⋂ j : Fin (S1.C l).g, {u : Euc 2 | (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖} := by
      ext u; simp [A_ret]
    rw [hEq]; exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_iInter fun j => isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hAret_cpt : IsCompact A_ret :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hAret_cl fun _ hu => mem_closedBall_zero_iff.mpr hu.1
  let K_ret : Set Euc4 := euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKret_handle : K_ret = handleToEuc4 ''
      {p : StandardHandle | ∀ j, (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖} := by
    ext z; constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, huret⟩, hv⟩, rfl⟩
      exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), huret, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1.1, p.2.1), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp⟩, p.2.2⟩, rfl⟩
  have hF_ret : F '' K_ret = S1.B.swarmRetainedBase S1.ρ l := by rw [hKret_handle]; rfl
  have hKret_UF : K_ret ⊆ UF := by rw [hKret_handle]; exact hOK.2.2.2.1
  have hKret_inj : Set.InjOn F K_ret := by rw [hKret_handle]; exact hOK.2.2.2.2.1
  let K_tor : Set M := ⋃ j : Fin (S1.C l).g, (S1.t l).torusMap j '' modelPuncturedTorus4D
  have hKtor_cl : IsClosed K_tor := isClosed_iUnion_of_finite fun j =>
    (SwarmV5.swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((S1.t l).htor_cd j).continuousOn.mono ((S1.t l).htor_dom j))).isClosed
  have hSph_cl : IsClosed (Set.range sph_l.sphere.core) :=
    (isCompact_range sph_l.sphere.core.continuous).isClosed
  have hSph_disj_Ktor : Disjoint (Set.range sph_l.sphere.core) K_tor :=
    disjoint_iUnion_right.mpr fun j => sph_l.clear_stage1Tor l j
  have hF_bdy_out : ∀ (u : Euc 2) (v : Euc 2), ‖u‖ = 1 → ‖v‖ ≤ 1 →
      F (euc2ProdToEuc4 (u, v)) ∉ Set.range sph_l.sphere.core := fun u v hu1 hv => by
    have h2 : (1 / 2 : ℝ) • u ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num), hu1]; norm_num
    let p_col : outerCollarAnnulus :=
      ⟨(⟨(1 / 2 : ℝ) • u, h2⟩, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), by
        change (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℝ) • u‖
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu1]; norm_num⟩
    have hcol_eq : (Qv.Q.S.outerCollar l).collarMap p_col = F (euc2ProdToEuc4 (u, v)) := by
      rw [(S1.B.base l).closed_inward_match (S1.ρ l) (S1.B.a_room l).2 p_col (by
        change ‖(1 / 2 : ℝ) • u‖ ≤ 1 / 2
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu1]; norm_num)]
      congr 1; ext i; fin_cases i <;> simp [euc2ProdToEuc4, p_col, smul_smul]
    rw [← hcol_eq]; exact fun hS => Set.disjoint_left.mp (sph_l.clear_outerCollar l) hS ⟨p_col, rfl⟩
  have hF_seam_out : ∀ (j : Fin (S1.C l).g) (u v : Euc 2), u ∈ A_ret →
      ‖u - (S1.C l).u j‖ = (S1.δ l).1 j → ‖v‖ ≤ 1 →
      F (euc2ProdToEuc4 (u, v)) ∈ K_tor := fun j u v hu hdj hv => by
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    have hmem : F (euc2ProdToEuc4 (u, v)) ∈ F '' (handleToEuc4 ''
        {p : StandardHandle | ‖(p.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j}) :=
      ⟨euc2ProdToEuc4 (u, v), ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.1⟩,
        ⟨v, mem_closedBall_zero_iff.mpr hv⟩), hdj, rfl⟩, rfl⟩
    rw [← (S1.t l).hbase_inter_torus j] at hmem; exact hmem.2
  let B_bad : Set (Euc 2) :=
    {u ∈ A_ret | ‖u‖ = 1 ∨ (∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ = (S1.δ l).1 j) ∨ u ∈ B_extra}
  have hBbad_cl : IsClosed B_bad := by
    have hEq : B_bad = A_ret ∩ ({u : Euc 2 | ‖u‖ = 1} ∪
        ((⋃ j : Fin (S1.C l).g, {u : Euc 2 | ‖u - (S1.C l).u j‖ = (S1.δ l).1 j}) ∪ B_extra)) := by
      ext u; simp [B_bad]; tauto
    rw [hEq]
    exact hAret_cl.inter ((isClosed_eq continuous_norm continuous_const).union
      ((isClosed_iUnion_of_finite fun j =>
        isClosed_eq (continuous_id.sub continuous_const).norm continuous_const).union hBex_cl))
  have hBbad_cpt : IsCompact B_bad := hAret_cpt.of_isClosed_subset hBbad_cl fun _ h => h.1
  have hBbad_ne : B_bad.Nonempty := by
    refine ⟨torusBaseE0, ⟨⟨norm_torusBaseE0.le, fun j => ?_⟩, Or.inl norm_torusBaseE0⟩⟩
    have htri := norm_sub_norm_le torusBaseE0 ((S1.C l).u j)
    rw [norm_torusBaseE0] at htri
    linarith [(S1.C l).size_in (S1.δ l) j]
  let K_bad4 : Set Euc4 := euc2ProdToEuc4 '' (B_bad ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKbad4_cpt : IsCompact K_bad4 :=
    (hBbad_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  obtain ⟨r_b, hrb0, hrb_sub⟩ := hKbad4_cpt.exists_thickening_subset_open
    (hOK.2.1.continuousOn.isOpen_inter_preimage hOK.1 hSph_cl.isOpen_compl)
    (by
      rintro _ ⟨⟨u, v⟩, ⟨⟨huA, hbad⟩, hv⟩, rfl⟩
      refine ⟨hKret_UF ⟨(u, v), ⟨huA, hv⟩, rfl⟩, ?_⟩
      rcases hbad with h1 | ⟨j, hj⟩ | hBex
      · exact hF_bdy_out u v h1 (mem_closedBall_zero_iff.mp hv)
      · exact fun hS => Set.disjoint_left.mp hSph_disj_Ktor hS
          (hF_seam_out j u v huA hj (mem_closedBall_zero_iff.mp hv))
      · exact fun hS => Set.disjoint_left.mp hBex_miss_sph
          ⟨euc2ProdToEuc4 (u, v), ⟨(u, v), ⟨⟨huA, hBex⟩, hv⟩, rfl⟩, rfl⟩ hS)
  have hα_not_bad : ∀ t : unitInterval, α t ∉ B_bad := fun t ⟨_, hbad⟩ => by
    rcases hbad with h1 | ⟨j, hj⟩ | hBex
    · exact (hα_good t).1.ne h1
    · exact ((hα_good t).2.1 j).ne' hj
    · exact (hα_good t).2.2 hBex
  obtain ⟨t_m, _, ht_m⟩ := isCompact_univ.exists_isMinOn ⟨0, Set.mem_univ 0⟩
    ((Metric.continuous_infDist_pt B_bad).comp α.continuous).continuousOn
  have hdα0 : 0 < Metric.infDist (α t_m) B_bad :=
    (hBbad_cl.notMem_iff_infDist_pos hBbad_ne).mp (hα_not_bad t_m)
  let δ_s : ℝ := min (r_b / 2) (Metric.infDist (α t_m) B_bad / 2)
  have hδs0 : 0 < δ_s := lt_min (half_pos hrb0) (half_pos hdα0)
  let A_in : Set (Euc 2) := {u ∈ A_ret | δ_s ≤ Metric.infDist u B_bad}
  have hAin_cl : IsClosed A_in := hAret_cl.inter (isClosed_le continuous_const (Metric.continuous_infDist_pt B_bad))
  have hAin_cpt : IsCompact A_in := hAret_cpt.of_isClosed_subset hAin_cl fun _ h => h.1
  have hAin_sub : A_in ⊆ A_ret := fun _ h => h.1
  have hAin_strict : ∀ u ∈ A_in, ‖u‖ < 1 ∧
      (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖) ∧ u ∉ B_extra := fun u hu => by
    have hnb : u ∉ B_bad := (hBbad_cl.notMem_iff_infDist_pos hBbad_ne).mpr (lt_of_lt_of_le hδs0 hu.2)
    refine ⟨lt_of_le_of_ne hu.1.1 fun h => hnb ⟨hu.1, Or.inl h⟩,
      fun j => lt_of_le_of_ne (hu.1.2 j) fun h => hnb ⟨hu.1, Or.inr (Or.inl ⟨j, h.symm⟩)⟩,
      fun h => hnb ⟨hu.1, Or.inr (Or.inr h)⟩⟩
  have hAin_int : ∀ u ∈ A_ret, δ_s < Metric.infDist u B_bad → u ∈ interior A_in := fun u huA hgt => by
    let U_in : Set (Euc 2) :=
      {w : Euc 2 | ‖w‖ < 1 ∧ (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖w - (S1.C l).u j‖) ∧
        δ_s < Metric.infDist w B_bad}
    have hUin_open : IsOpen U_in := by
      have hEq : U_in = {w : Euc 2 | ‖w‖ < 1} ∩
          ((⋂ j : Fin (S1.C l).g, {w : Euc 2 | (S1.δ l).1 j < ‖w - (S1.C l).u j‖}) ∩
            {w : Euc 2 | δ_s < Metric.infDist w B_bad}) := by
        ext w; simp [U_in]
      rw [hEq]
      exact (isOpen_lt continuous_norm continuous_const).inter
        ((isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
          (isOpen_lt continuous_const (Metric.continuous_infDist_pt B_bad)))
    have hnb : u ∉ B_bad := (hBbad_cl.notMem_iff_infDist_pos hBbad_ne).mpr (hδs0.trans hgt)
    exact interior_maximal (s := A_in) (t := U_in)
      (fun w hw => ⟨⟨hw.1.le, fun j => (hw.2.1 j).le⟩, hw.2.2.le⟩) hUin_open
      ⟨lt_of_le_of_ne huA.1 fun h => hnb ⟨huA, Or.inl h⟩,
       fun j => lt_of_le_of_ne (huA.2 j) fun h => hnb ⟨huA, Or.inr (Or.inl ⟨j, h.symm⟩)⟩, hgt⟩
  have hAin_avoid : Disjoint (F '' (euc2ProdToEuc4 '' (A_in ×ˢ Metric.closedBall (0 : Euc 2) 1)))
      (K_ext ∪ K_tor) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩ (hKe | hKt)
    · have hs := hAin_strict u hu; exact hBase_avoid u hs.1 hs.2.1 hs.2.2 ⟨v, hv⟩ hKe
    · rcases Set.mem_iUnion.mp hKt with ⟨j, hj⟩
      have hs := hAin_strict u hu
      let p_uv : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu.1.1⟩, ⟨v, hv⟩)
      have hmem_both : F (euc2ProdToEuc4 (u, v)) ∈
          ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 ''
            {p : StandardHandle | ∀ m, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖})) ∩
          (S1.t l).torusMap j '' modelPuncturedTorus4D :=
        ⟨⟨handleToEuc4 p_uv, ⟨p_uv, hu.1.2, rfl⟩, rfl⟩, hj⟩
      rw [(S1.t l).hbase_inter_torus j] at hmem_both
      rcases hmem_both with ⟨_, ⟨q, hqj, rfl⟩, hqEq⟩
      have hqj' : ‖(q.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j := hqj
      have hq_ret : ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖(q.1 : Euc 2) - (S1.C l).u m‖ := fun m => by
        by_cases hmj : m = j
        · rw [hmj, hqj']
        · have htri := norm_sub_norm_le ((S1.C l).u j - (S1.C l).u m) ((S1.C l).u j - q.1.1)
          rw [show ((S1.C l).u j - (S1.C l).u m) - ((S1.C l).u j - q.1.1) = q.1.1 - (S1.C l).u m by abel,
            norm_sub_rev ((S1.C l).u j) q.1.1, hqj'] at htri
          linarith [(S1.C l).size_gap (S1.δ l) (Ne.symm hmj)]
      have hz_eq := hOK.2.2.2.2.1 ⟨q, hq_ret, rfl⟩
        ⟨p_uv, hu.1.2, rfl⟩ hqEq
      have hu_eq : (q.1 : Euc 2) = u := by
        have := congrArg (fun z => (euc4ToEuc2Prod z).1) hz_eq
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, p_uv] using this
      rw [hu_eq] at hqj'; linarith [hs.2.1 j]
  have hSph_miss_rim : Disjoint (Set.range sph_l.sphere.core)
      (F '' (euc2ProdToEuc4 '' ((A_ret \ A_in) ×ˢ Metric.closedBall (0 : Euc 2) 1))) := by
    rw [Set.disjoint_left]; rintro y hS ⟨_, ⟨⟨u, v⟩, ⟨⟨huA, hunot⟩, hv⟩, rfl⟩, hEq⟩
    have hlt : Metric.infDist u B_bad < δ_s := by
      by_contra hge; push Not at hge; exact hunot ⟨huA, hge⟩
    obtain ⟨ub, hub, hdu⟩ := hBbad_cpt.exists_infDist_eq_dist hBbad_ne u
    have hF_in_sph : F (euc2ProdToEuc4 (u, v)) ∈ Set.range sph_l.sphere.core := by
      change F (euc2ProdToEuc4 (u, v)) = y at hEq
      rwa [hEq]
    exact (hrb_sub (Metric.mem_thickening_iff.mpr
      ⟨euc2ProdToEuc4 (ub, v), ⟨(ub, v), ⟨hub, hv⟩, rfl⟩,
       (s24c_euc2Prod_dist_le u v ub v).trans_lt (by
        have hδrb : δ_s ≤ r_b / 2 := min_le_left _ _
        rw [dist_self, add_zero, ← hdu]; linarith)⟩)).2 hF_in_sph
  have hHit_eq : F (euc2ProdToEuc4 (sph_l.x_hit.1, 0)) = sph_l.sphere.core swarmContractionHitPole :=
    (s32c_baseF_zero_eq_whitney_core Qv hLift S1 l sph_l.x_hit).trans sph_l.hit_eq.symm
  have hHit_tr_raw : IsManifoldTransverseAt 4 (discCoreMap4D (Qv.Q.S.whitney l))
      (sphereLocalCoreMap4D sph_l.sphere swarmContractionHitPole)
      sph_l.x_hit.1 (sphereLocalCoord4D swarmContractionHitPole) := by
    refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient ?_).mp sph_l.hit_transv
    rw [discCoreMap4D_eq_core _ sph_l.x_hit, ← sph_l.hit_eq]
    change sph_l.sphere.core swarmContractionHitPole =
      sph_l.sphere.extMap (sphereLocalParam4D _ (sphereLocalCoord4D _), 0)
    rw [sphereLocalParam4D_sphereLocalCoord4D]
    exact (sph_l.sphere.extMap_eq _ ⟨0, mem_closedBall_self zero_le_one⟩).symm
  have hHit_tr : IsManifoldTransverseAt 4 (fun u : Euc 2 => F (euc2ProdToEuc4 (u, 0)))
      (sphereLocalCoreMap4D sph_l.sphere swarmContractionHitPole)
      sph_l.x_hit.1 (sphereLocalCoord4D swarmContractionHitPole) := fun hmeet => by
    have hev : (fun u : Euc 2 => F (euc2ProdToEuc4 (u, 0))) =ᶠ[𝓝 sph_l.x_hit.1]
        discCoreMap4D (Qv.Q.S.whitney l) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds sph_l.x_hit_open] with u hu
      rw [discCoreMap4D_eq_core _ ⟨u, Metric.ball_subset_closedBall hu⟩]
      exact s32c_baseF_zero_eq_whitney_core Qv hLift S1 l ⟨u, Metric.ball_subset_closedBall hu⟩
    have hraw_eq : discCoreMap4D (Qv.Q.S.whitney l) sph_l.x_hit.1 =
        F (euc2ProdToEuc4 (sph_l.x_hit.1, 0)) := by
      rw [discCoreMap4D_eq_core _ sph_l.x_hit, ← sph_l.hit_eq, hHit_eq]
    have hsp := hHit_tr_raw (hraw_eq.trans hmeet)
    change LinearMap.range _ ⊔ LinearMap.range _ = ⊤
    dsimp only
    rw [(hev.fun_comp _).fderiv_eq, ← hraw_eq]
    exact hsp
  have hHit_uniq : ∀ (y : SphereS2) (u : Euc 2), u ∈ A_ret →
      sph_l.sphere.core y = F (euc2ProdToEuc4 (u, 0)) → y = swarmContractionHitPole := fun y u hu hEq =>
    sph_l.hit_unique y ⟨⟨u, mem_closedBall_zero_iff.mpr hu.1⟩,
      (s32c_baseF_zero_eq_whitney_core Qv hLift S1 l ⟨u, mem_closedBall_zero_iff.mpr hu.1⟩).symm.trans hEq.symm⟩
  obtain ⟨ε_hit, hεhit0, hDhit⟩ :=
    s24c_chart_hit_meridian_cap_trim hOK.1 hOK.2.1 hOK.2.2.1 hAret_cpt hAin_cpt hAin_sub
      hKret_UF hKret_inj sph_l.sphere swarmContractionHitPole sph_l.x_hit.1
      (hAin_int sph_l.x_hit.1
        ⟨(mem_ball_zero_iff.mp sph_l.x_hit_open).le, fun j => (sph_l.x_hit_ret j).le⟩ (by
          have hle : Metric.infDist (α t_m) B_bad ≤ Metric.infDist (α 1) B_bad := ht_m (Set.mem_univ (1 : unitInterval))
          rw [hα1] at hle
          have hδle : δ_s ≤ Metric.infDist (α t_m) B_bad / 2 := min_le_right _ _
          linarith))
      hHit_eq hHit_uniq hHit_tr (hK_cl.union hKtor_cl) hU_open
      (Disjoint.union_right hSph_avoid hSph_disj_Ktor) hSph_shell hAin_avoid
      (Set.Subset.trans (Set.image_mono (Set.image_mono (Set.prod_mono_left hAin_sub)))
        (hF_ret.symm ▸ hRet_shell))
      hSph_miss_rim
  have hα_in_Ain : ∀ t : unitInterval, α t ∈ A_in := fun t =>
    ⟨⟨(hα_good t).1.le, fun j => ((hα_good t).2.1 j).le⟩, by
      have hle : Metric.infDist (α t_m) B_bad ≤ Metric.infDist (α t) B_bad := ht_m (Set.mem_univ t)
      have hδle : δ_s ≤ Metric.infDist (α t_m) B_bad / 2 := min_le_right _ _
      linarith⟩
  obtain ⟨ε₀, hε₀0, hD₀⟩ :=
    s24c_chart_slide_meridian_cap hOK.1 hOK.2.1 hOK.2.2.1 hAret_cpt hKret_UF hKret_inj
      α (fun t => hAin_sub (hα_in_Ain t)) (hK_cl.union hKtor_cl) hU_open
      (fun t v => Set.disjoint_left.mp hAin_avoid ⟨_, ⟨(α t, v.1), ⟨hα_in_Ain t, v.2⟩, rfl⟩, rfl⟩)
      (fun t v => hRet_shell (hF_ret ▸ ⟨_, ⟨(α t, v.1), ⟨hAin_sub (hα_in_Ain t), v.2⟩, rfl⟩, rfl⟩))
      hεhit0 (fun ε hε0 hεle => by
        obtain ⟨D, hb, hd, hs⟩ := hDhit ε hε0 hεle
        exact ⟨D, fun z => by rw [hb z, hα1], hd, hs⟩)
  refine ⟨ε₀, hε₀0, fun ε hε0 hεle => ?_⟩
  obtain ⟨D, hb, hd, hs⟩ := hD₀ ε hε0 hεle
  refine ⟨D, fun z => by rw [hb z, hα0], ?_, hs⟩
  refine hd.mono_right ?_
  rintro x (hKe | hS1)
  · exact Or.inl (Or.inl hKe)
  · rw [S1.stage1_thickening_eq l] at hS1
    rcases hS1 with hRet | hKt
    · exact Or.inr (hF_ret.symm ▸ hRet)
    · exact Or.inl (Or.inr hKt)

/-- **Convex-Embedded-Disc Corollary (`sub24_stage1_base_meridian_cap_avoid_convex`)**:
Directly combines `sub24_path_avoiding_balls_and_convex_in_disc` + `sub24_stage1_base_meridian_cap_of_path`
for any compact convex `S_w ⊆ closedBall 0 r_box` inside `D_body : EmbeddedDisc2D`! -/
theorem sub24_stage1_base_meridian_cap_avoid_convex
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (sph_l : S24CRound1SphereOne Qv hLift S1 l ∅)
    (D_body : EmbeddedDisc2D) {r_box r_ring : ℝ}
    (hrbox0 : 0 < r_box) (hrlt : r_box < r_ring) (hrring1 : r_ring < 1)
    {S_w : Set (Euc 2)} (hSw_cpt : IsCompact S_w) (hSw_conv : Convex ℝ S_w)
    (hSw_sub : S_w ⊆ Metric.closedBall (0 : Euc 2) r_box)
    (hRing_sub : D_body.φ '' Metric.closedBall (0 : Euc 2) r_ring ⊆ OpenD2)
    (hRing_disj : ∀ j : Fin (S1.C l).g,
      Disjoint (D_body.φ '' Metric.closedBall (0 : Euc 2) r_ring)
        (Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j)))
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range sph_l.sphere.core) K_ext)
    (hSph_shell : Set.range sph_l.sphere.core ⊆ U_shell)
    (hBex_miss_sph : Disjoint
      ((S1.B.base l).F (S1.ρ l) '' (euc2ProdToEuc4 ''
        (({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖} ∩
          (D_body.φ '' S_w)) ×ˢ Metric.closedBall (0 : Euc 2) 1)))
      (Set.range sph_l.sphere.core))
    (hBase_avoid : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖) →
      u ∉ D_body.φ '' S_w →
      ∀ v : ClosedD2, (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∉ K_ext)
    (hRet_shell : S1.B.swarmRetainedBase S1.ρ l ⊆ U_shell)
    (hx_notS : sph_l.x_hit.1 ∉ D_body.φ '' S_w)
    {u₀ : Euc 2} (hu₀_lt1 : ‖u₀‖ < 1)
    (hu₀_ret : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u₀ - (S1.C l).u j‖)
    (hu₀_notS : u₀ ∉ D_body.φ '' S_w) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ D_base : C(ClosedD2, M),
          (∀ z : BoundaryS1, D_base (boundaryS1ToD2 z) =
            (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u₀, (1 + ε) • z.1))) ∧
          Disjoint (Set.range D_base) (K_ext ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_base ⊆ U_shell := by
  have hBex_cl : IsClosed (D_body.φ '' S_w) :=
    (hSw_cpt.image_of_continuousOn (D_body.cd_φ.continuousOn.mono
      (hSw_sub.trans (Metric.closedBall_subset_ball (by linarith))))).isClosed
  obtain ⟨α, hα0, hα1, hα_good⟩ :=
    sub24_path_avoiding_balls_and_convex_in_disc (S1.C l).u (S1.δ l).1
      ((S1.C l).size_pos (S1.δ l)) ((S1.C l).size_in (S1.δ l)) ((S1.C l).size_gap (S1.δ l))
      D_body hrbox0 hrlt hrring1 hSw_cpt hSw_conv hSw_sub hRing_sub hRing_disj
      hu₀_lt1 (mem_ball_zero_iff.mp sph_l.x_hit_open) hu₀_ret sph_l.x_hit_ret hu₀_notS hx_notS
  exact sub24_stage1_base_meridian_cap_of_path Qv hLift S1 l sph_l hBex_cl hK_cl hU_open
    hSph_avoid hSph_shell hBex_miss_sph hBase_avoid hRet_shell α hα0 hα1 hα_good

end GeneralizedBaseMeridianCap

#print axioms sub24_convex_escape_to_sphere
#print axioms sub24_path_avoiding_balls_and_convex_in_disc
#print axioms sub24_stage1_base_meridian_cap_of_path
#print axioms sub24_stage1_base_meridian_cap_avoid_convex

end Poincare4DModern.Core
