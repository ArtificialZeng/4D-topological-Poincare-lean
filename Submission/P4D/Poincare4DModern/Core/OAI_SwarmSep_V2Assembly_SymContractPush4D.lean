import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_V2Assembly_SymPrepExt4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# V2Assembly — Full Exterior Symmetric Contraction with External Cap Push-Off
(`OAI_SwarmSep_V2Assembly_SymContractPush4D`)

Proves the complete BKKPR Ch. 17 symmetric-contraction + push-off theorem with arbitrary
fixed kept smooth caps `L_keep` (preserving `D'_t ∩ L_keep_q = ∅`!):

1. `v2Asm_flatFiber_pushOff_preSlide_diffeo`: composes an interior rigid-fiber slide `Φ_pre`
   (`r_in = 7/8, r_out = 15/16`) from `u₀` to `r₁ • torusAntiE0` (`r₁ < r_col'_s`) with
   `v2Asm_flatFiber_pushOff_diffeo` from `r₁ • torusAntiE0` across the collar, eliminating any
   dependency cycle between `γ₁` and `(r_thin, ρ₀)`.
2. `v2Asm_pushOff_singleCap_clean`: applies per-hit global diffeomorphisms `Φ i` on pairwise
   disjoint thinned interior balls via `SmoothCap4D.thinOnDisjointBalls` +
   `SmoothCap4D.replaceOnDisjointBalls`, then restores global self-transversality via
   `v2Asm_localBalls_selfTransverse` inside `V_room \ (Z_keep ∪ Δ_set ∪ K_D ∪ range b_D.map)`.
3. `v2Asm_symContract_with_pushOff_4d`: given ANY `S : SmoothModelSurfaceStage4D b` with caps
   `(C_A, C_B)` inside an open room `V_room`, fixed kept caps `L_keep`, and external caps `D`
   (disjoint from `L_keep` and `S.thickening`), produces a symmetrically contracted cap
   `Δ : SmoothCap4D b` inside `V_room` AND updated self-transverse caps `D' t` modified strictly
   inside `V_room \ ⋃ q, range (L_keep q).core` that are **completely core-disjoint from BOTH
   `range Δ.disc.framing` AND every `range (L_keep q).core`**!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

/-! ## Part 1 — Pre-Slid Flat-Fiber Push-Off Diffeomorphism -/

section PreSlidePushOff

/-- Pre-composes `v2Asm_flatFiber_pushOff_diffeo` (starting at `r₁ • torusAntiE0`, `r₁ < r_col_s`)
with a rigid flat-fiber slide `Φ_pre` (`r_in = 7/8, r_out = 15/16`) along `γ₁` from `u₀` to
`r₁ • torusAntiE0`, pushing the **entire** fiber `{C_self.disc.extMap (u₀, w) | ‖w‖ ≤ 1}` off `Δ_set`! -/
theorem v2Asm_flatFiber_pushOff_preSlide_diffeo
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus) (side : Bool)
    {b_s b_o : FramedDiskBoundary M K}
    (C_self : SmoothCap4D b_s) (C_other : SmoothCap4D b_o)
    {r_col_s Λ_s r_col_o Λ_o : ℝ}
    (hrcs_lo : 3 / 4 ≤ r_col_s) (hrcs_lt : r_col_s < 1)
    (hΛs0 : 0 < Λ_s) (hΛs1 : Λ_s ≤ 1 / 2)
    (hrco_lo : 3 / 4 ≤ r_col_o)
    (hΛo0 : 0 < Λ_o) (hΛo1 : Λ_o ≤ 1 / 2)
    (hCs_col : ∀ p : StandardHandle, r_col_s ≤ ‖(p.1 : Euc2)‖ →
      C_self.disc.framing p = S.torusMap j (extBasisModel4D side (collarLinMap Λ_s (handleToEuc4 p))))
    (hCo_col : ∀ p : StandardHandle, r_col_o ≤ ‖(p.1 : Euc2)‖ →
      C_other.disc.framing p = S.torusMap j (extBasisModel4D (!side) (collarLinMap Λ_o (handleToEuc4 p))))
    {W_big : Set Euc4} {inv_big : M → Euc4} {ρ₀ R_tube : ℝ}
    (hW_open : IsOpen W_big) (hW_dom : W_big ⊆ S.torusOpenDom j)
    (hW_tdom : W_big ⊆ torusThickOpenDom) (hFW_open : IsOpen (S.torusMap j '' W_big))
    (hinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_big (S.torusMap j '' W_big))
    (hleft : ∀ z ∈ W_big, inv_big (S.torusMap j z) = z)
    (hright : ∀ y ∈ S.torusMap j '' W_big, S.torusMap j (inv_big y) = y)
    (hbase_av : ∀ w ∈ W_big, ((torusThickInvTheta w) 0 ≤ -(1 / 2 : ℝ) ∨ (torusThickInvPhi w) 0 ≤ 0) →
      S.torusMap j w ∉ S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos))
    (hcov_th : ∀ (θ φ v : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 → θ 0 < 1 →
      |torusUnitAngle θ| ≤ 1 / 4 → ‖v‖ ≤ 1 + ρ₀ → torusThickMap θ φ v ∈ W_big)
    (hcov_ph : ∀ (θ φ v : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 → φ 0 < 1 →
      |torusUnitAngle φ| ≤ 1 / 4 → ‖v‖ ≤ 1 + ρ₀ → torusThickMap θ φ v ∈ W_big)
    (hR0 : 0 < R_tube) (hR1024 : R_tube ≤ 1 / 1024)
    (hρ0 : 0 < ρ₀) (hρ16 : ρ₀ ≤ 1 / 16)
    (hρ_col_s : ρ₀ ≤ (1 / 2) * Λ_s * (1 - r_col_s))
    (hCs_in_av : Disjoint (C_self.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r_col_s})
      (S.torusMap j '' {w : Euc4 | w ∈ W_big ∧ ‖torusThickInvV w‖ < 1 + ρ₀}))
    (hCo_in_av : Disjoint (C_other.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r_col_o})
      (S.torusMap j '' {w : Euc4 | w ∈ W_big ∧ ‖torusThickInvV w‖ < 1 + ρ₀}))
    (hCs_col_W : ∀ u w : Euc2, r_col_s ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖w‖ ≤ 1 →
      extBasisModel4D side (collarLinMap Λ_s (euc2ProdToEuc4 (u, w))) ∈ W_big)
    (hCo_col_W : ∀ u w : Euc2, r_col_o ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖w‖ ≤ 1 →
      extBasisModel4D (!side) (collarLinMap Λ_o (euc2ProdToEuc4 (u, w))) ∈ W_big)
    (Δ_set : Set M)
    (hΔ_in_shell : ∀ w ∈ W_big, ‖torusThickInvV w‖ < 1 + ρ₀ → S.torusMap j w ∈ Δ_set →
      S.torusMap j w ∈ S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos) ∨
      (‖torusThickInvV w‖ < 1 + 3 * ρ₀ / 4 ∧ SymTorusInvariant R_tube w ∧
        (‖torusThickInvV w‖ ≤ 3 / 2 → (torusThickInvPhi w) 0 ≤ -(15 / 16 : ℝ) →
          |(torusThickInvPhi w) 1| ≤ 1 / 64 → (torusThickInvTheta w) 0 < -(1 / 2 : ℝ))) ∨
      S.torusMap j w ∈ C_self.symBand ∨
      S.torusMap j w ∈ C_other.symBand)
    {W_tube : Set Euc4} {inv_tube : M → Euc4} {U_arc : Set Euc2}
    (hWt_open : IsOpen W_tube) (hFWt_open : IsOpen (C_self.disc.extMap '' W_tube))
    (hinvt_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_tube (C_self.disc.extMap '' W_tube))
    (hleft_t : ∀ z ∈ W_tube, inv_tube (C_self.disc.extMap z) = z)
    (hright_t : ∀ y ∈ C_self.disc.extMap '' W_tube, C_self.disc.extMap (inv_tube y) = y)
    (hUarc_open : IsOpen U_arc)
    (hUarc_W : ∀ u ∈ U_arc, ‖u‖ ≤ 1 → ∀ w : Euc2, ‖w‖ ≤ 1 → euc2ProdToEuc4 (u, w) ∈ W_tube)
    (hUarc_noself : ∀ z ∈ W_tube, (euc4ToEuc2Prod z).1 ∈ U_arc → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → ∀ p : StandardHandle,
      C_self.disc.extMap z = C_self.disc.framing p → handleToEuc4 p = z)
    (hΔ_in_tube : ∀ u ∈ U_arc, ‖u‖ < 1 → ∀ w : Euc2, ‖w‖ ≤ 1 →
      C_self.disc.extMap (euc2ProdToEuc4 (u, w)) ∉
        S.torusMap j '' {w' : Euc4 | w' ∈ W_big ∧ ‖torusThickInvV w'‖ < 1 + ρ₀} →
      C_self.disc.extMap (euc2ProdToEuc4 (u, w)) ∈ Δ_set →
      C_self.disc.extMap (euc2ProdToEuc4 (u, w)) ∈ C_self.symBand)
    {u₀ : Euc2} {r₁ : ℝ} (hr₁_pos : 0 < r₁) (hr₁_lt : r₁ < r_col_s)
    {γ₁ : ℝ → Euc2} (hγ₁_cd : ContDiff ℝ ∞ γ₁) (hγ₁_inj : Function.Injective γ₁)
    (hγ₁_imm : ∀ t : ℝ, deriv γ₁ t ≠ 0)
    (hγ₁_0 : γ₁ 0 = u₀) (hγ₁_1 : γ₁ 1 = r₁ • torusAntiE0)
    (hγ₁_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ₁ t‖ ≤ r₁)
    (hγ₁_U : γ₁ '' Set.Icc (0 : ℝ) 1 ⊆ U_arc)
    (hray_U : ∀ r : ℝ, r₁ ≤ r → r ≤ 1 → r • torusAntiE0 ∈ U_arc) :
    ∃ Φ_tot : SmoothDiffeo4D M,
      (∀ x : M,
        x ∉ C_self.disc.extMap '' {z : Euc4 | z ∈ W_tube ∧ (euc4ToEuc2Prod z).1 ∈ U_arc ∧
              ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} →
        x ∉ S.torusMap j '' {w : Euc4 | w ∈ W_big ∧ ‖torusThickInvV w‖ < 1 + ρ₀} →
        Φ_tot x = x) ∧
      (∀ w : Euc2, ‖w‖ ≤ 1 →
        Φ_tot (C_self.disc.extMap (euc2ProdToEuc4 (u₀, w))) ∉ Δ_set) := by
  classical
  let r_mid : ℝ := (r_col_s + (1 - ρ₀ / Λ_s)) / 2
  have hρ_div : ρ₀ / Λ_s ≤ (1 - r_col_s) / 2 := by
    rw [div_le_iff₀ hΛs0]; linarith only [hρ_col_s]
  have hr_mid_gt : r_col_s < r_mid := by dsimp only [r_mid]; linarith only [hρ_div, hrcs_lt]
  have hr₁_mid : r₁ < r_mid := lt_trans hr₁_lt hr_mid_gt
  have hrm_lt1 : r_mid < 1 := by
    have : 0 < ρ₀ / Λ_s := div_pos hρ0 hΛs0
    dsimp only [r_mid]; linarith only [hrcs_lt, this]
  -- Step 1: Pre-slide `Φ_pre` along `γ₁` inside `U_pre := U_arc ∩ {‖u‖ < r_col_s}` (`r_in = 7/8, r_out = 15/16`).
  let U_pre : Set Euc2 := U_arc ∩ {u : Euc2 | ‖u‖ < r_col_s}
  have hUpre_open : IsOpen U_pre := hUarc_open.inter (isOpen_lt continuous_norm continuous_const)
  have hγ₁_Upre : γ₁ '' Set.Icc (0 : ℝ) 1 ⊆ U_pre := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hγ₁_U ⟨t, ht, rfl⟩, lt_of_le_of_lt (hγ₁_le t ht) hr₁_lt⟩
  obtain ⟨Φ_pre, hpre_out, hpre_w, hpre_slide⟩ :=
    exists_flat_fiber_arc_slide_diffeo hWt_open hFWt_open C_self.disc.contMDiff_extMap.contMDiffOn
      hinvt_cd hleft_t hright_t hγ₁_cd hγ₁_inj hγ₁_imm (r_in := 7 / 8) (r_out := 15 / 16)
      (by norm_num) (by norm_num)
      (fun t ht w hw => hUarc_W (γ₁ t) (hγ₁_U ⟨t, ht, rfl⟩)
        (by linarith only [hγ₁_le t ht, hr₁_lt, hrcs_lt]) w (by linarith only [hw]))
      hUpre_open hγ₁_Upre
  -- Step 2: Collar push-off `Φ_push` from `r₁ • torusAntiE0` along `v2AsmRadialRay r₁ r_mid`.
  obtain ⟨hray_cd, hray_0, hray_1, hray_inj, hray_imm, hray_bds⟩ := v2AsmRadialRay_props hr₁_pos hr₁_mid
  have hu₁_lt : ‖r₁ • torusAntiE0‖ < r_col_s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₁_pos, v2Asm_norm_torusAntiE0, mul_one]; exact hr₁_lt
  obtain ⟨Φ_push, U_supp, _, hUsupp_arc, hUsupp_D2, hpush_out, _, hpush_clear⟩ :=
    v2Asm_flatFiber_pushOff_diffeo S j side C_self C_other
      hrcs_lo hrcs_lt hΛs0 hΛs1 hrco_lo hΛo0 hΛo1 hCs_col hCo_col
      hW_open hW_dom hW_tdom hFW_open hinv_cd hleft hright hbase_av hcov_th hcov_ph
      hR0 hR1024 hρ0 hρ16 hρ_col_s hCs_in_av hCo_in_av hCs_col_W hCo_col_W
      Δ_set hΔ_in_shell
      hWt_open hFWt_open hinvt_cd hleft_t hright_t hUarc_open hUarc_W hUarc_noself hΔ_in_tube
      hu₁_lt hray_cd hray_inj hray_imm hray_0 hray_1
      (fun t ht => (hray_bds t ht).2.2.1)
      (by rintro _ ⟨t, ht, rfl⟩
          obtain ⟨hn, hlo, hhi, _⟩ := hray_bds t ht
          exact hray_U ((1 - t) * r₁ + t * r_mid) (by linarith only [hn, hlo]) (by linarith only [hn, hhi, hrm_lt1]))
      (fun r hlo hhi => hray_U r (le_trans hr₁_mid.le hlo) hhi)
  let S_shell : Set M := S.torusMap j '' {w : Euc4 | w ∈ W_big ∧ ‖torusThickInvV w‖ < 1 + ρ₀}
  let S_tube_big : Set M := C_self.disc.extMap '' {z : Euc4 | z ∈ W_tube ∧ (euc4ToEuc2Prod z).1 ∈ U_arc ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  refine ⟨Φ_pre.trans Φ_push, ?_, ?_⟩
  · intro x hxT hxS
    have h1 : Φ_pre x = x := hpre_out x fun ⟨z, ⟨hzW, hzu, hzw⟩, hEq⟩ =>
      hxT ⟨z, ⟨hzW, hzu.1, (lt_trans hzu.2 hrcs_lt).le, by linarith only [hzw]⟩, hEq⟩
    have h2 : Φ_push x = x := hpush_out x (fun ⟨z, ⟨hzW, hzu, hzw⟩, hEq⟩ =>
      hxT ⟨z, ⟨hzW, hUsupp_arc hzu, (mem_ball_zero_iff.mp (hUsupp_D2 hzu)).le, by linarith only [hzw]⟩, hEq⟩) hxS
    change Φ_push (Φ_pre x) = x; rw [h1, h2]
  · intro w hw1
    change Φ_push (Φ_pre (C_self.disc.extMap (euc2ProdToEuc4 (u₀, w)))) ∉ Δ_set
    have hu0_mem : u₀ ∈ U_pre := hγ₁_0 ▸ hγ₁_Upre ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have hnot_sym_of_gt : ∀ (u : Euc2), u ∈ U_arc → ‖u‖ < r_col_s → (7 / 8 : ℝ) < ‖w‖ →
        Φ_push (C_self.disc.extMap (euc2ProdToEuc4 (u, w))) ∉ Δ_set := fun u huA hult hwg => by
      let pu : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (lt_trans hult hrcs_lt).le⟩,
        ⟨w, mem_closedBall_zero_iff.mpr hw1⟩)
      have hnot_St : C_self.disc.extMap (euc2ProdToEuc4 (u, w)) ∉
          C_self.disc.extMap '' {z : Euc4 | z ∈ W_tube ∧ (euc4ToEuc2Prod z).1 ∈ U_supp ∧
            ‖(euc4ToEuc2Prod z).2‖ < 7 / 8} := by
        rintro ⟨z, ⟨hzW, hzu, hzw⟩, hEq⟩
        have hpeq := hUarc_noself z hzW (hUsupp_arc hzu)
          (mem_ball_zero_iff.mp (hUsupp_D2 hzu)).le (by linarith only [hzw]) pu
          (hEq.trans (C_self.disc.extMap_eq pu))
        have hweq : w = (euc4ToEuc2Prod z).2 := by
          have := congrArg (fun q => (euc4ToEuc2Prod q).2) hpeq
          simpa [pu, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using this
        linarith only [hwg, hweq ▸ hzw]
      have hnot_Sh : C_self.disc.extMap (euc2ProdToEuc4 (u, w)) ∉ S_shell := by
        show C_self.disc.extMap (handleToEuc4 pu) ∉ S_shell
        rw [C_self.disc.extMap_eq pu]
        exact Set.disjoint_left.mp hCs_in_av ⟨pu, hult.le, rfl⟩
      rw [hpush_out _ hnot_St hnot_Sh]
      intro hΔ
      have hsym := hΔ_in_tube u huA (lt_trans hult hrcs_lt) w hw1 hnot_Sh hΔ
      rcases hsym with ⟨p, ⟨hp58, _⟩, hpEq⟩
      have hzW : euc2ProdToEuc4 (u, w) ∈ W_tube := hUarc_W u huA (lt_trans hult hrcs_lt).le w hw1
      have hpeq := hUarc_noself (euc2ProdToEuc4 (u, w)) hzW
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact huA)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact (lt_trans hult hrcs_lt).le)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hw1) p hpEq.symm
      have hweq : (p.2 : Euc2) = w := by
        have := congrArg (fun q => (euc4ToEuc2Prod q).2) hpeq
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      rw [hweq] at hp58; linarith only [hp58, hwg]
    by_cases hw78 : ‖w‖ ≤ 7 / 8
    · have hs := hpre_slide w hw78
      rw [hγ₁_0, hγ₁_1] at hs; rw [hs]
      exact hpush_clear w hw1
    · push Not at hw78
      by_cases hw15 : ‖w‖ < 15 / 16
      · have hzW : euc2ProdToEuc4 (u₀, w) ∈ W_tube :=
          hUarc_W u₀ hu0_mem.1 (lt_trans hu0_mem.2 hrcs_lt).le w hw1
        let S_pre : Set M := C_self.disc.extMap '' {z : Euc4 | z ∈ W_tube ∧
          (euc4ToEuc2Prod z).1 ∈ U_pre ∧ ‖(euc4ToEuc2Prod z).2‖ < 15 / 16}
        have hx0_pre : C_self.disc.extMap (euc2ProdToEuc4 (u₀, w)) ∈ S_pre :=
          ⟨_, ⟨hzW, by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hu0_mem,
            by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hw15⟩, rfl⟩
        have hx1_pre : Φ_pre (C_self.disc.extMap (euc2ProdToEuc4 (u₀, w))) ∈ S_pre := by
          by_contra hnot
          have hfix := Φ_pre.toHomeomorph.injective (hpre_out _ hnot)
          exact hnot (hfix.symm ▸ hx0_pre)
        obtain ⟨z1, hz1W, hEq1, hw1'⟩ := hpre_w _ hzW
        rcases hx1_pre with ⟨z', ⟨hz'W, hz'u, _⟩, hEq'⟩
        have hzz : z' = z1 := by
          have := congrArg inv_tube (hEq'.trans hEq1)
          rwa [hleft_t _ hz'W, hleft_t _ hz1W] at this
        have hzw_eq : (euc4ToEuc2Prod z1).2 = w := by
          rw [hw1', euc4ToEuc2Prod_euc2ProdToEuc4]
        have hz1_rec : z1 = euc2ProdToEuc4 ((euc4ToEuc2Prod z1).1, w) := by
          rw [← hzw_eq, euc2ProdToEuc4_euc4ToEuc2Prod]
        rw [hEq1, hz1_rec]
        have hz1u : (euc4ToEuc2Prod z1).1 ∈ U_pre := hzz ▸ hz'u
        exact hnot_sym_of_gt _ hz1u.1 hz1u.2 hw78
      · push Not at hw15
        have hfix : Φ_pre (C_self.disc.extMap (euc2ProdToEuc4 (u₀, w))) =
            C_self.disc.extMap (euc2ProdToEuc4 (u₀, w)) := by
          apply hpre_out
          rintro ⟨z, ⟨hzW, hzu, hzw⟩, hEq⟩
          let p0 : StandardHandle := (⟨u₀, mem_closedBall_zero_iff.mpr (lt_trans hu0_mem.2 hrcs_lt).le⟩,
            ⟨w, mem_closedBall_zero_iff.mpr hw1⟩)
          have hpeq := hUarc_noself z hzW hzu.1 (lt_trans hzu.2 hrcs_lt).le (by linarith only [hzw]) p0
            (hEq.trans (C_self.disc.extMap_eq p0))
          have hweq : w = (euc4ToEuc2Prod z).2 := by
            have := congrArg (fun q => (euc4ToEuc2Prod q).2) hpeq
            simpa [p0, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using this
          linarith only [hw15, hweq ▸ hzw]
        rw [hfix]; exact hnot_sym_of_gt u₀ hu0_mem.1 hu0_mem.2 hw78

end PreSlidePushOff

/-! ## Part 2 — Single External Cap Clean Per-Hit Push-Off -/

section SingleCapCleanPushOff

set_option maxHeartbeats 800000 in
/-- **Single External Cap Clean Push-Off (`v2Asm_pushOff_singleCap_clean`)**:
Given a self-transverse external cap `D : SmoothCap4D b_D`, closed `Δ_set`, open room `V_safe`
(disjoint from `K_D ∪ range b_D.map`), pairwise disjoint interior balls `closedBall (x i) (2 * r i) ⊂ OpenD2`
containing all hits of `D.disc.core` with `Δ_set` (inside `ball (x i) (r i / 4)`) and NO self-DPs of `D`,
and per-hit global `SmoothDiffeo4D M` `Φ i` mapping `V_safe` into `V_safe`, fixing an open neighborhood
`O_fix i ⊇ D.disc.core '' (ClosedD2 \ ball (x i) (r i / 4))`, and pushing `D.disc.core '' closedBall (x i) (r i / 2)`
off `Δ_set`, produces a **globally self-transverse** `D' : SmoothCap4D b_D` core-disjoint from `Δ_set`,
agreeing with `D` outside `⋃ i, ball (x i) (2 * r i)`, and mapping every modified point into
`V_safe \ Δ_set` (inside `ball (x i) r i`) or `range D.disc.framing` (in the thinning buffer)! -/
theorem v2Asm_pushOff_singleCap_clean
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_D : Set M} {b_D : FramedDiskBoundary M K_D} (D : SmoothCap4D b_D)
    (hD_self : ∀ x y : ClosedD2, x ≠ y →
      IsManifoldTransverseAt 4 (discCoreMap4D D.disc) (discCoreMap4D D.disc) x.1 y.1)
    (Δ_set : Set M) (hΔ_closed : IsClosed Δ_set)
    (V_safe : Set M) (hVsafe_open : IsOpen V_safe)
    (hVsafe_K : Disjoint V_safe K_D) (hVsafe_bdy : Disjoint V_safe (Set.range b_D.map))
    {m : ℕ} (x : Fin m → Euc2) (r : Fin m → ℝ)
    (hr0 : ∀ i, 0 < r i)
    (hx_in : ∀ i, ‖x i‖ + 2 * r i < 1)
    (hx_disj : Pairwise fun i j => 2 * r i + 2 * r j < ‖x i - x j‖)
    (hD_ball_safe : ∀ i (u : ClosedD2), ‖(u : Euc2) - x i‖ ≤ 2 * r i → D.disc.core u ∈ V_safe)
    (hD_ball_nodp : ∀ i (u : ClosedD2), ‖(u : Euc2) - x i‖ ≤ 2 * r i →
      ∀ v : ClosedD2, u ≠ v → D.disc.core u ≠ D.disc.core v)
    (hD_out_Δ : ∀ u : ClosedD2, (∀ i, r i / 4 ≤ ‖(u : Euc2) - x i‖) → D.disc.core u ∉ Δ_set)
    (Φ : Fin m → SmoothDiffeo4D M)
    (O_fix : Fin m → Set M) (hOfix_open : ∀ i, IsOpen (O_fix i))
    (hOfix_sub : ∀ i (u : ClosedD2), r i / 4 ≤ ‖(u : Euc2) - x i‖ → D.disc.core u ∈ O_fix i)
    (hΦ_fix : ∀ i y, y ∈ O_fix i → Φ i y = y)
    (hΦ_safe : ∀ i y, y ∈ V_safe → Φ i y ∈ V_safe)
    (hΦ_clear : ∀ i (u : ClosedD2), ‖(u : Euc2) - x i‖ ≤ r i / 2 → Φ i (D.disc.core u) ∉ Δ_set) :
    ∃ D' : SmoothCap4D b_D,
      (∀ p : StandardHandle, (∀ i, 2 * r i ≤ ‖(p.1 : Euc2) - x i‖) →
        D'.disc.framing p = D.disc.framing p) ∧
      Set.range D'.disc.framing ⊆ Set.range D.disc.framing ∪ (V_safe \ Δ_set) ∧
      D'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪ (V_safe \ Δ_set) ∧
      Disjoint (Set.range D'.disc.core) Δ_set ∧
      (∀ u v : ClosedD2, u ≠ v →
        IsManifoldTransverseAt 4 (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) u.1 v.1) := by
  classical
  by_cases hm : m = 0
  · subst hm
    refine ⟨D, fun _ _ => rfl, subset_union_left, subset_union_left, ?_, hD_self⟩
    rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩; exact hD_out_Δ u (fun i => Fin.elim0 i)
  have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let V_mod : Set M := V_safe ∩ Δ_setᶜ
  have hVmod_open : IsOpen V_mod := hVsafe_open.inter hΔ_closed.isOpen_compl
  have hVmod_K : Disjoint V_mod K_D := hVsafe_K.mono_left inter_subset_left
  have hVmod_bdy : Disjoint V_mod (Set.range b_D.map) := hVsafe_bdy.mono_left inter_subset_left
  -- Choose `δ_rep > 0` so `3 * r i / 4 + δ_rep ≤ r i` (`= (2 * r i) / 2`) for all `i`:
  let δ_rep : ℝ := ((Finset.univ.image r).min' (hm_ne.image _)) / 8
  have hδr_pos : 0 < δ_rep := by
    have : 0 < (Finset.univ.image r).min' (hm_ne.image _) := by
      rw [Finset.lt_min'_iff]; intro v hv; rcases Finset.mem_image.mp hv with ⟨i, -, rfl⟩; exact hr0 i
    dsimp only [δ_rep]; positivity
  have hδr_le : ∀ i, δ_rep ≤ r i / 8 := fun i =>
    div_le_div_of_nonneg_right (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)) (by norm_num)
  let r_rep : Fin m → ℝ := fun i => 3 * r i / 4
  have hball_sep : ∀ {i j : Fin m}, i ≠ j → ∀ {u : Euc2}, ‖u - x i‖ ≤ r i →
      r j ≤ ‖u - x j‖ := fun {i j} hij u hu => by
    have hs := hx_disj hij
    have ht : ‖x i - x j‖ ≤ ‖u - x i‖ + ‖u - x j‖ := by
      have : x i - x j = -(u - x i) + (u - x j) := by abel
      rw [this]; exact (norm_add_le _ _).trans (by rw [norm_neg])
    linarith only [hs, ht, hu, hr0 i, hr0 j]
  -- Choose a single tiny normal thinning factor `ρ_D ∈ (0, 1]` valid for all `i : Fin m`:
  have hρ_i : ∀ i : Fin m, ∃ ρ > 0, ρ ≤ 1 ∧
      -- (1) `D '' (closedBall (x i) (r i) × closedBall 0 (ρ * (1 + δ_rep))) ⊆ V_safe`
      (∀ u w : Euc2, ‖u - x i‖ ≤ r i → ‖w‖ ≤ ρ * (1 + δ_rep) →
        D.disc.extMap (euc2ProdToEuc4 (u, w)) ∈ V_safe) ∧
      -- (2) `D '' ({r i / 4 ≤ ‖u - x i‖ ≤ r i} × closedBall 0 (ρ * (1 + δ_rep))) ⊆ O_fix i ∩ Δ_setᶜ`
      (∀ u w : Euc2, r i / 4 ≤ ‖u - x i‖ → ‖u - x i‖ ≤ r i → ‖w‖ ≤ ρ * (1 + δ_rep) →
        D.disc.extMap (euc2ProdToEuc4 (u, w)) ∈ O_fix i ∧ D.disc.extMap (euc2ProdToEuc4 (u, w)) ∉ Δ_set) ∧
      -- (3) `∀ j ≠ i, D '' (closedBall (x i) (r i) × closedBall 0 ρ) ⊆ O_fix j`
      (∀ j : Fin m, j ≠ i → ∀ u w : Euc2, ‖u - x i‖ ≤ r i → ‖w‖ ≤ ρ →
        D.disc.extMap (euc2ProdToEuc4 (u, w)) ∈ O_fix j) ∧
      -- (4) `Φ i '' (D '' (closedBall (x i) (r i / 2) × closedBall 0 ρ)) ⊆ Δ_setᶜ`
      (∀ u w : Euc2, ‖u - x i‖ ≤ r i / 2 → ‖w‖ ≤ ρ →
        Φ i (D.disc.extMap (euc2ProdToEuc4 (u, w))) ∉ Δ_set) ∧
      -- (5) `D.extMap` is injective on `closedBall (x i) (r i) × closedBall 0 ρ`
      Set.InjOn D.disc.extMap (euc2ProdToEuc4 '' (Metric.closedBall (x i) (r i) ×ˢ Metric.closedBall (0 : Euc2) ρ)) ∧
      -- (6) `D '' (sphere (x i) (r_rep i / 2) × closedBall 0 ρ)` disjoint from `D.core '' (ClosedD2 \ ball (x i) (r i))`
      (∀ u w : Euc2, ‖u - x i‖ = r_rep i / 2 → ‖w‖ ≤ ρ →
        ∀ v : ClosedD2, r i ≤ ‖(v : Euc2) - x i‖ → D.disc.extMap (euc2ProdToEuc4 (u, w)) ≠ D.disc.core v) ∧
      -- (7) `∀ j ≠ i`, `D '' (closedBall (x i) (r i) × closedBall 0 ρ)` disjoint from `D '' (closedBall (x j) (r j) × closedBall 0 ρ)`
      (∀ j : Fin m, j ≠ i → ∀ u₁ w₁ u₂ w₂ : Euc2, ‖u₁ - x i‖ ≤ r i → ‖w₁‖ ≤ ρ →
        ‖u₂ - x j‖ ≤ r j → ‖w₂‖ ≤ ρ →
        D.disc.extMap (euc2ProdToEuc4 (u₁, w₁)) ≠ D.disc.extMap (euc2ProdToEuc4 (u₂, w₂))) := by
    intro i
    have hcb_in_D2 : ∀ u : Euc2, ‖u - x i‖ ≤ r i → u ∈ ClosedD2 := fun u hu => by
      rw [mem_closedBall_zero_iff]
      have ht : ‖u‖ ≤ ‖u - x i‖ + ‖x i‖ := by simpa [sub_add_cancel] using norm_add_le (u - x i) (x i)
      linarith only [ht, hu, hx_in i, hr0 i]
    have h1 : ∃ η > 0, ∀ u w : Euc2, ‖u - x i‖ ≤ r i → ‖w‖ ≤ η →
        D.disc.extMap (euc2ProdToEuc4 (u, w)) ∈ V_safe := by
      let K1 := euc2ProdToEuc4 '' (Metric.closedBall (x i) (r i) ×ˢ {(0 : Euc2)})
      have hK1 : IsCompact K1 := ((isCompact_closedBall _ _).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
      obtain ⟨η, hη, hsub⟩ := hK1.exists_thickening_subset_open
        (hVsafe_open.preimage D.disc.contMDiff_extMap.continuous) (by
          rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
          have hw0 : w = 0 := hw; subst hw0
          let uc : ClosedD2 := ⟨u, hcb_in_D2 u (mem_closedBall_iff_norm.mp hu)⟩
          change D.disc.extMap (handleToEuc4 (uc, ⟨0, mem_closedBall_self zero_le_one⟩)) ∈ V_safe
          rw [D.disc.extMap_eq]; exact hD_ball_safe i uc (by linarith only [mem_closedBall_iff_norm.mp hu, hr0 i]))
      refine ⟨η / 2, half_pos hη, fun u w hu hw => hsub (Metric.mem_thickening_iff.mpr
        ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨mem_closedBall_iff_norm.mpr hu, rfl⟩, rfl⟩, ?_⟩)⟩
      rw [dist_eq_norm]
      have hn := norm_euc2ProdToEuc4_sub_le u w u 0
      rw [sub_self, norm_zero, zero_add, sub_zero] at hn; linarith only [hn, hw, hη]
    have h2 : ∃ η > 0, ∀ u w : Euc2, r i / 4 ≤ ‖u - x i‖ → ‖u - x i‖ ≤ r i → ‖w‖ ≤ η →
        D.disc.extMap (euc2ProdToEuc4 (u, w)) ∈ O_fix i ∩ Δ_setᶜ := by
      let A := {u : Euc2 | r i / 4 ≤ ‖u - x i‖ ∧ ‖u - x i‖ ≤ r i}
      have hA : IsCompact A :=
        (isCompact_closedBall (x i) (r i)).of_isClosed_subset
          ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
            (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
          (fun u hu => mem_closedBall_iff_norm.mpr hu.2)
      let K2 := euc2ProdToEuc4 '' (A ×ˢ {(0 : Euc2)})
      obtain ⟨η, hη, hsub⟩ := (hA.prod isCompact_singleton |>.image euc2ProdToEuc4CLM.continuous).exists_thickening_subset_open
        (((hOfix_open i).inter hΔ_closed.isOpen_compl).preimage D.disc.contMDiff_extMap.continuous) (by
          rintro _ ⟨⟨u, w⟩, ⟨⟨hlo, hhi⟩, hw⟩, rfl⟩
          have hw0 : w = 0 := hw; subst hw0
          let uc : ClosedD2 := ⟨u, hcb_in_D2 u hhi⟩
          change D.disc.extMap (handleToEuc4 (uc, ⟨0, mem_closedBall_self zero_le_one⟩)) ∈ O_fix i ∩ Δ_setᶜ
          rw [D.disc.extMap_eq]
          refine ⟨hOfix_sub i uc hlo, hD_out_Δ uc fun j => ?_⟩
          by_cases hji : j = i
          · subst hji; exact hlo
          · linarith only [hball_sep (Ne.symm hji) hhi, hr0 j])
      refine ⟨η / 2, half_pos hη, fun u w hlo hhi hw => hsub (Metric.mem_thickening_iff.mpr
        ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨⟨hlo, hhi⟩, rfl⟩, rfl⟩, ?_⟩)⟩
      rw [dist_eq_norm]
      have hn := norm_euc2ProdToEuc4_sub_le u w u 0
      rw [sub_self, norm_zero, zero_add, sub_zero] at hn; linarith only [hn, hw, hη]
    have h3 : ∃ η > 0, ∀ j : Fin m, j ≠ i → ∀ u w : Euc2, ‖u - x i‖ ≤ r i → ‖w‖ ≤ η →
        D.disc.extMap (euc2ProdToEuc4 (u, w)) ∈ O_fix j := by
      let O_all : Set M := ⋂ j : {j : Fin m // j ≠ i}, O_fix j.1
      have hOall : IsOpen O_all := isOpen_iInter_of_finite fun j => hOfix_open j.1
      let K3 := euc2ProdToEuc4 '' (Metric.closedBall (x i) (r i) ×ˢ {(0 : Euc2)})
      obtain ⟨η, hη, hsub⟩ := ((isCompact_closedBall _ _).prod isCompact_singleton |>.image euc2ProdToEuc4CLM.continuous).exists_thickening_subset_open
        (hOall.preimage D.disc.contMDiff_extMap.continuous) (by
          rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
          have hw0 : w = 0 := hw; subst hw0
          let uc : ClosedD2 := ⟨u, hcb_in_D2 u (mem_closedBall_iff_norm.mp hu)⟩
          change D.disc.extMap (handleToEuc4 (uc, ⟨0, mem_closedBall_self zero_le_one⟩)) ∈ O_all
          rw [D.disc.extMap_eq]; refine mem_iInter.mpr fun ⟨j, hji⟩ => hOfix_sub j uc ?_
          linarith only [hball_sep (Ne.symm hji) (mem_closedBall_iff_norm.mp hu), hr0 j])
      refine ⟨η / 2, half_pos hη, fun j hji u w hu hw => ?_⟩
      have hm := hsub (Metric.mem_thickening_iff.mpr
        ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨mem_closedBall_iff_norm.mpr hu, rfl⟩, rfl⟩, by
          rw [dist_eq_norm]; have hn := norm_euc2ProdToEuc4_sub_le u w u 0
          rw [sub_self, norm_zero, zero_add, sub_zero] at hn; linarith only [hn, hw, hη]⟩)
      exact mem_iInter.mp hm ⟨j, hji⟩
    have h4 : ∃ η > 0, ∀ u w : Euc2, ‖u - x i‖ ≤ r i / 2 → ‖w‖ ≤ η →
        Φ i (D.disc.extMap (euc2ProdToEuc4 (u, w))) ∉ Δ_set := by
      let K4 := euc2ProdToEuc4 '' (Metric.closedBall (x i) (r i / 2) ×ˢ {(0 : Euc2)})
      obtain ⟨η, hη, hsub⟩ := ((isCompact_closedBall _ _).prod isCompact_singleton |>.image euc2ProdToEuc4CLM.continuous).exists_thickening_subset_open
        (hΔ_closed.isOpen_compl.preimage ((Φ i).toHomeomorph.continuous.comp D.disc.contMDiff_extMap.continuous)) (by
          rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
          have hw0 : w = 0 := hw; subst hw0
          have hu' : ‖u - x i‖ ≤ r i / 2 := mem_closedBall_iff_norm.mp hu
          let uc : ClosedD2 := ⟨u, hcb_in_D2 u (by linarith only [hu', hr0 i])⟩
          change Φ i (D.disc.extMap (handleToEuc4 (uc, ⟨0, mem_closedBall_self zero_le_one⟩))) ∉ Δ_set
          rw [D.disc.extMap_eq]; exact hΦ_clear i uc hu')
      refine ⟨η / 2, half_pos hη, fun u w hu hw => hsub (Metric.mem_thickening_iff.mpr
        ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨mem_closedBall_iff_norm.mpr hu, rfl⟩, rfl⟩, by
          rw [dist_eq_norm]; have hn := norm_euc2ProdToEuc4_sub_le u w u 0
          rw [sub_self, norm_zero, zero_add, sub_zero] at hn; linarith only [hn, hw, hη]⟩)⟩
    have h5 : ∃ η > 0, Set.InjOn D.disc.extMap
        (euc2ProdToEuc4 '' (Metric.closedBall (x i) (r i) ×ˢ Metric.closedBall (0 : Euc2) η)) := by
      obtain ⟨U_bij, hUb_open, hUb_sub, hUb⟩ := D.exists_open_bij_nhds
      let K5 := euc2ProdToEuc4 '' (Metric.closedBall (x i) (r i) ×ˢ {(0 : Euc2)})
      have hK5_cpt : IsCompact K5 :=
        ((isCompact_closedBall _ _).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
      have hK5_inj : Set.InjOn D.disc.extMap K5 := by
        rintro _ ⟨⟨u₁, w₁⟩, ⟨hu₁, hw₁⟩, rfl⟩ _ ⟨⟨u₂, w₂⟩, ⟨hu₂, hw₂⟩, rfl⟩ hEq
        have hw10 : w₁ = 0 := hw₁; have hw20 : w₂ = 0 := hw₂; subst hw10; subst hw20
        let c₁ : ClosedD2 := ⟨u₁, hcb_in_D2 u₁ (mem_closedBall_iff_norm.mp hu₁)⟩
        let c₂ : ClosedD2 := ⟨u₂, hcb_in_D2 u₂ (mem_closedBall_iff_norm.mp hu₂)⟩
        have hcEq : D.disc.core c₁ = D.disc.core c₂ :=
          (D.disc.extMap_eq (c₁, ⟨0, mem_closedBall_self zero_le_one⟩)).symm.trans
            (hEq.trans (D.disc.extMap_eq (c₂, ⟨0, mem_closedBall_self zero_le_one⟩)))
        by_contra hne
        have hcne : c₁ ≠ c₂ := fun h => hne (by have hu : u₁ = u₂ := congrArg Subtype.val h; rw [hu])
        exact hD_ball_nodp i c₁ (by linarith only [mem_closedBall_iff_norm.mp hu₁, hr0 i]) c₂ hcne hcEq
      have hK5_U : K5 ⊆ U_bij := by
        rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
        have hw0 : w = 0 := hw; subst hw0
        exact hUb_sub ⟨(⟨u, hcb_in_D2 u (mem_closedBall_iff_norm.mp hu)⟩, ⟨0, mem_closedBall_self zero_le_one⟩), trivial, rfl⟩
      obtain ⟨W5, _, hW5_open, hK5_W5, _, hW5_inj, _, _, _, _⟩ :=
        exists_open_diffeo_of_compact_injOn hUb_open hK5_cpt hK5_U
          D.disc.contMDiff_extMap.contMDiffOn hUb hK5_inj
      obtain ⟨η, hη, hη_sub⟩ := hK5_cpt.exists_thickening_subset_open hW5_open hK5_W5
      refine ⟨η / 2, half_pos hη, hW5_inj.mono ?_⟩
      rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
      apply hη_sub
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨hu, rfl⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]; have hn := norm_euc2ProdToEuc4_sub_le u w u 0
      rw [sub_self, norm_zero, zero_add, sub_zero] at hn
      linarith only [hn, mem_closedBall_zero_iff.mp hw, hη]
    have h6 : ∃ η > 0, ∀ u w : Euc2, ‖u - x i‖ = r_rep i / 2 → ‖w‖ ≤ η →
        ∀ v : ClosedD2, r i ≤ ‖(v : Euc2) - x i‖ → D.disc.extMap (euc2ProdToEuc4 (u, w)) ≠ D.disc.core v := by
      let K_out : Set M := D.disc.core '' {v : ClosedD2 | r i ≤ ‖(v : Euc2) - x i‖}
      have hKout_cl : IsClosed K_out :=
        ((isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).isCompact.image
          D.disc.core.continuous).isClosed
      let K6 := euc2ProdToEuc4 '' (Metric.sphere (x i) (r_rep i / 2) ×ˢ {(0 : Euc2)})
      obtain ⟨η, hη, hsub⟩ := ((isCompact_sphere _ _).prod isCompact_singleton |>.image euc2ProdToEuc4CLM.continuous).exists_thickening_subset_open
        (hKout_cl.isOpen_compl.preimage D.disc.contMDiff_extMap.continuous) (by
          rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩ ⟨v, hv, hEq⟩
          have hw0 : w = 0 := hw; subst hw0
          have hun : ‖u - x i‖ = r_rep i / 2 := mem_sphere_iff_norm.mp hu
          have hule : ‖u - x i‖ ≤ r i := by dsimp only [r_rep] at hun; linarith only [hun, hr0 i]
          let uc : ClosedD2 := ⟨u, hcb_in_D2 u hule⟩
          have hne : uc ≠ v := fun h => by
            have := congrArg Subtype.val h; dsimp only [uc] at this; rw [this] at hun
            dsimp only [r_rep] at hun; have hv' : r i ≤ ‖(v : Euc2) - x i‖ := hv; linarith only [hun, hv', hr0 i]
          exact hD_ball_nodp i uc (by linarith only [hule, hr0 i]) v hne
            ((D.disc.extMap_eq (uc, ⟨0, mem_closedBall_self zero_le_one⟩)).symm.trans hEq.symm))
      refine ⟨η / 2, half_pos hη, fun u w hu hw v hv hEq => hsub (Metric.mem_thickening_iff.mpr
        ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨mem_sphere_iff_norm.mpr hu, rfl⟩, rfl⟩, by
          rw [dist_eq_norm]; have hn := norm_euc2ProdToEuc4_sub_le u w u 0
          rw [sub_self, norm_zero, zero_add, sub_zero] at hn; linarith only [hn, hw, hη]⟩) ⟨v, hv, hEq.symm⟩⟩
    have h7 : ∃ η > 0, ∀ j : Fin m, j ≠ i → ∀ u₁ w₁ u₂ w₂ : Euc2, ‖u₁ - x i‖ ≤ r i → ‖w₁‖ ≤ η →
        ‖u₂ - x j‖ ≤ r j → ‖w₂‖ ≤ η →
        D.disc.extMap (euc2ProdToEuc4 (u₁, w₁)) ≠ D.disc.extMap (euc2ProdToEuc4 (u₂, w₂)) := by
      let K7a := euc2ProdToEuc4 '' (Metric.closedBall (x i) (r i) ×ˢ {(0 : Euc2)})
      let K7b := ⋃ j : {j : Fin m // j ≠ i}, euc2ProdToEuc4 '' (Metric.closedBall (x j.1) (r j.1) ×ˢ {(0 : Euc2)})
      have hK7a : IsCompact K7a := ((isCompact_closedBall _ _).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
      have hK7b : IsCompact K7b := isCompact_iUnion fun j =>
        ((isCompact_closedBall _ _).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
      obtain ⟨η, hη, hsub⟩ := (hK7a.prod hK7b).exists_thickening_subset_open
        (isClosed_diagonal.isOpen_compl.preimage
          ((D.disc.contMDiff_extMap.continuous.comp continuous_fst).prodMk
            (D.disc.contMDiff_extMap.continuous.comp continuous_snd))) (by
          rintro ⟨_, _⟩ ⟨⟨⟨u₁, w₁⟩, ⟨hu₁, hw₁⟩, rfl⟩, h2⟩ hEq
          rcases mem_iUnion.mp h2 with ⟨⟨j, hji⟩, ⟨u₂, w₂⟩, ⟨hu₂, hw₂⟩, rfl⟩
          have hw10 : w₁ = 0 := hw₁; have hw20 : w₂ = 0 := hw₂; subst hw10; subst hw20
          have hu₂_D2 : u₂ ∈ ClosedD2 := by
            rw [mem_closedBall_zero_iff]
            have ht : ‖u₂‖ ≤ ‖u₂ - x j‖ + ‖x j‖ := by simpa [sub_add_cancel] using norm_add_le (u₂ - x j) (x j)
            linarith only [ht, mem_closedBall_iff_norm.mp hu₂, hx_in j, hr0 j]
          let c₁ : ClosedD2 := ⟨u₁, hcb_in_D2 u₁ (mem_closedBall_iff_norm.mp hu₁)⟩
          let c₂ : ClosedD2 := ⟨u₂, hu₂_D2⟩
          have hcne : c₁ ≠ c₂ := fun h => by
            have he := congrArg Subtype.val h; dsimp only [c₁, c₂] at he
            have hs := hball_sep (Ne.symm hji) (mem_closedBall_iff_norm.mp hu₁)
            have ht := hx_disj (Ne.symm hji)
            have htr : ‖x i - x j‖ ≤ ‖u₁ - x i‖ + ‖u₁ - x j‖ := by
              have : x i - x j = -(u₁ - x i) + (u₁ - x j) := by abel
              rw [this]; exact (norm_add_le _ _).trans (by rw [norm_neg])
            have h2 : ‖u₁ - x j‖ = ‖u₂ - x j‖ := congrArg (fun y => ‖y - x j‖) he
            linarith only [ht, htr, h2, mem_closedBall_iff_norm.mp hu₁, mem_closedBall_iff_norm.mp hu₂, hr0 i, hr0 j]
          exact hD_ball_nodp i c₁ (by linarith only [mem_closedBall_iff_norm.mp hu₁, hr0 i]) c₂ hcne
            ((D.disc.extMap_eq (c₁, ⟨0, mem_closedBall_self zero_le_one⟩)).symm.trans
              (hEq.trans (D.disc.extMap_eq (c₂, ⟨0, mem_closedBall_self zero_le_one⟩)))))
      refine ⟨η / 2, half_pos hη, fun j hji u₁ w₁ u₂ w₂ hu₁ hw₁ hu₂ hw₂ hEq =>
        hsub (a := (euc2ProdToEuc4 (u₁, w₁), euc2ProdToEuc4 (u₂, w₂))) ?_ hEq⟩
      refine Metric.mem_thickening_iff.mpr ⟨(euc2ProdToEuc4 (u₁, 0), euc2ProdToEuc4 (u₂, 0)),
        ⟨⟨(u₁, 0), ⟨mem_closedBall_iff_norm.mpr hu₁, rfl⟩, rfl⟩,
         mem_iUnion.mpr ⟨⟨j, hji⟩, (u₂, 0), ⟨mem_closedBall_iff_norm.mpr hu₂, rfl⟩, rfl⟩⟩, ?_⟩
      rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
      have hn1 := norm_euc2ProdToEuc4_sub_le u₁ w₁ u₁ 0
      have hn2 := norm_euc2ProdToEuc4_sub_le u₂ w₂ u₂ 0
      rw [sub_self, norm_zero, zero_add, sub_zero] at hn1 hn2
      exact ⟨by linarith only [hn1, hw₁, hη], by linarith only [hn2, hw₂, hη]⟩
    rcases h1 with ⟨η₁, hη₁, H1⟩
    rcases h2 with ⟨η₂, hη₂, H2⟩
    rcases h3 with ⟨η₃, hη₃, H3⟩
    rcases h4 with ⟨η₄, hη₄, H4⟩
    rcases h5 with ⟨η₅, hη₅, H5⟩
    rcases h6 with ⟨η₆, hη₆, H6⟩
    rcases h7 with ⟨η₇, hη₇, H7⟩
    have hd1 : 0 < 1 + δ_rep := by linarith only [hδr_pos]
    let ρ : ℝ := min 1 (min (η₁ / (1 + δ_rep)) (min (η₂ / (1 + δ_rep))
      (min η₃ (min η₄ (min η₅ (min η₆ η₇))))))
    have hρ_pos : 0 < ρ := lt_min zero_lt_one (lt_min (div_pos hη₁ hd1) (lt_min (div_pos hη₂ hd1)
      (lt_min hη₃ (lt_min hη₄ (lt_min hη₅ (lt_min hη₆ hη₇))))))
    have hρ_1 : ρ * (1 + δ_rep) ≤ η₁ := (le_div_iff₀ hd1).mp ((min_le_right _ _).trans (min_le_left _ _))
    have hρ_2 : ρ * (1 + δ_rep) ≤ η₂ :=
      (le_div_iff₀ hd1).mp ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hρ_3 : ρ ≤ η₃ := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hρ_4 : ρ ≤ η₄ := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have hρ_5 : ρ ≤ η₅ := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
    have hρ_6 : ρ ≤ η₆ := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
    have hρ_7 : ρ ≤ η₇ := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
    exact ⟨ρ, hρ_pos, min_le_left _ _,
      fun u w hu hw => H1 u w hu (hw.trans hρ_1),
      fun u w hlo hhi hw => H2 u w hlo hhi (hw.trans hρ_2),
      fun j hji u w hu hw => H3 j hji u w hu (hw.trans hρ_3),
      fun u w hu hw => H4 u w hu (hw.trans hρ_4),
      H5.mono (image_mono (prod_mono Subset.rfl (Metric.closedBall_subset_closedBall hρ_5))),
      fun u w hu hw => H6 u w hu (hw.trans hρ_6),
      fun j hji u₁ w₁ u₂ w₂ hu₁ hw₁ hu₂ hw₂ => H7 j hji u₁ w₁ u₂ w₂ hu₁ (hw₁.trans hρ_7) hu₂ (hw₂.trans hρ_7)⟩
  choose ρ_f hρf_pos hρf_1 hρf_safe hρf_ann hρf_ofix hρf_clear hρf_inj hρf_sph hρf_pw using hρ_i
  let sρ : Finset ℝ := Finset.univ.image ρ_f
  let ρ_D : ℝ := sρ.min' (hm_ne.image _)
  have hρD_pos : 0 < ρ_D := by
    dsimp only [ρ_D, sρ]; rw [Finset.lt_min'_iff]; intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, -, rfl⟩; exact hρf_pos i
  have hρD_le : ∀ i, ρ_D ≤ ρ_f i := fun i =>
    Finset.min'_le sρ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hρD_1 : ρ_D ≤ 1 := (hρD_le ⟨0, Nat.pos_of_ne_zero hm⟩).trans (hρf_1 _)
  -- Step 1: Thin `D` on `ball (x i) (2 * r i)` so `D_th` is rigidly scaled by `ρ_D` on `closedBall (x i) (r i)`!
  let D_th : SmoothCap4D b_D :=
    D.thinOnDisjointBalls x (fun i => 2 * r i) (fun i => mul_pos two_pos (hr0 i)) hx_in hx_disj hρD_pos hρD_1
  have hDth_ext_in : ∀ (i : Fin m) (z : Euc4), ‖(euc4ToEuc2Prod z).1 - x i‖ ≤ r i →
      D_th.disc.extMap z = D.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ_D • (euc4ToEuc2Prod z).2)) := by
    intro i z hz
    exact D.thinOnDisjointBalls_ext_inside x (fun j => 2 * r j) (fun j => mul_pos two_pos (hr0 j))
      hx_in hx_disj hρD_pos hρD_1 (i₀ := i) z (by show ‖(euc4ToEuc2Prod z).1 - x i‖ ≤ (2 * r i) / 2; linarith only [hz])
  have hDth_fr_in : ∀ (i : Fin m) (p : StandardHandle), ‖(p.1 : Euc2) - x i‖ ≤ r i →
      D_th.disc.framing p = D.disc.extMap (euc2ProdToEuc4 (p.1.1, ρ_D • p.2.1)) := by
    intro i p hp
    rw [← D_th.disc.extMap_eq p]
    simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using
      hDth_ext_in i (handleToEuc4 p) (by rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp)
  have hDth_core : ∀ u : ClosedD2, D_th.disc.core u = D.disc.core u :=
    D.thinOnDisjointBalls_core x (fun j => 2 * r j) _ hx_in hx_disj hρD_pos hρD_1
  have hDth_cm : discCoreMap4D D_th.disc = discCoreMap4D D.disc :=
    D.thinOnDisjointBalls_coreMap x (fun j => 2 * r j) _ hx_in hx_disj hρD_pos hρD_1
  have hρw_le : ∀ (i : Fin m) (w : Euc2), ‖w‖ ≤ 1 → ‖ρ_D • w‖ ≤ ρ_f i := fun i w hw => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρD_pos]
    nlinarith only [hρD_pos, hρD_le i, hw]
  have hρw_le_d : ∀ (i : Fin m) (w : Euc2), ‖w‖ ≤ 1 + δ_rep → ‖ρ_D • w‖ ≤ ρ_f i * (1 + δ_rep) := fun i w hw => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρD_pos]
    nlinarith only [hρD_pos, hρD_le i, hw, hδr_pos]
  -- Step 2: Replace `D_th` by `Φ i ∘ D_th` independently on each `ball (x i) (r_rep i)` (`r_rep i = 3 * r i / 4`)!
  have hrrep_pos : ∀ i, 0 < r_rep i := fun i => by dsimp only [r_rep]; linarith only [hr0 i]
  have hrrep_in : ∀ i, ‖x i‖ + r_rep i < 1 := fun i => by dsimp only [r_rep]; linarith only [hx_in i, hr0 i]
  have hrrep_disj : Pairwise fun i j => r_rep i + r_rep j < ‖x i - x j‖ := fun i j hij => by
    dsimp only [r_rep]; linarith only [hx_disj hij, hr0 i, hr0 j]
  obtain ⟨D_push, hDp_in, hDp_out, _⟩ :=
    D_th.replaceOnDisjointBalls x r_rep hrrep_pos hrrep_in hrrep_disj Φ hδr_pos
      (fun i z hlo hhi hw => by
        have hhi_r : ‖(euc4ToEuc2Prod z).1 - x i‖ ≤ r i := by
          dsimp only [r_rep] at hhi; linarith only [hhi, hδr_le i, hr0 i]
        have hlo_r : r i / 4 ≤ ‖(euc4ToEuc2Prod z).1 - x i‖ := by
          dsimp only [r_rep] at hlo; linarith only [hlo, hr0 i]
        rw [hDth_ext_in i z hhi_r]
        exact hΦ_fix i _ (hρf_ann i _ _ hlo_r hhi_r (hρw_le_d i _ hw.le)).1)
      (fun i p hp => by
        have hpr : ‖(p.1 : Euc2) - x i‖ ≤ r i := by dsimp only [r_rep] at hp; linarith only [hp, hr0 i]
        rw [hDth_fr_in i p hpr]
        exact Set.disjoint_left.mp hVsafe_K
          (hΦ_safe i _ (hρf_safe i _ _ hpr (hρw_le_d i _ (by linarith only [mem_closedBall_zero_iff.mp p.2.2, hδr_pos])))))
      (fun i p hp => by
        have hpr : ‖(p.1 : Euc2) - x i‖ ≤ r i := by dsimp only [r_rep] at hp; linarith only [hp, hr0 i]
        rw [hDth_fr_in i p hpr]
        exact Set.disjoint_left.mp hVsafe_bdy
          (hΦ_safe i _ (hρf_safe i _ _ hpr (hρw_le_d i _ (by linarith only [mem_closedBall_zero_iff.mp p.2.2, hδr_pos])))))
  -- Helper: `D_push = D_th` on `{r i / 4 ≤ ‖p.1 - x i‖}` inside `ball (x i) (r_rep i)` too!
  have hDp_eq_Dth_ann : ∀ (i : Fin m) (p : StandardHandle), r i / 4 ≤ ‖(p.1 : Euc2) - x i‖ →
      ‖(p.1 : Euc2) - x i‖ ≤ r i → D_push.disc.framing p = D_th.disc.framing p := by
    intro i p hlo hhi
    by_cases hlt : ‖(p.1 : Euc2) - x i‖ < r_rep i
    · rw [hDp_in i p hlt, hDth_fr_in i p hhi]
      exact hΦ_fix i _ (hρf_ann i _ _ hlo hhi (hρw_le_d i _ (by linarith only [mem_closedBall_zero_iff.mp p.2.2, hδr_pos]))).1
    · refine hDp_out p fun j => ?_
      by_cases hji : j = i
      · subst hji; exact not_lt.mp hlt
      · dsimp only [r_rep]; linarith only [hball_sep (Ne.symm hji) hhi, hr0 j]
  have hDp_eq_Dth_out : ∀ p : StandardHandle, (∀ i, r_rep i / 2 ≤ ‖(p.1 : Euc2) - x i‖) →
      D_push.disc.framing p = D_th.disc.framing p := by
    intro p hp
    by_cases hex : ∃ i, ‖(p.1 : Euc2) - x i‖ < r_rep i
    · rcases hex with ⟨i, hi⟩
      have hlo : r i / 4 ≤ ‖(p.1 : Euc2) - x i‖ := by have := hp i; dsimp only [r_rep] at this; linarith only [this, hr0 i]
      have hhi : ‖(p.1 : Euc2) - x i‖ ≤ r i := by dsimp only [r_rep] at hi; linarith only [hi, hr0 i]
      exact hDp_eq_Dth_ann i p hlo hhi
    · push Not at hex; exact hDp_out p hex
  -- Step 3: Restore global self-transversality on `ball (x i) (r_rep i)` inside `V_mod := V_safe \ Δ_set`!
  have hDp_balls_Vmod : ∀ (i : Fin m) (p : StandardHandle), ‖(p.1 : Euc2) - x i‖ < r_rep i →
      D_push.disc.framing p ∈ V_mod := by
    intro i p hp
    have hpr : ‖(p.1 : Euc2) - x i‖ ≤ r i := by dsimp only [r_rep] at hp; linarith only [hp, hr0 i]
    rw [hDp_in i p hp, hDth_fr_in i p hpr]
    refine ⟨hΦ_safe i _ (hρf_safe i _ _ hpr (hρw_le_d i _ (by linarith only [mem_closedBall_zero_iff.mp p.2.2, hδr_pos]))), ?_⟩
    by_cases hhalf : ‖(p.1 : Euc2) - x i‖ ≤ r i / 2
    · exact hρf_clear i _ _ hhalf (hρw_le i _ (mem_closedBall_zero_iff.mp p.2.2))
    · push Not at hhalf
      have hann := hρf_ann i _ _ (by linarith only [hhalf, hr0 i]) hpr
        (hρw_le_d i _ (by linarith only [mem_closedBall_zero_iff.mp p.2.2, hδr_pos]))
      rw [hΦ_fix i _ hann.1]; exact hann.2
  have hDp_out_tr : ∀ u v : ClosedD2, u ≠ v →
      (∀ i, r_rep i / 2 ≤ ‖(u : Euc2) - x i‖) → (∀ i, r_rep i / 2 ≤ ‖(v : Euc2) - x i‖) →
      IsManifoldTransverseAt 4 (discCoreMap4D D_push.disc) (discCoreMap4D D_push.disc) u.1 v.1 := by
    intro u v huv hu hv hEq
    -- Note `w` can lie on `S¹` only if `u = v` or `D_push.core u = D_push.core v`, both IMPOSSIBLE since `D_push.open_disj_bdy`!
    have hcoreEq : D.disc.core u = D.disc.core v := by
      have hu' := (D_push.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      have hv' := (D_push.disc.extMap_eq (v, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      have hpu : D_push.disc.core u = D.disc.core u :=
        (hDp_eq_Dth_out (u, ⟨0, mem_closedBall_self zero_le_one⟩) hu).trans (hDth_core u)
      have hpv : D_push.disc.core v = D.disc.core v :=
        (hDp_eq_Dth_out (v, ⟨0, mem_closedBall_self zero_le_one⟩) hv).trans (hDth_core v)
      rw [← hpu, ← hpv]; exact hu'.trans (hEq.trans hv'.symm)
    have hu_lt1 : ‖(u : Euc2)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp u.2) fun hu1 => by
      let pu : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      by_cases hv1 : ‖(v : Euc2)‖ = 1
      · let pv : attachingRegion := ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1⟩
        exact huv (congrArg (fun p : attachingRegion => p.1.1)
          (b_D.isEmbedding.injective ((D.disc.agrees_boundary pu).symm.trans (hcoreEq.trans (D.disc.agrees_boundary pv)))))
      · exact Set.disjoint_left.mp D.open_disj_bdy
          ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩),
            mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp v.2) hv1),
            hcoreEq.symm.trans (D.disc.agrees_boundary pu)⟩ ⟨pu, rfl⟩
    have hv_lt1 : ‖(v : Euc2)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp v.2) fun hv1 => by
      let pv : attachingRegion := ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1⟩
      exact Set.disjoint_left.mp D.open_disj_bdy
        ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hu_lt1,
          hcoreEq.trans (D.disc.agrees_boundary pv)⟩ ⟨pv, rfl⟩
    have hev_open : ∀ w : ClosedD2, ‖(w : Euc2)‖ < 1 → (∀ i, r_rep i / 2 ≤ ‖(w : Euc2) - x i‖) →
        discCoreMap4D D_push.disc =ᶠ[𝓝 w.1] discCoreMap4D D.disc := fun w hw1 hw => by
      have hO : IsOpen (Metric.ball (0 : Euc2) 1 ∩ ⋂ i : Fin m, {z : Euc2 | r i / 4 < ‖z - x i‖}) :=
        Metric.isOpen_ball.inter (isOpen_iInter_of_finite fun i =>
          isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
      refine Filter.eventually_of_mem (hO.mem_nhds ⟨mem_ball_zero_iff.mpr hw1, mem_iInter.mpr fun i => by
        show r i / 4 < ‖w.1 - x i‖; have := hw i; dsimp only [r_rep] at this; linarith only [this, hr0 i]⟩) fun z ⟨hz1, hzr⟩ => ?_
      let zc : ClosedD2 := ⟨z, mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hz1).le⟩
      change D_push.disc.extMap (handleToEuc4 (zc, ⟨0, mem_closedBall_self zero_le_one⟩)) =
        D.disc.extMap (handleToEuc4 (zc, ⟨0, mem_closedBall_self zero_le_one⟩))
      rw [D_push.disc.extMap_eq, D.disc.extMap_eq]
      by_cases hex : ∃ i, ‖z - x i‖ < r_rep i
      · rcases hex with ⟨i, hi⟩
        rw [hDp_eq_Dth_ann i (zc, ⟨0, mem_closedBall_self zero_le_one⟩) (mem_iInter.mp hzr i).le
          (by dsimp only [r_rep] at hi; linarith only [hi, hr0 i])]
        exact hDth_core zc
      · push Not at hex
        rw [hDp_out (zc, ⟨0, mem_closedBall_self zero_le_one⟩) hex]; exact hDth_core zc
    have heu := hev_open u hu_lt1 hu
    have hev := hev_open v hv_lt1 hv
    exact isManifoldTransverseAt_congr_eventuallyEq heu.symm hev.symm (hD_self u v huv) hEq
  have hSph_inj : ∀ i : Fin m, Set.InjOn D_push.disc.extMap
      (affDisc4D (x i) (r_rep i / 2) '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1})) := by
    intro i
    rintro _ ⟨_, ⟨p₁, hp₁, rfl⟩, rfl⟩ _ ⟨_, ⟨p₂, hp₂, rfl⟩, rfl⟩ hEq
    have hnorm : ∀ (p : StandardHandle), ‖(p.1 : Euc2)‖ = 1 →
        ‖(x i + (r_rep i / 2) • p.1.1) - x i‖ = r_rep i / 2 := fun p hp => by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos (hrrep_pos i)), hp, mul_one]
    have hmemD2 : ∀ (p : StandardHandle), ‖(p.1 : Euc2)‖ = 1 → x i + (r_rep i / 2) • p.1.1 ∈ ClosedD2 := fun p hp => by
      rw [mem_closedBall_zero_iff]
      have ht := norm_add_le (x i) ((r_rep i / 2) • p.1.1)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos (hrrep_pos i)), hp, mul_one] at ht
      linarith only [ht, hrrep_in i, hrrep_pos i]
    let q₁ : StandardHandle := (⟨x i + (r_rep i / 2) • p₁.1.1, hmemD2 p₁ hp₁⟩, p₁.2)
    let q₂ : StandardHandle := (⟨x i + (r_rep i / 2) • p₂.1.1, hmemD2 p₂ hp₂⟩, p₂.2)
    have hq₁_eq : affDisc4D (x i) (r_rep i / 2) (handleToEuc4 p₁) = handleToEuc4 q₁ := by
      simp [affDisc4D, handleToEuc4, q₁, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hq₂_eq : affDisc4D (x i) (r_rep i / 2) (handleToEuc4 p₂) = handleToEuc4 q₂ := by
      simp [affDisc4D, handleToEuc4, q₂, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hq₁_eq, hq₂_eq, D_push.disc.extMap_eq, D_push.disc.extMap_eq] at hEq
    have h1n : ‖(q₁.1 : Euc2) - x i‖ = r_rep i / 2 := hnorm p₁ hp₁
    have h2n : ‖(q₂.1 : Euc2) - x i‖ = r_rep i / 2 := hnorm p₂ hp₂
    rw [hDp_eq_Dth_ann i q₁ (by dsimp only [r_rep] at h1n; linarith only [h1n, hr0 i])
          (by dsimp only [r_rep] at h1n; linarith only [h1n, hr0 i]),
        hDp_eq_Dth_ann i q₂ (by dsimp only [r_rep] at h2n; linarith only [h2n, hr0 i])
          (by dsimp only [r_rep] at h2n; linarith only [h2n, hr0 i]),
        hDth_fr_in i q₁ (by dsimp only [r_rep] at h1n; linarith only [h1n, hr0 i]),
        hDth_fr_in i q₂ (by dsimp only [r_rep] at h2n; linarith only [h2n, hr0 i])] at hEq
    have hinj := hρf_inj i
      ⟨(q₁.1.1, ρ_D • q₁.2.1), ⟨mem_closedBall_iff_norm.mpr (by dsimp only [r_rep] at h1n; linarith only [h1n, hr0 i]),
        mem_closedBall_zero_iff.mpr (hρw_le i _ (mem_closedBall_zero_iff.mp q₁.2.2))⟩, rfl⟩
      ⟨(q₂.1.1, ρ_D • q₂.2.1), ⟨mem_closedBall_iff_norm.mpr (by dsimp only [r_rep] at h2n; linarith only [h2n, hr0 i]),
        mem_closedBall_zero_iff.mpr (hρw_le i _ (mem_closedBall_zero_iff.mp q₂.2.2))⟩, rfl⟩ hEq
    have hprod := congrArg euc4ToEuc2Prod hinj
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at hprod
    rcases Prod.mk.inj hprod with ⟨huEq, hwEq⟩
    have hwEq' : q₁.2.1 = q₂.2.1 := smul_right_injective Euc2 hρD_pos.ne' hwEq
    rw [hq₁_eq, hq₂_eq]; unfold handleToEuc4; rw [huEq, hwEq']
  have hAnn_disj_balls : ∀ i j (p : StandardHandle),
      r_rep i / 2 ≤ ‖(p.1 : Euc2) - x i‖ → ‖(p.1 : Euc2) - x i‖ ≤ 3 * r_rep i / 4 →
      ∀ q : StandardHandle, ‖(q.1 : Euc2) - x j‖ < r_rep j / 2 → D_push.disc.framing p ≠ D_push.disc.framing q := by
    intro i j p hlo hhi q hq hEq
    have hp_lo : r i / 4 ≤ ‖(p.1 : Euc2) - x i‖ := by dsimp only [r_rep] at hlo; linarith only [hlo, hr0 i]
    have hp_hi : ‖(p.1 : Euc2) - x i‖ ≤ r i := by dsimp only [r_rep] at hhi; linarith only [hhi, hr0 i]
    have hq_lt : ‖(q.1 : Euc2) - x j‖ < r_rep j := by linarith only [hq, hrrep_pos j]
    have hq_hi : ‖(q.1 : Euc2) - x j‖ ≤ r j := by dsimp only [r_rep] at hq_lt; linarith only [hq_lt, hr0 j]
    rw [hDp_eq_Dth_ann i p hp_lo hp_hi, hDp_in j q hq_lt, hDth_fr_in i p hp_hi, hDth_fr_in j q hq_hi] at hEq
    have hfix_p : Φ j (D.disc.extMap (euc2ProdToEuc4 (p.1.1, ρ_D • p.2.1))) =
        D.disc.extMap (euc2ProdToEuc4 (p.1.1, ρ_D • p.2.1)) := by
      apply hΦ_fix j
      by_cases hji : j = i
      · subst hji
        exact (hρf_ann j _ _ hp_lo hp_hi
          (hρw_le_d j _ (by linarith only [mem_closedBall_zero_iff.mp p.2.2, hδr_pos]))).1
      · exact hρf_ofix i j hji _ _ hp_hi (hρw_le i _ (mem_closedBall_zero_iff.mp p.2.2))
    have hD_eq : D.disc.extMap (euc2ProdToEuc4 (p.1.1, ρ_D • p.2.1)) =
        D.disc.extMap (euc2ProdToEuc4 (q.1.1, ρ_D • q.2.1)) :=
      (Φ j).toHomeomorph.injective (hfix_p.trans hEq)
    by_cases hji : j = i
    · subst hji
      have hinj := hρf_inj j
        ⟨(p.1.1, ρ_D • p.2.1), ⟨mem_closedBall_iff_norm.mpr hp_hi,
          mem_closedBall_zero_iff.mpr (hρw_le j _ (mem_closedBall_zero_iff.mp p.2.2))⟩, rfl⟩
        ⟨(q.1.1, ρ_D • q.2.1), ⟨mem_closedBall_iff_norm.mpr hq_hi,
          mem_closedBall_zero_iff.mpr (hρw_le j _ (mem_closedBall_zero_iff.mp q.2.2))⟩, rfl⟩ hD_eq
      have huEq : (p.1 : Euc2) = q.1 := by
        have := congrArg (fun z => (euc4ToEuc2Prod z).1) hinj
        simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
      rw [huEq] at hlo; linarith only [hlo, hq]
    · exact hρf_pw i j hji _ _ _ _ hp_hi (hρw_le i _ (mem_closedBall_zero_iff.mp p.2.2))
        hq_hi (hρw_le i _ (mem_closedBall_zero_iff.mp q.2.2)) hD_eq
  have hSph_disj_core : ∀ i (p : StandardHandle), ‖(p.1 : Euc2) - x i‖ = r_rep i / 2 →
      ∀ v : ClosedD2, ‖(v : Euc2) - x i‖ ≠ r_rep i / 2 → D_push.disc.framing p ≠ D_push.disc.core v := by
    intro i p hp v hv hEq
    by_cases hex : ∃ j, ‖(v : Euc2) - x j‖ < r_rep j / 2
    · rcases hex with ⟨j, hj⟩
      exact hAnn_disj_balls i j p hp.ge (by linarith only [hp, hrrep_pos i])
        (v, ⟨0, mem_closedBall_self zero_le_one⟩) hj hEq
    · push Not at hex
      have hp_lo : r i / 4 ≤ ‖(p.1 : Euc2) - x i‖ := by dsimp only [r_rep] at hp; linarith only [hp, hr0 i]
      have hp_hi : ‖(p.1 : Euc2) - x i‖ ≤ r i := by dsimp only [r_rep] at hp; linarith only [hp, hr0 i]
      rw [hDp_eq_Dth_ann i p hp_lo hp_hi, hDth_fr_in i p hp_hi] at hEq
      have hv_eq : D_push.disc.core v = D.disc.core v :=
        (hDp_eq_Dth_out (v, ⟨0, mem_closedBall_self zero_le_one⟩) hex).trans (hDth_core v)
      rw [hv_eq] at hEq
      by_cases hvr : ‖(v : Euc2) - x i‖ ≤ r i
      · have hEq' : D.disc.extMap (euc2ProdToEuc4 (p.1.1, ρ_D • p.2.1)) = D.disc.extMap (euc2ProdToEuc4 (v.1, 0)) :=
          hEq.trans (D.disc.extMap_eq (v, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        have hinj := hρf_inj i
          ⟨(p.1.1, ρ_D • p.2.1), ⟨mem_closedBall_iff_norm.mpr hp_hi,
            mem_closedBall_zero_iff.mpr (hρw_le i _ (mem_closedBall_zero_iff.mp p.2.2))⟩, rfl⟩
          ⟨(v.1, 0), ⟨mem_closedBall_iff_norm.mpr hvr, mem_closedBall_self (hρf_pos i).le⟩, rfl⟩ hEq'
        have huEq : (p.1 : Euc2) = v.1 := by
          have := congrArg (fun z => (euc4ToEuc2Prod z).1) hinj
          simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
        exact hv (huEq ▸ hp)
      · exact hρf_sph i _ _ hp (hρw_le i _ (mem_closedBall_zero_iff.mp p.2.2)) v (le_of_not_ge hvr) hEq
  obtain ⟨D', hD'_out, hD'_Vmod, hD'_tr⟩ :=
    v2Asm_localBalls_selfTransverse D_push x r_rep hrrep_pos hrrep_in hrrep_disj
      V_mod hVmod_open hVmod_K hVmod_bdy hDp_balls_Vmod hDp_out_tr hSph_inj hSph_disj_core hAnn_disj_balls
  refine ⟨D', ?_, ?_, ?_, ?_, hD'_tr⟩
  · intro p hp
    have hout_rep : ∀ i, r_rep i ≤ ‖(p.1 : Euc2) - x i‖ := fun i => by
      have := hp i; dsimp only [r_rep]; linarith only [this, hr0 i]
    rw [hD'_out p hout_rep, hDp_out p hout_rep]
    exact D.thinOnDisjointBalls_eq_outside x (fun j => 2 * r j) _ hx_in hx_disj hρD_pos hρD_1 p hp
  · rintro _ ⟨p, rfl⟩
    by_cases hex : ∃ i, ‖(p.1 : Euc2) - x i‖ < r_rep i
    · exact Or.inr (hD'_Vmod p hex)
    · push Not at hex; left
      rw [hD'_out p hex, hDp_out p hex]
      exact D.thinOnDisjointBalls_range_subset x (fun j => 2 * r j) _ hx_in hx_disj hρD_pos hρD_1 ⟨p, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    by_cases hex : ∃ i, ‖(p.1 : Euc2) - x i‖ < r_rep i
    · exact Or.inr (hD'_Vmod p hex)
    · push Not at hex; left
      rw [hD'_out p hex, hDp_out p hex]
      exact D.thinOnDisjointBalls_open_subset x (fun j => 2 * r j) _ hx_in hx_disj hρD_pos hρD_1 ⟨p, hp, rfl⟩
  · rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hΔ
    by_cases hex : ∃ i, ‖(u : Euc2) - x i‖ < r_rep i
    · exact (hD'_Vmod (u, ⟨0, mem_closedBall_self zero_le_one⟩) hex).2 hΔ
    · push Not at hex
      let pu : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      have heq : D'.disc.core u = D.disc.core u :=
        (hD'_out pu hex).trans ((hDp_out pu hex).trans (hDth_core u))
      rw [heq] at hΔ
      exact hD_out_Δ u (fun i => by have := hex i; dsimp only [r_rep] at this; linarith only [this, hr0 i]) hΔ

end SingleCapCleanPushOff

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.v2Asm_flatFiber_pushOff_preSlide_diffeo
#print axioms Poincare4DModern.Core.v2Asm_pushOff_singleCap_clean
