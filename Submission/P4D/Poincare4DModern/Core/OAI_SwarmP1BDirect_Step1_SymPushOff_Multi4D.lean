import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_SymPushOff_MultiThin4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (Part 2e-ii): Multi-Surface Symmetric Contraction & Clean Push-Off
(`OAI_SwarmP1BDirect_Step1_SymPushOff_Multi4D`)

Executes Stages 7–8 on top of `Step1MultiPrepData` + `Step1MultiThinnedData`, proving the core
simultaneous infinite-family symmetric contraction & push-off engine
`step1_multiSurface_symContract_and_pushOff`:
- Contracts every surface stage `S α` symmetrically inside its per-handle open shell `V_j α j`
  (using `S_trim α` with `torusOpenDom := P.W_big α` so `W_tor α j ⊆ P.W_big α j`),
- Builds each per-hit diffeomorphism `Φ β i` cleanly via `step1_multi_singleHit_diffeo`
  (`v2Asm_flatFiber_pushOff_preSlide_diffeo`),
- Pushes every external cap `D β` off `Δ_all := ⋃ α, Set.range (Δ α).disc.framing` via
  `v2Asm_pushOff_singleCap_clean` + `step1_smoothCap_thinNormal_disj_closed` to FULL framing
  disjointness with exact 1-hop room support!
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

section MultiSurfaceSymPushOff

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private abbrev step1CThin
    {K : Set M} {A B : Type}
    {b_S : A → FramedDiskBoundary M K} {S : ∀ α : A, SmoothModelSurfaceStage4D (b_S α)}
    {V_S : A → Set M} {V_C : ∀ α : A, Fin (S α).toThickened.genus → Bool → Set M}
    {b_D : B → FramedDiskBoundary M K} {V_D : B → Set M} {Z_avoid : Set M}
    {P : Step1MultiPrepData S V_S V_C b_D V_D Z_avoid} (T : Step1MultiThinnedData P)
    (c : Σ α : A, Fin (S α).toThickened.genus × Bool) :
    SmoothCap4D (if c.2.2 = true then (S c.1).toThickened.basisB c.2.1 else (S c.1).toThickened.basisA c.2.1) :=
  (P.C_std c.1 c.2.1 c.2.2).thinNormal (r₀ := 1 - 3 * P.δ c.1 c.2.1 c.2.2 / 4)
    (T.hρ0 c) (T.hρ1 c) (by linarith [(P.hC_bounds c.1 c.2.1 c.2.2).2.1]) (by linarith [(P.hC_bounds c.1 c.2.1 c.2.2).1])

set_option maxHeartbeats 800000 in
/-- Per-hit combined straightening + flat-fiber push-off diffeomorphism `Φ` for one hit `(β, i)`
with `T.c_hit β i = ⟨α, j, s⟩`. -/
private lemma step1_multi_singleHit_diffeo
    {K : Set M} {Z_avoid : Set M} {A B : Type}
    {b_S : A → FramedDiskBoundary M K} {S : ∀ α : A, SmoothModelSurfaceStage4D (b_S α)}
    {V_S : A → Set M} {V_C : ∀ α : A, Fin (S α).toThickened.genus → Bool → Set M}
    {b_D : B → FramedDiskBoundary M K} {V_D : B → Set M}
    (P : Step1MultiPrepData S V_S V_C b_D V_D Z_avoid) (T : Step1MultiThinnedData P)
    (Δ : ∀ α : A, SmoothCap4D (b_S α))
    (R_tube : ∀ α : A, Fin (S α).toThickened.genus → ℝ)
    (W_tor : ∀ α : A, Fin (S α).toThickened.genus → Set Euc4)
    (hR_bds : ∀ α j, 0 < R_tube α j ∧ R_tube α j ≤ 1 / 1024)
    (hW_tor : ∀ α j, W_tor α j ⊆ P.W_big α j ∧
      (S α).torusMap j '' W_tor α j ⊆
        (S α).torusMap j '' {w : Euc4 | w ∈ P.W_big α j ∧ ‖torusThickInvV w‖ < 1 + 3 * P.ρ₀ α / 4})
    (hΔ_sharp : ∀ α, Set.range (Δ α).disc.framing ⊆
      (S α).baseMap '' (handleToEuc4 '' puncturedDiscBase (S α).toThickened.genus (S α).genus_pos) ∪
        (⋃ j, (S α).torusMap j '' (W_tor α j ∩ {w : Euc4 | SymTorusInvariant (R_tube α j) w ∧
          (‖torusThickInvV w‖ ≤ 3 / 2 → (torusThickInvPhi w) 0 ≤ -(15 / 16 : ℝ) →
            |(torusThickInvPhi w) 1| ≤ 1 / 64 → (torusThickInvTheta w) 0 < -(1 / 2 : ℝ))})) ∪
        (⋃ j, (step1CThin T ⟨α, j, false⟩).symBand) ∪ (⋃ j, (step1CThin T ⟨α, j, true⟩).symBand))
    (hΔ_disj_otherVtor : ∀ α α', α ≠ α' → Disjoint (Set.range (Δ α).disc.framing) (P.V_tor α'))
    (hCstd_sub_VC_Vtor : ∀ (c : Σ α : A, Fin (S α).toThickened.genus × Bool),
      Set.range (P.C_std c.1 c.2.1 c.2.2).disc.framing ⊆ V_C c.1 c.2.1 c.2.2 ∪ P.V_tor c.1)
    (hAllBS_disj_D : ∀ β : B,
      Disjoint (⋃ α : A, ((S α).toThickened.thickening ∪ closure (P.U_tor α))) (Set.range (P.D_tf β).disc.framing))
    (β : B) (i : Fin (T.m_hit β)) :
    let RoomS : A → Set M := fun α =>
      (S α).toThickened.thickening ∪ V_S α ∪ ⋃ (j : Fin (S α).toThickened.genus) (s : Bool), V_C α j s
    let V_safe : Set M :=
      V_D β ∪ ⋃ (α : A) (_ : (V_D β ∩ RoomS α).Nonempty),
        (P.V_tor α ∪ ⋃ (j : Fin (S α).toThickened.genus) (s : Bool), V_C α j s)
    let Δ_all : Set M := ⋃ α : A, Set.range (Δ α).disc.framing
    ∃ (Φ : SmoothDiffeo4D M) (O_fix : Set M),
      IsOpen O_fix ∧
      (∀ u : ClosedD2, T.r_hit β / 4 ≤ ‖(u : Euc2) - T.x_hit β i‖ → (P.D_tf β).disc.core u ∈ O_fix) ∧
      (∀ y ∈ O_fix, Φ y = y) ∧
      (∀ y ∈ V_safe, Φ y ∈ V_safe) ∧
      (∀ u : ClosedD2, ‖(u : Euc2) - T.x_hit β i‖ ≤ T.r_hit β / 2 → Φ ((P.D_tf β).disc.core u) ∉ Δ_all) := by
  classical
  dsimp only
  let RoomS : A → Set M := fun α =>
    (S α).toThickened.thickening ∪ V_S α ∪ ⋃ (j : Fin (S α).toThickened.genus) (s : Bool), V_C α j s
  let V_safe : Set M :=
    V_D β ∪ ⋃ (α : A) (_ : (V_D β ∩ RoomS α).Nonempty),
      (P.V_tor α ∪ ⋃ (j : Fin (S α).toThickened.genus) (s : Bool), V_C α j s)
  let Δ_all : Set M := ⋃ α : A, Set.range (Δ α).disc.framing
  let IdxC := Σ α : A, Fin (S α).toThickened.genus × Bool
  let r_th : IdxC → ℝ := fun c => 1 - 3 * P.δ c.1 c.2.1 c.2.2 / 4
  let r₁_c : IdxC → ℝ := fun c => 1 - 7 * P.δ c.1 c.2.1 c.2.2 / 8
  let r'_c : IdxC → ℝ := fun c => if c.2.2 then P.r'_B c.1 c.2.1 else P.r'_A c.1 c.2.1
  have hrth0 : ∀ c : IdxC, 0 < r_th c := fun c => by dsimp only [r_th]; linarith [(P.hC_bounds c.1 c.2.1 c.2.2).2.1]
  have hrth1 : ∀ c : IdxC, r_th c < 1 := fun c => by dsimp only [r_th]; linarith [(P.hC_bounds c.1 c.2.1 c.2.2).1]
  have hrth_half_le : ∀ c : IdxC, (1 + r_th c) / 2 ≤ r'_c c := fun ⟨α, j, s⟩ => by
    dsimp only [r_th, r'_c]; cases s <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · linarith [(P.hC_bounds α j false).1, (P.hr'_bds α j).1]
    · linarith [(P.hC_bounds α j true).1, (P.hr'_bds α j).2.2.1]
  have hVj_sub_U : ∀ α j,
      (S α).torusMap j '' {w : Euc4 | w ∈ P.W_big α j ∧ ‖torusThickInvV w‖ < 1 + 3 * P.ρ₀ α / 4} ⊆ P.U_tor α :=
    fun α j => (image_mono (by exact fun _ hw => (by exact hw.1))).trans (P.hWbig α j).2.2.2.2.2.1
  -- Extract the hit data for `c₀ := T.c_hit β i` and generalize `c₀` into `(α, j, s)` cleanly!
  let c₀ : IdxC := T.c_hit β i
  let A_arc : Set Euc2 := (T.γ₁ β i '' Set.Icc (0 : ℝ) 1) ∪ ((fun r : ℝ => r • torusAntiE0) '' Set.Icc (r₁_c c₀) 1)
  let U_arc : Set Euc2 := Metric.thickening (T.δ_u β i / 2) A_arc
  obtain ⟨W_tube, inv_tube, hWt_open, hFWt_open, hinvt_cd, hleft_t, hright_t, hUarc_W_big, hUarc_noself_big⟩ := T.hTube β i
  have hUarc_sub_big : U_arc ⊆ Metric.thickening (T.δ_u β i) A_arc :=
    Metric.thickening_mono (by linarith [T.hδu0 β i]) A_arc
  have hcth_sub_big : Metric.cthickening (T.δ_u β i / 2) A_arc ⊆ Metric.thickening (T.δ_u β i) A_arc :=
    Metric.cthickening_subset_thickening
      (δ₁ := (⟨T.δ_u β i / 2, (half_pos (T.hδu0 β i)).le⟩ : NNReal)) (δ₂ := T.δ_u β i) (half_lt_self (T.hδu0 β i)) A_arc
  -- Generalize `c₀ = ⟨α, j, s⟩` via a helper taking `(α, j, s)` with `heq : c₀ = ⟨α, j, s⟩` so `cases s` reduces cleanly!
  have hMain : ∀ (α : A) (j : Fin (S α).toThickened.genus) (s : Bool) (heq : T.c_hit β i = ⟨α, j, s⟩),
      let C_self := step1CThin T ⟨α, j, s⟩
      let C_oth := step1CThin T ⟨α, j, !s⟩
      (∀ w ∈ P.W_big α j, ‖torusThickInvV w‖ < 1 + P.ρ₀ α → (S α).torusMap j w ∈ Δ_all →
        (S α).torusMap j w ∈ (S α).baseMap '' (handleToEuc4 '' puncturedDiscBase (S α).toThickened.genus (S α).genus_pos) ∨
        (‖torusThickInvV w‖ < 1 + 3 * P.ρ₀ α / 4 ∧ SymTorusInvariant (R_tube α j) w ∧
          (‖torusThickInvV w‖ ≤ 3 / 2 → (torusThickInvPhi w) 0 ≤ -(15 / 16 : ℝ) →
            |(torusThickInvPhi w) 1| ≤ 1 / 64 → (torusThickInvTheta w) 0 < -(1 / 2 : ℝ))) ∨
        (S α).torusMap j w ∈ C_self.symBand ∨
        (S α).torusMap j w ∈ C_oth.symBand) ∧
      (∀ u ∈ U_arc, ‖u‖ < 1 → ∀ w : Euc2, ‖w‖ ≤ 1 →
        C_self.disc.extMap (euc2ProdToEuc4 (u, w)) ∉
          (S α).torusMap j '' {w' : Euc4 | w' ∈ P.W_big α j ∧ ‖torusThickInvV w'‖ < 1 + P.ρ₀ α} →
        C_self.disc.extMap (euc2ProdToEuc4 (u, w)) ∈ Δ_all →
        C_self.disc.extMap (euc2ProdToEuc4 (u, w)) ∈ C_self.symBand) := by
    intro α j s heq; dsimp only
    constructor
    · intro w hwW hwv hmem
      rcases mem_iUnion.mp hmem with ⟨α', hα'⟩
      have hαEq : α = α' := by
        by_contra hne
        exact Set.disjoint_left.mp (hΔ_disj_otherVtor α' α (Ne.symm hne)) hα'
          (P.hUtor_cl_sub α (subset_closure ((P.hWbig α j).2.2.2.2.2.1 ⟨w, hwW, rfl⟩)))
      rcases hαEq with rfl
      rcases hΔ_sharp α hα' with ((hB | hW) | hCA) | hCB
      · exact Or.inl hB
      · rcases mem_iUnion.mp hW with ⟨l, w_t, ⟨hw_t, hInv, hWall⟩, hEq⟩
        rcases (hW_tor α l).2 ⟨w_t, hw_t, rfl⟩ with ⟨w', ⟨hw'W, hw'v⟩, hEq'⟩
        have hlj : l = j := by
          by_contra hne
          exact Set.disjoint_left.mp (P.hWbig_pw α hne) ⟨w', hw'W, hEq'⟩ ⟨w, hwW, hEq.symm⟩
        subst hlj
        have hww' : w' = w := by
          have := congrArg (P.inv_big α l) (hEq'.trans hEq)
          rwa [(P.hWbig α l).2.2.2.2.2.2.2.1 w' hw'W, (P.hWbig α l).2.2.2.2.2.2.2.1 w hwW] at this
        have hwt_eq : w_t = w := by
          have := congrArg (P.inv_big α l) hEq
          rwa [(P.hWbig α l).2.2.2.2.2.2.2.1 w_t ((hW_tor α l).1 hw_t),
            (P.hWbig α l).2.2.2.2.2.2.2.1 w hwW] at this
        subst hwt_eq
        exact Or.inr (Or.inl ⟨hww' ▸ hw'v, hInv, hWall⟩)
      · rcases mem_iUnion.mp hCA with ⟨l, hl⟩
        by_cases hlj : l = j
        · subst hlj; cases s
          · exact Or.inr (Or.inr (Or.inl hl))
          · exact Or.inr (Or.inr (Or.inr hl))
        · exfalso
          rcases hl with ⟨p, _, hpEq⟩
          by_cases hle : ‖(p.1 : Euc2)‖ ≤ P.r'_A α l
          · exact Set.disjoint_left.mp (P.hCA_in_av α j l)
              (step1_thinNormal_le_subset (P.C_std α l false) _ _ _ _ ⟨p, hle, rfl⟩)
              ⟨w, ⟨hwW, hwv⟩, hpEq.symm⟩
          · push Not at hle
            have hp_eq := step1_thinNormal_framing_eq_of_ge (P.C_std α l false) (T.hρ0 ⟨α, l, false⟩) (T.hρ1 ⟨α, l, false⟩)
              (hrth0 ⟨α, l, false⟩) (hrth1 ⟨α, l, false⟩) (p := p) (le_trans (hrth_half_le ⟨α, l, false⟩) hle.le)
            rw [hp_eq, P.hC_col_eq α l false p (le_trans (P.hr'_bds α l).1 hle.le)] at hpEq
            exact Set.disjoint_left.mp (P.hWbig_pw α hlj)
              ⟨_, P.hCA_col_W α l p.1.1 p.2.1 hle.le (mem_closedBall_zero_iff.mp p.1.2) (mem_closedBall_zero_iff.mp p.2.2), hpEq⟩
              ⟨w, hwW, rfl⟩
      · rcases mem_iUnion.mp hCB with ⟨l, hl⟩
        by_cases hlj : l = j
        · subst hlj; cases s
          · exact Or.inr (Or.inr (Or.inr hl))
          · exact Or.inr (Or.inr (Or.inl hl))
        · exfalso
          rcases hl with ⟨p, _, hpEq⟩
          by_cases hle : ‖(p.1 : Euc2)‖ ≤ P.r'_B α l
          · exact Set.disjoint_left.mp (P.hCB_in_av α j l)
              (step1_thinNormal_le_subset (P.C_std α l true) _ _ _ _ ⟨p, hle, rfl⟩)
              ⟨w, ⟨hwW, hwv⟩, hpEq.symm⟩
          · push Not at hle
            have hp_eq := step1_thinNormal_framing_eq_of_ge (P.C_std α l true) (T.hρ0 ⟨α, l, true⟩) (T.hρ1 ⟨α, l, true⟩)
              (hrth0 ⟨α, l, true⟩) (hrth1 ⟨α, l, true⟩) (p := p) (le_trans (hrth_half_le ⟨α, l, true⟩) hle.le)
            rw [hp_eq, P.hC_col_eq α l true p (le_trans (P.hr'_bds α l).2.2.1 hle.le)] at hpEq
            exact Set.disjoint_left.mp (P.hWbig_pw α hlj)
              ⟨_, P.hCB_col_W α l p.1.1 p.2.1 hle.le (mem_closedBall_zero_iff.mp p.1.2) (mem_closedBall_zero_iff.mp p.2.2), hpEq⟩
              ⟨w, hwW, rfl⟩
    · intro u hu hu1 w hw1 hnotSh hΔm
      let c₁ : IdxC := ⟨α, j, s⟩
      let pu : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩, ⟨w, mem_closedBall_zero_iff.mpr hw1⟩)
      have hy_eq : (step1CThin T c₁).disc.extMap (euc2ProdToEuc4 (u, w)) = (step1CThin T c₁).disc.framing pu :=
        step1_disc_extMap_fr (step1CThin T c₁) pu
      have hy_open : (step1CThin T c₁).disc.framing pu ∈
          (P.C_std α j s).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
        step1_thinNormal_open_subset (P.C_std α j s) _ _ _ _ ⟨pu, mem_ball_zero_iff.mpr hu1, rfl⟩
      rcases mem_iUnion.mp hΔm with ⟨α', hα'⟩
      rcases hΔ_sharp α' hα' with ((hB | hW) | hCA) | hCB
      · exfalso
        have hSmem : (step1CThin T c₁).disc.framing pu ∈ (S α').toThickened.thickening := by
          rw [(S α').thickening_eq]; exact Or.inl (hy_eq ▸ hB)
        by_cases hαeq : α = α'
        · rcases hαeq with rfl; exact Set.disjoint_left.mp (P.hC_disj_S α j s) hy_open hSmem
        · exact Set.disjoint_left.mp (P.hC_disj_otherS α j s α' hαeq)
            (step1_thinNormal_range_subset (P.C_std α j s) _ _ _ _ ⟨pu, rfl⟩) hSmem
      · exfalso
        rcases mem_iUnion.mp hW with ⟨l, w_t, ⟨hw_t, _⟩, hEq⟩
        have hl_Vl := (hW_tor α' l).2 ⟨w_t, hw_t, rfl⟩
        rw [hEq, hy_eq] at hl_Vl
        by_cases hαeq : α = α'
        · rcases hαeq with rfl
          by_cases hlj : j = l
          · rcases hlj with rfl
            rcases hl_Vl with ⟨w', ⟨hw'W, hw'v⟩, hw'Eq⟩
            exact hnotSh ⟨w', ⟨hw'W, by linarith [(P.hρ₀_bds α).1]⟩, hw'Eq.trans hy_eq.symm⟩
          · rcases hl_Vl with ⟨w', ⟨hw'W, hw'v⟩, hw'Eq⟩
            cases s
            · by_cases hle : ‖u‖ ≤ P.r'_A α j
              · exact Set.disjoint_left.mp (P.hCA_in_av α l j)
                  (step1_thinNormal_le_subset (P.C_std α j false) _ _ _ _ ⟨pu, hle, rfl⟩)
                  ⟨w', ⟨hw'W, by linarith [(P.hρ₀_bds α).1]⟩, hw'Eq⟩
              · push Not at hle
                have hp_eq := step1_thinNormal_framing_eq_of_ge (P.C_std α j false) (T.hρ0 ⟨α, j, false⟩) (T.hρ1 ⟨α, j, false⟩)
                  (hrth0 ⟨α, j, false⟩) (hrth1 ⟨α, j, false⟩) (p := pu) (le_trans (hrth_half_le ⟨α, j, false⟩) hle.le)
                have hfr := hp_eq.trans (P.hC_col_eq α j false pu (le_trans (P.hr'_bds α j).1 hle.le))
                exact Set.disjoint_left.mp (P.hWbig_pw α (Ne.symm hlj)) ⟨w', hw'W, hw'Eq⟩
                  ⟨_, P.hCA_col_W α j u w hle.le hu1.le hw1, hfr.symm⟩
            · by_cases hle : ‖u‖ ≤ P.r'_B α j
              · exact Set.disjoint_left.mp (P.hCB_in_av α l j)
                  (step1_thinNormal_le_subset (P.C_std α j true) _ _ _ _ ⟨pu, hle, rfl⟩)
                  ⟨w', ⟨hw'W, by linarith [(P.hρ₀_bds α).1]⟩, hw'Eq⟩
              · push Not at hle
                have hp_eq := step1_thinNormal_framing_eq_of_ge (P.C_std α j true) (T.hρ0 ⟨α, j, true⟩) (T.hρ1 ⟨α, j, true⟩)
                  (hrth0 ⟨α, j, true⟩) (hrth1 ⟨α, j, true⟩) (p := pu) (le_trans (hrth_half_le ⟨α, j, true⟩) hle.le)
                have hfr := hp_eq.trans (P.hC_col_eq α j true pu (le_trans (P.hr'_bds α j).2.2.1 hle.le))
                exact Set.disjoint_left.mp (P.hWbig_pw α (Ne.symm hlj)) ⟨w', hw'W, hw'Eq⟩
                  ⟨_, P.hCB_col_W α j u w hle.le hu1.le hw1, hfr.symm⟩
        · exact Set.disjoint_left.mp (P.hVtor_disj_otherC α' α j s (Ne.symm hαeq))
            (P.hUtor_cl_sub α' (subset_closure (hVj_sub_U α' l hl_Vl)))
            (step1_thinNormal_range_subset (P.C_std α j s) _ _ _ _ ⟨pu, rfl⟩)
      · rcases mem_iUnion.mp hCA with ⟨l, hl⟩
        let c' : IdxC := ⟨α', l, false⟩
        by_cases hcc : c' = c₁
        · have htr : ∀ c'' : IdxC, c' = c'' →
              (step1CThin T c₁).disc.extMap (euc2ProdToEuc4 (u, w)) ∈ (step1CThin T c'').symBand := by
            rintro _ rfl; exact hl
          exact htr c₁ hcc
        · exfalso
          have hne0 : c' ≠ T.c_hit β i := heq.symm ▸ hcc
          have hAv : ∀ c'' : IdxC, T.c_hit β i = c'' →
              (step1CThin T c'').disc.extMap (euc2ProdToEuc4 (u, w)) ∉ Set.range (step1CThin T c').disc.framing := by
            rintro _ rfl
            exact T.hAvoid_otherC_tube β i c' hne0 u (hUarc_sub_big hu) hu1.le w hw1
          exact hAv c₁ heq (step1_symBand_subset_range _ hl)
      · rcases mem_iUnion.mp hCB with ⟨l, hl⟩
        let c' : IdxC := ⟨α', l, true⟩
        by_cases hcc : c' = c₁
        · have htr : ∀ c'' : IdxC, c' = c'' →
              (step1CThin T c₁).disc.extMap (euc2ProdToEuc4 (u, w)) ∈ (step1CThin T c'').symBand := by
            rintro _ rfl; exact hl
          exact htr c₁ hcc
        · exfalso
          have hne0 : c' ≠ T.c_hit β i := heq.symm ▸ hcc
          have hAv : ∀ c'' : IdxC, T.c_hit β i = c'' →
              (step1CThin T c'').disc.extMap (euc2ProdToEuc4 (u, w)) ∉ Set.range (step1CThin T c').disc.framing := by
            rintro _ rfl
            exact T.hAvoid_otherC_tube β i c' hne0 u (hUarc_sub_big hu) hu1.le w hw1
          exact hAv c₁ heq (step1_symBand_subset_range _ hl)
  -- Now package `Φ_push` via `v2Asm_flatFiber_pushOff_preSlide_diffeo` with explicit `(α, j, s)`!
  have hPush_pre : ∀ (α : A) (j : Fin (S α).toThickened.genus) (s : Bool) (heq : T.c_hit β i = ⟨α, j, s⟩),
      ∃ Φ_push : SmoothDiffeo4D M,
        (∀ y : M,
          y ∉ (step1CThin T c₀).disc.extMap '' {z : Euc4 | z ∈ W_tube ∧ (euc4ToEuc2Prod z).1 ∈ U_arc ∧
            ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} →
          y ∉ (S α).torusMap j '' {w : Euc4 | w ∈ P.W_big α j ∧ ‖torusThickInvV w‖ < 1 + P.ρ₀ α} →
          Φ_push y = y) ∧
        (∀ w : Euc2, ‖w‖ ≤ 1 →
          Φ_push ((step1CThin T c₀).disc.extMap (euc2ProdToEuc4 (T.u_hit β i, w))) ∉ Δ_all) := by
    intro α j s heq
    obtain ⟨hΔ_sh, hΔ_tb⟩ := hMain α j s heq
    have htr : ∀ c'' : IdxC, T.c_hit β i = c'' →
        IsOpen ((step1CThin T c'').disc.extMap '' W_tube) ∧
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_tube ((step1CThin T c'').disc.extMap '' W_tube) ∧
        (∀ z ∈ W_tube, inv_tube ((step1CThin T c'').disc.extMap z) = z) ∧
        (∀ y ∈ (step1CThin T c'').disc.extMap '' W_tube, (step1CThin T c'').disc.extMap (inv_tube y) = y) ∧
        (∀ z ∈ W_tube, (euc4ToEuc2Prod z).1 ∈ U_arc → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → ∀ p : StandardHandle,
          (step1CThin T c'').disc.extMap z = (step1CThin T c'').disc.framing p → handleToEuc4 p = z) := by
      rintro _ rfl
      exact ⟨hFWt_open, hinvt_cd, hleft_t, hright_t, fun z hz hu => hUarc_noself_big z hz (hUarc_sub_big hu)⟩
    obtain ⟨hFWt', hinvt', hlt', hrt', hns'⟩ := htr ⟨α, j, s⟩ heq
    have hγ1_1' : T.γ₁ β i 1 = r₁_c ⟨α, j, s⟩ • torusAntiE0 := by rw [← heq]; exact T.hγ₁_1 β i
    have hγ1_le' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖T.γ₁ β i t‖ ≤ r₁_c ⟨α, j, s⟩ := by rw [← heq]; exact T.hγ₁_le β i
    have hray_U : ∀ r : ℝ, r₁_c ⟨α, j, s⟩ ≤ r → r ≤ 1 → r • torusAntiE0 ∈ U_arc := fun r hlo hhi =>
      Metric.self_subset_thickening (half_pos (T.hδu0 β i)) A_arc (Or.inr ⟨r, ⟨by rwa [show r₁_c c₀ = r₁_c ⟨α, j, s⟩ from congrArg r₁_c heq], hhi⟩, rfl⟩)
    have hCall : ∃ Φ_push : SmoothDiffeo4D M,
        (∀ y : M,
          y ∉ (step1CThin T ⟨α, j, s⟩).disc.extMap '' {z : Euc4 | z ∈ W_tube ∧ (euc4ToEuc2Prod z).1 ∈ U_arc ∧
            ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} →
          y ∉ (S α).torusMap j '' {w : Euc4 | w ∈ P.W_big α j ∧ ‖torusThickInvV w‖ < 1 + P.ρ₀ α} →
          Φ_push y = y) ∧
        (∀ w : Euc2, ‖w‖ ≤ 1 →
          Φ_push ((step1CThin T ⟨α, j, s⟩).disc.extMap (euc2ProdToEuc4 (T.u_hit β i, w))) ∉ Δ_all) := by
      cases s
      · exact v2Asm_flatFiber_pushOff_preSlide_diffeo (S α) j false (step1CThin T ⟨α, j, false⟩) (step1CThin T ⟨α, j, true⟩)
          (r_col_s := P.r'_A α j) (r_col_o := P.r'_B α j)
          (by linarith [(P.hr'_bds α j).1, (P.hC_bounds α j false).2.1]) (P.hr'_bds α j).2.1
          (P.hC_bounds α j false).2.2.1 (P.hC_bounds α j false).2.2.2
          (by linarith [(P.hr'_bds α j).2.2.1, (P.hC_bounds α j true).2.1])
          (P.hC_bounds α j true).2.2.1 (P.hC_bounds α j true).2.2.2
          (fun p hp => (step1_thinNormal_framing_eq_of_ge (P.C_std α j false) _ _ _ _ (p := p) (le_trans (hrth_half_le ⟨α, j, false⟩) hp)).trans
            (P.hC_col_eq α j false p (le_trans (P.hr'_bds α j).1 hp)))
          (fun p hp => (step1_thinNormal_framing_eq_of_ge (P.C_std α j true) _ _ _ _ (p := p) (le_trans (hrth_half_le ⟨α, j, true⟩) hp)).trans
            (P.hC_col_eq α j true p (le_trans (P.hr'_bds α j).2.2.1 hp)))
          (P.hWbig α j).1 (P.hWbig α j).2.2.1 (P.hWbig α j).2.2.2.1 (P.hWbig α j).2.2.2.2.1
          (P.hWbig α j).2.2.2.2.2.2.1 (P.hWbig α j).2.2.2.2.2.2.2.1 (P.hWbig α j).2.2.2.2.2.2.2.2.1
          (P.hWbig α j).2.2.2.2.2.2.2.2.2 (P.hcov_th α j) (P.hcov_ph α j)
          (hR_bds α j).1 (hR_bds α j).2 (P.hρ₀_bds α).1 (P.hρ₀_bds α).2 (P.hρ₀_col α j).1
          ((P.hCA_in_av α j j).mono_left (step1_thinNormal_le_subset (P.C_std α j false) _ _ _ _))
          ((P.hCB_in_av α j j).mono_left (step1_thinNormal_le_subset (P.C_std α j true) _ _ _ _))
          (P.hCA_col_W α j) (P.hCB_col_W α j) Δ_all hΔ_sh
          hWt_open hFWt' hinvt' hlt' hrt' Metric.isOpen_thickening
          (fun u hu => hUarc_W_big u (hUarc_sub_big hu)) hns' hΔ_tb
          (by dsimp only [r₁_c]; linarith [(P.hC_bounds α j false).2.1])
          (by dsimp only [r₁_c]; linarith [(P.hr'_bds α j).1, (P.hC_bounds α j false).1])
          (T.hγ₁_cd β i) (T.hγ₁_inj β i) (T.hγ₁_imm β i) (T.hγ₁_0 β i) hγ1_1' hγ1_le'
          (fun u hu => Metric.self_subset_thickening (half_pos (T.hδu0 β i)) A_arc (Or.inl hu)) hray_U
      · exact v2Asm_flatFiber_pushOff_preSlide_diffeo (S α) j true (step1CThin T ⟨α, j, true⟩) (step1CThin T ⟨α, j, false⟩)
          (r_col_s := P.r'_B α j) (r_col_o := P.r'_A α j)
          (by linarith [(P.hr'_bds α j).2.2.1, (P.hC_bounds α j true).2.1]) (P.hr'_bds α j).2.2.2
          (P.hC_bounds α j true).2.2.1 (P.hC_bounds α j true).2.2.2
          (by linarith [(P.hr'_bds α j).1, (P.hC_bounds α j false).2.1])
          (P.hC_bounds α j false).2.2.1 (P.hC_bounds α j false).2.2.2
          (fun p hp => (step1_thinNormal_framing_eq_of_ge (P.C_std α j true) _ _ _ _ (p := p) (le_trans (hrth_half_le ⟨α, j, true⟩) hp)).trans
            (P.hC_col_eq α j true p (le_trans (P.hr'_bds α j).2.2.1 hp)))
          (fun p hp => (step1_thinNormal_framing_eq_of_ge (P.C_std α j false) _ _ _ _ (p := p) (le_trans (hrth_half_le ⟨α, j, false⟩) hp)).trans
            (P.hC_col_eq α j false p (le_trans (P.hr'_bds α j).1 hp)))
          (P.hWbig α j).1 (P.hWbig α j).2.2.1 (P.hWbig α j).2.2.2.1 (P.hWbig α j).2.2.2.2.1
          (P.hWbig α j).2.2.2.2.2.2.1 (P.hWbig α j).2.2.2.2.2.2.2.1 (P.hWbig α j).2.2.2.2.2.2.2.2.1
          (P.hWbig α j).2.2.2.2.2.2.2.2.2 (P.hcov_th α j) (P.hcov_ph α j)
          (hR_bds α j).1 (hR_bds α j).2 (P.hρ₀_bds α).1 (P.hρ₀_bds α).2 (P.hρ₀_col α j).2
          ((P.hCB_in_av α j j).mono_left (step1_thinNormal_le_subset (P.C_std α j true) _ _ _ _))
          ((P.hCA_in_av α j j).mono_left (step1_thinNormal_le_subset (P.C_std α j false) _ _ _ _))
          (P.hCB_col_W α j) (P.hCA_col_W α j) Δ_all hΔ_sh
          hWt_open hFWt' hinvt' hlt' hrt' Metric.isOpen_thickening
          (fun u hu => hUarc_W_big u (hUarc_sub_big hu)) hns' hΔ_tb
          (by dsimp only [r₁_c]; linarith [(P.hC_bounds α j true).2.1])
          (by dsimp only [r₁_c]; linarith [(P.hr'_bds α j).2.2.1, (P.hC_bounds α j true).1])
          (T.hγ₁_cd β i) (T.hγ₁_inj β i) (T.hγ₁_imm β i) (T.hγ₁_0 β i) hγ1_1' hγ1_le'
          (fun u hu => Metric.self_subset_thickening (half_pos (T.hδu0 β i)) A_arc (Or.inl hu)) hray_U
    have hback : ∀ c'' : IdxC, c'' = ⟨α, j, s⟩ →
        ∃ Φ_push : SmoothDiffeo4D M,
          (∀ y : M,
            y ∉ (step1CThin T c'').disc.extMap '' {z : Euc4 | z ∈ W_tube ∧ (euc4ToEuc2Prod z).1 ∈ U_arc ∧
              ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} →
            y ∉ (S α).torusMap j '' {w : Euc4 | w ∈ P.W_big α j ∧ ‖torusThickInvV w‖ < 1 + P.ρ₀ α} →
            Φ_push y = y) ∧
          (∀ w : Euc2, ‖w‖ ≤ 1 →
            Φ_push ((step1CThin T c'').disc.extMap (euc2ProdToEuc4 (T.u_hit β i, w))) ∉ Δ_all) := by
      rintro _ rfl; exact hCall
    exact hback c₀ heq
  obtain ⟨Φ_push, hpush_out, hpush_clear⟩ := hPush_pre c₀.1 c₀.2.1 c₀.2.2 rfl
  let Φ : SmoothDiffeo4D M := (T.Φ_str β i).trans Φ_push
  let B_str_i : Set M := (P.C_std c₀.1 c₀.2.1 c₀.2.2).disc.extMap ''
    Metric.closedBall (euc2ProdToEuc4 (T.u_hit β i, 0)) (T.r_max β i)
  let Tube_cl : Set M := (step1CThin T c₀).disc.extMap ''
    (euc2ProdToEuc4 '' ((Metric.cthickening (T.δ_u β i / 2) A_arc ∩ ClosedD2) ×ˢ ClosedD2))
  have hTubeCl_cl : IsClosed Tube_cl := by
    have hcth_cl : IsClosed (Metric.cthickening (T.δ_u β i / 2) A_arc) := Metric.isClosed_cthickening
    exact ((((isCompact_closedBall (0 : Euc2) 1).of_isClosed_subset
      (hcth_cl.inter isClosed_closedBall) inter_subset_right).prod (isCompact_closedBall _ _)).image
        euc2ProdToEuc4CLM.continuous |>.image (step1CThin T c₀).disc.contMDiff_extMap.continuous).isClosed
  have hBstr_cl : IsClosed B_str_i :=
    ((isCompact_closedBall _ _).image (P.C_std c₀.1 c₀.2.1 c₀.2.2).disc.contMDiff_extMap.continuous).isClosed
  let O_fix : Set M := (B_str_i ∪ Tube_cl ∪ closure (P.U_tor c₀.1))ᶜ
  have hOfix_open : IsOpen O_fix := ((hBstr_cl.union hTubeCl_cl).union isClosed_closure).isOpen_compl
  have hHit_ov : (V_D β ∩ RoomS c₀.1).Nonempty := by
    have hxD2 : T.x_hit β i ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by linarith [T.hx_in β i, T.hr0 β])
    have huD2 : T.u_hit β i ∈ ClosedD2 := mem_closedBall_zero_iff.mpr
      (by linarith [(T.hcu β i).1, (P.hC_bounds c₀.1 c₀.2.1 c₀.2.2).1])
    refine ⟨(P.D_tf β).disc.core ⟨T.x_hit β i, hxD2⟩,
      T.hx_VD β i ⟨T.x_hit β i, hxD2⟩ (by rw [sub_self, norm_zero]; exact mul_nonneg (by norm_num) (T.hr0 β).le), ?_⟩
    have hrng : (P.D_tf β).disc.core ⟨T.x_hit β i, hxD2⟩ ∈ Set.range (P.C_std c₀.1 c₀.2.1 c₀.2.2).disc.framing := by
      rw [← step1_disc_extMap_core (P.D_tf β) ⟨T.x_hit β i, hxD2⟩, (T.hcu β i).2]
      exact ⟨(⟨T.u_hit β i, huD2⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
        (step1_disc_extMap_core (P.C_std c₀.1 c₀.2.1 c₀.2.2) ⟨T.u_hit β i, huD2⟩).symm⟩
    rcases hCstd_sub_VC_Vtor c₀ hrng with hVC | hVt
    · exact Or.inr (mem_iUnion₂.mpr ⟨c₀.2.1, c₀.2.2, hVC⟩)
    · exact Or.inl (Or.inr (P.hVtor_sub c₀.1 hVt))
  have hΦ_fix : ∀ y ∈ O_fix, Φ y = y := fun y hy => by
    change Φ_push (T.Φ_str β i y) = y
    have hyB : y ∉ B_str_i := fun h => hy (Or.inl (Or.inl h))
    rw [T.hStr_fix β i y hyB]
    refine hpush_out y ?_ ?_
    · rintro ⟨z, ⟨_, hzu, hzu1, hzw1⟩, rfl⟩
      exact hy (Or.inl (Or.inr ⟨z, ⟨euc4ToEuc2Prod z,
        ⟨⟨Metric.thickening_subset_cthickening _ _ hzu, mem_closedBall_zero_iff.mpr hzu1⟩,
          mem_closedBall_zero_iff.mpr hzw1⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩, rfl⟩))
    · rintro ⟨w, ⟨hwW, _⟩, rfl⟩
      exact hy (Or.inr (subset_closure ((P.hWbig c₀.1 c₀.2.1).2.2.2.2.2.1 ⟨w, hwW, rfl⟩)))
  refine ⟨Φ, O_fix, hOfix_open, ?_, hΦ_fix, ?_, ?_⟩
  · intro u hu
    have hu_Kout : (P.D_tf β).disc.core u ∈
        discCoreMap4D (P.D_tf β).disc '' (ClosedD2 \ Metric.ball (T.x_hit β i) (T.r_hit β / 4)) :=
      ⟨u.1, ⟨u.2, by rw [mem_ball_iff_norm]; linarith⟩, step1_disc_extMap_core (P.D_tf β) u⟩
    rintro ((hB | hT) | hS)
    · exact Set.disjoint_left.mp (T.hBstr_disj_Kout β i) hB hu_Kout
    · rcases hT with ⟨_, ⟨⟨u', w'⟩, ⟨⟨hu'c, hu'1⟩, hw'1⟩, rfl⟩, hEq⟩
      exact T.hAvoid_Kout β i u' (hcth_sub_big hu'c) (mem_closedBall_zero_iff.mp hu'1) w' (mem_closedBall_zero_iff.mp hw'1)
        (hEq ▸ hu_Kout)
    · exact Set.disjoint_left.mp (P.hVtor_disj_D c₀.1 β) (P.hUtor_cl_sub c₀.1 hS)
        ((P.D_tf β).disc.range_core_subset ⟨u, rfl⟩)
  · intro y hy
    refine step1_diffeo_mapsTo_of_eq_outside Φ (fun z hz => hΦ_fix z ?_) hy
    rintro ((hB | hT) | hS)
    · exact hz (T.hBstr_safe β i hB)
    · rcases hT with ⟨_, ⟨⟨u', w'⟩, ⟨⟨_, hu'1⟩, hw'1⟩, rfl⟩, rfl⟩
      have hrng : (step1CThin T c₀).disc.extMap (euc2ProdToEuc4 (u', w')) ∈
          Set.range (P.C_std c₀.1 c₀.2.1 c₀.2.2).disc.framing :=
        step1_thinNormal_range_subset (P.C_std c₀.1 c₀.2.1 c₀.2.2) _ _ _ _
          ⟨(⟨u', hu'1⟩, ⟨w', hw'1⟩), (step1_disc_extMap_fr (step1CThin T c₀) _).symm⟩
      rcases hCstd_sub_VC_Vtor c₀ hrng with hVC | hVt
      · exact hz (Or.inr (mem_iUnion₂.mpr ⟨c₀.1, hHit_ov, Or.inr (mem_iUnion₂.mpr ⟨c₀.2.1, c₀.2.2, hVC⟩)⟩))
      · exact hz (Or.inr (mem_iUnion₂.mpr ⟨c₀.1, hHit_ov, Or.inl hVt⟩))
    · exact hz (Or.inr (mem_iUnion₂.mpr ⟨c₀.1, hHit_ov, Or.inl (P.hUtor_cl_sub c₀.1 hS)⟩))
  · intro u hu
    change Φ_push (T.Φ_str β i ((P.D_tf β).disc.core u)) ∉ Δ_all
    have hy0_eq : (P.D_tf β).disc.core u = (P.D_tf β).disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
      (step1_disc_extMap_core (P.D_tf β) u).symm
    by_cases hInC : T.Φ_str β i ((P.D_tf β).disc.core u) ∈ Set.range (step1CThin T c₀).disc.framing
    · rw [hy0_eq] at hInC ⊢
      obtain ⟨w, hw1, hwEq⟩ := T.hStr_hit β i u.1 hu hInC
      rw [hwEq]; exact hpush_clear w hw1
    · let y₁ := T.Φ_str β i ((P.D_tf β).disc.core u)
      have hy1_mem : y₁ ∈ B_str_i ∪ (discCoreMap4D (P.D_tf β).disc '' Metric.closedBall (T.x_hit β i) (T.r_hit β / 2)) := by
        by_cases hB : (P.D_tf β).disc.core u ∈ B_str_i
        · exact Or.inl (T.hStr_pres β i _ hB)
        · exact Or.inr ⟨u.1, mem_closedBall_iff_norm.mpr hu,
            (hy0_eq.symm.trans (T.hStr_fix β i _ hB).symm)⟩
      have hy1_not_BS : y₁ ∉ ⋃ α' : A, ((S α').toThickened.thickening ∪ closure (P.U_tor α')) := by
        by_cases hB : (P.D_tf β).disc.core u ∈ B_str_i
        · intro hBS; rcases mem_iUnion.mp hBS with ⟨α', hα'⟩
          exact Set.disjoint_left.mp (T.hBstr_disj_BS β i α') (T.hStr_pres β i _ hB) hα'
        · rw [show y₁ = (P.D_tf β).disc.core u from T.hStr_fix β i _ hB]
          exact fun h => Set.disjoint_left.mp (hAllBS_disj_D β) h ((P.D_tf β).disc.range_core_subset ⟨u, rfl⟩)
      have hfix1 : Φ_push y₁ = y₁ := by
        refine hpush_out y₁ ?_ ?_
        · rintro ⟨z, ⟨_, _, hzu1, hzw1⟩, hEq⟩
          let p : StandardHandle := (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hzu1⟩,
            ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hzw1⟩)
          exact hInC ⟨p, ((step1CThin T c₀).disc.extMap_eq p).symm.trans ((congrArg _ (euc2ProdToEuc4_euc4ToEuc2Prod z)).trans hEq)⟩
        · rintro ⟨w, ⟨hwW, _⟩, hEq⟩
          exact hy1_not_BS (mem_iUnion.mpr ⟨c₀.1, Or.inr (subset_closure ((P.hWbig c₀.1 c₀.2.1).2.2.2.2.2.1 ⟨w, hwW, hEq⟩))⟩)
      change Φ_push y₁ ∉ Δ_all; rw [hfix1]
      intro hΔm
      rcases mem_iUnion.mp hΔm with ⟨α', hα'⟩
      rcases hΔ_sharp α' hα' with ((hB | hW) | hCA) | hCB
      · exact hy1_not_BS (mem_iUnion.mpr ⟨α', Or.inl (by rw [(S α').thickening_eq]; exact Or.inl hB)⟩)
      · rcases mem_iUnion.mp hW with ⟨l, w_t, ⟨hw_t, _⟩, hEq⟩
        exact hy1_not_BS (mem_iUnion.mpr ⟨α', Or.inr (subset_closure (hVj_sub_U α' l ((hW_tor α' l).2 ⟨w_t, hw_t, hEq⟩)))⟩)
      · rcases mem_iUnion.mp hCA with ⟨l, hl⟩
        let c' : IdxC := ⟨α', l, false⟩
        by_cases hcc : c' = c₀
        · exact hInC (hcc ▸ step1_symBand_subset_range _ hl)
        · exact Set.disjoint_left.mp (T.hAvoid_ball_otherC β i c' hcc) (step1_symBand_subset_range _ hl) hy1_mem
      · rcases mem_iUnion.mp hCB with ⟨l, hl⟩
        let c' : IdxC := ⟨α', l, true⟩
        by_cases hcc : c' = c₀
        · exact hInC (hcc ▸ step1_symBand_subset_range _ hl)
        · exact Set.disjoint_left.mp (T.hAvoid_ball_otherC β i c' hcc) (step1_symBand_subset_range _ hl) hy1_mem

set_option maxHeartbeats 800000 in
/-- **Multi-Surface Simultaneous Symmetric Contraction & Push-Off (`step1_multiSurface_symContract_and_pushOff`)**:
Simultaneously contracts any locally-finite countable family of pairwise-disjoint surface stages
`S α` (equipped with handle caps `C_cap α j s`) into caps `Δ α : SmoothCap4D (b_S α)` while
pushing every external cap `D β : SmoothCap4D (b_D β)` completely off
`⋃ α, Set.range (Δ α).disc.framing`, avoiding closed `Z_avoid`, with exact 1-hop room support. -/
theorem step1_multiSurface_symContract_and_pushOff
    (orient : SmoothOrientation4D M) {K : Set M} {Z_avoid : Set M} (hZ_closed : IsClosed Z_avoid)
    {A B : Type} [Countable A] [Countable B]
    {b_S : A → FramedDiskBoundary M K} (S : ∀ α : A, SmoothModelSurfaceStage4D (b_S α))
    (C_cap : ∀ (α : A) (j : Fin (S α).toThickened.genus) (s : Bool),
      SmoothCap4D (if s = true then (S α).toThickened.basisB j else (S α).toThickened.basisA j))
    (V_S : A → Set M) (hVS_open : ∀ α, IsOpen (V_S α))
    (hVS_tor : ∀ α j, (S α).torusMap j '' modelPuncturedTorus4D ⊆ V_S α)
    (hVS_K : ∀ α, Disjoint (V_S α) K) (hVS_Z : ∀ α, Disjoint (V_S α) Z_avoid)
    (hS_open_Z : ∀ α, Disjoint ((S α).toThickened.thickening \ Set.range (b_S α).map) Z_avoid)
    (V_C : ∀ α : A, Fin (S α).toThickened.genus → Bool → Set M)
    (hVC_open : ∀ α j s, IsOpen (V_C α j s))
    (hVC_sub : ∀ α j s, (C_cap α j s).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_C α j s)
    (hVC_K : ∀ α j s, Disjoint (V_C α j s) K)
    (hVC_Z : ∀ α j s, Disjoint (V_C α j s) Z_avoid)
    (hVC_S : ∀ α j s α', Disjoint (V_C α j s) (S α').toThickened.thickening)
    {b_D : B → FramedDiskBoundary M K} (D : ∀ β : B, SmoothCap4D (b_D β))
    (V_D : B → Set M) (hVD_open : ∀ β, IsOpen (V_D β))
    (hVD_sub : ∀ β, (D β).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_D β)
    (hVD_K : ∀ β, Disjoint (V_D β) K)
    (hVD_Z : ∀ β, Disjoint (V_D β) Z_avoid)
    (hVD_S : ∀ β α, Disjoint (V_D β) (S α).toThickened.thickening)
    (hVC_bdyD : ∀ α j s β, Disjoint (V_C α j s) (Set.range (b_D β).map))
    (hVD_bdyD : ∀ β β', Disjoint (V_D β) (Set.range (b_D β').map))
    (hS_pw : Pairwise fun α₁ α₂ => Disjoint (S α₁).toThickened.thickening (S α₂).toThickened.thickening)
    (hD_bdy_pw : Pairwise fun β₁ β₂ => Disjoint (Set.range (b_D β₁).map) (Set.range (b_D β₂).map))
    (hD_bdy_S : ∀ β α, Disjoint (Set.range (b_D β).map) (S α).toThickened.thickening)
    (hLF_S : LocallyFinite (fun α : A =>
      (S α).toThickened.thickening ∪ V_S α ∪ ⋃ (j : Fin (S α).toThickened.genus) (s : Bool), V_C α j s))
    (hLF_D : LocallyFinite (fun β : B => V_D β ∪ Set.range (b_D β).map)) :
    let RoomS : A → Set M := fun α =>
      (S α).toThickened.thickening ∪ V_S α ∪ ⋃ (j : Fin (S α).toThickened.genus) (s : Bool), V_C α j s
    ∃ (Δ : ∀ α : A, SmoothCap4D (b_S α)) (D' : ∀ β : B, SmoothCap4D (b_D β)),
      (∀ α, (Δ α).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        ((S α).toThickened.thickening \ Set.range (b_S α).map) ∪ V_S α ∪
          ⋃ (j : Fin (S α).toThickened.genus) (s : Bool), V_C α j s) ∧
      (∀ α, Set.range (Δ α).disc.framing ⊆ RoomS α) ∧
      (∀ α, Disjoint ((Δ α).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Z_avoid) ∧
      (∀ α α', α ≠ α' → Disjoint ((Δ α).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (S α').toThickened.thickening) ∧
      (∀ β, (D' β).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        V_D β ∪ ⋃ (α : A) (_ : (V_D β ∩ RoomS α).Nonempty),
          (V_S α ∪ ⋃ (j : Fin (S α).toThickened.genus) (s : Bool), V_C α j s)) ∧
      (∀ β, Disjoint ((D' β).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Z_avoid) ∧
      (∀ β β', Disjoint ((D' β).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (Set.range (b_D β').map)) ∧
      (∀ β α, Disjoint (Set.range (D' β).disc.framing) (Set.range (Δ α).disc.framing)) := by
  classical
  dsimp only
  let RoomS : A → Set M := fun α =>
    (S α).toThickened.thickening ∪ V_S α ∪ ⋃ (j : Fin (S α).toThickened.genus) (s : Bool), V_C α j s
  let IdxC := Σ α : A, Fin (S α).toThickened.genus × Bool
  obtain ⟨P⟩ := step1_multi_prep_stages123 orient hZ_closed S C_cap V_S hVS_open hVS_tor hVS_K hVS_Z
    V_C hVC_open hVC_sub hVC_K hVC_S D V_D hVD_open hVD_sub hVD_K hVD_S hVC_bdyD hVD_bdyD
    hS_pw hD_bdy_pw hD_bdy_S hLF_S hLF_D
  obtain ⟨T⟩ := step1_multi_prep_stages456 hZ_closed hVS_Z hVC_open hVC_Z hVD_open hVD_Z hVD_S
    hVC_bdyD hD_bdy_S hLF_S hLF_D P
  have hCstd_sub_VC_Vtor : ∀ c : IdxC, Set.range (P.C_std c.1 c.2.1 c.2.2).disc.framing ⊆ V_C c.1 c.2.1 c.2.2 ∪ P.V_tor c.1 := by
    rintro ⟨α, j, s⟩ _ ⟨p, rfl⟩
    rcases step1_cap_range_subset_open_union_bdy (P.C_std α j s) ⟨p, rfl⟩ with hO | hB
    · exact P.hC_open α j s hO
    · right
      have htor : Set.range (if s = true then (S α).toThickened.basisB j else (S α).toThickened.basisA j).map ⊆
          (S α).torusMap j '' modelPuncturedTorus4D := by
        cases s
        · exact (S α).basisA_subset_bdry j |>.trans sdiff_subset
        · exact (S α).basisB_subset_bdry j |>.trans sdiff_subset
      rcases htor hB with ⟨w, hw, hwEq⟩
      exact P.hUtor_cl_sub α (subset_closure ((P.hWbig α j).2.2.2.2.2.1 ⟨w, (P.hWbig α j).2.1 hw, hwEq⟩))
  have hDtf_sub : ∀ β : B, Set.range (P.D_tf β).disc.framing ⊆ V_D β ∪ Set.range (b_D β).map := fun β =>
    (step1_cap_range_subset_open_union_bdy (P.D_tf β)).trans (union_subset_union_left _ (P.hD_open β))
  have hAllBS_disj_D : ∀ β : B,
      Disjoint (⋃ α : A, ((S α).toThickened.thickening ∪ closure (P.U_tor α))) (Set.range (P.D_tf β).disc.framing) := fun β =>
    disjoint_iUnion_left.mpr fun α => Disjoint.union_left
      (Disjoint.mono_right (hDtf_sub β) (Disjoint.union_right (hVD_S β α).symm (hD_bdy_S β α).symm))
      ((P.hVtor_disj_D α β).mono_left (P.hUtor_cl_sub α))
  let V_safe : B → Set M := fun β =>
    V_D β ∪ ⋃ (α : A) (_ : (V_D β ∩ RoomS α).Nonempty),
      (P.V_tor α ∪ ⋃ (j : Fin (S α).toThickened.genus) (s : Bool), V_C α j s)
  have hVsafe_open : ∀ β, IsOpen (V_safe β) := fun β =>
    (hVD_open β).union (isOpen_iUnion fun α => isOpen_iUnion fun _ =>
      (P.hVtor_open α).union (isOpen_iUnion fun j => isOpen_iUnion fun s => hVC_open α j s))
  have hVsafe_K : ∀ β, Disjoint (V_safe β) K := fun β =>
    (hVD_K β).union_left (disjoint_iUnion_left.mpr fun α => disjoint_iUnion_left.mpr fun _ =>
      ((hVS_K α).mono_left (P.hVtor_sub α)).union_left (disjoint_iUnion_left.mpr fun j => disjoint_iUnion_left.mpr fun s => hVC_K α j s))
  have hVsafe_Z : ∀ β, Disjoint (V_safe β) Z_avoid := fun β =>
    (hVD_Z β).union_left (disjoint_iUnion_left.mpr fun α => disjoint_iUnion_left.mpr fun _ =>
      ((hVS_Z α).mono_left (P.hVtor_sub α)).union_left (disjoint_iUnion_left.mpr fun j => disjoint_iUnion_left.mpr fun s => hVC_Z α j s))
  have hVsafe_bdy : ∀ β β', Disjoint (V_safe β) (Set.range (b_D β').map) := fun β β' =>
    (hVD_bdyD β β').union_left (disjoint_iUnion_left.mpr fun α => disjoint_iUnion_left.mpr fun _ =>
      ((P.hVtor_disj_D α β').mono_right fun y hy => by
        rcases hy with ⟨q, rfl⟩; exact ⟨q.1, (P.D_tf β').disc.agrees_boundary q⟩).union_left
        (disjoint_iUnion_left.mpr fun j => disjoint_iUnion_left.mpr fun s => hVC_bdyD α j s β'))
  -- Stage 7: Per-handle sharp symmetric contraction of EVERY `S α` on `S_trim α` (`torusOpenDom := P.W_big α`)!
  let V_j : ∀ α : A, Fin (S α).toThickened.genus → Set M := fun α j =>
    (S α).torusMap j '' {w : Euc4 | w ∈ P.W_big α j ∧ ‖torusThickInvV w‖ < 1 + 3 * P.ρ₀ α / 4}
  have hVj_open : ∀ α j, IsOpen (V_j α j) := fun α j => by
    have hsub_open : IsOpen {w : Euc4 | w ∈ P.W_big α j ∧ ‖torusThickInvV w‖ < 1 + 3 * P.ρ₀ α / 4} := by
      have hcont : ContinuousOn (fun w => ‖torusThickInvV w‖) (P.W_big α j) :=
        (((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn.mono
          (P.hWbig α j).2.2.2.1).norm
      exact hcont.isOpen_inter_preimage (P.hWbig α j).1 isOpen_Iio
    exact isOpen_image_of_contMDiffOn_bijective_fderiv ((S α).isOpen_torusOpenDom j)
      ((S α).contMDiffOn_torusMap j) ((S α).bij_fderiv_torusMap j)
      hsub_open (fun _ hw => (P.hWbig α j).2.2.1 hw.1)
  have hVj_sub_U : ∀ α j, V_j α j ⊆ P.U_tor α := fun α j =>
    (image_mono (by exact fun _ hw => (by exact hw.1))).trans (P.hWbig α j).2.2.2.2.2.1
  have hΔ_ex : ∀ α : A, ∃ (Δ_α : SmoothCap4D (b_S α)) (R_tube_α : Fin (S α).toThickened.genus → ℝ)
      (W_tor_α : Fin (S α).toThickened.genus → Set Euc4),
      (∀ j, 0 < R_tube_α j ∧ R_tube_α j ≤ 1 / 1024) ∧
      (∀ j, W_tor_α j ⊆ P.W_big α j ∧ (S α).torusMap j '' W_tor_α j ⊆ V_j α j) ∧
      Set.range Δ_α.disc.framing ⊆
        (S α).baseMap '' (handleToEuc4 '' puncturedDiscBase (S α).toThickened.genus (S α).genus_pos) ∪
          (⋃ j, (S α).torusMap j '' (W_tor_α j ∩ {w : Euc4 | SymTorusInvariant (R_tube_α j) w ∧
            (‖torusThickInvV w‖ ≤ 3 / 2 → (torusThickInvPhi w) 0 ≤ -(15 / 16 : ℝ) →
              |(torusThickInvPhi w) 1| ≤ 1 / 64 → (torusThickInvTheta w) 0 < -(1 / 2 : ℝ))})) ∪
          (⋃ j, (step1CThin T ⟨α, j, false⟩).symBand) ∪ (⋃ j, (step1CThin T ⟨α, j, true⟩).symBand) ∧
      Δ_α.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        ((S α).toThickened.thickening \ Set.range (b_S α).map) ∪
          (⋃ j, (step1CThin T ⟨α, j, false⟩).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
          (⋃ j, (step1CThin T ⟨α, j, true⟩).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
          (⋃ j, V_j α j) := fun α => by
    let S_trim : SmoothModelSurfaceStage4D (b_S α) := { S α with
      torusOpenDom := P.W_big α
      isOpen_torusOpenDom := fun j => (P.hWbig α j).1
      contMDiffOn_torusMap := fun j => ((S α).contMDiffOn_torusMap j).mono (P.hWbig α j).2.2.1
      bij_fderiv_torusMap := fun j x hx => (S α).bij_fderiv_torusMap j x ((P.hWbig α j).2.2.1 hx)
      torus_subset_dom := fun j => (P.hWbig α j).2.1 }
    obtain ⟨Δ_α, -, R_tube_α, W_tor_α, -, -, hR, hW, hSharp, hOpen⟩ :=
      step1_symmetricContractSurfaceStage_perHandle S_trim
        (fun j => step1CThin T ⟨α, j, false⟩) (fun j => (P.hC_disj_S α j false).mono_left (step1_thinNormal_open_subset _ _ _ _ _))
        (fun j => step1CThin T ⟨α, j, true⟩) (fun j => (P.hC_disj_S α j true).mono_left (step1_thinNormal_open_subset _ _ _ _ _))
        (V_j α) (hVj_open α)
        (fun j _ ⟨w, hw, hwEq⟩ => by
          refine ⟨w, ⟨(P.hWbig α j).2.1 hw, ?_⟩, hwEq⟩
          rcases hw with ⟨⟨⟨θ, φ⟩, v⟩, ⟨-, -⟩, rfl⟩
          have hinv := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
            (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
          rw [hinv.2.2]; linarith [mem_closedBall_zero_iff.mp v.2, (P.hρ₀_bds α).1])
        (fun j => (hVS_K α).mono_left ((hVj_sub_U α j).trans ((subset_closure.trans (P.hUtor_cl_sub α)).trans (P.hVtor_sub α))))
        (fun j => (P.hVtor_disj_bS α).mono_left ((hVj_sub_U α j).trans (subset_closure.trans (P.hUtor_cl_sub α))))
    exact ⟨Δ_α, R_tube_α, W_tor_α, hR, fun j => ⟨(hW j).2.2.1, (hW j).2.2.2.2⟩, hSharp, hOpen⟩
  choose Δ R_tube W_tor hR_bds hW_tor hΔ_sharp hΔ_open using hΔ_ex
  have hΔ_open_R : ∀ α, (Δ α).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      ((S α).toThickened.thickening \ Set.range (b_S α).map) ∪ V_S α ∪
        ⋃ (j : Fin (S α).toThickened.genus) (s : Bool), V_C α j s := fun α y hy => by
    rcases hΔ_open α hy with ((hB | hCA) | hCB) | hV
    · exact Or.inl (Or.inl hB)
    · rcases mem_iUnion.mp hCA with ⟨j, hj⟩
      rcases P.hC_open α j false (step1_thinNormal_open_subset _ _ _ _ _ hj) with hVC | hVt
      · exact Or.inr (mem_iUnion₂.mpr ⟨j, false, hVC⟩)
      · exact Or.inl (Or.inr (P.hVtor_sub α hVt))
    · rcases mem_iUnion.mp hCB with ⟨j, hj⟩
      rcases P.hC_open α j true (step1_thinNormal_open_subset _ _ _ _ _ hj) with hVC | hVt
      · exact Or.inr (mem_iUnion₂.mpr ⟨j, true, hVC⟩)
      · exact Or.inl (Or.inr (P.hVtor_sub α hVt))
    · rcases mem_iUnion.mp hV with ⟨j, hj⟩
      exact Or.inl (Or.inr (P.hVtor_sub α (P.hUtor_cl_sub α (subset_closure (hVj_sub_U α j hj)))))
  have hΔ_sub_R : ∀ α, Set.range (Δ α).disc.framing ⊆ RoomS α := fun α y hy => by
    rcases step1_cap_range_subset_open_union_bdy (Δ α) hy with hO | hB
    · rcases hΔ_open_R α hO with (hS | hVS) | hVC
      · exact Or.inl (Or.inl hS.1)
      · exact Or.inl (Or.inr hVS)
      · exact Or.inr hVC
    · exact Or.inl (Or.inl ((S α).toThickened.bdry_subset hB))
  let Δ_all : Set M := ⋃ α : A, Set.range (Δ α).disc.framing
  have hΔall_cl : IsClosed Δ_all :=
    (hLF_S.subset hΔ_sub_R).isClosed_iUnion fun α => (step1_isCompact_capRange (Δ α)).isClosed
  have hΔ_disj_otherVtor : ∀ α α', α ≠ α' → Disjoint (Set.range (Δ α).disc.framing) (P.V_tor α') := fun α α' hne => by
    refine Disjoint.mono_left (hΔ_sharp α) (Disjoint.union_left (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_) ?_)
    · exact (P.hVtor_disj_otherS α' α hne.symm).symm.mono_left (by rw [(S α).thickening_eq]; exact subset_union_left)
    · refine disjoint_iUnion_left.mpr fun j => (P.hVtor_pw hne).mono_left
        ((hW_tor α j).2.trans ((hVj_sub_U α j).trans (subset_closure.trans (P.hUtor_cl_sub α)))) |>.mono_left (image_mono inter_subset_left)
    · refine disjoint_iUnion_left.mpr fun j => (P.hVtor_disj_otherC α' α j false hne.symm).symm.mono_left
        ((step1_symBand_subset_range _).trans (step1_thinNormal_range_subset _ _ _ _ _))
    · refine disjoint_iUnion_left.mpr fun j => (P.hVtor_disj_otherC α' α j true hne.symm).symm.mono_left
        ((step1_symBand_subset_range _).trans (step1_thinNormal_range_subset _ _ _ _ _))
  -- Stage 8: Push every `D_tf β` off `Δ_all` cleanly and thin to full framing disjointness!
  have hPush_ex : ∀ β : B, ∃ D_fin : SmoothCap4D (b_D β),
      D_fin.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_safe β ∧
      Disjoint (Set.range D_fin.disc.framing) Δ_all := fun β => by
    have hΦ_ex := fun i : Fin (T.m_hit β) =>
      step1_multi_singleHit_diffeo P T Δ R_tube W_tor hR_bds hW_tor hΔ_sharp hΔ_disj_otherVtor
        hCstd_sub_VC_Vtor hAllBS_disj_D β i
    choose Φ O_fix hOfix_open hOfix_sub hΦ_fix hΦ_safe hΦ_clear using hΦ_ex
    have hD_out_Δ : ∀ u : ClosedD2, (∀ i : Fin (T.m_hit β), T.r_hit β / 4 ≤ ‖(u : Euc2) - T.x_hit β i‖) →
        (P.D_tf β).disc.core u ∉ Δ_all := fun u hu hΔm => by
      have hu_K : (P.D_tf β).disc.core u ∈
          discCoreMap4D (P.D_tf β).disc '' (ClosedD2 \ ⋃ i : Fin (T.m_hit β), Metric.ball (T.x_hit β i) (T.r_hit β / 4)) :=
        ⟨u.1, ⟨u.2, fun hU => by
          rcases mem_iUnion.mp hU with ⟨i, hi⟩
          have h1 := mem_ball_iff_norm.mp hi; linarith [hu i]⟩, step1_disc_extMap_core (P.D_tf β) u⟩
      rcases mem_iUnion.mp hΔm with ⟨α, hα⟩
      rcases hΔ_sharp α hα with ((hB | hW) | hCA) | hCB
      · exact Set.disjoint_left.mp (hAllBS_disj_D β)
          (mem_iUnion.mpr ⟨α, Or.inl (by rw [(S α).thickening_eq]; exact Or.inl hB)⟩)
          ((P.D_tf β).disc.range_core_subset ⟨u, rfl⟩)
      · rcases mem_iUnion.mp hW with ⟨l, w_t, ⟨hw_t, _⟩, hEq⟩
        exact Set.disjoint_left.mp (hAllBS_disj_D β)
          (mem_iUnion.mpr ⟨α, Or.inr (subset_closure (hVj_sub_U α l ((hW_tor α l).2 ⟨w_t, hw_t, hEq⟩)))⟩)
          ((P.D_tf β).disc.range_core_subset ⟨u, rfl⟩)
      · rcases mem_iUnion.mp hCA with ⟨l, hl⟩
        exact Set.disjoint_left.mp (T.hAvoid_out_all β ⟨α, l, false⟩) (step1_symBand_subset_range _ hl) hu_K
      · rcases mem_iUnion.mp hCB with ⟨l, hl⟩
        exact Set.disjoint_left.mp (T.hAvoid_out_all β ⟨α, l, true⟩) (step1_symBand_subset_range _ hl) hu_K
    obtain ⟨D_push, -, -, hDp_open, hDp_core_disj, -⟩ :=
      v2Asm_pushOff_singleCap_clean (P.D_tf β) (P.hD_self_tr β) Δ_all hΔall_cl (V_safe β)
        (hVsafe_open β) (hVsafe_K β) (hVsafe_bdy β β) (T.x_hit β) (fun _ => T.r_hit β)
        (fun _ => T.hr0 β) (T.hx_in β) (T.hx_sep β)
        (fun i u hu => Or.inl (T.hx_VD β i u hu)) (T.hx_nodp β) hD_out_Δ
        Φ O_fix hOfix_open hOfix_sub hΦ_fix hΦ_safe hΦ_clear
    have hbD_disj_Δ : Disjoint (Set.range (b_D β).map) Δ_all :=
      disjoint_iUnion_right.mpr fun α =>
        Disjoint.mono_right (hΔ_sharp α) (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
          ((hD_bdy_S β α).mono_right (by rw [(S α).thickening_eq]; exact subset_union_left))
          (disjoint_iUnion_right.mpr fun l => ((P.hVtor_disj_D α β).symm.mono
            (fun y hy => by rcases hy with ⟨q, rfl⟩; exact ⟨q.1, (P.D_tf β).disc.agrees_boundary q⟩)
            ((image_mono inter_subset_left).trans ((hW_tor α l).2.trans ((hVj_sub_U α l).trans (subset_closure.trans (P.hUtor_cl_sub α))))))))
          (disjoint_iUnion_right.mpr fun l => Disjoint.mono_right
            ((step1_symBand_subset_range _).trans ((step1_thinNormal_range_subset _ _ _ _ _).trans (hCstd_sub_VC_Vtor ⟨α, l, false⟩)))
            (Disjoint.union_right (hVC_bdyD α l false β).symm ((P.hVtor_disj_D α β).symm.mono_left
              fun y hy => by rcases hy with ⟨q, rfl⟩; exact ⟨q.1, (P.D_tf β).disc.agrees_boundary q⟩))))
          (disjoint_iUnion_right.mpr fun l => Disjoint.mono_right
            ((step1_symBand_subset_range _).trans ((step1_thinNormal_range_subset _ _ _ _ _).trans (hCstd_sub_VC_Vtor ⟨α, l, true⟩)))
            (Disjoint.union_right (hVC_bdyD α l true β).symm ((P.hVtor_disj_D α β).symm.mono_left
              fun y hy => by rcases hy with ⟨q, rfl⟩; exact ⟨q.1, (P.D_tf β).disc.agrees_boundary q⟩))))
    obtain ⟨D_fin, -, hDf_open, -, -, hDf_disj⟩ :=
      step1_smoothCap_thinNormal_disj_closed D_push hΔall_cl hDp_core_disj hbD_disj_Δ
    refine ⟨D_fin, hDf_open.trans (hDp_open.trans (union_subset ((P.hD_open β).trans subset_union_left) sdiff_subset)), hDf_disj⟩
  choose D' hD'_open hD'_disj using hPush_ex
  refine ⟨Δ, D', hΔ_open_R, hΔ_sub_R, ?_, ?_, ?_, ?_, ?_,
    fun β α => (hD'_disj β).mono_right (subset_iUnion (fun α' : A => Set.range (Δ α').disc.framing) α)⟩
  · intro α
    exact ((hS_open_Z α).union_left (hVS_Z α)).union_left
      (disjoint_iUnion_left.mpr fun j => disjoint_iUnion_left.mpr fun s => hVC_Z α j s) |>.mono_left (hΔ_open_R α)
  · intro α α' hne
    refine Disjoint.mono_left (hΔ_open α) (Disjoint.union_left (Disjoint.union_left (Disjoint.union_left
      ((hS_pw hne).mono_left sdiff_subset) ?_) ?_) ?_)
    · exact disjoint_iUnion_left.mpr fun j => (P.hC_disj_otherS α j false α' hne).mono_left
        ((step1_thinNormal_open_subset _ _ _ _ _).trans fun _ h => by rcases h with ⟨p, _, rfl⟩; exact ⟨p, rfl⟩)
    · exact disjoint_iUnion_left.mpr fun j => (P.hC_disj_otherS α j true α' hne).mono_left
        ((step1_thinNormal_open_subset _ _ _ _ _).trans fun _ h => by rcases h with ⟨p, _, rfl⟩; exact ⟨p, rfl⟩)
    · exact disjoint_iUnion_left.mpr fun j => (P.hVtor_disj_otherS α α' hne).mono_left
        ((hVj_sub_U α j).trans (subset_closure.trans (P.hUtor_cl_sub α)))
  · intro β
    exact (hD'_open β).trans (union_subset_union_right _ (iUnion₂_mono fun α _ => union_subset_union_left _ (P.hVtor_sub α)))
  · intro β; exact (hVsafe_Z β).mono_left (hD'_open β)
  · intro β β'; exact (hVsafe_bdy β β').mono_left (hD'_open β)

end MultiSurfaceSymPushOff

end Poincare4DModern.Core
