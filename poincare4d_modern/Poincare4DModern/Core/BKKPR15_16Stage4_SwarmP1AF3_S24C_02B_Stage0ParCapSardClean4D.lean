import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_02A_Round1SpecAndInitSetup4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_01B1_TopCapPrepAndSingleStep4D

/-!
# Frontier #3 Stage-4 `Sub2.4` Accelerator — Module 02B: Stage-0 `R = 1/2` Sard Clean Sweep on `C_par0`
(`BKKPR15_16Stage4_SwarmP1AF3_S24C_02B_Stage0ParCapSardClean4D`)

Performs Stage-0 `C¹`-small collar-preserving (`1/2 ≤ ‖p.1‖` fixed!) Sard cleaning on the initial
parallel subcaps `init.C_par0 x` (`x : SwarmOblig2BParBranchIdx S1 init.hG_eq`) while leaving ALL
base caps `M_0 := s24cInitBaseCap outCaps` 100% untouched:

1. **`s24c_single_parCap_clean_step`**: exact `R = 1/2` 3-pass `C¹`-small `collarShear` clean step:
   - Pass (i): `swarmW09B_disc_make_self_transverse_collar` at `R = 1/2`,
   - Pass (ii): `swarmW09B_disc_make_transverse_to_discs_and_avoid_collar` at `R = 1/2` against
     finitely many previous caps `E_prev` and finite `Z_avoid`,
   - Pass (iii): finite induction via `sub32_single_hit_sard_shift` eliminating every
     `DP(D) ∩ E_MB` hit,
   preserving exact framing on `{1/2 ≤ ‖p.1‖}`, `Set.range D'.disc.framing ⊆ Set.range D.disc.framing`,
   and every `SwarmFilledPairing r η_pair Z_obs` against `E_MB` at the EXACT same radius `η_pair`!
2. **`S24CStage0CleanDataGen` / `S24CStage0CleanData` & `s24c_exists_stage0_clean`**:
   Countable locally-finite sweep over all `x : SwarmOblig2BParBranchIdx S1 init.hG_eq`, eliminating
   every triple point involving `M_0` (`C_par x ∩ C_par y ∩ M_0`, `C_par x ∩ M_0 m₁ ∩ M_0 m₂`,
   `C_par x ∩ DP(M_0 m)`, `DP(C_par x) ∩ M_0 m`), making every `C_par x` self-transverse and
   mutually transverse to every `C_par y` (`x ≠ y`), and preserving all `sub24_r1PreSlab2` diameters,
   all Stage-1 / `v0Stage4Obs` / `v0ModelArchedCrescent` / `s24cParTorusShellUnion` clearances, and
   all `SwarmFilledPairing r (sub24_r1SlabQuarter η_fill) (extra05_bodyAndNeckSlabObs Qv)`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with 0 `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

/-! ## Section 1: Single-Cap `R = 1/2` 3-Pass `C¹`-Small Sard Clean Step -/

section SingleParCapCleanStep

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma s24c_02b_extMap_core_eq {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (x : ClosedD2) :
    D.extMap (euc2ProdToEuc4 (x.1, 0)) = D.core x := by
  have h : euc2ProdToEuc4 (x.1, 0) = handleToEuc4 (x, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩) := rfl
  rw [h, D.extMap_eq]; rfl

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma s24c_02b_compact_closed_avoid {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {F : A × Euc 2 → M} (hF : Continuous F) {Z : Set M} (hZ_cl : IsClosed Z)
    (h0 : ∀ a : A, F (a, 0) ∉ Z) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (a : A) (v : Euc 2), ‖v‖ < ε → F (a, v) ∉ Z := by
  have hU : IsOpen (F ⁻¹' Zᶜ) := hZ_cl.isOpen_compl.preimage hF
  have hpt : ∀ a : A, ∃ U_a : Set A, ∃ r_a : ℝ,
      IsOpen U_a ∧ a ∈ U_a ∧ 0 < r_a ∧ U_a ×ˢ Metric.ball (0 : Euc 2) r_a ⊆ F ⁻¹' Zᶜ := fun a => by
    obtain ⟨U_a, V_a, hUa, hVa, haU, h0V, hsub⟩ :=
      isOpen_prod_iff.mp hU a (0 : Euc 2) (h0 a)
    obtain ⟨r_a, hr0, hrsub⟩ := Metric.isOpen_iff.mp hVa 0 h0V
    exact ⟨U_a, r_a, hUa, haU, hr0, (Set.prod_mono Subset.rfl hrsub).trans hsub⟩
  choose U_a r_a hUa haU hr0 hsub using hpt
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U_a hUa (fun a _ => mem_iUnion.mpr ⟨a, haU a⟩)
  by_cases hne : s.Nonempty
  · refine ⟨s.inf' hne r_a, (Finset.lt_inf'_iff hne).mpr fun a _ => hr0 a, fun a v hv => ?_⟩
    obtain ⟨a₀, ha₀s, haU₀⟩ := mem_iUnion₂.mp (hs (Set.mem_univ a))
    have hlt : ‖v‖ < r_a a₀ := hv.trans_le (Finset.inf'_le (f := r_a) ha₀s)
    exact hsub a₀ ⟨haU₀, mem_ball_zero_iff.mpr hlt⟩
  · refine ⟨1, zero_lt_one, fun a _ _ => ?_⟩
    obtain ⟨a₀, ha₀s, _⟩ := mem_iUnion₂.mp (hs (Set.mem_univ a))
    exact (hne ⟨a₀, ha₀s⟩).elim

omit [SecondCountableTopology M] in
private lemma s24c_02b_quant_stab_left (orient : SmoothOrientation4D M)
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (D : SmoothCap4D b₁) (E : SmoothCap4D b₂)
    (hInner : ∀ (x y : ClosedD2), D.disc.core x = E.disc.core y → ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1)
    (hTransv : ∀ (x y : ClosedD2), D.disc.core x = E.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D E.disc) x.1 y.1 ≠ 0)
    {τ : ℝ} (hτ : 0 < τ) :
    {p : ClosedD2 × ClosedD2 | D.disc.core p.1 = E.disc.core p.2}.Finite ∧
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1 / 2)
        (φ : Euc 2 → Euc 2) (hφ_cd : ContDiff ℝ ∞ φ)
        (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
        (hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4),
        (∀ u : Euc 2, ‖φ u‖ < ε ∧ ‖fderiv ℝ φ u‖ < ε) →
        let D' := D.collarShear hr₀_pos hr₀_lt (by norm_num) φ hφ_cd hφ_supp hφ_bd
        ∃ e : {p : ClosedD2 × ClosedD2 | D.disc.core p.1 = E.disc.core p.2} ≃
            {p : ClosedD2 × ClosedD2 | D'.disc.core p.1 = E.disc.core p.2},
          ∀ p, ‖(e p).1.1.1 - p.1.1.1‖ < τ ∧ ‖(e p).1.2.1 - p.1.2.1‖ < τ ∧
            manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D E.disc)
              (e p).1.1.1 (e p).1.2.1 =
            manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D E.disc)
              p.1.1.1 p.1.2.1 := by
  obtain ⟨hFin, ε, hε0, hstab⟩ := sub32_quant_transverse_stability_disc_pair orient D.disc E.disc
    (by norm_num : (1 / 2 : ℝ) ≤ 1) le_rfl D.bij_fderiv E.bij_fderiv hInner hTransv hτ
  refine ⟨hFin, ε, hε0, fun {r₀} hr₀_pos hr₀_lt φ hφ_cd hφ_supp hφ_bd hφ_lt => ?_⟩
  obtain ⟨_, e0, he0⟩ := hstab hr₀_pos hr₀_lt (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    φ (fun _ => 0) hφ_cd contDiff_const hφ_supp (fun _ _ => rfl) hφ_bd (fun _ => by simp)
    hφ_lt (fun _ => by simp [fderiv_const_apply, hε0])
  let D' := D.collarShear hr₀_pos hr₀_lt (by norm_num) φ hφ_cd hφ_supp hφ_bd
  let D₂' := collarShearDisc E.disc (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    le_rfl (fun _ => 0) contDiff_const (fun _ _ => rfl) (fun _ => by simp) E.bij_fderiv
  have hD2_core : ∀ y : ClosedD2, D₂'.core y = E.disc.core y := fun y => by
    dsimp only [D₂']
    rw [collarShearDisc_core_eq E.disc (by norm_num) (by norm_num) le_rfl _ contDiff_const _ _ E.bij_fderiv y,
      s24c_02b_extMap_core_eq E.disc y]
  have hD2_map : discCoreMap4D D₂' = discCoreMap4D E.disc := by
    funext u; dsimp only [D₂']
    rw [collarShearDisc_discCoreMap4D_eq E.disc (by norm_num) (by norm_num) le_rfl _ contDiff_const _ _ E.bij_fderiv]
    rfl
  let eCongr : {p : ClosedD2 × ClosedD2 | D'.disc.core p.1 = D₂'.core p.2} ≃
      {p : ClosedD2 × ClosedD2 | D'.disc.core p.1 = E.disc.core p.2} :=
    { toFun := fun q => ⟨q.1, q.2.trans (hD2_core q.1.2)⟩
      invFun := fun q => ⟨q.1, q.2.trans (hD2_core q.1.2).symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨e0.trans eCongr, fun p => ?_⟩
  have h := he0 p
  refine ⟨by simpa [eCongr, Subtype.dist_eq, dist_eq_norm] using h.1,
    by simpa [eCongr, Subtype.dist_eq, dist_eq_norm] using h.2.1, ?_⟩
  have h22 := h.2.2; rw [hD2_map] at h22; exact h22

set_option maxHeartbeats 1200000 in
omit [SecondCountableTopology M] in
/-- **Single-Cap `R = 1/2` 3-Pass `C¹`-Small Sard Clean Step (`s24c_single_parCap_clean_step`)**:
Exact `R = 1/2` analogue of `sub32_single_topCap_clean_step` (fixing `{1/2 ≤ ‖p.1‖}` identically!). -/
theorem s24c_single_parCap_clean_step
    {r : M → HalfLine} (hr : Continuous r) (orient : SmoothOrientation4D M)
    (η_pair : ControlRadius) {Z_obs : Set M} (hZobs_cl : IsClosed Z_obs)
    {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    {r_hit : ℝ} (hrhit0 : 0 < r_hit) (hrhit_lt : r_hit < 1 / 2)
    (hD_self_central : ∀ x y : ClosedD2, x ≠ y → D.disc.core x = D.disc.core y → ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 / 2)
    {mP : ℕ} {KP : Fin mP → Set M} {bP : ∀ j : Fin mP, FramedDiskBoundary M (KP j)}
    (E_prev : ∀ j : Fin mP, SmoothCap4D (bP j))
    (hD_prev_central : ∀ (j : Fin mP) (x y : ClosedD2), D.disc.core x = (E_prev j).disc.core y → ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1)
    (hD_bdy_prev : ∀ j : Fin mP, Disjoint (Set.range D.disc.framing) (Set.range (bP j).map))
    {mB : ℕ} {KB : Fin mB → Set M} {bB : ∀ j : Fin mB, FramedDiskBoundary M (KB j)}
    (E_MB : ∀ j : Fin mB, SmoothCap4D (bB j))
    (hHit_in : ∀ (j : Fin mB) (u v : ClosedD2), D.disc.core u = (E_MB j).disc.core v → ‖u.1‖ < r_hit ∧ ‖v.1‖ < 1 / 2)
    (hHit_tr : ∀ (j : Fin mB) (u v : ClosedD2), D.disc.core u = (E_MB j).disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D D.disc) (discCoreMap4D (E_MB j).disc) u.1 v.1)
    (pair_MB : ∀ j : Fin mB, SwarmV5.SwarmFilledPairing r η_pair Z_obs D.disc.core (E_MB j).disc.core
      {p : ClosedD2 × ClosedD2 | D.disc.core p.1 = (E_MB j).disc.core p.2}
      (fun p => manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D (E_MB j).disc) p.1.1 p.2.1))
    {Z_avoid : Set M} (hZav_fin : Z_avoid.Finite)
    (hZav_central : ∀ x : ClosedD2, D.disc.core x ∈ Z_avoid → ‖x.1‖ < 1 / 2)
    {ClosedAvoid : Set M} (hCl_cl : IsClosed ClosedAvoid)
    (hCl_av : ∀ x : ClosedD2, ‖x.1‖ < 1 / 2 → D.disc.core x ∉ ClosedAvoid)
    (hMB_cross_sub_Z : ∀ j₁ j₂ : Fin mB, j₁ ≠ j₂ → ∀ v₁ v₂ : ClosedD2,
      (E_MB j₁).disc.core v₁ = (E_MB j₂).disc.core v₂ → (E_MB j₁).disc.core v₁ ∈ Z_avoid)
    (hMB_dp_sub_Z : ∀ j : Fin mB, ∀ v₁ v₂ : ClosedD2, v₁ ≠ v₂ →
      (E_MB j).disc.core v₁ = (E_MB j).disc.core v₂ → (E_MB j).disc.core v₁ ∈ Z_avoid) :
    ∃ D' : SmoothCap4D b,
      Set.range D'.disc.framing ⊆ Set.range D.disc.framing ∧
      (∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ → D'.disc.framing p = D.disc.framing p) ∧
      D'.disc.doublePoints.Finite ∧
      (∀ x y : ClosedD2, x ≠ y → D'.disc.core x = D'.disc.core y → ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 / 2) ∧
      (∀ (j : Fin mP) (x y : ClosedD2), D'.disc.core x = (E_prev j).disc.core y →
        ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 ∧
        IsManifoldTransverseAt 4 (discCoreMap4D D'.disc) (discCoreMap4D (E_prev j).disc) x.1 y.1) ∧
      (∀ j : Fin mP, {p : ClosedD2 × ClosedD2 | D'.disc.core p.1 = (E_prev j).disc.core p.2}.Finite) ∧
      Disjoint (Set.range D'.disc.core) Z_avoid ∧
      (∀ x : ClosedD2, ‖x.1‖ < 1 / 2 → D'.disc.core x ∉ ClosedAvoid) ∧
      (∀ (j : Fin mB) (u v : ClosedD2), D'.disc.core u = (E_MB j).disc.core v → ‖u.1‖ < r_hit ∧ ‖v.1‖ < 1 / 2) ∧
      (∀ (j : Fin mB) (u v : ClosedD2), D'.disc.core u = (E_MB j).disc.core v →
        IsManifoldTransverseAt 4 (discCoreMap4D D'.disc) (discCoreMap4D (E_MB j).disc) u.1 v.1) ∧
      (∀ j : Fin mB, Nonempty (SwarmV5.SwarmFilledPairing r η_pair Z_obs D'.disc.core (E_MB j).disc.core
        {p : ClosedD2 × ClosedD2 | D'.disc.core p.1 = (E_MB j).disc.core p.2}
        (fun p => manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D (E_MB j).disc) p.1.1 p.2.1))) ∧
      (∀ (j : Fin mB) (u v : ClosedD2), D'.disc.core u = (E_MB j).disc.core v →
        ∀ u' : ClosedD2, D'.disc.core u' = D'.disc.core u → u' = u) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hJointThresh : ∀ (Dc : SmoothCap4D b),
      (∀ (j : Fin mB) (u v : ClosedD2), Dc.disc.core u = (E_MB j).disc.core v → ‖u.1‖ < r_hit ∧ ‖v.1‖ < 1 / 2) →
      (∀ (j : Fin mB) (u v : ClosedD2), Dc.disc.core u = (E_MB j).disc.core v →
        IsManifoldTransverseAt 4 (discCoreMap4D Dc.disc) (discCoreMap4D (E_MB j).disc) u.1 v.1) →
      (∀ j : Fin mB, SwarmV5.SwarmFilledPairing r η_pair Z_obs Dc.disc.core (E_MB j).disc.core
        {p : ClosedD2 × ClosedD2 | Dc.disc.core p.1 = (E_MB j).disc.core p.2}
        (fun p => manifoldTransverseSign4D orient (discCoreMap4D Dc.disc) (discCoreMap4D (E_MB j).disc) p.1.1 p.2.1)) →
      ∃ ε : ℝ, 0 < ε ∧
        ∀ {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1 / 2)
          (φ : Euc 2 → Euc 2) (hφ_cd : ContDiff ℝ ∞ φ)
          (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
          (hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4),
          (∀ u : Euc 2, ‖φ u‖ < ε ∧ ‖fderiv ℝ φ u‖ < ε) →
          let Dc' := Dc.collarShear hr₀_pos hr₀_lt (by norm_num) φ hφ_cd hφ_supp hφ_bd
          (∀ (j : Fin mB) (u v : ClosedD2), Dc'.disc.core u = (E_MB j).disc.core v → ‖u.1‖ < r_hit ∧ ‖v.1‖ < 1 / 2) ∧
          (∀ (j : Fin mB) (u v : ClosedD2), Dc'.disc.core u = (E_MB j).disc.core v →
            IsManifoldTransverseAt 4 (discCoreMap4D Dc'.disc) (discCoreMap4D (E_MB j).disc) u.1 v.1) ∧
          (∀ j : Fin mB, Nonempty (SwarmV5.SwarmFilledPairing r η_pair Z_obs Dc'.disc.core (E_MB j).disc.core
            {p : ClosedD2 × ClosedD2 | Dc'.disc.core p.1 = (E_MB j).disc.core p.2}
            (fun p => manifoldTransverseSign4D orient (discCoreMap4D Dc'.disc) (discCoreMap4D (E_MB j).disc) p.1.1 p.2.1))) := by
    intro Dc hIn hTr hP
    choose ε_j hεj0 hεj using fun j : Fin mB =>
      sub32_c1_pair_transfer_threshold hr orient η_pair hZobs_cl Dc (E_MB j) hrhit0 hrhit_lt (hIn j) (hTr j) (hP j)
    let ε_min : ℝ :=
      if hne : (Finset.univ : Finset (Fin mB)).Nonempty then (Finset.univ : Finset (Fin mB)).inf' hne ε_j else 1
    have hεmin0 : 0 < ε_min := by
      dsimp only [ε_min]; split_ifs with hne
      · exact (Finset.lt_inf'_iff hne).mpr fun j _ => hεj0 j
      · exact zero_lt_one
    refine ⟨ε_min, hεmin0, fun hr₀_pos hr₀_lt φ hφ_cd hφ_supp hφ_bd hφ_lt => ?_⟩
    have hφ_j : ∀ j : Fin mB, ∀ u : Euc 2, ‖φ u‖ < ε_j j ∧ ‖fderiv ℝ φ u‖ < ε_j j := fun j u => by
      have hle : ε_min ≤ ε_j j := by
        dsimp only [ε_min]
        have hne : (Finset.univ : Finset (Fin mB)).Nonempty := ⟨j, Finset.mem_univ j⟩
        split_ifs; exact Finset.inf'_le (f := ε_j) (Finset.mem_univ j)
      exact ⟨(hφ_lt u).1.trans_le hle, (hφ_lt u).2.trans_le hle⟩
    exact ⟨fun j => (hεj j hr₀_pos hr₀_lt (by norm_num) φ hφ_cd hφ_supp hφ_bd (hφ_j j)).1,
      fun j => (hεj j hr₀_pos hr₀_lt (by norm_num) φ hφ_cd hφ_supp hφ_bd (hφ_j j)).2.1,
      fun j => (hεj j hr₀_pos hr₀_lt (by norm_num) φ hφ_cd hφ_supp hφ_bd (hφ_j j)).2.2⟩
  have hPrev_central_of_sub : ∀ (Dc : SmoothCap4D b),
      Set.range Dc.disc.framing ⊆ Set.range D.disc.framing →
      (∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ → Dc.disc.framing p = D.disc.framing p) →
      ∀ (j : Fin mP) (x y : ClosedD2), Dc.disc.core x = (E_prev j).disc.core y → ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 := by
    intro Dc hsub hcol j x y hEq
    constructor
    · by_contra hge; push Not at hge
      have h1 : Dc.disc.core x = D.disc.core x := hcol (x, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩) hge
      exact not_lt_of_ge hge (hD_prev_central j x y (h1.symm.trans hEq)).1
    · by_contra hge; push Not at hge
      have hy1 : ‖y.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp y.2) hge
      let py : attachingRegion := ⟨(y, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), mem_sphere_zero_iff_norm.mpr hy1⟩
      exact Set.disjoint_left.mp (hD_bdy_prev j) (hsub (Dc.disc.range_core_subset ⟨x, rfl⟩))
        ⟨py, ((E_prev j).disc.agrees_boundary py).symm.trans hEq.symm⟩
  -- Pass (i): Make `D` self-transverse (`D1`) fixing `{1/2 ≤ ‖p.1‖}`!
  obtain ⟨ε₁, hε10, hε1⟩ := hJointThresh D hHit_in hHit_tr pair_MB
  obtain ⟨r₁, hr1_pos, hr1_lt, φ₁, hφ1_cd, hφ1_supp, hφ1_bd, hφ1_lt,
      hD1_self_cent, hD1_self_tr, hD1_clAv, _⟩ :=
    swarmW09B_disc_make_self_transverse_collar orient (mS := 0) (K_S := ∅) Fin.elim0 (fun l => l.elim0)
      D.disc (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) D.bij_fderiv
      hD_self_central hCl_cl hCl_av (fun l => l.elim0) hε10
  let D1 : SmoothCap4D b := D.collarShear hr1_pos hr1_lt (by norm_num) φ₁ hφ1_cd hφ1_supp hφ1_bd
  have hD1_sub : Set.range D1.disc.framing ⊆ Set.range D.disc.framing :=
    collarShearDisc_range_subset D.disc hr1_pos hr1_lt (by norm_num) φ₁ hφ1_cd hφ1_supp hφ1_bd D.bij_fderiv
  have hD1_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ → D1.disc.framing p = D.disc.framing p :=
    fun p hp => collarShearDisc_framing_eq_of_norm_ge D.disc hr1_pos hr1_lt (by norm_num) φ₁ hφ1_cd hφ1_supp hφ1_bd D.bij_fderiv hp
  have hD1_t := hε1 hr1_pos hr1_lt φ₁ hφ1_cd hφ1_supp hφ1_bd hφ1_lt
  let pair1 := fun j => Classical.choice (hD1_t.2.2 j)
  have hD1_Z_cent : ∀ x : ClosedD2, D1.disc.core x ∈ Z_avoid → ‖x.1‖ < 1 / 2 := fun x hx => by
    by_contra hge; push Not at hge
    have h1 : D1.disc.core x = D.disc.core x := hD1_col (x, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩) hge
    exact not_lt_of_ge hge (hZav_central x (h1 ▸ hx))
  -- Pass (ii): Make `D1` transverse to `E_prev` & disjoint from `Z_avoid` (`D2`) fixing `{1/2 ≤ ‖p.1‖}`!
  obtain ⟨ε₂, hε20, hε2⟩ := hJointThresh D1 hD1_t.1 hD1_t.2.1 pair1
  obtain ⟨r₂, hr2_pos, hr2_lt, φ₂, hφ2_cd, hφ2_supp, hφ2_bd, hφ2_lt,
      hD2_self_cent, hD2_prev_cent, hD2_clAv, hD2_disjZ, he_self2, _, hD2_prev_tr⟩ :=
    swarmW09B_disc_make_transverse_to_discs_and_avoid_collar orient (mS := 0) (K_S := ∅) Fin.elim0
      (fun j => (E_prev j).disc) hZav_fin D1.disc (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (fun l => l.elim0) D1.bij_fderiv hD1_self_cent (hPrev_central_of_sub D1 hD1_sub hD1_col)
      (fun j => (hD_bdy_prev j).mono_left hD1_sub) hD1_Z_cent hCl_cl hD1_clAv
      hD1_self_tr (fun l => l.elim0) hε20
  let D2 : SmoothCap4D b := D1.collarShear hr2_pos hr2_lt (by norm_num) φ₂ hφ2_cd hφ2_supp hφ2_bd
  have hD2_sub : Set.range D2.disc.framing ⊆ Set.range D.disc.framing :=
    (collarShearDisc_range_subset D1.disc hr2_pos hr2_lt (by norm_num) φ₂ hφ2_cd hφ2_supp hφ2_bd D1.bij_fderiv).trans hD1_sub
  have hD2_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ → D2.disc.framing p = D.disc.framing p := fun p hp =>
    (collarShearDisc_framing_eq_of_norm_ge D1.disc hr2_pos hr2_lt (by norm_num) φ₂ hφ2_cd hφ2_supp hφ2_bd D1.bij_fderiv hp).trans (hD1_col p hp)
  have hD2_t := hε2 hr2_pos hr2_lt φ₂ hφ2_cd hφ2_supp hφ2_bd hφ2_lt
  let pair2 := fun j => Classical.choice (hD2_t.2.2 j)
  have hD1_finDP : D1.disc.doublePoints.Finite := by
    obtain ⟨δ_inj, hδinj0, ε_inj, hεinj0, hinj⟩ := disc_uniform_local_inj D1.disc D1.bij_fderiv
    let S_dp : Set (ClosedD2 × ClosedD2) :=
      {p : ClosedD2 × ClosedD2 | δ_inj ≤ ‖p.1.1 - p.2.1‖ ∧ D1.disc.core p.1 = D1.disc.core p.2}
    have hSdp_cpt : IsCompact S_dp :=
      ((isClosed_le continuous_const
        ((continuous_subtype_val.comp continuous_fst).sub (continuous_subtype_val.comp continuous_snd)).norm).inter
        (isClosed_eq (D1.disc.core.continuous.comp continuous_fst)
          (D1.disc.core.continuous.comp continuous_snd))).isCompact
    have hdp_sub : D1.disc.doublePoints ⊆ S_dp := by
      rintro ⟨x, y⟩ ⟨hne, hEq⟩; refine ⟨?_, hEq⟩
      by_contra hlt; push Not at hlt
      have hneq := hinj (fun _ => 0) contDiff_const (fun _ _ => by simpa using hεinj0)
        (fun _ _ => by rw [fderiv_const_apply]; simpa using hεinj0) x y hlt hne
      rw [s24c_02b_extMap_core_eq D1.disc x, s24c_02b_extMap_core_eq D1.disc y] at hneq
      exact hneq hEq
    have hiso : ∀ p : S_dp, ∃ U : Set (ClosedD2 × ClosedD2), IsOpen U ∧ p.1 ∈ U ∧ ∀ q ∈ U ∩ S_dp, q = p.1 := by
      rintro ⟨⟨x, y⟩, ⟨hd, hEq⟩⟩
      have hxy_ne : x ≠ y := fun h => by subst h; simp only [sub_self, norm_zero] at hd; linarith
      have hEqE : D1.disc.extMap (euc2ProdToEuc4 (x.1, 0)) = D1.disc.extMap (euc2ProdToEuc4 (y.1, 0)) := by
        rw [s24c_02b_extMap_core_eq D1.disc x, s24c_02b_extMap_core_eq D1.disc y]; exact hEq
      obtain ⟨ρ_st, ε_st, hρst0, hεst0, hst⟩ :=
        local_manifold_transverse_stability_normal_pert orient orient.chartSign_locallyConstant
          D1.disc.contMDiff_extMap D1.disc.contMDiff_extMap hEqE (hD1_self_tr x y hxy_ne hEq)
      obtain ⟨q₀, _, _, _, _, huniq⟩ := hst (fun _ => 0) (fun _ => 0) contDiff_const contDiff_const
        (fun _ _ => by simp [hεst0]) (fun _ _ => by simp [hεst0])
      have hq₀_eq : (x.1, y.1) = q₀ := huniq (x.1, y.1) (Metric.mem_closedBall_self hρst0.le)
        (Metric.mem_closedBall_self hρst0.le) hEqE
      refine ⟨{q | q.1.1 ∈ Metric.ball x.1 ρ_st ∧ q.2.1 ∈ Metric.ball y.1 ρ_st},
        (Metric.isOpen_ball.preimage (continuous_subtype_val.comp continuous_fst)).inter
          (Metric.isOpen_ball.preimage (continuous_subtype_val.comp continuous_snd)),
        ⟨Metric.mem_ball_self hρst0, Metric.mem_ball_self hρst0⟩, fun ⟨a, b⟩ ⟨⟨ha, hb⟩, _, habEq⟩ => ?_⟩
      have habE : D1.disc.extMap (euc2ProdToEuc4 (a.1, 0)) = D1.disc.extMap (euc2ProdToEuc4 (b.1, 0)) := by
        rw [s24c_02b_extMap_core_eq D1.disc a, s24c_02b_extMap_core_eq D1.disc b]; exact habEq
      have hpair : (a.1, b.1) = (x.1, y.1) :=
        (huniq (a.1, b.1) (Metric.ball_subset_closedBall ha) (Metric.ball_subset_closedBall hb) habE).trans hq₀_eq.symm
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hpair)) (Subtype.ext (congrArg Prod.snd hpair))
    choose U hU_open hpU hU_iso using hiso
    obtain ⟨t, ht_cov⟩ := hSdp_cpt.elim_finite_subcover (fun p : S_dp => U p) (fun p => hU_open p)
      (fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, hpU ⟨p, hp⟩⟩)
    exact ((t.finite_toSet.image Subtype.val).subset fun p hp => by
      rcases mem_iUnion₂.mp (ht_cov hp) with ⟨b, hbt, hpb⟩
      exact ⟨b, hbt, (hU_iso b p ⟨hpb, hp⟩).symm⟩).subset hdp_sub
  have hD2_finDP : D2.disc.doublePoints.Finite := by
    obtain ⟨e_self, _⟩ := he_self2
    have : Finite {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D1.disc.core p.1 = D1.disc.core p.2} := hD1_finDP.to_subtype
    have : Finite D2.disc.doublePoints := Finite.of_equiv _ e_self
    exact Set.toFinite _
  have hD2_finPrev : ∀ j : Fin mP, {p : ClosedD2 × ClosedD2 | D2.disc.core p.1 = (E_prev j).disc.core p.2}.Finite := fun j =>
    (s24c_02b_quant_stab_left orient D2 (E_prev j) (hD2_prev_cent j) (hD2_prev_tr j) zero_lt_one).1
  -- Pass (iii): Finite induction eliminating every `DP(Dc) ∩ E_MB` hit via `sub32_single_hit_sard_shift`!
  let BadHits (Dc : SmoothCap4D b) : Set ClosedD2 :=
    {u : ClosedD2 | (∃ j : Fin mB, ∃ v : ClosedD2, Dc.disc.core u = (E_MB j).disc.core v) ∧
      ∃ u' : ClosedD2, u' ≠ u ∧ Dc.disc.core u' = Dc.disc.core u}
  have hPass3 : ∀ (N : ℕ) (Dc : SmoothCap4D b),
      Set.range Dc.disc.framing ⊆ Set.range D.disc.framing →
      (∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ → Dc.disc.framing p = D.disc.framing p) →
      Dc.disc.doublePoints.Finite →
      (∀ x y : ClosedD2, x ≠ y → Dc.disc.core x = Dc.disc.core y → ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 / 2) →
      (∀ (j : Fin mP) (x y : ClosedD2), Dc.disc.core x = (E_prev j).disc.core y →
        ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 ∧
        IsManifoldTransverseAt 4 (discCoreMap4D Dc.disc) (discCoreMap4D (E_prev j).disc) x.1 y.1) →
      (∀ j : Fin mP, {p : ClosedD2 × ClosedD2 | Dc.disc.core p.1 = (E_prev j).disc.core p.2}.Finite) →
      Disjoint (Set.range Dc.disc.core) Z_avoid →
      (∀ x : ClosedD2, ‖x.1‖ < 1 / 2 → Dc.disc.core x ∉ ClosedAvoid) →
      (∀ (j : Fin mB) (u v : ClosedD2), Dc.disc.core u = (E_MB j).disc.core v → ‖u.1‖ < r_hit ∧ ‖v.1‖ < 1 / 2) →
      (∀ (j : Fin mB) (u v : ClosedD2), Dc.disc.core u = (E_MB j).disc.core v →
        IsManifoldTransverseAt 4 (discCoreMap4D Dc.disc) (discCoreMap4D (E_MB j).disc) u.1 v.1) →
      (∀ j : Fin mB, SwarmV5.SwarmFilledPairing r η_pair Z_obs Dc.disc.core (E_MB j).disc.core
        {p : ClosedD2 × ClosedD2 | Dc.disc.core p.1 = (E_MB j).disc.core p.2}
        (fun p => manifoldTransverseSign4D orient (discCoreMap4D Dc.disc) (discCoreMap4D (E_MB j).disc) p.1.1 p.2.1)) →
      ∀ (hBad_fin : (BadHits Dc).Finite), hBad_fin.toFinset.card ≤ N →
      ∃ D' : SmoothCap4D b,
        Set.range D'.disc.framing ⊆ Set.range D.disc.framing ∧
        (∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ → D'.disc.framing p = D.disc.framing p) ∧
        D'.disc.doublePoints.Finite ∧
        (∀ x y : ClosedD2, x ≠ y → D'.disc.core x = D'.disc.core y → ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 / 2) ∧
        (∀ (j : Fin mP) (x y : ClosedD2), D'.disc.core x = (E_prev j).disc.core y →
          ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 ∧
          IsManifoldTransverseAt 4 (discCoreMap4D D'.disc) (discCoreMap4D (E_prev j).disc) x.1 y.1) ∧
        (∀ j : Fin mP, {p : ClosedD2 × ClosedD2 | D'.disc.core p.1 = (E_prev j).disc.core p.2}.Finite) ∧
        Disjoint (Set.range D'.disc.core) Z_avoid ∧
        (∀ x : ClosedD2, ‖x.1‖ < 1 / 2 → D'.disc.core x ∉ ClosedAvoid) ∧
        (∀ (j : Fin mB) (u v : ClosedD2), D'.disc.core u = (E_MB j).disc.core v → ‖u.1‖ < r_hit ∧ ‖v.1‖ < 1 / 2) ∧
        (∀ (j : Fin mB) (u v : ClosedD2), D'.disc.core u = (E_MB j).disc.core v →
          IsManifoldTransverseAt 4 (discCoreMap4D D'.disc) (discCoreMap4D (E_MB j).disc) u.1 v.1) ∧
        (∀ j : Fin mB, Nonempty (SwarmV5.SwarmFilledPairing r η_pair Z_obs D'.disc.core (E_MB j).disc.core
          {p : ClosedD2 × ClosedD2 | D'.disc.core p.1 = (E_MB j).disc.core p.2}
          (fun p => manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D (E_MB j).disc) p.1.1 p.2.1))) ∧
        (∀ (j : Fin mB) (u v : ClosedD2), D'.disc.core u = (E_MB j).disc.core v →
          ∀ u' : ClosedD2, D'.disc.core u' = D'.disc.core u → u' = u) := by
    intro N
    induction N with
    | zero =>
      intro Dc hsub hcol hfinDP hselfC hprev hprevF hdisjZ hclAv hin htr hpair hBad_fin hcard
      have hemp : hBad_fin.toFinset = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      refine ⟨Dc, hsub, hcol, hfinDP, hselfC, hprev, hprevF, hdisjZ, hclAv, hin, htr,
        fun j => ⟨hpair j⟩, fun j u v hEq u' hu' => ?_⟩
      by_contra hne
      have hu_mem : u ∈ hBad_fin.toFinset := hBad_fin.mem_toFinset.mpr ⟨⟨j, v, hEq⟩, u', hne, hu'⟩
      rw [hemp] at hu_mem; exact Finset.notMem_empty u hu_mem
    | succ N ih =>
      intro Dc hsub hcol hfinDP hselfC hprev hprevF hdisjZ hclAv hin htr hpair hBad_fin hcard
      by_cases hne : hBad_fin.toFinset.Nonempty
      · obtain ⟨u₀, hu₀_fs⟩ := hne
        obtain ⟨⟨j₀, v₀, hMeet₀⟩, _, _, _⟩ := hBad_fin.mem_toFinset.mp hu₀_fs
        have hu₀_half : ‖u₀.1‖ < 1 / 2 := (hin j₀ u₀ v₀ hMeet₀).1.trans hrhit_lt
        have hv₀_half : ‖v₀.1‖ < 1 / 2 := (hin j₀ u₀ v₀ hMeet₀).2
        have hTr₀ : manifoldTransverseSign4D orient (discCoreMap4D Dc.disc) (discCoreMap4D (E_MB j₀).disc) u₀.1 v₀.1 ≠ 0 :=
          (manifoldTransverseSign4D_ne_zero_iff_transverse orient
            (by simpa [discCoreMap4D_eq_core] using hMeet₀)).mpr (htr j₀ u₀ v₀ hMeet₀)
        let AllMB_U : Set ClosedD2 :=
          ⋃ j : Fin mB, Prod.fst '' {p : ClosedD2 × ClosedD2 | Dc.disc.core p.1 = (E_MB j).disc.core p.2}
        have hAllU_fin : AllMB_U.Finite := Set.finite_iUnion fun j => (hpair j).finite.image Prod.fst
        let OtherU : Set (Euc 2) := (Subtype.val '' AllMB_U) \ {u₀.1}
        have hOtherU_fin : OtherU.Finite := (hAllU_fin.image _).sdiff
        let OtherImg : Set M := (Dc.disc.core '' AllMB_U) \ {Dc.disc.core u₀}
        have hOtherImg_fin : OtherImg.Finite := (hAllU_fin.image _).sdiff
        have hρ_u : ∃ d > 0, ∀ u ∈ OtherU, 4 * d < ‖u - u₀.1‖ := by
          let s := hOtherU_fin.toFinset
          by_cases hs : s.Nonempty
          · let m := s.inf' hs fun a => ‖a - u₀.1‖
            have hm : 0 < m := (Finset.lt_inf'_iff hs).mpr fun a ha =>
              norm_pos_iff.mpr (sub_ne_zero.mpr ((hOtherU_fin.mem_toFinset.mp ha).2))
            refine ⟨m / 5, by positivity, fun u hu => ?_⟩
            have hle : m ≤ ‖u - u₀.1‖ := Finset.inf'_le (f := fun a => ‖a - u₀.1‖) (hOtherU_fin.mem_toFinset.mp hu)
            linarith
          · exact ⟨1 / 8, by norm_num, fun u hu => False.elim (hs ⟨u, hOtherU_fin.mem_toFinset.mp hu⟩)⟩
        obtain ⟨d_u, hdu0, hdu⟩ := hρ_u
        let K_for : Set M := OtherImg ∪ ⋃ j : {j : Fin mB // j ≠ j₀}, Set.range (E_MB j.1).disc.core
        have hKfor_cl : IsClosed K_for :=
          hOtherImg_fin.isClosed.union (isClosed_iUnion_of_finite fun j =>
            (isCompact_range (E_MB j.1).disc.core.continuous).isClosed)
        have hu₀_not_Kfor : Dc.disc.core u₀ ∉ K_for := by
          rintro (hO | hE)
          · exact hO.2 rfl
          · rcases Set.mem_iUnion.mp hE with ⟨⟨j, hjj₀⟩, v, hv⟩
            exact Set.disjoint_left.mp hdisjZ ⟨u₀, rfl⟩
              (hMeet₀ ▸ hMB_cross_sub_Z j₀ j hjj₀.symm v₀ v (hMeet₀.symm.trans hv.symm))
        obtain ⟨d_for, hdfor0, hdfor⟩ :=
          Metric.isOpen_iff.mp (hKfor_cl.isOpen_compl.preimage Dc.disc.core.continuous) u₀ hu₀_not_Kfor
        let ρ_max : ℝ := min (min d_u (d_for / 4)) ((1 / 2 - ‖u₀.1‖) / 4)
        have hρmax0 : 0 < ρ_max := lt_min (lt_min hdu0 (by positivity)) (by linarith)
        let C_ball : Set ClosedD2 := {u : ClosedD2 | ‖u.1 - u₀.1‖ ≤ ρ_max}
        have : CompactSpace C_ball := isCompact_iff_compactSpace.mp
          (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const).isCompact
        obtain ⟨ε_for, hεfor0, hεfor⟩ := s24c_02b_compact_closed_avoid (A := C_ball)
          (F := fun q : C_ball × Euc 2 => Dc.disc.extMap (euc2ProdToEuc4 (q.1.1.1, q.2)))
          (Dc.disc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
            ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)))
          hKfor_cl (fun a => by
            rw [s24c_02b_extMap_core_eq Dc.disc a.1]
            have ha_le : ‖a.1.1 - u₀.1‖ ≤ ρ_max := a.2
            exact hdfor (by
              rw [Subtype.dist_eq, dist_eq_norm]
              have : ρ_max ≤ d_for / 4 := (min_le_left _ _).trans (min_le_right _ _)
              linarith))
        obtain ⟨ε_mb, hεmb0, hεmb⟩ := hJointThresh Dc hin htr hpair
        choose _ ε_pr hεpr0 hεpr using fun j : Fin mP =>
          s24c_02b_quant_stab_left orient Dc (E_prev j)
            (fun u v h => ⟨(hprev j u v h).1, (hprev j u v h).2.1⟩)
            (fun u v h => (manifoldTransverseSign4D_ne_zero_iff_transverse orient
              (by simpa [discCoreMap4D_eq_core] using h)).mpr (hprev j u v h).2.2)
            zero_lt_one
        let ε_prev_min : ℝ :=
          if hneP : (Finset.univ : Finset (Fin mP)).Nonempty then (Finset.univ : Finset (Fin mP)).inf' hneP ε_pr else 1
        have hεpr_min0 : 0 < ε_prev_min := by
          dsimp only [ε_prev_min]; split_ifs with hneP
          · exact (Finset.lt_inf'_iff hneP).mpr fun j _ => hεpr0 j
          · exact zero_lt_one
        obtain ⟨_, ε_st0, hεst00, hst0⟩ :=
          s24c_02b_quant_stab_left orient Dc (E_MB j₀)
            (fun u v h => ⟨(hin j₀ u v h).1.trans hrhit_lt, (hin j₀ u v h).2.trans (by norm_num)⟩)
            (fun u v h => (manifoldTransverseSign4D_ne_zero_iff_transverse orient
              (by simpa [discCoreMap4D_eq_core] using h)).mpr (htr j₀ u v h))
            (half_pos hρmax0)
        let ε_c1 : ℝ := min (min ε_for ε_mb) (min ε_prev_min ε_st0)
        have hεc10 : 0 < ε_c1 := lt_min (lt_min hεfor0 hεmb0) (lt_min hεpr_min0 hεst00)
        let Z_bad : Set M := Z_avoid ∪ {Dc.disc.core u₀}
        let OuterDc : Set M := Dc.disc.core '' {a : ClosedD2 | 1 / 2 ≤ ‖a.1‖}
        have hOuterDc_cl : IsClosed OuterDc :=
          ((isClosed_le continuous_const continuous_subtype_val.norm).isCompact.image Dc.disc.core.continuous).isClosed
        let Cl_all : Set M := ClosedAvoid ∪ Z_avoid ∪ OuterDc
        have hClall_cl : IsClosed Cl_all := (hCl_cl.union hZav_fin.isClosed).union hOuterDc_cl
        have hClall_av : ∀ x : ClosedD2, ‖x.1‖ < 1 / 2 → Dc.disc.core x ∉ Cl_all := by
          intro x hx hmem
          rcases hmem with (h0 | h1) | ⟨a, ha12, haEq⟩
          · exact hclAv x hx h0
          · exact Set.disjoint_left.mp hdisjZ ⟨x, rfl⟩ h1
          · have ha12' : 1 / 2 ≤ ‖a.1‖ := ha12
            have hax_ne : a ≠ x := fun h => by subst h; linarith
            exact not_lt_of_ge ha12' (hselfC a x hax_ne haEq).1
        obtain ⟨r₀, ρ, hr₀_pos, hr₀_lt, φ, hφ_cd, hφ_supp, hφ_bd, hρ0, hρ_le_max, hφ_out, hφ_c1,
            hDP'_fin, hClall', _, hcl_ne_u0, u₁, v₁, hu₁_ball, _, hMeet₁, _, hu₁_noDP⟩ :=
          sub32_single_hit_sard_shift orient Dc (E_MB j₀) hfinDP hu₀_half hv₀_half hMeet₀ hTr₀
            (hpair j₀).finite (hZav_fin.union (Set.finite_singleton _)) hClall_cl hClall_av hρmax0 hεc10
        let Dc' : SmoothCap4D b := Dc.collarShear hr₀_pos hr₀_lt (by norm_num) φ hφ_cd hφ_supp hφ_bd
        have hDc'_core : ∀ x : ClosedD2, Dc'.disc.core x = Dc.disc.extMap (euc2ProdToEuc4 (x.1, φ x.1)) :=
          fun x => collarShearDisc_core_eq Dc.disc hr₀_pos hr₀_lt (by norm_num) φ hφ_cd hφ_supp hφ_bd Dc.bij_fderiv x
        have hDc'_eq_out : ∀ x : ClosedD2, ρ ≤ ‖x.1 - u₀.1‖ → Dc'.disc.core x = Dc.disc.core x := fun x hx => by
          rw [hDc'_core x, hφ_out x.1 hx, s24c_02b_extMap_core_eq Dc.disc x]
        have hDc'_eq_half : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ → Dc'.disc.framing p = Dc.disc.framing p :=
          fun p hp => collarShearDisc_framing_eq_of_norm_ge Dc.disc hr₀_pos hr₀_lt (by norm_num) φ hφ_cd hφ_supp hφ_bd Dc.bij_fderiv hp
        have hDc'_sub : Set.range Dc'.disc.framing ⊆ Set.range D.disc.framing :=
          (collarShearDisc_range_subset Dc.disc hr₀_pos hr₀_lt (by norm_num) φ hφ_cd hφ_supp hφ_bd Dc.bij_fderiv).trans hsub
        have hDc'_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ → Dc'.disc.framing p = D.disc.framing p :=
          fun p hp => (hDc'_eq_half p hp).trans (hcol p hp)
        have hDc'_selfC : ∀ x y : ClosedD2, x ≠ y → Dc'.disc.core x = Dc'.disc.core y → ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 / 2 := by
          have h1 : ∀ a b : ClosedD2, a ≠ b → Dc'.disc.core a = Dc'.disc.core b → ‖a.1‖ < 1 / 2 := by
            intro a b hab hE
            by_contra hge; push Not at hge
            have ha_eq : Dc'.disc.core a = Dc.disc.core a := hDc'_eq_half (a, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩) hge
            by_cases hb_ge : 1 / 2 ≤ ‖b.1‖
            · have hb_eq : Dc'.disc.core b = Dc.disc.core b := hDc'_eq_half (b, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩) hb_ge
              exact not_lt_of_ge hge (hselfC a b hab (ha_eq.symm.trans (hE.trans hb_eq))).1
            · exact hClall' b (not_le.mp hb_ge) (Or.inr ⟨a, hge, ha_eq.symm.trans hE⟩)
          exact fun x y hxy hEq => ⟨h1 x y hxy hEq, h1 y x hxy.symm hEq.symm⟩
        have hDc'_mb := hεmb hr₀_pos hr₀_lt φ hφ_cd hφ_supp hφ_bd (fun u =>
          ⟨(hφ_c1 u).1.trans_le ((min_le_left _ _).trans (min_le_right _ _)),
           (hφ_c1 u).2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩)
        let pair' := fun j => Classical.choice (hDc'_mb.2.2 j)
        have hDc'_disjZ : Disjoint (Set.range Dc'.disc.core) Z_avoid := by
          rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hZ
          by_cases hx_half : ‖x.1‖ < 1 / 2
          · exact hClall' x hx_half (Or.inl (Or.inr hZ))
          · have hEq : Dc'.disc.core x = Dc.disc.core x :=
              hDc'_eq_half (x, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩) (not_lt.mp hx_half)
            exact Set.disjoint_left.mp hdisjZ ⟨x, rfl⟩ (hEq ▸ hZ)
        have hDc'_clAv : ∀ x : ClosedD2, ‖x.1‖ < 1 / 2 → Dc'.disc.core x ∉ ClosedAvoid :=
          fun x hx hmem => hClall' x hx (Or.inl (Or.inl hmem))
        have hDc'_prev_all : ∀ j : Fin mP,
            (∀ x y : ClosedD2, Dc'.disc.core x = (E_prev j).disc.core y →
              ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 ∧
              IsManifoldTransverseAt 4 (discCoreMap4D Dc'.disc) (discCoreMap4D (E_prev j).disc) x.1 y.1) ∧
            {p : ClosedD2 × ClosedD2 | Dc'.disc.core p.1 = (E_prev j).disc.core p.2}.Finite := by
          intro j
          have hle : ε_c1 ≤ ε_pr j := by
            have hneP : (Finset.univ : Finset (Fin mP)).Nonempty := ⟨j, Finset.mem_univ j⟩
            have h1 : ε_prev_min ≤ ε_pr j := by
              dsimp only [ε_prev_min]; split_ifs; exact Finset.inf'_le (f := ε_pr) (Finset.mem_univ j)
            exact ((min_le_right _ _).trans (min_le_left _ _)).trans h1
          obtain ⟨eP, heP⟩ := hεpr j hr₀_pos hr₀_lt φ hφ_cd hφ_supp hφ_bd
            (fun u => ⟨(hφ_c1 u).1.trans_le hle, (hφ_c1 u).2.trans_le hle⟩)
          have hFinP : {p : ClosedD2 × ClosedD2 | Dc'.disc.core p.1 = (E_prev j).disc.core p.2}.Finite := by
            have : Finite {p : ClosedD2 × ClosedD2 | Dc.disc.core p.1 = (E_prev j).disc.core p.2} := (hprevF j).to_subtype
            have : Finite {p : ClosedD2 × ClosedD2 | Dc'.disc.core p.1 = (E_prev j).disc.core p.2} := Finite.of_equiv _ eP
            exact Set.toFinite _
          refine ⟨fun x y hEq => ?_, hFinP⟩
          have hcent := hPrev_central_of_sub Dc' hDc'_sub hDc'_col j x y hEq
          refine ⟨hcent.1, hcent.2, ?_⟩
          let q : {p : ClosedD2 × ClosedD2 | Dc'.disc.core p.1 = (E_prev j).disc.core p.2} := ⟨(x, y), hEq⟩
          let p := eP.symm q
          have hs := (heP p).2.2; rw [eP.apply_symm_apply] at hs
          have hne0 : manifoldTransverseSign4D orient (discCoreMap4D Dc'.disc) (discCoreMap4D (E_prev j).disc) x.1 y.1 ≠ 0 := by
            rw [hs]
            exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient
              (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact p.2)).mpr (hprev j p.1.1 p.1.2 p.2).2.2
          exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient
            (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq)).mp hne0
        have hCball_avoid_Kfor : ∀ u : ClosedD2, ‖u.1 - u₀.1‖ ≤ ρ → Dc'.disc.core u ∉ K_for := fun u hu => by
          rw [hDc'_core u]
          exact hεfor ⟨u, hu.trans hρ_le_max⟩ (φ u.1)
            ((hφ_c1 u.1).1.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        have hBad'_fin : (BadHits Dc').Finite :=
          (Set.finite_iUnion fun j : Fin mB => (pair' j).finite.image Prod.fst).subset fun u hu => by
            rcases hu.1 with ⟨j, v, hEq⟩; exact Set.mem_iUnion.mpr ⟨j, (u, v), hEq, rfl⟩
        obtain ⟨e0, he0⟩ := hst0 hr₀_pos hr₀_lt φ hφ_cd hφ_supp hφ_bd
          (fun u => ⟨(hφ_c1 u).1.trans_le ((min_le_right _ _).trans (min_le_right _ _)),
                     (hφ_c1 u).2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩)
        have hu1_uniq_in_ball : ∀ u v : ClosedD2, ‖u.1 - u₀.1‖ ≤ ρ → Dc'.disc.core u = (E_MB j₀).disc.core v → u = u₁ := by
          intro u v hu hEq
          let q : {p : ClosedD2 × ClosedD2 | Dc'.disc.core p.1 = (E_MB j₀).disc.core p.2} := ⟨(u, v), hEq⟩
          let q1 : {p : ClosedD2 × ClosedD2 | Dc'.disc.core p.1 = (E_MB j₀).disc.core p.2} := ⟨(u₁, v₁), hMeet₁⟩
          let p := e0.symm q; let p1 := e0.symm q1
          have hp_cl := (he0 p).1; rw [e0.apply_symm_apply] at hp_cl
          have hp1_cl := (he0 p1).1; rw [e0.apply_symm_apply] at hp1_cl
          have hp_eq_u0 : p.1.1 = u₀ := by
            by_contra hne
            have hgt := hdu p.1.1.1 ⟨⟨p.1.1, Set.mem_iUnion.mpr ⟨j₀, p.1, p.2, rfl⟩, rfl⟩, fun h => hne (Subtype.ext h)⟩
            have htri := norm_add_le (p.1.1.1 - u.1) (u.1 - u₀.1); simp only [sub_add_sub_cancel] at htri
            have hrev : ‖p.1.1.1 - u.1‖ = ‖u.1 - p.1.1.1‖ := norm_sub_rev _ _
            have hle_du : ρ_max ≤ d_u := (min_le_left _ _).trans (min_le_left _ _)
            linarith [hp_cl, hu, hρ_le_max, hle_du]
          have hp1_eq_u0 : p1.1.1 = u₀ := by
            by_contra hne
            have hgt := hdu p1.1.1.1 ⟨⟨p1.1.1, Set.mem_iUnion.mpr ⟨j₀, p1.1, p1.2, rfl⟩, rfl⟩, fun h => hne (Subtype.ext h)⟩
            have htri := norm_add_le (p1.1.1.1 - u₁.1) (u₁.1 - u₀.1); simp only [sub_add_sub_cancel] at htri
            have hrev : ‖p1.1.1.1 - u₁.1‖ = ‖u₁.1 - p1.1.1.1‖ := norm_sub_rev _ _
            have hu1_le : ‖u₁.1 - u₀.1‖ < ρ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hu₁_ball
            have hle_du : ρ_max ≤ d_u := (min_le_left _ _).trans (min_le_left _ _)
            linarith [hp1_cl, hu1_le, hρ_le_max, hle_du]
          have hp_eq_p1 : p = p1 := by
            apply Subtype.ext; apply Prod.ext
            · exact hp_eq_u0.trans hp1_eq_u0.symm
            · have hEqV : (E_MB j₀).disc.core p.1.2 = (E_MB j₀).disc.core p1.1.2 := by
                rw [← p.2, ← p1.2, hp_eq_u0, hp1_eq_u0]
              by_contra hvne
              exact Set.disjoint_left.mp hdisjZ ⟨u₀, rfl⟩
                (by rw [← hp_eq_u0, p.2]; exact hMB_dp_sub_Z j₀ p.1.2 p1.1.2 hvne hEqV)
          have hq_eq : q = q1 := by have := congrArg e0 hp_eq_p1; rwa [e0.apply_symm_apply, e0.apply_symm_apply] at this
          exact congrArg (fun a => a.1.1) hq_eq
        have hBad'_sub : BadHits Dc' ⊆ BadHits Dc \ {u₀} := by
          rintro u ⟨⟨j, v, hEq⟩, u', hu'ne, hu'Eq⟩
          by_cases hu_in : ‖u.1 - u₀.1‖ ≤ ρ
          · by_cases hjj0 : j = j₀
            · subst hjj0; rw [hu1_uniq_in_ball u v hu_in hEq] at hu'ne hu'Eq
              exact False.elim (hu'ne (hu₁_noDP u' hu'Eq))
            · exact False.elim (hCball_avoid_Kfor u hu_in (Or.inr (Set.mem_iUnion.mpr ⟨⟨j, hjj0⟩, v, hEq.symm⟩)))
          · push Not at hu_in
            have hDc'_u : Dc'.disc.core u = Dc.disc.core u := hDc'_eq_out u hu_in.le
            have hu_ne_u0 : u ≠ u₀ := fun h => by subst h; simp only [sub_self, norm_zero] at hu_in; linarith
            refine ⟨⟨⟨j, v, hDc'_u.symm.trans hEq⟩, ?_⟩, hu_ne_u0⟩
            by_cases hu'_in : ‖u'.1 - u₀.1‖ ≤ ρ
            · exfalso
              have hEq' : Dc'.disc.core u' = Dc.disc.core u := hu'Eq.trans hDc'_u
              by_cases himg : Dc.disc.core u = Dc.disc.core u₀
              · exact hcl_ne_u0 (Or.inr rfl) u' (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])) (hEq'.trans himg)
              · exact hCball_avoid_Kfor u' hu'_in
                  (Or.inl ⟨⟨u, Set.mem_iUnion.mpr ⟨j, (u, v), hDc'_u.symm.trans hEq, rfl⟩, hEq'.symm⟩,
                    by change Dc'.disc.core u' ≠ Dc.disc.core u₀; rw [hEq']; exact himg⟩)
            · push Not at hu'_in
              exact ⟨u', hu'ne, (hDc'_eq_out u' hu'_in.le).symm.trans (hu'Eq.trans hDc'_u)⟩
        have hcard' : hBad'_fin.toFinset.card ≤ N := by
          have hsub_fs : hBad'_fin.toFinset ⊆ hBad_fin.toFinset.erase u₀ := fun u hu => by
            have h1 := hBad'_sub (hBad'_fin.mem_toFinset.mp hu)
            exact Finset.mem_erase.mpr ⟨h1.2, hBad_fin.mem_toFinset.mpr h1.1⟩
          have h1 := Finset.card_le_card hsub_fs; rw [Finset.card_erase_of_mem hu₀_fs] at h1; omega
        exact ih Dc' hDc'_sub hDc'_col hDP'_fin hDc'_selfC (fun j => (hDc'_prev_all j).1)
          (fun j => (hDc'_prev_all j).2) hDc'_disjZ hDc'_clAv hDc'_mb.1 hDc'_mb.2.1 pair' hBad'_fin hcard'
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨Dc, hsub, hcol, hfinDP, hselfC, hprev, hprevF, hdisjZ, hclAv, hin, htr,
          fun j => ⟨hpair j⟩, fun j u v hEq u' hu' => ?_⟩
        by_contra hne'
        have hu_mem : u ∈ hBad_fin.toFinset := hBad_fin.mem_toFinset.mpr ⟨⟨j, v, hEq⟩, u', hne', hu'⟩
        rw [hne] at hu_mem; exact Finset.notMem_empty u hu_mem
  have hBad2_fin : (BadHits D2).Finite :=
    (Set.finite_iUnion fun j : Fin mB => (pair2 j).finite.image Prod.fst).subset fun u hu => by
      rcases hu.1 with ⟨j, v, hEq⟩; exact Set.mem_iUnion.mpr ⟨j, (u, v), hEq, rfl⟩
  exact hPass3 hBad2_fin.toFinset.card D2 hD2_sub hD2_col hD2_finDP hD2_self_cent
    (fun j x y h => ⟨(hD2_prev_cent j x y h).1, (hD2_prev_cent j x y h).2,
      (manifoldTransverseSign4D_ne_zero_iff_transverse orient
        (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact h)).mp (hD2_prev_tr j x y h)⟩)
    hD2_finPrev hD2_disjZ hD2_clAv hD2_t.1 hD2_t.2.1 pair2 hBad2_fin le_rfl

end SingleParCapCleanStep

/-! ## Section 2: Countable Locally-Finite Stage-0 Sweep on `C_par0` -/

section Stage0Sweep

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Cleaned Stage-0 parallel subcap family ready for Round-1 tubed Whitney discs (`S24C_03`). -/
structure S24CStage0CleanDataGen
    {η : ControlRadius} (η_cap η_pre2 η_slabQ : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (init : S24CRound1InitDataGen η_cap η_pre2 η_slabQ Qv hLift outCaps S1) : Type where
  C_par : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 init.hG_eq, SmoothCap4D (s2bBranchBdy S1 init.hG_eq x)
  hCpar_sub : ∀ x, Set.range (C_par x).disc.framing ⊆ Set.range (init.C_par0 x).disc.framing
  hCpar_collar : ∀ x (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
    (C_par x).disc.framing p = (init.C_par0 x).disc.framing p
  hCpar_finDP : ∀ x, (C_par x).disc.doublePoints.Finite
  hCpar_self_inner : ∀ x (u v : ClosedD2), u ≠ v →
    (C_par x).disc.core u = (C_par x).disc.core v → ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2
  hCpar_pair_inner : ∀ x y (u v : ClosedD2), x ≠ y →
    (C_par x).disc.core u = (C_par y).disc.core v → ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2
  hCpar_pair_transv : ∀ x y (u v : ClosedD2), x ≠ y →
    (C_par x).disc.core u = (C_par y).disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D (C_par x).disc) (discCoreMap4D (C_par y).disc) u.1 v.1
  hCpar_pair_fin : ∀ x y, x ≠ y →
    {p : ClosedD2 × ClosedD2 | (C_par x).disc.core p.1 = (C_par y).disc.core p.2}.Finite
  hCpar_M0_inner : ∀ x m (u v : ClosedD2),
    (C_par x).disc.core u = (s24cInitBaseCap outCaps.toF3S2 m).disc.core v →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2
  hCpar_M0_transv : ∀ x m (u v : ClosedD2),
    (C_par x).disc.core u = (s24cInitBaseCap outCaps.toF3S2 m).disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D (C_par x).disc)
        (discCoreMap4D (s24cInitBaseCap outCaps.toF3S2 m).disc) u.1 v.1
  hCpar_M0_no_selfDP : ∀ x m (u v : ClosedD2),
    (C_par x).disc.core u = (s24cInitBaseCap outCaps.toF3S2 m).disc.core v →
      ∀ u' : ClosedD2, (C_par x).disc.core u' = (C_par x).disc.core u → u' = u
  hCpar_M0_no_baseDP : ∀ x m (u v : ClosedD2),
    (C_par x).disc.core u = (s24cInitBaseCap outCaps.toF3S2 m).disc.core v →
      ∀ v' : ClosedD2, (s24cInitBaseCap outCaps.toF3S2 m).disc.core v' = (C_par x).disc.core u → v' = v
  hCpar_M0_no_baseCross : ∀ x m₁ m₂ (u v₁ v₂ : ClosedD2), m₁ ≠ m₂ →
    (C_par x).disc.core u = (s24cInitBaseCap outCaps.toF3S2 m₁).disc.core v₁ →
      (C_par x).disc.core u ≠ (s24cInitBaseCap outCaps.toF3S2 m₂).disc.core v₂
  hCpar_M0_no_parCross : ∀ x y m (u₁ u₂ v : ClosedD2), x ≠ y →
    (C_par x).disc.core u₁ = (s24cInitBaseCap outCaps.toF3S2 m).disc.core v →
      (C_par y).disc.core u₂ ≠ (s24cInitBaseCap outCaps.toF3S2 m).disc.core v
  pair_par_M0 : ∀ x m,
    SwarmV5.SwarmFilledPairing r η_slabQ (extra05_bodyAndNeckSlabObs Qv)
      (C_par x).disc.core (s24cInitBaseCap outCaps.toF3S2 m).disc.core
      {p : ClosedD2 × ClosedD2 | (C_par x).disc.core p.1 = (s24cInitBaseCap outCaps.toF3S2 m).disc.core p.2}
      (fun p => manifoldTransverseSign4D P.orient (discCoreMap4D (C_par x).disc)
        (discCoreMap4D (s24cInitBaseCap outCaps.toF3S2 m).disc) p.1.1 p.2.1)

abbrev S24CStage0CleanData
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (init : S24CRound1InitData Qv hLift outCaps S1) : Type :=
  S24CStage0CleanDataGen (extra05_r1CapRadius η_fill) (sub24_r1PreSlab2 η_fill)
    (sub24_r1SlabQuarter η_fill) Qv hLift outCaps S1 init

set_option maxHeartbeats 2400000 in
/-- **Unconditional Stage-0 `R = 1/2` Sard Clean Sweep (`s24c_exists_stage0_clean`)**:
Runs the countable locally-finite `R = 1/2` clean sweep across all `C_par0 x`. -/
theorem s24c_exists_stage0_clean
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (init : S24CRound1InitData Qv hLift outCaps S1) :
    Nonempty (S24CStage0CleanData Qv hLift outCaps S1 init) := by
  classical
  let Idx := SwarmV5.SwarmOblig2BParBranchIdx S1 init.hG_eq
  let M0 := s24cInitBaseCap outCaps.toF3S2
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := inferInstance
  -- Local finiteness of `M0` and `init.C_par0`!
  have hM0_lf : LocallyFinite (fun m : S24CBaseCapIdx Qv => Set.range (M0 m).disc.framing) := by
    intro x
    obtain ⟨U1, hU1, hF1⟩ := Qv.Q.transverse_lf x
    obtain ⟨U2, hU2, hF2⟩ := hFull.cornerChart_lf x
    refine ⟨U1 ∩ U2, Filter.inter_mem hU1 hU2, ((hF1.union hF2).prod (Set.toFinite (Set.univ : Set Bool))).subset ?_⟩
    rintro ⟨k, isB⟩ ⟨y, hy, hy1, hy2⟩
    refine ⟨?_, Set.mem_univ isB⟩
    cases isB
    · rcases outCaps.toF3S2.clean.capA_range_sub k hy with hO | hI
      · exact Or.inl ⟨y, Qv.swarm_cap_range_sub_carrier k (extra05_capAIdx Qv k) hO, hy1⟩
      · exact Or.inr ⟨y, hI, hy2⟩
    · exact Or.inl ⟨y, Qv.swarm_cap_range_sub_carrier k (extra05_capBIdx Qv k)
        (by simpa [M0, s24cInitBaseCap, outCaps.toF3S2.capB_eq_orig] using hy), hy1⟩
  have hCpar0_lf : LocallyFinite (fun x : Idx => Set.range (init.C_par0 x).disc.framing) := by
    let parL (x : Idx) : Qv.Q.S.κ := S1.parTorusLabel x.1 ((Sum.elim id id x.2.1).cast (init.hG_eq x.1)) x.2.2
    let parIsB (x : Idx) : Bool := x.2.1.isRight
    have hSub : ∀ x : Idx, Set.range (init.C_par0 x).disc.framing ⊆ Set.range (M0 (parL x, parIsB x)).disc.framing := by
      intro x; rw [init.hCpar0_framing_eq x]
      rcases x with ⟨k, ⟨j | j, h⟩⟩
      · exact (outCaps.toF3S2.clean.capA _).swarmParSubCap_range_subset _ _ _ _
      · exact (outCaps.toF3S2.clean.capB _).swarmParSubCap_range_subset _ _ _ _
    have hFinFib : ∀ m : S24CBaseCapIdx Qv, {x : Idx | (parL x, parIsB x) = m}.Finite := fun m => by
      have h1 := S1.parTorus_finite_fiber m.1
      let ePar : Idx → SwarmV5.SwarmStage1ParPunctureIdx S1 × Bool :=
        fun x => (⟨x.1, (Sum.elim id id x.2.1).cast (init.hG_eq x.1), x.2.2⟩, parIsB x)
      have hePar_inj : Function.Injective ePar := by
        rintro ⟨kx, ⟨jx | jx, hx⟩⟩ ⟨ky, ⟨jy | jy, hy⟩⟩ hEq
        · have hk : kx = ky := congrArg (fun p => p.1.1) hEq; subst hk
          have hj : jx = jy := Fin.ext (congrArg (fun p => p.1.2.1.val) hEq); subst hj; rfl
        · simp [ePar, parIsB] at hEq
        · simp [ePar, parIsB] at hEq
        · have hk : kx = ky := congrArg (fun p => p.1.1) hEq; subst hk
          have hj : jx = jy := Fin.ext (congrArg (fun p => p.1.2.1.val) hEq); subst hj; rfl
      refine ((h1.prod (Set.toFinite (Set.univ : Set Bool))).preimage hePar_inj.injOn).subset ?_
      intro x hx; exact ⟨congrArg Prod.fst hx, Set.mem_univ _⟩
    intro z
    obtain ⟨U, hU, hfin⟩ := hM0_lf z
    refine ⟨U, hU, (hfin.biUnion fun m _ => hFinFib m).subset ?_⟩
    rintro x ⟨y, hyX, hyU⟩
    exact Set.mem_biUnion ⟨y, hSub x hyX, hyU⟩ rfl
  have hIdx_cnt : Countable Idx :=
    swarmW09B_countable_of_locallyFinite_nonempty hCpar0_lf fun x =>
      ⟨(init.C_par0 x).disc.framing (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨_, rfl⟩⟩
  obtain ⟨enum, henum_inj⟩ := @Countable.exists_injective_nat Idx hIdx_cnt
  have hZobs_cl : IsClosed (extra05_bodyAndNeckSlabObs Qv) :=
    Qv.swarm_bodyObstacle_v4_closed.union (SwarmV5.swarm_twoRound_isClosed_allExactNeckAndSlabs Qv)
  -- Sweep invariant at step `n : ℕ`:
  let Inv (n : ℕ) (C : ∀ x : Idx, SmoothCap4D (s2bBranchBdy S1 init.hG_eq x)) : Prop :=
    (∀ x, enum x ≥ n → C x = init.C_par0 x) ∧
    (∀ x, Set.range (C x).disc.framing ⊆ Set.range (init.C_par0 x).disc.framing) ∧
    (∀ x (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc 2)‖ → (C x).disc.framing p = (init.C_par0 x).disc.framing p) ∧
    (∀ x, enum x < n → (C x).disc.doublePoints.Finite) ∧
    (∀ x (u v : ClosedD2), u ≠ v → (C x).disc.core u = (C x).disc.core v → ‖u.1‖ < 1 / 2 ∧ ‖v.1‖ < 1 / 2) ∧
    (∀ x y (u v : ClosedD2), x ≠ y → (C x).disc.core u = (C y).disc.core v → ‖u.1‖ < 1 / 2 ∧ ‖v.1‖ < 1 / 2) ∧
    (∀ x y, enum x < n → enum y < n → x ≠ y →
      (∀ u v : ClosedD2, (C x).disc.core u = (C y).disc.core v →
        IsManifoldTransverseAt 4 (discCoreMap4D (C x).disc) (discCoreMap4D (C y).disc) u.1 v.1) ∧
      {p : ClosedD2 × ClosedD2 | (C x).disc.core p.1 = (C y).disc.core p.2}.Finite) ∧
    (∀ x m (u v : ClosedD2), (C x).disc.core u = (M0 m).disc.core v → ‖u.1‖ < 1 / 2 ∧ ‖v.1‖ < 1 / 2) ∧
    (∀ x m (u v : ClosedD2), (C x).disc.core u = (M0 m).disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D (C x).disc) (discCoreMap4D (M0 m).disc) u.1 v.1) ∧
    (∀ x m, Nonempty (SwarmV5.SwarmFilledPairing r (sub24_r1SlabQuarter η_fill) (extra05_bodyAndNeckSlabObs Qv)
      (C x).disc.core (M0 m).disc.core
      {p : ClosedD2 × ClosedD2 | (C x).disc.core p.1 = (M0 m).disc.core p.2}
      (fun p => manifoldTransverseSign4D P.orient (discCoreMap4D (C x).disc) (discCoreMap4D (M0 m).disc) p.1.1 p.2.1))) ∧
    (∀ x m (u v : ClosedD2), enum x < n → (C x).disc.core u = (M0 m).disc.core v →
      (∀ u' : ClosedD2, (C x).disc.core u' = (C x).disc.core u → u' = u) ∧
      (∀ v' : ClosedD2, (M0 m).disc.core v' = (C x).disc.core u → v' = v) ∧
      (∀ m₂ v₂, m₂ ≠ m → (C x).disc.core u ≠ (M0 m₂).disc.core v₂)) ∧
    (∀ x y m (u₁ u₂ v : ClosedD2), enum x < n → enum y < n → x ≠ y →
      (C x).disc.core u₁ = (M0 m).disc.core v → (C y).disc.core u₂ ≠ (M0 m).disc.core v)
  have hStep : ∀ n : ℕ, ∀ C, Inv n C →
      ∃ C', Inv (n + 1) C' ∧ ∀ x, enum x ≠ n → C' x = C x := by
    intro n C hInv
    rcases hInv with ⟨hRest, hSub, hCol, hFinDP, hSelfIn, hPairIn, hPairTr, hM0In, hM0Tr, hM0Pair, hNoBadM, hNoParCross⟩
    by_cases hex : ∃ x₀ : Idx, enum x₀ = n
    · obtain ⟨x₀, hx₀⟩ := hex
      have hCx₀ : C x₀ = init.C_par0 x₀ := hRest x₀ (le_of_eq hx₀.symm)
      -- Finite sets of previous `C y` (`enum y < n`) and base caps `M0 m` meeting `Set.range (C x₀).disc.framing`!
      have hC_cpt : IsCompact (Set.range (C x₀).disc.framing) := isCompact_range (C x₀).disc.framing.continuous
      let S_prev : Set Idx := {y : Idx | enum y < n ∧ (Set.range (C y).disc.framing ∩ Set.range (C x₀).disc.framing).Nonempty}
      have hSprev_fin : S_prev.Finite :=
        (extra05E_lf_finite_inter_compact hCpar0_lf hC_cpt).subset fun y hy =>
          let ⟨z, hzY, hzX⟩ := hy.2; ⟨z, hSub y hzY, hzX⟩
      let S_mb : Set (S24CBaseCapIdx Qv) := {m | (Set.range (M0 m).disc.framing ∩ Set.range (C x₀).disc.framing).Nonempty}
      have hSmb_fin : S_mb.Finite := extra05E_lf_finite_inter_compact hM0_lf hC_cpt
      let eP : Fin hSprev_fin.toFinset.card ≃ S_prev :=
        (hSprev_fin.toFinset.equivFin.symm).trans (Equiv.subtypeEquivRight fun _ => hSprev_fin.mem_toFinset)
      let eB : Fin hSmb_fin.toFinset.card ≃ S_mb :=
        (hSmb_fin.toFinset.equivFin.symm).trans (Equiv.subtypeEquivRight fun _ => hSmb_fin.mem_toFinset)
      let E_prev : ∀ j : Fin hSprev_fin.toFinset.card, SmoothCap4D (s2bBranchBdy S1 init.hG_eq (eP j).1) :=
        fun j => C (eP j).1
      let E_MB : ∀ j : Fin hSmb_fin.toFinset.card, SmoothCap4D (s24cBaseCapBdy Qv (eB j).1) :=
        fun j => M0 (eB j).1
      -- Build finite `Z_avoid`: all `M0` self-DPs, `M0` cross-hits, and `E_prev ∩ E_MB` hits!
      let Z_m_dp : Set M := ⋃ j : Fin hSmb_fin.toFinset.card,
        (fun p : ClosedD2 × ClosedD2 => (E_MB j).disc.core p.1) '' (E_MB j).disc.doublePoints
      let Z_m_cross : Set M := ⋃ j₁ : Fin hSmb_fin.toFinset.card, ⋃ j₂ : {j₂ : Fin hSmb_fin.toFinset.card // j₂ ≠ j₁},
        (fun p : ClosedD2 × ClosedD2 => (E_MB j₁).disc.core p.1) ''
          {p : ClosedD2 × ClosedD2 | (E_MB j₁).disc.core p.1 = (E_MB j₂.1).disc.core p.2}
      let Z_p_mb : Set M := ⋃ jP : Fin hSprev_fin.toFinset.card, ⋃ jB : Fin hSmb_fin.toFinset.card,
        (fun p : ClosedD2 × ClosedD2 => (E_prev jP).disc.core p.1) ''
          {p : ClosedD2 × ClosedD2 | (E_prev jP).disc.core p.1 = (E_MB jB).disc.core p.2}
      let Z_avoid : Set M := Z_m_dp ∪ Z_m_cross ∪ Z_p_mb
      have hZav_fin : Z_avoid.Finite := by
        refine ((Set.finite_iUnion fun j => ?_).union (Set.finite_iUnion fun j₁ => Set.finite_iUnion fun j₂ => ?_)).union
            (Set.finite_iUnion fun jP => Set.finite_iUnion fun jB => ?_)
        · have hDP : (E_MB j).disc.doublePoints.Finite := by
            rcases (eB j).1 with ⟨k, false | true⟩
            · exact outCaps.capA_finDP k
            · exact outCaps.capB_finDP k
          exact hDP.image _
        · have hne : (eB j₁).1 ≠ (eB j₂.1).1 := fun h => j₂.2 (eB.injective (Subtype.ext h)).symm
          have hfin := (init.pair_M0_M0 (eB j₁).1 (eB j₂.1).1).finite
          exact (hfin.subset fun p hp => ⟨fun h => hne (congrArg Prod.fst h), hp⟩).image _
        · exact (Classical.choice (hM0Pair (eP jP).1 (eB jB).1)).finite.image _
      have hZav_cent : ∀ u : ClosedD2, (C x₀).disc.core u ∈ Z_avoid → ‖u.1‖ < 1 / 2 := by
        intro u hu
        rcases hu with (h1 | h2) | h3
        · rcases Set.mem_iUnion.mp h1 with ⟨j, ⟨⟨v₁, v₂⟩, _, hEq⟩⟩
          exact (hM0In x₀ (eB j).1 u v₁ hEq.symm).1
        · rcases Set.mem_iUnion.mp h2 with ⟨j₁, hj₁⟩
          rcases Set.mem_iUnion.mp hj₁ with ⟨j₂, ⟨⟨v₁, v₂⟩, _, hEq⟩⟩
          exact (hM0In x₀ (eB j₁).1 u v₁ hEq.symm).1
        · rcases Set.mem_iUnion.mp h3 with ⟨jP, hjP⟩
          rcases Set.mem_iUnion.mp hjP with ⟨jB, ⟨⟨uP, vB⟩, _, hEq⟩⟩
          have hne : x₀ ≠ (eP jP).1 := fun h => by have := (eP jP).2.1; rw [← h, hx₀] at this; omega
          exact (hPairIn x₀ (eP jP).1 u uP hne hEq.symm).1
      -- Uniform `r_hit ∈ (0, 1/2)` bounding all `C x₀ ∩ E_MB j` hits!
      let AllHitsU : Set ClosedD2 := ⋃ j : Fin hSmb_fin.toFinset.card,
        Prod.fst '' {p : ClosedD2 × ClosedD2 | (C x₀).disc.core p.1 = (E_MB j).disc.core p.2}
      have hAllHits_fin : AllHitsU.Finite := Set.finite_iUnion fun j =>
        (Classical.choice (hM0Pair x₀ (eB j).1)).finite.image Prod.fst
      have hr_hit_ex : ∃ r_hit : ℝ, 0 < r_hit ∧ r_hit < 1 / 2 ∧
          ∀ (j : Fin hSmb_fin.toFinset.card) (u v : ClosedD2),
            (C x₀).disc.core u = (E_MB j).disc.core v → ‖u.1‖ < r_hit := by
        by_cases hneH : hAllHits_fin.toFinset.Nonempty
        · let m_rad := hAllHits_fin.toFinset.sup' hneH fun u => ‖u.1‖
          have hm_lt : m_rad < 1 / 2 := (Finset.sup'_lt_iff hneH).mpr fun u hu => by
            rcases Set.mem_iUnion.mp (hAllHits_fin.mem_toFinset.mp hu) with ⟨j, ⟨⟨u', v'⟩, hEq, rfl⟩⟩
            exact (hM0In x₀ (eB j).1 u' v' hEq).1
          refine ⟨(m_rad + 1 / 2) / 2, by linarith [Finset.le_sup' (f := fun u : ClosedD2 => ‖u.1‖) hneH.choose_spec, norm_nonneg hneH.choose.1],
            by linarith, fun j u v hEq => ?_⟩
          have hle : ‖u.1‖ ≤ m_rad := Finset.le_sup' (f := fun a : ClosedD2 => ‖a.1‖)
            (hAllHits_fin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨j, (u, v), hEq, rfl⟩))
          linarith
        · refine ⟨1 / 4, by norm_num, by norm_num, fun j u v hEq => False.elim (hneH ⟨u, ?_⟩)⟩
          exact hAllHits_fin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨j, (u, v), hEq, rfl⟩)
      obtain ⟨r_hit, hrhit0, hrhit_lt, hrhit_bd⟩ := hr_hit_ex
      -- Closed outer collar union of all OTHER `init.C_par0 a` (`a ≠ x₀`) meeting `C x₀`!
      let S_near : Set Idx := {a : Idx | a ≠ x₀ ∧ (Set.range (init.C_par0 a).disc.framing ∩ Set.range (C x₀).disc.framing).Nonempty}
      have hSnear_fin : S_near.Finite :=
        (extra05E_lf_finite_inter_compact hCpar0_lf hC_cpt).subset fun _ ha => ha.2
      let ClosedAvoid : Set M := ⋃ a ∈ S_near, (init.C_par0 a).disc.core '' {u : ClosedD2 | 1 / 2 ≤ ‖u.1‖}
      have hCl_cl : IsClosed ClosedAvoid :=
        hSnear_fin.isClosed_biUnion fun a _ =>
          ((isClosed_le continuous_const continuous_subtype_val.norm).isCompact.image
            (init.C_par0 a).disc.core.continuous).isClosed
      have hCl_av : ∀ u : ClosedD2, ‖u.1‖ < 1 / 2 → (C x₀).disc.core u ∉ ClosedAvoid := by
        intro u _ hmem
        rcases Set.mem_iUnion₂.mp hmem with ⟨a, haS, ua, hua_ge, huaEq⟩
        have ha_col : (C a).disc.core ua = (init.C_par0 a).disc.core ua :=
          hCol a (ua, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩) hua_ge
        exact not_lt_of_ge hua_ge (hPairIn a x₀ ua u haS.1 (ha_col.trans huaEq)).1
      -- Call `s24c_single_parCap_clean_step` on `C x₀`!
      obtain ⟨D', hD'_sub, hD'_col, hD'_finDP, hD'_selfIn, hD'_prev, hD'_prevFin,
          hD'_disjZ, hD'_clAv, hD'_mbIn, hD'_mbTr, hD'_mbPair, hD'_noDP⟩ :=
        s24c_single_parCap_clean_step P.continuous_r P.orient (sub24_r1SlabQuarter η_fill) hZobs_cl
          (C x₀) hrhit0 hrhit_lt (hSelfIn x₀) E_prev
          (fun j x y hEq => by
            have hne : x₀ ≠ (eP j).1 := fun h => by have := (eP j).2.1; rw [← h, hx₀] at this; omega
            have h := hPairIn x₀ (eP j).1 x y hne hEq
            exact ⟨h.1, h.2.trans (by norm_num)⟩)
          (fun j => by
            have hne : x₀ ≠ (eP j).1 := fun h => by have := (eP j).2.1; rw [← h, hx₀] at this; omega
            exact (init.hCpar0_bdy_disj x₀ (eP j).1 hne).mono_left (hSub x₀))
          E_MB
          (fun j u v hEq => ⟨hrhit_bd j u v hEq, (hM0In x₀ (eB j).1 u v hEq).2⟩)
          (fun j => hM0Tr x₀ (eB j).1)
          (fun j => Classical.choice (hM0Pair x₀ (eB j).1))
          hZav_fin hZav_cent hCl_cl hCl_av
          (fun j₁ j₂ hne v₁ v₂ hEq => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j₁, Set.mem_iUnion.mpr
            ⟨⟨j₂, hne.symm⟩, ⟨(v₁, v₂), hEq, rfl⟩⟩⟩)))
          (fun j v₁ v₂ hne hEq => Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨j, ⟨(v₁, v₂), ⟨hne, hEq⟩, rfl⟩⟩)))
      let C' : ∀ x : Idx, SmoothCap4D (s2bBranchBdy S1 init.hG_eq x) := fun x =>
        if h : x = x₀ then h ▸ D' else C x
      have hC'_x0 : C' x₀ = D' := dif_pos rfl
      have hC'_ne : ∀ {x : Idx}, x ≠ x₀ → C' x = C x := fun h => dif_neg h
      have hC'_sub : ∀ x, Set.range (C' x).disc.framing ⊆ Set.range (init.C_par0 x).disc.framing := fun x => by
        by_cases h : x = x₀
        · subst h; rw [hC'_x0]; exact hD'_sub.trans (hSub x₀)
        · rw [hC'_ne h]; exact hSub x
      have hC'_col : ∀ x (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc 2)‖ → (C' x).disc.framing p = (init.C_par0 x).disc.framing p := fun x p hp => by
        by_cases h : x = x₀
        · subst h; rw [hC'_x0]; exact (hD'_col p hp).trans (hCol x₀ p hp)
        · rw [hC'_ne h]; exact hCol x p hp
      -- Helper: if `C' x₀` meets `C y` (`enum y < n`), then `y ∈ S_prev`; if `C' x₀` meets `M0 m`, then `m ∈ S_mb`!
      have hMem_prev : ∀ {y : Idx} {u v : ClosedD2}, enum y < n → (C' x₀).disc.core u = (C y).disc.core v →
          ∃ j : Fin hSprev_fin.toFinset.card, (eP j).1 = y := fun {y u v} hy hEq => by
        have hm : y ∈ S_prev := ⟨hy, ⟨(C y).disc.core v, (C y).disc.range_core_subset ⟨v, rfl⟩,
          hD'_sub ((C' x₀).disc.range_core_subset (hC'_x0 ▸ ⟨u, hEq⟩))⟩⟩
        exact ⟨eP.symm ⟨y, hm⟩, congrArg Subtype.val (eP.apply_symm_apply ⟨y, hm⟩)⟩
      have hMem_mb : ∀ {m : S24CBaseCapIdx Qv} {u v : ClosedD2}, (C' x₀).disc.core u = (M0 m).disc.core v →
          ∃ j : Fin hSmb_fin.toFinset.card, (eB j).1 = m := fun {m u v} hEq => by
        have hm : m ∈ S_mb := ⟨(M0 m).disc.core v, (M0 m).disc.range_core_subset ⟨v, rfl⟩,
          hD'_sub ((C' x₀).disc.range_core_subset (hC'_x0 ▸ ⟨u, hEq⟩))⟩
        exact ⟨eB.symm ⟨m, hm⟩, congrArg Subtype.val (eB.apply_symm_apply ⟨m, hm⟩)⟩
      refine ⟨C', ⟨?_, hC'_sub, hC'_col, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun x hxn => ?_⟩
      · intro x hge
        have hne : x ≠ x₀ := fun h => by subst h; omega
        rw [hC'_ne hne]; exact hRest x (by omega)
      · intro x hlt
        by_cases h : x = x₀
        · subst h; rw [hC'_x0]; exact hD'_finDP
        · rw [hC'_ne h]; exact hFinDP x (by have : enum x ≠ n := fun he => h (henum_inj (he.trans hx₀.symm)); omega)
      · intro x u v huv hEq
        by_cases h : x = x₀
        · subst h; rw [hC'_x0] at hEq; exact hD'_selfIn u v huv hEq
        · rw [hC'_ne h] at hEq; exact hSelfIn x u v huv hEq
      · intro x y u v hxy hEq
        have hOne : ∀ a b : Idx, ∀ ua ub : ClosedD2, a ≠ b → (C' a).disc.core ua = (C' b).disc.core ub → ‖ua.1‖ < 1 / 2 := by
          intro a b ua ub hab hE
          by_contra hge; push Not at hge
          have ha : (C' a).disc.core ua = (init.C_par0 a).disc.core ua := hC'_col a (ua, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩) hge
          by_cases hb : 1 / 2 ≤ ‖ub.1‖
          · have hb' : (C' b).disc.core ub = (init.C_par0 b).disc.core ub := hC'_col b (ub, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩) hb
            exact not_lt_of_ge hge (init.hCpar0_cross_inner a b ua ub hab (ha.symm.trans (hE.trans hb'))).1
          · -- `a` is outside `1/2`, `b` is inside `1/2`: `C' b .core ub ∈ range (init.C_par0 b).framing`!
            -- Even simpler: `C' a` and `C' b` are in `C` except at `x₀`; check case `b = x₀` vs `b ≠ x₀`!
            by_cases hax0 : a = x₀
            · subst hax0; rw [hC'_x0, hC'_ne hab.symm] at hE
              have ha0 : D'.disc.core ua = (C x₀).disc.core ua := hD'_col (ua, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩) hge
              exact not_lt_of_ge hge (hPairIn x₀ b ua ub hab (ha0.symm.trans hE)).1
            · by_cases hbx0 : b = x₀
              · subst hbx0; rw [hC'_ne hax0, hC'_x0] at hE
                have ha0 : (C a).disc.core ua = (init.C_par0 a).disc.core ua :=
                  hCol a (ua, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩) hge
                have haS : a ∈ S_near := ⟨hax0, D'.disc.core ub,
                  (init.C_par0 a).disc.range_core_subset ⟨ua, ha0.symm.trans hE⟩,
                  hD'_sub (D'.disc.range_core_subset ⟨ub, rfl⟩)⟩
                exact hD'_clAv ub (not_le.mp hb) (Set.mem_iUnion₂.mpr ⟨a, haS, ua, hge, ha0.symm.trans hE⟩)
              · rw [hC'_ne hax0, hC'_ne hbx0] at hE
                exact not_lt_of_ge hge (hPairIn a b ua ub hab hE).1
        exact ⟨hOne x y u v hxy hEq, hOne y x v u hxy.symm hEq.symm⟩
      · intro x y hx hy hxy
        by_cases hxx0 : x = x₀
        · subst hxx0
          have hy_lt : enum y < n := by have : enum y ≠ n := fun he => hxy (henum_inj (hx₀.trans he.symm)); omega
          rw [hC'_ne hxy.symm]
          refine ⟨fun u v hEq => ?_, ?_⟩
          · obtain ⟨j, rfl⟩ := hMem_prev hy_lt hEq
            rw [hC'_x0] at hEq ⊢; exact (hD'_prev j u v hEq).2.2
          · by_cases hm : y ∈ S_prev
            · let j := eP.symm ⟨y, hm⟩
              have hj : (eP j).1 = y := congrArg Subtype.val (eP.apply_symm_apply ⟨y, hm⟩)
              rw [hC'_x0]; subst hj; exact hD'_prevFin j
            · exact Set.finite_empty.subset fun p hp =>
                let ⟨j, hj⟩ := hMem_prev hy_lt hp; hm (hj ▸ (eP j).2)
        · by_cases hyx0 : y = x₀
          · subst hyx0
            have hx_lt : enum x < n := by have : enum x ≠ n := fun he => hxy (henum_inj (he.trans hx₀.symm)); omega
            rw [hC'_ne hxy]
            refine ⟨fun u v hEq => ?_, ?_⟩
            · obtain ⟨j, rfl⟩ := hMem_prev hx_lt hEq.symm
              rw [hC'_x0] at hEq ⊢; exact (hD'_prev j v u hEq.symm).2.2.symm
            · by_cases hm : x ∈ S_prev
              · let j := eP.symm ⟨x, hm⟩
                have hj : (eP j).1 = x := congrArg Subtype.val (eP.apply_symm_apply ⟨x, hm⟩)
                rw [hC'_x0]; subst hj
                exact ((hD'_prevFin j).image Prod.swap).subset fun p hp => ⟨(p.2, p.1), hp.symm, rfl⟩
              · exact Set.finite_empty.subset fun p hp =>
                  let ⟨j, hj⟩ := hMem_prev hx_lt hp.symm; hm (hj ▸ (eP j).2)
          · have hx_lt : enum x < n := by have : enum x ≠ n := fun he => hxx0 (henum_inj (he.trans hx₀.symm)); omega
            have hy_lt : enum y < n := by have : enum y ≠ n := fun he => hyx0 (henum_inj (he.trans hx₀.symm)); omega
            rw [hC'_ne hxx0, hC'_ne hyx0]; exact hPairTr x y hx_lt hy_lt hxy
      · intro x m u v hEq
        by_cases h : x = x₀
        · subst h
          obtain ⟨j, hj⟩ := hMem_mb hEq
          rw [hC'_x0] at hEq; subst hj
          exact ⟨(hD'_mbIn j u v hEq).1.trans hrhit_lt, (hD'_mbIn j u v hEq).2⟩
        · rw [hC'_ne h] at hEq; exact hM0In x m u v hEq
      · intro x m u v hEq
        by_cases h : x = x₀
        · subst h
          obtain ⟨j, hj⟩ := hMem_mb hEq
          rw [hC'_x0] at hEq ⊢; subst hj; exact hD'_mbTr j u v hEq
        · rw [hC'_ne h] at hEq ⊢; exact hM0Tr x m u v hEq
      · intro x m
        by_cases h : x = x₀
        · subst h
          by_cases hm : m ∈ S_mb
          · let j := eB.symm ⟨m, hm⟩
            have hj : (eB j).1 = m := congrArg Subtype.val (eB.apply_symm_apply ⟨m, hm⟩)
            rw [hC'_x0]; subst hj; exact hD'_mbPair j
          · have hEmp : ∀ p : ClosedD2 × ClosedD2, (C' x₀).disc.core p.1 ≠ (M0 m).disc.core p.2 := fun p hp =>
              let ⟨j, hj⟩ := hMem_mb hp; hm (hj ▸ (eB j).2)
            exact ⟨{ finite := Set.finite_empty.subset fun p hp => (hEmp p hp).elim
                     inv := id, involutive := fun _ => rfl
                     no_fixed := fun p => (hEmp p.1 p.2).elim
                     opposite := fun p => (hEmp p.1 p.2).elim
                     sign_abs := fun p => (hEmp p.1 p.2).elim
                     hit := fun p => (hEmp p.1 p.2).elim
                     fill := fun p => (hEmp p.1 p.2).elim }⟩
        · rw [hC'_ne h]; exact hM0Pair x m
      · intro x m u v hx hEq
        by_cases h : x = x₀
        · subst h
          obtain ⟨j, hj⟩ := hMem_mb hEq
          rw [hC'_x0] at hEq ⊢; subst hj
          refine ⟨hD'_noDP j u v hEq, fun v' hv' => ?_, fun m₂ v₂ hm2 hEq2 => ?_⟩
          · by_contra hvne
            exact Set.disjoint_left.mp hD'_disjZ ⟨u, rfl⟩
              (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨j, ⟨(v, v'), ⟨hvne.symm, hEq.symm.trans hv'.symm⟩, hEq.symm⟩⟩)))
          · obtain ⟨j₂, hj₂⟩ := hMem_mb (by rw [hC'_x0]; exact hEq2)
            have hjne : j₂ ≠ j := fun h => hm2 (hj₂.symm.trans (congrArg (fun a => (eB a).1) h))
            subst hj₂
            exact Set.disjoint_left.mp hD'_disjZ ⟨u, rfl⟩
              (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr
                ⟨⟨j₂, hjne⟩, ⟨(v, v₂), hEq.symm.trans hEq2, hEq.symm⟩⟩⟩)))
        · rw [hC'_ne h] at hEq ⊢
          exact hNoBadM x m u v (by have : enum x ≠ n := fun he => h (henum_inj (he.trans hx₀.symm)); omega) hEq
      · intro x y m u₁ u₂ v hx hy hxy hEq1 hEq2
        by_cases hxx0 : x = x₀
        · subst hxx0
          have hy_lt : enum y < n := by have : enum y ≠ n := fun he => hxy (henum_inj (hx₀.trans he.symm)); omega
          rw [hC'_ne hxy.symm] at hEq2
          obtain ⟨jB, hjB⟩ := hMem_mb hEq1
          obtain ⟨jP, hjP⟩ := hMem_prev hy_lt (hEq1.trans hEq2.symm)
          rw [hC'_x0] at hEq1; subst hjB hjP
          exact Set.disjoint_left.mp hD'_disjZ ⟨u₁, rfl⟩
            (Or.inr (Set.mem_iUnion.mpr ⟨jP, Set.mem_iUnion.mpr ⟨jB, ⟨(u₂, v), hEq2, hEq2.trans hEq1.symm⟩⟩⟩))
        · by_cases hyx0 : y = x₀
          · subst hyx0
            have hx_lt : enum x < n := by have : enum x ≠ n := fun he => hxy (henum_inj (he.trans hx₀.symm)); omega
            rw [hC'_ne hxy] at hEq1
            obtain ⟨jB, hjB⟩ := hMem_mb hEq2
            obtain ⟨jP, hjP⟩ := hMem_prev hx_lt (hEq2.trans hEq1.symm)
            rw [hC'_x0] at hEq2; subst hjB hjP
            exact Set.disjoint_left.mp hD'_disjZ ⟨u₂, rfl⟩
              (Or.inr (Set.mem_iUnion.mpr ⟨jP, Set.mem_iUnion.mpr ⟨jB, ⟨(u₁, v), hEq1, hEq1.trans hEq2.symm⟩⟩⟩))
          · have hx_lt : enum x < n := by have : enum x ≠ n := fun he => hxx0 (henum_inj (he.trans hx₀.symm)); omega
            have hy_lt : enum y < n := by have : enum y ≠ n := fun he => hyx0 (henum_inj (he.trans hx₀.symm)); omega
            rw [hC'_ne hxx0] at hEq1; rw [hC'_ne hyx0] at hEq2
            exact hNoParCross x y m u₁ u₂ v hx_lt hy_lt hxy hEq1 hEq2
      · intro x hxn
        exact hC'_ne fun h => hxn (h ▸ hx₀)
    · -- No `x₀` with `enum x₀ = n`: keep `C` unchanged!
      refine ⟨C, ⟨fun x hge => hRest x (by omega), hSub, hCol,
        fun x hlt => hFinDP x (by have : enum x ≠ n := fun h => hex ⟨x, h⟩; omega),
        hSelfIn, hPairIn,
        fun x y hx hy hxy => hPairTr x y (by have : enum x ≠ n := fun h => hex ⟨x, h⟩; omega)
          (by have : enum y ≠ n := fun h => hex ⟨y, h⟩; omega) hxy,
        hM0In, hM0Tr, hM0Pair,
        fun x m u v hx hEq => hNoBadM x m u v (by have : enum x ≠ n := fun h => hex ⟨x, h⟩; omega) hEq,
        fun x y m u₁ u₂ v hx hy hxy h1 h2 =>
          hNoParCross x y m u₁ u₂ v (by have : enum x ≠ n := fun h => hex ⟨x, h⟩; omega)
            (by have : enum y ≠ n := fun h => hex ⟨y, h⟩; omega) hxy h1 h2⟩, fun _ _ => rfl⟩
  -- Build the sequence `seq : ℕ → ∀ x, SmoothCap4D ...` via `Nat.rec`:
  have hInv0 : Inv 0 init.C_par0 :=
    ⟨fun _ _ => rfl, fun _ => Subset.rfl, fun _ _ _ => rfl, fun _ h => (Nat.not_lt_zero _ h).elim,
     init.hCpar0_self_inner, init.hCpar0_cross_inner, fun _ _ h => (Nat.not_lt_zero _ h).elim,
     init.hCpar0_M0_inner, init.hCpar0_M0_transv, fun x m => ⟨init.pair_par_M0 x m⟩,
     fun _ _ _ _ h => (Nat.not_lt_zero _ h).elim, fun _ _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  let stepFn (n : ℕ) (st : {C : ∀ x : Idx, SmoothCap4D (s2bBranchBdy S1 init.hG_eq x) // Inv n C}) :
      {C' : ∀ x : Idx, SmoothCap4D (s2bBranchBdy S1 init.hG_eq x) // Inv (n + 1) C' ∧ ∀ x, enum x ≠ n → C' x = st.1 x} :=
    ⟨(hStep n st.1 st.2).choose, (hStep n st.1 st.2).choose_spec⟩
  let rec seq (n : ℕ) : {C : ∀ x : Idx, SmoothCap4D (s2bBranchBdy S1 init.hG_eq x) // Inv n C} :=
    match n with
    | 0 => ⟨init.C_par0, hInv0⟩
    | n + 1 => ⟨(stepFn n (seq n)).1, (stepFn n (seq n)).2.1⟩
  have hStab : ∀ (n m : ℕ) (x : Idx), enum x < n → n ≤ m → (seq m).1 x = (seq n).1 x := by
    intro n m x hlt hnm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm : n ≤ m
      · exact ((stepFn m (seq m)).2.2 x (by omega)).trans (ih hm)
      · have hEq : m + 1 = n := by omega
        subst hEq; rfl
  let C_lim : ∀ x : Idx, SmoothCap4D (s2bBranchBdy S1 init.hG_eq x) := fun x => (seq (enum x + 1)).1 x
  have hAt : ∀ (N : ℕ) (x : Idx), enum x < N → C_lim x = (seq N).1 x := fun N x hx =>
    (hStab (enum x + 1) N x (Nat.lt_succ_self _) hx).symm
  exact ⟨{
    C_par := C_lim
    hCpar_sub := fun x => (seq (enum x + 1)).2.2.1 x
    hCpar_collar := fun x => (seq (enum x + 1)).2.2.2.1 x
    hCpar_finDP := fun x => (seq (enum x + 1)).2.2.2.2.1 x (Nat.lt_succ_self _)
    hCpar_self_inner := fun x => (seq (enum x + 1)).2.2.2.2.2.1 x
    hCpar_pair_inner := fun x y u v hxy hEq => by
      let N := max (enum x) (enum y) + 1
      rw [hAt N x (by omega), hAt N y (by omega)] at hEq
      exact (seq N).2.2.2.2.2.2.1 x y u v hxy hEq
    hCpar_pair_transv := fun x y u v hxy hEq => by
      let N := max (enum x) (enum y) + 1
      rw [hAt N x (by omega), hAt N y (by omega)] at hEq ⊢
      exact ((seq N).2.2.2.2.2.2.2.1 x y (by omega) (by omega) hxy).1 u v hEq
    hCpar_pair_fin := fun x y hxy => by
      let N := max (enum x) (enum y) + 1
      rw [hAt N x (by omega), hAt N y (by omega)]
      exact ((seq N).2.2.2.2.2.2.2.1 x y (by omega) (by omega) hxy).2
    hCpar_M0_inner := fun x => (seq (enum x + 1)).2.2.2.2.2.2.2.2.1 x
    hCpar_M0_transv := fun x => (seq (enum x + 1)).2.2.2.2.2.2.2.2.2.1 x
    hCpar_M0_no_selfDP := fun x m u v hEq => ((seq (enum x + 1)).2.2.2.2.2.2.2.2.2.2.2.1 x m u v (Nat.lt_succ_self _) hEq).1
    hCpar_M0_no_baseDP := fun x m u v hEq => ((seq (enum x + 1)).2.2.2.2.2.2.2.2.2.2.2.1 x m u v (Nat.lt_succ_self _) hEq).2.1
    hCpar_M0_no_baseCross := fun x m₁ m₂ u v₁ v₂ hne hEq =>
      ((seq (enum x + 1)).2.2.2.2.2.2.2.2.2.2.2.1 x m₁ u v₁ (Nat.lt_succ_self _) hEq).2.2 m₂ v₂ hne.symm
    hCpar_M0_no_parCross := fun x y m u₁ u₂ v hxy hEq1 => by
      let N := max (enum x) (enum y) + 1
      rw [hAt N x (by omega)] at hEq1; rw [hAt N y (by omega)]
      exact (seq N).2.2.2.2.2.2.2.2.2.2.2.2 x y m u₁ u₂ v (by omega) (by omega) hxy hEq1
    pair_par_M0 := fun x m => Classical.choice ((seq (enum x + 1)).2.2.2.2.2.2.2.2.2.2.1 x m)
  }⟩

end Stage0Sweep

#print axioms s24c_single_parCap_clean_step
#print axioms s24c_exists_stage0_clean

end Poincare4DModern.Core
