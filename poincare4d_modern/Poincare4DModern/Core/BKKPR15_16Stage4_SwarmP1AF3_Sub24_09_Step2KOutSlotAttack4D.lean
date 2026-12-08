/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_ChainDAGToHP1Av34D

/-!
# Step 2 Adversarial `K_out_slot` Bloat Obstruction (`Sub24_09`, `CLAUDE-CMD-42`/`43`)
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24_09_Step2KOutSlotAttack4D`)

Proves 4 formal obstructions against `SwFinal_99B.hStep2` (`15:15` revision) for unconstrained
`K_out_slot ⊆ K_out_env`: arbitrary compact bloat `B ⊆ rCyl l`, point bloat `{y}`, forced
`Top_lid` intersection under `Wall_lat ⊆ K_out_slot' (false, p)`, and formal refutation of
every retained-base-shell (`SwP1Wire_03B`/`03C`) incoming-tube construction.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

local notation "e2p" => euc4ToEuc2Prod
local notation "p2e" => euc2ProdToEuc4
local notation "Ann" => cdx25B_annulus
local notation "pB" => cdxAstra25_partnerBase
local notation "rCyl" => swFinalOutEnv_retCyl
local notation "BP" => swFinalBasePunc
local notation "gF" => swFinalGroupF_g
local notation "slF" => swFinalGroupF_slot
local notation "DonF" => CdxAstraV3BDonorFamily
local notation "RegA" => Cdx25B2RegularAnnulus
local notation "S1H" => SwarmV5.SwarmTorusStage1NeckHandoff
local notation "GenC" => Extra05EGenericCapFamily
local notation "St3O" => P1APreparedStage3Output_v5
local notation "DETI" => TwoScaleGenuineSmoothCInfDETInput

section Helpers

private lemma sub24_09_isCompact_box (u₀ : Euc 2) (r_u ρ_v : ℝ) :
    IsCompact {z : Euc4 | ‖(e2p z).1 - u₀‖ ≤ r_u ∧ ‖(e2p z).2‖ ≤ ρ_v} := by
  have hcl : IsClosed {z : Euc4 | ‖(e2p z).1 - u₀‖ ≤ r_u ∧ ‖(e2p z).2‖ ≤ ρ_v} :=
    (isClosed_le (euc4FstCLM.continuous.sub continuous_const).norm continuous_const).inter
      (isClosed_le euc4SndCLM.continuous.norm continuous_const)
  have hsub : {z : Euc4 | ‖(e2p z).1 - u₀‖ ≤ r_u ∧ ‖(e2p z).2‖ ≤ ρ_v} ⊆
      closedBall (p2e (u₀, 0)) (r_u + ρ_v) := fun z hz => by
    rw [mem_closedBall, dist_eq_norm]
    have hsubEq : z - p2e (u₀, 0) = p2e ((e2p z).1 - u₀, (e2p z).2) := by
      have : euc2ProdToEuc4CLM (e2p z) = z := euc2ProdToEuc4_euc4ToEuc2Prod z
      rw [← this, show p2e (u₀, 0) = euc2ProdToEuc4CLM (u₀, 0) from rfl, ← map_sub]
      simp only [Prod.sub_def, sub_zero]; rfl
    rw [hsubEq]
    have hsq : ‖p2e ((e2p z).1 - u₀, (e2p z).2)‖ ^ 2 = ‖(e2p z).1 - u₀‖ ^ 2 + ‖(e2p z).2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
    nlinarith [hsq, norm_nonneg (p2e ((e2p z).1 - u₀, (e2p z).2)), norm_nonneg ((e2p z).1 - u₀),
      norm_nonneg (e2p z).2, hz.1, hz.2]
  exact (isCompact_closedBall _ _).of_isClosed_subset hcl hsub

private lemma sub24_09_isOpen_image_of_bij {M : Type} [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {f : Euc4 → M} {U : Set Euc4}
    (hU : IsOpen U) (hcd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f U)
    (hbij : ∀ x ∈ U, Bijective (fderiv ℝ (chartAt Euc4 (f x) ∘ f) x)) :
    IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hxU, rfl⟩
  let e := chartAt Euc4 (f x)
  let W₀ : Set Euc4 := U ∩ f ⁻¹' e.source
  have hW₀_open : IsOpen W₀ := hcd.continuousOn.isOpen_inter_preimage hU e.open_source
  have hcdW : ContDiffOn ℝ ∞ (e ∘ f) W₀ :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).comp
        (hcd.mono inter_subset_left) fun _ h => h.2)
  have hbx := hbij x hxU
  let eL : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ f) x)
    (LinearMap.ker_eq_bot.mpr hbx.1) (LinearMap.range_eq_top.mpr hbx.2)
  have hsf : HasStrictFDerivAt (e ∘ f) (eL : Euc4 →L[ℝ] Euc4) x :=
    (hcdW.contDiffAt (hW₀_open.mem_nhds ⟨hxU, mem_chart_source Euc4 (f x)⟩)).hasStrictFDerivAt (by simp)
  let loc := hsf.toOpenPartialHomeomorph (e ∘ f)
  have hN_open : IsOpen (e.source ∩ e ⁻¹' (loc.target ∩ loc.symm ⁻¹' W₀)) :=
    e.continuousOn.isOpen_inter_preimage e.open_source
      (loc.continuousOn_symm.isOpen_inter_preimage loc.open_target hW₀_open)
  have hfx_N : f x ∈ e.source ∩ e ⁻¹' (loc.target ∩ loc.symm ⁻¹' W₀) := by
    refine ⟨mem_chart_source Euc4 (f x), loc.map_source hsf.mem_toOpenPartialHomeomorph_source, ?_⟩
    have hinv : loc.symm (e (f x)) = x := loc.left_inv hsf.mem_toOpenPartialHomeomorph_source
    change loc.symm (e (f x)) ∈ W₀; rw [hinv]; exact ⟨hxU, mem_chart_source Euc4 (f x)⟩
  exact Filter.mem_of_superset (hN_open.mem_nhds hfx_N) fun y hy =>
    ⟨loc.symm (e y), hy.2.2.1, e.injOn hy.2.2.2 hy.1 (loc.right_inv hy.2.1)⟩

end Helpers

section KOutSlotAttack

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : DETI r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : St3O (stage4TwoRoundEta_v4 η_fill) P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift} {S1 : S1H Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : GenC (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq)) (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G} {R : Bool → DonF Sel}
  {CA_ext : SwFinal99BThinCap R false} {CB_ext : SwFinal99BThinCap R true}

/-- **Theorem 1 (`sub24_09_step0Env_adversarial_Kslot_bloat`)**:
Because `SwFinal99BStep0Env` bounds `K_out_slot j₀` above only by `K_out_env j₀ ⊇ rCyl l`,
unioning `K_out_slot j₀` with ANY compact `B ⊆ rCyl Qv l (x₀ l) (r_u l) ((1 + ε_post l) * (S1.ρ l).1)`
disjoint from `K_out_slot k (k ≠ j₀)` preserves ALL 17 fields of `SwFinal99BStep0Env`. -/
theorem sub24_09_step0Env_adversarial_Kslot_bloat
    {r_res r_unell δ_far b_clif : Qv.Q.S.κ → ℝ} {x₀ : Qv.Q.S.κ → ClosedD2} {δ₀ ρ_graph : Qv.Q.S.κ → ℝ}
    {a_k : Qv.Q.S.κ → Euc 2 → Euc 2} {φ_cut : Qv.Q.S.κ → ℝ → Euc 2 → Euc 2}
    {r_u ε_post : Qv.Q.S.κ → ℝ} {Φ_l : Qv.Q.S.κ → SmoothEucDiffeo 4}
    {d_thin r_exp ρ_cap : Bool × S2BPuncIdx Sel → ℝ}
    {K_out_slot K_out_env : Bool × S2BPuncIdx Sel → Set M} {Z_out_env : Set M}
    (hEnv : SwFinal99BStep0Env R CA_ext CB_ext r_res r_unell δ_far b_clif x₀ δ₀ ρ_graph a_k φ_cut
      r_u ε_post Φ_l d_thin r_exp ρ_cap K_out_slot K_out_env Z_out_env)
    (j₀ : Bool × S2BPuncIdx Sel) {B : Set M}
    (hB_cpt : IsCompact B)
    (hB_sub : B ⊆ rCyl Qv (pB Sel j₀.2) (x₀ (pB Sel j₀.2)) (r_u (pB Sel j₀.2))
      ((1 + ε_post (pB Sel j₀.2)) * (S1.ρ (pB Sel j₀.2)).1))
    (hB_disj : ∀ k : Bool × S2BPuncIdx Sel, k ≠ j₀ → Disjoint B (K_out_slot k)) :
    SwFinal99BStep0Env R CA_ext CB_ext r_res r_unell δ_far b_clif x₀ δ₀ ρ_graph a_k φ_cut
      r_u ε_post Φ_l d_thin r_exp ρ_cap
      (Function.update K_out_slot j₀ (K_out_slot j₀ ∪ B)) K_out_env Z_out_env := by
  classical
  have hB_Kenv : B ⊆ K_out_env j₀ := by
    rw [hEnv.hKenv_eq j₀]
    exact hB_sub.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))
  refine
    { hClosed := hEnv.hClosed
      hAllCores := hEnv.hAllCores
      hParBdry := hEnv.hParBdry
      hStage1Tori := hEnv.hStage1Tori
      hK_sub_Z := hEnv.hK_sub_Z
      hKslot_cpt := fun k => by
        by_cases hk : k = j₀
        · subst hk; simpa using (hEnv.hKslot_cpt k).union hB_cpt
        · simpa [Function.update_of_ne hk] using hEnv.hKslot_cpt k
      hKslot_sub_Kenv := fun k => by
        by_cases hk : k = j₀
        · subst hk; simpa using union_subset (hEnv.hKslot_sub_Kenv k) hB_Kenv
        · simpa [Function.update_of_ne hk] using hEnv.hKslot_sub_Kenv k
      hKslot_pw := fun k₁ k₂ hne => by
        dsimp only [Function.onFun]
        by_cases h1 : k₁ = j₀
        · subst h1
          have h2 : k₂ ≠ k₁ := hne.symm
          rw [Function.update_self, Function.update_of_ne h2]
          exact (hEnv.hKslot_pw hne).union_left (hB_disj k₂ h2)
        · by_cases h2 : k₂ = j₀
          · subst h2
            rw [Function.update_of_ne h1, Function.update_self]
            exact (hEnv.hKslot_pw hne).union_right (hB_disj k₁ h1).symm
          · rw [Function.update_of_ne h1, Function.update_of_ne h2]
            exact hEnv.hKslot_pw hne
      hKslot_contains := fun k => by
        by_cases hk : k = j₀
        · subst hk; simpa using (hEnv.hKslot_contains k).trans subset_union_left
        · simpa [Function.update_of_ne hk] using hEnv.hKslot_contains k
      hKenv_eq := hEnv.hKenv_eq
      hKenv_cpt := hEnv.hKenv_cpt
      hKenv_lf := hEnv.hKenv_lf
      hKenv_N := hEnv.hKenv_N
      hRet_top := hEnv.hRet_top
      hCornerParams := hEnv.hCornerParams
      hSlotParams := hEnv.hSlotParams
      hCyl_clear := hEnv.hCyl_clear }

/-- **Theorem 2 (`sub24_09_step0Env_adversarial_Kslot_point_bloat`)**:
Point-insertion corollary (`B = {y}`): ANY point `y ∈ rCyl l` avoiding `K_out_slot k (k ≠ j₀)`
can be placed into `K_out_slot' j₀` while preserving `SwFinal99BStep0Env` — blocking both
`hIn₀_disj_otherKslot` (`j₀ = (!i₀.1, i₀.2)`) and `hIn₀_disj_ownAbove` (`j₀ = i₀` outside
`‖u - (x₀ l).1‖ ≤ δ₀ l ∧ ‖v‖ ≤ R_0 i₀ * (S1.ρ l).1`, e.g. on `δ₀ l < ‖u - (x₀ l).1‖ ≤ 2 * δ₀ l`). -/
theorem sub24_09_step0Env_adversarial_Kslot_point_bloat
    {r_res r_unell δ_far b_clif : Qv.Q.S.κ → ℝ} {x₀ : Qv.Q.S.κ → ClosedD2} {δ₀ ρ_graph : Qv.Q.S.κ → ℝ}
    {a_k : Qv.Q.S.κ → Euc 2 → Euc 2} {φ_cut : Qv.Q.S.κ → ℝ → Euc 2 → Euc 2}
    {r_u ε_post : Qv.Q.S.κ → ℝ} {Φ_l : Qv.Q.S.κ → SmoothEucDiffeo 4}
    {d_thin r_exp ρ_cap : Bool × S2BPuncIdx Sel → ℝ}
    {K_out_slot K_out_env : Bool × S2BPuncIdx Sel → Set M} {Z_out_env : Set M}
    (hEnv : SwFinal99BStep0Env R CA_ext CB_ext r_res r_unell δ_far b_clif x₀ δ₀ ρ_graph a_k φ_cut
      r_u ε_post Φ_l d_thin r_exp ρ_cap K_out_slot K_out_env Z_out_env)
    (j₀ : Bool × S2BPuncIdx Sel) {y : M}
    (hy_cyl : y ∈ rCyl Qv (pB Sel j₀.2) (x₀ (pB Sel j₀.2)) (r_u (pB Sel j₀.2))
      ((1 + ε_post (pB Sel j₀.2)) * (S1.ρ (pB Sel j₀.2)).1))
    (hy_other : ∀ k : Bool × S2BPuncIdx Sel, k ≠ j₀ → y ∉ K_out_slot k) :
    SwFinal99BStep0Env R CA_ext CB_ext r_res r_unell δ_far b_clif x₀ δ₀ ρ_graph a_k φ_cut
      r_u ε_post Φ_l d_thin r_exp ρ_cap
      (Function.update K_out_slot j₀ (K_out_slot j₀ ∪ {y})) K_out_env Z_out_env ∧
    y ∈ Function.update K_out_slot j₀ (K_out_slot j₀ ∪ {y}) j₀ :=
  ⟨sub24_09_step0Env_adversarial_Kslot_bloat hEnv j₀ isCompact_singleton
      (singleton_subset_iff.mpr hy_cyl)
      (fun k hk => disjoint_singleton_left.mpr (hy_other k hk)),
    by simp⟩

/-- **Theorem 3 (`sub24_09_step2_forced_to_hit_topLid_of_wallLat`)**:
Let `i₀ := (true, p)`, `j₀ := (false, p)` on base `l := pB Sel p`, and let `Wall_lat` and `Top_lid`
be the compact lateral wall (`‖u - x₀‖ = (3/4) * δ_far l`) and top lid (`‖v‖ = (1 + ε_post l) * ρ_l`)
of the sub-cylinder `B_in := {‖u - x₀‖ < (3/4) * δ_far l ∧ ‖v‖ < (1 + ε_post l) * ρ_l}`.
Whenever `Wall_lat` avoids `K_out_slot k` for `k ≠ j₀`:
1. `K_out_slot' := Function.update K_out_slot j₀ (K_out_slot j₀ ∪ Wall_lat)` satisfies `SwFinal99BStep0Env`;
2. EVERY `SwFinal99BStep2RawInPack` over `K_out_slot'` MUST intersect `Top_lid`! -/
theorem sub24_09_step2_forced_to_hit_topLid_of_wallLat
    {r_res ρ_user cut_extra α_cut r_pole R_col r_unell δ_W δ_far c_z L_φ L_αv : Qv.Q.S.κ → ℝ}
    {b_q b_w_base : Qv.Q.S.κ → Bool} {x₀ : Qv.Q.S.κ → ClosedD2} {δ₀ ρ_graph : Qv.Q.S.κ → ℝ}
    {a_k : Qv.Q.S.κ → Euc 2 → Euc 2} {φ_cut : Qv.Q.S.κ → ℝ → Euc 2 → Euc 2}
    (hQv : SwFinal99BQvGraphClamp (hLift := hLift) r_res ρ_user cut_extra α_cut r_pole R_col r_unell
      δ_W δ_far c_z L_φ L_αv b_q b_w_base x₀ δ₀ ρ_graph a_k φ_cut)
    {probe : Sub24ForeignBaseProbe Qv hLift} {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_res : Set M}
    {b_clif : Qv.Q.S.κ → ℝ}
    (hGood : SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif)
    {r_u ε_post : Qv.Q.S.κ → ℝ} {Φ_l : Qv.Q.S.κ → SmoothEucDiffeo 4}
    {d_thin r_exp ρ_cap : Bool × S2BPuncIdx Sel → ℝ}
    {K_out_slot K_out_env : Bool × S2BPuncIdx Sel → Set M} {Z_out_env : Set M}
    (hEnv : SwFinal99BStep0Env R CA_ext CB_ext r_res r_unell δ_far b_clif x₀ δ₀ ρ_graph a_k φ_cut
      r_u ε_post Φ_l d_thin r_exp ρ_cap K_out_slot K_out_env Z_out_env)
    {C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {R_src : SwFinalGroupFPosIdx Sel → ℝ} {u : ∀ x, Fin (gF Sel x) → Euc 2}
    {δ ε_p : ∀ x, Fin (gF Sel x) → ℝ} {t_p lam c_tot scale dv_fac : S2BPuncIdx Sel → ℝ}
    {σ_n : S2BPuncIdx Sel → Bool} {Φ_sub : S2BPuncIdx Sel → Euc4 → M}
    {A_bend : Bool × S2BPuncIdx Sel → RegA M}
    (hP1 : SwFinal99BStep1InstAPack R CA_ext CB_ext Z_out_env C R_src u δ ε_p
      t_p lam c_tot scale dv_fac σ_n Φ_sub A_bend)
    (p : S2BPuncIdx Sel) :
    let l := pB Sel p
    let i₀ : Bool × S2BPuncIdx Sel := (true, p)
    let j₀ : Bool × S2BPuncIdx Sel := (false, p)
    let Wall_lat : Set M := (Qv.Q.S.whitney l).extMap ''
      {z : Euc4 | ‖(e2p z).1 - (x₀ l).1‖ = (3 / 4 : ℝ) * δ_far l ∧ ‖(e2p z).2‖ ≤ (1 + ε_post l) * (S1.ρ l).1}
    let Top_lid : Set M := (Qv.Q.S.whitney l).extMap ''
      {z : Euc4 | ‖(e2p z).1 - (x₀ l).1‖ ≤ (3 / 4 : ℝ) * δ_far l ∧ ‖(e2p z).2‖ = (1 + ε_post l) * (S1.ρ l).1}
    let K_out_slot' := Function.update K_out_slot j₀ (K_out_slot j₀ ∪ Wall_lat)
    (∀ k : Bool × S2BPuncIdx Sel, k ≠ j₀ → Disjoint Wall_lat (K_out_slot k)) →
    SwFinal99BStep0Env R CA_ext CB_ext r_res r_unell δ_far b_clif x₀ δ₀ ρ_graph a_k φ_cut
      r_u ε_post Φ_l d_thin r_exp ρ_cap K_out_slot' K_out_env Z_out_env ∧
    ∀ {flipW_eff b_pole b_u : Bool × S2BPuncIdx Sel → Bool}
      {ρ_0 R_0 r_u_ceil δ_ceil : Bool × S2BPuncIdx Sel → ℝ} {A_in₀ : Bool × S2BPuncIdx Sel → RegA M},
      SwFinal99BStep2RawInPack R CA_ext CB_ext x₀ δ₀ ε_post Φ_l ρ_cap K_out_slot'
        C u δ flipW_eff b_pole b_u ρ_0 R_0 r_u_ceil δ_ceil A_in₀ →
      ((A_in₀ i₀).F '' Ann ∩ Top_lid).Nonempty := by
  intro l i₀ j₀ Wall_lat Top_lid K_out_slot' hWall_disj
  have hS2B := hQv.hS2B l
  have hCl := hQv.hClamp l
  have hCP := hEnv.hCornerParams l
  have hδf0 : 0 < δ_far l := hQv.hP.hδfar_pos l
  have hρl0 : 0 < (S1.ρ l).1 := (S1.ρ l).2.1
  have hru_ge : (3 / 4 : ℝ) * δ_far l ≤ r_u l := by linarith [hCP.2.2.2.2.2.2.2.2.1]
  have hB_cl_cpt : IsCompact {z : Euc4 | ‖(e2p z).1 - (x₀ l).1‖ ≤ (3 / 4 : ℝ) * δ_far l ∧
      ‖(e2p z).2‖ ≤ (1 + ε_post l) * (S1.ρ l).1} :=
    sub24_09_isCompact_box (x₀ l).1 ((3 / 4 : ℝ) * δ_far l) ((1 + ε_post l) * (S1.ρ l).1)
  have hWall_cpt : IsCompact Wall_lat := by
    have hcl : IsClosed {z : Euc4 | ‖(e2p z).1 - (x₀ l).1‖ = (3 / 4 : ℝ) * δ_far l ∧
        ‖(e2p z).2‖ ≤ (1 + ε_post l) * (S1.ρ l).1} :=
      (isClosed_eq (euc4FstCLM.continuous.sub continuous_const).norm continuous_const).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const)
    exact (hB_cl_cpt.of_isClosed_subset hcl fun _ hz => ⟨hz.1.le, hz.2⟩).image
      (Qv.Q.S.whitney l).contMDiff_extMap.continuous
  have hWall_sub : Wall_lat ⊆ rCyl Qv l (x₀ l) (r_u l) ((1 + ε_post l) * (S1.ρ l).1) := by
    rintro _ ⟨z, ⟨hu, hv⟩, rfl⟩; exact ⟨z, ⟨by linarith, hv⟩, rfl⟩
  have hEnv' := sub24_09_step0Env_adversarial_Kslot_bloat hEnv j₀ hWall_cpt hWall_sub hWall_disj
  refine ⟨hEnv', fun {flipW_eff b_pole b_u ρ_0 R_0 r_u_ceil δ_ceil A_in₀} hP2 => ?_⟩
  let B_in : Set Euc4 := {z : Euc4 | ‖(e2p z).1 - (x₀ l).1‖ < (3 / 4 : ℝ) * δ_far l ∧
    ‖(e2p z).2‖ < (1 + ε_post l) * (S1.ρ l).1}
  let U_in : Set M := (Qv.Q.S.whitney l).extMap '' B_in
  have hBin_open : IsOpen B_in :=
    (isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hUin_open : IsOpen U_in := by
    refine sub24_09_isOpen_image_of_bij hBin_open (Qv.Q.S.whitney l).contMDiff_extMap.contMDiffOn fun z hz => ?_
    have hu1 : ‖(e2p z).1‖ ≤ 1 := by
      have htri := norm_add_le (x₀ l).1 ((e2p z).1 - (x₀ l).1)
      rw [add_sub_cancel] at htri
      linarith [htri, hz.1, hCl.1, hS2B.2.2.2.2.1, Qv.Q.bandStart_lt_half l, hS2B.2.1]
    have hv1 : ‖(e2p z).2‖ ≤ 1 := by
      linarith [hz.2, hCP.2.2.2.2.2.2.2.1, hCP.2.2.2.1]
    let p_h : StandardHandle := (⟨(e2p z).1, mem_closedBall_zero_iff.mpr hu1⟩,
      ⟨(e2p z).2, mem_closedBall_zero_iff.mpr hv1⟩)
    have hzEq : handleToEuc4 p_h = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    have hbij := Qv.Q.S.whitney_bij_fderiv l p_h
    rwa [hzEq] at hbij
  have hFr_sub : frontier U_in ⊆ Wall_lat ∪ Top_lid := by
    have hKcl_cl : IsClosed ((Qv.Q.S.whitney l).extMap '' {z : Euc4 |
        ‖(e2p z).1 - (x₀ l).1‖ ≤ (3 / 4 : ℝ) * δ_far l ∧ ‖(e2p z).2‖ ≤ (1 + ε_post l) * (S1.ρ l).1}) :=
      (hB_cl_cpt.image (Qv.Q.S.whitney l).contMDiff_extMap.continuous).isClosed
    have hUsub : U_in ⊆ (Qv.Q.S.whitney l).extMap '' {z : Euc4 |
        ‖(e2p z).1 - (x₀ l).1‖ ≤ (3 / 4 : ℝ) * δ_far l ∧ ‖(e2p z).2‖ ≤ (1 + ε_post l) * (S1.ρ l).1} :=
      image_mono fun _ hz => ⟨hz.1.le, hz.2.le⟩
    intro y hy
    have hyK : y ∈ (Qv.Q.S.whitney l).extMap '' {z : Euc4 |
        ‖(e2p z).1 - (x₀ l).1‖ ≤ (3 / 4 : ℝ) * δ_far l ∧ ‖(e2p z).2‖ ≤ (1 + ε_post l) * (S1.ρ l).1} :=
      closure_minimal hUsub hKcl_cl hy.1
    have hyNotU : y ∉ U_in := by have h2 := hy.2; rwa [hUin_open.interior_eq] at h2
    rcases hyK with ⟨z, ⟨hu, hv⟩, rfl⟩
    rcases lt_or_eq_of_le hu with hult | hueq
    · rcases lt_or_eq_of_le hv with hvlt | hveq
      · exact (hyNotU ⟨z, ⟨hult, hvlt⟩, rfl⟩).elim
      · exact Or.inr ⟨z, ⟨hult.le, hveq⟩, rfl⟩
    · exact Or.inl ⟨z, ⟨hueq, hv⟩, rfl⟩
  let q₀ : attachingRegion := ⟨(⟨torusBaseE0, mem_closedBall_zero_iff.mpr (by rw [norm_torusBaseE0])⟩,
    ⟨0, mem_closedBall_self zero_le_one⟩), by
      show torusBaseE0 ∈ Metric.sphere (0 : Euc 2) 1; rw [mem_sphere_zero_iff_norm, norm_torusBaseE0]⟩
  let γ : ℝ → M := fun t => (A_in₀ i₀).F (p2e (t • q₀.1.1.1, q₀.1.2.1))
  have hγ_ann : ∀ t ∈ Icc (1 : ℝ) (3 / 2), p2e (t • q₀.1.1.1, q₀.1.2.1) ∈ Ann := fun t ht =>
    cdx25B2_param_mem ht.1 ht.2 q₀
  have hγ_cont : ContinuousOn γ (Icc (1 : ℝ) (3 / 2)) :=
    (A_in₀ i₀).hcd.continuousOn.comp
      (euc2ProdToEuc4CLM.continuous.comp ((continuous_id.smul continuous_const).prodMk continuous_const)).continuousOn
      fun t ht => (A_in₀ i₀).hSub (hγ_ann t ht)
  have hγ32 : γ (3 / 2) ∈ U_in := by
    change (A_in₀ i₀).F (p2e ((3 / 2 : ℝ) • q₀.1.1.1, q₀.1.2.1)) ∈ U_in
    rw [hP2.hIn₀_poleRim i₀ q₀]
    have h0q : tgReflY2D (flipW_eff i₀) (tgReflX2D (b_pole i₀) q₀.1.2.1) = 0 := by
      ext k; fin_cases k <;> simp [q₀, tgReflY2D, tgReflX2D]
    rw [h0q, smul_zero, add_zero]
    let u₀ : Euc 2 := (swFinal03_z_p R i₀).1
    let v₀ : Euc 2 := (R_0 i₀ * (S1.ρ l).1) • tgReflX2D (b_u i₀) q₀.1.1.1
    have hu₀_near : ‖u₀ - (x₀ l).1‖ < δ_far l / 4 := by
      have hzp := swFinal03_z_p_props R i₀
      have hcut := hGood.h04A.hCut i₀
      exact hQv.hz_near l ((R i₀.1).num.offset_pos i₀.2) hcut ((R i₀.1).num.offset_bd i₀.2)
        ((R i₀.1).num.width_pos i₀.2) ((R i₀.1).num.width_bd i₀.2) ((R i₀.1).torus i₀.2)
        (swFinal03_z_p R i₀) hzp.2.2.2.1
    have hv₀_norm : ‖v₀‖ = R_0 i₀ * (S1.ρ l).1 := by
      dsimp only [v₀]
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith [hP2.hR0_gt1 i₀]) hρl0.le),
        tgReflX2D_norm, mem_sphere_zero_iff_norm.mp q₀.2, mul_one]
    have hv₀_lt : ‖v₀‖ < (1 + ε_post l) * (S1.ρ l).1 := by
      rw [hv₀_norm]
      have hR := hP2.hR0_lt_eps i₀
      have hε0 : 0 < ε_post l := hCP.2.2.2.2.2.1
      nlinarith
    have hu₀_le : ‖u₀ - (x₀ l).1‖ ≤ δ₀ l := by linarith [hu₀_near, hCl.1]
    have hΦeq := hCP.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u₀ v₀ hu₀_le hv₀_lt.le
    change (Qv.Q.S.whitney l).extMap ((Φ_l l).toEquiv (p2e (u₀, v₀))) ∈ U_in
    rw [hΦeq]
    refine ⟨p2e (u₀ + (a_k l v₀ - (x₀ l).1), v₀), ?_, rfl⟩
    change ‖(e2p (p2e (u₀ + (a_k l v₀ - (x₀ l).1), v₀))).1 - (x₀ l).1‖ < (3 / 4 : ℝ) * δ_far l ∧
      ‖(e2p (p2e (u₀ + (a_k l v₀ - (x₀ l).1), v₀))).2‖ < (1 + ε_post l) * (S1.ρ l).1
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hak_bd : ‖a_k l v₀ - (x₀ l).1‖ ≤ δ_far l / 8 :=
      (hCP.2.2.2.2.2.2.2.2.2.2.2.1 v₀ hv₀_lt.le).trans (min_le_right _ _)
    have htri := norm_add_le (u₀ - (x₀ l).1) (a_k l v₀ - (x₀ l).1)
    rw [show u₀ - (x₀ l).1 + (a_k l v₀ - (x₀ l).1) = u₀ + (a_k l v₀ - (x₀ l).1) - (x₀ l).1 by abel] at htri
    exact ⟨by linarith, hv₀_lt⟩
  have hγ1 : γ 1 ∉ U_in := by
    obtain ⟨⟨x, j⟩, hEq⟩ := (swFinalGroupF_slot_bijective Sel).2 i₀
    have hUin_Z : U_in ⊆ Z_out_env := by
      have hsub_r : U_in ⊆ rCyl Qv l (x₀ l) (r_u l) ((1 + ε_post l) * (S1.ρ l).1) :=
        image_mono fun _ hz => ⟨by linarith [hz.1], hz.2.le⟩
      have hsub_K : rCyl Qv l (x₀ l) (r_u l) ((1 + ε_post l) * (S1.ρ l).1) ⊆ K_out_env i₀ := by
        rw [hEnv.hKenv_eq i₀]
        exact subset_union_left.trans (subset_union_left.trans subset_union_left)
      exact (hsub_r.trans hsub_K).trans (hEnv.hK_sub_Z i₀)
    have hγ1_BP : γ 1 ∈ BP C u δ x := by
      have h1 : γ 1 = (A_in₀ (slF Sel x j)).F (handleToEuc4 q₀.1) := by
        dsimp only [γ]; rw [← hEq, one_smul]; rfl
      rw [h1, hP2.hInstB_raw.hRim_in x j q₀]
      have hCol := hP1.hInstA.hCollar
      have hu_lt1 : ‖u x j + δ x j • q₀.1.1.1‖ ≤ 1 := by
        have htri := norm_add_le (u x j) (δ x j • q₀.1.1.1)
        rw [norm_smul, Real.norm_of_nonneg (hCol.hδ0 x j).le, mem_sphere_zero_iff_norm.mp q₀.2, mul_one] at htri
        have hcol := hCol.hu_col_in x j
        have hR1 := hCol.hRsrc1 x
        have hε0 := hCol.hε0 x j
        have hδ0 := hCol.hδ0 x j
        nlinarith
      let p_b : StandardHandle := (⟨u x j + δ x j • q₀.1.1.1, mem_closedBall_zero_iff.mpr hu_lt1⟩, q₀.1.2)
      refine ⟨p_b, fun j' => ?_, ((C x).disc.extMap_eq p_b).symm⟩
      by_cases hjj : j' = j
      · subst hjj; simp only [p_b, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hCol.hδ0 x j').le,
          mem_sphere_zero_iff_norm.mp q₀.2, mul_one, le_rfl]
      · have hsep := hCol.hu_col_disj x (Ne.symm hjj)
        have htri := norm_add_le ((u x j + δ x j • q₀.1.1.1) - u x j') (-(δ x j • q₀.1.1.1))
        rw [show u x j + δ x j • q₀.1.1.1 - u x j' + -(δ x j • q₀.1.1.1) = u x j - u x j' by abel,
          norm_neg, norm_smul, Real.norm_of_nonneg (hCol.hδ0 x j).le,
          mem_sphere_zero_iff_norm.mp q₀.2, mul_one] at htri
        have hδj := hCol.hδ0 x j; have hδj' := hCol.hδ0 x j'
        have hεj := hCol.hε0 x j; have hεj' := hCol.hε0 x j'
        change δ x j' ≤ ‖u x j + δ x j • q₀.1.1.1 - u x j'‖; nlinarith
    exact fun hU => Set.disjoint_left.mp (hP1.hBase_clear_Zout x) hγ1_BP (hUin_Z hU)
  -- Connectedness of `γ '' Icc 1 (3/2)` forces intersection with `frontier U_in ⊆ Wall_lat ∪ Top_lid`.
  have hConn : IsPreconnected (γ '' Icc (1 : ℝ) (3 / 2)) :=
    (isPreconnected_Icc (a := (1 : ℝ)) (b := 3 / 2)).image _ hγ_cont
  have hMeetFr : (γ '' Icc (1 : ℝ) (3 / 2) ∩ frontier U_in).Nonempty := by
    by_contra hEmp
    rw [not_nonempty_iff_eq_empty] at hEmp
    have hSub : γ '' Icc (1 : ℝ) (3 / 2) ⊆ U_in ∪ (closure U_in)ᶜ := by
      intro y hy
      by_cases hcl : y ∈ closure U_in
      · by_cases hu : y ∈ U_in
        · exact Or.inl hu
        · exfalso
          have hfr : y ∈ frontier U_in := ⟨hcl, by rwa [hUin_open.interior_eq]⟩
          exact (Set.eq_empty_iff_forall_notMem.mp hEmp y) ⟨hy, hfr⟩
      · exact Or.inr hcl
    have hDisj : Disjoint U_in (closure U_in)ᶜ :=
      disjoint_compl_right_iff_subset.mpr subset_closure
    have hInt : (γ '' Icc (1 : ℝ) (3 / 2) ∩ (U_in ∩ (closure U_in)ᶜ)).Nonempty :=
      hConn U_in (closure U_in)ᶜ hUin_open isClosed_closure.isOpen_compl hSub
        ⟨γ (3 / 2), ⟨3 / 2, ⟨by norm_num, le_rfl⟩, rfl⟩, hγ32⟩
        ⟨γ 1, ⟨1, ⟨le_rfl, by norm_num⟩, rfl⟩, fun hcl => by
          have hfr : γ 1 ∈ frontier U_in := ⟨hcl, by rwa [hUin_open.interior_eq]⟩
          exact (Set.eq_empty_iff_forall_notMem.mp hEmp (γ 1)) ⟨⟨1, ⟨le_rfl, by norm_num⟩, rfl⟩, hfr⟩⟩
    rcases hInt with ⟨y, _, hyU, hyC⟩
    exact Set.disjoint_left.mp hDisj hyU hyC
  rcases hMeetFr with ⟨y, ⟨t, ht, rfl⟩, hyFr⟩
  have hyt_ann : γ t ∈ (A_in₀ i₀).F '' Ann := ⟨_, hγ_ann t ht, rfl⟩
  rcases hFr_sub hyFr with hyW | hyT
  · exfalso
    have hne : j₀ ≠ i₀ := fun h => Bool.noConfusion (congrArg Prod.fst h)
    have hyK : γ t ∈ K_out_slot' j₀ := by simp [K_out_slot', hyW]
    exact Set.disjoint_left.mp (hP2.hIn₀_disj_otherKslot i₀ j₀ hne) hyt_ann hyK
  · exact ⟨γ t, hyt_ann, hyT⟩

/-- **Corollary (`sub24_09_refute_step2_retainedBaseShell_routing`)**:
Formally refutes `SwFinal99BStep2RawInPack` for EVERY retained-base-shell incoming-tube
construction (`Disjoint ((A_in₀ (true, p)).F '' Ann) Top_lid`, including `SwP1Wire_03B`/`03C`)
against `K_out_slot' := Function.update K_out_slot (false, p) (K_out_slot (false, p) ∪ Wall_lat)`. -/
theorem sub24_09_refute_step2_retainedBaseShell_routing
    {r_res ρ_user cut_extra α_cut r_pole R_col r_unell δ_W δ_far c_z L_φ L_αv : Qv.Q.S.κ → ℝ}
    {b_q b_w_base : Qv.Q.S.κ → Bool} {x₀ : Qv.Q.S.κ → ClosedD2} {δ₀ ρ_graph : Qv.Q.S.κ → ℝ}
    {a_k : Qv.Q.S.κ → Euc 2 → Euc 2} {φ_cut : Qv.Q.S.κ → ℝ → Euc 2 → Euc 2}
    (hQv : SwFinal99BQvGraphClamp (hLift := hLift) r_res ρ_user cut_extra α_cut r_pole R_col r_unell
      δ_W δ_far c_z L_φ L_αv b_q b_w_base x₀ δ₀ ρ_graph a_k φ_cut)
    {probe : Sub24ForeignBaseProbe Qv hLift} {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_res : Set M}
    {b_clif : Qv.Q.S.κ → ℝ}
    (hGood : SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif)
    {r_u ε_post : Qv.Q.S.κ → ℝ} {Φ_l : Qv.Q.S.κ → SmoothEucDiffeo 4}
    {d_thin r_exp ρ_cap : Bool × S2BPuncIdx Sel → ℝ}
    {K_out_slot K_out_env : Bool × S2BPuncIdx Sel → Set M} {Z_out_env : Set M}
    (hEnv : SwFinal99BStep0Env R CA_ext CB_ext r_res r_unell δ_far b_clif x₀ δ₀ ρ_graph a_k φ_cut
      r_u ε_post Φ_l d_thin r_exp ρ_cap K_out_slot K_out_env Z_out_env)
    {C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {R_src : SwFinalGroupFPosIdx Sel → ℝ} {u : ∀ x, Fin (gF Sel x) → Euc 2}
    {δ ε_p : ∀ x, Fin (gF Sel x) → ℝ} {t_p lam c_tot scale dv_fac : S2BPuncIdx Sel → ℝ}
    {σ_n : S2BPuncIdx Sel → Bool} {Φ_sub : S2BPuncIdx Sel → Euc4 → M}
    {A_bend : Bool × S2BPuncIdx Sel → RegA M}
    (hP1 : SwFinal99BStep1InstAPack R CA_ext CB_ext Z_out_env C R_src u δ ε_p
      t_p lam c_tot scale dv_fac σ_n Φ_sub A_bend)
    (p : S2BPuncIdx Sel)
    (hWall_disj : ∀ k : Bool × S2BPuncIdx Sel, k ≠ (false, p) →
      Disjoint ((Qv.Q.S.whitney (pB Sel p)).extMap ''
        {z : Euc4 | ‖(e2p z).1 - (x₀ (pB Sel p)).1‖ = (3 / 4 : ℝ) * δ_far (pB Sel p) ∧
          ‖(e2p z).2‖ ≤ (1 + ε_post (pB Sel p)) * (S1.ρ (pB Sel p)).1}) (K_out_slot k)) :
    ¬ ∃ (flipW_eff b_pole b_u : Bool × S2BPuncIdx Sel → Bool)
        (ρ_0 R_0 r_u_ceil δ_ceil : Bool × S2BPuncIdx Sel → ℝ)
        (A_in₀ : Bool × S2BPuncIdx Sel → RegA M),
        SwFinal99BStep2RawInPack R CA_ext CB_ext x₀ δ₀ ε_post Φ_l ρ_cap
          (Function.update K_out_slot (false, p)
            (K_out_slot (false, p) ∪ (Qv.Q.S.whitney (pB Sel p)).extMap ''
              {z : Euc4 | ‖(e2p z).1 - (x₀ (pB Sel p)).1‖ = (3 / 4 : ℝ) * δ_far (pB Sel p) ∧
                ‖(e2p z).2‖ ≤ (1 + ε_post (pB Sel p)) * (S1.ρ (pB Sel p)).1}))
          C u δ flipW_eff b_pole b_u ρ_0 R_0 r_u_ceil δ_ceil A_in₀ ∧
        Disjoint ((A_in₀ (true, p)).F '' Ann) ((Qv.Q.S.whitney (pB Sel p)).extMap ''
          {z : Euc4 | ‖(e2p z).1 - (x₀ (pB Sel p)).1‖ ≤ (3 / 4 : ℝ) * δ_far (pB Sel p) ∧
            ‖(e2p z).2‖ = (1 + ε_post (pB Sel p)) * (S1.ρ (pB Sel p)).1}) := by
  rintro ⟨flipW_eff, b_pole, b_u, ρ_0, R_0, r_u_ceil, δ_ceil, A_in₀, hP2, hDisjTop⟩
  obtain ⟨y, hyA, hyT⟩ :=
    (sub24_09_step2_forced_to_hit_topLid_of_wallLat hQv hGood hEnv hP1 p hWall_disj).2 hP2
  exact Set.disjoint_left.mp hDisjTop hyA hyT

end KOutSlotAttack

#print axioms Poincare4DModern.Core.sub24_09_step0Env_adversarial_Kslot_bloat
#print axioms Poincare4DModern.Core.sub24_09_step0Env_adversarial_Kslot_point_bloat
#print axioms Poincare4DModern.Core.sub24_09_step2_forced_to_hit_topLid_of_wallLat
#print axioms Poincare4DModern.Core.sub24_09_refute_step2_retainedBaseShell_routing

end Poincare4DModern.Core
