import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Skeleton4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_RouteB4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #51 — Phase-B Adversarial Attack & Machine-Checked Verification on `OAI_SwarmP1BDirect_Skeleton4D`

Machine-checked (0-`sorry`, 0-warning, rooted-gated) formal theorems backing the adversarial
audit of `P1BDirectStep1`..`P1BDirectStep4` and `swarm_p1bDirect_prepared_of_skeleton`:

1. **Attack 1 (`attack1_p1bDirectStep4_proved : P1BDirectStep4`)**:
   Unconditionally proves `P1BDirectStep4` in full, establishing that `P1BDirectFiveLevelLocalPrep`
   omits ZERO required fields (`D_diffeo`, `D_germ`, `model_open`, `model_disk` are all supplied
   inside `SwarmLevel4OutletDisk`), generalizing `exists_swarm_level4_graft_chart` to any nonempty
   stage pattern `m :: rest`, and eliminating `P1BDirectStep4` as an open builder residual.
2. **Attack 2 (`attack2_exists_genusZero_admissible_tower`)**:
   Exhibits an explicit genus-0 admissible OAI `Tower` with `HasLevels (m :: rest)` and
   `IsEmpty T.Terminal` for every nonempty pattern (including `p1bFiveLevelPattern`,
   `p1bSixLevelPattern`, `Tower.cappingPattern`), proving Step 3 builders cannot assume positive
   genus on arbitrary `C1.T5 k`.
3. **Attack 3 & 4 (Exact `chainControlRadius` / `gropeHeightRaisingRadius` Collapse & Budgets)**:
   - Proves exact Lipschitz collapse `p1bEps1 ε x = p1bEpsT ε x / 12`, `(1 / 144)`-Lipschitz
     regularity of `p1bEps1 ε`, and the exact `k ≤ 99`-hop budget (`attack3_p1bEps1_chain_budget`),
     covering both Rescue A (`64` hops) and Repair Option II (`21` hops) for arbitrary non-constant
     `ControlRadius` `ε`.
   - Proves `p1bEpsInt (const 1) x = 1 / 144` and `p1bEps1 (const 1) x = 1 / 20736` (exact ratio
     `144`), proving naive FQ Prop. 3.6.1 (`> 1000×` blowup) cannot satisfy `Ω_small`.
   - Proves `attack3_sevenLevel_reduces_to_fourLevel` for Repair Option I (7-level tower with
     5 surface stages).
   - Proves exact collapse `gropeHeightRaisingRadius δ_out x = chainControlRadius δ_out 16 _ x / 20^8`
     and Step 2's `3`-hop `< p1bEtaFill ε` budget inside `p1bEps1 ε`.
4. **Attack 5 & 6 (Type-Level Integrity Checks on `H4` and `C1`)**:
   - `attack5_h4_cap_dp_open`: proves `dp_open` is automatic for every leaf cap of `H4.G4 k`.
   - `attack6_t5_baseCarrier_pairwise_disjoint`: proves `(C1.T5 k).baseCarrier` is automatically
     pairwise disjoint across `k ≠ l` for any `C1 : P1BDirectOneStoreyCappedTower D H4`.
   - `attack3_prepared_of_steps123` / `attack3_hP1B_v3_of_steps123`: reduces frozen
     `P1BPreparedGeometricTowerAssemblyV3` and `hP1B_v3` to `P1BDirectStep1..3` alone.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Attack 1: Unconditional Proof of `P1BDirectStep4` -/

section Attack1Step4

set_option maxHeartbeats 3000000 in
/-- Pattern-polymorphic version of `exists_swarm_level4_graft_chart` for any nonempty tower
pattern `m :: rest`, grafting resolved `.partiallyCapped` outlet stages onto every terminal. -/
theorem attack1_graft_chart_any_nonempty_pattern
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {m : StageType} {rest : List StageType}
    (T_base : Tower) (ha : T_base.Admissible)
    (hl : T_base.HasLevels (m :: rest))
    {W₀ : Set complexTwoSpace} (hW₀ : IsOpen W₀)
    (ψ : complexTwoSpace → M)
    (hψcd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ ψ W₀)
    (hψbij : ∀ z ∈ W₀, Function.Bijective (fderiv ℝ (chartAt Euc4 (ψ z) ∘ ψ) z))
    (hψinj : InjOn ψ W₀)
    (L : Set complexTwoSpace) (hLc : IsCompact L)
    (hBase : T_base.support ∪ L ⊆ W₀)
    (Ω : Set M) (hψΩ : ψ '' W₀ ⊆ Ω)
    (D_o : T_base.Terminal → ambientSelfMap)
    (U_mod : T_base.Terminal → Set complexTwoSpace)
    (V_t : T_base.Terminal → Set M)
    (hU_mod_open : ∀ t, IsOpen (U_mod t))
    (hU_mod_disj_base : ∀ t, Disjoint (U_mod t) (T_base.support ∪ L))
    (hU_mod_pw : Pairwise fun t₁ t₂ => Disjoint (U_mod t₁) (U_mod t₂))
    (hV_open : ∀ t, IsOpen (V_t t))
    (hV_disj_base : ∀ t, Disjoint (V_t t) (ψ '' (T_base.support ∪ L)))
    (hV_pw : Pairwise fun t₁ t₂ => Disjoint (V_t t₁) (V_t t₂))
    (δ ε : T_base.Terminal → ℝ)
    (C : ∀ t, SwarmLevel4StageChart (T_base.terminalBoundary t) ψ (D_o t)
      (U_mod t) Ω (V_t t) (δ t) (ε t)) :
    ∃ (T_ext : Tower) (W : Set complexTwoSpace) (Φ : complexTwoSpace → M)
      (φ : (Φ '' W) ≃ₜ W),
      T_ext.Admissible ∧ T_ext.HasLevels ((m :: rest) ++ [.partiallyCapped]) ∧
      T_ext.attachingBoundary = T_base.attachingBoundary ∧
      T_ext.support = T_base.support ∪ ⋃ t, (C t).stage.interiorSupport ∧
      T_ext.interiorSupport = T_base.interiorSupport ∪ ⋃ t, (C t).stage.interiorSupport ∧
      IsOpen W ∧ IsOpen (Φ '' W) ∧ T_ext.support ∪ L ⊆ W ∧ Φ '' W ⊆ Ω ∧
      (∀ z : W, Φ z.1 = (φ.symm z).1) ∧
      ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W ∧
      EqOn Φ ψ (T_base.support ∪ L) ∧
      (∀ x ∈ T_base.support ∪ L, Φ =ᶠ[𝓝 x] ψ) ∧
      (∀ t, EqOn Φ (C t).Φ (C t).stage.support) := by
  classical
  let T := T_base.Terminal
  let K_base := T_base.support ∪ L
  let stage (t : T) := (C t).stage
  let W_t (t : T) := (C t).W
  let Φ_t (t : T) := (C t).Φ
  have hW_t_open (t : T) := (C t).open_W
  have hst_sub_W (t : T) := (C t).support_subset
  have hst_int_U (t : T) := (C t).interior_model
  have hΦ_t_cd (t : T) := (C t).smooth
  have hΦ_t_inj (t : T) := (C t).injective
  have hΦ_t_bij (t : T) := (C t).regular
  have hΦ_t_Ω (t : T) := (C t).room
  have hΦ_t_int (t : T) := (C t).interior_room
  have hΦ_t_col (t : T) := (C t).manifold_germ
  have hst_germ (t : T) := (C t).model_germ
  have hK_base_sub_W : K_base ⊆ W₀ := hBase
  let child : T → Tower := fun t =>
    Tower.attach (stage t) (fun o => Tower.terminal ((stage t).outletCircle o))
  have hchild_supp (t : T) : (child t).support = (stage t).support := by
    rw [Tower.support, union_eq_left]
    exact iUnion_subset fun o => ((stage t).tips o).trans (stage t).nostrict
  have hchild_int (t : T) : (child t).interiorSupport = (stage t).interiorSupport := by
    rw [Tower.interiorSupport, hchild_supp t, (stage t).interiorSupport_eq]; rfl
  have hchild_adm (t : T) : (child t).Admissible :=
    Tower.Admissible.make (fun _ => Tower.admissible_leaf)
      (fun _ => SameBoundaryGerm.refl)
      (fun _ => by simp [Tower.interiorSupport, Tower.support])
      (fun _ _ _ => by simp [Tower.interiorSupport, Tower.support])
  have hchild_levels (t : T) : (child t).HasLevels [.partiallyCapped] :=
    ⟨[], rfl, fun _ => rfl⟩
  have hdisjExt : T_base.DisjointExtensions child := by
    refine ⟨ha, hchild_adm, fun t => hst_germ t, ?_, ?_⟩
    · intro t
      rw [hchild_int t]
      exact (hU_mod_disj_base t).mono (hst_int_U t) subset_union_left
    · intro t₁ t₂ hne
      rw [hchild_int t₁, hchild_int t₂]
      exact (hU_mod_pw hne).mono (hst_int_U t₁) (hst_int_U t₂)
  let tower_ext : Tower := T_base.extend child
  have h_adm_ext : tower_ext.Admissible := hdisjExt.admissible_graft
  have h_levels_ext : tower_ext.HasLevels ((m :: rest) ++ [.partiallyCapped]) :=
    Tower.depth_graft hl hchild_levels
  have hex_patch (t : T) :
      ∃ (O_t W_ti : Set complexTwoSpace),
        IsOpen O_t ∧ IsOpen W_ti ∧
        (T_base.terminalBoundary t).support ⊆ O_t ∧
        O_t ⊆ W₀ ∩ W_t t ∧
        EqOn (Φ_t t) ψ O_t ∧
        (stage t).support \ O_t ⊆ W_ti ∧
        W_ti ⊆ W_t t ∧
        closure W_ti ⊆ U_mod t ∧
        Φ_t t '' W_ti ⊆ V_t t := by
    have hEq_nhd : {x | x ∈ W₀ ∧ x ∈ W_t t ∧ Φ_t t x = ψ x} ∈
        𝓝ˢ (T_base.terminalBoundary t).support :=
      Filter.inter_mem
        (hW₀.mem_nhdsSet.mpr ((T_base.outlet_subset t).trans (subset_union_left.trans hBase)))
        (Filter.inter_mem
          ((hW_t_open t).mem_nhdsSet.mpr
            (((hst_germ t).framedCircle_image_eq.symm ▸ (stage t).inlet_subset).trans (hst_sub_W t)))
          (hΦ_t_col t))
    obtain ⟨O_t, hO_open, hg_sub_O, hO_prop⟩ := _root_.mem_nhdsSet_iff_exists.mp hEq_nhd
    have hK_int_comp : IsCompact ((stage t).support \ O_t) :=
      (hchild_supp t ▸ (child t).compact_support).diff hO_open
    have hK_int_sub_int : (stage t).support \ O_t ⊆ (stage t).interiorSupport := by
      rintro x ⟨hx_s, hx_nO⟩
      rw [(stage t).interiorSupport_eq]
      refine ⟨hx_s, fun hx_b => hx_nO (hg_sub_O ?_)⟩
      rwa [(hst_germ t).framedCircle_image_eq] at hx_b
    let U_ti : Set complexTwoSpace := (W_t t ∩ U_mod t) ∩ (W_t t ∩ (Φ_t t ⁻¹' V_t t))
    have hU_ti_open : IsOpen U_ti :=
      ((hW_t_open t).inter (hU_mod_open t)).inter
        ((hΦ_t_cd t).continuousOn.isOpen_inter_preimage (hW_t_open t) (hV_open t))
    have hK_int_sub_Uti : (stage t).support \ O_t ⊆ U_ti := by
      intro x hx
      have hx_int := hK_int_sub_int hx
      exact ⟨⟨hst_sub_W t hx.1, hst_int_U t hx_int⟩,
        ⟨hst_sub_W t hx.1, hΦ_t_int t (mem_image_of_mem _ hx_int)⟩⟩
    obtain ⟨W_ti, hW_ti_open, hK_sub_Wti, hcl_Wti⟩ :=
      exists_open_closure_subset_of_compact_A8 hK_int_comp hU_ti_open hK_int_sub_Uti
    refine ⟨O_t, W_ti, hO_open, hW_ti_open, hg_sub_O,
      fun x hx => ⟨(hO_prop hx).1, (hO_prop hx).2.1⟩,
      fun x hx => (hO_prop hx).2.2,
      hK_sub_Wti,
      fun x hx => (hcl_Wti (subset_closure hx)).1.1,
      hcl_Wti.trans (fun _ h => h.1.2),
      image_subset_iff.mpr (fun x hx => (hcl_Wti (subset_closure hx)).2.2)⟩
  choose O_t W_ti hO_open hWti_open hg_sub_O hO_sub hO_eq hKint_sub hWti_sub_Wt hcl_Wti hWti_img
    using hex_patch
  let W_body_s : Set complexTwoSpace := W₀ \ ⋃ t : T, closure (W_ti t)
  have hW_body_s_open : IsOpen W_body_s :=
    hW₀.sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  have hK_base_sub_Wbs : K_base ⊆ W_body_s := by
    intro x hx
    refine ⟨hK_base_sub_W hx, fun hmem => ?_⟩
    obtain ⟨t, ht⟩ := mem_iUnion.mp hmem
    exact disjoint_left.mp (hU_mod_disj_base t) (hcl_Wti t ht) hx
  let O_t' : T → Set complexTwoSpace := fun t =>
    O_t t \ ⋃ t' : {t' : T // t' ≠ t}, closure (W_ti t'.1)
  have hO'_open : ∀ t, IsOpen (O_t' t) := fun t =>
    (hO_open t).sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  let W_t_s : T → Set complexTwoSpace := fun t => O_t' t ∪ W_ti t
  have hWt_s_open : ∀ t, IsOpen (W_t_s t) := fun t => (hO'_open t).union (hWti_open t)
  have hWt_s_sub_Wt : ∀ t, W_t_s t ⊆ W_t t := fun t =>
    union_subset (sdiff_subset.trans ((hO_sub t).trans inter_subset_right)) (hWti_sub_Wt t)
  have hst_sub_Wts : ∀ t, (stage t).support ⊆ W_t_s t := by
    intro t x hx
    by_cases hxO : x ∈ O_t t
    · refine Or.inl ⟨hxO, fun hmem => ?_⟩
      obtain ⟨⟨t', hne⟩, ht'⟩ := mem_iUnion.mp hmem
      have hxU' : x ∈ U_mod t' := hcl_Wti t' ht'
      by_cases hxb : x ∈ (stage t).surface.attachingBoundary.support
      · rw [(hst_germ t).framedCircle_image_eq] at hxb
        exact disjoint_left.mp (hU_mod_disj_base t') hxU' (Or.inl (T_base.outlet_subset t hxb))
      · exact disjoint_left.mp (hU_mod_pw hne) hxU'
          (hst_int_U t ((stage t).interiorSupport_eq.symm ▸ ⟨hx, hxb⟩))
    · exact Or.inr (hKint_sub t ⟨hx, hxO⟩)
  have h_agree_body (t : T) {x : complexTwoSpace} (hxt : x ∈ W_t_s t) (hxb : x ∈ W_body_s) :
      Φ_t t x = ψ x := by
    rcases hxt with hxO | hxti
    · exact hO_eq t hxO.1
    · exfalso; exact hxb.2 (mem_iUnion.mpr ⟨t, subset_closure hxti⟩)
  have h_agree_pair (t₁ t₂ : T) {x : complexTwoSpace} (hx₁ : x ∈ W_t_s t₁) (hx₂ : x ∈ W_t_s t₂) :
      Φ_t t₁ x = Φ_t t₂ x := by
    by_cases heq : t₁ = t₂
    · subst heq; rfl
    · have hn₁ : x ∉ W_ti t₁ := by
        intro h1
        rcases hx₂ with hxO₂ | hxti₂
        · exact hxO₂.2 (mem_iUnion.mpr ⟨⟨t₁, heq⟩, subset_closure h1⟩)
        · exact disjoint_left.mp (hU_mod_pw heq) (hcl_Wti t₁ (subset_closure h1))
            (hcl_Wti t₂ (subset_closure hxti₂))
      have hn₂ : x ∉ W_ti t₂ := by
        intro h2
        rcases hx₁ with hxO₁ | hxti₁
        · exact hxO₁.2 (mem_iUnion.mpr ⟨⟨t₂, Ne.symm heq⟩, subset_closure h2⟩)
        · exact disjoint_left.mp (hU_mod_pw heq) (hcl_Wti t₁ (subset_closure hxti₁))
            (hcl_Wti t₂ (subset_closure h2))
      rw [hO_eq t₁ (hx₁.resolve_right hn₁).1, hO_eq t₂ (hx₂.resolve_right hn₂).1]
  let W_glued : Set complexTwoSpace := W_body_s ∪ ⋃ t : T, W_t_s t
  have hW_glued_open : IsOpen W_glued := hW_body_s_open.union (isOpen_iUnion hWt_s_open)
  let Φ_glued : complexTwoSpace → M := fun x =>
    if h : ∃ t : T, x ∈ W_t_s t then Φ_t (Classical.choose h) x else ψ x
  have hΦ_glued_eq_t (t : T) : EqOn Φ_glued (Φ_t t) (W_t_s t) := by
    intro x hx
    have hex : ∃ t' : T, x ∈ W_t_s t' := ⟨t, hx⟩
    dsimp only [Φ_glued]
    rw [dite_eq_left hex]
    exact h_agree_pair (Classical.choose hex) t (Classical.choose_spec hex) hx
  have hΦ_glued_eq_body : EqOn Φ_glued ψ W_body_s := by
    intro x hx
    dsimp only [Φ_glued]
    split_ifs with hex
    · exact h_agree_body (Classical.choose hex) (Classical.choose_spec hex) hx
    · rfl
  have hΦ_glued_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_glued W_glued := by
    intro x hx
    rcases hx with hxb | hxt
    · exact ((hψcd.contMDiffAt (hW₀.mem_nhds hxb.1)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hW_body_s_open.mem_nhds hxb) fun _ hy =>
          hΦ_glued_eq_body hy)).contMDiffWithinAt
    · obtain ⟨t, hxt⟩ := mem_iUnion.mp hxt
      exact (((hΦ_t_cd t).contMDiffAt ((hW_t_open t).mem_nhds (hWt_s_sub_Wt t hxt))).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((hWt_s_open t).mem_nhds hxt) fun _ hy =>
          hΦ_glued_eq_t t hy)).contMDiffWithinAt
  have hΦ_glued_bij : ∀ z ∈ W_glued, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_glued z) ∘ Φ_glued) z) := by
    intro z hz
    rcases hz with hzb | hzt
    · have hev : Φ_glued =ᶠ[𝓝 z] ψ :=
        Filter.eventually_of_mem (hW_body_s_open.mem_nhds hzb) fun _ hy => hΦ_glued_eq_body hy
      rw [hev.eq_of_nhds, (hev.fun_comp (chartAt Euc4 (ψ z))).fderiv_eq]
      exact hψbij z hzb.1
    · obtain ⟨t, hzt⟩ := mem_iUnion.mp hzt
      have hev : Φ_glued =ᶠ[𝓝 z] Φ_t t :=
        Filter.eventually_of_mem ((hWt_s_open t).mem_nhds hzt) fun _ hy => hΦ_glued_eq_t t hy
      rw [hev.eq_of_nhds, (hev.fun_comp (chartAt Euc4 (Φ_t t z))).fderiv_eq]
      exact hΦ_t_bij t z (hWt_s_sub_Wt t hzt)
  have hΦ_glued_Ω : Φ_glued '' W_glued ⊆ Ω := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with hxb | hxt
    · rw [hΦ_glued_eq_body hxb]; exact hψΩ (mem_image_of_mem _ hxb.1)
    · obtain ⟨t, hxt⟩ := mem_iUnion.mp hxt
      rw [hΦ_glued_eq_t t hxt]; exact hΦ_t_Ω t (mem_image_of_mem _ (hWt_s_sub_Wt t hxt))
  let K_tot : Set complexTwoSpace := tower_ext.support ∪ L
  have hK_tot_eq : K_tot = K_base ∪ ⋃ t : T, (stage t).interiorSupport := by
    dsimp only [K_tot, K_base, tower_ext]
    rw [hdisjExt.compatible.W_extend]
    simp_rw [hchild_int]
    exact union_right_comm _ _ _
  have hK_tot_comp : IsCompact K_tot := tower_ext.compact_support.union hLc
  have hK_tot_sub : K_tot ⊆ W_glued := by
    rw [hK_tot_eq]
    refine union_subset (hK_base_sub_Wbs.trans subset_union_left) (iUnion_subset fun t => ?_)
    exact (((stage t).nostrict).trans (hst_sub_Wts t)).trans
      ((subset_iUnion W_t_s t).trans subset_union_right)
  have hK_tot_inj : InjOn Φ_glued K_tot := by
    intro x hx y hy hEq
    rw [hK_tot_eq] at hx hy
    have hbase_mem (z : complexTwoSpace) (hz : z ∈ K_base) : Φ_glued z ∈ (ψ '' (T_base.support ∪ L)) := by
      rw [hΦ_glued_eq_body (hK_base_sub_Wbs hz)]; exact mem_image_of_mem _ hz
    have hcap_mem (t : T) (z : complexTwoSpace) (hz : z ∈ (stage t).interiorSupport) :
        Φ_glued z ∈ V_t t := by
      rw [hΦ_glued_eq_t t (hst_sub_Wts t ((stage t).nostrict hz))]
      exact hΦ_t_int t (mem_image_of_mem _ hz)
    rcases hx with hxb | hxc <;> rcases hy with hyb | hyc
    · rw [hΦ_glued_eq_body (hK_base_sub_Wbs hxb), hΦ_glued_eq_body (hK_base_sub_Wbs hyb)] at hEq
      exact hψinj (hK_base_sub_W hxb) (hK_base_sub_W hyb) hEq
    · obtain ⟨t, hyt⟩ := mem_iUnion.mp hyc
      exact (disjoint_left.mp (hV_disj_base t) (hcap_mem t y hyt) (hEq ▸ hbase_mem x hxb)).elim
    · obtain ⟨t, hxt⟩ := mem_iUnion.mp hxc
      exact (disjoint_left.mp (hV_disj_base t) (hcap_mem t x hxt) (hEq.symm ▸ hbase_mem y hyb)).elim
    · obtain ⟨t₁, hxt₁⟩ := mem_iUnion.mp hxc
      obtain ⟨t₂, hyt₂⟩ := mem_iUnion.mp hyc
      by_cases hteq : t₁ = t₂
      · subst hteq
        rw [hΦ_glued_eq_t t₁ (hst_sub_Wts t₁ ((stage t₁).nostrict hxt₁)),
            hΦ_glued_eq_t t₁ (hst_sub_Wts t₁ ((stage t₁).nostrict hyt₂))] at hEq
        exact hΦ_t_inj t₁ (hst_sub_W t₁ ((stage t₁).nostrict hxt₁))
          (hst_sub_W t₁ ((stage t₁).nostrict hyt₂)) hEq
      · exact (disjoint_left.mp (hV_pw hteq) (hcap_mem t₁ x hxt₁) (hEq ▸ hcap_mem t₂ y hyt₂)).elim
  let U_euc : Set Euc4 := complexTwoToEuc4CLE_A8.symm ⁻¹' W_glued
  let K_euc : Set Euc4 := complexTwoToEuc4CLE_A8.symm ⁻¹' K_tot
  let F_euc : Euc4 → M := Φ_glued ∘ complexTwoToEuc4CLE_A8.symm
  have hU_euc_open : IsOpen U_euc := hW_glued_open.preimage complexTwoToEuc4CLE_A8.symm.continuous
  have hK_euc_comp : IsCompact K_euc := by
    have heq : K_euc = complexTwoToEuc4CLE_A8 '' K_tot := by
      ext z; constructor
      · intro hz; exact ⟨complexTwoToEuc4CLE_A8.symm z, hz, ContinuousLinearEquiv.apply_symm_apply _ _⟩
      · rintro ⟨x, hx, rfl⟩
        change complexTwoToEuc4CLE_A8.symm (complexTwoToEuc4CLE_A8 x) ∈ K_tot
        rwa [ContinuousLinearEquiv.symm_apply_apply]
    rw [heq]; exact hK_tot_comp.image complexTwoToEuc4CLE_A8.continuous
  have hF_euc_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_euc U_euc :=
    hΦ_glued_cd.comp complexTwoToEuc4CLE_A8.symm.contDiff.contMDiff.contMDiffOn (fun _ hx => hx)
  have hF_euc_bij : ∀ z ∈ U_euc, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_euc z) ∘ F_euc) z) := by
    intro z hz
    have hcd : ContMDiffAt (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (Φ_glued (complexTwoToEuc4CLE_A8.symm z)) ∘ Φ_glued) (complexTwoToEuc4CLE_A8.symm z) :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Φ_glued (complexTwoToEuc4CLE_A8.symm z))).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        (hΦ_glued_cd.contMDiffAt (hW_glued_open.mem_nhds hz))
    have hdiff := (contMDiffAt_iff_contDiffAt.mp hcd).differentiableAt (by simp)
    have hcomp := (hdiff.hasFDerivAt.comp z complexTwoToEuc4CLE_A8.symm.hasFDerivAt).fderiv
    have hfn : chartAt Euc4 (F_euc z) ∘ F_euc =
        (chartAt Euc4 (Φ_glued (complexTwoToEuc4CLE_A8.symm z)) ∘ Φ_glued) ∘ ⇑complexTwoToEuc4CLE_A8.symm := rfl
    rw [hfn, hcomp]
    exact (hΦ_glued_bij _ hz).comp complexTwoToEuc4CLE_A8.symm.bijective
  have hF_euc_inj : InjOn F_euc K_euc := fun _ hx _ hy hEq =>
    complexTwoToEuc4CLE_A8.symm.injective (hK_tot_inj hx hy hEq)
  obtain ⟨W_euc, inv_euc, hW_euc_open, hK_sub_Weuc, hWeuc_sub_U, _, hFW_open, hinv_cd, hinv_left, hinv_right⟩ :=
    exists_open_diffeo_of_compact_injOn hU_euc_open hK_euc_comp (preimage_mono hK_tot_sub)
      hF_euc_cd hF_euc_bij hF_euc_inj
  let W_raw : Set complexTwoSpace := complexTwoToEuc4CLE_A8 ⁻¹' W_euc
  have hW_raw_open : IsOpen W_raw := hW_euc_open.preimage complexTwoToEuc4CLE_A8.continuous
  have hW_raw_sub : W_raw ⊆ W_glued := fun _ hx => by simpa [U_euc] using hWeuc_sub_U hx
  have hK_tot_sub_Wraw : K_tot ⊆ W_raw := fun _ hx => hK_sub_Weuc (by simpa [K_euc] using hx)
  let Φ_inv_3 : M → complexTwoSpace := complexTwoToEuc4CLE_A8.symm ∘ inv_euc
  have hΦ_inv_left : ∀ z ∈ W_raw, Φ_inv_3 (Φ_glued z) = z := by
    intro z hz
    dsimp only [Φ_inv_3, Function.comp_apply]
    have h1 : inv_euc (F_euc (complexTwoToEuc4CLE_A8 z)) = complexTwoToEuc4CLE_A8 z := hinv_left _ hz
    simp only [F_euc, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] at h1
    rw [h1, ContinuousLinearEquiv.symm_apply_apply]
  have hΦ_inv_right : ∀ y ∈ Φ_glued '' W_raw, Φ_glued (Φ_inv_3 y) = y := by
    rintro _ ⟨z, hz, rfl⟩; rw [hΦ_inv_left z hz]
  let V_3 : Set M := Φ_glued '' W_raw
  have hV_raw_eq : Φ_glued '' W_raw = F_euc '' W_euc := by
    ext m; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨complexTwoToEuc4CLE_A8 x, hx, by simp [F_euc]⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨complexTwoToEuc4CLE_A8.symm z, by simpa [W_raw] using hz, rfl⟩
  have hinv_cd_raw : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, complexTwoSpace)) ∞ Φ_inv_3 (Φ_glued '' W_raw) := by
    rw [hV_raw_eq]
    exact complexTwoToEuc4CLE_A8.symm.contDiff.contMDiff.comp_contMDiffOn hinv_cd
  have hV_3_open : IsOpen V_3 := by
    have heq : V_3 = (Φ_glued '' W_raw) ∩ Φ_inv_3 ⁻¹' W_raw := by
      ext m; constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨mem_image_of_mem _ hx, by rw [mem_preimage, hΦ_inv_left x hx]; exact hx⟩
      · rintro ⟨hm, hpre⟩
        exact ⟨Φ_inv_3 m, hpre, hΦ_inv_right m hm⟩
    rw [heq]
    exact hinv_cd_raw.continuousOn.isOpen_inter_preimage (hV_raw_eq ▸ hFW_open) hW_raw_open
  let chart_3 : V_3 ≃ₜ W_raw :=
    { toFun := fun y => ⟨Φ_inv_3 y.1, by
        rcases y.2 with ⟨x, hx, hEq⟩
        rw [← hEq, hΦ_inv_left x hx]; exact hx⟩
      invFun := fun z => ⟨Φ_glued z.1, mem_image_of_mem _ z.2⟩
      left_inv := fun y => Subtype.ext (hΦ_inv_right y.1 y.2)
      right_inv := fun z => Subtype.ext (hΦ_inv_left z.1 z.2)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact hinv_cd_raw.continuousOn.comp_continuous continuous_subtype_val (fun y => y.2)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact (hΦ_glued_cd.mono hW_raw_sub).continuousOn.comp_continuous continuous_subtype_val (fun z => z.2) }
  refine ⟨tower_ext, W_raw, Φ_glued, chart_3, h_adm_ext, h_levels_ext,
    ?_, ?_, ?_, hW_raw_open, hV_3_open, hK_tot_sub_Wraw,
    (image_mono hW_raw_sub).trans hΦ_glued_Ω, fun _ => rfl,
    hΦ_glued_cd.mono hW_raw_sub, ?_, ?_, ?_⟩
  · dsimp only [tower_ext]
    cases T_base with
    | terminal g => simp [Tower.HasLevels] at hl
    | attach r kid => rfl
  · rw [hdisjExt.compatible.W_extend]; simp_rw [hchild_int]; rfl
  · rw [hdisjExt.interiorSupport_extend]; simp_rw [hchild_int]; rfl
  · exact fun _ hx => hΦ_glued_eq_body (hK_base_sub_Wbs hx)
  · intro x hx
    exact Filter.eventually_of_mem (hW_body_s_open.mem_nhds (hK_base_sub_Wbs hx))
      (fun _ hy => hΦ_glued_eq_body hy)
  · exact fun t _ hx => hΦ_glued_eq_t t (hst_sub_Wts t hx)

private lemma attack1_near_clear
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {orient : SmoothOrientation4D M} {K : Set M} {b : FramedDiskBoundary M K} {oldInner Obs : Set M}
    (T5 : P1BDirectFiveLevelLocalPrep orient b oldInner Obs)
    (Φ : complexTwoSpace → M) (he : EqOn Φ T5.Φ T5.L) :
    ∀ z ∈ attachingCircle, ∀ᶠ p in 𝓝 z,
      ‖p.1‖ < 1 → Φ (T5.tower.attachingBoundary.chart p) ∉
        T5.collar.collarMap '' outerCollarClosedHalf := by
  intro z hz
  have hz' := attachingCircle_iff.mp hz
  have hrad : max (1 / 2 : ℝ) (2 * T5.t₀) < ‖z.1‖ := by
    rw [hz'.1]; exact max_lt (by norm_num) (by linarith [T5.t₀_lt])
  have hn : ‖z.2‖ < T5.R := by rw [hz'.2, norm_zero]; exact T5.R_pos
  filter_upwards [(continuous_fst.norm.continuousAt.eventually (Ioi_mem_nhds hrad)),
    (continuous_snd.norm.continuousAt.eventually (Iio_mem_nhds hn))] with p hp hpn
  intro hlt hb
  let u : Euc2 := (1 / 2 : ℝ) • oaiEuc2Iso.symm p.1
  let v : Euc2 := T5.R⁻¹ • oaiEuc2Iso.symm p.2
  have hu : ‖u‖ = ‖p.1‖ / 2 := by simp [u, norm_smul]; ring
  have hv : ‖v‖ = ‖p.2‖ / T5.R := by
    rw [show v = T5.R⁻¹ • oaiEuc2Iso.symm p.2 from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr T5.R_pos), LinearIsometryEquiv.norm_map, div_eq_inv_mul]
  let q : outerCollarAnnulus := ⟨(⟨u, mem_closedBall_zero_iff.mpr (by rw [hu]; linarith)⟩,
    ⟨v, mem_closedBall_zero_iff.mpr (by rw [hv]; exact (div_le_one T5.R_pos).mpr hpn.le)⟩), by
      change (1 / 4 : ℝ) ≤ ‖u‖
      rw [hu]; linarith [lt_of_le_of_lt (le_max_left (1 / 2 : ℝ) (2 * T5.t₀)) hp]⟩
  have hlo : T5.t₀ ≤ ‖(q.1.1 : Euc2)‖ := by
    change T5.t₀ ≤ ‖u‖; rw [hu]
    linarith [lt_of_le_of_lt (le_max_right (1 / 2 : ℝ) (2 * T5.t₀)) hp]
  have hhi : ‖(q.1.1 : Euc2)‖ < 1 / 2 := by change ‖u‖ < 1 / 2; rw [hu]; linarith
  have h1 : (2 : ℝ) • oaiEuc2Iso q.1.1.1 = p.1 := by
    change (2 : ℝ) • oaiEuc2Iso ((1 / 2 : ℝ) • oaiEuc2Iso.symm p.1) = p.1
    rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul]; norm_num
  have h2 : T5.R • oaiEuc2Iso q.1.2.1 = p.2 := by
    change T5.R • oaiEuc2Iso (T5.R⁻¹ • oaiEuc2Iso.symm p.2) = p.2
    rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ T5.R_pos.ne', one_smul]
  have h := T5.product_eq q hlo hhi.le
  dsimp only at h
  rw [h1, h2] at h
  rw [he h.1, h.2] at hb
  obtain ⟨r, hr, hrq⟩ := hb
  exact hhi.not_ge (T5.collar.isEmbedding.injective hrq ▸ hr)

/-- **Attack 1 Verdict (`P1BDirectStep4` SURVIVED — PROVED UNCONDITIONALLY!)**:
Every field needed for 6-level grafting is already present in `P1BDirectFiveLevelLocalPrep`
(with `D_diffeo`, `D_germ`, `model_open`, `model_disk` bundled inside `SwarmLevel4OutletDisk`). -/
theorem attack1_p1bDirectStep4_proved : P1BDirectStep4 := by
  classical
  intro M _ _ _ _ K Obs orient b oldInner T5 U_room hU hChart hCore
  let W₀' := T5.W₀ ∩ T5.Φ ⁻¹' U_room
  have hWo' : IsOpen W₀' := T5.smooth.continuousOn.isOpen_inter_preimage T5.openW hU
  have hBase' : T5.tower.support ∪ T5.L ⊆ W₀' := fun z hz =>
    ⟨T5.base_sub hz, hChart (mem_image_of_mem _ hz)⟩
  have hImage' : T5.Φ '' W₀' ⊆ U_room := by rintro _ ⟨_, hz, rfl⟩; exact hz.2
  choose C _ using fun t => swarm_level4_resolve_outlet (T5.F t) hU (T5.room_open t)
    (hCore t) (T5.disk_interior t) zero_lt_one zero_lt_one
  obtain ⟨T6, W, Φ, φ, ha, hl, hatt, _, hInt, hWo, hVo, hSub, hΩ, hφ, hΦ, hEq, _, hChild⟩ :=
    attack1_graft_chart_any_nonempty_pattern T5.tower T5.admissible T5.levels hWo' T5.Φ
      (T5.smooth.mono inter_subset_left) (fun z hz => T5.regular z hz.1) (T5.inj.mono inter_subset_left)
      T5.L T5.compactL hBase' U_room hImage' T5.D_o T5.U_mod T5.V_t T5.model_open T5.model_avoid
      T5.model_pair T5.room_open T5.room_avoid T5.room_pair (fun _ => 1) (fun _ => 1) C
  let B := T5.collar.collarMap '' outerCollarClosedHalf
  have hB : IsClosed B := (isCompact_outerCollarClosedHalf.image T5.collar.isEmbedding.continuous).isClosed
  have hClear : Disjoint (Φ '' T6.interiorSupport) B := by
    rw [hInt, image_union, image_iUnion, disjoint_union_left, disjoint_iUnion_left]
    refine ⟨?_, fun t => ?_⟩
    · rw [image_congr (hEq.mono (T5.tower.nostrict.trans subset_union_left))]
      exact T5.base_clear
    · rw [image_congr ((hChild t).mono (C t).stage.nostrict)]
      exact (T5.room_collar t).mono_left (C t).interior_room
  have hNear : ∀ z ∈ attachingCircle, ∀ᶠ p in 𝓝 z,
      ‖p.1‖ < 1 → Φ (T6.attachingBoundary.chart p) ∉ B := by
    rw [hatt]
    exact attack1_near_clear T5 Φ (hEq.mono subset_union_right)
  obtain ⟨U_in, hUo, hUW, hUI, hIn, hDisj⟩ := swarm_inward_neighborhood_avoiding T6 ha hWo
    (subset_union_left.trans hSub) Φ hΦ.continuousOn B hB hClear hNear
  let C6 : OAIInwardTowerChartWithLevels M p1bSixLevelPattern :=
    { V := Φ '' W, W := W, U := U_in, chart := φ, openV := hVo, openW := hWo, openU := hUo,
      U_sub := hUW, tower := T6, admissible := ha, levels := hl, inward := hIn,
      interior_sub := hUI,
      boundary_sub := fun p hp => hSub (Or.inl (T6.inlet_subset (mem_image_of_mem _ hp))) }
  have hLift (z : C6.W) : C6.lift z = Φ z.1 := (hφ z).symm
  refine ⟨C6, hΩ, ⟨{
    innerBoundary := T5.innerBoundary, collar := T5.collar, collar_sub := subset_union_right,
    clear := ?_, R := T5.R, R_pos := T5.R_pos, t₀ := T5.t₀, t₀_lt := T5.t₀_lt,
    product_eq := ?_, old_inner_far := T5.old_inner_far }⟩⟩
  · apply disjoint_left.mpr
    rintro x ⟨p, hp, rfl⟩ ⟨z, hz, he⟩
    have hb : T5.collar.collarMap p ∈ B := ⟨p, show (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ from le_of_lt hp, rfl⟩
    exact disjoint_left.mp hDisj (mem_image_of_mem Φ hz) (by rw [← hLift z, he]; exact hb)
  · intro p hlo hhi
    obtain ⟨hL, he⟩ := T5.product_eq p hlo hhi
    change ∃ h : T6.attachingBoundary.chart _ ∈ W, _
    rw [hatt]
    refine ⟨hSub (Or.inr hL), ?_⟩
    rw [hLift, hEq (Or.inr hL)]
    exact he.symm

end Attack1Step4

/-! ## Section 2 — Attack 2: Vendored OAI Genus-0 / Empty-Terminal Witness -/

section Attack2GenusZero

/-- **Attack 2 Formal Witness**: For EVERY nonempty pattern `m :: rest` (including
`p1bFiveLevelPattern`, `p1bSixLevelPattern`, and `Tower.cappingPattern`), vendored OAI admits
an admissible genus-0 `Tower` with `HasLevels (m :: rest)` and `IsEmpty T.Terminal`. -/
theorem attack2_exists_genusZero_admissible_tower (m : StageType) (rest : List StageType) :
    ∃ T : Tower, T.Admissible ∧ T.HasLevels (m :: rest) ∧ IsEmpty T.Terminal := by
  obtain ⟨surf, hEmpty, _⟩ := empty_framedSurface (DiffeoOn.id _)
  have hno : ∀ p ∈ surf.sites.sites, False := by simp [hEmpty]
  let st : TowerStage m :=
    ⟨surf, fun i => (hno _ i.1.2).elim, fun _ => surf, fun _ _ _ => hEmpty,
      fun _ p => (hno _ p.2).elim, by simp [hEmpty], by simp [hEmpty]⟩
  have hOutletEmpty : IsEmpty st.Outlet := ⟨fun i => hno _ i.1.1.2⟩
  let kid : st.Outlet → Tower := fun i => hOutletEmpty.elim i
  let T : Tower := Tower.attach st kid
  refine ⟨T, ?_, ?_, ?_⟩
  · exact Tower.Admissible.make (fun i => hOutletEmpty.elim i) (fun i => hOutletEmpty.elim i)
      (fun i => hOutletEmpty.elim i) (fun i => hOutletEmpty.elim i)
  · exact Tower.depth_attach.mpr ⟨rfl, fun i => hOutletEmpty.elim i⟩
  · exact ⟨fun t => hOutletEmpty.elim t.1⟩

theorem attack2_genusZero_p1bFiveLevel :
    ∃ T : Tower, T.Admissible ∧ T.HasLevels p1bFiveLevelPattern ∧ IsEmpty T.Terminal :=
  attack2_exists_genusZero_admissible_tower .uncapped [.uncapped, .uncapped, .uncapped, .partiallyCapped]

end Attack2GenusZero

/-! ## Section 3 — Attack 3 & 4: Exact `chainControlRadius` & `gropeHeightRaisingRadius` Arithmetic -/

section Attack3And4ScaleBudgets

/-- Exact Lipschitz collapse: if `f` is `L₁`-Lipschitz and `L₁ / C ≤ L₂`, then
`infConvFun f C L₂ x = f x / C` identically. -/
theorem attack3_infConvFun_eq_of_lipschitz (f : ControlRadius) {C L₁ L₂ : ℝ}
    (hC : 0 < C) (hL₂ : 0 < L₂) (hLip : ∀ x y : HalfLine, |f x - f y| ≤ L₁ * dist x y)
    (hslope : L₁ / C ≤ L₂) (x : HalfLine) :
    infConvFun f C L₂ x = f x / C := by
  refine le_antisymm (infConvFun_le_div f hC hL₂ x) (le_ciInf fun z => ?_)
  have h1 : f x - f z ≤ L₁ * dist x z := (abs_le.mp (hLip x z)).2
  have h2 : (f x - f z) / C ≤ (L₁ / C) * dist x z := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h1 hC.le
  have h3 : (L₁ / C) * dist x z ≤ L₂ * dist x z :=
    mul_le_mul_of_nonneg_right hslope dist_nonneg
  have h4 : f x / C - f z / C ≤ L₂ * dist x z := by
    rw [← sub_div]; exact h2.trans h3
  change f x / C ≤ f z / C + L₂ * dist x z
  linarith

theorem attack3_p1bEps1_eq_div_12 (ε : ControlRadius) (x : HalfLine) :
    p1bEps1 ε x = p1bEpsT ε x / 12 := by
  have h := attack3_infConvFun_eq_of_lipschitz (p1bEpsT ε)
    (C := 4 * (3 : ℝ)) (L₁ := 1 / (4 * (3 : ℝ))) (L₂ := 1 / (4 * (3 : ℝ)))
    (by norm_num) (by norm_num) (chainControlRadius_lipschitz (p1bEpsInt ε) (by omega))
    (by norm_num) x
  simpa [p1bEps1, chainControlRadius, lipschitzControlRadius, show (4 : ℝ) * 3 = 12 by norm_num] using h

theorem attack3_p1bEps1_lipschitz (ε : ControlRadius) (x y : HalfLine) :
    |p1bEps1 ε x - p1bEps1 ε y| ≤ (1 / 144 : ℝ) * dist x y := by
  rw [attack3_p1bEps1_eq_div_12, attack3_p1bEps1_eq_div_12, ← sub_div, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 12)]
  have hlip := chainControlRadius_lipschitz (p1bEpsInt ε) (N := 3) (by omega) x y
  have hle : |p1bEpsT ε x - p1bEpsT ε y| / 12 ≤ ((1 / (4 * (3 : ℝ))) * dist x y) / 12 :=
    div_le_div_of_nonneg_right hlip (by norm_num)
  linarith

theorem attack3_p1bEps1_le_div_144 (ε : ControlRadius) (x : HalfLine) :
    p1bEps1 ε x ≤ p1bEpsInt ε x / 144 := by
  rw [attack3_p1bEps1_eq_div_12]
  have h := chainControlRadius_le (p1bEpsInt ε) (N := 3) (by omega) x
  linarith

private lemma attack3_geom_step_bound (ε : ControlRadius) (k : ℕ) (p : Fin (k + 1) → HalfLine)
    (hstep : ∀ i : Fin k, dist (p i.castSucc) (p i.succ) < p1bEps1 ε (p i.castSucc)) :
    dist (p 0) (p ⟨k, Nat.lt_succ_self k⟩) ≤
      144 * ((145 / 144 : ℝ) ^ k - 1) * p1bEps1 ε (p 0) := by
  induction k with
  | zero => simp [dist_self]
  | succ m ih =>
    let p' : Fin (m + 1) → HalfLine := fun i => p i.castSucc
    have hprev : dist (p 0) (p ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩) ≤
        144 * ((145 / 144 : ℝ) ^ m - 1) * p1bEps1 ε (p 0) :=
      ih p' (fun i => hstep i.castSucc)
    have hlip := attack3_p1bEps1_lipschitz ε (p ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩) (p 0)
    rw [dist_comm] at hlip
    have hδm : p1bEps1 ε (p ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩) ≤
        p1bEps1 ε (p 0) + (1 / 144 : ℝ) * dist (p 0) (p ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩) := by
      linarith [(abs_le.mp hlip).2]
    have hlast : dist (p ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩)
        (p ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) <
        p1bEps1 ε (p ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩) :=
      hstep ⟨m, Nat.lt_succ_self m⟩
    have htri := dist_triangle (p 0) (p ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩)
      (p ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)
    have hcalc : (145 / 144 : ℝ) * (144 * ((145 / 144 : ℝ) ^ m - 1)) + 1 =
        144 * ((145 / 144 : ℝ) ^ (m + 1) - 1) := by
      rw [pow_succ]; ring
    nlinarith [hprev, hδm, hlast, htri, hcalc, (p1bEps1 ε).pos (p 0)]

/-- **Attack 3 Exact Non-Constant `p1bEps1 → p1bEpsInt` Hop Budget**:
For ANY (possibly non-constant!) `ε : ControlRadius`, ANY `k`-step `< p1bEps1 ε`-chain with
`k ≤ 99` (covering Rescue A's `64` hops and Repair Option II's `21` hops!) stays strictly inside
`p1bEpsInt ε`! -/
theorem attack3_p1bEps1_chain_budget {M : Type*} {r : M → HalfLine} {ε : ControlRadius}
    {k : ℕ} (hk : k ≤ 99) {S : Set M}
    (hchain : ∀ x ∈ S, ∀ y ∈ S, ∃ p : Fin (k + 1) → M,
      p 0 = x ∧ p ⟨k, Nat.lt_succ_self k⟩ = y ∧
      ∀ i : Fin k, dist (r (p i.castSucc)) (r (p i.succ)) < p1bEps1 ε (r (p i.castSucc))) :
    HasControlDiameter r (p1bEpsInt ε) S := by
  intro x hx y hy
  obtain ⟨p, hp0, hpN, hstep⟩ := hchain x hx y hy
  have hle := attack3_geom_step_bound ε k (fun i => r (p i)) hstep
  rw [hp0, hpN] at hle
  have hpow : (145 / 144 : ℝ) ^ k < 2 := by
    have hmono : (145 / 144 : ℝ) ^ k ≤ (145 / 144 : ℝ) ^ 99 :=
      pow_le_pow_right₀ (by norm_num) hk
    have h99 : (145 / 144 : ℝ) ^ 99 < 2 := by norm_num
    exact hmono.trans_lt h99
  have h144 := attack3_p1bEps1_le_div_144 ε (r x)
  have hpos := (p1bEps1 ε).pos (r x)
  nlinarith

/-- Constant-`1` control radius showing the EXACT ratio `p1bEpsInt / p1bEps1 = 144` (so any
construction with diameter blowup `> 144×`, such as naive FQ Prop. 3.6.1, violates `Ω_small`). -/
def attack3ConstOne : ControlRadius :=
  { toFun := fun _ => 1, continuous_toFun := continuous_const, pos := fun _ => zero_lt_one }

theorem attack3_const_ratio_144 (x : HalfLine) :
    p1bEpsInt attack3ConstOne x = 1 / 144 ∧ p1bEps1 attack3ConstOne x = 1 / 20736 := by
  have hconst : ∀ (f : ControlRadius) (c : ℝ) (hf : ∀ y, f y = c) (N : ℕ) (hN : 1 ≤ N) (y : HalfLine),
      chainControlRadius f N hN y = c / (4 * (N : ℝ)) := by
    intro f c hf N hN y
    have h := attack3_infConvFun_eq_of_lipschitz f
      (C := 4 * (N : ℝ)) (L₁ := 0) (L₂ := 1 / (4 * (N : ℝ))) (by positivity) (by positivity)
      (fun u v => by rw [hf u, hf v]; simp) (by rw [zero_div]; positivity) y
    simpa [chainControlRadius, lipschitzControlRadius, hf y] using h
  have hW : ∀ y, p1bEpsW attack3ConstOne y = 1 / 12 := fun y => by
    simpa [p1bEpsW, show (4 : ℝ) * 3 = 12 by norm_num] using
      hconst attack3ConstOne 1 (fun _ => rfl) 3 (by omega) y
  have hInt : ∀ y, p1bEpsInt attack3ConstOne y = 1 / 144 := fun y => by
    have h := hconst (p1bEpsW attack3ConstOne) (1 / 12) hW 3 (by omega) y
    change chainControlRadius (p1bEpsW attack3ConstOne) 3 (by omega) y = 1 / 144
    rw [h]; norm_num
  have hT : ∀ y, p1bEpsT attack3ConstOne y = 1 / 1728 := fun y => by
    have h := hconst (p1bEpsInt attack3ConstOne) (1 / 144) hInt 3 (by omega) y
    change chainControlRadius (p1bEpsInt attack3ConstOne) 3 (by omega) y = 1 / 1728
    rw [h]; norm_num
  refine ⟨hInt x, ?_⟩
  rw [attack3_p1bEps1_eq_div_12, hT x]; norm_num

/-- **Repair Option I Compatibility**: A 7-level tower (5 `.uncapped` surface stages +
2 `.partiallyCapped` stages, avoiding BKKPR Prop. 18.1's `n = 1` off-by-one!) ALREADY reduces
unconditionally to frozen 4-level `OAIInwardTowerChart M` via `p1bDirect_fourLevel_of_extended`. -/
theorem attack3_sevenLevel_reduces_to_fourLevel
    {M : Type} [MetricSpace M] {K : Set M} {b : FramedDiskBoundary M K} {A oldInner : Set M}
    (C7 : OAIInwardTowerChartWithLevels M
      [.uncapped, .uncapped, .uncapped, .uncapped, .uncapped, .partiallyCapped, .partiallyCapped])
    (F7 : OAIWhitneyFixedCollarWithLevels b A oldInner C7) :
    ∃ C : OAIInwardTowerChart M, C.V = C7.V ∧ Nonempty (OAIWhitneyFixedCollar b A oldInner C) :=
  p1bDirect_fourLevel_of_extended (ps := [.uncapped, .uncapped, .uncapped]) C7 F7

/-- **Attack 4 Exact Collapse of `gropeHeightRaisingRadius`**:
`gropeHeightRaisingRadius δ_out x = chainControlRadius δ_out 16 _ x / 20^8`, giving `> 1.6 × 10^12`
scale headroom below `δ_out` (accommodating both height `2 → 6 → 4` and height `2 → 7 → 5`!). -/
theorem attack4_gropeHeightRaisingRadius_exact_collapse (δ_out : ControlRadius) (x : HalfLine) :
    gropeHeightRaisingRadius δ_out x = chainControlRadius δ_out 16 (by omega) x / (20 : ℝ) ^ 8 ∧
    gropeHeightRaisingRadius δ_out x ≤ δ_out x / (64 * (20 : ℝ) ^ 8) := by
  have hiter : ∀ n : ℕ,
      (∀ y : HalfLine,
        Nat.iterate (fun ρ => chainControlRadius ρ 5 (by omega)) n (chainControlRadius δ_out 16 (by omega)) y =
          chainControlRadius δ_out 16 (by omega) y / (20 : ℝ) ^ n) ∧
      (∀ y z : HalfLine,
        |Nat.iterate (fun ρ => chainControlRadius ρ 5 (by omega)) n (chainControlRadius δ_out 16 (by omega)) y -
          Nat.iterate (fun ρ => chainControlRadius ρ 5 (by omega)) n (chainControlRadius δ_out 16 (by omega)) z| ≤
          (1 / (64 * (20 : ℝ) ^ n)) * dist y z) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun y => by simp, fun y z => ?_⟩
      simpa [show (4 : ℝ) * 16 = 64 by norm_num] using
        chainControlRadius_lipschitz δ_out (N := 16) (by omega) y z
    | succ k ih =>
      have heq : ∀ y : HalfLine,
          Nat.iterate (fun ρ => chainControlRadius ρ 5 (by omega)) (k + 1) (chainControlRadius δ_out 16 (by omega)) y =
            chainControlRadius δ_out 16 (by omega) y / (20 : ℝ) ^ (k + 1) := by
        intro y
        rw [Function.iterate_succ_apply']
        have hstep := attack3_infConvFun_eq_of_lipschitz
          (Nat.iterate (fun ρ => chainControlRadius ρ 5 (by omega)) k (chainControlRadius δ_out 16 (by omega)))
          (C := 4 * (5 : ℝ)) (L₁ := 1 / (64 * (20 : ℝ) ^ k)) (L₂ := 1 / (4 * (5 : ℝ)))
          (by norm_num) (by norm_num) ih.2
          (by
            have h20 : (1 : ℝ) ≤ (20 : ℝ) ^ k := one_le_pow₀ (by norm_num)
            have hpos : (0 : ℝ) < 64 * (20 : ℝ) ^ k := by positivity
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have h1 : 1 / (64 * (20 : ℝ) ^ k) ≤ 1 := by
              rw [div_le_one hpos]; nlinarith
            nlinarith) y
        change infConvFun _ (4 * (5 : ℝ)) (1 / (4 * (5 : ℝ))) y = _
        rw [hstep, ih.1 y, div_div, pow_succ]
        norm_num
      refine ⟨heq, fun y z => ?_⟩
      rw [heq y, heq z, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (20 : ℝ) ^ (k + 1))]
      have hlip := chainControlRadius_lipschitz δ_out (N := 16) (by omega) y z
      have h1 : |chainControlRadius δ_out 16 (by omega) y - chainControlRadius δ_out 16 (by omega) z| /
          (20 : ℝ) ^ (k + 1) ≤ ((1 / (4 * (16 : ℝ))) * dist y z) / (20 : ℝ) ^ (k + 1) :=
        div_le_div_of_nonneg_right hlip (by positivity)
      calc _ ≤ ((1 / (4 * (16 : ℝ))) * dist y z) / (20 : ℝ) ^ (k + 1) := h1
        _ = (1 / (64 * (20 : ℝ) ^ (k + 1))) * dist y z := by ring
  have h8 := (hiter 8).1 x
  refine ⟨h8, ?_⟩
  change Nat.iterate (fun ρ => chainControlRadius ρ 5 (by omega)) 8
      (chainControlRadius δ_out 16 (by omega)) x ≤ δ_out x / (64 * (20 : ℝ) ^ 8)
  rw [h8]
  have h16 := chainControlRadius_le δ_out (N := 16) (by omega) x
  have h1 : chainControlRadius δ_out 16 (by omega) x / (20 : ℝ) ^ 8 ≤
      (δ_out x / (4 * (16 : ℝ))) / (20 : ℝ) ^ 8 :=
    div_le_div_of_nonneg_right h16 (by positivity)
  linarith [show (δ_out x / (4 * (16 : ℝ))) / (20 : ℝ) ^ 8 = δ_out x / (64 * (20 : ℝ) ^ 8) by ring]

/-- **Attack 6 Step-2 Budget**: Any `3`-hop `< p1bEtaFill ε`-chain (e.g. `D₀` + two `H4.U l ∪ N₀ l`
attachments) fits strictly inside `p1bEps1 ε` (`HasControlDiameter r (p1bEps1 ε)`). -/
theorem attack4_step2_three_hop_in_eps1 {M : Type*} {r : M → HalfLine} {ε : ControlRadius} {S : Set M}
    (hchain : ∀ x ∈ S, ∀ y ∈ S, ∃ p : Fin 4 → M,
      p 0 = x ∧ p 3 = y ∧
      ∀ i : Fin 3, dist (r (p i.castSucc)) (r (p i.succ)) < p1bEtaFill ε (r (p i.castSucc))) :
    HasControlDiameter r (p1bEps1 ε) S := by
  refine hasControlDiameter_of_chain (ε := p1bEps1 ε) (N := 4) (by omega) fun x hx y hy => ?_
  obtain ⟨p, hp0, hp3, hstep⟩ := hchain x hx y hy
  refine ⟨![p 0, p 1, p 2, p 3, p 3], hp0, hp3, fun i => ?_⟩
  fin_cases i
  · exact hstep 0
  · exact hstep 1
  · exact hstep 2
  · simp [dist_self, (p1bEtaFill ε).pos]

end Attack3And4ScaleBudgets

/-! ## Section 4 — Attack 5, 6 & 8: Type-Level Checks on `H4`, `C1`, and Reduced Skeleton -/

section Attack568TypeChecks

/-- **Attack 5/6 Check**: Every leaf cap of `H4.G4 k` automatically satisfies `dp_open`
(from `SmoothCap4D.open_disj_bdy` + `b.isEmbedding`), even though `P1BDirectHeight4GropeFamily`
does not list `dp_open` explicitly. -/
theorem attack5_h4_cap_dp_open
    {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
    {D : P1BDirectPreparedData ε P OG} (H4 : P1BDirectHeight4GropeFamily D)
    (k : OG.κ) (i : GropeLeafCapIndex (H4.G4 k))
    (u v : ClosedD2) (hne : u ≠ v)
    (hEq : (gropeLeafCap (H4.G4 k) i).disc.core u = (gropeLeafCap (H4.G4 k) i).disc.core v) :
    (u : Euc2) ∈ OpenD2 ∧ (v : Euc2) ∈ OpenD2 := by
  let C := gropeLeafCap (H4.G4 k) i
  have hmem_bdy : ∀ w : ClosedD2, (w : Euc2) ∉ OpenD2 →
      C.disc.core w ∈ range (gropeLeafBoundary (H4.G4 k) i).map := by
    intro w hw
    have hn : ‖(w : Euc2)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp w.2) (le_of_not_gt fun h => hw (mem_ball_zero_iff.mpr h))
    let q : attachingRegion := ⟨(w, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hn⟩
    exact ⟨q, (C.disc.agrees_boundary q).symm⟩
  have hu : (u : Euc2) ∈ OpenD2 := by
    by_contra hu'
    by_cases hv' : (v : Euc2) ∈ OpenD2
    · exact disjoint_left.mp C.open_disj_bdy
        ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), hv', rfl⟩ (hEq ▸ hmem_bdy u hu')
    · have hnu : ‖(u : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp u.2) (le_of_not_gt fun h => hu' (mem_ball_zero_iff.mpr h))
      have hnv : ‖(v : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp v.2) (le_of_not_gt fun h => hv' (mem_ball_zero_iff.mpr h))
      let qu : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hnu⟩
      let qv : attachingRegion := ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hnv⟩
      have hb : (gropeLeafBoundary (H4.G4 k) i).map qu = (gropeLeafBoundary (H4.G4 k) i).map qv := by
        rw [← C.disc.agrees_boundary qu, ← C.disc.agrees_boundary qv]; exact hEq
      exact hne (congrArg (fun q : attachingRegion => q.1.1) ((gropeLeafBoundary (H4.G4 k) i).isEmbedding.injective hb))
  have hv : (v : Euc2) ∈ OpenD2 := by
    by_contra hv'
    exact disjoint_left.mp C.open_disj_bdy
      ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩ (hEq.symm ▸ hmem_bdy v hv')
  exact ⟨hu, hv⟩

/-- **Attack 6 Check**: For ANY `C1 : P1BDirectOneStoreyCappedTower D H4`, `(C1.T5 k).baseCarrier`
and `(C1.T5 l).baseCarrier` are automatically pairwise disjoint for `k ≠ l`. -/
theorem attack6_t5_baseCarrier_pairwise_disjoint
    {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
    {D : P1BDirectPreparedData ε P OG} {H4 : P1BDirectHeight4GropeFamily D}
    (C1 : P1BDirectOneStoreyCappedTower D H4) :
    Pairwise (fun k l => Disjoint (C1.T5 k).baseCarrier (C1.T5 l).baseCarrier) := by
  have hU_disj_stage1 : ∀ k l, k ≠ l → Disjoint (H4.U k) (D.G_W l).stage1.toThickened.thickening := by
    intro k l hne
    rw [Set.disjoint_left]
    intro x hxU hxS1
    by_cases hxb : x ∈ range (OG.b_W l).map
    · obtain ⟨p, rfl⟩ := hxb
      have hmemExt : (OG.b_W l).map p ∈ OG.obstacleWExt := by
        refine Or.inr (mem_iUnion.mpr ⟨l, ?_⟩)
        let q : outerCollarAnnulus :=
          ⟨(⟨(1 / 2 : ℝ) • (p.1.1 : Euc2), by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
              mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩, p.1.2), by
            change (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℝ) • (p.1.1 : Euc2)‖
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]
            norm_num⟩
        exact ⟨q, by
          change (1 / 2 : ℝ) ≤ ‖(1 / 2 : ℝ) • (p.1.1 : Euc2)‖
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]
          norm_num, (OG.outerCollar l).seam_eq p⟩
      exact H4.U_sub_ext k hxU hmemExt
    · have hcar : x ∈ SmoothModelGrope4D.carrier (h := 4) (H4.G4 l) :=
        Or.inl (Or.inl (Or.inl (by rw [H4.stage1_eq l]; exact hxS1)))
      exact disjoint_left.mp (H4.U_pw hne) hxU (H4.carrier_sdiff_sub l ⟨hcar, hxb⟩)
  intro k l hne
  unfold P1BDirectRerootedFiveLevel.baseCarrier
  have hΦk : (C1.T5 k).Φ '' ((C1.T5 k).tower.support ∪ (C1.T5 k).L) ⊆ H4.U k :=
    (image_mono (C1.T5 k).base_sub).trans (C1.T5 k).image_sub
  have hΦl : (C1.T5 l).Φ '' ((C1.T5 l).tower.support ∪ (C1.T5 l).L) ⊆ H4.U l :=
    (image_mono (C1.T5 l).base_sub).trans (C1.T5 l).image_sub
  have hBodyDisj : Disjoint (D.G_W k).stage1.toThickened.thickening
      (D.G_W l).stage1.toThickened.thickening :=
    (D.hBody_pw hne).mono (subset_union_left.trans subset_union_left)
      (subset_union_left.trans subset_union_left)
  exact Disjoint.union_left
    (Disjoint.union_right ((H4.U_pw hne).mono hΦk hΦl)
      ((hU_disj_stage1 k l hne).mono hΦk (C1.T5 l).collar_sub_stage1))
    (Disjoint.union_right (((hU_disj_stage1 l k hne.symm).symm).mono (C1.T5 k).collar_sub_stage1 hΦl)
      (hBodyDisj.mono (C1.T5 k).collar_sub_stage1 (C1.T5 l).collar_sub_stage1))

/-- **Reduced 3-Step Frozen Target Theorem**: Because `P1BDirectStep4` is proved unconditionally
above, frozen `P1BPreparedGeometricTowerAssemblyV3` and `hP1B_v3` already reduce to Steps 1..3. -/
theorem attack3_prepared_of_steps123
    (h1 : P1BDirectStep1) (h2 : P1BDirectStep2) (h3 : P1BDirectStep3) :
    Poincare4DModern.Core.P1BPreparedGeometricTowerAssemblyV3 :=
  swarm_p1bDirect_prepared_of_skeleton h1 h2 h3 attack1_p1bDirectStep4_proved

theorem attack3_hP1B_v3_of_steps123
    (h1 : P1BDirectStep1) (h2 : P1BDirectStep2) (h3 : P1BDirectStep3) :
    Poincare4DModern.Core.hP1B_v3 :=
  swarm_p1bDirect_hP1B_v3_of_skeleton h1 h2 h3 attack1_p1bDirectStep4_proved

end Attack568TypeChecks

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.attack1_p1bDirectStep4_proved
#print axioms Poincare4DModern.Core.attack2_exists_genusZero_admissible_tower
#print axioms Poincare4DModern.Core.attack3_p1bEps1_chain_budget
#print axioms Poincare4DModern.Core.attack3_const_ratio_144
#print axioms Poincare4DModern.Core.attack3_sevenLevel_reduces_to_fourLevel
#print axioms Poincare4DModern.Core.attack4_gropeHeightRaisingRadius_exact_collapse
#print axioms Poincare4DModern.Core.attack4_step2_three_hop_in_eps1
#print axioms Poincare4DModern.Core.attack5_h4_cap_dp_open
#print axioms Poincare4DModern.Core.attack6_t5_baseCarrier_pairwise_disjoint
#print axioms Poincare4DModern.Core.attack3_hP1B_v3_of_steps123
