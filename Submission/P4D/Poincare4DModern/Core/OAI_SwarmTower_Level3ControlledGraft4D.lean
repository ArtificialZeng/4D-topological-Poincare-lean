import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_OriginalRootThreeLevel4D
import Submission.P4D.Poincare4DModern.Core.OAI_A8_ThreeLevelTowerChart4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Route (b): finite attachment-germ gluing for genuine manifold-side
Level-3 stages (specialized to a two-level old body). The base chart is preserved on an arbitrary protected compact
set. This is a chart construction, not a postulate of a chart extending across
an arbitrary meridian filling. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold

private theorem graft_terminal_in_stage_ST (T : Tower)
    (S : T.Terminal → TowerStage .partiallyCapped)
    (j : (T.extend fun t => Tower.attach (S t) (fun o => Tower.terminal ((S t).outletCircle o))).Terminal) :
    ∃ t : T.Terminal,
      ((T.extend fun t => Tower.attach (S t) (fun o => Tower.terminal ((S t).outletCircle o))).terminalBoundary j).support ⊆
        (S t).interiorSupport := by
  induction T with
  | terminal g =>
    rcases j with ⟨o,⟨⟩⟩
    exact ⟨(),(S ()).tips o⟩
  | attach r kid ih =>
    rcases j with ⟨i,j⟩
    obtain ⟨t,ht⟩ := ih i (fun t => S ⟨i,t⟩) j
    exact ⟨⟨i,t⟩,ht⟩

set_option maxHeartbeats 3000000 in
/-- Glue resolved final-stage charts into a fixed two-level model,
preserving every point of the old support and a compact collar guard L.
Only the open stage interiors must be disjoint, so that the actual rim
is allowed to meet the previous tower. -/
theorem exists_swarm_level3_controlled_graft_chart_ST
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (T₃ : Tower) (ha : T₃.Admissible)
    (hl : T₃.HasLevels [.uncapped, .uncapped])
    {W₀ : Set complexTwoSpace} (hW₀ : IsOpen W₀)
    (ψ : complexTwoSpace → M)
    (hψcd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ ψ W₀)
    (hψbij : ∀ z ∈ W₀, Function.Bijective (fderiv ℝ (chartAt Euc4 (ψ z) ∘ ψ) z))
    (hψinj : InjOn ψ W₀)
    (L : Set complexTwoSpace) (hLc : IsCompact L)
    (hBase : T₃.support ∪ L ⊆ W₀)
    (Ω : Set M) (hψΩ : ψ '' W₀ ⊆ Ω)
    (D_o : T₃.Terminal → ambientSelfMap)
    (U_mod : T₃.Terminal → Set complexTwoSpace)
    (V_t : T₃.Terminal → Set M)
    (hU_mod_open : ∀ t, IsOpen (U_mod t))
    (hU_mod_disj_base : ∀ t, Disjoint (U_mod t) (T₃.support ∪ L))
    (hU_mod_pw : Pairwise fun t₁ t₂ => Disjoint (U_mod t₁) (U_mod t₂))
    (hV_open : ∀ t, IsOpen (V_t t))
    (hV_disj_base : ∀ t, Disjoint (V_t t) (ψ '' (T₃.support ∪ L)))
    (hV_pw : Pairwise fun t₁ t₂ => Disjoint (V_t t₁) (V_t t₂))
    (δ ε : T₃.Terminal → ℝ)
    (C : ∀ t, SwarmLevel4StageChart (T₃.terminalBoundary t) ψ (D_o t)
      (U_mod t) Ω (V_t t) (δ t) (ε t)) :
    ∃ (T₄ : Tower) (W : Set complexTwoSpace) (Φ : complexTwoSpace → M)
      (φ : (Φ '' W) ≃ₜ W),
      T₄.Admissible ∧ T₄.HasLevels [.uncapped, .uncapped, .partiallyCapped] ∧
      T₄.attachingBoundary = T₃.attachingBoundary ∧
      T₄.support = T₃.support ∪ ⋃ t, (C t).stage.interiorSupport ∧
      T₄.interiorSupport = T₃.interiorSupport ∪ ⋃ t, (C t).stage.interiorSupport ∧
      IsOpen W ∧ IsOpen (Φ '' W) ∧ T₄.support ∪ L ⊆ W ∧ Φ '' W ⊆ Ω ∧
      (∀ z : W, Φ z.1 = (φ.symm z).1) ∧
      ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W ∧
      (∀ z ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z)) ∧
      (∃ Ξ : M → complexTwoSpace,
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, complexTwoSpace)) ∞ Ξ (Φ '' W) ∧
        ∀ y : Φ '' W, Ξ y.1 = (φ y).1) ∧
      EqOn Φ ψ (T₃.support ∪ L) ∧
      (∀ x ∈ T₃.support ∪ L, Φ =ᶠ[𝓝 x] ψ) ∧
      (∀ t, EqOn Φ (C t).Φ (C t).stage.support) ∧
      (∀ j : T₄.Terminal, Φ '' (T₄.terminalBoundary j).support ⊆ ⋃ t, V_t t) := by
  classical
  let T := T₃.Terminal
  let K_base := T₃.support ∪ L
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
  -- Step 4: Build the admissible 3-level tower `tower_4` via `Tower.DisjointExtensions.admissible_graft`.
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
      (fun _ => by
        simp [Tower.interiorSupport, Tower.support])
      (fun o₁ o₂ _ => by
        simp [Tower.interiorSupport, Tower.support])
  have hchild_levels (t : T) : (child t).HasLevels [.partiallyCapped] :=
    ⟨[], rfl, fun _ => rfl⟩
  have hdisjExt : T₃.DisjointExtensions child := by
    refine ⟨ha, hchild_adm, fun t => hst_germ t, ?_, ?_⟩
    · intro t
      rw [hchild_int t]
      exact (hU_mod_disj_base t).mono (hst_int_U t) subset_union_left
    · intro t₁ t₂ hne
      rw [hchild_int t₁, hchild_int t₂]
      exact (hU_mod_pw hne).mono (hst_int_U t₁) (hst_int_U t₂)
  let tower_4 : Tower := T₃.extend child
  have h_adm_3 : tower_4.Admissible := hdisjExt.admissible_graft
  have h_levels_3 : tower_4.HasLevels [.uncapped, .uncapped, .partiallyCapped] :=
    Tower.depth_graft hl hchild_levels
  -- Step 5: Glue `ψ` and `Φ_t` cleanly on an open neighborhood `W_glued` of compact `K_tot`!
  have hex_patch (t : T) :
      ∃ (O_t W_ti : Set complexTwoSpace),
        IsOpen O_t ∧ IsOpen W_ti ∧
        (T₃.terminalBoundary t).support ⊆ O_t ∧
        O_t ⊆ W₀ ∩ W_t t ∧
        EqOn (Φ_t t) ψ O_t ∧
        (stage t).support \ O_t ⊆ W_ti ∧
        W_ti ⊆ W_t t ∧
        closure W_ti ⊆ U_mod t ∧
        Φ_t t '' W_ti ⊆ V_t t := by
    have hEq_nhd : {x | x ∈ W₀ ∧ x ∈ W_t t ∧ Φ_t t x = ψ x} ∈
        𝓝ˢ (T₃.terminalBoundary t).support :=
      Filter.inter_mem
        (hW₀.mem_nhdsSet.mpr ((T₃.outlet_subset t).trans (subset_union_left.trans hBase)))
        (Filter.inter_mem
          ((hW_t_open t).mem_nhdsSet.mpr (((hst_germ t).framedCircle_image_eq.symm ▸ (stage t).inlet_subset).trans (hst_sub_W t)))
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
  choose O_t W_ti hO_open hWti_open hg_sub_O hO_sub hO_eq hKint_sub hWti_sub_Wt hcl_Wti hWti_img using hex_patch
  let W_body_s : Set complexTwoSpace := W₀ \ ⋃ t : T, closure (W_ti t)
  have hW_body_s_open : IsOpen W_body_s :=
    hW₀.sdiff (isClosed_iUnion_of_finite fun t => isClosed_closure)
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
        exact disjoint_left.mp (hU_mod_disj_base t') hxU' (Or.inl (T₃.outlet_subset t hxb))
      · exact disjoint_left.mp (hU_mod_pw hne) hxU' (hst_int_U t ((stage t).interiorSupport_eq.symm ▸ ⟨hx, hxb⟩))
    · exact Or.inr (hKint_sub t ⟨hx, hxO⟩)
  -- Pairwise agreement on all overlaps:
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
      have hO₁ : x ∈ O_t t₁ := (hx₁.resolve_right hn₁).1
      have hO₂ : x ∈ O_t t₂ := (hx₂.resolve_right hn₂).1
      rw [hO_eq t₁ hO₁, hO_eq t₂ hO₂]
  -- Define `W_glued` and `Φ_glued`.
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
    · have hcd : ContMDiffAt (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ ψ x :=
        hψcd.contMDiffAt (hW₀.mem_nhds hxb.1)
      have hev : Φ_glued =ᶠ[𝓝 x] ψ :=
        Filter.eventually_of_mem (hW_body_s_open.mem_nhds hxb) fun y hy => hΦ_glued_eq_body hy
      exact (hcd.congr_of_eventuallyEq hev).contMDiffWithinAt
    · obtain ⟨t, hxt⟩ := mem_iUnion.mp hxt
      have hcd : ContMDiffAt (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ (Φ_t t) x :=
        (hΦ_t_cd t).contMDiffAt ((hW_t_open t).mem_nhds (hWt_s_sub_Wt t hxt))
      have hev : Φ_glued =ᶠ[𝓝 x] Φ_t t :=
        Filter.eventually_of_mem ((hWt_s_open t).mem_nhds hxt) fun y hy => hΦ_glued_eq_t t hy
      exact (hcd.congr_of_eventuallyEq hev).contMDiffWithinAt
  have hΦ_glued_bij : ∀ z ∈ W_glued, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_glued z) ∘ Φ_glued) z) := by
    intro z hz
    rcases hz with hzb | hzt
    · have hev : Φ_glued =ᶠ[𝓝 z] ψ :=
        Filter.eventually_of_mem (hW_body_s_open.mem_nhds hzb) fun y hy => hΦ_glued_eq_body hy
      have hEqz : Φ_glued z = ψ z := hev.eq_of_nhds
      rw [hEqz]
      have hevc : (chartAt Euc4 (ψ z) ∘ Φ_glued) =ᶠ[𝓝 z] (chartAt Euc4 (ψ z) ∘ ψ) :=
        hev.fun_comp (chartAt Euc4 (ψ z))
      rw [hevc.fderiv_eq]
      exact hψbij z hzb.1
    · obtain ⟨t, hzt⟩ := mem_iUnion.mp hzt
      have hev : Φ_glued =ᶠ[𝓝 z] Φ_t t :=
        Filter.eventually_of_mem ((hWt_s_open t).mem_nhds hzt) fun y hy => hΦ_glued_eq_t t hy
      have hEqz : Φ_glued z = Φ_t t z := hev.eq_of_nhds
      rw [hEqz]
      have hevc : (chartAt Euc4 (Φ_t t z) ∘ Φ_glued) =ᶠ[𝓝 z] (chartAt Euc4 (Φ_t t z) ∘ Φ_t t) :=
        hev.fun_comp (chartAt Euc4 (Φ_t t z))
      rw [hevc.fderiv_eq]
      exact hΦ_t_bij t z (hWt_s_sub_Wt t hzt)
  have hΦ_glued_Ω : Φ_glued '' W_glued ⊆ Ω := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with hxb | hxt
    · rw [hΦ_glued_eq_body hxb]
      exact hψΩ (mem_image_of_mem _ hxb.1)
    · obtain ⟨t, hxt⟩ := mem_iUnion.mp hxt
      rw [hΦ_glued_eq_t t hxt]
      exact hΦ_t_Ω t (mem_image_of_mem _ (hWt_s_sub_Wt t hxt))
  -- Step 6: Prove `InjOn Φ_glued K_tot` on compact `K_tot := tower_4.support ∪ L`,
  -- then apply `exists_open_diffeo_of_compact_injOn`!
  let K_tot : Set complexTwoSpace := tower_4.support ∪ L
  have hK_tot_eq : K_tot = K_base ∪ ⋃ t : T, (stage t).interiorSupport := by
    dsimp only [K_tot, K_base, tower_4]
    rw [hdisjExt.compatible.W_extend]
    simp_rw [hchild_int]
    exact union_right_comm _ _ _
  have hK_tot_comp : IsCompact K_tot :=
    tower_4.compact_support.union hLc
  have hK_tot_sub : K_tot ⊆ W_glued := by
    rw [hK_tot_eq]
    refine union_subset (hK_base_sub_Wbs.trans subset_union_left) (iUnion_subset fun t => ?_)
    exact (((stage t).nostrict).trans (hst_sub_Wts t)).trans
      ((subset_iUnion W_t_s t).trans subset_union_right)
  have hK_tot_inj : InjOn Φ_glued K_tot := by
    intro x hx y hy hEq
    rw [hK_tot_eq] at hx hy
    have hbase_mem (z : complexTwoSpace) (hz : z ∈ K_base) : Φ_glued z ∈ (ψ '' (T₃.support ∪ L)) := by
      rw [hΦ_glued_eq_body (hK_base_sub_Wbs hz)]
      exact mem_image_of_mem _ hz
    have hcap_mem (t : T) (z : complexTwoSpace) (hz : z ∈ (stage t).interiorSupport) :
        Φ_glued z ∈ V_t t := by
      rw [hΦ_glued_eq_t t (hst_sub_Wts t ((stage t).nostrict hz))]
      exact hΦ_t_int t (mem_image_of_mem _ hz)
    rcases hx with hxb | hxc <;> rcases hy with hyb | hyc
    · rw [hΦ_glued_eq_body (hK_base_sub_Wbs hxb), hΦ_glued_eq_body (hK_base_sub_Wbs hyb)] at hEq
      exact hψinj (hK_base_sub_W hxb) (hK_base_sub_W hyb) hEq
    · obtain ⟨t, hyt⟩ := mem_iUnion.mp hyc
      exfalso
      exact disjoint_left.mp (hV_disj_base t) (hcap_mem t y hyt) (hEq ▸ hbase_mem x hxb)
    · obtain ⟨t, hxt⟩ := mem_iUnion.mp hxc
      exfalso
      exact disjoint_left.mp (hV_disj_base t) (hcap_mem t x hxt) (hEq.symm ▸ hbase_mem y hyb)
    · obtain ⟨t₁, hxt₁⟩ := mem_iUnion.mp hxc
      obtain ⟨t₂, hyt₂⟩ := mem_iUnion.mp hyc
      by_cases hteq : t₁ = t₂
      · subst hteq
        rw [hΦ_glued_eq_t t₁ (hst_sub_Wts t₁ ((stage t₁).nostrict hxt₁)),
            hΦ_glued_eq_t t₁ (hst_sub_Wts t₁ ((stage t₁).nostrict hyt₂))] at hEq
        exact hΦ_t_inj t₁ (hst_sub_W t₁ ((stage t₁).nostrict hxt₁))
          (hst_sub_W t₁ ((stage t₁).nostrict hyt₂)) hEq
      · exfalso
        exact disjoint_left.mp (hV_pw hteq) (hcap_mem t₁ x hxt₁) (hEq ▸ hcap_mem t₂ y hyt₂)
  -- Transport `exists_open_diffeo_of_compact_injOn` across `complexTwoToEuc4CLE_A8`:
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
  have hKU_euc : K_euc ⊆ U_euc := preimage_mono hK_tot_sub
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
  have hF_euc_inj : InjOn F_euc K_euc := by
    intro x hx y hy hEq
    exact complexTwoToEuc4CLE_A8.symm.injective (hK_tot_inj hx hy hEq)
  obtain ⟨W_euc, inv_euc, hW_euc_open, hK_sub_Weuc, hWeuc_sub_U, hF_inj_W, hFW_open, hinv_cd, hinv_left, hinv_right⟩ :=
    exists_open_diffeo_of_compact_injOn hU_euc_open hK_euc_comp hKU_euc hF_euc_cd hF_euc_bij hF_euc_inj
  let W_raw : Set complexTwoSpace := complexTwoToEuc4CLE_A8 ⁻¹' W_euc
  have hW_raw_open : IsOpen W_raw := hW_euc_open.preimage complexTwoToEuc4CLE_A8.continuous
  have hW_raw_sub : W_raw ⊆ W_glued := fun x hx => by
    have h1 := hWeuc_sub_U hx
    simpa [U_euc] using h1
  have hK_tot_sub_Wraw : K_tot ⊆ W_raw := fun x hx =>
    hK_sub_Weuc (by simpa [K_euc] using hx)
  let W_3 : Set complexTwoSpace := W_raw
  have hW_3_open : IsOpen W_3 := hW_raw_open
  have hW_3_sub_raw : W_3 ⊆ W_raw := Subset.rfl
  have hW_3_sub_glued : W_3 ⊆ W_glued := hW_3_sub_raw.trans hW_raw_sub
  let Φ_inv_3 : M → complexTwoSpace := complexTwoToEuc4CLE_A8.symm ∘ inv_euc
  have hΦ_inj_raw : InjOn Φ_glued W_raw := by
    intro x hx y hy hEq
    have hEq' : F_euc (complexTwoToEuc4CLE_A8 x) = F_euc (complexTwoToEuc4CLE_A8 y) := by
      simpa [F_euc] using hEq
    exact complexTwoToEuc4CLE_A8.injective (hF_inj_W hx hy hEq')
  have hΦ_inv_left : ∀ z ∈ W_raw, Φ_inv_3 (Φ_glued z) = z := by
    intro z hz
    dsimp only [Φ_inv_3, Function.comp_apply]
    have h1 : inv_euc (F_euc (complexTwoToEuc4CLE_A8 z)) = complexTwoToEuc4CLE_A8 z := hinv_left _ hz
    simp only [F_euc, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] at h1
    rw [h1, ContinuousLinearEquiv.symm_apply_apply]
  have hΦ_inv_right : ∀ y ∈ Φ_glued '' W_raw, Φ_glued (Φ_inv_3 y) = y := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hΦ_inv_left z hz]
  let V_3 : Set M := Φ_glued '' W_3
  have hV_3_sub_raw : V_3 ⊆ Φ_glued '' W_raw := image_mono hW_3_sub_raw
  have hV_raw_eq : Φ_glued '' W_raw = F_euc '' W_euc := by
    ext m; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨complexTwoToEuc4CLE_A8 x, hx, by simp [F_euc]⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨complexTwoToEuc4CLE_A8.symm z, by simpa [W_raw] using hz, rfl⟩
  have hinv_cd_raw : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, complexTwoSpace)) ∞ Φ_inv_3 (Φ_glued '' W_raw) := by
    rw [hV_raw_eq]
    exact complexTwoToEuc4CLE_A8.symm.contDiff.contMDiff.comp_contMDiffOn hinv_cd
  have hV_3_open : IsOpen V_3 := by
    have heq : V_3 = (Φ_glued '' W_raw) ∩ Φ_inv_3 ⁻¹' W_3 := by
      ext m; constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨mem_image_of_mem _ hx, by rw [mem_preimage, hΦ_inv_left x hx]; exact hx⟩
      · rintro ⟨hm, hpre⟩
        exact ⟨Φ_inv_3 m, hpre, hΦ_inv_right m hm⟩
    rw [heq]
    exact hinv_cd_raw.continuousOn.isOpen_inter_preimage (hV_raw_eq ▸ hFW_open) hW_3_open
  let chart_3 : V_3 ≃ₜ W_3 :=
    { toFun := fun y => ⟨Φ_inv_3 y.1, by
        rcases y.2 with ⟨x, hx, hEq⟩
        rw [← hEq, hΦ_inv_left x hx]; exact hx⟩
      invFun := fun z => ⟨Φ_glued z.1, mem_image_of_mem _ z.2⟩
      left_inv := fun y => Subtype.ext (hΦ_inv_right y.1 (hV_3_sub_raw y.2))
      right_inv := fun z => Subtype.ext (hΦ_inv_left z.1 z.2)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hcont := (hinv_cd_raw.mono hV_3_sub_raw).continuousOn
        exact hcont.comp_continuous continuous_subtype_val (fun y => y.2)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        have hcont := (hΦ_glued_cd.mono hW_3_sub_glued).continuousOn
        exact hcont.comp_continuous continuous_subtype_val (fun z => z.2) }
  refine ⟨tower_4, W_3, Φ_glued, chart_3, h_adm_3, h_levels_3,
    ?_, ?_, ?_, hW_3_open, hV_3_open, hK_tot_sub_Wraw,
    (image_mono hW_3_sub_glued).trans hΦ_glued_Ω, fun _ => rfl,
    hΦ_glued_cd.mono hW_3_sub_glued,fun z hz => hΦ_glued_bij z (hW_3_sub_glued hz),
    ⟨Φ_inv_3,hinv_cd_raw.mono hV_3_sub_raw,fun _ => rfl⟩, ?_, ?_, ?_, ?_⟩
  · dsimp only [tower_4]
    cases T₃ with
    | terminal g => simp [Tower.HasLevels] at hl
    | attach r kid => rfl
  · rw [hdisjExt.compatible.W_extend]
    simp_rw [hchild_int]
    rfl
  · rw [hdisjExt.interiorSupport_extend]
    simp_rw [hchild_int]
    rfl
  · exact fun _ hx => hΦ_glued_eq_body (hK_base_sub_Wbs hx)
  · intro x hx
    exact Filter.eventually_of_mem (hW_body_s_open.mem_nhds (hK_base_sub_Wbs hx))
      (fun _ hy => hΦ_glued_eq_body hy)
  · exact fun t _ hx => hΦ_glued_eq_t t (hst_sub_Wts t hx)
  · intro j
    obtain ⟨t,ht⟩ := graft_terminal_in_stage_ST T₃ stage j
    rintro _ ⟨x,hx,rfl⟩
    have hxi := ht hx
    rw [hΦ_glued_eq_t t (hst_sub_Wts t ((stage t).nostrict hxi))]
    exact mem_iUnion.mpr ⟨t,hΦ_t_int t (mem_image_of_mem _ hxi)⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.exists_swarm_level3_controlled_graft_chart_ST
