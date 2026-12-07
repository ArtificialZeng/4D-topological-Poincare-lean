import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_02_BranchGoodHits4D

/- Modularized from the parallel P181S3_S2P2_02 draft; independently checked in this lane. -/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
attribute [local instance] Classical.propDecidable

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

section S2P2Close

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

set_option maxHeartbeats 1600000 in
theorem cdxS2P2_subtower_build_and_goodHits
    (P1 : P1BStep3Prop181Step1Data D H5)
    (r_L : ∀ k s, GropeLeafCapIndex (P1.G7_pos k s).grope → ℝ)
    (k : OG.κ)
    (i₁ : (P1.dec₁ k).r₁.Outlet) (i₂ : ((P1.dec₁ k).r₂ i₁).Outlet)
    (i₃ : ((P1.dec₁ k).r₃ i₁ i₂).Outlet) (i₄ : ((P1.dec₁ k).r₄ i₁ i₂ i₃).Outlet)
    (i₅ : ((P1.dec₁ k).r₅ i₁ i₂ i₃ i₄).Outlet)
    (hisPlus2_false : (P1.dec₁ k).isPlus2 i₂ = false)
    (o : ((P1.dec₁ k).r₆ i₁ i₂ i₃ i₄ i₅).Outlet)
    {g_tw : FramedCircle}
    (hg_eq : g_tw = ((P1.dec₁ k).r₆ i₁ i₂ i₃ i₄ i₅).surface.outgoingBoundary (o.1.1, .second))
    {Ω_star : Set M}
    (hΩ_eq : Ω_star = {x : M | P1BStep3MixedChain r ε 12 40 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)} \
      (OG.obstacleWExt ∪ (⋃ l : OG.κ, if l = k then ∅ else (P1.T6₁ l).baseCarrier) ∪
        ⋃ a : Σ l : OG.κ, {s : (P1.T6₁ l).tower.Terminal // (P1.dec₁ l).isPlusTerminal s = true},
          p1bStep3_height2Grope_guardSet (P1.G7_pos a.1 a.2) (r_L a.1 a.2)))
    {b_rod b_in : FramedDiskBoundary M OG.obstacleWExt}
    (C_rod : SmoothCap4D b_rod) (C_in : SmoothCap4D b_in)
    {r_in r_in' : ℝ} (hrin_le_rin' : r_in ≤ r_in') (_hrin'_pos : 0 < r_in') (_hrin'_lt1 : r_in' < 1)
    (hCin_core_pt : ∀ u : ClosedD2, ∃ hlt : ‖r_in' • u.1‖ < 1,
      C_in.disc.core u = C_rod.disc.core ⟨r_in' • u.1, mem_closedBall_zero_iff.mpr hlt.le⟩)
    (hCrod_outer_disj_base : ∀ u : Euc2, r_in ≤ ‖u‖ → ‖u‖ < 1 → discCoreMap4D C_rod.disc u ∉ (P1.T6₁ k).baseCarrier)
    (hCrod_bdy_mem : ∀ w : ClosedD2, ‖w.1‖ = 1 → ∃ y ∈ g_tw.support, C_rod.disc.core w = (P1.T6₁ k).Φ y)
    (hCrod_caps : ∀ q ∈ ((P1.dec₁ k).r₆ i₁ i₂ i₃ i₄ i₅).surface.sites.sites,
      Disjoint (C_rod.disc.core '' {u : ClosedD2 | ‖u.1‖ < 1})
        ((P1.T6₁ k).Φ '' (((P1.dec₁ k).r₆ i₁ i₂ i₃ i₄ i₅).cap q).image))
    (hCin_disj_Zrod : Disjoint (range C_in.disc.core)
      ((P1.T6₁ k).Φ '' (((P1.T6₁ k).tower.support \ ((P1.dec₁ k).r₆ i₁ i₂ i₃ i₄ i₅).interiorSupport) ∪ (P1.T6₁ k).L) ∪
        range (P1.T6₁ k).collar.collarMap))
    (hGood_st_in : P1BStep2GoodSurfaceHits P.orient C_in ((P1.dec₁ k).r₆ i₁ i₂ i₃ i₄ i₅).surface (P1.T6₁ k).Φ)
    {O_bdy : Set M}
    (hObdy_cl_disj_base : Disjoint (closure O_bdy) (P1.T6₁ k).baseCarrier) :
    let T6₁ := P1.T6₁ k
    let dec := P1.dec₁ k
    let h_sub : (dec.r₂ i₁).Outlet → Tower := fun b₂ =>
      if b₂ = i₂ then dec.h₂ i₁ i₂ else Tower.terminal ((dec.r₂ i₁).outletCircle b₂)
    let T_sub : Tower := Tower.attach (dec.r₂ i₁) h_sub
    let K_rest_T2 : Set complexTwoSpace :=
      dec.r₁.support ∪ (⋃ b₁ : dec.r₁.Outlet, if b₁ = i₁ then ∅ else (dec.h₁ b₁).support) ∪
        (⋃ b₂ : (dec.r₂ i₁).Outlet, if b₂ = i₂ then ∅ else (dec.h₂ i₁ b₂).support)
    let K_rest_base_sub : Set M := T6₁.Φ '' (K_rest_T2 ∪ T6₁.L) ∪ range T6₁.collar.collarMap
    let A_out' : Set M := C_rod.disc.core '' {w : ClosedD2 | r_in' ≤ ‖w.1‖}
    let K_keep : Set M := K_rest_base_sub ∪ T6₁.Φ '' (dec.h₂ i₁ i₂).support
    let R₂_reg : Set M := T6₁.Φ '' ((dec.r₂ i₁).surface.parametrization '' (dec.r₂ i₁).surface.sites.regularInterior)
    T_sub.Admissible ∧
    T_sub.support = (dec.r₂ i₁).support ∪ (dec.h₂ i₁ i₂).support ∧
    T_sub.support ⊆ T6₁.W ∧
    T6₁.Φ '' T_sub.support ⊆ Ω_star ∧
    IsCompact K_rest_base_sub ∧
    K_rest_base_sub ⊆ T6₁.Φ '' ((T6₁.tower.support \ (dec.r₆ i₁ i₂ i₃ i₄ i₅).interiorSupport) ∪ T6₁.L) ∪
      range T6₁.collar.collarMap ∧
    IsCompact K_keep ∧
    K_keep ⊆ T6₁.baseCarrier ∧
    Disjoint (closure (O_bdy ∪ OG.obstacleWExt ∪ K_rest_base_sub ∪ A_out'))
      (T6₁.Φ '' p1bStep2_towerActiveAboveRoot T_sub) ∧
    P1BStep2GoodTowerHits P.orient C_in T_sub T6₁.Φ ∧
    Disjoint K_keep R₂_reg ∧
    T6₁.baseCarrier ⊆ K_keep ∪ T6₁.Φ '' (dec.r₂ i₁).surface.image := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {q : StandardHandle | (1 / 4 : ℝ) ≤ ‖(q.1 : Euc2)‖}).isCompact)
  intro T6₁ dec h_sub T_sub K_rest_T2 K_rest_base_sub A_out' K_keep R₂_reg
  let st := dec.r₆ i₁ i₂ i₃ i₄ i₅
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6₁.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  have ha₄ : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible := dec.eq₄ i₁ i₂ i₃ ▸ ha₃.sub i₃
  have ha₅ : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).Admissible := dec.eq₅ i₁ i₂ i₃ i₄ ▸ ha₄.sub i₄
  have ha₆ : (Tower.attach st (dec.h₆ i₁ i₂ i₃ i₄ i₅)).Admissible := dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ ha₅.sub i₅
  have hr2_surf_eq : (dec.r₂ i₁).support = (dec.r₂ i₁).surface.image :=
    (dec.r₂ i₁).support_of_single_sheet (by simp)
  have hst_int : st.interiorSupport = (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport :=
    s2p2_stage6_int_eq_h5_int dec T6₁.admissible i₁ i₂ i₃ i₄ i₅
  obtain ⟨hst_i4, hst_i3, hst_i2, hst_i1⟩ := s2p2_stage6_int_chain dec T6₁.admissible i₁ i₂ i₃ i₄ i₅
  have hst_sub_T : st.support ⊆ T6₁.tower.support :=
    ((((((s2p2_r6_sub_h5 dec i₁ i₂ i₃ i₄ i₅).trans (s2p2_h5_sub_h4 dec i₁ i₂ i₃ i₄ i₅)).trans
      (s2p2_h4_sub_h3 dec i₁ i₂ i₃ i₄)).trans (s2p2_h3_sub_h2 dec i₁ i₂ i₃)).trans
      (s2p2_h2_sub_h1 dec i₁ i₂)).trans (s2p2_h1_sub dec i₁))
  have hst_W : st.support ⊆ T6₁.W := hst_sub_T.trans (subset_union_left.trans T6₁.base_sub)
  have hBdy_sub_stInt : (st.surface.outgoingBoundary (o.1.1, .second)).support ⊆ st.interiorSupport :=
    fun _ hx => Or.inl (st.surface.outgoingBoundary_subset_interior (o.1.1, .second) hx)
  have hgtw_sub_T1 : g_tw.support ⊆ T6₁.tower.support := by
    rw [hg_eq]; exact (hBdy_sub_stInt.trans st.nostrict).trans hst_sub_T
  -- 1. Admissibility and support of `T_sub`:
  have hTsub_adm : T_sub.Admissible := by
    refine Tower.Admissible.make (fun b₂ => ?_) (fun b₂ => ?_) (fun b₂ => ?_) (fun a b hab => ?_)
    · dsimp only [h_sub]; split_ifs with h2
      · exact ha₂.sub i₂
      · exact Tower.admissible_leaf
    · dsimp only [h_sub]; split_ifs with h2
      · subst h2; exact ha₂.entry b₂
      · exact SameBoundaryGerm.refl
    · dsimp only [h_sub]; split_ifs with h2
      · exact ha₂.interior_disjoint i₂
      · exact (by simp)
    · dsimp only [h_sub]; split_ifs with ha hb
      · exact (hab (ha.trans hb.symm)).elim
      · exact (by simp)
      · exact (by simp)
      · exact (by simp)
  have hTsub_supp_eq : T_sub.support = (dec.r₂ i₁).support ∪ (dec.h₂ i₁ i₂).support := by
    rw [Tower.support]; apply subset_antisymm
    · refine union_subset subset_union_left (iUnion_subset fun b₂ => ?_)
      dsimp only [h_sub]; split_ifs with h2
      · exact subset_union_right
      · exact (((dec.r₂ i₁).tips b₂).trans (dec.r₂ i₁).nostrict).trans subset_union_left
    · refine union_subset subset_union_left ?_
      have h1 : (h_sub i₂).support = (dec.h₂ i₁ i₂).support := by simp [h_sub]
      rw [← h1]; exact (subset_iUnion (fun b₂ => (h_sub b₂).support) i₂).trans subset_union_right
  have hTsub_sub_h1 : T_sub.support ⊆ (dec.h₁ i₁).support :=
    hTsub_supp_eq.symm ▸ union_subset (s2p2_r2_sub_h1 dec i₁) (s2p2_h2_sub_h1 dec i₁ i₂)
  have hTsub_W : T_sub.support ⊆ T6₁.W :=
    hTsub_sub_h1.trans ((s2p2_h1_sub dec i₁).trans (subset_union_left.trans T6₁.base_sub))
  -- 2. `T6₁.Φ '' T_sub.support ⊆ Ω_star`:
  have hTsub_sub_Ω : T6₁.Φ '' T_sub.support ⊆ Ω_star := by
    rw [hΩ_eq]; rintro _ ⟨x, hxSub, rfl⟩
    have hxT : x ∈ T6₁.tower.support := s2p2_h1_sub dec i₁ (hTsub_sub_h1 hxSub)
    have hxU : T6₁.Φ x ∈ H5.U k := p1bStep3_t6_chart_sub_U T6₁ ⟨x, Or.inl hxT, rfl⟩
    refine ⟨p1bStep3_mixedChain_mono (Nat.zero_le 12) (by omega) (p1bStep3_mixedChain_of_mem_H5U T6₁ hxU), ?_⟩
    rintro ((hK | hF) | hG)
    · exact H5.U_sub_ext k hxU hK
    · rcases mem_iUnion.mp hF with ⟨l, hl⟩
      split_ifs at hl with hlk
      · exact hl
      · exact disjoint_left.mp (p1bStep3_t6_baseCarrier_pairwise_disjoint P1.T6₁ (Ne.symm hlk))
          (Or.inl ⟨x, Or.inl hxT, rfl⟩) hl
    · rcases mem_iUnion.mp hG with ⟨⟨l, s⟩, hgs⟩
      by_cases hlk : l = k
      · subst l
        have hx_base : T6₁.Φ x ∈ T6₁.baseCarrier := Or.inl ⟨x, Or.inl hxT, rfl⟩
        have hx_bdy : T6₁.Φ x ∈ range (P1.G7_pos k s).b.map := by
          by_contra hnb
          exact disjoint_left.mp (P1.G7_pos_open_own k s)
            ⟨p1bStep3_height2Grope_guardSet_subset_carrier _ _ hgs, hnb⟩ hx_base
        have hx_term : T6₁.Φ x ∈ T6₁.Φ '' (T6₁.tower.terminalBoundary s.1).support := by
          rw [← p1bStep3_height2Grope_guardSet_inter_bdy_eq (P1.G7_pos k s) (r_L k s)]
          exact ⟨hgs, hx_bdy⟩
        obtain ⟨y, hyTerm, hyEq⟩ := hx_term
        have hxy := T6₁.injective (T6₁.base_sub (Or.inl (T6₁.tower.outlet_subset s.1 hyTerm)))
          (T6₁.base_sub (Or.inl hxT)) hyEq
        rw [← hxy] at hxSub
        let sig := dec.terminalToSigma s.1
        have hsig_pos : dec.isPlus5 sig.1 = true := s.2
        have hy_st6 : y ∈ (dec.stage6 sig.1).interiorSupport := by
          have hs_eq : s.1 = dec.terminalToSigma.symm sig := (dec.terminalToSigma.symm_apply_apply s.1).symm
          have h1 : (T6₁.tower.terminalBoundary s.1).support = ((dec.stage6 sig.1).outletCircle sig.2).support := by
            rw [hs_eq, dec.terminalBoundary_symm sig.1 sig.2]
            have ha₆' : (Tower.attach (dec.stage6 sig.1) (dec.h₆ sig.1.1 sig.1.2.1 sig.1.2.2.1 sig.1.2.2.2.1 sig.1.2.2.2.2)).Admissible := by
              rcases sig.1 with ⟨b₁, b₂, b₃, b₄, b₅⟩
              exact dec.eq₆ b₁ b₂ b₃ b₄ b₅ ▸ (dec.eq₅ b₁ b₂ b₃ b₄ ▸ (dec.eq₄ b₁ b₂ b₃ ▸
                (dec.eq₃ b₁ b₂ ▸ (dec.eq₂ b₁ ▸ ha₁.sub b₁).sub b₂).sub b₃).sub b₄).sub b₅
            exact (ha₆'.entry sig.2).framedCircle_image_eq
          exact (dec.stage6 sig.1).tips sig.2 (h1 ▸ hyTerm)
        rcases hsig_eq : sig.1 with ⟨b₁, b₂, b₃, b₄, b₅⟩
        have hb₂_pos : dec.isPlus2 b₂ = true := by
          have he := congrArg dec.isPlus5 hsig_eq
          change dec.isPlus5 ⟨b₁, b₂, b₃, b₄, b₅⟩ = true
          exact he.symm.trans hsig_pos
        have hy_r6 : y ∈ (dec.r₆ b₁ b₂ b₃ b₄ b₅).interiorSupport := by
          dsimp only [SixLevelTowerDecomp.stage6] at hy_st6; rwa [hsig_eq] at hy_st6
        obtain ⟨_, _, hy_h2_sub, hy_h1_sub⟩ := s2p2_stage6_int_chain dec T6₁.admissible b₁ b₂ b₃ b₄ b₅
        by_cases hb₁ : b₁ = i₁
        · subst b₁
          have hb₂_ne : b₂ ≠ i₂ := fun h => by rw [h, hisPlus2_false] at hb₂_pos; cases hb₂_pos
          rw [hTsub_supp_eq] at hxSub
          rcases hxSub with hyR | hyH
          · exact disjoint_left.mp (ha₂.interior_disjoint b₂) (hy_h2_sub hy_r6) hyR
          · exact disjoint_left.mp (ha₂.sibling_interior_disjoint hb₂_ne) (hy_h2_sub hy_r6) hyH
        · exact disjoint_left.mp (ha₁.sibling_interior_disjoint hb₁) (hy_h1_sub hy_r6) (hTsub_sub_h1 hxSub)
      · exact disjoint_left.mp (P1.G7_pos_foreign_base l s k hlk)
          (p1bStep3_height2Grope_guardSet_subset_carrier _ _ hgs) (Or.inl ⟨x, Or.inl hxT, rfl⟩)
  -- 3. `K_rest_T2`, `K_rest_base_sub`, `K_keep` compactness & inclusions:
  have hKrestT2_cpt : IsCompact K_rest_T2 := by
    refine (dec.r₁.compact_support.union (isCompact_iUnion fun b₁ => ?_)).union (isCompact_iUnion fun b₂ => ?_)
    · split_ifs; exact isCompact_empty; exact (dec.h₁ b₁).compact_support
    · split_ifs; exact isCompact_empty; exact (dec.h₂ i₁ b₂).compact_support
  have hKrestT2_sub_T : K_rest_T2 ⊆ T6₁.tower.support := by
    refine union_subset (union_subset (s2p2_r1_sub dec) (iUnion_subset fun b₁ => ?_)) (iUnion_subset fun b₂ => ?_)
    · split_ifs; exact empty_subset _; exact s2p2_h1_sub dec b₁
    · split_ifs; exact empty_subset _; exact (s2p2_h2_sub_h1 dec i₁ b₂).trans (s2p2_h1_sub dec i₁)
  have hKrestT2_sub_KrestT : K_rest_T2 ⊆ T6₁.tower.support \ st.interiorSupport := by
    intro x hx; refine ⟨hKrestT2_sub_T hx, fun hxSt => ?_⟩
    rcases hx with (h1 | hs1) | hs2
    · exact disjoint_left.mp (ha₁.interior_disjoint i₁) (hst_i1 hxSt) h1
    · rcases mem_iUnion.mp hs1 with ⟨b₁, hm⟩
      by_cases hb₁ : b₁ = i₁
      · rw [ite_eq_left hb₁] at hm; exact hm
      · rw [ite_eq_right hb₁] at hm
        exact disjoint_left.mp (ha₁.sibling_interior_disjoint (Ne.symm hb₁)) (hst_i1 hxSt) hm
    · rcases mem_iUnion.mp hs2 with ⟨b₂, hm⟩
      by_cases hb₂ : b₂ = i₂
      · rw [ite_eq_left hb₂] at hm; exact hm
      · rw [ite_eq_right hb₂] at hm
        exact disjoint_left.mp (ha₂.sibling_interior_disjoint (Ne.symm hb₂)) (hst_i2 hxSt) hm
  have hKrestBase_cpt : IsCompact K_rest_base_sub :=
    ((hKrestT2_cpt.union T6₁.compactL).image_of_continuousOn
      (T6₁.smooth.continuousOn.mono ((union_subset_union_left _ hKrestT2_sub_T).trans T6₁.base_sub))).union
      (isCompact_range T6₁.collar.isEmbedding.continuous)
  have hKrestBase_sub_Zrod : K_rest_base_sub ⊆
      T6₁.Φ '' ((T6₁.tower.support \ st.interiorSupport) ∪ T6₁.L) ∪ range T6₁.collar.collarMap :=
    union_subset_union_left _ (image_mono (union_subset_union_left _ hKrestT2_sub_KrestT))
  have hKkeep_cpt : IsCompact K_keep :=
    hKrestBase_cpt.union ((dec.h₂ i₁ i₂).compact_support.image_of_continuousOn
      (T6₁.smooth.continuousOn.mono (((s2p2_h2_sub_h1 dec i₁ i₂).trans (s2p2_h1_sub dec i₁)).trans
        (subset_union_left.trans T6₁.base_sub))))
  have hKkeep_sub_base : K_keep ⊆ T6₁.baseCarrier :=
    union_subset (hKrestBase_sub_Zrod.trans (union_subset_union_left _ (image_mono (union_subset_union_left _ sdiff_subset))))
      ((image_mono (((s2p2_h2_sub_h1 dec i₁ i₂).trans (s2p2_h1_sub dec i₁)).trans subset_union_left)).trans subset_union_left)
  -- 4. `Disjoint (closure Z_ext) (T6₁.Φ '' p1bStep2_towerActiveAboveRoot T_sub)`:
  have hAout'_cpt : IsCompact A_out' :=
    (isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val)).isCompact.image C_rod.disc.core.continuous
  have hAct_sub_Tsub : p1bStep2_towerActiveAboveRoot T_sub ⊆ T_sub.support :=
    (s2p2_activeAboveRoot_sub_interior hTsub_adm).trans T_sub.nostrict
  have hAct_sub_h1_int : p1bStep2_towerActiveAboveRoot T_sub ⊆ (dec.h₁ i₁).interiorSupport := by
    intro x hx
    have hxT := s2p2_activeAboveRoot_sub_interior hTsub_adm hx
    rw [Tower.interiorSupport, hTsub_supp_eq] at hxT
    refine ⟨hTsub_sub_h1 (hTsub_supp_eq.symm ▸ hxT.1), ?_⟩
    rw [congrArg Tower.attachingBoundary (dec.eq₂ i₁)]; exact hxT.2
  have hZext_disj_act : Disjoint (closure (O_bdy ∪ OG.obstacleWExt ∪ K_rest_base_sub ∪ A_out'))
      (T6₁.Φ '' p1bStep2_towerActiveAboveRoot T_sub) := by
    have hcl_eq : closure (O_bdy ∪ OG.obstacleWExt ∪ K_rest_base_sub ∪ A_out') =
        closure O_bdy ∪ OG.obstacleWExt ∪ K_rest_base_sub ∪ A_out' := by
      simp only [closure_union, OG.isClosed_obstacleWExt.closure_eq, hKrestBase_cpt.isClosed.closure_eq,
        hAout'_cpt.isClosed.closure_eq]
    rw [hcl_eq, disjoint_left]
    rintro y (((hO | hObs) | hKr) | hAo) ⟨x, hxAct, rfl⟩
    · exact disjoint_left.mp hObdy_cl_disj_base hO
        (Or.inl ⟨x, Or.inl (s2p2_h1_sub dec i₁ (hTsub_sub_h1 (hAct_sub_Tsub hxAct))), rfl⟩)
    · exact H5.U_sub_ext k (p1bStep3_t6_chart_sub_U T6₁ ⟨x, Or.inl (s2p2_h1_sub dec i₁ (hTsub_sub_h1 (hAct_sub_Tsub hxAct))), rfl⟩) hObs
    · rcases hKr with ⟨z, hzK | hzL, hzEq⟩ | hzC
      · have hzx := T6₁.injective (T6₁.base_sub (Or.inl (hKrestT2_sub_T hzK))) (hTsub_W (hAct_sub_Tsub hxAct)) hzEq
        rw [← hzx] at hxAct
        rcases hzK with (h1 | hs1) | hs2
        · exact disjoint_left.mp (ha₁.interior_disjoint i₁) (hAct_sub_h1_int hxAct) h1
        · rcases mem_iUnion.mp hs1 with ⟨b₁, hm⟩
          by_cases hb₁ : b₁ = i₁
          · rw [ite_eq_left hb₁] at hm; exact hm
          · rw [ite_eq_right hb₁] at hm
            exact disjoint_left.mp (ha₁.sibling_interior_disjoint (Ne.symm hb₁)) (hAct_sub_h1_int hxAct) hm
        · rcases mem_iUnion.mp hs2 with ⟨b₂, hm⟩
          by_cases hb₂ : b₂ = i₂
          · rw [ite_eq_left hb₂] at hm; exact hm
          · rw [ite_eq_right hb₂] at hm
            rw [p1bStep2_towerActiveAboveRoot] at hxAct
            rcases hxAct with hxCh | hxCap
            · rcases mem_iUnion.mp hxCh with ⟨c₂, hc₂⟩
              dsimp only [h_sub] at hc₂
              by_cases hc : c₂ = i₂
              · subst c₂; rw [ite_eq_left rfl] at hc₂
                rcases hc₂ with hc_top | hc_rec
                · cases hdec3 : dec.h₂ i₁ i₂ with
                  | terminal _ => rw [hdec3] at hc_top; exact hc_top
                  | attach r_3 h_3 =>
                    rw [hdec3] at hc_top
                    rcases hc_top with ⟨u, hu, rfl⟩ | hseam
                    · have h1 : r_3.surface.parametrization u ∈ (dec.h₂ i₁ i₂).interiorSupport := by
                        rw [hdec3]; exact Tower.stageInterior_subset h_3 (Or.inl ((r_3.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hu.1)))
                      exact disjoint_left.mp (ha₂.sibling_interior_disjoint (Ne.symm hb₂)) h1 hm
                    · rw [mem_singleton_iff] at hseam
                      have hout : z ∈ ((dec.r₂ i₁).outletCircle i₂).support := by
                        rw [hseam, ((dec.r₂ i₁).outletCircle i₂).image_eq_range_circle]
                        exact ⟨p1bStep2_unitI, by rw [TowerStage.outletCircle, (dec.r₂ i₁).surface.circle_outgoingBoundary i₂.1]; rfl⟩
                      have hct : z ∈ (dec.h₂ i₁ b₂).attachingBoundary.support :=
                        (ha₂.contact b₂) ▸ ⟨((dec.r₂ i₁).tips i₂ hout |> (dec.r₂ i₁).nostrict), hm⟩
                      rw [(ha₂.entry b₂).framedCircle_image_eq] at hct
                      rw [hseam] at hct
                      exact p1bStep2_generatingCircle_I_not_mem_other_outlet (dec.r₂ i₁).surface
                        (fun h => hb₂ (Subtype.ext h.symm)) hct
                · exact disjoint_left.mp (ha₂.sibling_interior_disjoint (Ne.symm hb₂))
                    (s2p2_activeAboveRoot_sub_interior (ha₂.sub i₂) hc_rec) hm
              · rw [ite_eq_right hc] at hc₂
                simp [p1bStep2_towerActiveAboveRoot] at hc₂
            · simp at hxCap
      · exact disjoint_left.mp (P1.collar_L_shrunk₁ k dec i₁) (Or.inr ⟨z, hzL, hzEq⟩)
          ⟨x, hTsub_sub_h1 (hAct_sub_Tsub hxAct), rfl⟩
      · exact disjoint_left.mp (P1.collar_L_shrunk₁ k dec i₁) (Or.inl hzC)
          ⟨x, hTsub_sub_h1 (hAct_sub_Tsub hxAct), rfl⟩
    · rcases hAo with ⟨w, hw, hwEq⟩
      have hw' : r_in' ≤ ‖w.1‖ := hw
      by_cases hwlt : ‖w.1‖ < 1
      · exact hCrod_outer_disj_base w.1 (hrin_le_rin'.trans hw') hwlt
          (by rw [discCoreMap4D_eq_core C_rod.disc w, hwEq]
              exact Or.inl ⟨x, Or.inl (s2p2_h1_sub dec i₁ (hTsub_sub_h1 (hAct_sub_Tsub hxAct))), rfl⟩)
      · obtain ⟨y, hyG, hyEq⟩ := hCrod_bdy_mem w (le_antisymm (mem_closedBall_zero_iff.mp w.2) (le_of_not_gt hwlt))
        have hyx := T6₁.injective (T6₁.base_sub (Or.inl (hgtw_sub_T1 hyG))) (hTsub_W (hAct_sub_Tsub hxAct))
          (hyEq.symm.trans hwEq)
        let t_sub6 : (dec.h₅ i₁ i₂ i₃ i₄ i₅).Terminal :=
          Equiv.cast (congrArg Tower.Terminal (dec.eq₆ i₁ i₂ i₃ i₄ i₅)).symm
            ⟨o, Equiv.cast (congrArg Tower.Terminal (dec.leaf₆ i₁ i₂ i₃ i₄ i₅ o)).symm PUnit.unit⟩
        let t_sub5 : (dec.h₄ i₁ i₂ i₃ i₄).Terminal :=
          Equiv.cast (congrArg Tower.Terminal (dec.eq₅ i₁ i₂ i₃ i₄)).symm ⟨i₅, t_sub6⟩
        let t_sub4 : (dec.h₃ i₁ i₂ i₃).Terminal :=
          Equiv.cast (congrArg Tower.Terminal (dec.eq₄ i₁ i₂ i₃)).symm ⟨i₄, t_sub5⟩
        let t_sub3 : (dec.h₂ i₁ i₂).Terminal :=
          Equiv.cast (congrArg Tower.Terminal (dec.eq₃ i₁ i₂)).symm ⟨i₃, t_sub4⟩
        let t_sub : T_sub.Terminal :=
          ⟨i₂, Equiv.cast (congrArg Tower.Terminal (show h_sub i₂ = dec.h₂ i₁ i₂ by simp [h_sub])).symm t_sub3⟩
        have ht_sub_supp : (T_sub.terminalBoundary t_sub).support = g_tw.support := by
          have hcast_b : ∀ {T₁ T₂ : Tower} (e : T₁ = T₂) (u : T₂.Terminal),
              T₁.terminalBoundary (Equiv.cast (congrArg Tower.Terminal e).symm u) = T₂.terminalBoundary u := by
            rintro _ _ rfl _; rfl
          change ((h_sub i₂).terminalBoundary _).support = g_tw.support
          rw [hcast_b (show h_sub i₂ = dec.h₂ i₁ i₂ by simp [h_sub]) t_sub3]
          rw [hcast_b (dec.eq₃ i₁ i₂) ⟨i₃, t_sub4⟩]
          change ((dec.h₃ i₁ i₂ i₃).terminalBoundary t_sub4).support = g_tw.support
          rw [hcast_b (dec.eq₄ i₁ i₂ i₃) ⟨i₄, t_sub5⟩]
          change ((dec.h₄ i₁ i₂ i₃ i₄).terminalBoundary t_sub5).support = g_tw.support
          rw [hcast_b (dec.eq₅ i₁ i₂ i₃ i₄) ⟨i₅, t_sub6⟩]
          change ((dec.h₅ i₁ i₂ i₃ i₄ i₅).terminalBoundary t_sub6).support = g_tw.support
          rw [hcast_b (dec.eq₆ i₁ i₂ i₃ i₄ i₅) ⟨o, _⟩]
          change ((dec.h₆ i₁ i₂ i₃ i₄ i₅ o).terminalBoundary _).support = g_tw.support
          rw [hcast_b (dec.leaf₆ i₁ i₂ i₃ i₄ i₅ o) PUnit.unit]
          change (dec.h₆ i₁ i₂ i₃ i₄ i₅ o).attachingBoundary.support = g_tw.support
          rw [(ha₆.entry o).framedCircle_image_eq]
          have h1 := p1bStep3_stage6_outletCircle_eq_outgoing dec ⟨i₁, i₂, i₃, i₄, i₅⟩ o
          dsimp only [SixLevelTowerDecomp.stage6] at h1
          rw [h1, hg_eq]
        exact disjoint_left.mp (p1bStep2_terminalBoundary_disj_activeAboveRoot hTsub_adm t_sub)
          (ht_sub_supp.symm ▸ hyG) (hyx ▸ hxAct)
  -- 5. `P1BStep2GoodTowerHits P.orient C_in T_sub T6₁.Φ`:
  have hGood_Tsub : P1BStep2GoodTowerHits P.orient C_in T_sub T6₁.Φ := by
    have hdisj_of_Krest {A : Set complexTwoSpace} (hA : A ⊆ T6₁.tower.support \ st.interiorSupport) :
        Disjoint (range C_in.disc.core) (T6₁.Φ '' A) :=
      hCin_disj_Zrod.mono_right ((image_mono (hA.trans subset_union_left)).trans subset_union_left)
    have hKrest_all : ∀ {A : Set complexTwoSpace}, A ⊆ T6₁.tower.support → Disjoint st.interiorSupport A →
        A ⊆ T6₁.tower.support \ st.interiorSupport := fun hsub hd _ hx => ⟨hsub hx, fun hs => disjoint_left.mp hd hs hx⟩
    have hh2_sub_T := (s2p2_h2_sub_h1 dec i₁ i₂).trans (s2p2_h1_sub dec i₁)
    have hh3_sub_T := (s2p2_h3_sub_h2 dec i₁ i₂ i₃).trans hh2_sub_T
    have hh4_sub_T := (s2p2_h4_sub_h3 dec i₁ i₂ i₃ i₄).trans hh3_sub_T
    have hGood_h5 : P1BStep2GoodTowerHits P.orient C_in (dec.h₅ i₁ i₂ i₃ i₄ i₅) T6₁.Φ := by
      rw [dec.eq₆ i₁ i₂ i₃ i₄ i₅]
      refine ⟨hGood_st_in, fun _ q hq => s2p2_goodSurfaceHits_of_disjoint P.orient C_in _ T6₁.Φ ?_, fun o' => ?_⟩
      · rw [disjoint_left]; rintro _ ⟨u, rfl⟩ hmem
        obtain ⟨hlt, hpt⟩ := hCin_core_pt u
        rw [hpt] at hmem
        exact disjoint_left.mp (hCrod_caps q hq)
          ⟨⟨r_in' • u.1, mem_closedBall_zero_iff.mpr hlt.le⟩, hlt, rfl⟩ hmem
      · rw [dec.leaf₆ i₁ i₂ i₃ i₄ i₅ o']
        change Disjoint (range C_in.disc.core) (T6₁.Φ '' (dec.h₆ i₁ i₂ i₃ i₄ i₅ o').attachingBoundary.support)
        rw [(ha₆.entry o').framedCircle_image_eq]
        exact cdxS2P2_goodHits_disjoint_outlet P.orient C_in st
          (T6₁.injective.mono hst_W) hGood_st_in o'
    have hGood_h4 : P1BStep2GoodTowerHits P.orient C_in (dec.h₄ i₁ i₂ i₃ i₄) T6₁.Φ := by
      rw [dec.eq₅ i₁ i₂ i₃ i₄]
      refine ⟨s2p2_goodSurfaceHits_of_disjoint P.orient C_in _ T6₁.Φ
          (hdisj_of_Krest (hKrest_all (((dec.r₅ i₁ i₂ i₃ i₄).body.trans (s2p2_r5_sub_h4 dec i₁ i₂ i₃ i₄)).trans hh4_sub_T)
            ((ha₅.interior_disjoint i₅).mono hst_int.subset (dec.r₅ i₁ i₂ i₃ i₄).body))),
        (fun h => by cases h), fun b₅ => ?_⟩
      by_cases h5 : b₅ = i₅
      · subst b₅; exact hGood_h5
      · exact s2p2_goodTowerHits_of_disjoint P.orient C_in _ T6₁.Φ
          (hdisj_of_Krest (hKrest_all ((s2p2_h5_sub_h4 dec i₁ i₂ i₃ i₄ b₅).trans hh4_sub_T)
            ((ha₅.sibling_interior_disjoint (Ne.symm h5)).mono_left hst_int.subset)))
    have hGood_h3 : P1BStep2GoodTowerHits P.orient C_in (dec.h₃ i₁ i₂ i₃) T6₁.Φ := by
      rw [dec.eq₄ i₁ i₂ i₃]
      refine ⟨s2p2_goodSurfaceHits_of_disjoint P.orient C_in _ T6₁.Φ
          (hdisj_of_Krest (hKrest_all (((dec.r₄ i₁ i₂ i₃).body.trans (s2p2_r4_sub_h3 dec i₁ i₂ i₃)).trans hh3_sub_T)
            ((ha₄.interior_disjoint i₄).mono hst_i4 (dec.r₄ i₁ i₂ i₃).body))),
        (fun h => by cases h), fun b₄ => ?_⟩
      by_cases h4 : b₄ = i₄
      · subst b₄; exact hGood_h4
      · exact s2p2_goodTowerHits_of_disjoint P.orient C_in _ T6₁.Φ
          (hdisj_of_Krest (hKrest_all ((s2p2_h4_sub_h3 dec i₁ i₂ i₃ b₄).trans hh3_sub_T)
            ((ha₄.sibling_interior_disjoint (Ne.symm h4)).mono_left hst_i4)))
    have hGood_h2 : P1BStep2GoodTowerHits P.orient C_in (dec.h₂ i₁ i₂) T6₁.Φ := by
      rw [dec.eq₃ i₁ i₂]
      refine ⟨s2p2_goodSurfaceHits_of_disjoint P.orient C_in _ T6₁.Φ
          (hdisj_of_Krest (hKrest_all (((dec.r₃ i₁ i₂).body.trans (s2p2_r3_sub_h2 dec i₁ i₂)).trans hh2_sub_T)
            ((ha₃.interior_disjoint i₃).mono hst_i3 (dec.r₃ i₁ i₂).body))),
        (fun h => by cases h), fun b₃ => ?_⟩
      by_cases h3 : b₃ = i₃
      · subst b₃; exact hGood_h3
      · exact s2p2_goodTowerHits_of_disjoint P.orient C_in _ T6₁.Φ
          (hdisj_of_Krest (hKrest_all ((s2p2_h3_sub_h2 dec i₁ i₂ b₃).trans hh2_sub_T)
            ((ha₃.sibling_interior_disjoint (Ne.symm h3)).mono_left hst_i3)))
    refine ⟨s2p2_goodSurfaceHits_of_disjoint P.orient C_in _ T6₁.Φ
        (hdisj_of_Krest (hKrest_all (((dec.r₂ i₁).body.trans (s2p2_r2_sub_h1 dec i₁)).trans (s2p2_h1_sub dec i₁))
          ((ha₂.interior_disjoint i₂).mono hst_i2 (dec.r₂ i₁).body))),
      (fun h => by cases h), fun b₂ => ?_⟩
    dsimp only [h_sub]; split_ifs with h2
    · exact hGood_h2
    · exact hdisj_of_Krest (hKrest_all ((((dec.r₂ i₁).tips b₂).trans (dec.r₂ i₁).nostrict).trans
        ((s2p2_r2_sub_h1 dec i₁).trans (s2p2_h1_sub dec i₁)))
        ((ha₂.interior_disjoint i₂).mono hst_i2 (((dec.r₂ i₁).tips b₂).trans (dec.r₂ i₁).nostrict)))
  -- 6. `Disjoint K_keep R₂_reg` & `T6₁.baseCarrier ⊆ K_keep ∪ T6₁.Φ '' (dec.r₂ i₁).surface.image`:
  have hKkeep_disj_R₂ : Disjoint K_keep R₂_reg := by
    rw [disjoint_left]; intro y hyK ⟨_, ⟨x, hxReg, rfl⟩, hyEq⟩
    have hxR2_int : (dec.r₂ i₁).surface.parametrization x ∈ (dec.r₂ i₁).interiorSupport :=
      Or.inl ((dec.r₂ i₁).surface.interiorImage_eq_image ▸ mem_image_of_mem _ hxReg.1)
    have hxH1_int : (dec.r₂ i₁).surface.parametrization x ∈ (dec.h₁ i₁).interiorSupport := by
      rw [congrArg Tower.interiorSupport (dec.eq₂ i₁)]; exact Tower.stageInterior_subset (dec.h₂ i₁) hxR2_int
    have hxR2_W : (dec.r₂ i₁).surface.parametrization x ∈ T6₁.W :=
      T6₁.base_sub (Or.inl (s2p2_h1_sub dec i₁ (s2p2_r2_sub_h1 dec i₁ ((dec.r₂ i₁).nostrict hxR2_int))))
    have hdisj_h2 (b₂ : (dec.r₂ i₁).Outlet) (z : complexTwoSpace) (hz : z ∈ (dec.h₂ i₁ b₂).support)
        (hzEq : T6₁.Φ z = T6₁.Φ ((dec.r₂ i₁).surface.parametrization x)) : False := by
      have hzx := T6₁.injective (T6₁.base_sub (Or.inl (s2p2_h1_sub dec i₁ (s2p2_h2_sub_h1 dec i₁ b₂ hz)))) hxR2_W hzEq
      have hct : (dec.r₂ i₁).surface.parametrization x ∈ (dec.h₂ i₁ b₂).attachingBoundary.support :=
        (ha₂.contact b₂) ▸ ⟨(dec.r₂ i₁).nostrict hxR2_int, hzx ▸ hz⟩
      rw [(ha₂.entry b₂).framedCircle_image_eq, ((dec.r₂ i₁).outletCircle b₂).image_eq_range_circle] at hct
      obtain ⟨v, hv⟩ := hct
      have hv_eq : (dec.r₂ i₁).surface.parametrization ((dec.r₂ i₁).surface.sites.generatingCircle b₂.1.1.1 b₂.1.2 v) =
          (dec.r₂ i₁).surface.parametrization x := by
        rw [← hv, TowerStage.outletCircle, (dec.r₂ i₁).surface.circle_outgoingBoundary b₂.1]; rfl
      have hux := (dec.r₂ i₁).surface.embeddingOn_parametrization.injOn
        ((dec.r₂ i₁).surface.sites.axisCircles_subset_interior
          ((dec.r₂ i₁).surface.sites.generatingCircle_axisCircles b₂.1.1.2 b₂.1.2 v)).1 hxReg.1.1 hv_eq
      exact hxReg.2 (hux ▸ (dec.r₂ i₁).surface.sites.generatingCircle_axisCircles b₂.1.1.2 b₂.1.2 v)
    rcases hyK with (⟨z, hzK | hzL, hzEq⟩ | hzC) | ⟨z, hzH2, hzEq⟩
    · have hzx := T6₁.injective (T6₁.base_sub (Or.inl (hKrestT2_sub_T hzK))) hxR2_W (hzEq.trans hyEq.symm)
      rcases hzK with (h1 | hs1) | hs2
      · exact disjoint_left.mp (ha₁.interior_disjoint i₁) hxH1_int (hzx ▸ h1)
      · rcases mem_iUnion.mp hs1 with ⟨b₁, hm⟩
        by_cases hb₁ : b₁ = i₁
        · rw [ite_eq_left hb₁] at hm; exact hm
        · rw [ite_eq_right hb₁] at hm
          exact disjoint_left.mp (ha₁.sibling_interior_disjoint (Ne.symm hb₁)) hxH1_int (hzx ▸ hm)
      · rcases mem_iUnion.mp hs2 with ⟨b₂, hm⟩
        by_cases hb₂ : b₂ = i₂
        · rw [ite_eq_left hb₂] at hm; exact hm
        · rw [ite_eq_right hb₂] at hm
          exact hdisj_h2 b₂ z hm (hzEq.trans hyEq.symm)
    · exact disjoint_left.mp (P1.collar_L_shrunk₁ k dec i₁) (Or.inr ⟨z, hzL, hzEq⟩)
        (hyEq ▸ ⟨_, s2p2_r2_sub_h1 dec i₁ ((dec.r₂ i₁).nostrict hxR2_int), rfl⟩)
    · exact disjoint_left.mp (P1.collar_L_shrunk₁ k dec i₁) (Or.inl hzC)
        (hyEq ▸ ⟨_, s2p2_r2_sub_h1 dec i₁ ((dec.r₂ i₁).nostrict hxR2_int), rfl⟩)
    · exact hdisj_h2 i₂ z hzH2 (hzEq.trans hyEq.symm)
  have hBase_cov : T6₁.baseCarrier ⊆ K_keep ∪ T6₁.Φ '' (dec.r₂ i₁).surface.image := by
    rintro y (⟨z, hzT | hzL, hzEq⟩ | hzC)
    · rw [congrArg Tower.support dec.eq₁, Tower.support] at hzT
      rcases hzT with h1 | hx1
      · exact Or.inl (Or.inl (Or.inl ⟨z, Or.inl (Or.inl (Or.inl h1)), hzEq⟩))
      · rcases mem_iUnion.mp hx1 with ⟨b₁, hb₁⟩
        by_cases h1 : b₁ = i₁
        · subst b₁; rw [congrArg Tower.support (dec.eq₂ i₁), Tower.support] at hb₁
          rcases hb₁ with h2 | hx2
          · exact Or.inr ⟨z, hr2_surf_eq ▸ h2, hzEq⟩
          · rcases mem_iUnion.mp hx2 with ⟨b₂, hb₂⟩
            by_cases h2 : b₂ = i₂
            · subst b₂; exact Or.inl (Or.inr ⟨z, hb₂, hzEq⟩)
            · exact Or.inl (Or.inl (Or.inl ⟨z, Or.inl (Or.inr (mem_iUnion.mpr ⟨b₂, by rwa [ite_eq_right h2]⟩)), hzEq⟩))
        · exact Or.inl (Or.inl (Or.inl ⟨z, Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨b₁, by rwa [ite_eq_right h1]⟩))), hzEq⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨z, Or.inr hzL, hzEq⟩))
    · exact Or.inl (Or.inl (Or.inr hzC))
  exact ⟨hTsub_adm, hTsub_supp_eq, hTsub_W, hTsub_sub_Ω, hKrestBase_cpt, hKrestBase_sub_Zrod,
    hKkeep_cpt, hKkeep_sub_base, hZext_disj_act, hGood_Tsub, hKkeep_disj_R₂, hBase_cov⟩


end S2P2Close
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxS2P2_subtower_build_and_goodHits
