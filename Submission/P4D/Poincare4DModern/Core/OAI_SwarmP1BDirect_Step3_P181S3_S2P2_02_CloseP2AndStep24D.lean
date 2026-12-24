import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S2P2_01_SubtowerAndSplice4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S2P1_03_CloseEmbeddedP1AndStep2K1_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — UNCONDITIONAL CLOSURE OF BKKPR PROP. 18.1 STEP 2 (`k = 0`)
(`OAI_SwarmP1BDirect_Step3_P181S3_S2P2_02_CloseP2AndStep24D`)

Unconditionally proves:
1. **`p1bStep3_p181s3_step2_close_P2 : P1BStep3Step2_P2_SpliceClearFinalizeOnTwisted`**
   (Phase B on twisted `T6₂`: Rodrigues splice → inner restriction at `r_in'` off `S_clean` →
   push-down on the single-branch `(-)`-side subtower `T_sub` → sign-preserving paired `r₂`-clearing
   in open room `Ω_star \ A_out'` → inner gluing → angle-lift transfer → `SwarmLevel4OutletDisk`),
2. **`p1bStep3_p181s3_step2_uncond : P1BStep3Prop181_Step2_MinusFillsG7`**
   (UNCONDITIONAL `k = 0` closure of BKKPR Prop. 18.1 Step 2, combining compiled
   `Step3_P181S3_S2P1_03_CloseEmbeddedP1AndStep2K1_4D.p1bStep3_p181s3_step2_of_P2_only` with
   `p1bStep3_p181s3_step2_close_P2`!).

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real Classical

section S2P2Close

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-! ## Section 1 — Single-Branch `(-)`-Side Stage-2 Subtower, Clearances & `GoodTowerHits` -/

set_option maxHeartbeats 1600000 in
private lemma s2p2_subtower_build_and_goodHits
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
    {r_in r_in' : ℝ} (hrin_le_rin' : r_in ≤ r_in') (hrin'_pos : 0 < r_in') (hrin'_lt1 : r_in' < 1)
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
      · exact Filter.EventuallyEq.rfl
    · dsimp only [h_sub]; split_ifs with h2
      · exact ha₂.interior_disjoint i₂
      · simp [Tower.interiorSupport, Tower.support]
    · dsimp only [h_sub]; split_ifs with ha hb
      · exact (hab (ha.trans hb.symm)).elim
      · simp [Tower.interiorSupport, Tower.support]
      · simp [Tower.interiorSupport, Tower.support]
      · simp [Tower.interiorSupport, Tower.support]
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
        have hb₂_pos : dec.isPlus2 b₂ = true := by rw [hsig_eq] at hsig_pos; exact hsig_pos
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
                      exact p1bStep2_generatingCircle_I_not_mem_other_outlet (dec.r₂ i₁).surface
                        (fun h => hb₂ (Subtype.ext h.symm)) (hseam ▸ hct)
                · exact disjoint_left.mp (ha₂.sibling_interior_disjoint (Ne.symm hb₂))
                    (s2p2_activeAboveRoot_sub_interior (ha₂.sub i₂) hc_rec) hm
              · rw [ite_eq_right hc] at hc₂
                rcases hc₂ with h1 | h2
                · exact h1
                · exact h2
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
          have hcast_att : ∀ {T : Tower} {m : StageType} {r : TowerStage m} {h : r.Outlet → Tower}
              (e : T = Tower.attach r h) (i : r.Outlet) (u : (h i).Terminal),
              T.terminalBoundary (Equiv.cast (congrArg Tower.Terminal e).symm ⟨i, u⟩) =
                (h i).terminalBoundary u := by
            rintro _ _ _ _ rfl _ _; rfl
          change ((h_sub i₂).terminalBoundary _).support = g_tw.support
          rw [hcast_b (show h_sub i₂ = dec.h₂ i₁ i₂ by simp [h_sub]) t_sub3,
            hcast_att (dec.eq₃ i₁ i₂) i₃ t_sub4,
            hcast_att (dec.eq₄ i₁ i₂ i₃) i₄ t_sub5,
            hcast_att (dec.eq₅ i₁ i₂ i₃ i₄) i₅ t_sub6,
            hcast_att (dec.eq₆ i₁ i₂ i₃ i₄ i₅) o _,
            hcast_b (dec.leaf₆ i₁ i₂ i₃ i₄ i₅ o) PUnit.unit]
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
        rw [(ha₆.entry o').framedCircle_image_eq, disjoint_left]
        rintro _ ⟨u, rfl⟩ ⟨y, hyO, hyEq⟩
        have hyS : y ∈ st.surface.image :=
          s2p2_surf_int_sub_image st.surface (st.surface.outgoingBoundary_subset_interior o'.1 hyO)
        obtain ⟨_, _, x, hx_reg, hx_eq, _⟩ := hGood_st_in.2 u ⟨y, hyS, hyEq⟩
        rw [(st.outletCircle o').image_eq_range_circle] at hyO
        obtain ⟨v, hv⟩ := hyO
        have hxy := T6₁.injective (hst_W (st.body (mem_image_of_mem _ hx_reg.1.1))) (hst_W (st.body hyS)) (hx_eq.trans hyEq.symm)
        have hv_eq : st.surface.parametrization (st.surface.sites.generatingCircle o'.1.1.1 o'.1.2 v) = y := by
          rw [← hv, TowerStage.outletCircle, st.surface.circle_outgoingBoundary o'.1]; rfl
        have hux := st.surface.embeddingOn_parametrization.injOn hx_reg.1.1
          (st.surface.sites.axisCircles_subset_interior (st.surface.sites.generatingCircle_axisCircles o'.1.1.2 o'.1.2 v)).1
          (hxy.trans hv_eq.symm)
        exact hx_reg.2 (hux ▸ st.surface.sites.generatingCircle_axisCircles o'.1.1.2 o'.1.2 v)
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

/-! ## Section 2 — Push-Down, Sign-Preserving Paired `r₂`-Clear, Glue & Outlet-Disk Finalization -/

set_option maxHeartbeats 1600000 in
private lemma s2p2_pushdown_clear_glue_finalize
    (P1 : P1BStep3Prop181Step1Data D H5)
    (r_L : ∀ k s, GropeLeafCapIndex (P1.G7_pos k s).grope → ℝ)
    (k : OG.κ) (T6_tw : P1BDirectRerootedSixLevel D H5.U k)
    (hCol_eq : T6_tw.collar.collarMap = (P1.T6₁ k).collar.collarMap)
    (hBase_eq : T6_tw.baseCarrier = (P1.T6₁ k).baseCarrier)
    (i₁ : (P1.dec₁ k).r₁.Outlet) (i₂ : ((P1.dec₁ k).r₂ i₁).Outlet)
    (i₃ : ((P1.dec₁ k).r₃ i₁ i₂).Outlet) (i₄ : ((P1.dec₁ k).r₄ i₁ i₂ i₃).Outlet)
    (i₅ : ((P1.dec₁ k).r₅ i₁ i₂ i₃ i₄).Outlet)
    (o : ((P1.dec₁ k).r₆ i₁ i₂ i₃ i₄ i₅).Outlet)
    (t' : T6_tw.tower.Terminal)
    (ht'_bdy : T6_tw.tower.terminalBoundary t' =
      ((P1.dec₁ k).r₆ i₁ i₂ i₃ i₄ i₅).surface.outgoingBoundary (o.1.1, .second))
    {Ω_star : Set M} (hΩ_o : IsOpen Ω_star) (hΩ_obs : Disjoint Ω_star OG.obstacleWExt)
    (hΩ_eq : Ω_star = {x : M | P1BStep3MixedChain r ε 12 40 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)} \
      (OG.obstacleWExt ∪ (⋃ l : OG.κ, if l = k then ∅ else (P1.T6₁ l).baseCarrier) ∪
        ⋃ a : Σ l : OG.κ, {s : (P1.T6₁ l).tower.Terminal // (P1.dec₁ l).isPlusTerminal s = true},
          p1bStep3_height2Grope_guardSet (P1.G7_pos a.1 a.2) (r_L a.1 a.2)))
    {U_col : Set Euc4} {V_col : Set M} {Φ_inv : M → Euc4} {d_c R_c ε_c : ℝ}
    (hUcol_o : IsOpen U_col) (hVcol_o : IsOpen V_col)
    (hε_c0 : 0 < ε_c)
    (hAnn_U : {q : Euc4 | d_c < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R_c ∧
      ‖(euc4ToEuc2Prod q).2‖ < ε_c} ⊆ U_col)
    (hΨ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
      (T6_tw.Φ ∘ (T6_tw.tower.terminalBoundary t').chart ∘ complexTwoToEuc4CLE_A8.symm) U_col)
    (hΨ_bij : ∀ q ∈ U_col, Function.Bijective (fderiv ℝ
      (chartAt Euc4 ((T6_tw.Φ ∘ (T6_tw.tower.terminalBoundary t').chart ∘ complexTwoToEuc4CLE_A8.symm) q) ∘
        (T6_tw.Φ ∘ (T6_tw.tower.terminalBoundary t').chart ∘ complexTwoToEuc4CLE_A8.symm)) q))
    (hΨ_maps : MapsTo (T6_tw.Φ ∘ (T6_tw.tower.terminalBoundary t').chart ∘ complexTwoToEuc4CLE_A8.symm) U_col V_col)
    (hΦinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_inv V_col)
    (hΦ_left : ∀ q ∈ U_col, Φ_inv ((T6_tw.Φ ∘ (T6_tw.tower.terminalBoundary t').chart ∘ complexTwoToEuc4CLE_A8.symm) q) = q)
    (hΦ_right : ∀ y ∈ V_col, (T6_tw.Φ ∘ (T6_tw.tower.terminalBoundary t').chart ∘ complexTwoToEuc4CLE_A8.symm) (Φ_inv y) = y)
    {b_rod b_in : FramedDiskBoundary M OG.obstacleWExt}
    (C_rod : SmoothCap4D b_rod) (C_in : SmoothCap4D b_in)
    {d_t r_in r_in' R_t ρ_t : ℝ} {θ : Euc2 → ℝ}
    (hdc_dt : d_c ≤ d_t) (hdt0 : 0 < d_t) (hrin_le_rin' : r_in ≤ r_in')
    (hdt_rin' : d_t < r_in') (hrin'_pos : 0 < r_in') (hrin'_lt1 : r_in' < 1)
    (h1Rt : 1 < R_t) (hRt_Rc : R_t ≤ R_c) (hρt0 : 0 < ρ_t) (hρt1 : ρ_t ≤ 1)
    (hCrod_Ω : range C_rod.disc.framing ⊆ Ω_star)
    (hCrod_col : ∀ u : Euc2, d_t < ‖u‖ → ‖u‖ < R_t →
      C_rod.disc.extMap (euc2ProdToEuc4 (u, 0)) =
        (T6_tw.Φ ∘ (T6_tw.tower.terminalBoundary t').chart ∘ complexTwoToEuc4CLE_A8.symm) (euc2ProdToEuc4 (u, 0)))
    (hCrod_reg : ∀ u : Euc2, d_t < ‖u‖ → ‖u‖ < R_t →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (C_rod.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘
        C_rod.disc.extMap) (euc2ProdToEuc4 (u, 0))))
    (hCrod_det : ∀ u : Euc2, d_t < ‖u‖ → ‖u‖ < R_t →
      0 < LinearMap.det (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ C_rod.disc.extMap) (euc2ProdToEuc4 (u, 0)))).toLinearMap)
    (hθ_cd : ContDiffOn ℝ ∞ θ {u : Euc2 | d_t < ‖u‖ ∧ ‖u‖ < R_t})
    (hθ_trig : ∀ u : Euc2, d_t < ‖u‖ → ‖u‖ < R_t →
      let A := normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ C_rod.disc.extMap) (euc2ProdToEuc4 (u, 0)))
      Real.cos (θ u) = A (euc2BasisFun 0) 0 / Real.sqrt ((A (euc2BasisFun 0) 0) ^ 2 + (A (euc2BasisFun 0) 1) ^ 2) ∧
      Real.sin (θ u) = A (euc2BasisFun 0) 1 / Real.sqrt ((A (euc2BasisFun 0) 0) ^ 2 + (A (euc2BasisFun 0) 1) ^ 2))
    (hRaw_inj : InjOn (fun u : Euc2 => (T6_tw.Φ ∘ (T6_tw.tower.terminalBoundary t').chart ∘ complexTwoToEuc4CLE_A8.symm)
      (euc2ProdToEuc4 (u, 0))) {u : Euc2 | d_t < ‖u‖ ∧ ‖u‖ < R_t})
    (hCrod_outer_disj_base : ∀ u : Euc2, r_in ≤ ‖u‖ → ‖u‖ < 1 → discCoreMap4D C_rod.disc u ∉ (P1.T6₁ k).baseCarrier)
    (hCrod_bdy_mem : ∀ w : ClosedD2, ‖w.1‖ = 1 →
      ∃ y ∈ (T6_tw.tower.terminalBoundary t').support, C_rod.disc.core w = (P1.T6₁ k).Φ y)
    (hgtw_disj_r2 : Disjoint (T6_tw.tower.terminalBoundary t').support ((P1.dec₁ k).r₂ i₁).surface.image)
    (hAout'_cpt : IsCompact (C_rod.disc.core '' {w : ClosedD2 | r_in' ≤ ‖w.1‖}))
    (hAout'_disj_S : Disjoint (C_rod.disc.core '' {w : ClosedD2 | r_in' ≤ ‖w.1‖}) (P1.S_clean k i₁).closedCarrier)
    (hCin_ext : ∀ z : Euc4, C_in.disc.extMap z =
      C_rod.disc.extMap (euc2ProdToEuc4 (r_in' • (euc4ToEuc2Prod z).1, ρ_t • (euc4ToEuc2Prod z).2)))
    (hCin_sub_rod : range C_in.disc.framing ⊆ range C_rod.disc.framing)
    (hCin_open_disj_Aout' : Disjoint (C_in.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2})
      (C_rod.disc.core '' {w : ClosedD2 | r_in' ≤ ‖w.1‖}))
    (hb_in_disj_Kbdy : Disjoint (range b_in.map) ((P1.S_clean k i₁).closedCarrier ∪ (P1.T6₁ k).baseCarrier))
    (hCin_gen : P1BStep2GenericCap P.orient C_in)
    (hCin_bal : discSelfInterSignSum P.orient C_in.disc = 0)
    (hCin_disj_Zrod : Disjoint (range C_in.disc.core)
      ((P1.T6₁ k).Φ '' (((P1.T6₁ k).tower.support \ ((P1.dec₁ k).r₆ i₁ i₂ i₃ i₄ i₅).interiorSupport) ∪ (P1.T6₁ k).L) ∪
        range (P1.T6₁ k).collar.collarMap))
    {O_bdy : Set M} (hObdy_o : IsOpen O_bdy) (hObdy_sub : range b_in.map ⊆ O_bdy)
    (hObdy_cl_disj : Disjoint (closure O_bdy) ((P1.S_clean k i₁).closedCarrier ∪ (P1.T6₁ k).baseCarrier))
    (h_sub : ((P1.dec₁ k).r₂ i₁).Outlet → Tower)
    (hh_sub_i2 : h_sub i₂ = (P1.dec₁ k).h₂ i₁ i₂)
    (T_sub : Tower) (hTsub_eq : T_sub = Tower.attach ((P1.dec₁ k).r₂ i₁) h_sub)
    (hTsub_adm : T_sub.Admissible)
    (hTsub_supp_eq : T_sub.support = ((P1.dec₁ k).r₂ i₁).support ∪ ((P1.dec₁ k).h₂ i₁ i₂).support)
    (hTsub_W : T_sub.support ⊆ (P1.T6₁ k).W)
    (hTsub_sub_Ω : (P1.T6₁ k).Φ '' T_sub.support ⊆ Ω_star)
    {K_rest_base_sub : Set M}
    (hKrestBase_sub_Zrod : K_rest_base_sub ⊆
      (P1.T6₁ k).Φ '' (((P1.T6₁ k).tower.support \ ((P1.dec₁ k).r₆ i₁ i₂ i₃ i₄ i₅).interiorSupport) ∪ (P1.T6₁ k).L) ∪
        range (P1.T6₁ k).collar.collarMap)
    (hKkeep_cpt : IsCompact (K_rest_base_sub ∪ (P1.T6₁ k).Φ '' ((P1.dec₁ k).h₂ i₁ i₂).support))
    (hKkeep_sub_base : K_rest_base_sub ∪ (P1.T6₁ k).Φ '' ((P1.dec₁ k).h₂ i₁ i₂).support ⊆ (P1.T6₁ k).baseCarrier)
    (hZext_disj_act : Disjoint (closure (O_bdy ∪ OG.obstacleWExt ∪ K_rest_base_sub ∪
        (C_rod.disc.core '' {w : ClosedD2 | r_in' ≤ ‖w.1‖})))
      ((P1.T6₁ k).Φ '' p1bStep2_towerActiveAboveRoot T_sub))
    (hGood_Tsub : P1BStep2GoodTowerHits P.orient C_in T_sub (P1.T6₁ k).Φ)
    (hKkeep_disj_R₂ : Disjoint (K_rest_base_sub ∪ (P1.T6₁ k).Φ '' ((P1.dec₁ k).h₂ i₁ i₂).support)
      ((P1.T6₁ k).Φ '' (((P1.dec₁ k).r₂ i₁).surface.parametrization '' ((P1.dec₁ k).r₂ i₁).surface.sites.regularInterior)))
    (hBase_cov : (P1.T6₁ k).baseCarrier ⊆
      (K_rest_base_sub ∪ (P1.T6₁ k).Φ '' ((P1.dec₁ k).h₂ i₁ i₂).support) ∪
      (P1.T6₁ k).Φ '' ((P1.dec₁ k).r₂ i₁).surface.image) :
    ∃ F : SwarmLevel4OutletDisk P.orient OG.obstacleWExt (T6_tw.tower.terminalBoundary t')
        T6_tw.Φ (T6_tw.D_o t') (T6_tw.U_mod t'),
      {q : ClosedD2 × ClosedD2 | q.1 ≠ q.2 ∧ F.disc.disc.core q.1 = F.disc.disc.core q.2}.Finite ∧
      (∀ u : Euc2, ‖u‖ < 1 → F.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ T6_tw.baseCarrier) ∧
      (∀ l, l ≠ k → Disjoint (range F.disc.disc.core) (P1.T6₁ l).baseCarrier) ∧
      Disjoint (range F.disc.disc.core) OG.obstacleWExt ∧
      (∀ l s, Disjoint (range F.disc.disc.core)
        (p1bStep3_height2Grope_guardSet (P1.G7_pos l s) (r_L l s))) ∧
      (∀ x ∈ range F.disc.disc.core,
        P1BStep3MixedChain r ε 12 40 x (T6_tw.collar.collarMap p1bStep3_t6_anchorCollarPt)) := by
  classical
  let T6₁ := P1.T6₁ k
  let dec := P1.dec₁ k
  let st := dec.r₆ i₁ i₂ i₃ i₄ i₅
  let S := P1.S_clean k i₁
  let A_out' : Set M := C_rod.disc.core '' {w : ClosedD2 | r_in' ≤ ‖w.1‖}
  let K_keep : Set M := K_rest_base_sub ∪ T6₁.Φ '' (dec.h₂ i₁ i₂).support
  let R₂_reg : Set M := T6₁.Φ '' ((dec.r₂ i₁).surface.parametrization '' (dec.r₂ i₁).surface.sites.regularInterior)
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6₁.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have hr2_surf_eq : (dec.r₂ i₁).support = (dec.r₂ i₁).surface.image :=
    (dec.r₂ i₁).support_of_single_sheet (by simp)
  -- 1. Push down `C_in` along `T_sub` to `(dec.r₂ i₁)`!
  obtain ⟨Φ_pd, C_in_pd, _, new_pairs, _, _, hΦpd_Ω, hΦpd_Z, _, hFr_pd, _, hCo_pd, _, hGen_pd, hsi_pd,
      hGerm_pd, hDisj_above_pd, hGood_r2_pd, hPairs_nd, _, hPairs_eq_raw, hPairs_opp_raw⟩ :=
    p1bStep2_pushDown_tower_to_root P.orient T6₁.openW T6₁.smooth T6₁.injective T6₁.regular T_sub
      (dec.r₂ i₁) h_sub hTsub_eq hTsub_adm hTsub_W C_in hΩ_o hTsub_sub_Ω hObdy_o hObdy_sub
      (subset_union_left.trans (subset_union_left.trans subset_union_left))
      (subset_union_right.trans (subset_union_left.trans subset_union_left))
      hZext_disj_act finite_empty (empty_disjoint _) hCin_gen hGood_Tsub
  -- 2. Paired `r₂`-clearing in `U_room := Ω_star \ A_out'` via `sub1BC05A_clear_r2_pairs_in_openRoom`!
  let U_room : Set M := Ω_star \ A_out'
  have hUroom_o : IsOpen U_room := hΩ_o.sdiff hAout'_cpt.isClosed
  have hUroom_obs : Disjoint U_room OG.obstacleWExt := hΩ_obs.mono_left sdiff_subset
  have hCin_pd_open_U : C_in_pd.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} ⊆ U_room := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨_, ⟨q₀, rfl⟩, hq₀⟩ := hFr_pd ▸ mem_range_self q
    refine ⟨?_, ?_⟩
    · by_contra hnotΩ
      have hEq := Φ_pd.injective (hq₀.trans (hΦpd_Ω _ hnotΩ).symm)
      exact hnotΩ (hEq ▸ hCrod_Ω (hCin_sub_rod (mem_range_self q₀)))
    · intro hA
      have hEq := Φ_pd.injective (hq₀.trans (hΦpd_Z _ (Or.inr hA)).symm)
      by_cases hqo : (q₀.1 : Euc2) ∈ OpenD2
      · exact disjoint_left.mp hCin_open_disj_Aout' ⟨q₀, hqo, rfl⟩ (hEq ▸ hA)
      · have hq1 : ‖(q₀.1 : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp q₀.1.2) (not_lt.mp fun h => hqo (mem_ball_zero_iff.mpr h))
        exact disjoint_left.mp C_in_pd.open_disj_bdy ⟨q, hq, rfl⟩
          (hEq ▸ ⟨⟨q₀, mem_sphere_zero_iff_norm.mpr hq1⟩, (C_in.disc.agrees_boundary _).symm⟩)
  have hS_U : S.closedCarrier ⊆ U_room := by
    intro y hyS
    refine ⟨?_, disjoint_left.mp hAout'_disj_S.symm hyS⟩
    rw [hΩ_eq]; refine ⟨p1bStep3_mixedChain_mono (by omega) (by omega) (P1.S_clean_mixed k i₁ y hyS), ?_⟩
    rintro ((hObs | hFor) | hGrd)
    · rcases hyS with ((hΔ | hM) | hV) | hF
      · exact disjoint_left.mp S.Δ_obs hΔ hObs
      · exact H5.U_sub_ext k (T6₁.image_sub (S.M_clV_sub_W (Or.inl hM))) hObs
      · exact disjoint_left.mp S.V_seam_cl_obs hV hObs
      · exact H5.U_sub_ext k (T6₁.image_sub (S.F_range_sub hF)) hObs
    · rcases mem_iUnion.mp hFor with ⟨l, hl⟩
      split_ifs at hl with hlk
      · exact hl
      · exact disjoint_left.mp (P1.S_clean_foreign_base k i₁ l (Ne.symm hlk)) hyS hl
    · rcases mem_iUnion.mp hGrd with ⟨⟨l, s⟩, hgs⟩
      exact disjoint_left.mp (P1.S_clean_disj_G7_pos k i₁ l s) hyS
        (p1bStep3_height2Grope_guardSet_subset_carrier _ _ hgs)
  let Z_prot : Set M := O_bdy ∪ U_roomᶜ ∪ K_keep
  have hgtw_sub_T1 : (T6_tw.tower.terminalBoundary t').support ⊆ T6₁.tower.support := by
    rw [ht'_bdy]
    have h1 : (st.surface.outgoingBoundary (o.1.1, .second)).support ⊆ st.interiorSupport :=
      fun _ hx => Or.inl (st.surface.outgoingBoundary_subset_interior (o.1.1, .second) hx)
    have h2 : st.support ⊆ T6₁.tower.support :=
      ((((((s2p2_r6_sub_h5 dec i₁ i₂ i₃ i₄ i₅).trans (s2p2_h5_sub_h4 dec i₁ i₂ i₃ i₄ i₅)).trans
        (s2p2_h4_sub_h3 dec i₁ i₂ i₃ i₄)).trans (s2p2_h3_sub_h2 dec i₁ i₂ i₃)).trans
        (s2p2_h2_sub_h1 dec i₁ i₂)).trans (s2p2_h1_sub dec i₁))
    exact (h1.trans st.nostrict).trans h2
  have hZprot_disj_R₂ : Disjoint (closure Z_prot) R₂_reg := by
    have hKkeep_cl : closure K_keep = K_keep := hKkeep_cpt.isClosed.closure_eq
    have hcl : closure Z_prot = closure O_bdy ∪ U_roomᶜ ∪ K_keep := by
      simp only [Z_prot, closure_union, hUroom_o.isClosed_compl.closure_eq, hKkeep_cl]
    rw [hcl, disjoint_left]; rintro y ((hO | hU) | hK) hR2
    · obtain ⟨_, ⟨x, hxReg, rfl⟩, rfl⟩ := hR2
      exact disjoint_left.mp hObdy_cl_disj hO
        (Or.inr (Or.inl ⟨_, Or.inl (s2p2_h1_sub dec i₁ (s2p2_r2_sub_h1 dec i₁ ((dec.r₂ i₁).body (mem_image_of_mem _ hxReg.1.1)))), rfl⟩))
    · obtain ⟨_, ⟨x, hxReg, rfl⟩, rfl⟩ := hR2
      apply hU
      refine ⟨hTsub_sub_Ω ⟨_, hTsub_supp_eq.symm ▸ Or.inl ((dec.r₂ i₁).body (mem_image_of_mem _ hxReg.1.1)), rfl⟩, ?_⟩
      rintro ⟨w, hw, hwEq⟩
      have hw' : r_in' ≤ ‖w.1‖ := hw
      by_cases hwlt : ‖w.1‖ < 1
      · exact hCrod_outer_disj_base w.1 (hrin_le_rin'.trans hw') hwlt
          (by rw [discCoreMap4D_eq_core C_rod.disc w, hwEq]
              exact Or.inl ⟨_, Or.inl (s2p2_h1_sub dec i₁ (s2p2_r2_sub_h1 dec i₁ ((dec.r₂ i₁).body (mem_image_of_mem _ hxReg.1.1)))), rfl⟩)
      · obtain ⟨z, hzG, hzEq⟩ := hCrod_bdy_mem w (le_antisymm (mem_closedBall_zero_iff.mp w.2) (le_of_not_gt hwlt))
        have hzx := T6₁.injective (T6₁.base_sub (Or.inl (hgtw_sub_T1 hzG)))
          (T6₁.base_sub (Or.inl (s2p2_h1_sub dec i₁ (s2p2_r2_sub_h1 dec i₁ ((dec.r₂ i₁).body (mem_image_of_mem _ hxReg.1.1))))))
          (hzEq.symm.trans hwEq)
        exact disjoint_left.mp hgtw_disj_r2 (hzx ▸ hzG) (mem_image_of_mem _ hxReg.1.1)
    · exact disjoint_left.mp hKkeep_disj_R₂ hK hR2
  have hCin_pd_disj_Kkeep : Disjoint (range C_in_pd.disc.core) K_keep := by
    rw [disjoint_union_right]; refine ⟨?_, ?_⟩
    · rw [hCo_pd, disjoint_left]; rintro _ ⟨y, hyC, rfl⟩ hyKr
      have hfix : Φ_pd.toHomeomorph y = y :=
        Φ_pd.injective (hΦpd_Z (Φ_pd.toHomeomorph y) (Or.inl (Or.inr hyKr)))
      exact disjoint_left.mp hCin_disj_Zrod hyC (hKrestBase_sub_Zrod (hfix ▸ hyKr))
    · refine hDisj_above_pd.mono_right (image_mono ?_)
      rw [hTsub_eq, p1bStep2_towerAboveRoot]
      have h1 : (h_sub i₂).support = (dec.h₂ i₁ i₂).support := congrArg Tower.support hh_sub_i2
      rw [← h1]; exact (subset_iUnion (fun b₂ => (h_sub b₂).support) i₂).trans subset_union_left
  have hS_disj_Kkeep : Disjoint (range S.Δ0.disc.framing ∪ range S.M0.disc.framing ∪ closure S.V_seam)
      (K_keep ∪ range b_in.map) := by
    rw [disjoint_left]; intro y hyS hyKb
    rcases hyKb with hyK | hyB
    · rcases hyS with (hΔ | hM) | hV
      · exact disjoint_left.mp S.Δ_clV_disj_base (Or.inl hΔ) (hKkeep_sub_base hyK)
      · rcases hM with ⟨q, rfl⟩
        obtain ⟨u, _, huEq⟩ := S.M_base_loc q (hKkeep_sub_base hyK)
        have hreg : S.F_patch.core u ∈ R₂_reg := by
          rw [(S.z_props u).2]
          exact mem_image_of_mem _ (mem_image_of_mem _ (sub1BC05A_plane_mem_regInt _ (S.z_props u).1.1 (S.z_props u).1.2))
        exact disjoint_left.mp hKkeep_disj_R₂ hyK (huEq ▸ hreg)
      · exact disjoint_left.mp S.Δ_clV_disj_base (Or.inr hV) (hKkeep_sub_base hyK)
    · exact disjoint_left.mp hb_in_disj_Kbdy hyB (Or.inl (Or.inl hyS))
  have hKkeep_disj_Fsub : Disjoint (K_keep ∪ range b_in.map)
      (R₂_reg ∪ (range S.F_patch.framing \ T6₁.Φ '' (dec.r₂ i₁).surface.image)) := by
    rw [disjoint_left]; rintro y (hyK | hyB) (hyR | ⟨hyF, hyNR⟩)
    · exact disjoint_left.mp hKkeep_disj_R₂ hyK hyR
    · exact disjoint_left.mp S.F_disj_other_base hyF ⟨hKkeep_sub_base hyK, hyNR⟩
    · obtain ⟨_, ⟨x, hxReg, rfl⟩, rfl⟩ := hyR
      exact disjoint_left.mp hb_in_disj_Kbdy hyB
        (Or.inr (Or.inl ⟨_, Or.inl (s2p2_h1_sub dec i₁ (s2p2_r2_sub_h1 dec i₁ ((dec.r₂ i₁).body (mem_image_of_mem _ hxReg.1.1)))), rfl⟩))
    · exact disjoint_left.mp hb_in_disj_Kbdy hyB (Or.inl (Or.inr hyF))
  have hCin_r2_empty : {u : ClosedD2 | C_in.disc.core u ∈ T6₁.Φ '' (dec.r₂ i₁).surface.image} = ∅ := by
    ext u; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro hm; refine disjoint_left.mp hCin_disj_Zrod (mem_range_self u) ?_
    obtain ⟨y, hyR, hyEq⟩ := hm
    obtain ⟨_, _, hst_i2, _⟩ := s2p2_stage6_int_chain dec T6₁.admissible i₁ i₂ i₃ i₄ i₅
    have hyNSt : y ∉ st.interiorSupport := fun hyS =>
      disjoint_left.mp (ha₂.interior_disjoint i₂) (hst_i2 hyS) (hr2_surf_eq ▸ hyR)
    exact Or.inl ⟨y, Or.inl ⟨s2p2_h1_sub dec i₁ (s2p2_r2_sub_h1 dec i₁ (hr2_surf_eq ▸ hyR)), hyNSt⟩, hyEq⟩
  have hPairs_eq : {u : ClosedD2 | C_in_pd.disc.core u ∈ T6₁.Φ '' (dec.r₂ i₁).surface.image} =
      {u : ClosedD2 | u ∈ new_pairs.flatMap fun p => [p.1, p.2]} := by
    rw [hPairs_eq_raw, hCin_r2_empty, empty_union]
  have hPairs_opp : ∀ q ∈ new_pairs, ∃ x₁ x₂ : (dec.r₂ i₁).surface.sites.ambientSurface,
      x₁ ∈ (dec.r₂ i₁).surface.sites.regularInterior ∧
      x₂ ∈ (dec.r₂ i₁).surface.sites.regularInterior ∧
      C_in_pd.disc.core q.1 = T6₁.Φ ((dec.r₂ i₁).surface.parametrization x₁) ∧
      C_in_pd.disc.core q.2 = T6₁.Φ ((dec.r₂ i₁).surface.parametrization x₂) ∧
      p1bStep2_surfaceOrientedSign4D P.orient (dec.r₂ i₁).surface T6₁.Φ (discCoreMap4D C_in_pd.disc) q.2.1 x₂ =
        - p1bStep2_surfaceOrientedSign4D P.orient (dec.r₂ i₁).surface T6₁.Φ (discCoreMap4D C_in_pd.disc) q.1.1 x₁ := by
    intro q hq
    obtain ⟨_, _, _, _, _, _, hx₁, hx₂, h1, h2, hopp⟩ := hPairs_opp_raw q hq
    exact ⟨_, _, hx₁, hx₂, h1, h2, hopp⟩
  obtain ⟨D_out, hDout_open_U, hDout_germ, hDout_gen, hDout_si, hDout_disj_r2, hDout_disj_Kkeep⟩ :=
    sub1BC05A_clear_r2_pairs_in_openRoom T6₁ dec i₁ S C_in_pd hGen_pd hGood_r2_pd
      new_pairs hPairs_nd hPairs_eq hPairs_opp
      hUroom_o hUroom_obs hCin_pd_open_U (subset_union_right.trans subset_union_left) hS_U
      hObdy_o hObdy_sub (subset_union_left.trans subset_union_left)
      (hUroom_obs.subset_compl_left.trans (subset_union_right.trans subset_union_left))
      hZprot_disj_R₂ hKkeep_cpt subset_union_right hCin_pd_disj_Kkeep
      (hb_in_disj_Kbdy.mono_right subset_union_left) hS_disj_Kkeep hKkeep_disj_Fsub
  have hDout_disj_base : Disjoint (range D_out.disc.core) T6₁.baseCarrier :=
    (Disjoint.union_right hDout_disj_Kkeep hDout_disj_r2).mono_right hBase_cov
  have hDout_open_nAout' : ∀ u : ClosedD2, ‖u.1‖ < 1 → D_out.disc.core u ∉ A_out' := fun u hu =>
    (hDout_open_U ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hu, rfl⟩).2
  have hDout_core_Ω : range D_out.disc.core ⊆ Ω_star := by
    rintro _ ⟨u, rfl⟩
    by_cases hu : ‖u.1‖ < 1
    · exact (hDout_open_U ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hu, rfl⟩).1
    · have hu1 : ‖u.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
      have hb_mem : D_out.disc.core u ∈ range b_in.map :=
        ⟨⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩,
          (D_out.disc.agrees_boundary _).symm⟩
      rcases hb_mem with ⟨q, hq⟩
      rw [← hq, ← C_in.disc.agrees_boundary q]
      exact hCrod_Ω (hCin_sub_rod (mem_range_self q.1))
  -- 3. Glue `D_out` into `C_rod` at `r_in'`, transfer angle lift `θ`, and build `SwarmLevel4OutletDisk`!
  obtain ⟨_, C_gl, c_norm, hc_pos, _, hCore_gl_eq, hCore_L, hCore_R, hCol_gl, _, hExt_R, hCgl_gen, hCgl_si⟩ :=
    p1bStep2_glue_inner_smoothCap P.orient C_rod hdt0 hdt_rin' hrin'_lt1 h1Rt hρt0 hρt1
      hCrod_col hCrod_reg hRaw_inj C_in D_out hCin_ext (hDout_germ.trans hGerm_pd) hDout_open_nAout' hDout_gen
  have hCgl_bal : discSelfInterSignSum P.orient C_gl.disc = 0 := by
    rw [hCgl_si, hDout_si, hsi_pd, hCin_bal]
  have hCgl_core_Ω : range C_gl.disc.core ⊆ Ω_star := by
    rw [hCore_gl_eq]; refine union_subset hDout_core_Ω ?_
    rintro _ ⟨w, _, rfl⟩; exact hCrod_Ω ⟨(w, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  have hCgl_open_own : ∀ u : Euc2, ‖u‖ < 1 → discCoreMap4D C_gl.disc u ∉ T6₁.baseCarrier := by
    intro u hu
    by_cases hur : ‖u‖ ≤ r_in'
    · change C_gl.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ T6₁.baseCarrier
      rw [hCore_L u hur]
      let u_in : ClosedD2 := ⟨r_in'⁻¹ • u, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrin'_pos.le), inv_mul_le_iff₀ hrin'_pos, mul_one]; exact hur)⟩
      change discCoreMap4D D_out.disc u_in.1 ∉ T6₁.baseCarrier
      rw [discCoreMap4D_eq_core]
      exact disjoint_left.mp hDout_disj_base (mem_range_self u_in)
    · change C_gl.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ T6₁.baseCarrier
      rw [hCore_R u (le_of_not_ge hur)]
      exact hCrod_outer_disj_base u (hrin_le_rin'.trans (le_of_not_ge hur)) hu
  have hNB_scale (u : Euc2) (hlo : r_in' < ‖u‖) (hhi : ‖u‖ < R_t) :
      normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ C_gl.disc.extMap) (euc2ProdToEuc4 (u, 0))) =
        c_norm • normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ C_rod.disc.extMap) (euc2ProdToEuc4 (u, 0))) := by
    have huU : euc2ProdToEuc4 (u, 0) ∈ U_col :=
      hAnn_U ⟨by simpa using hdc_dt.trans_lt (hdt_rin'.trans hlo), by simpa using hhi.trans_le hRt_Rc, by simpa using hε_c0⟩
    have huV : C_rod.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ V_col := by
      rw [hCrod_col u (hdt_rin'.trans hlo) hhi]; exact hΨ_maps huU
    have hH_diff : DifferentiableAt ℝ (Φ_inv ∘ C_rod.disc.extMap) (euc2ProdToEuc4 (u, 0)) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((hΦinv_cd.contMDiffAt (hVcol_o.mem_nhds huV)).comp _ C_rod.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hO_nhds : {q : Euc4 | r_in' < ‖(euc4ToEuc2Prod q).1‖} ∈ 𝓝 (euc2ProdToEuc4 (u, 0)) :=
      (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).mem_nhds
        (by simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hlo)
    refine sub1BC05A_normalBlock_comp_ballDiffeo hH_diff (Filter.eventuallyEq_of_mem hO_nhds fun q hq => ?_)
    change Φ_inv (C_gl.disc.extMap q) = _
    conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod q]
    rw [hExt_R _ _ hq]; rfl
  have hTrig_scale (x a b : ℝ) :
      c_norm * x / Real.sqrt ((c_norm * a) ^ 2 + (c_norm * b) ^ 2) = x / Real.sqrt (a ^ 2 + b ^ 2) := by
    have hsq : (c_norm * a) ^ 2 + (c_norm * b) ^ 2 = c_norm ^ 2 * (a ^ 2 + b ^ 2) := by ring
    rw [hsq, Real.sqrt_mul (sq_nonneg c_norm), Real.sqrt_sq hc_pos.le]
    exact mul_div_mul_left x (Real.sqrt (a ^ 2 + b ^ 2)) hc_pos.ne'
  obtain ⟨F, hF_core, _⟩ :=
    l4Disk_outletDisk_of_balanced_angleLift P.orient C_gl (T6_tw.tower.terminalBoundary t')
      T6_tw.Φ (T6_tw.D_o t') (T6_tw.U_mod t')
      (T6_tw.D_diffeo t') (T6_tw.D_germ t') (T6_tw.model_open t') (T6_tw.model_disk t')
      hCgl_gen.dp_open hCgl_gen.transverse hCgl_gen.no_triple hCgl_bal
      hUcol_o hVcol_o hrin'_pos hrin'_lt1 h1Rt hε_c0
      (fun _ hq => hAnn_U ⟨hdc_dt.trans_lt (hdt_rin'.trans hq.1), hq.2.1.trans_le hRt_Rc, hq.2.2⟩)
      hΨ_cd hΨ_bij hΨ_maps hΦinv_cd hΦ_left hΦ_right hCol_gl θ
      (fun u hlo hhi => by
        rw [hNB_scale u hlo hhi]; change 0 < LinearMap.det (c_norm • (normalBlock4D_A8 _).toLinearMap)
        rw [LinearMap.det_smul]; exact mul_pos (pow_pos hc_pos _) (hCrod_det u (hdt_rin'.trans hlo) hhi))
      (hθ_cd.mono (show {u : Euc2 | r_in' < ‖u‖ ∧ ‖u‖ < R_t} ⊆ {u : Euc2 | d_t < ‖u‖ ∧ ‖u‖ < R_t} from
        fun _ hu => ⟨hdt_rin'.trans hu.1, hu.2⟩))
      (fun u hlo hhi => by
        dsimp only; rw [hNB_scale u hlo hhi]
        simp only [smul_apply, PiLp.smul_apply, smul_eq_mul]; rw [hTrig_scale]
        exact (hθ_trig u (hdt_rin'.trans hlo) hhi).1)
      (fun u hlo hhi => by
        dsimp only; rw [hNB_scale u hlo hhi]
        simp only [smul_apply, PiLp.smul_apply, smul_eq_mul]; rw [hTrig_scale]
        exact (hθ_trig u (hdt_rin'.trans hlo) hhi).2)
      hΩ_o hΩ_obs hCgl_core_Ω
  have hF_core_pt (u : ClosedD2) : F.disc.disc.core u = C_gl.disc.core u := by
    rw [← discCoreMap4D_eq_core, hF_core u.1 u.2, discCoreMap4D_eq_core]
  have hF_range : range F.disc.disc.core = range C_gl.disc.core := by
    ext x; simp only [mem_range, hF_core_pt]
  refine ⟨F, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hCgl_gen.dp_fin.subset fun q ⟨hne, hEq⟩ => ⟨hne, ?_⟩
    rwa [← hF_core_pt q.1, ← hF_core_pt q.2]
  · intro u hu
    rw [hBase_eq]
    have hcm : F.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) = discCoreMap4D C_gl.disc u :=
      hF_core u (mem_closedBall_zero_iff.mpr hu.le)
    rw [hcm]; exact hCgl_open_own u hu
  · intro l hlk
    rw [hF_range, disjoint_left]; intro x hx hxFor
    have hxΩ := hCgl_core_Ω hx; rw [hΩ_eq] at hxΩ
    exact hxΩ.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, by simp [hlk, hxFor]⟩)))
  · rw [hF_range]; exact hΩ_obs.mono_left hCgl_core_Ω
  · intro l s
    rw [hF_range, disjoint_left]; intro x hx hxG
    have hxΩ := hCgl_core_Ω hx; rw [hΩ_eq] at hxΩ
    exact hxΩ.2 (Or.inr (mem_iUnion.mpr ⟨⟨l, s⟩, hxG⟩))
  · intro x hx
    rw [hCol_eq]; rw [hF_range] at hx
    have hxΩ := hCgl_core_Ω hx; rw [hΩ_eq] at hxΩ
    exact hxΩ.1

/-! ## Section 3 — Unconditional Closure of `P2` and Full Prop. 18.1 Step 2 (`k = 0`) -/

set_option maxHeartbeats 1600000 in
/-- **UNCONDITIONAL CLOSURE (`k = 0`) of Step 2 Piece 2 (`P1BStep3Step2_P2_SpliceClearFinalizeOnTwisted`)**! -/
theorem p1bStep3_p181s3_step2_close_P2 :
    P1BStep3Step2_P2_SpliceClearFinalizeOnTwisted := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 P1 r_L _hr0 _hr1 k T6_tw
    _htow_tw hCol_eq hBase_eq _hL_eq _hW_sub hEqΦ j o t' ht'_bdy w h h_sm hh hgen _hfirst hTw_germ
    a₁ a₄ R₃ ε_bl G_bl b' D' ha₁0 ha₁₄ ha₄1 h1R₃ hεbl hGen' hBal' hG_cd hG_core hG_out hG_bij
    hD'_open_own hD'_foreign hD'_obs hD'_guard hD'_mixed
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {q : StandardHandle | (1 / 4 : ℝ) ≤ ‖(q.1 : Euc2)‖}).isCompact)
  rcases j with ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, hj_neg⟩
  let T6₁ := P1.T6₁ k
  let dec := P1.dec₁ k
  let st := dec.r₆ i₁ i₂ i₃ i₄ i₅
  let p := o.1.1
  let anchor : M := T6₁.collar.collarMap p1bStep3_t6_anchorCollarPt
  have hisPlus2_false : dec.isPlus2 i₂ = false := hj_neg
  have hst_sub_T : st.support ⊆ T6₁.tower.support := dec.stage6_subset ⟨i₁, i₂, i₃, i₄, i₅⟩
  have hst_W : st.support ⊆ T6₁.W := hst_sub_T.trans (subset_union_left.trans T6₁.base_sub)
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6₁.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have hr2_surf_eq : (dec.r₂ i₁).support = (dec.r₂ i₁).surface.image :=
    (dec.r₂ i₁).support_of_single_sheet (by simp)
  have hst_sub_h1 : st.support ⊆ (dec.h₁ i₁).support :=
    ((((s2p2_r6_sub_h5 dec i₁ i₂ i₃ i₄ i₅).trans (s2p2_h5_sub_h4 dec i₁ i₂ i₃ i₄ i₅)).trans
      (s2p2_h4_sub_h3 dec i₁ i₂ i₃ i₄)).trans (s2p2_h3_sub_h2 dec i₁ i₂ i₃)).trans (s2p2_h2_sub_h1 dec i₁ i₂)
  -- Step 0: Open room `Ω_star`
  let A_for (l : OG.κ) : Set M := if l = k then ∅ else (P1.T6₁ l).baseCarrier
  have hZfor_lf : LocallyFinite A_for :=
    p1bStep3_mixedRad_locallyFinite P1.T6₁ (m_eps := 0) (m_del := 1) (by omega) (by omega) A_for
      fun l x hx => by
        dsimp only [A_for] at hx; split_ifs at hx with hl
        · exact hx.elim
        · exact p1bStep3_mixedChain_of_mem_baseCarrier (P1.T6₁ l) hx
  let Z_forBase : Set M := ⋃ l : OG.κ, A_for l
  have hZfor_cl : IsClosed Z_forBase := hZfor_lf.isClosed_iUnion fun l => by
    dsimp only [A_for]; split_ifs
    · exact isClosed_empty
    · exact (P1.T6₁ l).isCompact_baseCarrier.isClosed
  let Z_guard : Set M :=
    ⋃ a : Σ l : OG.κ, {s : (P1.T6₁ l).tower.Terminal // (P1.dec₁ l).isPlusTerminal s = true},
      p1bStep3_height2Grope_guardSet (P1.G7_pos a.1 a.2) (r_L a.1 a.2)
  have hZgrd_lf : LocallyFinite (fun a : Σ l : OG.κ, {s : (P1.T6₁ l).tower.Terminal // (P1.dec₁ l).isPlusTerminal s = true} =>
      p1bStep3_height2Grope_guardSet (P1.G7_pos a.1 a.2) (r_L a.1 a.2)) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 3) (m_del := 10) (by omega) (by omega)
      (fun l s => p1bStep3_height2Grope_guardSet (P1.G7_pos l s) (r_L l s))
      (fun l s x hx => P1.G7_pos_mixed l s x (p1bStep3_height2Grope_guardSet_subset_carrier _ _ hx))
  have hZgrd_cl : IsClosed Z_guard := hZgrd_lf.isClosed_iUnion fun a =>
    (p1bStep3_height2Grope_guardSet_isCompact (P1.G7_pos a.1 a.2) (r_L a.1 a.2)).isClosed
  let Ω_star : Set M :=
    {x : M | P1BStep3MixedChain r ε 12 40 x anchor} \ (OG.obstacleWExt ∪ Z_forBase ∪ Z_guard)
  have hΩ_o : IsOpen Ω_star :=
    (p1bStep3_mixedChain_isOpen_left P.continuous_r (Or.inl (by omega)) anchor).sdiff
      ((OG.isClosed_obstacleWExt.union hZfor_cl).union hZgrd_cl)
  have hΩ_obs : Disjoint Ω_star OG.obstacleWExt :=
    disjoint_left.mpr fun _ hx hK => hx.2 (Or.inl (Or.inl hK))
  have hD'_Ω : range D'.disc.core ⊆ Ω_star := by
    intro x hx
    refine ⟨p1bStep3_mixedChain_mono (by omega) (by omega) (hD'_mixed x hx), ?_⟩
    rintro ((hK | hF) | hG)
    · exact disjoint_left.mp hD'_obs hx hK
    · rcases mem_iUnion.mp hF with ⟨l, hl⟩
      dsimp only [A_for] at hl; split_ifs at hl with hlk
      · exact hl
      · exact disjoint_left.mp (hD'_foreign l hlk) hx hl
    · rcases mem_iUnion.mp hG with ⟨⟨l, s⟩, hgs⟩
      exact disjoint_left.mp (hD'_guard l s) hx hgs
  -- Step 1: Local collar chart on `T6_tw` and Rodrigues splice (`FillTwist_02B`)!
  let g_tw : FramedCircle := T6_tw.tower.terminalBoundary t'
  have hg_W : g_tw.support ⊆ T6_tw.W :=
    (T6_tw.tower.outlet_subset t').trans (subset_union_left.trans T6_tw.base_sub)
  obtain ⟨U_col, V_col, Φ_inv, d_c, R_c, ε_c, hUcol_o, hVcol_o, hd_c0, hd_c1, hR_c1, hε_c0,
      hAnn_U, hΨ_cd, hΨ_bij, hΨ_maps, hΦinv_cd, hΦ_left, hΦ_right⟩ :=
    p1bStep3_local_collar_chart_of_embedded T6_tw.openW T6_tw.smooth T6_tw.regular T6_tw.injective g_tw hg_W
  let Ψ_tw : Euc4 → M := T6_tw.Φ ∘ g_tw.chart ∘ complexTwoToEuc4CLE_A8.symm
  have hGerm_tw : Ψ_tw =ᶠ[𝓝ˢ (euc2ProdToEuc4 '' (Metric.sphere (0 : Euc2) 1 ×ˢ {(0 : Euc2)}))]
      (T6₁.Φ ∘ st.surface.chart ∘ swarmNormalGauge h hh ∘ st.surface.sites.outletChart p.1 .second 1 ∘
        complexTwoToEuc4CLE_A8.symm) := by
    obtain ⟨U_c, hUc_o, hAtt_Uc, hEq_Uc⟩ := mem_nhdsSet_iff_exists.mp hTw_germ
    have hS1_eq : complexTwoToEuc4CLE_A8 '' attachingCircle =
        euc2ProdToEuc4 '' (Metric.sphere (0 : Euc2) 1 ×ˢ {(0 : Euc2)}) := by
      ext z; constructor
      · rintro ⟨⟨a, b⟩, hab, rfl⟩
        rw [attachingCircle_iff] at hab; rcases hab with ⟨ha1, rfl⟩
        exact ⟨(complexToEuc2CLE_A8 a, 0),
          ⟨mem_sphere_zero_iff_norm.mpr (by rw [complexToEuc2CLE_A8_norm]; exact ha1), rfl⟩,
          by simp [complexTwoToEuc4CLE_A8_apply]⟩
      · rintro ⟨⟨u, v⟩, ⟨hu1, hv0⟩, rfl⟩
        have hv : v = 0 := hv0; subst hv
        refine ⟨(complexToEuc2CLE_A8.symm u, 0), attachingCircle_iff.mpr
          ⟨by rw [complexToEuc2CLE_A8_symm_norm]; exact mem_sphere_zero_iff_norm.mp hu1, rfl⟩, ?_⟩
        simp [complexTwoToEuc4CLE_A8_apply]
    refine Filter.eventually_of_mem (mem_nhdsSet_iff_exists.mpr ⟨complexTwoToEuc4CLE_A8 '' U_c,
      complexTwoToEuc4CLE_A8.toHomeomorph.isOpenMap _ hUc_o, hS1_eq ▸ image_mono hAtt_Uc, Subset.rfl⟩) ?_
    rintro _ ⟨q, hqU, rfl⟩
    change (T6_tw.Φ ∘ g_tw.chart) (complexTwoToEuc4CLE_A8.symm (complexTwoToEuc4CLE_A8 q)) =
      (T6₁.Φ ∘ st.surface.chart ∘ swarmNormalGauge h hh ∘ st.surface.sites.outletChart p.1 .second 1)
        (complexTwoToEuc4CLE_A8.symm (complexTwoToEuc4CLE_A8 q))
    rw [complexTwoToEuc4CLE_A8.symm_apply_apply]
    exact hEq_Uc hqU
  let K_rest_T : Set complexTwoSpace := T6₁.tower.support \ st.interiorSupport
  have hKrestT_cpt : IsCompact K_rest_T := s2p2_K_rest_T_isCompact dec T6₁.admissible ⟨i₁, i₂, i₃, i₄, i₅⟩
  let Z_rod : Set M := T6₁.Φ '' (K_rest_T ∪ T6₁.L) ∪ range T6₁.collar.collarMap
  have hZrod_cl : IsClosed Z_rod :=
    (((hKrestT_cpt.union T6₁.compactL).image_of_continuousOn
      (T6₁.smooth.continuousOn.mono ((union_subset_union_left _ sdiff_subset).trans T6₁.base_sub))).union
      (isCompact_range T6₁.collar.isEmbedding.continuous)).isClosed
  have hZrod_sub_base : Z_rod ⊆ T6₁.baseCarrier :=
    union_subset_union_left _ (image_mono (union_subset_union_left _ sdiff_subset))
  have hD'_open_Zrod : Disjoint (D'.disc.core '' {u : ClosedD2 | ‖u.1‖ < 1}) Z_rod := by
    rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hZ
    exact hD'_open_own u.1 hu (by rw [discCoreMap4D_eq_core]; exact hZrod_sub_base hZ)
  have hBdy_sub_stInt : (st.surface.outgoingBoundary (p, .second)).support ⊆ st.interiorSupport :=
    fun _ hx => Or.inl (st.surface.outgoingBoundary_subset_interior (p, .second) hx)
  have hBdy_Zrod : Disjoint (T6₁.Φ '' (st.surface.outgoingBoundary (p, .second)).support) Z_rod := by
    rw [disjoint_left]; rintro _ ⟨x, hx, rfl⟩ (⟨y, hyK | hyL, hyEq⟩ | hyC)
    · have hxy := T6₁.injective (T6₁.base_sub (Or.inl hyK.1)) (hst_W (st.nostrict (hBdy_sub_stInt hx))) hyEq
      exact hyK.2 (hxy ▸ hBdy_sub_stInt hx)
    · exact disjoint_left.mp (P1.collar_L_shrunk₁ k dec i₁) (Or.inr ⟨y, hyL, hyEq⟩)
        ⟨x, hst_sub_h1 (st.nostrict (hBdy_sub_stInt hx)), rfl⟩
    · exact disjoint_left.mp (P1.collar_L_shrunk₁ k dec i₁) (Or.inl hyC)
        ⟨x, hst_sub_h1 (st.nostrict (hBdy_sub_stInt hx)), rfl⟩
  have hD'_open_st : Disjoint (D'.disc.core '' {u : ClosedD2 | ‖u.1‖ < 1}) (T6₁.Φ '' st.support) := by
    rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨y, hy, hyEq⟩
    exact hD'_open_own u.1 hu (by rw [discCoreMap4D_eq_core, ← hyEq]; exact Or.inl ⟨y, Or.inl (hst_sub_T hy), rfl⟩)
  obtain ⟨b_rod, C_rod, d_t, r_in, R_t, θ, hdc_dt, hdt0, hdt_rin, hrin_lt1, h1Rt, hRt_Rc,
      hCrod_Ω, hCrod_gen, hCrod_bal, hCrod_col, hCrod_reg, hCrod_det, hθ_cd, hθ_trig,
      hCrod_Zrod, hCrod_caps, hCrod_outSt, hCrod_in_out, hCrod_finSt, hCrod_goodSt⟩ :=
    p1bStep3_rodrigues_splice_on_stage6 P.orient st p T6₁.openW T6₁.smooth T6₁.injective T6₁.regular hst_W
      D' ha₁0 ha₁₄ ha₄1 h1R₃ hεbl hGen' hBal' hG_cd hG_core hG_out hG_bij
      hΩ_o hΩ_obs hD'_Ω hZrod_cl hD'_open_Zrod hBdy_Zrod hD'_open_st h h_sm hh hgen
      hUcol_o hVcol_o hd_c0 hd_c1 hR_c1 hε_c0 hAnn_U hΨ_cd hΨ_bij hΨ_maps hΦinv_cd hΦ_left hΦ_right hGerm_tw
  have hRaw_inj : InjOn (fun u : Euc2 => Ψ_tw (euc2ProdToEuc4 (u, 0))) {u : Euc2 | d_t < ‖u‖ ∧ ‖u‖ < R_t} := by
    intro u₁ hu₁ u₂ hu₂ hEq
    have h1 : euc2ProdToEuc4 (u₁, 0) ∈ U_col :=
      hAnn_U ⟨by simpa using hdc_dt.trans_lt hu₁.1, by simpa using hu₁.2.trans_le hRt_Rc, by simpa using hε_c0⟩
    have h2 : euc2ProdToEuc4 (u₂, 0) ∈ U_col :=
      hAnn_U ⟨by simpa using hdc_dt.trans_lt hu₂.1, by simpa using hu₂.2.trans_le hRt_Rc, by simpa using hε_c0⟩
    have hq := (hΦ_left _ h1).symm.trans ((congrArg Φ_inv hEq).trans (hΦ_left _ h2))
    simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun q => (euc4ToEuc2Prod q).1) hq
  have hCrod_outer_disj_base : ∀ u : Euc2, r_in ≤ ‖u‖ → ‖u‖ < 1 → discCoreMap4D C_rod.disc u ∉ T6₁.baseCarrier := by
    intro u hu1 hu2 hmem
    let uD : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu2.le⟩
    rw [discCoreMap4D_eq_core C_rod.disc uD] at hmem
    rcases hmem with ⟨y, hyT | hyL, hyEq⟩ | hyC
    · by_cases hySt : y ∈ st.interiorSupport
      · rcases hySt with hyS | hyCap
        · exact disjoint_left.mp hCrod_outSt ⟨uD, ⟨hu1, hu2⟩, rfl⟩ ⟨y, s2p2_surf_int_sub_image st.surface hyS, hyEq⟩
        · rcases hyCap with ⟨_, q, hq, hyq⟩
          exact disjoint_left.mp (hCrod_caps q hq) ⟨uD, hu2, rfl⟩
            ⟨y, s2p2_surf_int_sub_image (st.cap q) hyq, hyEq⟩
      · exact disjoint_left.mp hCrod_Zrod ⟨uD, hu2, rfl⟩ (Or.inl ⟨y, Or.inl ⟨hyT, hySt⟩, hyEq⟩)
    · exact disjoint_left.mp hCrod_Zrod ⟨uD, hu2, rfl⟩ (Or.inl ⟨y, Or.inr hyL, hyEq⟩)
    · exact disjoint_left.mp hCrod_Zrod ⟨uD, hu2, rfl⟩ (Or.inr hyC)
  have hgtw_sub_T1 : g_tw.support ⊆ T6₁.tower.support := by
    dsimp only [g_tw]; rw [ht'_bdy]; exact (hBdy_sub_stInt.trans st.nostrict).trans hst_sub_T
  have hCrod_bdy_mem : ∀ w : ClosedD2, ‖w.1‖ = 1 → ∃ y ∈ g_tw.support, C_rod.disc.core w = T6₁.Φ y := by
    intro w hw1
    let z : complexTwoSpace := (complexToEuc2CLE_A8.symm w.1, 0)
    have hz_att : z ∈ attachingCircle := attachingCircle_iff.mpr
      ⟨by rw [complexToEuc2CLE_A8_symm_norm]; exact hw1, rfl⟩
    have hz_eq : complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (w.1, 0)) = z := by
      apply Prod.ext <;> simp [z, complexTwoToEuc4CLE_A8]
    refine ⟨g_tw.chart z, ⟨z, hz_att, rfl⟩, ?_⟩
    rw [← discCoreMap4D_eq_core]; change C_rod.disc.extMap (euc2ProdToEuc4 (w.1, 0)) = _
    rw [hCrod_col w.1 (by linarith only [hw1, hdt_rin, hrin_lt1]) (by linarith only [hw1, h1Rt])]
    change T6_tw.Φ (g_tw.chart (complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (w.1, 0)))) = _
    rw [hz_eq]; exact hEqΦ (Or.inl (hgtw_sub_T1 ⟨z, hz_att, rfl⟩))
  -- Step 2: Check `S.closedCarrier` disjointness on `S¹` and call `s2p2_restrict_and_transfer`!
  let S := P1.S_clean k i₁
  have hS_disj_other_base : Disjoint S.closedCarrier (T6₁.baseCarrier \ T6₁.Φ '' (dec.r₂ i₁).surface.image) := by
    rw [disjoint_left]; intro y hyS ⟨hyB, hyNR⟩
    rcases hyS with ((hΔ | hM) | hV) | hF
    · exact disjoint_left.mp S.Δ_clV_disj_base (Or.inl hΔ) hyB
    · rcases hM with ⟨q, rfl⟩
      obtain ⟨u, _, huEq⟩ := S.M_base_loc q hyB
      rw [← huEq, (S.z_props u).2] at hyNR
      exact hyNR (mem_image_of_mem _ (mem_image_of_mem _
        (((dec.r₂ i₁).surface.sites.planeInclusion_mem_surface_iff
          (sub1BC05A_rem34_sub_chart (dec.r₂ i₁).surface.sites (S.z_props u).1.2)).mpr
          (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (S.z_props u).1.1).le))))
    · exact disjoint_left.mp S.Δ_clV_disj_base (Or.inr hV) hyB
    · exact disjoint_left.mp S.F_disj_other_base hF ⟨hyB, hyNR⟩
  have hgtw_disj_r2 : Disjoint g_tw.support (dec.r₂ i₁).surface.image := by
    dsimp only [g_tw]; rw [ht'_bdy, disjoint_left]; intro x hx hxR
    obtain ⟨_, _, hst_i2, _⟩ := s2p2_stage6_int_chain dec T6₁.admissible i₁ i₂ i₃ i₄ i₅
    exact disjoint_left.mp (ha₂.interior_disjoint i₂) (hst_i2 (hBdy_sub_stInt hx)) (hr2_surf_eq ▸ hxR)
  have hCrod_S1_disj_S : Disjoint (discCoreMap4D C_rod.disc '' Metric.sphere (0 : Euc2) 1) S.closedCarrier := by
    rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hyS
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    obtain ⟨y, hyG, hyEq⟩ := hCrod_bdy_mem ⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩ hu1
    rw [discCoreMap4D_eq_core C_rod.disc ⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩, hyEq] at hyS
    refine disjoint_left.mp hS_disj_other_base hyS ⟨Or.inl ⟨y, Or.inl (hgtw_sub_T1 hyG), rfl⟩, ?_⟩
    rintro ⟨z, hzR, hzEq⟩
    have hzy := T6₁.injective (T6₁.base_sub (Or.inl (s2p2_h1_sub dec i₁ (s2p2_r2_sub_h1 dec i₁ (hr2_surf_eq ▸ hzR)))))
      (T6₁.base_sub (Or.inl (hgtw_sub_T1 hyG))) hzEq
    exact disjoint_left.mp hgtw_disj_r2 (hzy ▸ hyG) hzR
  obtain ⟨r_in', ρ_t, b_in, C_in, hrin_le_rin', hrin'_lt1, hdt_rin', hrin'_pos, hρt0, hρt1,
      hAout'_cpt, hAout'_disj_S, _, hCin_ext, hCin_sub_rod, hCin_open_disj_Aout', hb_in_disj_Kbdy,
      hCin_gen, hCin_bal, hGood_st_in⟩ :=
    s2p2_restrict_and_transfer P.orient C_rod hdt0 hdt_rin hrin_lt1 h1Rt
      hCrod_gen hCrod_bal hCrod_col hCrod_reg hRaw_inj hCrod_in_out
      S.isCompact_closedCarrier.isClosed T6₁.isCompact_baseCarrier.isClosed
      hCrod_S1_disj_S hCrod_outer_disj_base st.surface T6₁.Φ hCrod_outSt hCrod_finSt hCrod_goodSt
  have hCin_core_pt (u : ClosedD2) : ∃ hlt : ‖r_in' • u.1‖ < 1,
      C_in.disc.core u = C_rod.disc.core ⟨r_in' • u.1, mem_closedBall_zero_iff.mpr hlt.le⟩ := by
    have hlt : ‖r_in' • u.1‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg hrin'_pos.le]
      nlinarith only [hrin'_pos, hrin'_lt1, mem_closedBall_zero_iff.mp u.2, norm_nonneg u.1]
    refine ⟨hlt, ?_⟩
    rw [← discCoreMap4D_eq_core]
    change C_in.disc.extMap (euc2ProdToEuc4 (u.1, 0)) = _
    rw [hCin_ext]; simp only [euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
    exact discCoreMap4D_eq_core C_rod.disc ⟨r_in' • u.1, mem_closedBall_zero_iff.mpr hlt.le⟩
  have hCin_disj_Zrod : Disjoint (range C_in.disc.core) Z_rod := by
    rw [disjoint_left]; rintro _ ⟨u, rfl⟩ hz
    obtain ⟨hlt, hpt⟩ := hCin_core_pt u
    rw [hpt] at hz
    exact disjoint_left.mp hCrod_Zrod ⟨⟨r_in' • u.1, mem_closedBall_zero_iff.mpr hlt.le⟩, hlt, rfl⟩ hz
  -- Step 3: Build `O_bdy` around `b_in` avoiding `S.closedCarrier ∪ T6₁.baseCarrier`!
  obtain ⟨ε_ob, hεob_pos, hεob_sub⟩ :=
    (isCompact_range b_in.isEmbedding.continuous).exists_thickening_subset_open
      (S.isCompact_closedCarrier.isClosed.union T6₁.isCompact_baseCarrier.isClosed).isOpen_compl
      (disjoint_left.mp hb_in_disj_Kbdy)
  let O_bdy : Set M := Metric.thickening (ε_ob / 2) (range b_in.map)
  have hObdy_o : IsOpen O_bdy := Metric.isOpen_thickening
  have hObdy_sub : range b_in.map ⊆ O_bdy := Metric.self_subset_thickening (half_pos hεob_pos) _
  have hObdy_cl_disj : Disjoint (closure O_bdy) (S.closedCarrier ∪ T6₁.baseCarrier) := by
    rw [disjoint_left]; intro y hyCl hyK
    have hyTh : y ∈ Metric.thickening ε_ob (range b_in.map) :=
      (Metric.closure_thickening_subset_cthickening _ _).trans
        (Metric.cthickening_subset_thickening' hεob_pos (half_lt_self hεob_pos) _) hyCl
    exact hεob_sub hyTh hyK
  -- Step 4: Build subtower `T_sub` and verify all clearances via `s2p2_subtower_build_and_goodHits`!
  obtain ⟨hTsub_adm, hTsub_supp_eq, hTsub_W, hTsub_sub_Ω, _, hKrestBase_sub_Zrod,
      hKkeep_cpt, hKkeep_sub_base, hZext_disj_act, hGood_Tsub, hKkeep_disj_R₂, hBase_cov⟩ :=
    s2p2_subtower_build_and_goodHits P1 r_L k i₁ i₂ i₃ i₄ i₅ hisPlus2_false o ht'_bdy rfl
      C_rod C_in hrin_le_rin' hrin'_pos hrin'_lt1 hCin_core_pt hCrod_outer_disj_base hCrod_bdy_mem
      hCrod_caps hCin_disj_Zrod hGood_st_in (hObdy_cl_disj.mono_right subset_union_right)
  -- Step 5: Push down, paired-clear `r₂`, glue back, and build `SwarmLevel4OutletDisk`!
  exact s2p2_pushdown_clear_glue_finalize P1 r_L k T6_tw hCol_eq hBase_eq i₁ i₂ i₃ i₄ i₅ o t' ht'_bdy
    hΩ_o hΩ_obs rfl hUcol_o hVcol_o hε_c0 hAnn_U hΨ_cd hΨ_bij hΨ_maps hΦinv_cd hΦ_left hΦ_right
    C_rod C_in hdc_dt hdt0 hrin_le_rin' hdt_rin' hrin'_pos hrin'_lt1 h1Rt hRt_Rc hρt0 hρt1
    hCrod_Ω hCrod_col hCrod_reg hCrod_det hθ_cd hθ_trig hRaw_inj hCrod_outer_disj_base hCrod_bdy_mem
    hgtw_disj_r2 hAout'_cpt hAout'_disj_S hCin_ext hCin_sub_rod hCin_open_disj_Aout' hb_in_disj_Kbdy
    hCin_gen hCin_bal hCin_disj_Zrod hObdy_o hObdy_sub hObdy_cl_disj
    (fun b₂ => if b₂ = i₂ then dec.h₂ i₁ i₂ else Tower.terminal ((dec.r₂ i₁).outletCircle b₂))
    (by simp only [↓reduceIte]; rfl) _ rfl hTsub_adm hTsub_supp_eq hTsub_W hTsub_sub_Ω
    hKrestBase_sub_Zrod hKkeep_cpt hKkeep_sub_base hZext_disj_act hGood_Tsub hKkeep_disj_R₂ hBase_cov

/-- **UNCONDITIONAL CLOSURE (`k = 0`) OF BKKPR PROP. 18.1 STEP 2 (`P1BStep3Prop181_Step2_MinusFillsG7`)**! -/
theorem p1bStep3_p181s3_step2_uncond :
    P1BStep3Prop181_Step2_MinusFillsG7 :=
  p1bStep3_p181s3_step2_of_P2_only p1bStep3_p181s3_step2_close_P2

end S2P2Close

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_p181s3_step2_close_P2
#print axioms Poincare4DModern.Core.p1bStep3_p181s3_step2_uncond
