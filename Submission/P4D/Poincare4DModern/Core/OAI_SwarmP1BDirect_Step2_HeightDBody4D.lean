import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_HeightDBody_Core4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_Stage1CoreAtlas_Part2

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2 — Module 1B: Arbitrary-Depth `BodyStagesChartD_ST` Realization (`OAI_SwarmP1BDirect_Step2_HeightDBody4D`)

Completes the arbitrary-depth `(n + 1)`-level `.uncapped` OAI body tower realization for ANY
`G : SmoothModelGrope4D b (n + 1)` (in particular height `5`, `n = 4`):
1. `p1bStep2_realize_gropeTower_of_rootAtlas`: inductive realization from a root `IntrinsicStageAtlas_ST`,
2. `BodyStagesChartD_ST` & `p1bStep2_exists_bodyStagesChartD`: full smooth chart with incoming
   product collar, pairwise-disjoint leaf outlet disks, `AllUncappedNonempty`, leaf atlases,
   sector disjointness, and Stage-1 child localization,
3. `p1bStep2_leaf_signed_cap`: signed collar extension of balanced leaf caps via
   `extend_cap_across_torus_collar_ST`.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances, zero legacy
`OAI_SwarmTower_BodyStages4D` imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

open private exists_annular_box_of_mem_nhdsSet_ST baseMap_disj_torusMap_far_ST
  interiorImage_eq_zeroSection_interior_ST
  from Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_BodyStagesRecovery4D

section RealizeAndChart

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 2400000 in
/-- **Arbitrary-Depth Inductive Grope-Tower Realization (`p1bStep2_realize_gropeTower_of_rootAtlas`)**:
Realizes ALL `n + 1` stages of `G : SmoothModelGrope4D b (n + 1)` in ONE smooth regular chart! -/
theorem p1bStep2_realize_gropeTower_of_rootAtlas :
    ∀ {n : ℕ} {K : Set M} {b : FramedDiskBoundary M K}
      (G : SmoothModelGrope4D b (n + 1)) (T : Tower)
      (_hAdm : T.Admissible) (_hMatch : TowerMatchesTree_ST (gropeGenusTree G) T)
      {U_body Extra : Set M} (_hU_open : IsOpen U_body)
      (_hBody_U : SmoothModelGrope4D.bodyCarrier G ⊆ U_body) (_hExtra_U : Extra ⊆ U_body)
      (_hExtra_inter : Extra ∩ SmoothModelGrope4D.bodyCarrier G ⊆ range b.map)
      {s_im : Bool} (E : IntrinsicStageAtlas_ST G.stage (1 / 8) (by norm_num) (by norm_num) s_im)
      (_hE_sub : E.Ψ '' (oaiHandleSites_scaled_A9 G.stage.toThickened.genus G.stage.genus_pos
        (1 / 8) (by norm_num) (by norm_num)).zeroSection ⊆ G.stage.toThickened.thickening ∪ Extra)
      (_hE_base : ∀ z ∈ (oaiHandleSites_scaled_A9 G.stage.toThickened.genus G.stage.genus_pos
        (1 / 8) (by norm_num) (by norm_num)).puncturedDisk,
        E.Ψ ((oaiHandleSites_scaled_A9 G.stage.toThickened.genus G.stage.genus_pos
          (1 / 8) (by norm_num) (by norm_num)).planeInclusion z, 0) ∈
          G.stage.baseMap '' (handleToEuc4 '' puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos) ∪
            Extra),
      Nonempty (GropeInductiveRealization G T U_body E)
  | 0, K, b, G, T, hAdm, hMatch, U_body, Extra, hU_open, hBody_U, hExtra_U, hExtra_inter,
      s_im, E, hE_sub, hE_base => by
      classical
      let g₁ := G.stage.toThickened.genus
      have hg₁ := G.stage.genus_pos
      let C₁ := oaiHandleSites_scaled_A9 g₁ hg₁ (1 / 8) (by norm_num) (by norm_num)
      let p₁ := oaiHandleSite_scaled_A9 g₁ hg₁ (1 / 8) (by norm_num)
      cases T with
      | terminal _ => exact hMatch.elim
      | attach r₁ kid =>
        rename_i m₁
        cases m₁ with
        | partiallyCapped => exact hMatch.elim
        | uncapped =>
          obtain ⟨hSites₁, hKid_term⟩ := hMatch
          obtain ⟨siteEquiv₁, hsiteEquiv₁_val⟩ :
              ∃ e : Fin g₁ ≃ r₁.surface.sites.sites, ∀ j : Fin g₁, (e j).1 = p₁ j :=
            ⟨(oaiHandleSites_scaled_A9_equiv g₁ hg₁ (1 / 8) (by norm_num) (by norm_num)).trans
              (Equiv.subtypeEquiv (Equiv.refl ScaledDisk) (fun x => by rw [hSites₁]; rfl)), fun _ => rfl⟩
          obtain ⟨W_raw, Φ, hW_raw_o, hr₁_sub, hcd_euc, hbij_euc, hΦ_inj, hΦ_eq, hΦ_img, hΦ_att, hΦ_out⟩ :=
            pullback_by_oai_framedSurface_ST E r₁.surface hSites₁
          obtain ⟨hΦ_cd, hΦ_bij⟩ := p1bStep2_pullback_to_complexTwo hW_raw_o hcd_euc hbij_euc
          have hT_supp : (Tower.attach r₁ kid).support = r₁.surface.image := by
            rw [Tower.support, r₁.support_of_single_sheet (by simp), union_eq_left]
            refine iUnion_subset fun o => ?_
            rw [hKid_term o]
            exact (r₁.tips o).trans (r₁.support_of_single_sheet (by simp) ▸ r₁.nostrict)
          have hT_int : (Tower.attach r₁ kid).interiorSupport = r₁.surface.interiorImage := by
            rw [Tower.interiorSupport, hT_supp]; rfl
          have hImg_sub : Φ '' (Tower.attach r₁ kid).support ⊆ G.stage.toThickened.thickening ∪ Extra := by
            rw [hT_supp, hΦ_img]; exact hE_sub
          have hImg_U : Φ '' (Tower.attach r₁ kid).support ⊆ U_body :=
            hImg_sub.trans (union_subset ((gropeStage_sub_body G).trans hBody_U) hExtra_U)
          let W : Set complexTwoSpace := W_raw ∩ Φ ⁻¹' U_body
          have hW_o : IsOpen W := hΦ_cd.continuousOn.isOpen_inter_preimage hW_raw_o hU_open
          have hT_sub_W : (Tower.attach r₁ kid).support ⊆ W := fun z hz =>
            ⟨hr₁_sub (hT_supp ▸ hz), hImg_U (mem_image_of_mem _ hz)⟩
          have hInt_eq : Φ '' (Tower.attach r₁ kid).interiorSupport = E.Ψ '' (C₁.interior ×ˢ ({(0 : ℂ)} : Set ℂ)) := by
            rw [hT_int]; exact interiorImage_eq_zeroSection_interior_ST r₁.surface hSites₁ Φ E.Ψ hΦ_eq
          have hBase_not_sec : ∀ j f, ∀ z ∈ C₁.puncturedDisk,
              E.Ψ (C₁.planeInclusion z, 0) ∉ swarmTerminalSector G.stage j f false := by
            intro j f z hz hsec
            rcases hE_base z hz with hb | he
            · exact disjoint_left.mp (swarm_terminalSector_disjoint_base G.stage j f) hsec hb
            · have hmb : E.Ψ (C₁.planeInclusion z, 0) ∈ range b.map :=
                hExtra_inter ⟨he, gropeStage_sub_body G (swarm_terminalSector_sub_thickening G.stage j f false hsec)⟩
              exact disjoint_left.mp (swarm_terminalSector_disjoint_base G.stage j f) hsec (stage_bdry_sub_baseMap G.stage hmb)
          have hSec_disj : ∀ i : GropeLeafCapIndex G,
              Disjoint (gropeLeafSector G i false) (Φ '' (Tower.attach r₁ kid).support) := by
            intro i
            rw [hT_supp, hΦ_img]
            rcases i with ⟨j, ⟨⟩ | ⟨⟩⟩
            · exact swarm_terminalSector_disjoint_atlas_of_base G.stage E j .first (hBase_not_sec j .first)
            · exact swarm_terminalSector_disjoint_atlas_of_base G.stage E j .second (hBase_not_sec j .second)
          have hKidTermUnit (o : r₁.Outlet) : (kid o).Terminal ≃ Unit := by
            rw [hKid_term o]; exact Equiv.refl Unit
          let eTerm : (Tower.attach r₁ kid).Terminal ≃ GropeLeafCapIndex G :=
            { toFun := fun ⟨o, _⟩ =>
                ⟨siteEquiv₁.symm o.1.1, match o.1.2 with | .first => .inl () | .second => .inr ()⟩
              invFun := fun ⟨j, s⟩ =>
                match s with
                | .inl () => ⟨⟨(siteEquiv₁ j, .first), Or.inl rfl⟩, (hKidTermUnit _).symm ()⟩
                | .inr () => ⟨⟨(siteEquiv₁ j, .second), Or.inl rfl⟩, (hKidTermUnit _).symm ()⟩
              left_inv := fun ⟨o, u⟩ => by
                rcases o with ⟨⟨p, f⟩, hf⟩
                cases f
                · have ho : (⟨(siteEquiv₁ (siteEquiv₁.symm p), TorusFactor.first), Or.inl rfl⟩ : r₁.Outlet) =
                      ⟨(p, .first), hf⟩ := Subtype.ext (Prod.ext (siteEquiv₁.apply_symm_apply p) rfl)
                  refine Sigma.ext ho ?_
                  have hsub : ∀ o' : r₁.Outlet, Subsingleton (kid o').Terminal := fun o' => (hKidTermUnit o').subsingleton
                  exact (Equiv.cast_eq_iff_heq (congrArg (fun x => (kid x).Terminal) ho)).mp
                    (@Subsingleton.elim _ (hsub _) _ _)
                · have ho : (⟨(siteEquiv₁ (siteEquiv₁.symm p), TorusFactor.second), Or.inl rfl⟩ : r₁.Outlet) =
                      ⟨(p, .second), hf⟩ := Subtype.ext (Prod.ext (siteEquiv₁.apply_symm_apply p) rfl)
                  refine Sigma.ext ho ?_
                  have hsub : ∀ o' : r₁.Outlet, Subsingleton (kid o').Terminal := fun o' => (hKidTermUnit o').subsingleton
                  exact (Equiv.cast_eq_iff_heq (congrArg (fun x => (kid x).Terminal) ho)).mp
                    (@Subsingleton.elim _ (hsub _) _ _)
              right_inv := fun ⟨j, s⟩ => by
                cases s with
                | inl a =>
                    cases a
                    exact Sigma.ext (siteEquiv₁.symm_apply_apply j) (by
                      have hj : siteEquiv₁.symm (siteEquiv₁ j) = j := siteEquiv₁.symm_apply_apply j
                      revert hj; generalize siteEquiv₁.symm (siteEquiv₁ j) = j'; rintro rfl; rfl)
                | inr a =>
                    cases a
                    exact Sigma.ext (siteEquiv₁.symm_apply_apply j) (by
                      have hj : siteEquiv₁.symm (siteEquiv₁ j) = j := siteEquiv₁.symm_apply_apply j
                      revert hj; generalize siteEquiv₁.symm (siteEquiv₁ j) = j'; rintro rfl; rfl) }
          have hLeafAtlas (t : (Tower.attach r₁ kid).Terminal) :
              GropeLeafAtlasBundle G (Tower.attach r₁ kid) Φ eTerm t := by
            rcases t with ⟨⟨⟨p, f⟩, hf⟩, u⟩
            let o : r₁.Outlet := ⟨(p, f), hf⟩
            let j := siteEquiv₁.symm p
            have htw : r₁.surface.twists (p₁ j) f = 1 := by
              have hfree := r₁.freeFactorUntwisted (siteEquiv₁ j, f) (Or.inl rfl)
              simpa [FramedSurface.outletRotation, hsiteEquiv₁_val j] using hfree
            have hraw := hΦ_out j f
            dsimp only at hraw
            rw [show r₁.surface.twists (oaiHandleSite_scaled_A9 g₁ hg₁ (1 / 8) (by norm_num) j) f = 1 from htw] at hraw
            have hmem_j : p₁ j ∈ r₁.surface.sites.sites := hSites₁.symm ▸ ⟨j, rfl⟩
            have hval_eq : (⟨p₁ j, hmem_j⟩ : r₁.surface.sites.sites) = p :=
              Subtype.ext ((hsiteEquiv₁_val j).symm.trans (congrArg Subtype.val (siteEquiv₁.apply_symm_apply p)))
            have hpair_eq : ((⟨p₁ j, hmem_j⟩ : r₁.surface.sites.sites), f) = (p, f) :=
              Prod.ext hval_eq rfl
            have hchart_eq : ((Tower.attach r₁ kid).terminalBoundary ⟨o, u⟩).chart =
                (r₁.surface.outgoingBoundary (⟨p₁ j, hmem_j⟩, f)).chart := by
              change ((kid o).terminalBoundary u).chart = _
              have hko : ∀ (T' : Tower) (h : T' = .terminal (r₁.outletCircle o)) (u' : T'.Terminal),
                  (T'.terminalBoundary u').chart = (r₁.outletCircle o).chart := by
                rintro _ rfl _; rfl
              rw [hko (kid o) (hKid_term o) u]
              change (r₁.surface.outgoingBoundary (p, f)).chart = _
              rw [hpair_eq]
            refine {
              b_leaf := b, S_leaf := G.stage, j_leaf := j, f_leaf := f, s_im := s_im, E_leaf := E,
              S_sub_body := gropeStage_sub_body G,
              bdy_eq := by cases f <;> rfl,
              sector_eq := fun closed => by cases f <;> rfl,
              outlet_germ := by rw [hchart_eq]; exact hraw }
          refine ⟨{
            W := W, Φ := Φ, openW := hW_o, supp_sub := hT_sub_W,
            smooth := hΦ_cd.mono inter_subset_left,
            regular := fun z hz => hΦ_bij z hz.1,
            inj_supp := hT_supp.symm ▸ hΦ_inj,
            img_U := by rintro _ ⟨_, hz, rfl⟩; exact hz.2,
            att_germ := hΦ_att,
            supp_img_sub := by rw [hT_supp, hΦ_img]; exact subset_union_left,
            int_img_sub := by rw [hInt_eq]; exact subset_union_left.trans (subset_union_left.trans subset_union_left),
            sector_disj := hSec_disj,
            leafEquiv := eTerm,
            leafAtlas := hLeafAtlas,
            root_surface_img := fun r₁' kid' hEq => by cases hEq; exact hΦ_img,
            root_child_sub := fun h0 => by cases h0 }⟩
  | m + 1, K, b, G, T, hAdm, hMatch, U_body, Extra, hU_open, hBody_U, hExtra_U, hExtra_inter,
      s_im, E, hE_sub, hE_base => by
      classical
      let g₁ := G.stage.toThickened.genus
      have hg₁ := G.stage.genus_pos
      let C₁ := oaiHandleSites_scaled_A9 g₁ hg₁ (1 / 8) (by norm_num) (by norm_num)
      let p₁ := oaiHandleSite_scaled_A9 g₁ hg₁ (1 / 8) (by norm_num)
      cases T with
      | terminal _ => exact hMatch.elim
      | attach r₁ kid =>
        rename_i m₁
        cases m₁ with
        | partiallyCapped => exact hMatch.elim
        | uncapped =>
          obtain ⟨hSites₁, hMatchKid⟩ := hMatch
          let siteEquiv₁ : Fin g₁ ≃ r₁.surface.sites.sites :=
            (oaiHandleSites_scaled_A9_equiv g₁ hg₁ (1 / 8) (by norm_num) (by norm_num)).trans
              (Equiv.subtypeEquiv (Equiv.refl ScaledDisk) (fun x => by rw [hSites₁]; rfl))
          have hsiteEquiv₁_val (j : Fin g₁) : (siteEquiv₁ j).1 = p₁ j := rfl
          obtain ⟨W₁_raw, Φ₁, hW₁_raw_o, hr₁_sub, hcd₁_euc, hbij₁_euc, hΦ₁_inj, hΦ₁_eq, hΦ₁_img, hΦ₁_att, hΦ₁_out⟩ :=
            pullback_by_oai_framedSurface_ST E r₁.surface hSites₁
          obtain ⟨hΦ₁_cd, hΦ₁_bij⟩ := p1bStep2_pullback_to_complexTwo hW₁_raw_o hcd₁_euc hbij₁_euc
          have hr₁_supp_eq : r₁.support = r₁.surface.image := r₁.support_of_single_sheet (by simp)
          have hr₁_int_eq : r₁.interiorSupport = r₁.surface.interiorImage := by
            rw [r₁.interiorSupport_eq, hr₁_supp_eq]; rfl
          have hΦ₁_U_supp : Φ₁ '' r₁.support ⊆ U_body := by
            rw [hr₁_supp_eq, hΦ₁_img]
            exact hE_sub.trans (union_subset ((gropeStage_sub_body G).trans hBody_U) hExtra_U)
          let W₁ : Set complexTwoSpace := W₁_raw ∩ Φ₁ ⁻¹' U_body
          have hW₁_o : IsOpen W₁ := hΦ₁_cd.continuousOn.isOpen_inter_preimage hW₁_raw_o hU_open
          have hr₁_sub_W₁ : r₁.support ⊆ W₁ := fun z hz =>
            ⟨hr₁_sub (hr₁_supp_eq ▸ hz), hΦ₁_U_supp (mem_image_of_mem _ hz)⟩
          have hΦ₁_int_eq : Φ₁ '' r₁.interiorSupport = E.Ψ '' (C₁.interior ×ˢ ({(0 : ℂ)} : Set ℂ)) := by
            rw [hr₁_int_eq]; exact interiorImage_eq_zeroSection_interior_ST r₁.surface hSites₁ Φ₁ E.Ψ hΦ₁_eq
          have hE₁_base_disj : ∀ (j : Fin g₁), ∀ z ∈ C₁.puncturedDisk,
              ∀ (θφ : BoundaryS1 × BoundaryS1) (v : Euc2),
                θφ ∈ torusPunctured2D →
                1 < ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 →
                ‖v‖ ≤ 1 → v ≠ 0 →
                E.Ψ (C₁.planeInclusion z, 0) ≠ G.stage.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v) := by
            intro j z hz θφ v hθφ hdist hv _ hEq
            rcases hE_base z hz with hb | he
            · exact baseMap_disj_torusMap_far_ST G.stage j hb hθφ hdist hv hEq
            · have hmemT : G.stage.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v) ∈ G.stage.toThickened.thickening :=
                G.stage.thickening_eq ▸ Or.inr (mem_iUnion.mpr ⟨j,
                  ⟨torusThickMap θφ.1.1 θφ.2.1 v,
                    ⟨(θφ, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), ⟨hθφ, trivial⟩, rfl⟩, rfl⟩⟩)
              have hmb : E.Ψ (C₁.planeInclusion z, 0) ∈ range b.map :=
                hExtra_inter ⟨he, gropeStage_sub_body G (hEq ▸ hmemT)⟩
              exact baseMap_disj_torusMap_far_ST G.stage j (stage_bdry_sub_baseMap G.stage hmb) hθφ hdist hv hEq
          have hex_E₂ (j : Fin g₁) (f : TorusFactor) :
              let Gc := gropeChild G j f
              let side : Bool := match f with | .first => false | .second => true
              let s_im₂ : Bool := stage2OutImSign_ST side (E.oriPos j) s_im
              let C₂ := oaiHandleSites_scaled_A9 Gc.stage.toThickened.genus Gc.stage.genus_pos (1 / 8) (by norm_num) (by norm_num)
              ∃ E₂ : IntrinsicStageAtlas_ST Gc.stage (1 / 8) (by norm_num) (by norm_num) s_im₂,
                (E₂.Ψ ∘ C₂.thickenedBase =ᶠ[𝓝ˢ attachingCircle] E.Ψ ∘ C₁.outletChart (p₁ j) f 1) ∧
                (E₂.Ψ '' C₂.zeroSection ⊆ Gc.stage.toThickened.thickening ∪ G.stage.torusMap j '' modelPuncturedTorus4D) ∧
                Disjoint (E₂.Ψ '' (C₂.interior ×ˢ ({(0 : ℂ)} : Set ℂ))) (E.Ψ '' C₁.zeroSection) ∧
                (∀ x ∈ C₂.interior ×ˢ ({(0 : ℂ)} : Set ℂ),
                  E₂.Ψ x ∈ Gc.stage.toThickened.thickening ∨ E₂.Ψ x ∈ swarmTerminalSector G.stage j f false) ∧
                (∀ z ∈ C₂.puncturedDisk,
                  E₂.Ψ (C₂.planeInclusion z, 0) ∈
                    Gc.stage.baseMap '' (handleToEuc4 '' puncturedDiscBase Gc.stage.toThickened.genus Gc.stage.genus_pos) ∪
                      G.stage.torusMap j '' modelPuncturedTorus4D) := by
            intro Gc side s_im₂ C₂
            have hInter := gropeChild_stage_inter_parent G j f
            have hDisj : Disjoint (E.Ψ '' C₁.zeroSection)
                (Gc.stage.toThickened.thickening \ range (match f with
                  | .first => G.stage.toThickened.basisA j
                  | .second => G.stage.toThickened.basisB j).map) := by
              rw [disjoint_left]
              intro y hyE hyS
              rcases hE_sub hyE with hyS1 | hyEx
              · exact hyS.2 (hInter ▸ ⟨hyS.1, hyS1⟩)
              · have hyb : y ∈ range b.map :=
                  hExtra_inter ⟨hyEx, gropeChild_body_sub G j f (gropeStage_sub_body Gc hyS.1)⟩
                exact hyS.2 (hInter ▸ ⟨hyS.1, G.stage.toThickened.bdry_subset hyb⟩)
            obtain ⟨E₂, hcol, hsub, hdisj1, hclass, hbase2⟩ :=
              exists_stage2_atlas_with_base_sector_ST G.stage E j f Gc.stage hInter hDisj (hE₁_base_disj j)
            refine ⟨E₂, hcol, hsub, hdisj1, fun x hx => ?_, hbase2⟩
            rcases hclass x hx with h | ⟨θφ, v, _, hdist, hv, hsg, hEq⟩
            · exact Or.inl h
            · refine Or.inr ⟨θφ, v, hdist, hv, ?_, hEq⟩
              cases f <;> simpa [side] using hsg
          choose E₂_jf hE₂_col hE₂_sub hE₂_disj1 hE₂_class hE₂_base using hex_E₂
          have hex_child (o : r₁.Outlet) :
              let j := siteEquiv₁.symm o.1.1
              let f := o.1.2
              Nonempty (GropeInductiveRealization (gropeChild G j f) (kid o) U_body (E₂_jf j f)) := by
            intro j f
            have hmem_j : p₁ j ∈ r₁.surface.sites.sites := hSites₁.symm ▸ ⟨j, rfl⟩
            have ho_eq : o = ⟨(⟨p₁ j, hmem_j⟩, f), Or.inl rfl⟩ := by
              apply Subtype.ext; apply Prod.ext
              · exact Subtype.ext (congrArg Subtype.val (siteEquiv₁.apply_symm_apply o.1.1)).symm
              · rfl
            have hMatch_o : TowerMatchesTree_ST (gropeGenusTree (gropeChild G j f)) (kid o) := by
              rw [ho_eq]
              cases f with
              | first => exact hMatchKid j .first hmem_j
              | second => exact hMatchKid j .second hmem_j
            have hTor_U : G.stage.torusMap j '' modelPuncturedTorus4D ⊆ U_body :=
              ((subset_iUnion (fun l => G.stage.torusMap l '' modelPuncturedTorus4D) j).trans
                (by rw [G.stage.thickening_eq]; exact subset_union_right)).trans
                ((gropeStage_sub_body G).trans hBody_U)
            have hTor_inter : (G.stage.torusMap j '' modelPuncturedTorus4D) ∩
                SmoothModelGrope4D.bodyCarrier (gropeChild G j f) ⊆
                range (match f with | .first => G.stage.toThickened.basisA j | .second => G.stage.toThickened.basisB j).map := by
              intro y hy
              have hyS1 : y ∈ G.stage.toThickened.thickening :=
                G.stage.thickening_eq ▸ Or.inr (mem_iUnion.mpr ⟨j, hy.1⟩)
              exact (gropeChild_inter_stage G j f).subset ⟨hy.2, hyS1⟩
            exact p1bStep2_realize_gropeTower_of_rootAtlas (gropeChild G j f) (kid o)
              (hAdm.1 o) hMatch_o hU_open ((gropeChild_body_sub G j f).trans hBody_U)
              hTor_U hTor_inter (E₂_jf j f) (hE₂_sub j f) (hE₂_base j f)
          let R_c : ∀ o : r₁.Outlet,
              GropeInductiveRealization (gropeChild G (siteEquiv₁.symm o.1.1) o.1.2) (kid o) U_body
                (E₂_jf (siteEquiv₁.symm o.1.1) o.1.2) := fun o => (hex_child o).some
          have hRc_int_class (o : r₁.Outlet) :
              (R_c o).Φ '' (kid o).interiorSupport ⊆
                SmoothModelGrope4D.bodyCarrier (gropeChild G (siteEquiv₁.symm o.1.1) o.1.2) ∪
                  swarmTerminalSector G.stage (siteEquiv₁.symm o.1.1) o.1.2 false := by
            intro y hy
            have hsub := (R_c o).int_img_sub hy
            rcases hsub with ((hE | hA) | hB) | hT
            · rcases hE with ⟨x, hx, rfl⟩
              rcases hE₂_class (siteEquiv₁.symm o.1.1) o.1.2 x hx with hs | hsec
              · exact Or.inl (gropeStage_sub_body _ hs)
              · exact Or.inr hsec
            · exact Or.inl (subset_union_left (subset_union_right hA))
            · exact Or.inl (subset_union_right hB)
            · obtain ⟨l, hl⟩ := mem_iUnion.mp hT
              exact Or.inl (gropeStage_sub_body _
                ((gropeChild G (siteEquiv₁.symm o.1.1) o.1.2).stage.thickening_eq ▸ Or.inr (mem_iUnion.mpr ⟨l, hl⟩)))
          have hGerm_c (o : r₁.Outlet) : (R_c o).Φ =ᶠ[𝓝ˢ (r₁.outletCircle o).support] Φ₁ := by
            rcases o with ⟨⟨p, f⟩, hf⟩
            let j := siteEquiv₁.symm p
            have htw : r₁.surface.twists (p₁ j) f = 1 := by
              have hfree := r₁.freeFactorUntwisted (siteEquiv₁ j, f) (Or.inl rfl)
              simpa [FramedSurface.outletRotation, hsiteEquiv₁_val j] using hfree
            have hraw := hΦ₁_out j f
            dsimp only at hraw
            rw [show r₁.surface.twists (oaiHandleSite_scaled_A9 g₁ hg₁ (1 / 8) (by norm_num) j) f = 1 from htw] at hraw
            have hmem_j : p₁ j ∈ r₁.surface.sites.sites := hSites₁.symm ▸ ⟨j, rfl⟩
            have hval_eq : (⟨p₁ j, hmem_j⟩ : r₁.surface.sites.sites) = p :=
              Subtype.ext (congrArg Subtype.val (siteEquiv₁.apply_symm_apply p))
            have hpair_eq : ((⟨p₁ j, hmem_j⟩ : r₁.surface.sites.sites), f) = (p, f) :=
              Prod.ext hval_eq rfl
            have h2 : Φ₁ ∘ (r₁.outletCircle ⟨(p, f), hf⟩).chart =ᶠ[𝓝ˢ attachingCircle] E.Ψ ∘ C₁.outletChart (p₁ j) f 1 := by
              change Φ₁ ∘ (r₁.surface.outgoingBoundary (p, f)).chart =ᶠ[𝓝ˢ attachingCircle] _
              rw [← hpair_eq]; exact hraw
            have h1 : (R_c ⟨(p, f), hf⟩).Φ ∘ (kid ⟨(p, f), hf⟩).attachingBoundary.chart =ᶠ[𝓝ˢ attachingCircle]
                E.Ψ ∘ C₁.outletChart (p₁ j) f 1 := (R_c ⟨(p, f), hf⟩).att_germ.trans (hE₂_col j f)
            have h1' : (R_c ⟨(p, f), hf⟩).Φ ∘ (r₁.outletCircle ⟨(p, f), hf⟩).chart =ᶠ[𝓝ˢ attachingCircle]
                Φ₁ ∘ (r₁.outletCircle ⟨(p, f), hf⟩).chart :=
              (((hAdm.entry ⟨(p, f), hf⟩).symm.fun_comp (R_c ⟨(p, f), hf⟩).Φ).trans h1).trans h2.symm
            exact p1bStep2_eventuallyEq_of_diffeoComp (r₁.outletCircle ⟨(p, f), hf⟩) h1'
          have hDisj_root (o : r₁.Outlet) : Disjoint ((R_c o).Φ '' (kid o).interiorSupport) (Φ₁ '' r₁.support) := by
            let j := siteEquiv₁.symm o.1.1
            let f := o.1.2
            rw [hr₁_supp_eq, hΦ₁_img, disjoint_left]
            intro y hy hyE
            have hy_c := (R_c o).int_img_sub hy
            rcases hy_c with ((hE2 | hA) | hB) | hT
            · exact disjoint_left.mp (hE₂_disj1 j f) hE2 hyE
            · obtain ⟨l, hl⟩ := mem_iUnion.mp hA
              have hyB : y ∈ SmoothModelGrope4D.bodyCarrier (gropeChild G j f) :=
                (subset_iUnion (fun l' => SmoothModelGrope4D.bodyCarrier ((gropeChild G j f).childA l')) l).trans
                  (subset_union_right.trans subset_union_left) hl
              have hy_nBdy : y ∉ range (match f with | .first => G.stage.toThickened.basisA j | .second => G.stage.toThickened.basisB j).map := by
                intro hb
                have hba : y ∈ range ((gropeChild G j f).stage.toThickened.basisA l).map :=
                  (gropeChild G j f).childA_inter_stage l ▸ ⟨hl, (gropeChild G j f).stage.toThickened.bdry_subset hb⟩
                exact disjoint_left.mp ((gropeChild G j f).stage.torus_disjoint_bdry l)
                  (swarm_terminalSector_sub_torus _ l .first true (swarm_basis_sub_terminalSector _ l .first hba)) hb
              rcases hE_sub hyE with hyS1 | hyEx
              · exact hy_nBdy (gropeChild_inter_stage G j f ▸ ⟨hyB, hyS1⟩)
              · exact hy_nBdy (gropeChild_inter_stage G j f ▸ ⟨hyB, G.stage.toThickened.bdry_subset
                  (hExtra_inter ⟨hyEx, gropeChild_body_sub G j f hyB⟩)⟩)
            · obtain ⟨l, hl⟩ := mem_iUnion.mp hB
              have hyB : y ∈ SmoothModelGrope4D.bodyCarrier (gropeChild G j f) :=
                (subset_iUnion (fun l' => SmoothModelGrope4D.bodyCarrier ((gropeChild G j f).childB l')) l).trans
                  subset_union_right hl
              have hy_nBdy : y ∉ range (match f with | .first => G.stage.toThickened.basisA j | .second => G.stage.toThickened.basisB j).map := by
                intro hb
                have hbb : y ∈ range ((gropeChild G j f).stage.toThickened.basisB l).map :=
                  (gropeChild G j f).childB_inter_stage l ▸ ⟨hl, (gropeChild G j f).stage.toThickened.bdry_subset hb⟩
                exact disjoint_left.mp ((gropeChild G j f).stage.torus_disjoint_bdry l)
                  (swarm_terminalSector_sub_torus _ l .second true (swarm_basis_sub_terminalSector _ l .second hbb)) hb
              rcases hE_sub hyE with hyS1 | hyEx
              · exact hy_nBdy (gropeChild_inter_stage G j f ▸ ⟨hyB, hyS1⟩)
              · exact hy_nBdy (gropeChild_inter_stage G j f ▸ ⟨hyB, G.stage.toThickened.bdry_subset
                  (hExtra_inter ⟨hyEx, gropeChild_body_sub G j f hyB⟩)⟩)
            · obtain ⟨l, hl⟩ := mem_iUnion.mp hT
              have hyB : y ∈ SmoothModelGrope4D.bodyCarrier (gropeChild G j f) :=
                gropeStage_sub_body (gropeChild G j f)
                  ((gropeChild G j f).stage.thickening_eq ▸ Or.inr (mem_iUnion.mpr ⟨l, hl⟩))
              have hy_nBdy : y ∉ range (match f with | .first => G.stage.toThickened.basisA j | .second => G.stage.toThickened.basisB j).map :=
                fun hb => disjoint_left.mp ((gropeChild G j f).stage.torus_disjoint_bdry l) hl hb
              rcases hE_sub hyE with hyS1 | hyEx
              · exact hy_nBdy (gropeChild_inter_stage G j f ▸ ⟨hyB, hyS1⟩)
              · exact hy_nBdy (gropeChild_inter_stage G j f ▸ ⟨hyB, G.stage.toThickened.bdry_subset
                  (hExtra_inter ⟨hyEx, gropeChild_body_sub G j f hyB⟩)⟩)
          have hDisj_pw : Pairwise fun o₁ o₂ : r₁.Outlet =>
              Disjoint ((R_c o₁).Φ '' (kid o₁).interiorSupport) ((R_c o₂).Φ '' (kid o₂).interiorSupport) := by
            intro o₁ o₂ hne
            let j₁ := siteEquiv₁.symm o₁.1.1; let f₁ := o₁.1.2
            let j₂ := siteEquiv₁.symm o₂.1.1; let f₂ := o₂.1.2
            have hne_jf : j₁ ≠ j₂ ∨ f₁ ≠ f₂ := by
              by_contra h; push Not at h
              apply hne; apply Subtype.ext; apply Prod.ext
              · exact siteEquiv₁.symm.injective h.1
              · exact h.2
            have hne_jf_rev : j₂ ≠ j₁ ∨ f₂ ≠ f₁ := hne_jf.imp Ne.symm Ne.symm
            refine Disjoint.mono (hRc_int_class o₁) (hRc_int_class o₂) ?_
            refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨gropeChild_pw_disj G hne_jf, ?_⟩,
              disjoint_union_right.mpr ⟨?_, ?_⟩⟩
            · rw [disjoint_left]
              intro y hyB hySec
              have hyS1 : y ∈ G.stage.toThickened.thickening :=
                swarm_terminalSector_sub_thickening G.stage j₂ f₂ false hySec
              have hyBdy : y ∈ range (match f₁ with | .first => G.stage.toThickened.basisA j₁ | .second => G.stage.toThickened.basisB j₁).map :=
                gropeChild_inter_stage G j₁ f₁ ▸ ⟨hyB, hyS1⟩
              exact disjoint_left.mp (swarm_terminalSector_disjoint_other_closed G.stage j₂ j₁ f₂ f₁ hne_jf_rev)
                hySec (swarm_basis_sub_terminalSector G.stage j₁ f₁ hyBdy)
            · rw [disjoint_left]
              intro y hySec hyB
              have hyS1 : y ∈ G.stage.toThickened.thickening :=
                swarm_terminalSector_sub_thickening G.stage j₁ f₁ false hySec
              have hyBdy : y ∈ range (match f₂ with | .first => G.stage.toThickened.basisA j₂ | .second => G.stage.toThickened.basisB j₂).map :=
                gropeChild_inter_stage G j₂ f₂ ▸ ⟨hyB, hyS1⟩
              exact disjoint_left.mp (swarm_terminalSector_disjoint_other_closed G.stage j₁ j₂ f₁ f₂ hne_jf)
                hySec (swarm_basis_sub_terminalSector G.stage j₂ f₂ hyBdy)
            · exact (swarm_terminalSector_disjoint_other_closed G.stage j₁ j₂ f₁ f₂ hne_jf).mono_right
                (swarm_terminalSector_strict_sub_closed G.stage j₂ f₂)
          obtain ⟨W_g, Φ_g, hWg_o, hT_sub_Wg, hΦg_cd, hΦg_bij, hΦg_inj, hΦg_U, hΦg_r1, hΦg_kid,
              hImg_supp, hImg_int⟩ :=
            p1bStep2_glue_stage_children r₁ kid hAdm hW₁_o hr₁_sub_W₁
              (hΦ₁_cd.mono inter_subset_left) (fun z hz => hΦ₁_bij z hz.1) (hr₁_supp_eq.symm ▸ hΦ₁_inj)
              (by rintro _ ⟨_, hz, rfl⟩; exact hz.2)
              (fun o => (R_c o).W) (fun o => (R_c o).Φ) (fun o => (R_c o).openW)
              (fun o => (R_c o).supp_sub) (fun o => (R_c o).smooth) (fun o => (R_c o).regular)
              (fun o => (R_c o).inj_supp) (fun o => (R_c o).img_U)
              hGerm_c hDisj_root hDisj_pw
          have hSec_disj : ∀ i : GropeLeafCapIndex G,
              Disjoint (gropeLeafSector G i false) (Φ_g '' (Tower.attach r₁ kid).support) := by
            intro i
            rw [hImg_supp, disjoint_union_right]
            refine ⟨?_, disjoint_iUnion_right.mpr fun o => ?_⟩
            · rw [hr₁_supp_eq, hΦ₁_img, disjoint_left]
              intro y hy hyE
              rcases hE_sub hyE with hyS1 | hyEx
              · exact disjoint_left.mp (gropeLeafSector_disjoint_stage1 G i) hy hyS1
              · have hyb : y ∈ range b.map :=
                  hExtra_inter ⟨hyEx, gropeLeafSector_sub_body G i false hy⟩
                exact disjoint_left.mp (gropeLeafSector_disjoint_bdry G i) hy hyb
            · rcases o with ⟨⟨p, f⟩, hf⟩
              rcases i with ⟨j₀, s₀ | s₀⟩
              · by_cases hsame : siteEquiv₁.symm p = j₀ ∧ f = .first
                · rcases hsame with ⟨hj, rfl⟩
                  subst hj
                  exact ((R_c ⟨(p, .first), hf⟩).sector_disj s₀).mono_right (image_mono (kid _).nostrict)
                · have hne_jf : j₀ ≠ siteEquiv₁.symm p ∨ TorusFactor.first ≠ f := by
                    by_contra h; push Not at h; exact hsame ⟨h.1.symm, h.2.symm⟩
                  refine Disjoint.mono_right (hRc_int_class ⟨(p, f), hf⟩) (disjoint_union_right.mpr ⟨?_, ?_⟩)
                  · exact (gropeChild_pw_disj G hne_jf).mono_left (gropeLeafSector_sub_body (G.childA j₀) s₀ false)
                  · exact (gropeLeafSector_disjoint_stage1 G ⟨j₀, .inl s₀⟩).mono_right
                      (swarm_terminalSector_sub_thickening G.stage (siteEquiv₁.symm p) f false)
              · by_cases hsame : siteEquiv₁.symm p = j₀ ∧ f = .second
                · rcases hsame with ⟨hj, rfl⟩
                  subst hj
                  exact ((R_c ⟨(p, .second), hf⟩).sector_disj s₀).mono_right (image_mono (kid _).nostrict)
                · have hne_jf : j₀ ≠ siteEquiv₁.symm p ∨ TorusFactor.second ≠ f := by
                    by_contra h; push Not at h; exact hsame ⟨h.1.symm, h.2.symm⟩
                  refine Disjoint.mono_right (hRc_int_class ⟨(p, f), hf⟩) (disjoint_union_right.mpr ⟨?_, ?_⟩)
                  · exact (gropeChild_pw_disj G hne_jf).mono_left (gropeLeafSector_sub_body (G.childB j₀) s₀ false)
                  · exact (gropeLeafSector_disjoint_stage1 G ⟨j₀, .inr s₀⟩).mono_right
                      (swarm_terminalSector_sub_thickening G.stage (siteEquiv₁.symm p) f false)
          -- Clean terminal equivalence via `Equiv.sigmaCongr`:
          let eOut : r₁.Outlet ≃ Σ j : Fin g₁, TorusFactor :=
            { toFun := fun o => ⟨siteEquiv₁.symm o.1.1, o.1.2⟩
              invFun := fun p => ⟨(siteEquiv₁ p.1, p.2), Or.inl rfl⟩
              left_inv := fun ⟨⟨p, f⟩, hf⟩ => Subtype.ext (Prod.ext (siteEquiv₁.apply_symm_apply p) rfl)
              right_inv := fun ⟨j, f⟩ => Sigma.ext (siteEquiv₁.symm_apply_apply j) HEq.rfl }
          let eStep1 : (Tower.attach r₁ kid).Terminal ≃
              Σ p : (Σ j : Fin g₁, TorusFactor), GropeLeafCapIndex (gropeChild G p.1 p.2) :=
            Equiv.sigmaCongr eOut fun o => (R_c o).leafEquiv
          let eStep2 : (Σ p : (Σ j : Fin g₁, TorusFactor), GropeLeafCapIndex (gropeChild G p.1 p.2)) ≃
              GropeLeafCapIndex G :=
            { toFun := fun ⟨⟨j, f⟩, i⟩ => match f, i with
                | .first, i => ⟨j, .inl i⟩
                | .second, i => ⟨j, .inr i⟩
              invFun := fun ⟨j, s⟩ => match s with
                | .inl i => ⟨⟨j, .first⟩, i⟩
                | .inr i => ⟨⟨j, .second⟩, i⟩
              left_inv := fun ⟨⟨j, f⟩, i⟩ => by cases f <;> rfl
              right_inv := fun ⟨j, s⟩ => by cases s <;> rfl }
          let eTerm : (Tower.attach r₁ kid).Terminal ≃ GropeLeafCapIndex G := eStep1.trans eStep2
          have hLeafAtlas (t : (Tower.attach r₁ kid).Terminal) :
              GropeLeafAtlasBundle G (Tower.attach r₁ kid) Φ_g eTerm t := by
            rcases t with ⟨o, u⟩
            let B_u := (R_c o).leafAtlas u
            have hgerm_u : (Φ_g ∘ ((kid o).terminalBoundary u).chart) =ᶠ[𝓝ˢ attachingCircle]
                ((R_c o).Φ ∘ ((kid o).terminalBoundary u).chart) := by
              rw [Filter.EventuallyEq, eventually_nhdsSet_iff_forall]
              intro z hz
              have hpt : ((kid o).terminalBoundary u).chart z ∈ (kid o).support :=
                (kid o).outlet_subset u (mem_image_of_mem _ hz)
              have hcont : ContinuousAt ((kid o).terminalBoundary u).chart z :=
                (((kid o).terminalBoundary u).diffeoOn.localDiffeoAt z hz).smoothAt.continuousAt
              exact ((hΦg_kid o).filter_mono (nhds_le_nhdsSet hpt)).comp_tendsto hcont
            refine {
              b_leaf := B_u.b_leaf, S_leaf := B_u.S_leaf, j_leaf := B_u.j_leaf, f_leaf := B_u.f_leaf,
              s_im := B_u.s_im, E_leaf := B_u.E_leaf,
              S_sub_body := B_u.S_sub_body.trans (gropeChild_body_sub G (siteEquiv₁.symm o.1.1) o.1.2),
              bdy_eq := by
                have h := B_u.bdy_eq
                rcases o with ⟨⟨p, f⟩, hf⟩
                cases f <;> exact h,
              sector_eq := fun closed => by
                have h := B_u.sector_eq closed
                rcases o with ⟨⟨p, f⟩, hf⟩
                cases f <;> exact h,
              outlet_germ := hgerm_u.trans B_u.outlet_germ }
          have hAtt_g : (Φ_g ∘ r₁.surface.attachingBoundary.chart) =ᶠ[𝓝ˢ attachingCircle]
              (E.Ψ ∘ C₁.thickenedBase) := by
            have h1 : (Φ_g ∘ r₁.surface.attachingBoundary.chart) =ᶠ[𝓝ˢ attachingCircle]
                (Φ₁ ∘ r₁.surface.attachingBoundary.chart) := by
              rw [Filter.EventuallyEq, eventually_nhdsSet_iff_forall]
              intro z hz
              have hpt : r₁.surface.attachingBoundary.chart z ∈ r₁.support :=
                r₁.inlet_subset (mem_image_of_mem _ hz)
              have hcont : ContinuousAt r₁.surface.attachingBoundary.chart z :=
                (r₁.surface.attachingBoundary.diffeoOn.localDiffeoAt z hz).smoothAt.continuousAt
              exact (hΦg_r1.filter_mono (nhds_le_nhdsSet hpt)).comp_tendsto hcont
            exact h1.trans hΦ₁_att
          refine ⟨{
            W := W_g, Φ := Φ_g, openW := hWg_o, supp_sub := hT_sub_Wg,
            smooth := hΦg_cd, regular := hΦg_bij, inj_supp := hΦg_inj, img_U := hΦg_U,
            att_germ := hAtt_g,
            supp_img_sub := by
              rw [hImg_supp, hr₁_supp_eq, hΦ₁_img]
              refine union_subset subset_union_left (iUnion_subset fun o => ?_)
              exact (hRc_int_class o).trans (union_subset
                ((gropeChild_body_sub G _ _).trans subset_union_right)
                (((swarm_terminalSector_sub_thickening G.stage _ _ false).trans
                  (gropeStage_sub_body G)).trans subset_union_right)),
            int_img_sub := by
              rw [hImg_int, hΦ₁_int_eq]
              refine union_subset (subset_union_left.trans (subset_union_left.trans subset_union_left))
                (iUnion_subset fun o => (hRc_int_class o).trans (union_subset ?_ ?_))
              · cases o.1.2
                · exact ((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (G.childA l)) _).trans subset_union_right).trans
                    (subset_union_left.trans subset_union_left)
                · exact ((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (G.childB l)) _).trans subset_union_right).trans
                    subset_union_left
              · exact ((swarm_terminalSector_sub_torus G.stage _ _ false).trans
                  (subset_iUnion (fun l => G.stage.torusMap l '' modelPuncturedTorus4D) _)).trans subset_union_right,
            sector_disj := hSec_disj,
            leafEquiv := eTerm,
            leafAtlas := hLeafAtlas,
            root_surface_img := fun r₁' kid' hEq => by
              cases hEq
              have hEq_r : Φ_g '' r₁.surface.image = Φ₁ '' r₁.surface.image :=
                image_congr fun x hx => (eventually_nhdsSet_iff_forall.mp hΦg_r1 x (hr₁_supp_eq ▸ hx)).self_of_nhds
              exact hEq_r.trans hΦ₁_img,
            root_child_sub := fun _ r₁' kid' hEq o => by
              cases hEq
              rcases o with ⟨⟨p, f⟩, hf⟩
              let j := siteEquiv₁.symm p
              refine ⟨j, ?_⟩
              have hEq_k : Φ_g '' (kid ⟨(p, f), hf⟩).support = (R_c ⟨(p, f), hf⟩).Φ '' (kid ⟨(p, f), hf⟩).support :=
                image_congr fun x hx => (eventually_nhdsSet_iff_forall.mp (hΦg_kid ⟨(p, f), hf⟩) x hx).self_of_nhds
              rw [hEq_k]
              cases f with
              | first =>
                  exact (R_c ⟨(p, .first), hf⟩).supp_img_sub.trans (union_subset
                    ((hE₂_sub j .first).trans (union_subset
                      ((gropeStage_sub_body (G.childA j)).trans subset_union_left) subset_union_right))
                    subset_union_left)
              | second =>
                  exact (R_c ⟨(p, .second), hf⟩).supp_img_sub.trans (union_subset
                    ((hE₂_sub j .second).trans (union_subset
                      ((gropeStage_sub_body (G.childB j)).trans subset_union_left) subset_union_right))
                    subset_union_left) }⟩

set_option maxHeartbeats 2400000 in
/-- **Existence of Arbitrary-Depth `(n + 1)`-Level Body Tower Charts (`p1bStep2_exists_bodyStagesChartD`)**. -/
theorem p1bStep2_exists_bodyStagesChartD
    {K : Set M} {b : FramedDiskBoundary M K} {n : ℕ}
    (G : SmoothModelGrope4D b (n + 1)) {U_body : Set M}
    (hU_open : IsOpen U_body) (hBody_U : SmoothModelGrope4D.bodyCarrier G ⊆ U_body) :
    Nonempty (BodyStagesChartD_ST G U_body) := by
  classical
  let tree := gropeGenusTree G
  obtain ⟨B_std⟩ := exists_std_uncapped_tower_box_ST tree
  have hNonempty := allUncappedNonempty_of_matchesTree tree B_std.matchesTree
  obtain ⟨s_im₁, θ₁, hθ₁⟩ := exists_stage1NormBridge_oaiEuc2Iso_ST
  let N_in₁ : ℂ → Euc2 := fun w => WithLp.toLp 2 ![w.re, (if s_im₁ then (1 : ℝ) else -1) * w.im]
  obtain ⟨E₁_core⟩ := exists_stage1CoreAtlas_step2 G.stage
    (N_norm := stage1NormBridge_ST s_im₁ θ₁) (N_in := N_in₁)
    (stage1NormBridge_ST_contDiff s_im₁ θ₁).contDiffOn
    (stage1NormBridge_ST_zero s_im₁ θ₁)
    (fun r hr w _ => stage1NormBridge_ST_eq_in s_im₁ θ₁ hr w)
    (fun r w hw => stage1NormBridge_ST_norm_le_one s_im₁ θ₁ r hw)
    (fun r w _ => stage1NormBridge_ST_bijective_fderiv s_im₁ θ₁ r w)
  let E₁_A9 := E₁_core.toA9
  let E₁ : IntrinsicStageAtlas_ST G.stage (1 / 8) (by norm_num) (by norm_num) s_im₁ := E₁_A9.toAtlas_ST
  let C₁ := oaiHandleSites_scaled_A9 G.stage.toThickened.genus G.stage.genus_pos (1 / 8) (by norm_num) (by norm_num)
  obtain ⟨R⟩ := p1bStep2_realize_gropeTower_of_rootAtlas G B_std.tower B_std.admissible B_std.matchesTree
    hU_open hBody_U (empty_subset _) (by simp) E₁
    (by
      change E₁_A9.Ψ '' C₁.zeroSection ⊆ G.stage.toThickened.thickening ∪ ∅
      exact E₁_A9.zeroSection_sub_thickening.trans subset_union_left)
    (fun z hz => Or.inl (E₁_A9.zeroSection_base_sub z hz))
  have hΦ_near_id : R.Φ =ᶠ[𝓝ˢ attachingCircle] (E₁.Ψ ∘ C₁.thickenedBase) := by
    have h1 : (R.Φ ∘ id) =ᶠ[𝓝ˢ attachingCircle] (E₁.Ψ ∘ C₁.thickenedBase) :=
      (B_std.attaching_germ.symm.fun_comp R.Φ).trans R.att_germ
    exact h1
  have hChart_id : B_std.tower.attachingBoundary.chart =ᶠ[𝓝ˢ attachingCircle] id := B_std.attaching_germ
  have hAtt_eq : B_std.tower.attachingBoundary.support = attachingCircle := by
    change B_std.tower.attachingBoundary.chart '' attachingCircle = _
    rw [B_std.attaching_germ.image_attachingCircle_eq, image_id]
  have hAnn_nhd : {z : complexTwoSpace | z ∈ R.W ∧ B_std.tower.attachingBoundary.chart z = z ∧
      R.Φ z = E₁.Ψ (C₁.thickenedBase z) ∧ z.1 ∈ E₁.O_base ∧ z.2 ∈ ball (0 : ℂ) (min (1 / 2) E₁.R_dom)} ∈
      𝓝ˢ attachingCircle := by
    have h₁ : R.W ∈ 𝓝ˢ attachingCircle :=
      R.openW.mem_nhdsSet.mpr (hAtt_eq ▸ B_std.tower.inlet_subset.trans R.supp_sub)
    have h₄ : Prod.fst ⁻¹' E₁.O_base ∈ 𝓝ˢ attachingCircle := by
      exact (E₁.open_O_base.preimage continuous_fst).mem_nhdsSet.mpr (fun z hz =>
        E₁.puncturedDisk_sub_O_base (C₁.unitCircle_subset_puncturedDisk (mem_unitCircleSet.mpr (attachingCircle_iff.mp hz).1)))
    have h₅ : Prod.snd ⁻¹' ball (0 : ℂ) (min (1 / 2) E₁.R_dom) ∈ 𝓝ˢ attachingCircle := by
      exact (isOpen_ball.preimage continuous_snd).mem_nhdsSet.mpr (fun z hz => by
        change z.2 ∈ ball (0 : ℂ) (min (1 / 2) E₁.R_dom)
        rw [(attachingCircle_iff.mp hz).2]; exact mem_ball_self (lt_min (by norm_num) E₁.R_dom_pos))
    filter_upwards [h₁, hChart_id, hΦ_near_id, h₄, h₅] with z a b c d e
    exact ⟨a, b, c, d, e⟩
  obtain ⟨δ_a, hδa_pos, _, hAnn_box⟩ := exists_annular_box_of_mem_nhdsSet_ST hAnn_nhd
  have hUe_o : IsOpen (complexTwoToEuc4CLE_A8.symm ⁻¹' R.W) :=
    R.openW.preimage complexTwoToEuc4CLE_A8.symm.continuous
  have hFe_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (R.Φ ∘ complexTwoToEuc4CLE_A8.symm)
      (complexTwoToEuc4CLE_A8.symm ⁻¹' R.W) :=
    R.smooth.comp complexTwoToEuc4CLE_A8.symm.contDiff.contMDiff.contMDiffOn (fun _ hx => hx)
  have hFe_bij : ∀ z ∈ complexTwoToEuc4CLE_A8.symm ⁻¹' R.W,
      Function.Bijective (fderiv ℝ (chartAt Euc4 ((R.Φ ∘ complexTwoToEuc4CLE_A8.symm) z) ∘
        (R.Φ ∘ complexTwoToEuc4CLE_A8.symm)) z) := by
    intro z hz
    have hcd : ContMDiffAt (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (R.Φ (complexTwoToEuc4CLE_A8.symm z)) ∘ R.Φ) (complexTwoToEuc4CLE_A8.symm z) :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := R.Φ (complexTwoToEuc4CLE_A8.symm z))).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        (R.smooth.contMDiffAt (R.openW.mem_nhds hz))
    have hdiff := (contMDiffAt_iff_contDiffAt.mp hcd).differentiableAt (by simp)
    have hcomp := (hdiff.hasFDerivAt.comp z complexTwoToEuc4CLE_A8.symm.hasFDerivAt).fderiv
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (R.Φ (complexTwoToEuc4CLE_A8.symm z)) ∘ R.Φ) ∘
      ⇑complexTwoToEuc4CLE_A8.symm) z)
    rw [hcomp]; exact (R.regular _ hz).comp complexTwoToEuc4CLE_A8.symm.bijective
  obtain ⟨W_euc, inv_euc, hWe_o, hK0_sub, hWe_sub, _, hFeW_o, hinv_cd, hinv_l, _⟩ :=
    exists_open_diffeo_of_compact_injOn hUe_o (B_std.tower.compact_support.image complexTwoToEuc4CLE_A8.continuous)
      (by rintro _ ⟨x, hx, rfl⟩; simpa using R.supp_sub hx) hFe_cd hFe_bij
      (by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hEq
          rw [R.inj_supp hx hy (by simpa using hEq)])
  let W_fin : Set complexTwoSpace := complexTwoToEuc4CLE_A8 ⁻¹' W_euc
  have hWf_o : IsOpen W_fin := hWe_o.preimage complexTwoToEuc4CLE_A8.continuous
  have hWf_sub : W_fin ⊆ R.W := fun x hx => by simpa using hWe_sub hx
  have hSupp_Wf : B_std.tower.support ⊆ W_fin := fun x hx => hK0_sub ⟨x, hx, rfl⟩
  let Φ_inv_fin : M → complexTwoSpace := complexTwoToEuc4CLE_A8.symm ∘ inv_euc
  have hInv_l : ∀ z ∈ W_fin, Φ_inv_fin (R.Φ z) = z := fun z hz => by
    dsimp only [Φ_inv_fin, Function.comp_apply]
    have h1 := hinv_l (complexTwoToEuc4CLE_A8 z) hz
    simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] at h1
    rw [h1, ContinuousLinearEquiv.symm_apply_apply]
  let V_fin : Set M := R.Φ '' W_fin
  have hVf_eq : V_fin = (R.Φ ∘ complexTwoToEuc4CLE_A8.symm) '' W_euc := by
    ext m; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨complexTwoToEuc4CLE_A8 x, hx, by simp⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨complexTwoToEuc4CLE_A8.symm z, by simpa [W_fin] using hz, rfl⟩
  have hVf_o : IsOpen V_fin := hVf_eq ▸ hFeW_o
  have hInv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, complexTwoSpace)) ∞ Φ_inv_fin V_fin :=
    hVf_eq ▸ complexTwoToEuc4CLE_A8.symm.contDiff.contMDiff.comp_contMDiffOn hinv_cd
  have hInv_r : ∀ y ∈ V_fin, R.Φ (Φ_inv_fin y) = y := by rintro _ ⟨z, hz, rfl⟩; rw [hInv_l z hz]
  let chart_fin : V_fin ≃ₜ W_fin :=
    { toFun := fun y => ⟨Φ_inv_fin y.1, by rcases y.2 with ⟨z, hz, hEq⟩; rw [← hEq, hInv_l z hz]; exact hz⟩
      invFun := fun z => ⟨R.Φ z.1, ⟨z.1, z.2, rfl⟩⟩
      left_inv := fun y => Subtype.ext (hInv_r y.1 y.2)
      right_inv := fun z => Subtype.ext (hInv_l z.1 z.2)
      continuous_toFun := Continuous.subtype_mk
        (hInv_cd.continuousOn.comp_continuous continuous_subtype_val fun y => y.2)
        (fun y => by rcases y.2 with ⟨z, hz, hEq⟩; change Φ_inv_fin y.1 ∈ W_fin; rw [← hEq, hInv_l z hz]; exact hz)
      continuous_invFun := Continuous.subtype_mk
        ((R.smooth.mono hWf_sub).continuousOn.comp_continuous continuous_subtype_val fun z => z.2)
        (fun z => ⟨z.1, z.2, rfl⟩) }
  have hAtt_Wf : W_fin ∈ 𝓝ˢ attachingCircle :=
    hWf_o.mem_nhdsSet.mpr (hAtt_eq ▸ B_std.tower.inlet_subset.trans hSupp_Wf)
  obtain ⟨δ_f, hδf_pos, _, hAnn_f⟩ := exists_annular_box_of_mem_nhdsSet_ST hAtt_Wf
  let δ' : ℝ := min (min δ_f δ_a) (1 / 16)
  have hδ'_pos : 0 < δ' := lt_min (lt_min hδf_pos hδa_pos) (by norm_num)
  let R_col' : ℝ := 1 + δ' / 2
  let t₀_in : ℝ := 1 - δ' / 2
  let R_in : ℝ := min (δ' / 2) (min (E₁.R_dom / 2) (1 / 8))
  have hRcol'_gt1 : 1 < R_col' := by dsimp [R_col']; linarith
  have ht₀_lt : t₀_in < 1 := by dsimp [t₀_in]; linarith
  have hRin_pos : 0 < R_in := lt_min (half_pos hδ'_pos) (lt_min (half_pos E₁.R_dom_pos) (by norm_num))
  have hRin_q : R_in < 1 / 4 := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  have hCol'_Wf : closedAnnularCollarSet_A8 R_col' ⊆ W_fin := fun z hz =>
    hAnn_f z (by linarith [hz.1, hδf_pos])
      (by dsimp [R_col', δ'] at hz; linarith [hz.2.1, min_le_left (min δ_f δ_a) (1 / 16 : ℝ), min_le_left δ_f δ_a])
      (by rw [hz.2.2, norm_zero]; exact hδf_pos)
  have hCol'_disj_int : Disjoint (annularCollarSet_A8 R_col') B_std.tower.interiorSupport := by
    rw [disjoint_left]; intro z hz hInt
    linarith [mem_ball_zero_iff.mp (B_std.interior_sub_box hInt).1, hz.1]
  have hD_disj_col : ∀ t : B_std.tower.Terminal,
      Disjoint (B_std.D t '' zeroSlice (ball (0 : ℂ) 1)) (annularCollarSet_A8 R_col') := by
    intro t; rw [disjoint_left]
    rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩ hcol
    have hw0 : w = 0 := hw; subst hw0
    have hmem : (z, (0 : ℂ)) ∈ ball (0 : ℂ) (1 + B_std.δ_o) ×ˢ ball (0 : ℂ) B_std.ε_o :=
      ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hz, B_std.δ_o_pos]),
        mem_ball_zero_iff.mpr (by rw [norm_zero]; exact B_std.ε_o_pos)⟩
    linarith [mem_ball_zero_iff.mp (B_std.D_box_sub_half t ⟨_, hmem, rfl⟩).1, hcol.1]
  have hIn_eq : ∀ (u v : Euc2), t₀_in ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      let z : complexTwoSpace := (oaiEuc2Iso u, R_in • oaiEuc2Iso v)
      z ∈ W_fin ∧ B_std.tower.attachingBoundary.chart z = z ∧
        R.Φ z = G.stage.baseMap (euc2ProdToEuc4 (u, (2 * R_in) • v)) := by
    intro u v hlo hhi hv z
    have hz1 : ‖z.1‖ = ‖u‖ := LinearIsometryEquiv.norm_map oaiEuc2Iso u
    have hz2 : ‖z.2‖ ≤ R_in := by
      change ‖R_in • oaiEuc2Iso v‖ ≤ R_in
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hRin_pos, LinearIsometryEquiv.norm_map]; nlinarith
    have hδ_le_f : δ' ≤ δ_f := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_le_a : δ' ≤ δ_a := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_le_16 : δ' ≤ 1 / 16 := min_le_right _ _
    have hz_Wf : z ∈ W_fin := hAnn_f z
      (by dsimp [t₀_in] at hlo; linarith) (by linarith) (by linarith [min_le_left (δ' / 2) (min (E₁.R_dom / 2) (1 / 8))])
    have hb := hAnn_box z
      (by dsimp [t₀_in] at hlo; linarith) (by linarith) (by linarith [min_le_left (δ' / 2) (min (E₁.R_dom / 2) (1 / 8))])
    refine ⟨hz_Wf, hb.2.1, ?_⟩
    rw [hb.2.2.1]
    have hE := E₁_A9.outer_base_eq z.1 (by dsimp [t₀_in] at hlo; linarith) hb.2.2.2.1 z.2
      (mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hb.2.2.2.2).trans_le (min_le_right _ _)))
    have hbridge : stage1NormBridge_ST s_im₁ θ₁ ‖z.1‖ z.2 = (2 * R_in) • v := by
      rw [stage1NormBridge_ST_eq_outer s_im₁ θ₁ (by dsimp [t₀_in] at hlo; linarith), hθ₁ z.2]
      change (2 : ℝ) • oaiEuc2Iso.symm (R_in • oaiEuc2Iso v) = (2 * R_in) • v
      rw [map_smul, oaiEuc2Iso.symm_apply_apply, smul_smul]
    rw [hbridge] at hE
    dsimp only [Bool.false_eq_true, ↓reduceIte, id_eq] at hE
    rwa [oaiEuc2Iso.symm_apply_apply u] at hE
  refine ⟨{
    tower := B_std.tower, admissible := B_std.admissible, hasLevels := B_std.hasLevels,
    allUncappedNonempty := hNonempty, attaching_germ := B_std.attaching_germ,
    W := W_fin, V := V_fin, openW := hWf_o, openV := hVf_o,
    Φ := R.Φ, Φ_inv := Φ_inv_fin, chart := chart_fin,
    Φ_eq_chart_symm := fun _ => rfl, Φ_inv_eq_chart := fun _ => rfl,
    Φ_smooth := R.smooth.mono hWf_sub, Φ_inv_smooth := hInv_cd,
    Φ_bij := fun z hz => R.regular z (hWf_sub hz),
    V_sub_U := (image_mono hWf_sub).trans R.img_U,
    support_sub_W := hSupp_Wf,
    body_image_sub := R.supp_img_sub.trans (union_subset (E₁_A9.zeroSection_sub_thickening.trans (gropeStage_sub_body G)) Subset.rfl),
    R_col := R_col', R_col_gt_one := hRcol'_gt1,
    collar_sub_W := hCol'_Wf, collar_disj_bodyInt := hCol'_disj_int,
    R_in := R_in, R_in_pos := hRin_pos, R_in_lt_quarter := hRin_q,
    t₀_in := t₀_in, t₀_in_lt := ht₀_lt, incoming_collar_eq := hIn_eq,
    outletDisk := B_std.D, outletDisk_diffeo := B_std.D_diffeo, outletDisk_germ := B_std.D_germ,
    outletDisk_disj_body := fun t => (B_std.D_box_disj_supp t).mono_left
      (image_mono (prod_mono Subset.rfl (fun _ hw => by rw [mem_singleton_iff.mp hw]; exact mem_ball_self B_std.ε_o_pos))),
    outletDisk_disj_collar := hD_disj_col,
    outletDisk_pw_disjoint := fun t₁ t₂ hne => (B_std.D_box_pw_disj hne).mono
      (image_mono (prod_mono Subset.rfl (fun _ hw => by rw [mem_singleton_iff.mp hw]; exact mem_ball_self B_std.ε_o_pos)))
      (image_mono (prod_mono Subset.rfl (fun _ hw => by rw [mem_singleton_iff.mp hw]; exact mem_ball_self B_std.ε_o_pos))),
    leafEquiv := R.leafEquiv, leafAtlas := R.leafAtlas, sector_disj := R.sector_disj,
    root_surface_trichotomy := fun r₁ kid hEq y hy =>
      E₁_core.zeroSection_trichotomy y (R.root_surface_img r₁ kid hEq ▸ hy),
    root_surface_contains_far_base := fun r₁ kid hEq u hu1 hfar =>
      (R.root_surface_img r₁ kid hEq).symm ▸ E₁_core.zeroSection_contains_far_base u hu1 hfar,
    root_child_sub := R.root_child_sub }⟩

/-- Generalized signed collar extension of a balanced leaf cap across its top-stage torus collar
for ANY depth `n + 1 ≥ 1` `BodyStagesChartD_ST`. -/
theorem p1bStep2_leaf_signed_cap
    {K : Set M} {b : FramedDiskBoundary M K} {n : ℕ}
    {G : SmoothModelGrope4D b (n + 1)} {U_body : Set M}
    (B : BodyStagesChartD_ST G U_body) (orient : SmoothOrientation4D M)
    (t : B.tower.Terminal)
    (hCap_open_body : Disjoint ((gropeLeafCap G (B.leafEquiv t)).disc.framing ''
      {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (SmoothModelGrope4D.bodyCarrier G))
    (hCap_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      IsManifoldTransverseAt 4 (discCoreMap4D (gropeLeafCap G (B.leafEquiv t)).disc)
        (discCoreMap4D (gropeLeafCap G (B.leafEquiv t)).disc) u v)
    (hCap_no_triple : ∀ u v w : ClosedD2,
      (gropeLeafCap G (B.leafEquiv t)).disc.core u = (gropeLeafCap G (B.leafEquiv t)).disc.core v →
      (gropeLeafCap G (B.leafEquiv t)).disc.core u = (gropeLeafCap G (B.leafEquiv t)).disc.core w →
      u = v ∨ u = w ∨ v = w)
    (hCap_bal : discSelfInterSignSum orient (gropeLeafCap G (B.leafEquiv t)).disc = 0) :
    ∃ (K_col : Set M) (b_col : FramedDiskBoundary M K_col) (D : CInfFramedDisc b_col),
      (B.Φ ∘ (B.tower.terminalBoundary t).chart) =ᶠ[𝓝ˢ attachingCircle]
        (D.extMap ∘ complexTwoToEuc4CLE_A8) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p))) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D D u = discCoreMap4D D v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D D u = discCoreMap4D D v →
        IsManifoldTransverseAt 4 (discCoreMap4D D) (discCoreMap4D D) u v) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D D u = discCoreMap4D D v →
        discCoreMap4D D u = discCoreMap4D D w → u = v ∨ u = w ∨ v = w) ∧
      discSelfInterSignSum orient D = 0 ∧
      range D.core ⊆
        (gropeLeafCap G (B.leafEquiv t)).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪
          (B.leafAtlas t).S_leaf.toThickened.thickening ∧
      (D.extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2)))) ⊆
        (gropeLeafCap G (B.leafEquiv t)).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪
          gropeLeafSector G (B.leafEquiv t) false := by
  rcases hL : B.leafAtlas t with ⟨b_leaf, S_leaf, j_leaf, f_leaf, s_im, E_leaf, S_sub_body, bdy_eq, sector_eq, outlet_germ⟩
  let C : SmoothCap4D (match f_leaf with
      | .first => S_leaf.toThickened.basisA j_leaf
      | .second => S_leaf.toThickened.basisB j_leaf) :=
    (gropeLeafCap G (B.leafEquiv t)).retagBoundary (fun p => congrArg (fun w => w.map p) bdy_eq)
  have hC_map : discCoreMap4D C.disc = discCoreMap4D (gropeLeafCap G (B.leafEquiv t)).disc := rfl
  have hC_disj : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (S_leaf.torusMap j_leaf '' modelPuncturedTorus4D) :=
    hCap_open_body.mono_right
      (((subset_iUnion (fun l => S_leaf.torusMap l '' modelPuncturedTorus4D) j_leaf).trans
        (by rw [S_leaf.thickening_eq]; exact subset_union_right)).trans S_sub_body)
  have hC_no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc w → u = v ∨ u = w ∨ v = w := by
    intro u hu v hv w hw h1 h2
    rw [hC_map] at h1 h2
    have h := hCap_no_triple ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩
      (by rwa [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core])
      (by rwa [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core])
    rcases h with h | h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (Or.inl (congrArg Subtype.val h))
    · exact Or.inr (Or.inr (congrArg Subtype.val h))
  cases f_leaf with
  | first =>
      obtain ⟨K_col, b_col, D, hg, hreg, _, hopen, htrans, htriple, hbal, _, hsub, hclass⟩ :=
        extend_cap_across_torus_collar_ST S_leaf E_leaf j_leaf .first C hC_disj orient
          (fun u hu v hv hne _ => hCap_tr u hu v hv hne) hC_no_triple
      have htor_sub : S_leaf.torusMap j_leaf '' modelPuncturedTorus4D ⊆ S_leaf.toThickened.thickening := by
        rw [S_leaf.thickening_eq]
        exact (subset_iUnion (fun l => S_leaf.torusMap l '' modelPuncturedTorus4D) j_leaf).trans subset_union_right
      refine ⟨K_col, b_col, D, outlet_germ.trans hg, hreg, hopen, htrans, htriple,
        hbal.trans hCap_bal,
        hsub.trans (union_subset subset_union_left (htor_sub.trans subset_union_right)), ?_⟩
      rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
      have hv0 : v = 0 := hv; subst hv0
      rcases hclass u (mem_ball_zero_iff.mp hu) with h | ⟨θφ, v, _, hd, hv, hsg, hEq⟩
      · exact Or.inl h
      · exact Or.inr (sector_eq false ▸ ⟨θφ, v, hd, hv, hsg, hEq⟩)
  | second =>
      obtain ⟨K_col, b_col, D, hg, hreg, _, hopen, htrans, htriple, hbal, _, hsub, hclass⟩ :=
        extend_cap_across_torus_collar_ST S_leaf E_leaf j_leaf .second C hC_disj orient
          (fun u hu v hv hne _ => hCap_tr u hu v hv hne) hC_no_triple
      have htor_sub : S_leaf.torusMap j_leaf '' modelPuncturedTorus4D ⊆ S_leaf.toThickened.thickening := by
        rw [S_leaf.thickening_eq]
        exact (subset_iUnion (fun l => S_leaf.torusMap l '' modelPuncturedTorus4D) j_leaf).trans subset_union_right
      refine ⟨K_col, b_col, D, outlet_germ.trans hg, hreg, hopen, htrans, htriple,
        hbal.trans hCap_bal,
        hsub.trans (union_subset subset_union_left (htor_sub.trans subset_union_right)), ?_⟩
      rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
      have hv0 : v = 0 := hv; subst hv0
      rcases hclass u (mem_ball_zero_iff.mp hu) with h | ⟨θφ, v, _, hd, hv, hsg, hEq⟩
      · exact Or.inl h
      · exact Or.inr (sector_eq false ▸ ⟨θφ, v, hd, hv, hsg, hEq⟩)

end RealizeAndChart

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_realize_gropeTower_of_rootAtlas
#print axioms Poincare4DModern.Core.p1bStep2_exists_bodyStagesChartD
#print axioms Poincare4DModern.Core.p1bStep2_leaf_signed_cap
