import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_80_DirectHeight4Contract4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_39_LocalDirectAssembly4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_02_GraftAndRetag4D

/-!
# Local Step-1 assembly without an exterior interface

The literal target needs no Stage-3 planar patch or room/slot in the
output. Assemble from the concrete localized tower family and from
the actual height-four gropes and clean spheres. In particular, only
the geometry of the selected local witnesses is relevant; a globally
quantified rich P2 theorem is not required.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private step1_tower_attach_inj from
  Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_03_Step1Assembly4D

section LocalAssembly
variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}
  {P0 : P1BStep3Prop181Step0Data C1 S0}

set_option maxHeartbeats 1600000 in
theorem cdxUltra3A_step1_of_local_geometry
    (hCol : P1BStep3CollarAndLShrunk C1)
    (B : ∀ k, CdxS1GraftedBase P0 k)
    (S_clean : ∀ k (i₁ : (B k).dec.r₁.Outlet), P1BStep3Stage2DualSphere (B k).T6 (B k).dec i₁)
    (hS_mix : ∀ k i₁, ∀ x ∈ (S_clean k i₁).closedCarrier,
      P1BStep3MixedChain r ε 7 24 x ((B k).T6.collar.collarMap p1bStep3_t6_anchorCollarPt))
    (b_pos : ∀ k (_ : {t : (B k).T6.tower.Terminal // (B k).dec.isPlusTerminal t = true}),
      FramedDiskBoundary M OG.obstacleWExt)
    (G4_pos : ∀ k t, SmoothModelGrope4D (b_pos k t) 4)
    (hColG : ∀ k t,
      ((B k).T6.Φ ∘ ((B k).T6.tower.terminalBoundary t.1).chart) =ᶠ[𝓝ˢ attachingCircle]
        ((G4_pos k t).stage.baseMap ∘ complexTwoToEuc4CLE_A8))
    (hPw : Pairwise fun a₁ a₂ : Σ k, {t : (B k).T6.tower.Terminal // (B k).dec.isPlusTerminal t = true} =>
      Disjoint (G4_pos a₁.1 a₁.2).carrier (G4_pos a₂.1 a₂.2).carrier)
    (hOwn : ∀ k t, Disjoint ((G4_pos k t).carrier \ range (b_pos k t).map) (B k).T6.baseCarrier)
    (hFor : ∀ k t l, k ≠ l → Disjoint (G4_pos k t).carrier (B l).T6.baseCarrier)
    (hS : ∀ k t l j₁, Disjoint (G4_pos k t).carrier (S_clean l j₁).closedCarrier)
    (hMix : ∀ k t, ∀ x ∈ (G4_pos k t).carrier,
      P1BStep3MixedChain r ε 3 10 x ((B k).T6.collar.collarMap p1bStep3_t6_anchorCollarPt))
    (hS_for : ∀ k i₁ l, k ≠ l →
      Disjoint (S_clean k i₁).closedCarrier (B l).T6.baseCarrier) :
    Nonempty (P1BStep3Prop181Step1Data D H5) := by
  obtain ⟨G7_pos, hG7_pw_same, hG7_pw_cross, hG7_own, hG7_for, hG7_S, hG7_mix⟩ :=
    cdxUltra3A_direct_contract_height4 (fun k => (B k).T6) (fun k => (B k).dec)
      S_clean hS_mix b_pos G4_pos hColG hPw hOwn hFor hS hMix
  have hCL_sub (k : OG.κ) :
      range ((B k).T6).collar.collarMap ∪ ((B k).T6).Φ '' ((B k).T6).L ⊆
        range (C1.T6 k).collar.collarMap ∪ (C1.T6 k).Φ '' (C1.T6 k).L :=
    union_subset ((B k).hCol_eq ▸ subset_union_left) (((B k).hL_img_sub).trans subset_union_right)
  have hUclean_disj_colL (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) :
      Disjoint (range ((B k).T6).collar.collarMap ∪ ((B k).T6).Φ '' ((B k).T6).L) (P0.U_clean k i₁) := by
    refine Disjoint.mono_left (hCL_sub k) ((P0.U_clean_disj_r1_L_col k i₁).symm.mono ?_ subset_closure)
    rintro x (hxC | hxL); exact Or.inr hxC; exact Or.inl (image_mono subset_union_right hxL)
  have hColShrunk₁ : ∀ k (dec : SixLevelTowerDecomp ((B k).T6).tower) (i₁ : dec.r₁.Outlet),
      Disjoint (range ((B k).T6).collar.collarMap ∪ ((B k).T6).Φ '' ((B k).T6).L)
        (((B k).T6).Φ '' (dec.h₁ i₁).support) := by
    intro k dec i₁
    obtain ⟨hR, hH⟩ := step1_tower_attach_inj (dec.eq₁.symm.trans ((B k).dec).eq₁)
    rw [hH i₁]
    refine Disjoint.mono_right ((B k).h1_sub (hR ▸ i₁)) (Disjoint.union_right ?_ (hUclean_disj_colL k _))
    exact Disjoint.mono_left (hCL_sub k) (hCol k (S0.dec k) _)
  have hDual_foreign : ∀ k l, k ≠ l → Disjoint (range (D.Q.dual k).framing) ((B l).T6).baseCarrier := fun k l hne =>
    Disjoint.mono_right ((B l).hbase_sub) (Disjoint.union_right (C1.T6_dual_foreign_clear k l hne)
      (disjoint_iUnion_right.mpr fun i₁ => (P0.U_clean_disj_Qdual l i₁ k).symm.mono_right subset_closure))
  have hDual_collar : ∀ k, Disjoint (range (D.Q.dual k).framing) (range ((B k).T6).collar.collarMap) := fun k => by
    rw [(B k).hCol_eq]; exact C1.T6_dual_collar_clear k
  have hDual_outside : ∀ k,
      Disjoint ((D.Q.dual k).framing '' {p : SphereS2 × ClosedD2 | p.1 ∉ range (D.Q.patch k)})
        (((B k).T6).Φ '' (((B k).T6).tower.support ∪ ((B k).T6).L)) := fun k => by
    rw [disjoint_left]; intro x hxD hxT
    rcases (B k).hbase_sub (Or.inl hxT) with (hxOld | hxCol) | hxU
    · exact disjoint_left.mp (C1.T6_dual_outside_patch_clear k) hxD hxOld
    · exact disjoint_left.mp (C1.T6_dual_collar_clear k) (image_subset_range _ _ hxD) hxCol
    · rcases mem_iUnion.mp hxU with ⟨i₁, hi₁⟩
      exact disjoint_left.mp (P0.U_clean_disj_Qdual k i₁ k) (subset_closure hi₁) (image_subset_range _ _ hxD)
  have hDual_higher : ∀ k (r₁ : TowerStage .uncapped) (h₁ : r₁.Outlet → Tower),
      ((B k).T6).tower = Tower.attach r₁ h₁ →
      ∀ i : r₁.Outlet, Disjoint (range (D.Q.dual k).framing) (((B k).T6).Φ '' (h₁ i).support) := by
    intro k r₁ h₁ hEq i
    obtain ⟨hR, hH⟩ := step1_tower_attach_inj (hEq.symm.trans ((B k).dec).eq₁)
    rw [hH i]
    refine Disjoint.mono_right ((B k).h1_sub (hR ▸ i)) (Disjoint.union_right ?_
      ((P0.U_clean_disj_Qdual k _ k).symm.mono_right subset_closure))
    exact C1.T6_dual_higher_clear k (S0.dec k).r₁ (S0.dec k).h₁ (S0.dec k).eq₁ _
  have hFcont_ex : ∀ k (t : {t : ((B k).T6).tower.Terminal // ((B k).dec).isPlusTerminal t = false}),
      ∃ F : C(ClosedD2, M),
        range F ⊆ P0.W_pi1_clean k ∧
        ∀ z : BoundaryS1, F (boundaryS1ToD2 z) =
          ((B k).T6).Φ ((((B k).T6).tower.terminalBoundary t.1).chart (complexToEuc2CLE_A8.symm z.1, 0)) := fun k t =>
    p1bStep3_exists_continuousFill_of_inessential
      (routeB_inessentialIn_disjoint_open_iUnion (P0.U_clean_open k)
        (fun _ _ hne => (P0.U_clean_pw k hne).mono subset_closure subset_closure) (P0.U_clean_iness k))
      (iUnion_subset (P0.U_clean_sub_W_pi1 k))
      ((B k).T6).smooth.continuousOn (((B k).T6).tower.terminalBoundary t.1)
      ((((B k).T6).tower.outlet_subset t.1).trans (subset_union_left.trans ((B k).T6).base_sub))
      ((B k).hminus_term_sub t)
  choose F_cont hFcont_W hFcont_bdy using hFcont_ex
  exact ⟨{
    T6₁ := fun k => (B k).T6, dec₁ := fun k => (B k).dec, collar_L_shrunk₁ := hColShrunk₁
    T6₁_dual_foreign_clear := hDual_foreign, T6₁_dual_collar_clear := hDual_collar
    T6₁_dual_outside_patch_clear := hDual_outside, T6₁_dual_higher_clear := hDual_higher
    G7_pos := G7_pos, G7_pos_pw_same := hG7_pw_same, G7_pos_pw_cross := hG7_pw_cross
    G7_pos_open_own := hG7_own, G7_pos_foreign_base := hG7_for, G7_pos_mixed := hG7_mix
    S_clean := S_clean, S_clean_foreign_base := hS_for
    S_clean_disj_G7_pos := fun k i₁ l s => (hG7_S l s k i₁).symm
    S_clean_mixed := hS_mix
    F_cont := F_cont, F_cont_bdy := hFcont_bdy
    F_cont_obs := fun k t => (P0.W_pi1_clean_obs k).mono_left (hFcont_W k t)
    F_cont_disj_r1 := fun k t => by
      refine (P0.W_pi1_clean_disj_r1 k).mono (hFcont_W k t) ?_
      rintro y (⟨z, hzR | hzL, rfl⟩ | hyCol)
      · rcases hzR with hzI | ⟨h, _⟩
        · have hzI' : z ∈ (S0.dec k).r₁.surface.image := (B k).hr1_eq ▸ hzI
          exact Or.inl ⟨z, Or.inl (Or.inl hzI'), ((B k).hΦ_eqOn_r1r2 (Or.inl hzI')).symm⟩
        · cases h
      · rcases (B k).hL_img_sub ⟨z, hzL, rfl⟩ with ⟨w, hwL, hwEq⟩
        exact Or.inl ⟨w, Or.inr hwL, hwEq⟩
      · exact Or.inr ((B k).hCol_eq ▸ hyCol)
    F_cont_foreign_base := fun k t l hne =>
      (P0.W_pi1_clean_disj_foreign k l hne).mono (hFcont_W k t)
        (((B l).hbase_sub).trans (union_subset_union_right _ (iUnion_mono fun _ => subset_closure)))
    F_cont_mixed := fun k t x hx => by
      rw [(B k).hCol_eq]; exact P0.W_pi1_clean_mixed k x (hFcont_W k t hx) }⟩


end LocalAssembly
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_step1_of_local_geometry
