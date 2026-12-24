import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S1_01_RichStep1Assembly4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_01_ProtectedStage2_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Rich Stage-2 dual sphere assembly

Separates the transport and carrier bookkeeping for Piece 3-pre from its
remaining immersed-cap clearing problem. This uses the actual thinned spheres,
and does not construct or request a universal dual-sphere factory.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section RichStage2Assembly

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

/-- A cap-clearance packet whose only changed piece is the immersed cap.
The preserved internal piece is the actual thinned Stage-2 sphere. -/
structure CdxUltra3ARichCleanCapData
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (k : OG.κ) (i₁ : (P1.dec₁ k).r₁.Outlet) where
  Δ : SmoothCap4D (P1.S_raw_thin k (P1.hr1_eq k ▸ i₁)).b_m
  hΔ_open_M : Disjoint (Δ.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
    ((P1.S_raw_thin k (P1.hr1_eq k ▸ i₁)).M0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
  hΔ_sign : ∀ x y : ClosedD2, x ≠ y → Δ.disc.core x = Δ.disc.core y →
    manifoldTransverseSign4D P.orient (discCoreMap4D Δ.disc)
      (discCoreMap4D Δ.disc) x.1 y.1 ≠ 0
  hΔ_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Δ.disc.core p.1 = Δ.disc.core p.2}.Finite
  hΔ_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
    Δ.disc.core x = Δ.disc.core y → Δ.disc.core x ≠ Δ.disc.core z
  hΔ_bal : discSelfInterSignSum P.orient Δ.disc = 0
  hΔ_obs : Disjoint (range Δ.disc.framing) OG.obstacleWExt
  hΔ_base : ∀ l, Disjoint (range Δ.disc.framing) (P1.T6₁ l).baseCarrier
  hΔ_cap7 : ∀ l t, Disjoint (range Δ.disc.framing) (range (P1.cap7_pos l t).disc.disc.core)
  hΔ_UA1 : ∀ h, Disjoint (range Δ.disc.framing) (closure (P1.U_A1 h))
  hΔ_Dpos3 : ∀ h, Disjoint (range Δ.disc.framing) (range (P1.D_pos3 h).disc.core)
  hΔ_mixed : ∀ x ∈ range Δ.disc.framing,
    P1BStep3MixedChain r ε 4 6 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)

set_option maxHeartbeats 1600000 in
/-- Retag the thinned Stage-2 data using the preserved Stage-1/2 tower
identifications, and insert the cleared cap. -/
def cdxUltra3A_richStage2OfCleanCap
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (k : OG.κ) (i₁ : (P1.dec₁ k).r₁.Outlet)
    (C : CdxUltra3ARichCleanCapData P1 k i₁) :
    P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁ := by
  let i₁' : (S0.dec k).r₁.Outlet := P1.hr1_eq k ▸ i₁
  let SR := P1.S_raw_thin k i₁'
  have hU_disj_SR : ∀ l j₁, Disjoint (P0.U_clean l j₁) SR.closedCarrier := fun l j₁ =>
    (P0.U_clean_disj_Sraw l j₁ k i₁').mono subset_closure (P1.hSraw_thin_car k i₁')
  exact
      { b_F := SR.b_F, F_patch := SR.F_patch, z_patch := SR.z_patch
        b_m := SR.b_m, Δ0 := C.Δ, M0 := SR.M0, V_seam := SR.V_seam
        x_end := SR.x_end, r_hit := SR.r_hit, r_z := SR.r_z, x_safe := SR.x_safe
        F_inj := SR.F_inj, F_bij := SR.F_bij
        F_range_sub := (subset_union_left.trans subset_union_left).trans (P1.hSraw_thin_in_W k i₁')
        F_disj_other_base := by
          refine Set.disjoint_left.mpr fun y hyF ⟨hyB, hyNotR2⟩ => ?_
          rcases P1.hbase_sub k hyB with hyOld | hyU
          · apply Set.disjoint_left.mp SR.F_disj_other_base hyF ⟨hyOld, ?_⟩
            intro ⟨z, hz, hzEq⟩
            apply hyNotR2
            refine ⟨z, P1.hr2_eq k i₁ ▸ hz, ?_⟩
            rw [P1.hΦ_eqOn_r1r2 k (Or.inr (mem_iUnion.mpr ⟨i₁', hz⟩))]; exact hzEq
          · rcases mem_iUnion.mp hyU with ⟨j₁, hj₁⟩
            exact Set.disjoint_left.mp (hU_disj_SR k j₁) hj₁ (Or.inr hyF)
        z_cont := SR.z_cont, z_inj := SR.z_inj, z_open_img := SR.z_open_img
        z_props := fun x => by
          have hz0 := SR.z_props x
          have hmem_r2 : ((S0.dec k).r₂ i₁').surface.parametrization
              (((S0.dec k).r₂ i₁').surface.sites.planeInclusion (SR.z_patch x)) ∈
              ((S0.dec k).r₂ i₁').surface.image := by
            have hz_src : SR.z_patch x ∈ ((S0.dec k).r₂ i₁').surface.sites.planeChartSource := by
              rw [HandleSites.planeChartSource, ((S0.dec k).r₂ i₁').surface.sites.remainingPlane_iff]
              intro p hp hm
              exact ((S0.dec k).r₂ i₁').surface.sites.remainingPlane_iff.mp hz0.1.2 p hp
                (closedDisk_mem.mpr ((closedDisk_mem.mp hm).trans (by norm_num)))
            have hz_surf : ((S0.dec k).r₂ i₁').surface.sites.planeInclusion (SR.z_patch x) ∈
                ((S0.dec k).r₂ i₁').surface.sites.surface :=
              (((S0.dec k).r₂ i₁').surface.sites.planeInclusion_mem_surface_iff hz_src).mpr
                (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz0.1.1).le)
            exact ⟨_, hz_surf, rfl⟩
          refine ⟨by rw [P1.hr2_eq k i₁]; exact hz0.1, ?_⟩
          rw [hz0.2]
          have heqΦ := (P1.hΦ_eqOn_r1r2 k (Or.inr (mem_iUnion.mpr ⟨i₁', hmem_r2⟩))).symm
          rw [heqΦ]; congr 1; rw [P1.hr2_eq k i₁]
        M_clV_sub_W := union_subset
          ((subset_union_right.trans subset_union_left).trans (P1.hSraw_thin_in_W k i₁'))
          (subset_union_right.trans (P1.hSraw_thin_in_W k i₁'))
        V_seam_open := SR.V_seam_open, V_seam_bdy := SR.V_seam_bdy
        V_seam_cpt_cl := SR.V_seam_cpt_cl, V_seam_cl_obs := SR.V_seam_cl_obs
        M0_inj := SR.M0_inj
        Δ_open_disj_M := C.hΔ_open_M
        Δ_sign := C.hΔ_sign, Δ_fin := C.hΔ_fin
        Δ_nt := C.hΔ_nt, Δ_bal := C.hΔ_bal, Δ_obs := C.hΔ_obs
        Δ_clV_disj_base := Disjoint.union_left (C.hΔ_base k)
          (Disjoint.mono_right (P1.hbase_sub k) (Disjoint.union_right
            (SR.Δ_clV_disj_base.mono_left subset_union_right)
            (disjoint_iUnion_right.mpr fun j₁ =>
              (hU_disj_SR k j₁).symm.mono_left (fun _ hx => Or.inl (Or.inr hx)))))
        M_col_disj_base := Disjoint.mono_right (P1.hbase_sub k) (Disjoint.union_right SR.M_col_disj_base
          (disjoint_iUnion_right.mpr fun j₁ =>
            (hU_disj_SR k j₁).symm.mono_left ((image_subset_range _ _).trans
              (fun _ hx => Or.inl (Or.inl (Or.inr hx))))))
        hr_hit := SR.hr_hit, hr_z := SR.hr_z, x_end_open := SR.x_end_open
        M_hit_eq := SR.M_hit_eq, M_hit_transv := SR.M_hit_transv, M_hit_uniq := SR.M_hit_uniq
        M_base_loc := fun p hp => by
          rcases P1.hbase_sub k hp with hyOld | hyU
          · exact SR.M_base_loc p hyOld
          · rcases mem_iUnion.mp hyU with ⟨j₁, hj₁⟩
            exact (Set.disjoint_left.mp (hU_disj_SR k j₁) hj₁ (Or.inl (Or.inl (Or.inr ⟨p, rfl⟩)))).elim
        z_ball_sub := by rw [P1.hr2_eq k i₁]; exact SR.z_ball_sub
        z_ball_cover := SR.z_ball_cover
        hx_safe_open := SR.hx_safe_open
        hx_safe_out := SR.hx_safe_out }

/-- All static carrier and mixed-chain conditions for the new sphere. -/
theorem cdxUltra3A_richClear_of_capData
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (caps : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet), CdxUltra3ARichCleanCapData P1 k i₁) :
    ∃ S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁,
      (∀ k i₁ l, k ≠ l → Disjoint (S_clean k i₁).closedCarrier (P1.T6₁ l).baseCarrier) ∧
      (∀ k i₁ l t, Disjoint (S_clean k i₁).closedCarrier (range (P1.cap7_pos l t).disc.disc.core)) ∧
      (∀ k i₁ h, Disjoint (S_clean k i₁).closedCarrier (closure (P1.U_A1 h))) ∧
      (∀ k i₁ h, Disjoint (S_clean k i₁).closedCarrier (range (P1.D_pos3 h).disc.core)) ∧
      (∀ k i₁, ∀ x ∈ (S_clean k i₁).closedCarrier,
        P1BStep3MixedChain r ε 4 6 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)) := by
  let S_clean := fun k i₁ => cdxUltra3A_richStage2OfCleanCap P1 k i₁ (caps k i₁)
  have hSclean_car (k : OG.κ) (i₁ : (P1.dec₁ k).r₁.Outlet) :
      (S_clean k i₁).closedCarrier ⊆
        range (caps k i₁).Δ.disc.framing ∪ (P1.S_raw_thin k (P1.hr1_eq k ▸ i₁)).mvfClosedCarrier := by
    rintro x (((hΔ | hM) | hV) | hF)
    · exact Or.inl hΔ
    · exact Or.inr (Or.inl (Or.inl hM))
    · exact Or.inr (Or.inl (Or.inr hV))
    · exact Or.inr (Or.inr hF)
  have hMVF_sub_raw (k : OG.κ) (i₁ : (P1.dec₁ k).r₁.Outlet) :
      (P1.S_raw_thin k (P1.hr1_eq k ▸ i₁)).mvfClosedCarrier ⊆
        (P0.S_raw k (P1.hr1_eq k ▸ i₁)).closedCarrier :=
    (P1.hSraw_thin_mvf k _).trans (cdxS1_mvfSubsetClosedCarrier _)
  refine ⟨S_clean,
    fun k i₁ l hne => Disjoint.mono_left (hSclean_car k i₁)
      (Disjoint.union_left ((caps k i₁).hΔ_base l)
        (Disjoint.mono_right (P1.hbase_sub l) (Disjoint.union_right
          ((P0.S_raw_foreign_base k _ l hne).mono_left (hMVF_sub_raw k i₁))
          (disjoint_iUnion_right.mpr fun j₁ =>
            (P0.U_clean_disj_Sraw l j₁ k _).symm.mono (hMVF_sub_raw k i₁) subset_closure)))),
    fun k i₁ l t => Disjoint.mono_left (hSclean_car k i₁)
      (Disjoint.union_left ((caps k i₁).hΔ_cap7 l t) (by
        have hEq : range (P1.cap7_pos l t).disc.disc.core =
            range (S0.cap7_gp l (P1.ePlusTerm l t).1).disc.disc.core := by
          ext y; simp [P1.hcap7_pos_core]
        rw [hEq]; exact (P0.S_raw_MVF_disj_cap7 k _ l (P1.ePlusTerm l t).1).mono_left (P1.hSraw_thin_mvf k _))),
    fun k i₁ h => Disjoint.mono_left (hSclean_car k i₁)
      (Disjoint.union_left ((caps k i₁).hΔ_UA1 h)
        ((P1.hWh_disj_Sraw h k (P1.hr1_eq k ▸ i₁)).symm.mono
          (cdxS1_mvfSubsetClosedCarrier _) ((P1.hUA1_cl_sub h).trans sdiff_subset))),
    fun k i₁ h => Disjoint.mono_left (hSclean_car k i₁)
      (Disjoint.union_left ((caps k i₁).hΔ_Dpos3 h)
        ((P1.hWh_disj_Sraw h k (P1.hr1_eq k ▸ i₁)).symm.mono
          (cdxS1_mvfSubsetClosedCarrier _) ((P1.D_pos3 h).disc.range_core_subset.trans
            ((P1.hDpos3_sub_Vext h).trans (P1.hVext_sub_W h))))),
    fun k i₁ x hx => ?_⟩
  rcases hSclean_car k i₁ hx with hΔ | hM
  · exact (caps k i₁).hΔ_mixed x hΔ
  · rw [P1.hCol_eq k]
    exact p1bStep3_mixedChain_mono (by omega) (by omega) (P0.S_raw_mixed k _ x (hMVF_sub_raw k i₁ hM))

/-- The cap construction is now the sole obligation of this sufficient
condition for Piece 3-pre. -/
def CdxUltra3ARichClearCaps : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (_hCol : P1BStep3CollarAndLShrunk C1)
    (S0 : P1BStep3Stage0Data C1)
    (P0 : P1BStep3Prop181Step0Data C1 S0)
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (k : OG.κ) (i₁ : (P1.dec₁ k).r₁.Outlet),
    Nonempty (CdxUltra3ARichCleanCapData P1 k i₁)

theorem cdxUltra3A_richClear_of_clearCaps
    (h : CdxUltra3ARichClearCaps) : P1BStep3P181S3_S1_ClearSrawRich := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 hCol S0 P0 P1
  exact cdxUltra3A_richClear_of_capData P1 (fun k i₁ => Classical.choice (h ε P OG D H5 C1 hCol S0 P0 P1 k i₁))

end RichStage2Assembly

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_richStage2OfCleanCap
#print axioms Poincare4DModern.Core.cdxUltra3A_richClear_of_capData
#print axioms Poincare4DModern.Core.cdxUltra3A_richClear_of_clearCaps
