import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_19_GuardedStep0Triple4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_04C2_CloseProp181Step04D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Guarded Stage-0 dual sphere

Restrict the exterior-meridian construction to the complement of the
closed guard. The guard is not imposed on the whole higher lifted
grope: only the meridian, seam and planar patch must miss it. The
existing contraction and mixed-control conclusions are unchanged.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private rb04c2_ga_out_pt rb04c2_sb_out_pt rb04c2_ga_disj_sb
  rb04c2_zcore_rot_disj rb04c2_Kr2in rb04c2_R2in rb04c2_Vamb
  rb04c2_sb_collar_core rb04c2_sb_base_iff
  rb04c2_r2_band_cover from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_04C2_CloseProp181Step04D

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

attribute [local irreducible] smoothModelGropeLevel
  SmoothModelGrope4D.subGropeRot SmoothModelGrope4D.shrinkOuterCollar

set_option genInjectivity false in
structure CdxUltra3AExtData (K_obs : Set M) where
  α_ext : ℝ
  ρ_ext : ℝ
  ε_ext : ℝ
  δ_B' : ℝ
  b_ext : FramedDiskBoundary M K_obs
  T_ext : SmoothModelGrope4D b_ext 4
  D_ext : SmoothCap4D b_ext

structure CdxUltra3AExtProp {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (S0 : P1BStep3Stage0Data C1) (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet)
    (sc : RB04C2Sc) (cp : RB04C2Sets (M := M) S0 k i₁)
    (st : RB04C2Stages OG.obstacleWExt) (ed : CdxUltra3AExtData (M := M) OG.obstacleWExt) : Prop where
  hε0 : 0 < ed.ε_ext
  hδB'0 : 0 < ed.δ_B'
  hδB'_le : ed.δ_B' ≤ sc.δ_B / 4
  hεΛ_le : ed.ε_ext / sc.Λ_c ≤ ed.δ_B' / 2
  hText_body_sub : ed.T_ext.bodyCarrier ⊆
    st.G_A.bodyCarrier ∪ (rb04c2_Vamb S0 k i₁ sc cp \
      (st.S₁'.toThickened.thickening ∪ (rb04c2_Aavoid S0 k i₁ ∪ rb04c2_R2in S0 k i₁ sc) ∪ rb04c2_Zcore S0 k i₁))
  hText_caps_sub : ed.T_ext.capsCarrier ⊆ st.G_A.capsCarrier
  hText_open_sub : ed.T_ext.openCapsCarrier ⊆ st.G_A.openCapsCarrier
  hText_body_Z : Disjoint ed.T_ext.bodyCarrier (rb04c2_Zcore S0 k i₁)
  hText_caps_Z : Disjoint ed.T_ext.capsCarrier (rb04c2_Zcore S0 k i₁)
  hText_body_SB : Disjoint ed.T_ext.bodyCarrier st.S_B.toThickened.thickening
  hText_inter_D : ed.T_ext.bodyCarrier ∩ range ed.D_ext.disc.framing = range ed.b_ext.map
  hDext_inj : Function.Injective ed.D_ext.disc.framing
  hDext_sub : range ed.D_ext.disc.framing ⊆ rb04c2_Vamb S0 k i₁ sc cp \
    (st.S₁'.toThickened.thickening ∪ (rb04c2_Aavoid S0 k i₁ ∪ rb04c2_R2in S0 k i₁ sc) ∪ rb04c2_Zcore S0 k i₁)
  hDext_eq : ∀ p : StandardHandle, ed.D_ext.disc.framing p =
    st.S₁'.torusMap st.j' (extLinkingAnnulus4D ed.ε_ext ed.α_ext ed.ρ_ext (extAffMerid (handleToEuc4 p)))
  hHit0 : ed.D_ext.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ =
    st.S_B.baseMap (euc2ProdToEuc4 (extMeridHitPt ed.ε_ext sc.Λ_c ed.ρ_ext 0, 0))
  hHitUniq : ∀ x : ClosedD2, ed.D_ext.disc.core x ∈ st.S_B.toThickened.coreSurface → (x : Euc2) = 0
  hHitTr : IsManifoldTransverseAt 4
    (fun x : Euc2 => st.S₁'.torusMap st.j' (extLinkingAnnulus4D ed.ε_ext ed.α_ext ed.ρ_ext
      (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![(0 : ℝ), 0])))))
    (fun u : Euc2 => st.S_B.baseMap (euc2ProdToEuc4 (u, 0)))
    0 (extMeridHitPt ed.ε_ext sc.Λ_c ed.ρ_ext 0)


set_option maxHeartbeats 1800000 in
private lemma cdxUltra3A_mk_guarded_ext
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5} {S0 : P1BStep3Stage0Data C1}
    {k : OG.κ} {i₁ : (S0.dec k).r₁.Outlet}
    {sc : RB04C2Sc} {tb : RB04C2Tubes S0 k i₁} {cp : RB04C2Sets (M := M) S0 k i₁}
    {st : RB04C2Stages OG.obstacleWExt}
    (hsc : RB04C2ScProp sc tb.ρ_tube1 tb.ρ_tube1' tb.ρ_tube2 tb.ρ_side)
    (hgm : RB04C2GeomProp S0 k i₁ sc tb cp)
    (hst : RB04C2StageProp S0 k i₁ sc tb cp st)
    (Z : Set M) (hZcl : IsClosed Z) (hZst : Disjoint Z st.S₁.toThickened.thickening) :
    ∃ ed : CdxUltra3AExtData (M := M) OG.obstacleWExt, CdxUltra3AExtProp S0 k i₁ sc cp st ed ∧
      Disjoint (range ed.D_ext.disc.framing) Z := by
  classical
  let T6 := C1.T6 k; let dec := S0.dec k
  let r₁ := dec.r₁; let i₁d := fplus_dualStage1Outlet dec i₁
  let r₂ := dec.r₂ i₁; let r₂d := dec.r₂ i₁d
  have hs₁ : (Tower.attach r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hr₁_W : r₁.surface.image ⊆ T6.W := (subset_union_left.trans (Tower.stage dec.h₁)).trans hs₁
  have hr₂_W : r₂.surface.image ⊆ T6.W :=
    (dec.eq₂ i₁ ▸ (subset_union_left.trans (Tower.stage (dec.h₂ i₁)))).trans
      ((Tower.child_subset dec.h₁ i₁).trans hs₁)
  have hGA_inter_S : st.G_A.bodyCarrier ∩ st.S₁'.toThickened.thickening =
      range (st.S₁'.toThickened.basisA st.j').map := by
    refine subset_antisymm ?_
      (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier st.G_A) (st.S₁'.toThickened.basisA_subset st.j'))
    intro y ⟨hyG, hyS⟩; rw [hst.hS1'_th] at hyS
    rcases hst.hGA_twoZone y hyG with hyK | ⟨p, hp, rfl⟩
    · exact absurd hyK (Set.disjoint_left.mp hst.hS1_disj_Kbd hyS)
    · have ho := rb04c2_ga_out_pt hsc hgm p hp; dsimp only at ho
      have hle := hst.hS1_torNorm _ _ ho.1 (by rwa [← ho.2.2.2.2.2.1])
        (by linarith only [ho.2.1, hsc.hηc_t1', hsc.hρtor_ηc, hsc.hηc0, hsc.hρtor0])
      have hp1 : ‖(p.1 : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
          (not_lt.mp fun hlt => not_lt_of_ge hle (ho.2.2.2.2.1 hlt))
      exact ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, hst.hbA_eq ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩⟩
  have hSB_inter_S : st.S_B.toThickened.thickening ∩ st.S₁'.toThickened.thickening =
      range (st.S₁'.toThickened.basisB st.j').map := by
    refine subset_antisymm ?_
      (subset_inter st.S_B.toThickened.bdry_subset (st.S₁'.toThickened.basisB_subset st.j'))
    intro y ⟨hyB, hyS⟩; rw [hst.hS1'_th] at hyS
    rcases hst.hSB_twoZone y hyB with ⟨x, hx, rfl⟩ | ⟨p, hp, rfl⟩
    · obtain ⟨x', ⟨hxV, hx'W⟩, hEq⟩ := hst.hS1_sub_Vr1 hyS
      have hxin := hgm.hKs2_tube_sub hx
      exact absurd (T6.injective hx'W (hgm.hUc0_W i₁ hxin.2) hEq ▸ hxV)
        (Set.disjoint_left.mp hgm.hVs2_disj_Vr1 hxin.1)
    · have ho := rb04c2_sb_out_pt hsc hgm p hp; dsimp only at ho
      have hle := hst.hS1_torNorm _ _ ho.1 (by rwa [← ho.2.2.2.2.2])
        (by linarith only [ho.2.1, hsc.hηc_t1', hsc.hρtor_ηc, hsc.hηc0, hsc.hρtor0])
      have hp1 : ‖(p.1 : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
          (not_lt.mp fun hlt => not_lt_of_ge hle (ho.2.2.2.2.1 hlt))
      exact ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, hst.hbB_eq ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩⟩
  have hGA_openCaps_disj : Disjoint st.G_A.openCapsCarrier
      (st.S₁'.toThickened.thickening ∪ st.G_A.bodyCarrier) := by
    refine disjoint_union_right.mpr ⟨?_, p1bStep1B_openCapsCarrier_disj_bodyCarrier st.G_A⟩
    rw [hst.hS1'_th]
    exact (disjoint_union_left.mpr ⟨hst.hS1_disj_Kbd.symm,
      hst.hS1_disj_Ecaps.symm.mono_left (hgm.hKext_sub.trans hgm.hEopen_sub)⟩).mono_left hst.hGA_openCaps
  have hδband_gt : sc.ρ_tor < sc.ρ_tor * (1 + sc.Λ_c * (sc.δ_B / 4)) := by
    have hp : 0 < sc.Λ_c * (sc.δ_B / 4) := mul_pos hsc.hΛc0 (by linarith only [hsc.hδB0])
    nlinarith only [hsc.hρtor0, hp]
  have hKr2in_sub : rb04c2_Kr2in S0 k i₁ sc ⊆ r₂.surface.sites.surface :=
    union_subset (by rintro _ ⟨z, ⟨hz, _⟩, rfl⟩; exact r₂.surface.sites.plane_mem_surface hz)
      (iUnion₂_subset fun p hp => by rintro _ ⟨t, ht, rfl⟩; exact r₂.surface.sites.torus_mem_surface hp t ht)
  have hKr2in_cpt : IsCompact (rb04c2_Kr2in S0 k i₁ sc) :=
    (((isCompact_closedBall (0 : ℂ) _).inter_left
        (isClosed_closedBall.sdiff (isOpen_biUnion fun p _ => p.openDisk_open))).image_of_continuousOn
      (r₂.surface.sites.diffeoOn_planeInclusion.cont.mono
        (inter_subset_left.trans r₂.surface.sites.puncturedDisk_subset_chart))).union
    (r₂.surface.sites.finite.isCompact_biUnion fun p hp =>
      isCompact_puncturedTorus.image_of_continuousOn
        ((r₂.surface.sites.diffeoOn_torusInclusion hp).cont.mono puncturedTorus_subset_chart))
  have hR2in_cl : IsClosed (rb04c2_R2in S0 k i₁ sc) :=
    ((hKr2in_cpt.image_of_continuousOn
      (r₂.surface.embeddingOn_parametrization.cont.mono hKr2in_sub)).image_of_continuousOn
      (T6.smooth.continuousOn.mono fun _ ⟨s, hs, hEq⟩ => hEq ▸ hr₂_W ⟨s, hKr2in_sub hs, rfl⟩)).isClosed
  have hR2in_disj_S1 : Disjoint (rb04c2_R2in S0 k i₁ sc) st.S₁.toThickened.thickening := by
    rw [rb04c2_R2in, Set.disjoint_left]; rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩ hyS
    by_cases hs_in : s ∈ cp.K_s2
    · obtain ⟨x', ⟨hxV, hx'W⟩, hEq⟩ := hst.hS1_sub_Vr1 hyS
      have hxx : x' = r₂.surface.chart (s, 0) := T6.injective hx'W (hr₂_W ⟨s, hKr2in_sub hs, rfl⟩) hEq
      exact Set.disjoint_left.mp hgm.hVs2_disj_Vr1 (hgm.hKs2_0_sub s hs_in).1 (hxx ▸ hxV)
    · rcases hs with ⟨z, ⟨hz_pd, hz_le⟩, rfl⟩ | htor
      · have hz_gt : 1 - sc.η_c / 8 < ‖z‖ := by
          by_contra hle; push Not at hle
          exact hs_in (hgm.hKs2_eq ▸ Or.inl ⟨z, ⟨hz_pd, mem_closedBall_zero_iff.mpr hle⟩, rfl⟩)
        have hpar : r₂.surface.parametrization (r₂.surface.sites.planeInclusion z) =
            r₁.surface.chart (r₁.surface.sites.torusInclusion i₁.1.1.1
              (i₁.1.2.outletCoordinates (z, 0)).1, (i₁.1.2.outletCoordinates (z, 0)).2) := by
          have := hgm.hδgB_eq z 0 (by linarith only [hz_gt, hsc.hηc_dgB, hsc.hηc0])
            (mem_closedBall_zero_iff.mp hz_pd.1) (by rw [norm_zero]; exact hsc.hδgB0)
          rwa [rb04c2_outletChart_one_eq] at this
        have hout_pt : (i₁.1.2.outletCoordinates (z, 0)).1 ∈ puncturedTorus :=
          hgm.hδpt i₁.1.2 (radialDirection z) 0 (by rw [abs_zero]; exact hsc.hδpt0)
        have hzn := rb04c2_outletCoords_zero_norm i₁.1.2 (mem_closedBall_zero_iff.mp hz_pd.1)
        have hle := hst.hS1_torNorm _ _ hout_pt (by rwa [← hpar])
          (by rw [hzn]; linarith only [hz_gt, hsc.hηc_t1', hsc.hηc0])
        rw [hzn] at hle; linarith only [hle, hδband_gt, mem_closedBall_zero_iff.mp hz_le]
      · exact hs_in (hgm.hKs2_eq ▸ Or.inr htor)
  have hlam0 : 0 < 2 * Real.pi * sc.ρ_tor := by have := hsc.hρtor0; positivity
  have hlam1 : 2 * Real.pi * sc.ρ_tor ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hsc.hρtor_pi (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    have h2 : 2 * Real.pi * (1 / (16 * Real.pi)) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
    linarith only [h1, h2]
  have hAext_disj_tor : Disjoint (rb04c2_Aavoid S0 k i₁ ∪ rb04c2_R2in S0 k i₁ sc)
      (st.S₁'.torusMap st.j' '' modelPuncturedTorus4D) := by
    rw [hst.hS1'_torImg, disjoint_union_left]
    refine ⟨?_, hR2in_disj_S1.mono_right (fun _ hy => by rw [st.S₁.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨st.j, hy⟩))⟩
    rw [Set.disjoint_right]; rintro _ ⟨_, ⟨⟨q, v⟩, ⟨hq_m, -⟩, rfl⟩, rfl⟩
    rw [hst.hS1_tor_j]
    have hpt := p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus (ρ := sc.ρ_tor) (sgn := 1) hlam0 hlam1 hq_m v
    have hv0 : |v.1 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans_lt
      ((mem_closedBall_zero_iff.mp v.2).trans_lt (by norm_num))
    have hv1 : |v.1 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans_lt
      ((mem_closedBall_zero_iff.mp v.2).trans_lt (by norm_num))
    have hwn : ‖(p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * sc.ρ_tor) sc.ρ_tor 1
        (torusThickMap q.1.1 q.2.1 v.1)).2‖ ≤ 2 * sc.ρ_torA := by
      rw [p1bStep3_sub1E_oaiTorusPinchedSigned_wide (mem_sphere_zero_iff_norm.mp q.1.2)
        (mem_sphere_zero_iff_norm.mp q.2.2) hv0 hv1]
      dsimp only; rw [rb04c2_normalSign_one, norm_smul, Real.norm_of_nonneg hsc.hρtor0.le,
        LinearIsometryEquiv.norm_map]
      nlinarith only [mem_closedBall_zero_iff.mp v.2, hsc.hρtor0, hsc.hρtor_torA]
    exact (hgm.hρtorA_sub ⟨(_, _), ⟨⟨_, hpt, rfl⟩, mem_closedBall_zero_iff.mpr hwn⟩, rfl⟩).2
  have hKbd_img_cl : IsClosed (T6.Φ '' cp.K_bd) :=
    (hgm.hKbd_cpt.image_of_continuousOn
      (T6.smooth.continuousOn.mono fun _ hx => (hgm.hKbd_in hx).2.1)).isClosed
  have hVamb_o : IsOpen (rb04c2_Vamb S0 k i₁ sc cp) :=
    hgm.hW_open.sdiff ((hKbd_img_cl.union hgm.hKext_cpt.isClosed).union (hgm.hA_cl.union hR2in_cl))
  have hVamb_tor : st.S₁'.torusMap st.j' '' modelPuncturedTorus4D ⊆ rb04c2_Vamb S0 k i₁ sc cp := fun y hy => by
    have hyS : y ∈ st.S₁.toThickened.thickening := by
      rw [hst.hS1'_torImg] at hy; rw [st.S₁.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨st.j, hy⟩)
    refine ⟨hst.hS1_W hyS, ?_⟩
    rintro ((hK | hE) | hA)
    · exact Set.disjoint_left.mp hst.hS1_disj_Kbd hyS hK
    · exact Set.disjoint_left.mp hst.hS1_disj_Ecaps hyS (hgm.hEopen_sub (hgm.hKext_sub hE))
    · exact Set.disjoint_left.mp hAext_disj_tor hA hy
  have hVguard : st.S₁'.torusMap st.j' '' modelPuncturedTorus4D ⊆
      rb04c2_Vamb S0 k i₁ sc cp \ Z := by
    intro y hy
    refine ⟨hVamb_tor hy,fun hz => ?_⟩
    apply Set.disjoint_left.mp hZst hz
    rw [hst.hS1'_torImg] at hy
    rw [st.S₁.thickening_eq]
    exact Or.inr (mem_iUnion.mpr ⟨st.j,hy⟩)
  let α_ext := min sc.α_col (gropeShiftBound 4)
  have hαext0 : 0 < α_ext := lt_min hsc.hαcol0 (by unfold gropeShiftBound; positivity)
  have hαext_le : α_ext ≤ gropeShiftBound 4 := min_le_right _ _
  have hαext_col : α_ext ≤ sc.α_col := min_le_left _ _
  have hαext16 : α_ext ≤ 1 / 16 := hαext_col.trans hsc.hαcol16
  have hsin_pos : 0 < Real.sin α_ext :=
    Real.sin_pos_of_pos_of_lt_pi hαext0 (by linarith only [hαext16, Real.two_le_pi])
  let ρ_ext := Real.sin α_ext / 8
  have hρext0 : 0 < ρ_ext := by positivity
  have hZcore_disj_proj : Disjoint (rb04c2_Zcore S0 k i₁)
      (st.S₁'.torusMap st.j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α_ext ρ_ext) ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) := by
    rw [rb04c2_Zcore, disjoint_union_left]
    refine ⟨hst.hKproj_colL hαext0 hαext_col hρext0 le_rfl, ?_⟩
    rw [dec.eq₂ i₁d]
    exact rb04c2_Kproj_disj_rpar_and_tdual r₁.surface r₂d (dec.h₂ i₁d) T6.injective hr₁_W
      hgm.he_eq1 hgm.hsurf1_sub hgm.htube1_sub i₁.1.1 i₁.1.2 hgm.hηc_sites2d le_rfl hsc.hηc_t1
      (fun z hlo hhi => hgm.hδgA_eq z 0 (by linarith only [hlo, hsc.hηc_dgA]) hhi (by rw [norm_zero]; exact hsc.hδgA0))
      hgm.hKhd_split st.S₁ st.j st.S₁' st.j' hst.hS1'_torEq_sec hst.hS1'_torEq_fst
      hsc.hρtor0 hsc.hρtor_pi hsc.hρtor_t1 hst.hS1_tor_j hst.hS1_disj_Khd
      hαext0 hαext16 hρext0 le_rfl
  obtain ⟨ε_ext, δ_B', b_ext, T_ext, D_ext,
      hε0, _, _, hδB'0, hδB'_le, hεΛ_le,
      hText_body_sub, hText_caps_sub, hText_open_sub,
      hText_body_Z, hText_caps_Z, _, hText_body_SB,
      hText_inter_D, hDext_injOn, hDext_sub, _, _, hDext_eq, hDext_slice⟩ :=
    p1bStep3A_exterior_TMinus_coreAvoid (a := 3) st.S₁' st.j' st.G_A st.S_B
      hsc.hδA0 hsc.hδA8 hsc.hΛc0 hsc.hΛc2 hsc.hδB0 hsc.hδB8 hsc.hΛc0 hsc.hΛc2
      hst.hGA_col hst.hSB_col hGA_inter_S hSB_inter_S (rb04c2_ga_disj_sb hsc hgm hst) hGA_openCaps_disj
      (ε_max := 1 / 8) (by norm_num) hαext0 hαext_le hρext0 le_rfl
      (rb04c2_Vamb S0 k i₁ sc cp \ Z) (hVamb_o.sdiff hZcl) hVguard
      (hgm.hW_obs.mono_left (sdiff_subset.trans sdiff_subset))
      (Set.disjoint_left.mpr fun _ hV hO => hV.1.2 (Or.inl (hst.hGA_openCaps hO)))
      (rb04c2_Aavoid S0 k i₁ ∪ rb04c2_R2in S0 k i₁ sc) (hgm.hA_cl.union hR2in_cl) hAext_disj_tor
      (rb04c2_Zcore S0 k i₁) hgm.hZcore_cl hZcore_disj_proj
      (fun {_} hc0 hc {_} hβ0 hβ hρs => rb04c2_zcore_rot_disj hsc hgm hst hρext0 hc0 hc hβ0 hβ hρs _)
  have hs0 := hDext_slice 0 (by norm_num); dsimp only at hs0
  have hv0_eq : ∀ hle, (⟨WithLp.toLp 2 ![(0 : ℝ), 0], hle⟩ : ClosedD2) =
      ⟨0, mem_closedBall_self zero_le_one⟩ := fun _ => Subtype.ext (by ext i; fin_cases i <;> simp)
  refine ⟨⟨α_ext, ρ_ext, ε_ext, δ_B', b_ext, T_ext, D_ext⟩,
    ⟨hε0, hδB'0, hδB'_le, hεΛ_le, (hText_body_sub.trans (union_subset_union_right _
       (sdiff_subset_sdiff_left sdiff_subset))), hText_caps_sub, hText_open_sub,
     hText_body_Z, hText_caps_Z, hText_body_SB, hText_inter_D,
     fun _ _ h => hDext_injOn trivial trivial h,
     hDext_sub.trans (sdiff_subset_sdiff_left sdiff_subset), hDext_eq,
     ?_, ?_, hs0.2.2.2.2⟩,
     Set.disjoint_left.mpr fun y hy hz => (hDext_sub hy).1.2 hz⟩
  · have h := hs0.2.2.1; rw [hv0_eq] at h; exact h
  · intro x hx
    have h := (hs0.2.2.2.1 x (D_ext.disc.core x) hx (by rw [hv0_eq]; rfl)).1
    exact congrArg Subtype.val h


private lemma cdxUltra3A_text_clean
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5} {S0 : P1BStep3Stage0Data C1}
    {k : OG.κ} {i₁ : (S0.dec k).r₁.Outlet}
    {sc : RB04C2Sc} {tb : RB04C2Tubes S0 k i₁} {cp : RB04C2Sets (M := M) S0 k i₁}
    {st : RB04C2Stages OG.obstacleWExt} {ed : CdxUltra3AExtData (M := M) OG.obstacleWExt}
    (hsc : RB04C2ScProp sc tb.ρ_tube1 tb.ρ_tube1' tb.ρ_tube2 tb.ρ_side)
    (hgm : RB04C2GeomProp S0 k i₁ sc tb cp)
    (hst : RB04C2StageProp S0 k i₁ sc tb cp st)
    (hed : CdxUltra3AExtProp S0 k i₁ sc cp st ed) :
    ed.T_ext.carrier ⊆ (rb04c2_Room0 C1 k \ OG.obstacleWExt) \ ((C1.T6 k).baseCarrier ∪ rb04c2_Zfor C1 k) := by
  let T6 := C1.T6 k; let dec := S0.dec k; let r₁ := dec.r₁
  let i₁d := fplus_dualStage1Outlet dec i₁; let r₂ := dec.r₂ i₁
  have hne : i₁d ≠ i₁ := fplus_dualStage1Outlet_ne dec i₁
  have ha₁ : (Tower.attach r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have hs₁ : (Tower.attach r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hr₂_W : r₂.surface.image ⊆ T6.W :=
    (dec.eq₂ i₁ ▸ (subset_union_left.trans (Tower.stage (dec.h₂ i₁)))).trans
      ((Tower.child_subset dec.h₁ i₁).trans hs₁)
  have hKbd_not_bf : ∀ {xK : complexTwoSpace}, xK ∈ cp.K_bd → T6.Φ xK ∉ rb04c2_Zcore S0 k i₁ →
      T6.Φ xK ∉ T6.baseCarrier ∪ rb04c2_Zfor C1 k := by
    intro xK hxK hnotZ hbf
    have hK := hgm.hKbd_in hxK
    rcases hbf with hbase | hfor
    · rcases hgm.hBase_split hbase with ((hR | hC) | h1d) | ⟨x2, hx2, hEq⟩
      · exact hK.2.2 (Or.inr hR)
      · exact hnotZ (Or.inl hC)
      · exact hnotZ (Or.inr h1d)
      · have hx2_h1 : x2 ∈ (dec.h₁ i₁).support := by rw [dec.eq₂ i₁]; exact Tower.stage _ (Or.inl hx2)
        have hxx := T6.injective (hr₂_W hx2) hK.2.1 hEq
        by_cases hb2 : x2 ∈ (dec.h₁ i₁).attachingBoundary.support
        · exact Set.disjoint_left.mp (hgm.hUc0_disj_r1 i₁d) hK.1 (hxx ▸ ((ha₁.contact i₁).symm ▸ hb2).1)
        · exact Set.disjoint_left.mp (hgm.hUc0_pw hne) hK.1 (hxx ▸ hgm.hUc0_int i₁ ⟨hx2_h1, hb2⟩)
    · exact hK.2.2 (Or.inl (Or.inr hfor))
  intro y hyT
  rcases hyT with hyB | hyC
  · have hnotZ : y ∉ rb04c2_Zcore S0 k i₁ := Set.disjoint_left.mp hed.hText_body_Z hyB
    rcases hed.hText_body_sub hyB with hyGA | ⟨hV, hnotS⟩
    · refine ⟨⟨hgm.hW_sub_Room (hst.hGA_W hyGA), Set.disjoint_left.mp hgm.hW_obs (hst.hGA_W hyGA)⟩, ?_⟩
      rcases hst.hGA_twoZone y hyGA with ⟨xK, hxK, rfl⟩ | ⟨p, hp, rfl⟩
      · exact hKbd_not_bf hxK hnotZ
      · have ho := rb04c2_ga_out_pt hsc hgm p hp; dsimp only at ho
        let outA := i₁d.1.2.outletCoordinates (p1bStep3A_extPolarCollarMap sc.η_c sc.δ_c sc.ρ_tor sc.Λ_c sc.sgn_A (cp.TW_c (handleToEuc4 p)))
        have hInTorA := hgm.hρtorA_sub ⟨(r₁.surface.sites.torusInclusion i₁.1.1.1 outA.1, outA.2),
          ⟨⟨outA.1, ho.1, rfl⟩, mem_closedBall_zero_iff.mpr
            (by linarith only [ho.2.1, hsc.hηc_torA, hsc.hρtor_ηc, hsc.hηc0, hsc.hρtor0])⟩, rfl⟩
        rw [← ho.2.2.2.2.2.1] at hInTorA
        rintro (hbase | hfor)
        · rcases hgm.hBase_split hbase with ((hR | hC) | h1d) | ⟨_, ⟨s, hs, rfl⟩, hEq⟩
          · exact hInTorA.2 (Or.inr hR)
          · exact hnotZ (Or.inl hC)
          · exact hnotZ (Or.inr h1d)
          · by_cases hs2 : s ∈ cp.K_s2
            · have hxx : r₂.surface.chart (s, 0) = _ := T6.injective (hr₂_W ⟨s, hs, rfl⟩) hInTorA.1 hEq
              rw [ho.2.2.2.2.2.1] at hxx
              exact hgm.hUc0_side i₁ i₁d hne.symm outA.1 outA.2 ho.1
                (by linarith only [ho.2.1, hsc.hηc_side, hsc.hρtor_ηc, hsc.hηc0, hsc.hρtor0])
                ho.2.2.1 ho.2.2.2.1 (hxx ▸ (hgm.hKs2_0_sub s hs2).2)
            · rcases r₂.surface.sites.mem_surface_iff.mp hs with ⟨z, hz_pd, rfl⟩ | ⟨p2, hp2, t2, ht2, rfl⟩
              · have hz_gt : 1 - sc.η_c / 8 < ‖z‖ := by
                  by_contra hle; push Not at hle
                  exact hs2 (hgm.hKs2_eq ▸ Or.inl ⟨z, ⟨hz_pd, mem_closedBall_zero_iff.mpr hle⟩, rfl⟩)
                have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz_pd.1
                have hpar : r₂.surface.parametrization (r₂.surface.sites.planeInclusion z) =
                    r₁.surface.chart (r₁.surface.sites.torusInclusion i₁.1.1.1
                      (i₁.1.2.outletCoordinates (z, 0)).1, (i₁.1.2.outletCoordinates (z, 0)).2) := by
                  have := hgm.hδgB_eq z 0 (by linarith only [hz_gt, hsc.hηc_dgB, hsc.hηc0]) hz1
                    (by rw [norm_zero]; exact hsc.hδgB0)
                  rwa [rb04c2_outletChart_one_eq] at this
                have hsrcA := hgm.htube1_sub (show (r₁.surface.sites.torusInclusion i₁.1.1.1 outA.1, outA.2) ∈
                    tb.U_surf1 ×ˢ ball (0 : ℂ) tb.ρ_tube1 from
                  ⟨hgm.hsurf1_sub (r₁.surface.sites.torus_mem_surface i₁.1.1.2 outA.1 ho.1),
                    mem_ball_zero_iff.mpr (by linarith only [ho.2.1, hsc.hηc_t1, hsc.hρtor_ηc, hsc.hηc0, hsc.hρtor0])⟩)
                have hout_pt : (i₁.1.2.outletCoordinates (z, 0)).1 ∈ puncturedTorus :=
                  hgm.hδpt i₁.1.2 (radialDirection z) 0 (by rw [abs_zero]; exact hsc.hδpt0)
                have hzn := rb04c2_outletCoords_zero_norm i₁.1.2 hz1
                have hsrcB := hgm.htube1_sub (show (r₁.surface.sites.torusInclusion i₁.1.1.1
                    (i₁.1.2.outletCoordinates (z, 0)).1, (i₁.1.2.outletCoordinates (z, 0)).2) ∈
                    tb.U_surf1 ×ˢ ball (0 : ℂ) tb.ρ_tube1 from
                  ⟨hgm.hsurf1_sub (r₁.surface.sites.torus_mem_surface i₁.1.1.2 _ hout_pt),
                    mem_ball_zero_iff.mpr (by rw [hzn]; linarith only [hz_gt, hsc.hηc_t1, hsc.hηc0])⟩)
                have hxx := T6.injective (hr₂_W ⟨_, hs, rfl⟩) hInTorA.1 hEq
                rw [hpar, ho.2.2.2.2.2.1] at hxx
                have hw_eq : (i₁.1.2.outletCoordinates (z, 0)).2 = outA.2 :=
                  (Prod.mk.inj (tb.e_r1.injOn hsrcB.1 hsrcA.1 (by rw [hgm.he_eq1]; exact hxx))).2
                cases h : i₁.1.2
                · have hAneg := ho.2.2.2.1 (by simp [fplus_dualStage1Outlet, p1bStep3_swapFactor, h])
                  have hBnn : 0 ≤ (i₁.1.2.outletCoordinates (z, 0)).2.re := by
                    rw [h]; simp [TorusFactor.outletCoordinates, TorusFactor.signedDistance, toComplex]; linarith only [hz1]
                  rw [hw_eq] at hBnn; linarith only [hAneg, hBnn]
                · have hApos := ho.2.2.1 (by simp [fplus_dualStage1Outlet, p1bStep3_swapFactor, h])
                  have hBnp : (i₁.1.2.outletCoordinates (z, 0)).2.re ≤ 0 := by
                    rw [h]; simp [TorusFactor.outletCoordinates, TorusFactor.signedDistance, toComplex]; linarith only [hz1]
                  rw [hw_eq] at hBnp; linarith only [hApos, hBnp]
              · exact hs2 (hgm.hKs2_eq ▸ Or.inr (mem_iUnion₂.mpr ⟨p2, hp2, t2, ht2, rfl⟩))
        · exact hInTorA.2 (Or.inl (Or.inr hfor))
    · refine ⟨⟨hgm.hW_sub_Room hV.1, Set.disjoint_left.mp hgm.hW_obs hV.1⟩, ?_⟩
      rintro (hbase | hfor)
      · rcases hgm.hBase_split hbase with ((hR | hC) | h1d) | hr2
        · exact hV.2 (Or.inr (Or.inl (Or.inr hR)))
        · exact hnotZ (Or.inl hC)
        · exact hnotZ (Or.inr h1d)
        · rcases rb04c2_r2_band_cover hsc hgm hst hr2 with hR2 | hS1 | ⟨_, hSB⟩
          · exact hV.2 (Or.inr (Or.inr hR2))
          · exact hnotS (Or.inl (Or.inl hS1))
          · exact Set.disjoint_left.mp hed.hText_body_SB hyB hSB
      · exact hV.2 (Or.inr (Or.inl (Or.inl (Or.inr hfor))))
  · have hnotZ : y ∉ rb04c2_Zcore S0 k i₁ := Set.disjoint_left.mp hed.hText_caps_Z hyC
    rcases hst.hGA_caps (hed.hText_caps_sub hyC) with ⟨xK, hxK, rfl⟩ | hyE
    · have hW : T6.Φ xK ∈ T6.Φ '' T6.W := ⟨xK, (hgm.hKbd_in hxK).2.1, rfl⟩
      exact ⟨⟨hgm.hW_sub_Room hW, Set.disjoint_left.mp hgm.hW_obs hW⟩, hKbd_not_bf hxK hnotZ⟩
    · have hv := hgm.hEcaps_Vext hyE
      refine ⟨⟨hv.1, fun hO => hv.2 (Or.inl (Or.inl (Or.inl (Or.inl hO))))⟩, ?_⟩
      rintro (hbase | hfor)
      · rcases hgm.hBase_split hbase with ((hR | hC) | h1d) | hr2
        · exact hv.2 (Or.inl (Or.inr hR))
        · exact hnotZ (Or.inl hC)
        · exact hnotZ (Or.inr h1d)
        · exact hv.2 (Or.inr (image_mono subset_union_right hr2))
      · exact hv.2 (Or.inl (Or.inl (Or.inl (Or.inr hfor))))


set_option maxHeartbeats 2000000 in
theorem cdxUltra3A_step0_build_guarded_dualSphere
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (S0 : P1BStep3Stage0Data C1)
    (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet)
    (Z : Set M) (hZcl : IsClosed Z)
    (hZr1 : Disjoint Z ((C1.T6 k).Φ '' (S0.dec k).r₁.surface.image))
    (hZr2 : Disjoint Z ((C1.T6 k).Φ '' ((S0.dec k).r₂ i₁).surface.image)) :
    let T6 := C1.T6 k; let dec := S0.dec k
    ∃ S : P1BStep3Stage2DualSphere T6 dec i₁,
      S.closedCarrier ⊆ rb04c2_Room0 C1 k ∧
      Disjoint S.closedCarrier (rb04c2_Zfor C1 k) ∧
      Disjoint S.mvfClosedCarrier (rb04c2_Zcap S0 ∪ rb04c2_Kh2 S0 k) ∧
      Disjoint S.mvfClosedCarrier Z := by
  obtain ⟨sc, tb, cp, st, hsc, hgm, hst, hZst⟩ :=
    cdxUltra3A_step0_mk_guarded_triple C1 hCol S0 k i₁ Z hZcl hZr1
  obtain ⟨ed, hed, hDguard⟩ := cdxUltra3A_mk_guarded_ext hsc hgm hst Z hZcl hZst
  have hBase_cov : (C1.T6 k).baseCarrier ⊆
      rb04c2_Aavoid S0 k i₁ ∪ rb04c2_Zcore S0 k i₁ ∪ (C1.T6 k).Φ '' ((S0.dec k).r₂ i₁).surface.image := by
    intro y hy
    rcases hgm.hBase_split hy with ((hR | hC) | h1d) | hr2
    · exact Or.inl (Or.inl (Or.inr hR))
    · exact Or.inl (Or.inr (Or.inl hC))
    · exact Or.inl (Or.inr (Or.inr h1d))
    · exact Or.inr hr2
  have hDext_clean : range ed.D_ext.disc.framing ⊆
      ((C1.T6 k).Φ '' (C1.T6 k).W) \ (rb04c2_Aavoid S0 k i₁ ∪ rb04c2_Zcore S0 k i₁) := fun y hy => by
    obtain ⟨hV, hnot⟩ := hed.hDext_sub hy
    exact ⟨hV.1, fun h => h.elim (fun hA => hV.2 (Or.inr (Or.inl hA))) (fun hZ => hnot (Or.inr hZ))⟩
  have hText_clean := cdxUltra3A_text_clean hsc hgm hst hed
  have hbext_clean : range ed.b_ext.map ⊆
      ((C1.T6 k).Φ '' (C1.T6 k).W) \
        (rb04c2_Aavoid S0 k i₁ ∪ rb04c2_Zcore S0 k i₁ ∪ (C1.T6 k).Φ '' ((S0.dec k).r₂ i₁).surface.image) :=
    fun y hy => by
      have hD : y ∈ range ed.D_ext.disc.framing := (hed.hText_inter_D.symm ▸ hy).2
      refine ⟨(hDext_clean hD).1, ?_⟩
      rintro (hAZ | ⟨x, hx, rfl⟩)
      · exact (hDext_clean hD).2 hAZ
      · exact (hText_clean (Or.inl (SmoothModelGrope4D.bdry_subset_bodyCarrier ed.T_ext hy))).2
          (Or.inl (Or.inl ⟨x, Or.inl (by
            rw [(S0.dec k).eq₁]; exact Tower.child_subset _ i₁
              (by rw [(S0.dec k).eq₂ i₁]; exact Tower.stage _ (Or.inl hx))), rfl⟩))
  have hOpen_disj : Disjoint ed.T_ext.openCapsCarrier (range ed.D_ext.disc.framing) :=
    Set.disjoint_left.mpr fun _ hO hD =>
      (hed.hDext_sub hD).1.2 (Or.inl (hst.hGA_openCaps (hed.hText_open_sub hO)))
  have hDext_hit :
      let u_c := extMeridHitPt ed.ε_ext sc.Λ_c ed.ρ_ext 0
      ed.D_ext.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ = st.S_B.baseMap (euc2ProdToEuc4 (u_c, 0)) ∧
      (∀ x : ClosedD2, ed.D_ext.disc.core x ∈ (C1.T6 k).Φ '' ((S0.dec k).r₂ i₁).surface.image → (x : Euc2) = 0) ∧
      IsManifoldTransverseAt 4 (discCoreMap4D ed.D_ext.disc)
        (fun u : Euc2 => st.S_B.baseMap (euc2ProdToEuc4 (u, 0))) 0 u_c := by
    refine ⟨hed.hHit0, fun x hx => ?_, fun hpt => ?_⟩
    · obtain ⟨hV, hnotS⟩ := hed.hDext_sub (ed.D_ext.disc.range_core_subset (mem_range_self x))
      rcases rb04c2_r2_band_cover hsc hgm hst hx with hR2 | hS1 | ⟨hCore, _⟩
      · exact absurd (Or.inr (Or.inr hR2)) hV.2
      · exact absurd (Or.inl (Or.inl hS1)) hnotS
      · exact hed.hHitUniq x hCore
    · let fM : Euc2 → M := fun x : Euc2 =>
        st.S₁'.torusMap st.j' (extLinkingAnnulus4D ed.ε_ext ed.α_ext ed.ρ_ext
          (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![(0 : ℝ), 0]))))
      have hEv : discCoreMap4D ed.D_ext.disc =ᶠ[𝓝 (0 : Euc2)] fM := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with x hx
        have hzero : (WithLp.toLp 2 ![(0 : ℝ), 0] : Euc2) = 0 := by ext i; fin_cases i <;> simp
        dsimp only [fM]; rw [hzero]
        have hp := hed.hDext_eq (⟨x, ball_subset_closedBall hx⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [← ed.D_ext.disc.extMap_eq] at hp; exact hp
      have h0eq : discCoreMap4D ed.D_ext.disc 0 = fM 0 := hEv.self_of_nhds
      have hch : (chartAt Euc4 (fM 0) ∘ discCoreMap4D ed.D_ext.disc) =ᶠ[𝓝 0]
          (chartAt Euc4 (fM 0) ∘ fM) := hEv.fun_comp _
      have htr := hed.hHitTr (h0eq.symm.trans hpt)
      rw [h0eq]; dsimp only; rw [hch.fderiv_eq]; exact htr
  have hBase_cov' : (C1.T6 k).baseCarrier ⊆
      (rb04c2_Aavoid S0 k i₁ ∪ Z) ∪ rb04c2_Zcore S0 k i₁ ∪
        (C1.T6 k).Φ '' ((S0.dec k).r₂ i₁).surface.image :=
    hBase_cov.trans (union_subset_union_left _ (union_subset_union_left _ subset_union_left))
  have hDext_clean' : range ed.D_ext.disc.framing ⊆
      ((C1.T6 k).Φ '' (C1.T6 k).W) \ ((rb04c2_Aavoid S0 k i₁ ∪ Z) ∪ rb04c2_Zcore S0 k i₁) := by
    intro y hy
    refine ⟨(hDext_clean hy).1,?_⟩
    rintro ((hA | hZ) | hC)
    · exact (hDext_clean hy).2 (Or.inl hA)
    · exact Set.disjoint_left.mp hDguard hy hZ
    · exact (hDext_clean hy).2 (Or.inr hC)
  have hbext_clean' : range ed.b_ext.map ⊆
      ((C1.T6 k).Φ '' (C1.T6 k).W) \
        ((rb04c2_Aavoid S0 k i₁ ∪ Z) ∪ rb04c2_Zcore S0 k i₁ ∪
          (C1.T6 k).Φ '' ((S0.dec k).r₂ i₁).surface.image) := by
    intro y hy
    refine ⟨(hbext_clean hy).1,?_⟩
    rintro (((hA | hZ) | hC) | hr)
    · exact (hbext_clean hy).2 (Or.inl (Or.inl hA))
    · exact Set.disjoint_left.mp hDguard ((hed.hText_inter_D.symm ▸ hy).2) hZ
    · exact (hbext_clean hy).2 (Or.inl (Or.inr hC))
    · exact (hbext_clean hy).2 (Or.inr hr)
  obtain ⟨S, hS_room, hS_for, hS_mvf⟩ :=
    routeB_step0_package_dualSphere (C1.T6 k) (S0.dec k) i₁ (hgm.hA_cl.union hZcl) hgm.hZcore_cl hgm.hZfor_cl hgm.hRoom_o
      (subset_union_right.trans (subset_union_left.trans subset_union_left)) hgm.hW_sub_Room hBase_cov' st.S_B
      hsc.hρtor0 hsc.hρtor_pi hsc.hΛc0 hsc.hΛc2 hsc.hδB0 hsc.hδB8 hed.hδB'0 hed.hδB'_le hed.hε0 hed.hεΛ_le
      (by
        intro u hlo hhi
        dsimp only
        have h := rb04c2_sb_collar_core hsc hgm hst u hlo hhi
        dsimp only at h
        refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
        rintro ((hA | hZ) | hC)
        · exact h.2.2.2.2 (Or.inl hA)
        · apply Set.disjoint_left.mp hZr2 hZ
          rw [h.2.2.1]
          exact ⟨_,⟨_, ((S0.dec k).r₂ i₁).surface.sites.plane_mem_surface h.1,rfl⟩,rfl⟩
        · exact h.2.2.2.2 (Or.inr hC))
      (rb04c2_sb_base_iff hsc hgm hst) ed.T_ext ed.D_ext
      hed.hDext_inj hDext_clean' hed.hText_inter_D hOpen_disj hText_clean hbext_clean' hDext_hit
  exact ⟨S, hS_room, hS_for,
    hS_mvf.mono_right ((subset_union_left.trans subset_union_left).trans subset_union_left),
    hS_mvf.mono_right subset_union_right⟩


end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_step0_build_guarded_dualSphere
