import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_05A_Height4ContractAndBaseRest4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_03C1_ExtCollarLiftAndKproj4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_04A_Prop181Step0_CleanRooms4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_02B_DualFactoryHelpers4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1E_03B_CollarAndPatch4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Prop. 18.1 Step 0 Part 4C1: Obstacles & Dual-Sphere Packager
(`OAI_SwarmP1BDirect_Step3A_RouteB_04C1_Step0PatchAndDual4D`)

Modular, fast-compiling support layer for unconditional closure of BKKPR Prop. 18.1 Step 0
(`P1BStep3Prop181_Step0_PrecontractDuals`):
1. **`routeB_step0_terminal_mem_h2_int`**: places every Stage-6 terminal attaching circle point
   strictly inside `(dec.h₂ i₁ i₂).interiorSupport` and `(dec.h₁ i₁).interiorSupport`.
2. **`routeB_step0_obstacles`**: constructs closed `Z_forBase`, `Z_cap7_all`, `K_colL`, `K_h2_all`,
   `A_avoid`, open `Room0` (`(1, 4)` mixed-chain ball), and open `V_ext`, certifying all
   avoidance and `cap7_gp` containment hypotheses.
3. **`routeB_step0_package_dualSphere`**: abstract opaque-input packager turning any height-4
   exterior `(T_ext, D_ext)` attached along `S_B`'s `extCollar` into a complete balanced
   `P1BStep3Stage2DualSphere (C1.T6 k) (S0.dec k) i₁` inside `Room0` avoiding `Z_forBase` globally
   and avoiding `A_avoid` on `mvfClosedCarrier`.

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section Step0PatchAndDual

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

private lemma rb04c_child_int_sub {m : StageType} {r_p : TowerStage m} {h_p : r_p.Outlet → Tower}
    (ha : (Tower.attach r_p h_p).Admissible) (o : r_p.Outlet) :
    (h_p o).interiorSupport ⊆ (Tower.attach r_p h_p).interiorSupport := fun x hx => by
  refine ⟨Tower.child_subset h_p o hx.1, fun hb => ?_⟩
  have hr : x ∈ r_p.support := subset_union_left (r_p.surface.attachingBoundary_subset_image hb)
  exact hx.2 (ha.contact o ▸ ⟨hr, hx.1⟩)

/-- Every point on a terminal boundary circle `terminalBoundary t` lies strictly inside
`(dec.h₂ i₁ i₂).interiorSupport` and `(dec.h₁ i₁).interiorSupport`. -/
lemma routeB_step0_terminal_mem_h2_int
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (t : T6.tower.Terminal) {p : complexTwoSpace} (hp : p ∈ attachingCircle) :
    let σ := dec.terminalToSigma t
    (T6.tower.terminalBoundary t).chart p ∈ (dec.h₂ σ.1.1 σ.1.2.1).interiorSupport ∧
    (T6.tower.terminalBoundary t).chart p ∈ (dec.h₁ σ.1.1).interiorSupport := by
  intro σ
  have hts : t = dec.terminalToSigma.symm σ := (dec.terminalToSigma.symm_apply_apply t).symm
  rcases σ with ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  have ha₄ : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible := dec.eq₄ i₁ i₂ i₃ ▸ ha₃.sub i₃
  have ha₅ : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).Admissible :=
    dec.eq₅ i₁ i₂ i₃ i₄ ▸ ha₄.sub i₄
  have ha₆ : (Tower.attach (dec.r₆ i₁ i₂ i₃ i₄ i₅) (dec.h₆ i₁ i₂ i₃ i₄ i₅)).Admissible :=
    dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ ha₅.sub i₅
  rw [hts, dec.terminalBoundary_symm ⟨i₁, i₂, i₃, i₄, i₅⟩ o]
  let y6 : complexTwoSpace := (dec.h₆ i₁ i₂ i₃ i₄ i₅ o).attachingBoundary.chart p
  have hm6 : y6 ∈ ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).support := by
    rw [← (ha₆.entry o).framedCircle_image_eq]; exact ⟨p, hp, rfl⟩
  have h6int : y6 ∈ (dec.r₆ i₁ i₂ i₃ i₄ i₅).surface.interiorImage :=
    (dec.r₆ i₁ i₂ i₃ i₄ i₅).surface.outgoingBoundary_subset_interior o.1 hm6
  have hm5 : y6 ∈ (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport := by
    rw [dec.eq₆ i₁ i₂ i₃ i₄ i₅]
    exact ⟨Tower.stage _ (Or.inl h6int.1), h6int.2⟩
  have hm4 : y6 ∈ (dec.h₄ i₁ i₂ i₃ i₄).interiorSupport := by
    rw [dec.eq₅ i₁ i₂ i₃ i₄]; exact rb04c_child_int_sub ha₅ i₅ hm5
  have hm3 : y6 ∈ (dec.h₃ i₁ i₂ i₃).interiorSupport := by
    rw [dec.eq₄ i₁ i₂ i₃]; exact rb04c_child_int_sub ha₄ i₄ hm4
  have hm2 : y6 ∈ (dec.h₂ i₁ i₂).interiorSupport := by
    rw [dec.eq₃ i₁ i₂]; exact rb04c_child_int_sub ha₃ i₃ hm3
  have hm1 : y6 ∈ (dec.h₁ i₁).interiorSupport := by
    rw [dec.eq₂ i₁]; exact rb04c_child_int_sub ha₂ i₂ hm2
  exact ⟨hm2, hm1⟩

/-- Open/closed obstacle sets and `cap7_gp` clearance invariants for Prop. 18.1 Step 0 at `(k, i₁)`. -/
theorem routeB_step0_obstacles
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (S0 : P1BStep3Stage0Data C1)
    (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) :
    let T6 := C1.T6 k
    let dec := S0.dec k
    let i₁d := fplus_dualStage1Outlet dec i₁
    let Z_forBase : Set M := ⋃ l : {l : OG.κ // l ≠ k}, (C1.T6 l.1).baseCarrier
    let Z_cap7_all : Set M := ⋃ a : Σ l : OG.κ, (C1.T6 l).tower.Terminal,
      range (S0.cap7_gp a.1 a.2).disc.disc.core
    let K_rest : Set M := fplus_stage1_baseRest T6 dec i₁
    let K_colL : Set M := T6.Φ '' T6.L ∪ range T6.collar.collarMap
    let K_h2_all : Set M := ⋃ (i₁' : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁').Outlet),
      T6.Φ '' (dec.h₂ i₁' i₂).support
    let Room0 : Set M := {x : M | P1BStep3MixedChain r ε 1 4 x
      (T6.collar.collarMap p1bStep3_t6_anchorCollarPt)}
    let V_ext : Set M := Room0 \ (OG.obstacleWExt ∪ Z_forBase ∪ K_colL ∪ K_rest ∪
      T6.Φ '' (dec.r₁.surface.image ∪ (dec.r₂ i₁).surface.image))
    IsClosed Z_forBase ∧
    IsClosed Z_cap7_all ∧
    IsClosed K_colL ∧
    IsClosed K_h2_all ∧
    IsOpen Room0 ∧
    IsOpen V_ext ∧
    Disjoint Z_forBase T6.baseCarrier ∧
    Disjoint Z_cap7_all (T6.Φ '' dec.r₁.surface.image) ∧
    Disjoint Z_cap7_all (T6.Φ '' (dec.r₂ i₁).surface.image) ∧
    Disjoint K_h2_all (T6.Φ '' dec.r₁.surface.image) ∧
    Disjoint K_h2_all (T6.Φ '' ((dec.r₂ i₁).surface.parametrization ''
      ((dec.r₂ i₁).surface.sites.planeInclusion ''
        (closedUnitDisk ∩ (dec.r₂ i₁).surface.sites.remainingPlane (closedDisk 2))))) ∧
    Disjoint K_colL (T6.Φ '' (dec.h₁ i₁d).support) ∧
    Disjoint K_colL (T6.Φ '' (dec.h₁ i₁).support) ∧
    (∀ (i₂ : (dec.r₂ i₁d).Outlet) (i₃ : (dec.r₃ i₁d i₂).Outlet)
      (i₄ : (dec.r₄ i₁d i₂ i₃).Outlet) (i₅ : (dec.r₅ i₁d i₂ i₃ i₄).Outlet)
      (o : (dec.r₆ i₁d i₂ i₃ i₄ i₅).Outlet),
      range (S0.cap7_gp k (dec.terminalToSigma.symm ⟨⟨i₁d, i₂, i₃, i₄, i₅⟩, o⟩)).disc.disc.core ⊆ V_ext) ∧
    (∀ (i₂ : (dec.r₂ i₁d).Outlet) (i₃ : (dec.r₃ i₁d i₂).Outlet)
      (i₄ : (dec.r₄ i₁d i₂ i₃).Outlet) (i₅ : (dec.r₅ i₁d i₂ i₃ i₄).Outlet)
      (o : (dec.r₆ i₁d i₂ i₃ i₄ i₅).Outlet),
      Disjoint ((S0.cap7_gp k (dec.terminalToSigma.symm ⟨⟨i₁d, i₂, i₃, i₄, i₅⟩, o⟩)).disc.disc.framing ''
        {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (T6.Φ '' (dec.h₁ i₁d).support)) := by
  classical
  intro T6 dec i₁d Z_forBase Z_cap7_all K_rest K_colL K_h2_all Room0 V_ext
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W :=
    dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hBase_cpt (l : OG.κ) : IsCompact (C1.T6 l).baseCarrier :=
    (((C1.T6 l).tower.compact_support.union (C1.T6 l).compactL).image_of_continuousOn
      ((C1.T6 l).smooth.continuousOn.mono (C1.T6 l).base_sub)).union
      (isCompact_range (C1.T6 l).collar.isEmbedding.continuous)
  have hZfor_cl : IsClosed Z_forBase :=
    ((p1bStep3_t6_baseCarrier_locallyFinite C1.T6).comp_injective Subtype.val_injective).isClosed_iUnion
      fun l => (hBase_cpt l.1).isClosed
  have hCap_lf : LocallyFinite (fun a : Σ l : OG.κ, (C1.T6 l).tower.Terminal =>
      range (S0.cap7_gp a.1 a.2).disc.disc.core) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite C1.T6 (m_eps := 1) (m_del := 1) (by omega) (by omega)
      (fun l t => range (S0.cap7_gp l t).disc.disc.core)
      (fun l t _ hx => routeB_cap7_gp_mixedChain_1_1 S0 l t hx)
  have hZcap_cl : IsClosed Z_cap7_all :=
    hCap_lf.isClosed_iUnion fun a => (isCompact_range (S0.cap7_gp a.1 a.2).disc.disc.core.continuous).isClosed
  have hKcolL_cl : IsClosed K_colL :=
    ((T6.compactL.image_of_continuousOn
      (T6.smooth.continuousOn.mono (subset_union_right.trans T6.base_sub))).union
      (isCompact_range T6.collar.isEmbedding.continuous)).isClosed
  have hKh2_cl : IsClosed K_h2_all := by
    have _ : Finite dec.r₁.Outlet := inferInstance
    refine isClosed_iUnion_of_finite fun i₁' => isClosed_iUnion_of_finite fun i₂ => ?_
    have hsubW : (dec.h₂ i₁' i₂).support ⊆ T6.W :=
      ((dec.eq₂ i₁' ▸ Tower.child_subset (dec.h₂ i₁') i₂).trans (Tower.child_subset dec.h₁ i₁')).trans hs₁
    exact ((dec.h₂ i₁' i₂).compact_support.image_of_continuousOn
      (T6.smooth.continuousOn.mono hsubW)).isClosed
  have hKrest_cl : IsClosed K_rest := (fplus_stage1_baseRest_props T6 dec i₁).1
  have hr1_W : dec.r₁.surface.image ⊆ T6.W := (subset_union_left.trans (Tower.stage dec.h₁)).trans hs₁
  have hr2_W : (dec.r₂ i₁).surface.image ⊆ T6.W :=
    ((subset_union_left.trans (Tower.stage (dec.h₂ i₁))).trans
      (dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁))).trans hs₁
  have hr1r2_cl : IsClosed (T6.Φ '' (dec.r₁.surface.image ∪ (dec.r₂ i₁).surface.image)) :=
    ((dec.r₁.surface.isCompact_image.union (dec.r₂ i₁).surface.isCompact_image).image_of_continuousOn
      (T6.smooth.continuousOn.mono (union_subset hr1_W hr2_W))).isClosed
  have hRoom_o : IsOpen Room0 := p1bStep3_mixedChain_isOpen_left P.continuous_r (Or.inl le_rfl) _
  have hVext_o : IsOpen V_ext :=
    hRoom_o.sdiff ((((OG.isClosed_obstacleWExt.union hZfor_cl).union hKcolL_cl).union hKrest_cl).union hr1r2_cl)
  have hZfor_U : Disjoint Z_forBase T6.baseCarrier :=
    disjoint_iUnion_left.mpr fun ⟨l, hlk⟩ => p1bStep3_t6_baseCarrier_pairwise_disjoint C1.T6 hlk
  have hh2_sub_h1int : ∀ (i₁' : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁').Outlet),
      (dec.h₂ i₁' i₂).support ⊆ (dec.h₁ i₁').interiorSupport := fun i₁' i₂ x hx => by
    have ha₂' : (Tower.attach (dec.r₂ i₁') (dec.h₂ i₁')).Admissible := dec.eq₂ i₁' ▸ ha₁.sub i₁'
    refine ⟨dec.eq₂ i₁' ▸ Tower.child_subset (dec.h₂ i₁') i₂ hx, fun hb => ?_⟩
    rw [dec.eq₂ i₁'] at hb
    have hxr2 : x ∈ (dec.r₂ i₁').support :=
      subset_union_left ((dec.r₂ i₁').surface.attachingBoundary_subset_image hb)
    have hcont : x ∈ (dec.h₂ i₁' i₂).attachingBoundary.support := ha₂'.contact i₂ ▸ ⟨hxr2, hx⟩
    rw [(ha₂'.entry i₂).framedCircle_image_eq] at hcont
    exact ((dec.r₂ i₁').surface.outgoingBoundary_subset_interior i₂.1 hcont).2 hb
  have hKh2_r1 : Disjoint K_h2_all (T6.Φ '' dec.r₁.surface.image) := by
    refine disjoint_iUnion_left.mpr fun i₁' => disjoint_iUnion_left.mpr fun i₂ => ?_
    rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
    have hxW : x ∈ T6.W := hs₁ (Tower.child_subset dec.h₁ i₁' (hh2_sub_h1int i₁' i₂ hx).1)
    have hxy := T6.injective (hr1_W hy) hxW hEq
    exact Set.disjoint_left.mp (ha₁.interior_disjoint i₁') (hh2_sub_h1int i₁' i₂ hx) (hxy ▸ Or.inl hy)
  have hKh2_r2plane : Disjoint K_h2_all (T6.Φ '' ((dec.r₂ i₁).surface.parametrization ''
      ((dec.r₂ i₁).surface.sites.planeInclusion ''
        (closedUnitDisk ∩ (dec.r₂ i₁).surface.sites.remainingPlane (closedDisk 2))))) := by
    refine disjoint_iUnion_left.mpr fun i₁' => disjoint_iUnion_left.mpr fun i₂ => ?_
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨_, ⟨_, ⟨z, ⟨hz_cd, hz_rem⟩, rfl⟩, rfl⟩, hEq⟩
    have hz_pd : z ∈ (dec.r₂ i₁).surface.sites.puncturedDisk := by
      refine ⟨hz_cd, ?_⟩
      rw [HandleSites.puncturedPlane, (dec.r₂ i₁).surface.sites.remainingPlane_iff]
      intro p hp hm
      have hrem := ((dec.r₂ i₁).surface.sites.remainingPlane_iff).mp hz_rem p hp
      refine hrem ?_
      rw [closedDisk_mem]; linarith [mem_ball_zero_iff.mp hm]
    have hy_r2 : (dec.r₂ i₁).surface.parametrization ((dec.r₂ i₁).surface.sites.planeInclusion z) ∈
        (dec.r₂ i₁).surface.image :=
      ⟨_, (dec.r₂ i₁).surface.sites.plane_mem_surface hz_pd, rfl⟩
    have hxW : x ∈ T6.W := hs₁ (Tower.child_subset dec.h₁ i₁' (hh2_sub_h1int i₁' i₂ hx).1)
    have hxy := T6.injective (hr2_W hy_r2) hxW hEq
    by_cases h1 : i₁' = i₁
    · subst h1
      have ha₂ : (Tower.attach (dec.r₂ i₁') (dec.h₂ i₁')).Admissible := dec.eq₂ i₁' ▸ ha₁.sub i₁'
      have hcont : x ∈ ((dec.r₂ i₁').outletCircle i₂).support := by
        rw [← (ha₂.entry i₂).framedCircle_image_eq]
        exact (ha₂.contact i₂).symm ▸ ⟨hxy ▸ Or.inl hy_r2, hx⟩
      rw [TowerStage.outletCircle, FramedCircle.image_eq_range_circle] at hcont
      rcases hcont with ⟨θ, hθ⟩
      rw [FramedSurface.circle_outgoingBoundary] at hθ
      have hsurf_eq := (dec.r₂ i₁').surface.embeddingOn_parametrization.injOn
        ((dec.r₂ i₁').surface.sites.axisCircles_subset_interior
          ((dec.r₂ i₁').surface.sites.generatingCircle_axisCircles i₂.1.1.2 i₂.1.2 θ)).1
        ((dec.r₂ i₁').surface.sites.plane_mem_surface hz_pd) (hθ.trans hxy.symm)
      obtain ⟨w, hw1, hzw, _⟩ := (dec.r₂ i₁').surface.sites.exists_circle_coordinates i₂.1.1.2 hz_pd.2
        (axes_subset_puncturedTorus (coordinateCircle_axes i₂.1.2 θ)) hsurf_eq.symm
      rw [hzw] at hz_rem
      refine ((dec.r₂ i₁').surface.sites.remainingPlane_iff).mp hz_rem i₂.1.1.1 i₂.1.1.2 ?_
      show i₂.1.1.1.inverse.parametrize (i₂.1.1.1.parametrize w) ∈ closedDisk 2
      rw [← ScaledDisk.mem_image_iff]
      exact ⟨w, by rw [closedDisk_mem]; linarith [mem_sphere_zero_iff_norm.mp hw1], rfl⟩
    · exact Set.disjoint_left.mp (ha₁.sibling_interior_disjoint h1)
        (hh2_sub_h1int i₁' i₂ hx) (hxy ▸ (dec.eq₂ i₁ ▸ Tower.stage (dec.h₂ i₁) (Or.inl hy_r2)))
  have hCap_bdy_mem (t : T6.tower.Terminal) (u : ClosedD2) (hu1 : ‖(u : Euc2)‖ = 1) :
      (S0.cap7_gp k t).disc.disc.core u ∈
        T6.Φ '' (dec.h₂ (dec.terminalToSigma t).1.1 (dec.terminalToSigma t).1.2.1).interiorSupport := by
    let p : complexTwoSpace := (complexToEuc2CLE_A8.symm u.1, 0)
    have hp_att : p ∈ attachingCircle := attachingCircle_iff.mpr
      ⟨by simp [p, complexToEuc2CLE_A8_symm_norm, hu1], rfl⟩
    have hcol := (S0.cap7_gp k t).collar.self_of_nhdsSet hp_att
    have hp_euc : complexTwoToEuc4CLE_A8 p = handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      simp [p, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
    change T6.Φ ((T6.tower.terminalBoundary t).chart p) =
      (S0.cap7_gp k t).disc.disc.extMap (complexTwoToEuc4CLE_A8 p) at hcol
    rw [hp_euc, (S0.cap7_gp k t).disc.disc.extMap_eq] at hcol
    exact ⟨_, (routeB_step0_terminal_mem_h2_int T6 dec t hp_att).1, hcol⟩
  have hr1_base : T6.Φ '' dec.r₁.surface.image ⊆ T6.baseCarrier := by
    rintro _ ⟨x, hx, rfl⟩
    exact Or.inl ⟨x, Or.inl (by rw [dec.eq₁]; exact Tower.stage dec.h₁ (Or.inl hx)), rfl⟩
  have hZcap_r1 : Disjoint Z_cap7_all (T6.Φ '' dec.r₁.surface.image) := by
    refine disjoint_iUnion_left.mpr fun ⟨l, t⟩ => ?_
    by_cases hlk : l = k
    · subst hlk
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hr1
      by_cases hu : ‖(u : Euc2)‖ < 1
      · exact Set.disjoint_left.mp (S0.cap7_open_base l t l)
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hu, rfl⟩ (hr1_base hr1)
      · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
        obtain ⟨x, hx, hEq⟩ := hCap_bdy_mem t u hu1
        exact Set.disjoint_left.mp hKh2_r1
          (mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨_, ⟨x, hx.1, hEq⟩⟩⟩) hr1
    · exact (S0.cap7_foreign_base l t k hlk).mono (S0.cap7_gp l t).disc.disc.range_core_subset hr1_base
  have hZcap_r2 : Disjoint Z_cap7_all (T6.Φ '' (dec.r₂ i₁).surface.image) := by
    refine disjoint_iUnion_left.mpr fun ⟨l, t⟩ => ?_
    have hr2_base : T6.Φ '' (dec.r₂ i₁).surface.image ⊆ T6.baseCarrier := by
      rintro _ ⟨x, hx, rfl⟩
      exact Or.inl ⟨x, Or.inl (by
        rw [dec.eq₁]; exact Tower.child_subset dec.h₁ i₁ (by rw [dec.eq₂ i₁]; exact Tower.stage (dec.h₂ i₁) (Or.inl hx))), rfl⟩
    by_cases hlk : l = k
    · subst hlk
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨y, hy, hEq⟩
      by_cases hu : ‖(u : Euc2)‖ < 1
      · exact Set.disjoint_left.mp (S0.cap7_open_base l t l)
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hu, rfl⟩
          (hr2_base ⟨y, hy, hEq⟩)
      · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
        obtain ⟨x, hx, hxEq⟩ := hCap_bdy_mem t u hu1
        let j₁ := (dec.terminalToSigma t).1.1
        let j₂ := (dec.terminalToSigma t).1.2.1
        have hxW : x ∈ T6.W := hs₁ (Tower.child_subset dec.h₁ j₁ (hh2_sub_h1int j₁ j₂ hx.1).1)
        have hxy : y = x := T6.injective (hr2_W hy) hxW (hEq.trans hxEq.symm)
        by_cases hj : j₁ = i₁
        · subst hj
          have ha₂ : (Tower.attach (dec.r₂ j₁) (dec.h₂ j₁)).Admissible := dec.eq₂ j₁ ▸ ha₁.sub j₁
          exact Set.disjoint_left.mp (ha₂.interior_disjoint j₂) hx (hxy ▸ Or.inl hy)
        · exact Set.disjoint_left.mp (ha₁.sibling_interior_disjoint hj)
            (hh2_sub_h1int j₁ j₂ hx.1) (hxy ▸ (dec.eq₂ i₁ ▸ Tower.stage (dec.h₂ i₁) (Or.inl hy)))
    · exact (S0.cap7_foreign_base l t k hlk).mono (S0.cap7_gp l t).disc.disc.range_core_subset hr2_base
  have hCol_sym (j₁ : dec.r₁.Outlet) : Disjoint K_colL (T6.Φ '' (dec.h₁ j₁).support) :=
    (hCol k dec j₁).mono_left (union_subset subset_union_right subset_union_left)
  have hCap_in_Vext : ∀ i₂ i₃ i₄ i₅ o,
      range (S0.cap7_gp k (dec.terminalToSigma.symm ⟨⟨i₁d, i₂, i₃, i₄, i₅⟩, o⟩)).disc.disc.core ⊆ V_ext := by
    rintro i₂ i₃ i₄ i₅ o _ ⟨u, rfl⟩
    let t := dec.terminalToSigma.symm ⟨⟨i₁d, i₂, i₃, i₄, i₅⟩, o⟩
    refine ⟨p1bStep3_mixedChain_mono le_rfl (by omega)
        (routeB_cap7_gp_mixedChain_1_1 S0 k t (mem_range_self u)), ?_⟩
    rintro ((((hObs | hFor) | hCL) | hKr) | hr12)
    · exact Set.disjoint_left.mp (S0.cap7_obs k t)
        ((S0.cap7_gp k t).disc.disc.range_core_subset (mem_range_self u)) hObs
    · rcases mem_iUnion.mp hFor with ⟨⟨l, hlk⟩, hl⟩
      exact Set.disjoint_left.mp (S0.cap7_foreign_base k t l hlk.symm)
        ((S0.cap7_gp k t).disc.disc.range_core_subset (mem_range_self u)) hl
    · by_cases hu : ‖(u : Euc2)‖ < 1
      · refine Set.disjoint_left.mp (S0.cap7_open_base k t k)
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hu, rfl⟩ ?_
        rcases hCL with hL | hC
        · exact Or.inl (image_mono subset_union_right hL)
        · exact Or.inr hC
      · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
        obtain ⟨x, hx, hxEq⟩ := hCap_bdy_mem t u hu1
        have hx1 : x ∈ (dec.h₁ (dec.terminalToSigma t).1.1).support := by
          rw [dec.eq₂]; exact Tower.child_subset (dec.h₂ _) _ hx.1
        rw [show (dec.terminalToSigma t).1.1 = i₁d by simp [t]] at hx1
        exact Set.disjoint_left.mp (hCol_sym i₁d) hCL ⟨x, hx1, hxEq⟩
    · by_cases hu : ‖(u : Euc2)‖ < 1
      · refine Set.disjoint_left.mp (S0.cap7_open_base k t k)
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hu, rfl⟩ ?_
        rcases hKr with ⟨x, hx, hxEq⟩
        refine Or.inl ⟨x, Or.inl ?_, hxEq⟩
        rcases hx with h1 | h2
        · rcases mem_iUnion₂.mp h1 with ⟨j₁, _, hxj⟩
          exact dec.eq₁ ▸ Tower.child_subset dec.h₁ j₁ hxj
        · rcases mem_iUnion.mp h2 with ⟨j₂, hxj⟩
          exact dec.eq₁ ▸ Tower.child_subset dec.h₁ i₁ (dec.eq₂ i₁ ▸ Tower.child_subset (dec.h₂ i₁) j₂ hxj)
      · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
        obtain ⟨x, hx, hxEq⟩ := hCap_bdy_mem t u hu1
        have hx1 : x ∈ (dec.h₁ (dec.terminalToSigma t).1.1).support := by
          rw [dec.eq₂]; exact Tower.child_subset (dec.h₂ _) _ hx.1
        rw [show (dec.terminalToSigma t).1.1 = i₁d by simp [t]] at hx1
        exact Set.disjoint_left.mp (fplus_stage1_baseRest_props T6 dec i₁).2.2.1 hKr ⟨x, hx1, hxEq⟩
    · rcases hr12 with ⟨x, hx | hx, hxEq⟩
      · exact Set.disjoint_left.mp hZcap_r1
          (mem_iUnion.mpr ⟨⟨k, t⟩, mem_range_self u⟩) ⟨x, hx, hxEq⟩
      · exact Set.disjoint_left.mp hZcap_r2
          (mem_iUnion.mpr ⟨⟨k, t⟩, mem_range_self u⟩) ⟨x, hx, hxEq⟩
  have hCap_open_h1 : ∀ i₂ i₃ i₄ i₅ o,
      Disjoint ((S0.cap7_gp k (dec.terminalToSigma.symm ⟨⟨i₁d, i₂, i₃, i₄, i₅⟩, o⟩)).disc.disc.framing ''
        {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (T6.Φ '' (dec.h₁ i₁d).support) :=
    fun i₂ i₃ i₄ i₅ o => (S0.cap7_open_base k _ k).mono_right (by
      rintro _ ⟨x, hx, rfl⟩
      exact Or.inl ⟨x, Or.inl (by rw [dec.eq₁]; exact Tower.child_subset dec.h₁ i₁d hx), rfl⟩)
  exact ⟨hZfor_cl, hZcap_cl, hKcolL_cl, hKh2_cl, hRoom_o, hVext_o, hZfor_U,
    hZcap_r1, hZcap_r2, hKh2_r1, hKh2_r2plane, hCol_sym i₁d, hCol_sym i₁,
    hCap_in_Vext, hCap_open_h1⟩

omit [SecondCountableTopology M] in
private lemma rb04c_cinfFramedDisc_open_ball
    {K_obs : Set M} {b_F : FramedDiskBoundary M K_obs} (F : CInfFramedDisc b_F)
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 p)) ∘ F.extMap) (handleToEuc4 p)))
    {r_hit : ℝ} (hr1 : r_hit ≤ 1) :
    IsOpen (F.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ ball (0 : Euc2) r_hit ∧ (p.2 : Euc2) ∈ OpenD2}) := by
  let U_euc : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ ball (0 : Euc2) r_hit ∧ (euc4ToEuc2Prod z).2 ∈ OpenD2}
  have hUeuc_o : IsOpen U_euc :=
    (isOpen_ball.preimage euc4FstCLM.continuous).inter (isOpen_ball.preimage euc4SndCLM.continuous)
  let U_c : Set complexTwoSpace := complexTwoToEuc4CLE_A8 ⁻¹' U_euc
  have hUc_o : IsOpen U_c := hUeuc_o.preimage complexTwoToEuc4CLE_A8.continuous
  have hImg_eq : F.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ ball (0 : Euc2) r_hit ∧ (p.2 : Euc2) ∈ OpenD2} =
      (F.extMap ∘ complexTwoToEuc4CLE_A8) '' U_c := by
    ext y; constructor
    · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
      refine ⟨complexTwoToEuc4CLE_A8.symm (handleToEuc4 p), ?_, by simp [F.extMap_eq]⟩
      change handleToEuc4 p ∈ U_euc
      simpa [U_euc, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using And.intro h1 h2
    · rintro ⟨q, hq, rfl⟩
      let p : StandardHandle :=
        (⟨(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 q)).1,
          mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hq.1).le.trans hr1)⟩,
         ⟨(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 q)).2, ball_subset_closedBall hq.2⟩)
      refine ⟨p, ⟨hq.1, hq.2⟩, ?_⟩
      rw [← F.extMap_eq p]
      exact congrArg F.extMap (by simp [p, handleToEuc4])
  rw [hImg_eq]
  refine p1bStep3_open_image_of_contMDiff_bij hUc_o
    (F.contMDiff_extMap.comp complexTwoToEuc4CLE_A8.contDiff.contMDiff).contMDiffOn
    (fun q hq => ?_) hUc_o Subset.rfl
  let p : StandardHandle :=
    (⟨(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 q)).1,
      mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hq.1).le.trans hr1)⟩,
     ⟨(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 q)).2, ball_subset_closedBall hq.2⟩)
  have hpeq : handleToEuc4 p = complexTwoToEuc4CLE_A8 q := by
    simp [p, handleToEuc4]
  have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F.extMap (complexTwoToEuc4CLE_A8 q)))
      (F.extMap (complexTwoToEuc4CLE_A8 q)) :=
    contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
  have hd1 : DifferentiableAt ℝ (chartAt Euc4 (F.extMap (complexTwoToEuc4CLE_A8 q)) ∘ F.extMap)
      (complexTwoToEuc4CLE_A8 q) :=
    (contMDiffAt_iff_contDiffAt.mp (hch.comp _ F.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
  change Function.Bijective (fderiv ℝ
    ((chartAt Euc4 (F.extMap (complexTwoToEuc4CLE_A8 q)) ∘ F.extMap) ∘ complexTwoToEuc4CLE_A8) q)
  rw [fderiv_comp q hd1 complexTwoToEuc4CLE_A8.differentiableAt, complexTwoToEuc4CLE_A8.fderiv, ← hpeq]
  exact (hF_bij p).comp complexTwoToEuc4CLE_A8.bijective

omit [SecondCountableTopology M] in
private lemma rb04c_transverse_affine_swap
    {orient : SmoothOrientation4D M}
    {fM fS fF : Euc2 → M} {u_c : Euc2} {r_c : ℝ} (hrc0 : 0 < r_c)
    (hEq_SM : fM 0 = fS u_c) (hEq_FM : fF 0 = fM 0)
    (hTr : IsManifoldTransverseAt 4 fM fS 0 u_c)
    (hEvF : fF =ᶠ[𝓝 (0 : Euc2)] fun u => fS (u_c + r_c • u))
    (hDiffS : DifferentiableAt ℝ (chartAt Euc4 (fF 0) ∘ fS) u_c) :
    manifoldTransverseSign4D orient fF fM 0 0 ≠ 0 := by
  refine (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq_FM).mpr ?_
  intro _
  have hspan := hTr hEq_SM
  rw [← hEq_FM] at hspan
  let g_aff : Euc2 → Euc2 := fun u => u_c + r_c • u
  have hg0 : g_aff 0 = u_c := by simp [g_aff]
  have hgd : HasFDerivAt g_aff (r_c • ContinuousLinearMap.id ℝ Euc2) 0 := by
    have h := (hasFDerivAt_const u_c (0 : Euc2)).add ((hasFDerivAt_id (𝕜 := ℝ) (0 : Euc2)).const_smul r_c)
    refine h.congr_fderiv ?_; ext v; simp
  have hch_ev : (chartAt Euc4 (fF 0) ∘ fF) =ᶠ[𝓝 (0 : Euc2)] (chartAt Euc4 (fF 0) ∘ fS) ∘ g_aff :=
    hEvF.fun_comp (chartAt Euc4 (fF 0))
  have hfd_F : fderiv ℝ (chartAt Euc4 (fF 0) ∘ fF) 0 =
      (fderiv ℝ (chartAt Euc4 (fF 0) ∘ fS) u_c).comp (r_c • ContinuousLinearMap.id ℝ Euc2) := by
    rw [hch_ev.fderiv_eq, fderiv_comp 0 (hg0 ▸ hDiffS) hgd.differentiableAt, hg0, hgd.fderiv]
  have hrange_F : LinearMap.range (fderiv ℝ (chartAt Euc4 (fF 0) ∘ fF) 0).toLinearMap =
      LinearMap.range (fderiv ℝ (chartAt Euc4 (fF 0) ∘ fS) u_c).toLinearMap := by
    rw [hfd_F]; ext w; constructor
    · rintro ⟨v, rfl⟩; exact ⟨r_c • v, rfl⟩
    · rintro ⟨v, rfl⟩; exact ⟨r_c⁻¹ • v, by simp [smul_smul, inv_mul_cancel₀ hrc0.ne']⟩
  simpa [hrange_F, sup_comm] using hspan

set_option maxHeartbeats 1200000 in
/-- **Abstract Opaque Dual-Sphere Packager (`routeB_step0_package_dualSphere`)**:
Contracts height-4 `T_ext` via `fplus_height4_grope_balanced_contract`, builds `F_patch` via
`p1bStep3_sub1E_build_flatPatch_on_collar`, constructs `z_patch` and `(r_hit, r_z, x_safe)` via
`p1bStep3A_polarCollar_homeo_props`, thins `D_ext` to `M0` via
`p1bStep3_thinMerid_disjoint_of_stageCollar` + `uniDual_thinCap_avoid_all_and_col`, and builds
precompact `V_seam` via `routeB_exists_open_closure_subset`! -/
theorem routeB_step0_package_dualSphere
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower) (i₁ : dec.r₁.Outlet)
    {A_avoid Z_core Z_forBase Room0 : Set M}
    (hA_cl : IsClosed A_avoid) (hZcore_cl : IsClosed Z_core)
    (hZfor_cl : IsClosed Z_forBase) (hRoom_o : IsOpen Room0)
    (hFor_sub_A : Z_forBase ⊆ A_avoid)
    (hW_sub_Room : T6.Φ '' T6.W ⊆ Room0)
    (hBase_cov : T6.baseCarrier ⊆ A_avoid ∪ Z_core ∪ T6.Φ '' (dec.r₂ i₁).surface.image)
    {b_B : FramedDiskBoundary M OG.obstacleWExt}
    (S_B : SmoothModelSurfaceStage4D b_B)
    {ρ_tor Λ_c δ_B δ_B' ε_ext ρ_ext : ℝ}
    (hρtor0 : 0 < ρ_tor) (hρtor_le : ρ_tor ≤ 1 / (16 * Real.pi))
    (hΛc0 : 0 < Λ_c) (hΛc2 : Λ_c ≤ 1 / 2)
    (hδB0 : 0 < δ_B) (hδB8 : δ_B ≤ 1 / 8)
    (hδB'0 : 0 < δ_B') (hδB'_le : δ_B' ≤ δ_B / 4)
    (hε0 : 0 < ε_ext) (hεΛ_le : ε_ext / Λ_c ≤ δ_B' / 2)
    (hSB_collar : ∀ (u : Euc2) (hu_lo : 1 - δ_B / 4 ≤ ‖u‖), ‖u‖ < 1 →
      let lam := 2 * Real.pi * ρ_tor
      let hu_ne : ‖u‖ ≠ 0 := by linarith only [hu_lo, hδB8]
      let hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith only [hu_lo, hδB8]),
          inv_mul_cancel₀ hu_ne]
      let z_u : ℂ := (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
        (p1bStep3_pinchBridgeCircle lam (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val
      z_u ∈ (dec.r₂ i₁).surface.sites.puncturedDisk ∧
      z_u ∈ ball (0 : ℂ) 1 ∩ (dec.r₂ i₁).surface.sites.remainingPlane (closedDisk (3 / 4)) ∧
      S_B.baseMap (euc2ProdToEuc4 (u, 0)) =
        T6.Φ ((dec.r₂ i₁).surface.parametrization ((dec.r₂ i₁).surface.sites.planeInclusion z_u)) ∧
      S_B.baseMap (euc2ProdToEuc4 (u, 0)) ∈ (T6.Φ '' T6.W) \ (A_avoid ∪ Z_core))
    (hSB_base_iff : ∀ u v : Euc2, 1 - δ_B / 4 ≤ ‖u‖ → ‖u‖ < 1 → ‖v‖ ≤ 1 →
      S_B.baseMap (euc2ProdToEuc4 (u, v)) ∈ T6.Φ '' (dec.r₂ i₁).surface.image → v = 0)
    {b_ext : FramedDiskBoundary M OG.obstacleWExt}
    (T_ext : SmoothModelGrope4D b_ext 4)
    (D_ext : SmoothCap4D b_ext)
    (hDext_inj : Function.Injective D_ext.disc.framing)
    (hDext_sub : range D_ext.disc.framing ⊆ (T6.Φ '' T6.W) \ (A_avoid ∪ Z_core))
    (hText_inter_D : T_ext.bodyCarrier ∩ range D_ext.disc.framing = range b_ext.map)
    (hText_openCaps_disj_D : Disjoint T_ext.openCapsCarrier (range D_ext.disc.framing))
    (hText_clean : T_ext.carrier ⊆ (Room0 \ OG.obstacleWExt) \ (T6.baseCarrier ∪ Z_forBase))
    (hbext_clean : range b_ext.map ⊆ (T6.Φ '' T6.W) \ (A_avoid ∪ Z_core ∪ T6.Φ '' (dec.r₂ i₁).surface.image))
    (hDext_hit :
      let u_c := extMeridHitPt ε_ext Λ_c ρ_ext 0
      D_ext.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ = S_B.baseMap (euc2ProdToEuc4 (u_c, 0)) ∧
      (∀ x : ClosedD2, D_ext.disc.core x ∈ T6.Φ '' (dec.r₂ i₁).surface.image → (x : Euc2) = 0) ∧
      IsManifoldTransverseAt 4 (discCoreMap4D D_ext.disc)
        (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) 0 u_c) :
    ∃ S : P1BStep3Stage2DualSphere T6 dec i₁,
      S.closedCarrier ⊆ Room0 ∧
      Disjoint S.closedCarrier Z_forBase ∧
      Disjoint S.mvfClosedCarrier A_avoid := by
  classical
  let r₂ := dec.r₂ i₁
  let lam_tor := 2 * Real.pi * ρ_tor
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
  have hlam0 : 0 < lam_tor := by dsimp [lam_tor]; positivity
  have hlam1 : lam_tor ≤ 1 := by
    dsimp [lam_tor]
    have h1 : 2 * Real.pi * ρ_tor ≤ 2 * Real.pi * (1 / (16 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hρtor_le (by positivity)
    have h2 : 2 * Real.pi * (1 / (16 * Real.pi)) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
    linarith
  have hW_obs : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    disjoint_compl_left.mono_left (T6.image_sub.trans (H5.U_sub_ext k))
  have hW_open : IsOpen (T6.Φ '' T6.W) :=
    p1bStep3_open_image_of_contMDiff_bij T6.openW T6.smooth T6.regular T6.openW Subset.rfl
  have hBase_cl : IsClosed T6.baseCarrier :=
    (((T6.tower.compact_support.union T6.compactL).image_of_continuousOn
      (T6.smooth.continuousOn.mono T6.base_sub)).union
      (isCompact_range T6.collar.isEmbedding.continuous)).isClosed
  have hr2_W : r₂.surface.image ⊆ T6.W := fun x hx => T6.base_sub (Or.inl (by
    rw [dec.eq₁]; exact Tower.child_subset dec.h₁ i₁ (by rw [dec.eq₂ i₁]; exact Tower.stage (dec.h₂ i₁) (Or.inl hx))))
  have hr2_cl : IsClosed (T6.Φ '' r₂.surface.image) :=
    (r₂.surface.isCompact_image.image_of_continuousOn (T6.smooth.continuousOn.mono hr2_W)).isClosed
  -- 1. Contract height-4 `T_ext` → balanced generic `Δ0` inside `(Room0 \ obs) \ (base ∪ Z_forBase ∪ D_ext.core)`.
  let U_open : Set M := Room0 \ OG.obstacleWExt
  have hU_o : IsOpen U_open := hRoom_o.sdiff OG.isClosed_obstacleWExt
  have hU_obs : Disjoint U_open OG.obstacleWExt := disjoint_sdiff_self_left
  let Z_contr : Set M := (T6.baseCarrier ∪ Z_forBase) ∪ range D_ext.disc.core
  have hZcontr_cl : IsClosed Z_contr :=
    (hBase_cl.union hZfor_cl).union (isCompact_range D_ext.disc.core.continuous).isClosed
  have hText_UZ : T_ext.carrier \ range b_ext.map ⊆ U_open \ Z_contr := by
    intro y ⟨hyT, hyb⟩
    refine ⟨(hText_clean hyT).1, ?_⟩
    rintro (hbf | hDc)
    · exact (hText_clean hyT).2 hbf
    · have hDf : y ∈ range D_ext.disc.framing := D_ext.disc.range_core_subset hDc
      rcases hyT with hyBody | hyCaps
      · exact hyb (hText_inter_D ▸ ⟨hyBody, hDf⟩)
      · rcases fplus_grope_caps_subset_body_union_open T_ext hyCaps with hyBody | hyOpen
        · exact hyb (hText_inter_D ▸ ⟨hyBody, hDf⟩)
        · exact Set.disjoint_left.mp hText_openCaps_disj_D hyOpen hDf
  obtain ⟨Δ0, r_col, hrcol_lt, hΔ0_col, hΔ0_open, hΔ0_rng, hΔ0_sign, hΔ0_fin, hΔ0_nt, hΔ0_bal⟩ :=
    fplus_height4_grope_balanced_contract P.orient T_ext U_open hU_o hU_obs Z_contr hZcontr_cl hText_UZ
  have hΔ0_clean : range Δ0.disc.framing ⊆ U_open \ (T6.baseCarrier ∪ Z_forBase) := fun y hy => by
    rcases hΔ0_rng hy with ⟨hU, hZ⟩ | hb
    · exact ⟨hU, fun hbf => hZ (Or.inl hbf)⟩
    · exact hText_clean (Or.inl (SmoothModelGrope4D.bdry_subset_bodyCarrier T_ext hb))
  -- 2. Build precompact `V_seam` around `range b_ext.map`.
  obtain ⟨V_seam, hVseam_o, hVseam_bdy, hVseam_cpt_cl, hVseam_cl_sub⟩ :=
    routeB_exists_open_closure_subset (isCompact_range b_ext.isEmbedding.continuous)
      (hW_open.sdiff ((hA_cl.union hZcore_cl).union hr2_cl)) hbext_clean
  -- 3. Thin `D_ext` off `Δ0.openInt` → `M1`.
  have hDext_open_stage : Disjoint
      (D_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      T_ext.stage.toThickened.thickening := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hS
    have hbody : D_ext.disc.framing p ∈ T_ext.bodyCarrier := subset_union_left (subset_union_left hS)
    exact Set.disjoint_left.mp D_ext.open_disj_bdy ⟨p, hp, rfl⟩ (hText_inter_D ▸ ⟨hbody, mem_range_self p⟩)
  have hΔ0_disj_Dcore : Disjoint
      (Δ0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (range D_ext.disc.core) :=
    Set.disjoint_left.mpr fun _ hΔ hD => (hΔ0_open hΔ).2 (Or.inr hD)
  obtain ⟨M1, hM1_rng, hM1_open, hM1_core, hM1_cm, hM1_inj, hΔ0_disj_M1⟩ :=
    p1bStep3_thinMerid_disjoint_of_stageCollar T_ext.stage D_ext hDext_inj hDext_open_stage
      Δ0 hrcol_lt hΔ0_col hΔ0_disj_Dcore
  -- 4. Build flat patch `F_patch` centered at `u_c := extMeridHitPt ε_ext Λ_c ρ_ext 0`.
  let u_c : Euc2 := extMeridHitPt ε_ext Λ_c ρ_ext 0
  have huc_eq : u_c = (1 - ε_ext / (2 * Λ_c)) • torusAntiE0 := by
    simp [u_c, extMeridHitPt, extMeridHitRadius]
  let r_c : ℝ := ε_ext / (6 * Λ_c)
  have hrc0 : 0 < r_c := by dsimp [r_c]; positivity
  have hBall_bounds : ∀ u ∈ closedBall u_c (2 * r_c), 1 - δ_B' < ‖u‖ ∧ ‖u‖ < 1 := fun u hu => by
    have hεΛ_pos : 0 < ε_ext / Λ_c := div_pos hε0 hΛc0
    have hhalf : ε_ext / (2 * Λ_c) = (1 / 2 : ℝ) * (ε_ext / Λ_c) := by ring
    have huc_pos : 0 < 1 - ε_ext / (2 * Λ_c) := by linarith
    have huc_norm : ‖u_c‖ = 1 - ε_ext / (2 * Λ_c) := by
      rw [huc_eq, norm_smul, Real.norm_of_nonneg huc_pos.le, norm_torusAntiE0, mul_one]
    have hdist : ‖u - u_c‖ ≤ 2 * r_c := by rwa [mem_closedBall, dist_eq_norm] at hu
    have hlo : ‖u_c‖ - ‖u - u_c‖ ≤ ‖u‖ := by
      have := norm_sub_norm_le u_c (u_c - u); rw [sub_sub_cancel, norm_sub_rev] at this; linarith
    have hhi : ‖u‖ ≤ ‖u_c‖ + ‖u - u_c‖ := by
      have := norm_add_le u_c (u - u_c); rwa [add_sub_cancel] at this
    have h1 : ε_ext / (2 * Λ_c) + 2 * r_c = (5 / 6 : ℝ) * (ε_ext / Λ_c) := by dsimp [r_c]; ring
    have h2 : ε_ext / (2 * Λ_c) - 2 * r_c = (1 / 6 : ℝ) * (ε_ext / Λ_c) := by dsimp [r_c]; ring
    constructor <;> linarith
  have hBall_lo : ∀ u ∈ closedBall u_c (2 * r_c), 1 / 2 < ‖u‖ := fun u hu => by
    linarith [(hBall_bounds u hu).1]
  have hBall_hi : ∀ u ∈ closedBall u_c (2 * r_c), ‖u‖ < 1 := fun u hu => (hBall_bounds u hu).2
  have hCore_in : ∀ u ∈ closedBall u_c (2 * r_c),
      S_B.baseMap (euc2ProdToEuc4 (u, 0)) ∈ (T6.Φ '' T6.W) \ (A_avoid ∪ Z_core) := fun u hu =>
    (hSB_collar u (by linarith [(hBall_bounds u hu).1]) (hBall_bounds u hu).2).2.2.2
  obtain ⟨b_F, F_patch, τ, hτ0, hτ4, hF_inj, hF_bij, hF_rng_sub, hF_fr, hF_cm, hF_core⟩ :=
    p1bStep3_sub1E_build_flatPatch_on_collar S_B hrc0 hBall_lo hBall_hi
      (T6.Φ '' T6.W) hW_open hW_obs (A_avoid ∪ Z_core) (hA_cl.union hZcore_cl) hCore_in
  -- 5. Build `z_patch` and `(r_hit, r_z, x_safe)`.
  obtain ⟨_, _, _, _, huInv_open⟩ :=
    p1bStep3A_polarCollar_homeo_props hρtor0 hρtor_le hΛc0 hΛc2 hδB0 hδB8
  let zOf : Euc2 → ℂ := fun u =>
    if hu : ‖u‖ = 0 then 0 else
    let hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr (norm_ne_zero_iff.mp hu)),
        inv_mul_cancel₀ hu]
    (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
      (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
        ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val
  let z_patch : ClosedD2 → ℂ := fun x => zOf (u_c + r_c • x.1)
  have hu_in_ball : ∀ x : ClosedD2, u_c + r_c • x.1 ∈ closedBall u_c (2 * r_c) := fun x => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hrc0.le]
    nlinarith [mem_closedBall_zero_iff.mp x.2]
  have hz_pd_all : ∀ x : ClosedD2, z_patch x ∈ r₂.surface.sites.puncturedDisk := fun x => by
    obtain ⟨hu_lo, hu_hi⟩ := hBall_bounds (u_c + r_c • x.1) (hu_in_ball x)
    have hu_ne : ‖u_c + r_c • x.1‖ ≠ 0 := by linarith
    have hzp : z_patch x = (1 - ρ_tor * (1 + Λ_c * (1 - ‖u_c + r_c • x.1‖))) •
        (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u_c + r_c • x.1‖⁻¹ • (u_c + r_c • x.1), mem_sphere_zero_iff_norm.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ hu_ne])⟩)).val := by
      dsimp only [z_patch, zOf]; rw [dite_eq_right hu_ne]
    rw [hzp]; exact (hSB_collar (u_c + r_c • x.1) (by linarith) hu_hi).1
  have hz_props : ∀ x : ClosedD2,
      z_patch x ∈ ball (0 : ℂ) 1 ∩ r₂.surface.sites.remainingPlane (closedDisk (3 / 4)) ∧
      F_patch.core x = T6.Φ (r₂.surface.parametrization (r₂.surface.sites.planeInclusion (z_patch x))) := fun x => by
    obtain ⟨hu_lo, hu_hi⟩ := hBall_bounds (u_c + r_c • x.1) (hu_in_ball x)
    have hu_ne : ‖u_c + r_c • x.1‖ ≠ 0 := by linarith
    have hcol := hSB_collar (u_c + r_c • x.1) (by linarith) hu_hi
    have hzp : z_patch x = (1 - ρ_tor * (1 + Λ_c * (1 - ‖u_c + r_c • x.1‖))) •
        (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u_c + r_c • x.1‖⁻¹ • (u_c + r_c • x.1), mem_sphere_zero_iff_norm.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ hu_ne])⟩)).val := by
      dsimp only [z_patch, zOf]; rw [dite_eq_right hu_ne]
    rw [hzp, hF_core x]; exact ⟨hcol.2.1, hcol.2.2.1⟩
  have hz_cont : Continuous z_patch := by
    have hne : ∀ x : ClosedD2, ‖u_c + r_c • x.1‖ ≠ 0 := fun x => by linarith [hBall_lo _ (hu_in_ball x)]
    have haff : Continuous (fun x : ClosedD2 => u_c + r_c • x.1) :=
      continuous_const.add ((continuous_const : Continuous fun _ : ClosedD2 => r_c).smul continuous_subtype_val)
    have hdir_c : Continuous (fun x : ClosedD2 =>
        (⟨‖u_c + r_c • x.1‖⁻¹ • (u_c + r_c • x.1), mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [hBall_lo _ (hu_in_ball x)]),
            inv_mul_cancel₀ (hne x)])⟩ : BoundaryS1)) :=
      ((haff.norm.inv₀ hne).smul haff).subtype_mk _
    have hEq : z_patch = fun x : ClosedD2 =>
        (1 - ρ_tor * (1 + Λ_c * (1 - ‖u_c + r_c • x.1‖))) •
        (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u_c + r_c • x.1‖⁻¹ • (u_c + r_c • x.1), mem_sphere_zero_iff_norm.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [hBall_lo _ (hu_in_ball x)]),
              inv_mul_cancel₀ (hne x)])⟩)).val := funext fun x => by
      dsimp only [z_patch, zOf]; rw [dite_eq_right (hne x)]
    rw [hEq]
    exact (continuous_const.sub (continuous_const.mul (continuous_const.add
      (continuous_const.mul (continuous_const.sub haff.norm))))).smul
      (continuous_subtype_val.comp ((uniDual_pinchBridgeCircle_continuous hlam0 hlam1).comp
        (unitCircleEquivBoundaryS1_A9.symm.continuous.comp hdir_c)))
  have hz_inj : Function.Injective z_patch := fun x₁ x₂ hEq => by
    have hF : F_patch.core x₁ = F_patch.core x₂ := by rw [(hz_props x₁).2, (hz_props x₂).2, hEq]
    exact (Prod.mk.inj (hF_inj hF)).1
  have hz_open_img : IsOpen (z_patch '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}) := by
    have hEq : z_patch '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} =
        zOf '' ((fun x : Euc2 => u_c + r_c • x) '' OpenD2) := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨u_c + r_c • x.1, ⟨x.1, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨⟨x, ball_subset_closedBall hx⟩, hx, rfl⟩
    rw [hEq]
    have hAff_o : IsOpen ((fun x : Euc2 => u_c + r_c • x) '' OpenD2) := by
      have hpre : (fun x : Euc2 => u_c + r_c • x) '' OpenD2 =
          (fun u : Euc2 => r_c⁻¹ • (u - u_c)) ⁻¹' OpenD2 := by
        ext u; constructor
        · rintro ⟨x, hx, rfl⟩
          change r_c⁻¹ • ((u_c + r_c • x) - u_c) ∈ OpenD2
          rwa [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hrc0.ne', one_smul]
        · intro hu; exact ⟨r_c⁻¹ • (u - u_c), hu, by
            dsimp only; rw [smul_smul, mul_inv_cancel₀ hrc0.ne', one_smul, add_sub_cancel]⟩
      rw [hpre]
      exact isOpen_ball.preimage
        ((continuous_const : Continuous fun _ : Euc2 => r_c⁻¹).smul (continuous_id.sub continuous_const))
    refine huInv_open _ hAff_o ?_
    rintro _ ⟨x, hx, rfl⟩
    have hm := hu_in_ball ⟨x, ball_subset_closedBall hx⟩
    exact ⟨by linarith [(hBall_bounds _ hm).1], (hBall_bounds _ hm).2⟩
  let x0C : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  have hx0_open : (0 : Euc2) ∈ OpenD2 := mem_ball_self zero_lt_one
  let x_safe : Euc2 := (3 / 4 : ℝ) • torusBaseE0
  have hxsafe_open : x_safe ∈ OpenD2 := by
    rw [mem_ball_zero_iff]; dsimp [x_safe]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_torusBaseE0, mul_one]; norm_num
  let xsafeC : ClosedD2 := ⟨x_safe, ball_subset_closedBall hxsafe_open⟩
  have hxsafe_ne : xsafeC ≠ x0C := fun h => by
    have hn := congrArg (fun q : ClosedD2 => ‖(q : Euc2)‖) h
    dsimp [xsafeC, x0C, x_safe] at hn
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_torusBaseE0, mul_one, norm_zero] at hn
    norm_num at hn
  have hdsafe_pos : 0 < dist (z_patch xsafeC) (z_patch x0C) :=
    dist_pos.mpr fun h => hxsafe_ne (hz_inj h)
  obtain ⟨r_z0, hrz0_pos, hrz0_sub⟩ :=
    Metric.isOpen_iff.mp hz_open_img (z_patch x0C) ⟨x0C, hx0_open, rfl⟩
  let r_z : ℝ := min (r_z0 / 2) (dist (z_patch xsafeC) (z_patch x0C) / 2)
  have hrz_pos : 0 < r_z := lt_min (by positivity) (by positivity)
  have hz_ball_sub : closedBall (z_patch x0C) r_z ⊆
      ball (0 : ℂ) 1 ∩ r₂.surface.sites.remainingPlane (closedDisk (3 / 4)) := fun z hz => by
    have hlt : z ∈ ball (z_patch x0C) r_z0 := by
      rw [mem_ball]; rw [mem_closedBall] at hz
      exact lt_of_le_of_lt (hz.trans (min_le_left _ _)) (by linarith)
    rcases hrz0_sub hlt with ⟨u, _, rfl⟩
    exact (hz_props u).1
  have hxsafe_out : z_patch xsafeC ∉ closedBall (z_patch x0C) r_z := by
    rw [mem_closedBall, not_le]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨r_h0, hrh0_pos, hrh0_map⟩ := Metric.continuousAt_iff.mp hz_cont.continuousAt r_z hrz_pos
  let r_hit : ℝ := min (1 / 2) (r_h0 / 2)
  have hrhit_pos : 0 < r_hit := lt_min (by norm_num) (by positivity)
  have hrhit_lt1 : r_hit < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hz_ball_cover : z_patch '' {u : ClosedD2 | (u : Euc2) ∈ ball (0 : Euc2) r_hit} ⊆
      ball (z_patch x0C) r_z := by
    rintro _ ⟨u, hu, rfl⟩
    refine hrh0_map ?_
    change dist (u : Euc2) (0 : Euc2) < r_h0
    exact lt_of_lt_of_le (mem_ball.mp hu) ((min_le_right _ _).trans (by linarith))
  -- 6. Thin `M1` to `M0` off `T6.baseCarrier \ F_open_hit` (globally) and off `T6.baseCarrier` (collar `≥ 2/3`).
  let F_open_hit : Set M :=
    F_patch.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ ball (0 : Euc2) r_hit ∧ (p.2 : Euc2) ∈ OpenD2}
  have hFopen_o : IsOpen F_open_hit := rb04c_cinfFramedDisc_open_ball F_patch hF_bij hrhit_lt1.le
  have hM1_core_hit : ∀ w : ClosedD2, M1.disc.core w ∈ T6.baseCarrier → (w : Euc2) = 0 := fun w hw => by
    rw [hM1_core w] at hw
    have hDc := hDext_sub (D_ext.disc.range_core_subset (mem_range_self w))
    rcases hBase_cov hw with (hA | hZ) | hr2
    · exact absurd (Or.inl hA) hDc.2
    · exact absurd (Or.inr hZ) hDc.2
    · exact hDext_hit.2.1 w hr2
  have hHit0_eq : M1.disc.core x0C = F_patch.core x0C := by
    rw [hM1_core x0C, hDext_hit.1, hF_core x0C]; simp [x0C, u_c]
  have hbext_disj_base : Disjoint (range b_ext.map) T6.baseCarrier := by
    rw [Set.disjoint_left]; intro y hyb hbase
    have hbc := hbext_clean hyb
    rcases hBase_cov hbase with (hA | hZ) | hr2
    · exact hbc.2 (Or.inl (Or.inl hA))
    · exact hbc.2 (Or.inl (Or.inr hZ))
    · exact hbc.2 (Or.inr hr2)
  obtain ⟨M0, hM0_inj, hM0_rng, hM0_open, hM0_core, hM0_cm, hM0_disj_all, hM0_disj_col⟩ :=
    uniDual_thinCap_avoid_all_and_col M1 hM1_inj
      (hBase_cl.sdiff hFopen_o) hBase_cl
      (fun u hu => by
        have hu0 : (u : Euc2) = 0 := hM1_core_hit u hu.1
        have huC : u = x0C := Subtype.ext hu0
        rw [huC, hHit0_eq] at hu
        exact hu.2 ⟨(x0C, ⟨0, mem_closedBall_self zero_le_one⟩),
          ⟨mem_ball_self hrhit_pos, mem_ball_self zero_lt_one⟩, rfl⟩)
      (hbext_disj_base.mono_right diff_subset)
      (fun u hu hb => by have h0 := hM1_core_hit u hb; rw [h0, norm_zero] at hu; linarith)
      hbext_disj_base
  have hM0_sub_clean : range M0.disc.framing ⊆ (T6.Φ '' T6.W) \ (A_avoid ∪ Z_core) :=
    (hM0_rng.trans hM1_rng).trans hDext_sub
  -- 7. Assemble `P1BStep3Stage2DualSphere`!
  let S : P1BStep3Stage2DualSphere T6 dec i₁ := {
    b_F := b_F
    F_patch := F_patch
    z_patch := z_patch
    b_m := b_ext
    Δ0 := Δ0
    M0 := M0
    V_seam := V_seam
    x_end := 0
    r_hit := r_hit
    r_z := r_z
    x_safe := x_safe
    F_inj := hF_inj
    F_bij := hF_bij
    F_range_sub := hF_rng_sub.trans diff_subset
    F_disj_other_base := by
      rw [Set.disjoint_left]; intro y hyF ⟨hbase, hnr2⟩
      rcases hBase_cov hbase with (hA | hZ) | hr2
      · exact (hF_rng_sub hyF).2 (Or.inl hA)
      · exact (hF_rng_sub hyF).2 (Or.inr hZ)
      · exact hnr2 hr2
    z_cont := hz_cont
    z_inj := hz_inj
    z_open_img := hz_open_img
    z_props := hz_props
    M_clV_sub_W := union_subset (hM0_sub_clean.trans diff_subset) (hVseam_cl_sub.trans diff_subset)
    V_seam_open := hVseam_o
    V_seam_bdy := hVseam_bdy
    V_seam_cpt_cl := hVseam_cpt_cl
    V_seam_cl_obs := hW_obs.mono_left (hVseam_cl_sub.trans diff_subset)
    M0_inj := hM0_inj
    Δ_open_disj_M := hΔ0_disj_M1.mono_right hM0_open
    Δ_sign := hΔ0_sign
    Δ_fin := hΔ0_fin
    Δ_nt := hΔ0_nt
    Δ_bal := hΔ0_bal
    Δ_obs := Set.disjoint_left.mpr fun _ hy => (hΔ0_clean hy).1.2
    Δ_clV_disj_base := Disjoint.union_left
      (Set.disjoint_left.mpr fun _ hy hb => (hΔ0_clean hy).2 (Or.inl hb))
      (Set.disjoint_left.mpr fun _ hy hb => by
        rcases hBase_cov hb with (hA | hZ) | hr2
        · exact (hVseam_cl_sub hy).2 (Or.inl (Or.inl hA))
        · exact (hVseam_cl_sub hy).2 (Or.inl (Or.inr hZ))
        · exact (hVseam_cl_sub hy).2 (Or.inr hr2))
    M_col_disj_base := hM0_disj_col
    hr_hit := hrhit_pos
    hr_z := hrz_pos
    x_end_open := ⟨hx0_open, fun u hu =>
      mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hu) hrhit_lt1)⟩
    M_hit_eq := by
      rw [discCoreMap4D_eq_core M0.disc x0C, hM0_core x0C, hHit0_eq, discCoreMap4D_eq_core F_patch x0C]
    M_hit_transv := by
      have hEq_FM : discCoreMap4D F_patch 0 = discCoreMap4D M0.disc 0 := by
        rw [discCoreMap4D_eq_core M0.disc x0C, hM0_core x0C, hHit0_eq, discCoreMap4D_eq_core F_patch x0C]
      have hEq_SM : discCoreMap4D M0.disc 0 = S_B.baseMap (euc2ProdToEuc4 (u_c, 0)) := by
        rw [discCoreMap4D_eq_core M0.disc x0C, hM0_core x0C, hM1_core x0C, hDext_hit.1]
      have hTr_M0 : IsManifoldTransverseAt 4 (discCoreMap4D M0.disc)
          (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) 0 u_c := by
        rw [hM0_cm, hM1_cm]; exact hDext_hit.2.2
      have hEvF : discCoreMap4D F_patch =ᶠ[𝓝 (0 : Euc2)] fun u => S_B.baseMap (euc2ProdToEuc4 (u_c + r_c • u, 0)) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
          (by rw [norm_zero]; norm_num : ‖(0 : Euc2)‖ < 6 / 5)] with u hu
        exact hF_cm u hu
      have hSB_dom : euc2ProdToEuc4 (u_c, 0) ∈ S_B.baseOpenDom := by
        have hb := hBall_bounds u_c (mem_closedBall_self (by positivity))
        let p_h : StandardHandle := (⟨u_c, mem_closedBall_zero_iff.mpr hb.2.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        exact S_B.base_subset_dom ⟨p_h, fun l => by
          by_contra hlt; push Not at hlt
          linarith [punctureBall_norm_lt_quarter S_B.genus_pos l hlt.le, hb.1], rfl⟩
      have hSB_at : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞
          (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) u_c :=
        (S_B.contMDiffOn_baseMap.contMDiffAt (S_B.isOpen_baseOpenDom.mem_nhds hSB_dom)).comp u_c
          (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (chartAt Euc4 (discCoreMap4D F_patch 0)) (S_B.baseMap (euc2ProdToEuc4 (u_c, 0))) := by
        rw [← hEq_SM, ← hEq_FM]
        exact contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact rb04c_transverse_affine_swap hrc0 hEq_SM hEq_FM hTr_M0 hEvF
        ((contMDiffAt_iff_contDiffAt.mp (hch.comp u_c hSB_at)).differentiableAt (by simp))
    M_hit_uniq := fun w u hEq => by
      have hu_r2 : F_patch.core u ∈ T6.Φ '' r₂.surface.image := by
        rw [(hz_props u).2]
        exact ⟨_, ⟨_, r₂.surface.sites.plane_mem_surface (hz_pd_all u), rfl⟩, rfl⟩
      have hw0 : (w : Euc2) = 0 := hDext_hit.2.1 w (by rw [← hM1_core w, ← hM0_core w, hEq]; exact hu_r2)
      have hwC : w = x0C := Subtype.ext hw0
      have hFu : F_patch.core u = F_patch.core x0C := by
        rw [← hEq, hwC, hM0_core x0C, hHit0_eq]
      have huC : u = x0C := (Prod.mk.inj (hF_inj hFu)).1
      exact ⟨hw0, congrArg Subtype.val huC⟩
    M_base_loc := fun p hp_base => by
      have hp_open : M0.disc.framing p ∈ F_open_hit := by
        by_contra hnot
        exact Set.disjoint_left.mp hM0_disj_all (mem_range_self p) ⟨hp_base, hnot⟩
      rcases hp_open with ⟨q, ⟨hq1, _⟩, hqEq⟩
      rw [← hqEq] at hp_base ⊢
      have hq_r2 : F_patch.framing q ∈ T6.Φ '' r₂.surface.image := by
        rcases hBase_cov hp_base with (hA | hZ) | hr2
        · exact absurd (Or.inl hA) (hF_rng_sub (mem_range_self q)).2
        · exact absurd (Or.inr hZ) (hF_rng_sub (mem_range_self q)).2
        · exact hr2
      rw [hF_fr q] at hq_r2
      have hqb := hBall_bounds (u_c + r_c • q.1.1) (hu_in_ball q.1)
      have hτv_le : ‖τ • q.2.1‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg hτ0.le]
        nlinarith [mem_closedBall_zero_iff.mp q.2.2, hτ4]
      have hτv0 : τ • q.2.1 = 0 := hSB_base_iff _ _ (by linarith [hqb.1]) hqb.2 hτv_le hq_r2
      have hv0 : q.2.1 = 0 := (smul_eq_zero.mp hτv0).resolve_left hτ0.ne'
      refine ⟨q.1, hq1, ?_⟩
      change F_patch.framing (q.1, ⟨0, mem_closedBall_self zero_le_one⟩) = F_patch.framing q
      congr 1; exact Prod.ext rfl (Subtype.ext hv0.symm)
    z_ball_sub := hz_ball_sub
    z_ball_cover := hz_ball_cover
    hx_safe_open := hxsafe_open
    hx_safe_out := hxsafe_out
  }
  refine ⟨S, ?_, ?_, ?_⟩
  · rintro y (((hΔ | hM) | hV) | hF)
    · exact (hΔ0_clean hΔ).1.1
    · exact hW_sub_Room (hM0_sub_clean hM).1
    · exact hW_sub_Room (hVseam_cl_sub hV).1
    · exact hW_sub_Room (hF_rng_sub hF).1
  · rw [Set.disjoint_left]; rintro y (((hΔ | hM) | hV) | hF) hfor
    · exact (hΔ0_clean hΔ).2 (Or.inr hfor)
    · exact (hM0_sub_clean hM).2 (Or.inl (hFor_sub_A hfor))
    · exact (hVseam_cl_sub hV).2 (Or.inl (Or.inl (hFor_sub_A hfor)))
    · exact (hF_rng_sub hF).2 (Or.inl (hFor_sub_A hfor))
  · rw [Set.disjoint_left]; rintro y ((hM | hV) | hF) hA
    · exact (hM0_sub_clean hM).2 (Or.inl hA)
    · exact (hVseam_cl_sub hV).2 (Or.inl (Or.inl hA))
    · exact (hF_rng_sub hF).2 (Or.inl hA)

end Step0PatchAndDual

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.routeB_step0_terminal_mem_h2_int
#print axioms Poincare4DModern.Core.routeB_step0_obstacles
#print axioms Poincare4DModern.Core.routeB_step0_package_dualSphere
