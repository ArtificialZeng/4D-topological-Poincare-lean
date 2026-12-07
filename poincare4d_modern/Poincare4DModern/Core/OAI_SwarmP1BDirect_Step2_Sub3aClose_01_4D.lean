import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_Sub3aClose_00_Helpers4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_BoundaryTwistProps4D

/-!
# Pillar 1B Direct V2 Step 2B — Sublemma 3a & Unconditional Step 2 Closure
(`OAI_SwarmP1BDirect_Step2_Sub3aClose_01_4D`)

Proves the sole remaining 2nd-level sublemma for Atomic Item #4:
- `p1bStep2_sub3a_rodriguesBoundaryTwist_uncond : P1BDirectV2Step2B_Sub3a_RodriguesBoundaryTwist`

and immediately closes ALL downstream unconditional Step 2B / Step 2 theorems via the compiled
pre-wiring in `OAI_SwarmP1BDirect_Step2_Sub3aAux_02_WindingAndStep2Prep4D`:
- `p1bStep2_2B_capsFromRimWithGauge_uncond : P1BDirectV2Step2Sub2_CapsFromRimWithGauge`
- `p1bStep2_step2Extra_uncond : P1BDirectV2Step2ExtraHyp ... P1BDirectV2RouteAExtra2`
- `p1bStep2_step2_uncond : P1BDirectV2Step2`

Zero `sorry`, zero `admit`, zero custom axioms, zero unsafe/partial, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric Real
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

section Sub3aClosure

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

private lemma sub3a_rodCoords_v0_bounds (w : ℤ) (s_a s_b ρ : ℝ) (u : Euc2) :
    let c := p1bStep2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u, 0))
    |c.1| ≤ |1 - ‖u‖| ∧ ‖toComplex c.2.1 c.2.2‖ ≤ |1 - ‖u‖| := by
  intro c
  have hsq := p1bStep2_rodCoords_sqNorm w s_a s_b ρ (euc2ProdToEuc4 (u, 0))
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep2_euc2BallDiffeo_zero, norm_zero,
    zero_pow two_ne_zero, add_zero, p1bStep2_sqNorm3] at hsq
  have h1 : c.1 ^ 2 ≤ (1 - ‖u‖) ^ 2 := by nlinarith [sq_nonneg c.2.1, sq_nonneg c.2.2]
  have h2 : ‖toComplex c.2.1 c.2.2‖ ^ 2 = c.2.1 ^ 2 + c.2.2 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [toComplex]; ring
  have h3 : ‖toComplex c.2.1 c.2.2‖ ^ 2 ≤ (1 - ‖u‖) ^ 2 := by nlinarith [sq_nonneg c.1]
  constructor
  · nlinarith [sq_abs c.1, sq_abs (1 - ‖u‖), abs_nonneg c.1, abs_nonneg (1 - ‖u‖)]
  · nlinarith [norm_nonneg (toComplex c.2.1 c.2.2), sq_abs (1 - ‖u‖), abs_nonneg (1 - ‖u‖)]

set_option maxHeartbeats 1200000 in
/-- Unconditional closure of `P1BDirectV2Step2B_Sub3a_RodriguesBoundaryTwist`. -/
theorem p1bStep2_sub3a_rodriguesBoundaryTwist_uncond :
    P1BDirectV2Step2B_Sub3a_RodriguesBoundaryTwist := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 R6 k t BC
  let E := (R6 k).extra
  let sp := p1bStep2_terminalStage6Site E t
  let st := E.stage6 sp.1
  let Φ₀ : Euc4 → M :=
    E.T6.Φ ∘ st.surface.chart ∘ st.surface.sites.outletChart sp.2.1 .second 1 ∘
      complexTwoToEuc4CLE_A8.symm
  -- 1. Align normal orientation, extract integer winding `w : ℤ`, and blend collar to `circlePow w`:
  obtain ⟨w, a₁, a₄, R₃, ε_bl, G_bl, b', D', _ha₁0, _ha₁₄, ha₄1, h1R₃, hεbl,
    _hD'_core, _hD'_fr, _hD'_gen, _hD'_bal,
    hGbl_cd, hGbl_core, _hGbl_in, hGbl_out, hGbl_bij, hGbl_Ω⟩ :=
    p1bStep2_bc_orient_and_blend_to_rotW BC
  refine ⟨w, fun m hm TW => ?_⟩
  let t' := p1bStep2_castTerminal TW.tower_eq.symm t
  let Ψ : Euc4 → M :=
    TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary t').chart ∘ complexTwoToEuc4CLE_A8.symm
  -- 2. Local open diffeomorphism around twisted outlet + Stage-6 hierarchy + open tubular chart `O`:
  obtain ⟨U_col, V_col, Φ_inv, d_c, R_c, ε_c, hUcol_o, hVcol_o, hdc0, hdc1, h1Rc, hεc0,
    hAnn_U, hΦcol_cd, hΦcol_bij, hΦcol_maps, hΦinv_cd, hΦ_left, hΦ_right⟩ :=
    p1bStep2_twisted_outlet_localDiffeo TW t'
  obtain ⟨r₁, h₁, i₁, hT_att, hst_h1, _hst_int_h1, hImg_W, hDual_st, hColL_st, hSt1_st⟩ :=
    sub3a_stage6_in_higher (R6 k) t
  obtain ⟨O, hO_open, hZ_O, hO_diffeo, hO_W⟩ :=
    p1bStep2_framedSurface_openTubular st.surface E.T6.openW hImg_W
  have hst_sub_tower : st.support ⊆ E.T6.tower.support := by
    rw [hT_att]; exact hst_h1.trans (Tower.child_subset h₁ i₁)
  -- 3. Identify every point `x_θ` on the `.second` generating circle with `BC.C.disc.core`:
  let x_θ (θ : unitCircle) : complexTwoSpace :=
    st.surface.parametrization (st.surface.sites.torusInclusion sp.2.1 (1, θ))
  have hx_out (θ : unitCircle) : x_θ θ ∈ (st.surface.outgoingBoundary (sp.2, .second)).support := by
    rw [FramedCircle.image_eq_range_circle]
    refine ⟨θ, ?_⟩
    rw [FramedSurface.circle_outgoingBoundary]; rfl
  have hx_int (θ : unitCircle) : x_θ θ ∈ st.interiorSupport :=
    st.surface_interior_subset (st.surface.outgoingBoundary_subset_interior (sp.2, .second) (hx_out θ))
  have hx_sup (θ : unitCircle) : x_θ θ ∈ st.support := st.nostrict (hx_int θ)
  have hx_core (θ : unitCircle) :
      E.T6.Φ (x_θ θ) = BC.C.disc.core ⟨complexToEuc2CLE_A8 θ.val,
        mem_closedBall_zero_iff.mpr (by rw [complexToEuc2CLE_A8_norm, unitSphere.unit])⟩ := by
    let u : Euc2 := complexToEuc2CLE_A8 θ.val
    have hun : ‖u‖ = 1 := by rw [complexToEuc2CLE_A8_norm, unitSphere.unit]
    rw [← discCoreMap4D_eq_core]
    change E.T6.Φ (x_θ θ) = BC.C.disc.extMap (euc2ProdToEuc4 (u, 0))
    rw [BC.collar_match u (by rw [hun]; exact BC.hd_lt1) (by rw [hun]; exact BC.hR_gt1)]
    change E.T6.Φ (x_θ θ) =
      E.T6.Φ ((E.T6.tower.terminalBoundary t).chart (complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (u, 0))))
    rw [p1bStep2_terminalBoundary_eq_stage6_outgoing E t]
    have harg : complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (u, 0)) = circleInPlane θ := by
      apply Prod.ext
      · change complexToEuc2CLE_A8.symm (complexToEuc2CLE_A8 θ.val) = θ.val
        exact complexToEuc2CLE_A8.symm_apply_apply θ.val
      · simp [complexTwoToEuc4CLE_A8, circleInPlane]
    rw [harg]
    have hc := FramedSurface.circle_outgoingBoundary st.surface (sp.2, .second) θ
    exact congrArg E.T6.Φ hc.symm
  -- 4. First tubular delta `δ_O` around full `unitCircle`: lands in `O`, `BC.Ω_star`, off `dual`, `collar ∪ L`, `r₁`:
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
  have : CompactSpace unitCircle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)
  let K_dual : Set M := range (D.Q.dual k).framing
  have hKdual_cl : IsClosed K_dual := (isCompact_range (D.Q.dual k).framing.continuous).isClosed
  let K_colL : Set M := range E.T6.collar.collarMap ∪ E.T6.Φ '' E.T6.L
  have hKcolL_cl : IsClosed K_colL :=
    ((isCompact_range E.T6.collar.isEmbedding.continuous).union
      (E.T6.compactL.image_of_continuousOn
        (E.T6.smooth.continuousOn.mono (subset_union_right.trans E.T6.base_sub)))).isClosed
  let K_st1 : Set M := E.T6.Φ '' r₁.surface.image
  have hr1_sub_W : r₁.surface.image ⊆ E.T6.W := fun y hy => by
    apply E.T6.base_sub; left; rw [hT_att]; exact Tower.stage h₁ (r₁.body hy)
  have hKst1_cl : IsClosed K_st1 :=
    (r₁.surface.isCompact_image.image_of_continuousOn
      (E.T6.smooth.continuousOn.mono hr1_sub_W)).isClosed
  let V_O : Set M := BC.Ω_star ∩ K_dualᶜ ∩ K_colLᶜ ∩ K_st1ᶜ
  have hVO_open : IsOpen V_O :=
    ((BC.Ω_open.inter hKdual_cl.isOpen_compl).inter hKcolL_cl.isOpen_compl).inter hKst1_cl.isOpen_compl
  obtain ⟨δ_O, hδO0, hδOq, hδO⟩ := sub3a_tubular_ambient_delta st.surface E.T6.openW E.T6.smooth
    hO_open hO_diffeo hO_W hZ_O sp.2.2 isCompact_univ hVO_open fun θ _ => by
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rw [hx_core θ]
        exact BC.framing_sub_Ω ⟨(⟨complexToEuc2CLE_A8 θ.val, _⟩, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
      · exact fun hmem => disjoint_left.mp hDual_st hmem ⟨x_θ θ, hx_sup θ, rfl⟩
      · exact fun hmem => disjoint_left.mp hColL_st hmem ⟨x_θ θ, hx_sup θ, rfl⟩
      · exact fun hmem => disjoint_left.mp hSt1_st ⟨x_θ θ, hx_int θ, rfl⟩ hmem
  -- 5. Choose `r_mid < 1` beyond `a₄`, `4/5`, `r_dp`, `BC.d`, and `1 - δ_O / 2`:
  obtain ⟨r_dp, hrdp0, hrdp1, hDP_lt⟩ := sub3a_exists_max_dp_radius P.orient BC.C BC.generic
  let s_max : ℝ := 1 / 5
  let r_base : ℝ := max (max a₄ (max (4 / 5 : ℝ) r_dp)) (max BC.d (1 - δ_O / 2))
  have hrbase_lt1 : r_base < 1 :=
    max_lt (max_lt ha₄1 (max_lt (by norm_num) hrdp1)) (max_lt BC.hd_lt1 (by linarith))
  let r_mid : ℝ := (r_base + 1) / 2
  have hrmid_gt_base : r_base < r_mid := by dsimp [r_mid]; linarith
  have hrmid_lt1 : r_mid < 1 := by dsimp [r_mid]; linarith
  have ha₄_lt_rmid : a₄ < r_mid :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hrmid_gt_base
  have hsmax_lt_rmid : 1 - s_max < r_mid := by
    have h1 : (4 / 5 : ℝ) ≤ r_base := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
    dsimp [s_max]; linarith
  have hrdp_lt_rmid : r_dp < r_mid :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans_lt hrmid_gt_base
  have hrmid_gt_δO : 1 - δ_O / 2 < r_mid :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hrmid_gt_base
  have hrmid_pos : 0 < r_mid := hrdp0.trans hrdp_lt_rmid
  -- 6. Second tubular delta `δ_in` avoiding compact inner core `K_in`:
  let K_in : Set M := discCoreMap4D BC.C.disc '' Metric.closedBall (0 : Euc2) r_mid
  have hKin_cl : IsClosed K_in :=
    ((isCompact_closedBall (0 : Euc2) r_mid).image
      (BC.C.disc.contMDiff_extMap.continuous.comp
        (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const)))).isClosed
  obtain ⟨δ_in, hδin0, _hδinq, hδin⟩ := sub3a_tubular_ambient_delta st.surface E.T6.openW E.T6.smooth
    hO_open hO_diffeo hO_W hZ_O sp.2.2 isCompact_univ hKin_cl.isOpen_compl fun θ _ => by
      rintro ⟨y, hy, hEq⟩
      have hy1 : ‖y‖ < 1 := (mem_closedBall_zero_iff.mp hy).trans_lt hrmid_lt1
      rw [hx_core θ] at hEq
      let p_in : StandardHandle := (⟨y, mem_closedBall_zero_iff.mpr hy1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      let u_b : Euc2 := complexToEuc2CLE_A8 θ.val
      have hub_sph : u_b ∈ Metric.sphere (0 : Euc2) 1 := by
        rw [mem_sphere_zero_iff_norm, complexToEuc2CLE_A8_norm, unitSphere.unit]
      let p_bdy : attachingRegion :=
        ⟨(⟨u_b, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp hub_sph).le⟩,
          ⟨0, mem_closedBall_self zero_le_one⟩), hub_sph⟩
      have h1 : BC.C.disc.framing p_in = BC.b.map p_bdy := by
        rw [← BC.C.disc.agrees_boundary p_bdy]
        change BC.C.disc.core p_in.1 = BC.C.disc.core p_bdy.1.1
        rw [← discCoreMap4D_eq_core]; exact hEq
      exact disjoint_left.mp BC.C.open_disj_bdy ⟨p_in, mem_ball_zero_iff.mpr hy1, rfl⟩ ⟨p_bdy, h1.symm⟩
  -- 7. Third tubular delta `δ_arc` on compact arc `A_arc` avoiding `restSupport` and other outlets:
  let A_arc : Set unitCircle := circleParam '' Icc (3 / 16 : ℝ) (5 / 16)
  have hAarc_cpt : IsCompact A_arc :=
    isCompact_Icc.image (continuous_iff_continuousAt.mpr fun s => (smoothAt_circleParam s).continuousAt)
  have hAdm_ext : (E.B_tower.extend fun s' => Tower.attach (E.stage6 s')
      (fun o => Tower.terminal ((E.stage6 s').outletCircle o))).Admissible :=
    E.tower_eq ▸ E.T6.admissible
  let K_rest : Set M := E.T6.Φ '' p1bStep2_extend_restSupport E.B_tower E.stage6 sp.1
  have hKrest_cl : IsClosed K_rest :=
    ((p1bStep2_extend_restSupport_isCompact E.B_tower E.stage6 sp.1).image_of_continuousOn
      (E.T6.smooth.continuousOn.mono
        ((sub3a_extend_restSupport_sub_tower E sp.1).trans (subset_union_left.trans E.T6.base_sub)))).isClosed
  let K_otherOut : Set M := ⋃ i ∈ {i : st.Outlet | i.1.1 ≠ sp.2}, E.T6.Φ '' (st.outletCircle i).support
  have hKother_cl : IsClosed K_otherOut :=
    ((Set.toFinite {i : st.Outlet | i.1.1 ≠ sp.2}).isCompact_biUnion fun i _ =>
      (st.outletCircle i).isCompact_image.image_of_continuousOn
        (E.T6.smooth.continuousOn.mono
          ((st.direct i.1).trans (st.nostrict.trans (hst_sub_tower.trans (subset_union_left.trans E.T6.base_sub)))))).isClosed
  obtain ⟨δ_arc, hδarc0, _hδarcq, hδarc⟩ := sub3a_tubular_ambient_delta st.surface E.T6.openW E.T6.smooth
    hO_open hO_diffeo hO_W hZ_O sp.2.2 hAarc_cpt
    (hKrest_cl.isOpen_compl.inter hKother_cl.isOpen_compl) fun θ hθ => by
      rcases hθ with ⟨τ, hτ, rfl⟩
      have hne1 : circleParam τ ≠ 1 := by
        intro h1
        have h1' : circleParam τ = circleParam 0 := h1.trans circleParam_zero.symm
        have hclose : |τ - 0| < 1 := abs_lt.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        have := (circleParam_eq_of_close hclose).mp h1'
        linarith [hτ.1]
      have hxW : x_θ (circleParam τ) ∈ E.T6.W :=
        E.T6.base_sub (Or.inl (hst_sub_tower (hx_sup _)))
      constructor
      · rintro ⟨z, hz, hEq⟩
        have hzW : z ∈ E.T6.W := E.T6.base_sub (Or.inl (sub3a_extend_restSupport_sub_tower E sp.1 hz))
        have hzx : z = x_θ (circleParam τ) := E.T6.injective hzW hxW hEq
        exact p1bStep2_extend_restSupport_not_mem_second_circle E.B_tower E.stage6 hAdm_ext sp.1 sp.2
          (circleParam τ) hne1 (hzx ▸ hz)
      · intro hmem
        obtain ⟨i, hi_ne, z, hz, hEq⟩ := mem_iUnion₂.mp hmem
        have hzW : z ∈ E.T6.W :=
          E.T6.base_sub (Or.inl (hst_sub_tower (st.nostrict (st.direct i.1 hz))))
        have hzx : z = x_θ (circleParam τ) := E.T6.injective hzW hxW hEq
        rw [hzx] at hz
        rw [TowerStage.outletCircle, FramedCircle.image_eq_range_circle] at hz
        rcases hz with ⟨v, hv⟩
        rw [FramedSurface.circle_outgoingBoundary] at hv
        have hs1 : st.surface.sites.generatingCircle i.1.1.1 i.1.2 v ∈ st.surface.sites.surface :=
          (st.surface.sites.axisCircles_subset_interior (st.surface.sites.generatingCircle_axisCircles i.1.1.2 i.1.2 v)).1
        have hs2 : st.surface.sites.torusInclusion sp.2.1 (1, circleParam τ) ∈ st.surface.sites.surface :=
          (st.surface.sites.axisCircles_subset_interior (st.surface.sites.generatingCircle_axisCircles sp.2.2 .second _)).1
        have heq_amb := st.surface.embeddingOn_parametrization.injOn hs1 hs2 hv
        have heq_site := (st.surface.sites.torusInclusion_eq i.1.1.2 sp.2.2
          (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes i.1.2 v)))
          (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .second _)))
          heq_amb).1
        exact hi_ne (Subtype.ext heq_site)
  -- 8. Choose concrete splice parameters `(δ, s_b, s_a, R_1, R_2, ρ)`:
  let δ : ℝ := min δ_O (min δ_in δ_arc)
  have hδ0 : 0 < δ := lt_min hδO0 (lt_min hδin0 hδarc0)
  have hδ_le_O : δ ≤ δ_O := min_le_left _ _
  have hδ_le_in : δ ≤ δ_in := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_arc : δ ≤ δ_arc := (min_le_right _ _).trans (min_le_right _ _)
  let s_b : ℝ := min ((1 - r_mid) / 3) (min (δ / 8) (1 / 16))
  have hsb0 : 0 < s_b := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hsb_rmid : 2 * s_b < 1 - r_mid := by linarith [min_le_left ((1 - r_mid) / 3) (min (δ / 8) (1 / 16))]
  have hsb_δ : 2 * s_b ≤ δ / 4 := by
    have := (min_le_right ((1 - r_mid) / 3) (min (δ / 8) (1 / 16))).trans (min_le_left _ _); linarith
  have hsb_16 : s_b ≤ 1 / 16 := (min_le_right _ _).trans (min_le_right _ _)
  let s_a : ℝ := s_b / 2
  have hsa0 : 0 < s_a := half_pos hsb0
  have hsab : s_a < s_b := half_lt_self hsb0
  have hsa_le_smax : s_a ≤ s_max := by dsimp [s_a, s_max]; linarith
  let e_R : ℝ := min (s_a / 8) (min ((R₃ - 1) / 4) (min ((R_c - 1) / 4) (δ / 16)))
  have heR0 : 0 < e_R := lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  have heR_sa : 2 * e_R < s_a / 2 := by linarith [min_le_left (s_a / 8) (min ((R₃ - 1) / 4) (min ((R_c - 1) / 4) (δ / 16)))]
  have heR_δ : 3 * e_R ≤ δ / 4 := by
    have := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _); linarith
  let R_1 : ℝ := 1 + e_R
  let R_2 : ℝ := 1 + 2 * e_R
  have h1R1 : 1 < R_1 := by dsimp [R_1]; linarith
  have hR12 : R_1 < R_2 := by dsimp [R_1, R_2]; linarith
  have hR2_R3 : R_2 < R₃ := by
    have := (min_le_right _ _).trans (min_le_left _ _); dsimp [R_2]; linarith
  let ρ : ℝ := min (ε_bl / 2) (δ / 4)
  have hρ0 : 0 < ρ := lt_min (half_pos hεbl) (by linarith)
  have hρ_ebl : ρ < ε_bl := (min_le_left _ _).trans_lt (half_lt_self hεbl)
  have hρ_δ : ρ ≤ δ / 4 := min_le_right _ _
  -- Core & bundle membership in `O` on `{r_mid < ‖u‖ ≤ 1}` (v=0) and `{1 - 2*s_b < ‖u‖ < R_2 + e_R}` (all v):
  have hRod_in_O_core : ∀ y : Euc2, r_mid < ‖y‖ → ‖y‖ ≤ 1 →
      p1bStep2_rodBundleMap st.surface.sites sp.2.1 w s_a s_b ρ (euc2ProdToEuc4 (y, 0)) ∈ O ∧
      p1bStep2_rodSurfaceMap st.surface E.T6.Φ sp.2.1 w s_a s_b ρ (euc2ProdToEuc4 (y, 0)) ∈ V_O := by
    intro y h1 h2
    have hbd := sub3a_rodCoords_v0_bounds w s_a s_b ρ y
    have habs : |1 - ‖y‖| < δ_O := by rw [abs_of_nonneg (by linarith)]; linarith
    exact hδO _ (hbd.1.trans_lt habs) _ (mem_univ _) _ (hbd.2.trans_lt habs)
  have hRod_in_O_ann : ∀ z : Euc4, 1 - 2 * s_b < ‖(euc4ToEuc2Prod z).1‖ →
      ‖(euc4ToEuc2Prod z).1‖ < R_2 + e_R →
      p1bStep2_rodBundleMap st.surface.sites sp.2.1 w s_a s_b ρ z ∈ O := by
    intro z h1 h2
    have hbd := p1bStep2_rodCoords_bounds w s_a s_b hρ0 z
    have habs : |1 - ‖(euc4ToEuc2Prod z).1‖| + ρ < δ_O := by
      have : |1 - ‖(euc4ToEuc2Prod z).1‖| < δ / 4 := abs_lt.mpr ⟨by dsimp [R_2] at h2; linarith, by linarith⟩
      linarith
    exact (hδO _ (hbd.1.trans habs) _ (mem_univ _) _ (hbd.2.trans habs)).1
  -- Smoothness and regularity of `rodSurfaceMap` on `{1 - 2 * s_b < ‖u‖ < R_2 + e_R}`:
  have hSmall_ann : max |1 - (1 - 2 * s_b)| |1 - (R_2 + e_R)| + ρ ≤ 1 / 4 := by
    have h1 : |1 - (1 - 2 * s_b)| = 2 * s_b := by rw [show 1 - (1 - 2 * s_b) = 2 * s_b by ring, abs_of_pos (by linarith)]
    have h2 : |1 - (R_2 + e_R)| = 3 * e_R := by
      rw [show 1 - (R_2 + e_R) = -(3 * e_R) by dsimp [R_2]; ring, abs_neg, abs_of_pos (by linarith)]
    rw [h1, h2]
    have hmax : max (2 * s_b) (3 * e_R) ≤ δ / 4 := max_le hsb_δ heR_δ
    linarith
  obtain ⟨hRod_cd, hRod_bij⟩ := p1bStep2_rodSurfaceMap_smooth_and_reg st.surface E.T6.openW E.T6.smooth
    E.T6.regular hO_open hO_diffeo hO_W sp.2.2 w hρ0 (by linarith : 0 < 1 - 2 * s_b)
    (by dsimp [R_2]; linarith) hSmall_ann hRod_in_O_ann
  -- 9. Define global smooth `G_glob : Euc4 → M`:
  let G_glob : Euc4 → M := fun z =>
    if ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - s_b then
      G_bl (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, p1bStep2_euc2BallDiffeo 0 ρ (euc4ToEuc2Prod z).2))
    else
      p1bStep2_rodSurfaceMap st.surface E.T6.Φ sp.2.1 w s_a s_b ρ
        (euc2ProdToEuc4 (p1bStep2_clampRad R_1 R_2 (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
  have hGlob_eq_rod : ∀ z : Euc4, 1 - 2 * s_b < ‖(euc4ToEuc2Prod z).1‖ →
      G_glob z = p1bStep2_rodSurfaceMap st.surface E.T6.Φ sp.2.1 w s_a s_b ρ
        (euc2ProdToEuc4 (p1bStep2_clampRad R_1 R_2 (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) := by
    intro z hz
    dsimp only [G_glob]
    split_ifs with hle
    · set u := (euc4ToEuc2Prod z).1
      set v := (euc4ToEuc2Prod z).2
      have hu_ne : u ≠ 0 := norm_pos_iff.mp (by linarith)
      have hcl : p1bStep2_clampRad R_1 R_2 u = u := p1bStep2_clampRad_eq_id hR12 hu_ne (by linarith)
      rw [hcl]
      have hvb_lt : ‖p1bStep2_euc2BallDiffeo 0 ρ v‖ < ε_bl :=
        (by simpa [Metric.mem_ball, dist_zero_right] using p1bStep2_euc2BallDiffeo_mem_ball 0 hρ0 v :
          ‖p1bStep2_euc2BallDiffeo 0 ρ v‖ < ρ).trans hρ_ebl
      rw [hGbl_out u (p1bStep2_euc2BallDiffeo 0 ρ v) (by linarith) (by linarith) hvb_lt]
      rw [p1bStep2_rodSurfaceMap, p1bStep2_rodBundleMap_eq_untwisted_of_le st.surface.sites sp.2.1 w hsab
        (euc2ProdToEuc4 (u, v)) (by simpa using hle)]
      simp only [Φ₀, Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
      have harg : complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (u,
          l4Disk_complexMulCLM (OAIBridge.circlePow w (radialDirection (complexToEuc2CLE_A8.symm u))).val
            (p1bStep2_euc2BallDiffeo 0 ρ v))) =
          (complexToEuc2CLE_A8.symm u, complexToEuc2CLE_A8.symm
            (l4Disk_complexMulCLM (OAIBridge.circlePow w (radialDirection (complexToEuc2CLE_A8.symm u))).val
              (p1bStep2_euc2BallDiffeo 0 ρ v))) := by
        apply Prod.ext <;> simp [complexTwoToEuc4CLE_A8]
      rw [harg]
    · rfl
  have hGlob_eq_rod_exact : ∀ z : Euc4, 1 - 2 * s_b < ‖(euc4ToEuc2Prod z).1‖ →
      ‖(euc4ToEuc2Prod z).1‖ ≤ R_1 →
      G_glob z = p1bStep2_rodSurfaceMap st.surface E.T6.Φ sp.2.1 w s_a s_b ρ z := by
    intro z h1 h2
    rw [hGlob_eq_rod z h1, p1bStep2_clampRad_eq_id hR12 (norm_pos_iff.mp (by linarith)) h2,
      euc2ProdToEuc4_euc4ToEuc2Prod]
  have hGlob_core_le : ∀ u : Euc2, ‖u‖ ≤ 1 - s_b →
      G_glob (euc2ProdToEuc4 (u, 0)) = discCoreMap4D BC.C.disc u := by
    intro u hu
    simp only [G_glob, euc4ToEuc2Prod_euc2ProdToEuc4, hu, ↓reduceIte, p1bStep2_euc2BallDiffeo_zero]
    exact hGbl_core u (by linarith)
  have hGlob_core_gt : ∀ u : Euc2, r_mid < ‖u‖ → ‖u‖ ≤ R_1 →
      G_glob (euc2ProdToEuc4 (u, 0)) =
        p1bStep2_rodSurfaceMap st.surface E.T6.Φ sp.2.1 w s_a s_b ρ (euc2ProdToEuc4 (u, 0)) := by
    intro u h1 h2
    by_cases hle : ‖u‖ ≤ 1 - s_b
    · rw [hGlob_core_le u hle, ← hGbl_core u (by linarith),
        hGbl_out u 0 (by linarith) (by linarith) (by simpa using hεbl), map_zero]
      rw [p1bStep2_rodSurfaceMap, p1bStep2_rodBundleMap_eq_untwisted_of_le st.surface.sites sp.2.1 w hsab
        (euc2ProdToEuc4 (u, 0)) (by simpa using hle)]
      simp only [Φ₀, Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep2_euc2BallDiffeo_zero, map_zero]
      have harg : complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (u, 0)) = (complexToEuc2CLE_A8.symm u, 0) := by
        apply Prod.ext <;> simp [complexTwoToEuc4CLE_A8]
      rw [harg]
    · exact hGlob_eq_rod_exact (euc2ProdToEuc4 (u, 0)) (by simpa using (by linarith : 1 - 2 * s_b < ‖u‖)) (by simpa using h2)
  -- Global `C^∞` smoothness of `G_glob`:
  let S_ball : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, p1bStep2_euc2BallDiffeo 0 ρ (euc4ToEuc2Prod z).2)
  have hSball_cd : ContDiff ℝ ∞ S_ball :=
    contDiff_euc2ProdToEuc4.comp ((contDiff_fst.comp contDiff_euc4ToEuc2Prod).prodMk
      ((p1bStep2_euc2BallDiffeo_contDiff 0 ρ).comp (contDiff_snd.comp contDiff_euc4ToEuc2Prod)))
  have hGlob_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_glob := by
    intro z
    by_cases hz : ‖(euc4ToEuc2Prod z).1‖ < 1 - s_b
    · have hU_o : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < 1 - s_b} :=
        isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const
      have hev : G_glob =ᶠ[𝓝 z] G_bl ∘ S_ball :=
        Filter.eventually_of_mem (hU_o.mem_nhds hz) fun q hq => by
          simp only [G_glob, S_ball, Function.comp_apply, hq.le, ↓reduceIte]
      have hDom_o : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < R₃ ∧ ‖(euc4ToEuc2Prod q).2‖ < ε_bl} :=
        (isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).inter
          (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const)
      have hSz : S_ball z ∈ {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < R₃ ∧ ‖(euc4ToEuc2Prod q).2‖ < ε_bl} := by
        refine ⟨by simpa [S_ball] using (by linarith : ‖(euc4ToEuc2Prod z).1‖ < R₃), ?_⟩
        simpa [S_ball] using ((by simpa [Metric.mem_ball, dist_zero_right] using
          p1bStep2_euc2BallDiffeo_mem_ball 0 hρ0 (euc4ToEuc2Prod z).2 :
          ‖p1bStep2_euc2BallDiffeo 0 ρ (euc4ToEuc2Prod z).2‖ < ρ).trans hρ_ebl)
      exact ((hGbl_cd.contMDiffAt (hDom_o.mem_nhds hSz)).comp z hSball_cd.contMDiff.contMDiffAt).congr_of_eventuallyEq hev
    · push Not at hz
      have hz_gt : 1 - 2 * s_b < ‖(euc4ToEuc2Prod z).1‖ := by linarith
      let U_out : Set Euc4 := {q : Euc4 | 1 - 2 * s_b < ‖(euc4ToEuc2Prod q).1‖}
      have hUo : IsOpen U_out :=
        isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm
      let C_map : Euc4 → Euc4 := fun q =>
        euc2ProdToEuc4 (p1bStep2_clampRad R_1 R_2 (euc4ToEuc2Prod q).1, (euc4ToEuc2Prod q).2)
      have hev : G_glob =ᶠ[𝓝 z] (p1bStep2_rodSurfaceMap st.surface E.T6.Φ sp.2.1 w s_a s_b ρ) ∘ C_map :=
        Filter.eventually_of_mem (hUo.mem_nhds hz_gt) fun q hq => hGlob_eq_rod q hq
      have hC_cd : ContDiffAt ℝ ∞ C_map z :=
        contDiff_euc2ProdToEuc4.contDiffAt.comp z
          (((p1bStep2_clampRad_contDiffOn.contDiffAt
            (isOpen_ne.mem_nhds (norm_pos_iff.mp (by linarith)))).comp z
              (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffAt).prodMk
            (contDiff_snd.comp contDiff_euc4ToEuc2Prod).contDiffAt)
      have hCz_ann : C_map z ∈ {q : Euc4 | 1 - 2 * s_b < ‖(euc4ToEuc2Prod q).1‖ ∧
          ‖(euc4ToEuc2Prod q).1‖ < R_2 + e_R} := by
        have hbd := p1bStep2_clampRad_norm_bounds (by linarith : 0 < R_1) hR12 (norm_pos_iff.mp (by linarith))
        refine ⟨?_, ?_⟩
        · have : 1 - 2 * s_b < min ‖(euc4ToEuc2Prod z).1‖ R_1 := lt_min hz_gt (by linarith)
          simpa [C_map] using this.trans_le hbd.1
        · simpa [C_map] using hbd.2.trans_lt (by linarith)
      have hAnn_o : IsOpen {q : Euc4 | 1 - 2 * s_b < ‖(euc4ToEuc2Prod q).1‖ ∧
          ‖(euc4ToEuc2Prod q).1‖ < R_2 + e_R} :=
        (isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm).inter
          (isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const)
      exact ((hRod_cd.contMDiffAt (hAnn_o.mem_nhds hCz_ann)).comp z hC_cd.contMDiffAt).congr_of_eventuallyEq hev
  -- Regularity `Bijective (fderiv ... G_glob (u, 0))` for all `‖u‖ < R_1`:
  have hGlob_bij : ∀ u : Euc2, ‖u‖ < R_1 →
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (G_glob (euc2ProdToEuc4 (u, 0))) ∘ G_glob) (euc2ProdToEuc4 (u, 0))) := by
    intro u hu
    by_cases hle : ‖u‖ < 1 - s_b
    · have hU_o : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < 1 - s_b} :=
        isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const
      have hev : G_glob =ᶠ[𝓝 (euc2ProdToEuc4 (u, 0))] G_bl ∘ S_ball :=
        Filter.eventually_of_mem (hU_o.mem_nhds (by simpa using hle)) fun q hq => by
          simp only [G_glob, S_ball, Function.comp_apply, hq.le, ↓reduceIte]
      have hS0 : S_ball (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
        simp [S_ball, p1bStep2_euc2BallDiffeo_zero]
      have hEq_pt : G_glob (euc2ProdToEuc4 (u, 0)) = G_bl (euc2ProdToEuc4 (u, 0)) := by
        rw [hev.self_of_nhds, Function.comp_apply, hS0]
      rw [hEq_pt]
      have hDom_o : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < R₃ ∧ ‖(euc4ToEuc2Prod q).2‖ < ε_bl} :=
        (isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).inter
          (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const)
      have hd1 : DifferentiableAt ℝ (chartAt Euc4 (G_bl (euc2ProdToEuc4 (u, 0))) ∘ G_bl) (euc2ProdToEuc4 (u, 0)) :=
        (contMDiffAt_iff_contDiffAt.mp
          ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
            (hGbl_cd.contMDiffAt (hDom_o.mem_nhds ⟨by simpa using (by linarith : ‖u‖ < R₃),
              by simpa using hεbl⟩)))).differentiableAt (by simp)
      have hS_fderiv : fderiv ℝ S_ball (euc2ProdToEuc4 (u, 0)) =
          euc2ProdToEuc4CLE_A8.toContinuousLinearMap.comp
            (((ContinuousLinearMap.id ℝ Euc2).prodMap (ρ • ContinuousLinearMap.id ℝ Euc2)).comp
              euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap) := by
        have h1 : HasFDerivAt (fun q : Euc4 => (euc4ToEuc2Prod q).1)
            ((ContinuousLinearMap.fst ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap)
            (euc2ProdToEuc4 (u, 0)) :=
          ((ContinuousLinearMap.fst ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap).hasFDerivAt
        have hb0 : HasFDerivAt (p1bStep2_euc2BallDiffeo 0 ρ) (ρ • ContinuousLinearMap.id ℝ Euc2) 0 := by
          rw [← p1bStep2_euc2BallDiffeo_fderiv_zero ρ]
          exact ((p1bStep2_euc2BallDiffeo_contDiff 0 ρ).differentiable (by simp) 0).hasFDerivAt
        have h2 : HasFDerivAt (fun q : Euc4 => p1bStep2_euc2BallDiffeo 0 ρ (euc4ToEuc2Prod q).2)
            ((ρ • ContinuousLinearMap.id ℝ Euc2).comp
              ((ContinuousLinearMap.snd ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap))
            (euc2ProdToEuc4 (u, 0)) := by
          have hsnd := ((ContinuousLinearMap.snd ℝ Euc2 Euc2).comp
            euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap).hasFDerivAt (x := euc2ProdToEuc4 (u, 0))
          exact (show HasFDerivAt (p1bStep2_euc2BallDiffeo 0 ρ) _ (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).2 by
            simpa using hb0).comp _ hsnd
        have h3 := euc2ProdToEuc4CLE_A8.hasFDerivAt.comp (euc2ProdToEuc4 (u, 0)) (h1.prodMk h2)
        rw [h3.fderiv]; ext z; simp [ContinuousLinearMap.prodMap]
      have hS_bij : Function.Bijective (fderiv ℝ S_ball (euc2ProdToEuc4 (u, 0))) := by
        rw [hS_fderiv]
        refine euc2ProdToEuc4CLE_A8.bijective.comp
          ((Function.Bijective.prodMap Function.bijective_id ?_).comp euc2ProdToEuc4CLE_A8.symm.bijective)
        exact ⟨fun _ _ h => smul_right_injective Euc2 hρ0.ne' h,
          fun v => ⟨ρ⁻¹ • v, by simp [smul_smul, mul_inv_cancel₀ hρ0.ne']⟩⟩
      have hcomp := ((hS0.symm ▸ hd1.hasFDerivAt).comp (euc2ProdToEuc4 (u, 0))
        (hSball_cd.differentiable (by simp) _).hasFDerivAt).congr_of_eventuallyEq (hev.fun_comp _)
      rw [hS0] at hcomp
      rw [hcomp.fderiv]
      exact (hGbl_bij u (by linarith)).comp hS_bij
    · push Not at hle
      have hU_o : IsOpen {q : Euc4 | 1 - 2 * s_b < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R_1} :=
        (isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm).inter
          (isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const)
      have hev : G_glob =ᶠ[𝓝 (euc2ProdToEuc4 (u, 0))] p1bStep2_rodSurfaceMap st.surface E.T6.Φ sp.2.1 w s_a s_b ρ :=
        Filter.eventually_of_mem (hU_o.mem_nhds ⟨by simpa using (by linarith : 1 - 2 * s_b < ‖u‖), by simpa using hu⟩)
          fun q hq => hGlob_eq_rod_exact q hq.1 hq.2.le
      rw [hev.self_of_nhds, (hev.fun_comp _).fderiv_eq]
      exact hRod_bij u (by linarith) (by dsimp [R_1, R_2]; linarith)
  -- Core injectivity of `rodSurfaceMap` on `{r_mid < ‖u‖ ≤ 1}`:
  have hRod_core_inj : InjOn
      (fun u : Euc2 => p1bStep2_rodSurfaceMap st.surface E.T6.Φ sp.2.1 w s_a s_b ρ (euc2ProdToEuc4 (u, 0)))
      {u : Euc2 | r_mid < ‖u‖ ∧ ‖u‖ ≤ 1} := by
    have hbinj := p1bStep2_rodBundleMap_core_injOn st.surface.sites sp.2.2 w hsa0 hsab hsa_le_smax (by dsimp [s_max]; norm_num)
    intro u₁ hu₁ u₂ hu₂ hEq
    have hO1 := (hRod_in_O_core u₁ hu₁.1 hu₁.2).1
    have hO2 := (hRod_in_O_core u₂ hu₂.1 hu₂.2).1
    have hch := E.T6.injective (hO_W (mem_image_of_mem _ hO1)) (hO_W (mem_image_of_mem _ hO2)) hEq
    have hbun := hO_diffeo.injOn hO1 hO2 hch
    exact hbinj ⟨hsmax_lt_rmid.trans hu₁.1, hu₁.2.trans_lt (by linarith)⟩
      ⟨hsmax_lt_rmid.trans hu₂.1, hu₂.2.trans_lt (by linarith)⟩ hbun
  -- 10. Build `SmoothCap4D` from global `G_glob` via `p1bStep2_smoothCap_of_global_extMap`:
  have hAnn_inj_glob : InjOn (fun u : Euc2 => G_glob (euc2ProdToEuc4 (u, 0)))
      {u : Euc2 | 1 - s_b ≤ ‖u‖ ∧ ‖u‖ ≤ 1} := by
    intro u₁ hu₁ u₂ hu₂ hEq
    rw [hGlob_core_gt u₁ (by linarith) (by linarith), hGlob_core_gt u₂ (by linarith) (by linarith)] at hEq
    exact hRod_core_inj ⟨by linarith, hu₁.2⟩ ⟨by linarith, hu₂.2⟩ hEq
  have hIn_disj_bdy_glob : ∀ u : Euc2, ‖u‖ ≤ 1 - s_b →
      G_glob (euc2ProdToEuc4 (u, 0)) ∉
        (fun w_u : Euc2 => G_glob (euc2ProdToEuc4 (w_u, 0))) '' Metric.sphere 0 1 := by
    rintro u hu ⟨w_u, hw_sph, hEq⟩
    have hw1 : ‖w_u‖ = 1 := mem_sphere_zero_iff_norm.mp hw_sph
    rw [hGlob_core_le u hu, hGlob_core_gt w_u (by linarith) (by linarith)] at hEq
    have hrod1 : p1bStep2_rodSurfaceMap st.surface E.T6.Φ sp.2.1 w s_a s_b ρ (euc2ProdToEuc4 (w_u, 0)) =
        E.T6.Φ (x_θ (radialDirection (complexToEuc2CLE_A8.symm w_u))) := by
      have htc0 : toComplex 0 0 = 0 := by apply Complex.ext <;> simp [toComplex]
      simp only [p1bStep2_rodSurfaceMap, p1bStep2_rodBundleMap, p1bStep2_rodCoords,
        euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep2_euc2BallDiffeo_zero, map_zero, PiLp.zero_apply,
        hw1, sub_self, zero_mul, add_zero, circleParam_zero, htc0, x_θ, FramedSurface.parametrization]
    rw [hrod1, hx_core] at hEq
    have hrad_eq : complexToEuc2CLE_A8 (radialDirection (complexToEuc2CLE_A8.symm w_u)).val = w_u := by
      have hz : ‖complexToEuc2CLE_A8.symm w_u‖ = 1 := by rw [complexToEuc2CLE_A8_symm_norm, hw1]
      have hsc := scale_radialDirection (complexToEuc2CLE_A8.symm w_u)
      rw [hz, one_smul] at hsc; rw [hsc]; exact complexToEuc2CLE_A8.apply_symm_apply w_u
    let p_in : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    let p_bdy : attachingRegion := ⟨(⟨w_u, mem_closedBall_zero_iff.mpr hw1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩), hw_sph⟩
    have h1 : BC.C.disc.framing p_in = BC.b.map p_bdy := by
      rw [← BC.C.disc.agrees_boundary p_bdy]
      change BC.C.disc.core p_in.1 = BC.C.disc.core p_bdy.1.1
      rw [← discCoreMap4D_eq_core, ← hEq]
      exact congrArg BC.C.disc.core (Subtype.ext hrad_eq)
    exact disjoint_left.mp BC.C.open_disj_bdy ⟨p_in, mem_ball_zero_iff.mpr (by linarith), rfl⟩ ⟨p_bdy, h1.symm⟩
  have hΩ_core_glob : (fun u : Euc2 => G_glob (euc2ProdToEuc4 (u, 0))) '' ClosedD2 ⊆ BC.Ω_star := by
    rintro _ ⟨u, hu, rfl⟩
    by_cases hle : ‖u‖ ≤ 1 - s_b
    · simp only [G_glob, euc4ToEuc2Prod_euc2ProdToEuc4, hle, ↓reduceIte, p1bStep2_euc2BallDiffeo_zero]
      exact hGbl_Ω u 0 (mem_closedBall_zero_iff.mp hu) (by simpa using hεbl)
    · push Not at hle
      rw [hGlob_core_gt u (by linarith) ((mem_closedBall_zero_iff.mp hu).trans h1R1.le)]
      exact (hRod_in_O_core u (by linarith) (mem_closedBall_zero_iff.mp hu)).2.1.1.1
  obtain ⟨ρ_th, b_new, C_new, hρth0, _hρth1, hCnew_ext, hCnew_Ω⟩ :=
    p1bStep2_smoothCap_of_global_extMap G_glob hGlob_cd (by linarith : 1 - s_b < 1)
      (fun u hu => hGlob_bij u ((mem_closedBall_zero_iff.mp hu).trans_lt h1R1))
      hAnn_inj_glob hIn_disj_bdy_glob BC.Ω_open BC.Ω_disj_obs hΩ_core_glob
  -- Core of `C_new` equals `G_glob (·, 0)`:
  have hCnew_core (u : Euc2) : discCoreMap4D C_new.disc u = G_glob (euc2ProdToEuc4 (u, 0)) := by
    change C_new.disc.extMap (euc2ProdToEuc4 (u, 0)) = _
    rw [hCnew_ext]; simp
  have hCnew_core_le (u : Euc2) (hu : ‖u‖ ≤ 1 - s_b) :
      discCoreMap4D C_new.disc u = discCoreMap4D BC.C.disc u :=
    (hCnew_core u).trans (hGlob_core_le u hu)
  have hCnew_core_gt (u : Euc2) (h1 : r_mid < ‖u‖) (h2 : ‖u‖ ≤ R_1) :
      discCoreMap4D C_new.disc u =
        p1bStep2_rodSurfaceMap st.surface E.T6.Φ sp.2.1 w s_a s_b ρ (euc2ProdToEuc4 (u, 0)) :=
    (hCnew_core u).trans (hGlob_core_gt u h1 h2)
  -- 11. Extract exact null-winding collar `(d_t, R_t, θ)` via `p1bStep2_rodSurfaceMap_normalBlock_and_angleLift`:
  have hCnew_rod_ann : ∀ z : Euc4, 1 - 2 * s_b < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < R_1 →
      C_new.disc.extMap z = p1bStep2_rodSurfaceMap st.surface E.T6.Φ sp.2.1 w s_a s_b ρ
        (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ_th • (euc4ToEuc2Prod z).2)) := fun z h1 h2 => by
    rw [hCnew_ext z, hGlob_eq_rod_exact _ (by simpa using h1) (by simpa using h2.le)]
  obtain ⟨d_t, R_t, θ, hdt_ge, hdt1, h1Rt, hRt_le, hCol_match, hDet_pos, hθ_cd, hθ_cs⟩ :=
    p1bStep2_rodSurfaceMap_normalBlock_and_angleLift hm TW hO_open hO_diffeo hO_W hZ_O
      hUcol_o hVcol_o hdc0 hdc1 h1Rc hεc0 hAnn_U hΦcol_bij hΦcol_maps hΦinv_cd hΦ_left hΦ_right
      hsa0 hsab hρ0 hρth0 (by linarith : 1 - 2 * s_b < 1) h1R1
      C_new.disc.extMap C_new.disc.contMDiff_extMap hCnew_rod_ann
  have hdc_le_dt : d_c ≤ d_t := (le_max_left _ _).trans hdt_ge
  have hsa_le_dt : 1 - s_a ≤ d_t := ((le_max_right _ _).trans (le_max_right _ _)).trans hdt_ge
  have hRt_le_Rc : R_t ≤ R_c := hRt_le.trans (min_le_left _ _)
  have hRt_le_R1 : R_t ≤ R_1 := hRt_le.trans (min_le_right _ _)
  have hdt_pos : 0 < d_t := hdc0.trans_le hdc_le_dt
  let r_in : ℝ := (d_t + 1) / 2
  have hdt_rin : d_t < r_in := by dsimp [r_in]; linarith
  have hrin_lt1 : r_in < 1 := by dsimp [r_in]; linarith
  -- 12. Generic cap + exact `discSelfInterSignSum = 0` via `sub3a_preserve_generic_and_signSum_of_inner_eq`:
  have hIn_disj_out : Disjoint
      (discCoreMap4D C_new.disc '' Metric.closedBall 0 r_mid)
      (discCoreMap4D C_new.disc '' {u : Euc2 | r_mid < ‖u‖ ∧ ‖u‖ ≤ 1}) := by
    rw [disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, ⟨hv1, hv2⟩, hEq⟩
    have hu_le : ‖u‖ ≤ r_mid := mem_closedBall_zero_iff.mp hu
    rw [hCnew_core_le u (by linarith)] at hEq
    by_cases hv_le : ‖v‖ ≤ 1 - s_b
    · rw [hCnew_core_le v hv_le] at hEq
      have hne : v ≠ u := fun h => by rw [h] at hv1; linarith
      obtain ⟨hv_lt, _⟩ := hDP_lt v (mem_closedBall_zero_iff.mpr hv2) u
        (mem_closedBall_zero_iff.mpr (hu_le.trans hrmid_lt1.le)) hne hEq
      linarith
    · push Not at hv_le
      rw [hCnew_core_gt v hv1 (hv2.trans h1R1.le)] at hEq
      have hbd := sub3a_rodCoords_v0_bounds w s_a s_b ρ v
      have habs : |1 - ‖v‖| < δ_in := by rw [abs_of_nonneg (by linarith)]; linarith
      have hnot := (hδin _ (hbd.1.trans_lt habs) _ (mem_univ _) _ (hbd.2.trans_lt habs)).2
      exact hnot ⟨u, hu, hEq.symm⟩
  have hOuter_inj : InjOn (discCoreMap4D C_new.disc) {u : Euc2 | r_mid < ‖u‖ ∧ ‖u‖ ≤ 1} := by
    intro u₁ hu₁ u₂ hu₂ hEq
    rw [hCnew_core_gt u₁ hu₁.1 (hu₁.2.trans h1R1.le), hCnew_core_gt u₂ hu₂.1 (hu₂.2.trans h1R1.le)] at hEq
    exact hRod_core_inj hu₁ hu₂ hEq
  obtain ⟨hGen_new, hBal_eq⟩ := sub3a_preserve_generic_and_signSum_of_inner_eq P.orient BC.C C_new
    hrmid_pos hrmid_lt1 BC.generic (fun u hu => hCnew_core_le u (by linarith))
    (fun u hu v hv hne hEq => by
      obtain ⟨h1, h2⟩ := hDP_lt u hu v hv hne hEq
      exact ⟨h1.trans hrdp_lt_rmid, h2.trans hrdp_lt_rmid⟩)
    hOuter_inj hIn_disj_out
  -- 13. Collar regularity on `{d_t < ‖u‖ < R_t}`:
  have hCol_reg_new : ∀ u : Euc2, d_t < ‖u‖ → ‖u‖ < R_t →
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (C_new.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C_new.disc.extMap)
          (euc2ProdToEuc4 (u, 0))) := by
    intro u h1 h2
    let S_th : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLE_A8.toContinuousLinearMap.comp
      (((ContinuousLinearMap.id ℝ Euc2).prodMap (ρ_th • ContinuousLinearMap.id ℝ Euc2)).comp
        euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap)
    have hS_bij : Function.Bijective S_th :=
      euc2ProdToEuc4CLE_A8.bijective.comp
        ((Function.Bijective.prodMap Function.bijective_id
          ⟨fun _ _ h => smul_right_injective Euc2 hρth0.ne' h,
           fun v => ⟨ρ_th⁻¹ • v, by simp [smul_smul, mul_inv_cancel₀ hρth0.ne']⟩⟩).comp
          euc2ProdToEuc4CLE_A8.symm.bijective)
    have hfun : C_new.disc.extMap = G_glob ∘ S_th := funext hCnew_ext
    have hS0 : S_th (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by simp [S_th]
    have hd1 : DifferentiableAt ℝ (chartAt Euc4 (G_glob (euc2ProdToEuc4 (u, 0))) ∘ G_glob) (euc2ProdToEuc4 (u, 0)) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          hGlob_cd.contMDiffAt)).differentiableAt (by simp)
    rw [hfun]
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (G_glob (S_th (euc2ProdToEuc4 (u, 0)))) ∘ G_glob) ∘ S_th)
      (euc2ProdToEuc4 (u, 0)))
    rw [hS0]
    have hcomp := (hS0.symm ▸ hd1.hasFDerivAt).comp (euc2ProdToEuc4 (u, 0)) S_th.hasFDerivAt
    rw [hS0] at hcomp
    rw [hcomp.fderiv]
    exact (hGlob_bij u (h2.trans_le hRt_le_R1)).comp hS_bij
  -- Helper: off-arc core equals `BC.C.disc.core`:
  have hOffArc_eq_BC : ∀ u : Euc2, r_mid < ‖u‖ → ‖u‖ < 1 →
      radialDirection (complexToEuc2CLE_A8.symm u) ∉ A_arc →
      discCoreMap4D C_new.disc u = discCoreMap4D BC.C.disc u := by
    intro u h1 h2 hoff
    rw [hCnew_core_gt u h1 (h2.le.trans h1R1.le), p1bStep2_rodSurfaceMap,
      p1bStep2_rodBundleMap_core_eq_untwisted_off_arc st.surface.sites sp.2.1 w s_a s_b ρ u hoff]
    rw [← hGbl_core u (h2.trans h1R₃), hGbl_out u 0 (by linarith) (h2.trans h1R₃) (by simpa using hεbl), map_zero]
    simp only [Φ₀, Function.comp_apply]
    have harg : complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (u, 0)) = (complexToEuc2CLE_A8.symm u, 0) := by
      apply Prod.ext <;> simp [complexTwoToEuc4CLE_A8]
    rw [harg]
  -- 14. Assemble `P1BStep2TwistedStage6HitCap`:
  refine ⟨
    { b := b_new
      C := C_new
      Ω_star := BC.Ω_star
      Ω_open := BC.Ω_open
      Ω_ctrl := BC.Ω_ctrl
      Ω_disj_obs := BC.Ω_disj_obs
      Ω_disj_foreign := BC.Ω_disj_foreign
      U_sub_Ω := BC.U_sub_Ω
      dual_sub_Ω := BC.dual_sub_Ω
      framing_sub_Ω := hCnew_Ω
      U_col := U_col
      V_col := V_col
      Φ_inv := Φ_inv
      hUcol_o := hUcol_o
      hVcol_o := hVcol_o
      d := d_t
      r_in := r_in
      R := R_t
      ε_col := ε_c
      hd_pos := hdt_pos
      hd_rin := hdt_rin
      hrin_lt1 := hrin_lt1
      hR_gt1 := h1Rt
      hεcol := hεc0
      hAnn_sub_U := fun q hq => hAnn_U ⟨hdc_le_dt.trans_lt hq.1, hq.2.1.trans_le hRt_le_Rc, hq.2.2⟩
      hΦcol_cd := hΦcol_cd
      hΦcol_bij := hΦcol_bij
      hΦcol_maps := hΦcol_maps
      hΦinv_cd := hΦinv_cd
      hΦ_left := hΦ_left
      hΦ_right := hΦ_right
      collar_match := hCol_match
      collar_reg := hCol_reg_new
      generic := hGen_new
      balanced := hBal_eq.trans BC.balanced
      θ := θ
      A_det_pos := hDet_pos
      θ_cd := hθ_cd
      θ_cos := fun u h1 h2 => (hθ_cs u h1 h2).1
      θ_sin := fun u h1 h2 => (hθ_cs u h1 h2).2
      outer_ann_disj_base := ?_
      outer_ann_disj_dual := ?_
      core_disj_outer := ?_
      collar_L_clear := ?_
      stage1_clear := ?_
      inner_good_hits := ?_ }⟩
  · -- `outer_ann_disj_base`
    intro u hru hu1 hbase
    have hsa_u : 1 - s_a < ‖u‖ := lt_of_le_of_lt hsa_le_dt (hdt_rin.trans_le hru)
    by_cases harc : radialDirection (complexToEuc2CLE_A8.symm u) ∈ A_arc
    · rw [hCnew_core_gt u (by linarith) (hu1.le.trans h1R1.le)] at hbase
      have hVO := (hRod_in_O_core u (by linarith) hu1.le).2
      rcases hbase with ⟨z, hz_tl, hEq_z⟩ | hcol
      · rcases hz_tl with hz_tow | hz_L
        · rw [E.tower_eq] at hz_tow
          rcases p1bStep2_extend_support_sub_surface_union_rest E.B_tower E.stage6 sp.1 hz_tow with hz_surf | hz_rest
          · rw [st.surface.image_eq] at hz_surf
            rcases hz_surf with ⟨p_s, hp_s, rfl⟩
            have hO_rod := (hRod_in_O_core u (by linarith) hu1.le).1
            have hO_s := hZ_O hp_s
            have hbun := hO_diffeo.injOn hO_s hO_rod (E.T6.injective (hO_W (mem_image_of_mem _ hO_s))
              (hO_W (mem_image_of_mem _ hO_rod)) hEq_z)
            have hxi0 : toComplex (p1bStep2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u, 0))).2.1
                (p1bStep2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u, 0))).2.2 = 0 :=
              (congrArg Prod.snd hbun).symm.trans hp_s.2
            have hlam1 : p1bStep2_rodLambda s_a s_b (1 - ‖u‖) = 1 :=
              p1bStep2_rodLambda_eq_one hsab (by linarith)
            have hcs : ((l4BodyPush_localizedCirclePow w (radialDirection (complexToEuc2CLE_A8.symm u))).val.re) ^ 2 +
                ((l4BodyPush_localizedCirclePow w (radialDirection (complexToEuc2CLE_A8.symm u))).val.im) ^ 2 = 1 := by
              have h1 := unitSphere.unit (l4BodyPush_localizedCirclePow w (radialDirection (complexToEuc2CLE_A8.symm u)))
              have h2 := Complex.normSq_eq_norm_sq (l4BodyPush_localizedCirclePow w (radialDirection (complexToEuc2CLE_A8.symm u))).val
              rw [h1, one_pow, Complex.normSq_apply] at h2; nlinarith
            have hre0 : (p1bStep2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u, 0))).2.1 = 0 := by
              simpa [toComplex] using congrArg Complex.re hxi0
            have him0 : (p1bStep2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u, 0))).2.2 = 0 := by
              simpa [toComplex] using congrArg Complex.im hxi0
            simp only [p1bStep2_rodCoords, euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep2_euc2BallDiffeo_zero,
              map_zero, PiLp.zero_apply, zero_mul, add_zero, hlam1, p1bStep2_rodUnit_lam_one hcs, mul_neg] at hre0 him0
            have hsq : (1 - ‖u‖) ^ 2 > 0 := sq_pos_of_pos (by linarith)
            nlinarith
          · have hbd := sub3a_rodCoords_v0_bounds w s_a s_b ρ u
            have habs : |1 - ‖u‖| < δ_arc := by rw [abs_of_nonneg (by linarith)]; linarith
            exact (hδarc _ (hbd.1.trans_lt habs) _ harc _ (hbd.2.trans_lt habs)).2.1 ⟨z, hz_rest, hEq_z⟩
        · exact hVO.1.2 (Or.inr ⟨z, hz_L, hEq_z⟩)
      · exact hVO.1.2 (Or.inl hcol)
    · rw [hOffArc_eq_BC u (by linarith) hu1 harc] at hbase
      exact BC.open_core_disj_own u hu1 hbase
  · -- `outer_ann_disj_dual`
    rw [disjoint_left]
    rintro _ ⟨w_u, hw_r, rfl⟩ hdual
    rw [← discCoreMap4D_eq_core, hCnew_core_gt w_u.1 (by linarith) ((mem_closedBall_zero_iff.mp w_u.2).trans h1R1.le)]
    exact (hRod_in_O_core w_u.1 (by linarith) (mem_closedBall_zero_iff.mp w_u.2)).2.1.1.2 hdual
  · -- `core_disj_outer`
    rintro u hud ⟨w_u, hw_r, hEq⟩
    rw [← discCoreMap4D_eq_core] at hEq
    by_cases hur : ‖u‖ ≤ r_mid
    · exact disjoint_left.mp hIn_disj_out ⟨u, mem_closedBall_zero_iff.mpr hur, rfl⟩
        ⟨w_u.1, ⟨by linarith, mem_closedBall_zero_iff.mp w_u.2⟩, hEq⟩
    · push Not at hur
      have hequ := hOuter_inj ⟨hur, hud.trans hdt1.le⟩
        ⟨by linarith, mem_closedBall_zero_iff.mp w_u.2⟩ hEq.symm
      rw [hequ] at hud; linarith [hw_r]
  · -- `collar_L_clear`
    rw [disjoint_left]
    rintro _ ⟨u, rfl⟩ hcolL
    rw [← discCoreMap4D_eq_core]
    by_cases hle : ‖u.1‖ ≤ 1 - s_b
    · rw [hCnew_core_le u.1 hle]
      rcases hcolL with hcol | ⟨z, hz, hEq⟩
      · exact BC.open_core_disj_own u.1 (by linarith) (Or.inr hcol)
      · exact BC.open_core_disj_own u.1 (by linarith) (Or.inl ⟨z, Or.inr hz, hEq⟩)
    · push Not at hle
      rw [hCnew_core_gt u.1 (by linarith) ((mem_closedBall_zero_iff.mp u.2).trans h1R1.le)]
      exact (hRod_in_O_core u.1 (by linarith) (mem_closedBall_zero_iff.mp u.2)).2.1.2 hcolL
  · -- `stage1_clear`
    intro r₁' h₁' hT_att'
    have hEq_r1 : r₁' = r₁ := by
      have h := hT_att'.symm.trans hT_att
      injection h
    subst hEq_r1
    rw [disjoint_left]
    rintro _ ⟨u, rfl⟩ hst1
    rw [← discCoreMap4D_eq_core]
    by_cases hle : ‖u.1‖ ≤ 1 - s_b
    · rw [hCnew_core_le u.1 hle]
      rcases hst1 with ⟨z, hz, hEq⟩
      refine BC.open_core_disj_own u.1 (by linarith) (Or.inl ⟨z, Or.inl ?_, hEq⟩)
      rw [hT_att]; exact Tower.stage h₁ (r₁.body hz)
    · push Not at hle
      rw [hCnew_core_gt u.1 (by linarith) ((mem_closedBall_zero_iff.mp u.2).trans h1R1.le)]
      exact (hRod_in_O_core u.1 (by linarith) (mem_closedBall_zero_iff.mp u.2)).2.2 hst1
  · -- `inner_good_hits`
    intro b_in C_in ρ_s _hρs0 hCin_ext
    have hCin_core (u : Euc2) : discCoreMap4D C_in.disc u = discCoreMap4D C_new.disc (r_in • u) := by
      change C_in.disc.extMap (euc2ProdToEuc4 (u, 0)) = C_new.disc.extMap (euc2ProdToEuc4 (r_in • u, 0))
      rw [hCin_ext]; simp
    have hrin0 : 0 < r_in := by linarith
    have hy_lt1 (u : ClosedD2) : ‖r_in • u.1‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg hrin0.le]; nlinarith [mem_closedBall_zero_iff.mp u.2]
    rw [E.tower_eq]
    refine p1bStep2_goodTowerHits_of_only_stage6_hits P.orient C_in E.T6.Φ E.B_tower E.stage6 sp.1 ?_ ?_ ?_
    · -- `hRest`: disjoint from `restSupport`
      rw [disjoint_left]
      rintro _ ⟨u, rfl⟩ ⟨z, hz, hEq⟩
      rw [← discCoreMap4D_eq_core, hCin_core u.1]
      set y := r_in • u.1
      by_cases hle : ‖y‖ ≤ 1 - s_b
      · rw [hCnew_core_le y hle]
        exact BC.open_core_disj_own y (hy_lt1 u) (Or.inl ⟨z, Or.inl (sub3a_extend_restSupport_sub_tower E sp.1 hz), hEq⟩)
      · push Not at hle
        by_cases harc : radialDirection (complexToEuc2CLE_A8.symm y) ∈ A_arc
        · rw [hCnew_core_gt y (by linarith) ((hy_lt1 u).le.trans h1R1.le)]
          have hbd := sub3a_rodCoords_v0_bounds w s_a s_b ρ y
          have habs : |1 - ‖y‖| < δ_arc := by rw [abs_of_nonneg (by linarith [hy_lt1 u])]; linarith
          exact (hδarc _ (hbd.1.trans_lt habs) _ harc _ (hbd.2.trans_lt habs)).2.1 ⟨z, hz, hEq⟩
        · rw [hOffArc_eq_BC y (by linarith) (hy_lt1 u) harc]
          exact BC.open_core_disj_own y (hy_lt1 u) (Or.inl ⟨z, Or.inl (sub3a_extend_restSupport_sub_tower E sp.1 hz), hEq⟩)
    · -- `hOut`: disjoint from every Stage-6 outlet circle of `st`
      intro i
      rw [disjoint_left]
      rintro _ ⟨u, rfl⟩ ⟨z, hz, hEq⟩
      rw [← discCoreMap4D_eq_core, hCin_core u.1]
      set y := r_in • u.1
      have hz_tow : z ∈ E.T6.tower.support := hst_sub_tower (st.nostrict (st.direct i.1 hz))
      by_cases hle : ‖y‖ ≤ 1 - s_b
      · rw [hCnew_core_le y hle]
        exact BC.open_core_disj_own y (hy_lt1 u) (Or.inl ⟨z, Or.inl hz_tow, hEq⟩)
      · push Not at hle
        by_cases hi_eq : i.1.1 = sp.2
        · -- `i` is the terminal outlet `(sp.2, .second)` itself: `sqNorm3 c = (1 - ‖y‖)² > 0` rules out `(1, θ, 0)`!
          rw [hCnew_core_gt y (by linarith) ((hy_lt1 u).le.trans h1R1.le)]
          have hi2 : i.1.2 = .second := p1bStep2_partiallyCapped_outlet_snd i
          rw [TowerStage.outletCircle, show i.1 = (sp.2, .second) from Prod.ext hi_eq hi2,
            FramedCircle.image_eq_range_circle] at hz
          rcases hz with ⟨θ_o, rfl⟩
          rw [FramedSurface.circle_outgoingBoundary] at hEq
          have hO_rod := (hRod_in_O_core y (by linarith) (hy_lt1 u).le).1
          have hO_o : (st.surface.sites.generatingCircle sp.2.1 .second θ_o, (0 : ℂ)) ∈ O :=
            hZ_O ⟨(st.surface.sites.axisCircles_subset_interior
              (st.surface.sites.generatingCircle_axisCircles sp.2.2 .second θ_o)).1, rfl⟩
          have hbun := hO_diffeo.injOn hO_o hO_rod
            (E.T6.injective (hO_W (mem_image_of_mem _ hO_o)) (hO_W (mem_image_of_mem _ hO_rod)) hEq)
          have hxi0 : toComplex (p1bStep2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (y, 0))).2.1
              (p1bStep2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (y, 0))).2.2 = 0 :=
            (congrArg Prod.snd hbun).symm
          have hc20 : (p1bStep2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (y, 0))).2.1 = 0 := by
            simpa [toComplex] using congrArg Complex.re hxi0
          have hc30 : (p1bStep2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (y, 0))).2.2 = 0 := by
            simpa [toComplex] using congrArg Complex.im hxi0
          have hbd := sub3a_rodCoords_v0_bounds w s_a s_b ρ y
          have hc1_lt : |(p1bStep2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (y, 0))).1| < 1 / 4 :=
            hbd.1.trans_lt (by rw [abs_of_nonneg (by linarith [hy_lt1 u])]; linarith)
          have htor := (st.surface.sites.torusInclusion_eq sp.2.2 sp.2.2
            (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .second θ_o)))
            (puncturedTorus_subset_chart (p1bStep2_torus_mem_puncturedTorus_of_abs_lt hc1_lt _))
            (congrArg Prod.fst hbun)).2
          have hc1_eq : (p1bStep2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (y, 0))).1 = 0 :=
            (circleParam_eq_of_close (by rw [sub_zero]; exact hc1_lt.trans (by norm_num))).mp
              ((congrArg Prod.fst htor).symm.trans circleParam_zero.symm)
          have hsq := p1bStep2_rodCoords_sqNorm w s_a s_b ρ (euc2ProdToEuc4 (y, 0))
          simp only [euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep2_euc2BallDiffeo_zero, norm_zero,
            zero_pow two_ne_zero, add_zero, p1bStep2_sqNorm3, hc1_eq, hc20, hc30] at hsq
          have hpos : (1 - ‖y‖) ^ 2 > 0 := sq_pos_of_pos (by linarith [hy_lt1 u])
          nlinarith
        · -- `i.1.1 ≠ sp.2`: ruled out off-arc by `BC.open_core_disj_own` and on-arc by `δ_arc`!
          by_cases harc : radialDirection (complexToEuc2CLE_A8.symm y) ∈ A_arc
          · rw [hCnew_core_gt y (by linarith) ((hy_lt1 u).le.trans h1R1.le)]
            have hbd := sub3a_rodCoords_v0_bounds w s_a s_b ρ y
            have habs : |1 - ‖y‖| < δ_arc := by rw [abs_of_nonneg (by linarith [hy_lt1 u])]; linarith
            exact (hδarc _ (hbd.1.trans_lt habs) _ harc _ (hbd.2.trans_lt habs)).2.2
              (mem_iUnion₂.mpr ⟨i, hi_eq, z, hz, hEq⟩)
          · rw [hOffArc_eq_BC y (by linarith) (hy_lt1 u) harc]
            exact BC.open_core_disj_own y (hy_lt1 u) (Or.inl ⟨z, Or.inl hz_tow, hEq⟩)
    · -- `hSurf`: finite simple transverse regular-interior hits on `st.surface`
      exact p1bStep2_rodSurfaceMap_goodSurfaceHits P.orient C_in st.surface E.T6.openW E.T6.smooth
        E.T6.injective E.T6.regular hO_open hO_diffeo hO_W hZ_O sp.2.2 w hsa0 hsab hsa_le_smax
        (by dsimp [s_max]; norm_num) hsmax_lt_rmid (by linarith) (by linarith) hrin_lt1
        (fun y h1 h2 => (hRod_in_O_core y h1 h2.le).1)
        (fun u h1 h2 => (hCin_core u).trans (hCnew_core_gt (r_in • u) h1 (h2.le.trans h1R1.le)))
        (fun u hle => by
          rw [← discCoreMap4D_eq_core, hCin_core u.1, hCnew_core_le (r_in • u.1) hle]
          rintro ⟨z, hz, hEq⟩
          exact BC.open_core_disj_own (r_in • u.1) (hy_lt1 u) (Or.inl ⟨z, Or.inl (hst_sub_tower (st.body hz)), hEq⟩))
        (fun u hle => by
          rintro ⟨y, ⟨hy1, hy2⟩, hEq⟩
          rw [← discCoreMap4D_eq_core, hCin_core u.1, ← hCnew_core_gt y (by linarith) (hy2.trans h1R1.le)] at hEq
          exact disjoint_left.mp hIn_disj_out ⟨r_in • u.1, mem_closedBall_zero_iff.mpr hle, rfl⟩
            ⟨y, ⟨by linarith, hy2⟩, hEq⟩)

end Sub3aClosure

section Step2UnconditionalClosure

/-- Unconditional closure of Atomic Item #4 (`2B`): `P1BDirectV2Step2Sub2_CapsFromRimWithGauge`. -/
theorem p1bStep2_2B_capsFromRimWithGauge_uncond :
    P1BDirectV2Step2Sub2_CapsFromRimWithGauge :=
  swarm_p1b_2B_of_sub3a p1bStep2_sub3a_rodriguesBoundaryTwist_uncond

/-- Unconditional closure of `P1BDirectV2Step2ExtraHyp ... P1BDirectV2RouteAExtra2`. -/
theorem p1bStep2_step2Extra_uncond :
    P1BDirectV2Step2ExtraHyp (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) P1BDirectV2RouteAExtra2 :=
  swarm_p1b_step2Extra_of_sub3a p1bStep2_sub3a_rodriguesBoundaryTwist_uncond

/-- Unconditional closure of untouched `P1BDirectV2Step2`. -/
theorem p1bStep2_step2_uncond : P1BDirectV2Step2 :=
  swarm_p1b_step2_of_sub3a p1bStep2_sub3a_rodriguesBoundaryTwist_uncond

end Step2UnconditionalClosure

#print axioms p1bStep2_sub3a_rodriguesBoundaryTwist_uncond
#print axioms p1bStep2_2B_capsFromRimWithGauge_uncond
#print axioms p1bStep2_step2Extra_uncond
#print axioms p1bStep2_step2_uncond

end Poincare4DModern.Core
