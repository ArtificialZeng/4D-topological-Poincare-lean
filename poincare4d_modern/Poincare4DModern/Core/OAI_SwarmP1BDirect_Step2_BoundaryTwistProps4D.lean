import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_BoundaryTwistRodMap4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_Sub3aAux_02_WindingAndStep2Prep4D

/-!
# Pillar 1B Direct V2 Step 2B — Rodrigues Normal Block, Angle Lift & Transverse Stage-6 Hits
(`OAI_SwarmP1BDirect_Step2_BoundaryTwistProps4D`)

Proves the two key geometric properties of the 4D Rodrigues splice map `p1bStep2_rodSurfaceMap`:
1. **`p1bStep2_rodSurfaceMap_normalBlock_and_angleLift`**: On any twisted Stage-6 terminal outlet
   `TW : P1BStep2TwistedSixLevel D H5 (R6 k) m` matching `m sp.1 sp.2.1 = w`, computes the EXACT
   normal block at `‖u‖ = 1` equal to `(ρ_th * ρ) • l4Disk_complexMulCLM (exp (i φ(u)))` where
   `φ = p1bStep2_rodNullPhase w`, and deduces an open two-sided collar `{d_t < ‖u‖ < R_t}` with
   exact `collar_match`, `det A > 0`, and explicit `C^∞` null-winding angle lift `θ` via
   `p1bStep2_angleLift_of_pos_inner`.
2. **`p1bStep2_rodSurfaceMap_goodSurfaceHits`**: Proves `P1BStep2GoodSurfaceHits` on Stage-6
   surface `S` for any inner restricted cap `C_in` matching `p1bStep2_rodSurfaceMap` on the splice
   annulus (finiteness via `p1bStep2_rod_hits_finite`, simplicity via `p1bStep2_rodBundleMap_core_injOn`,
   regular interior via `torusInclusion_regularInterior`, and transversality via
   `p1bStep2_rod_hit_normal_hasFDerivAt` + `p1bStep2_surfaceOrientedSign4D_torus`).

Zero `sorry`, zero `admit`, zero custom axioms, zero unsafe/partial, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric Real
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

section Helpers

private lemma rodProps_unitCircle_re_sq_add_im_sq (c : unitCircle) :
    c.val.re ^ 2 + c.val.im ^ 2 = 1 := by
  have h1 : ‖c.val‖ = 1 := unitSphere.unit c
  have h2 := Complex.normSq_eq_norm_sq c.val
  rw [h1, one_pow, Complex.normSq_apply] at h2; nlinarith

private lemma rodProps_complexToEuc2_apply_0 (z : ℂ) : complexToEuc2CLE_A8 z 0 = z.re := by
  simp [complexToEuc2CLE_A8, mkEuc2]

private lemma rodProps_complexToEuc2_apply_1 (z : ℂ) : complexToEuc2CLE_A8 z 1 = z.im := by
  simp [complexToEuc2CLE_A8, mkEuc2]

private lemma rodProps_complexToEuc2_symm_mkEuc2 (x y : ℝ) :
    complexToEuc2CLE_A8.symm (mkEuc2 x y) = toComplex x y := by
  change toComplex (mkEuc2 x y 0) (mkEuc2 x y 1) = toComplex x y
  simp [mkEuc2]

private lemma rodProps_toComplex_re (x y : ℝ) : (toComplex x y).re = x := by
  change (Complex.equivRealProdCLM.symm (x, y)).re = x
  simp [Complex.equivRealProdCLM_symm_apply]

private lemma rodProps_toComplex_im (x y : ℝ) : (toComplex x y).im = y := by
  change (Complex.equivRealProdCLM.symm (x, y)).im = y
  simp [Complex.equivRealProdCLM_symm_apply]

private lemma rodProps_localizedCirclePow_eq_cos_sin (w : ℤ) (u : Euc2) :
    let τ := argumentLift 0 (radialDirection (complexToEuc2CLE_A8.symm u))
    ((l4BodyPush_localizedCirclePow w (radialDirection (complexToEuc2CLE_A8.symm u))).val).re =
      Real.cos (2 * π * (w : ℝ) * p1bStep2_rodBeta τ) ∧
    ((l4BodyPush_localizedCirclePow w (radialDirection (complexToEuc2CLE_A8.symm u))).val).im =
      Real.sin (2 * π * (w : ℝ) * p1bStep2_rodBeta τ) := by
  intro τ
  have hch : (l4BodyPush_localizedCirclePow w (radialDirection (complexToEuc2CLE_A8.symm u))).val =
      Complex.exp (((2 * π * (w : ℝ) * p1bStep2_rodBeta τ : ℝ) : ℂ) * Complex.I) := by
    unfold l4BodyPush_localizedCirclePow p1bStep2_rodBeta
    rw [p1bStep2_circleParam_val]
    congr 1; push_cast; ring
  rw [hch, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  exact ⟨rfl, rfl⟩

end Helpers

/-! ## Section 1 — Normal Block at `‖u‖ = 1` & Open Two-Sided Angle-Lift Collar -/

section NormalBlockAndAngleLift

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

set_option maxHeartbeats 800000 in
/-- Exact normal block `(ρ_th * ρ) • R_{φ(u₀)}` at any unit vector `‖u₀‖ = 1`. -/
private lemma p1bStep2_rodSurfaceMap_normalBlock_on_sphere
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {R6 : ∀ l, P1BDirectRerootedSixLevelRim D H5 l}
    {k : OG.κ} {t : (R6 k).extra.T6.tower.Terminal}
    {w : ℤ} {m : (R6 k).extra.B_tower.Terminal → ScaledDisk → ℤ}
    (hm : m (p1bStep2_terminalStage6Site (R6 k).extra t).1
      (p1bStep2_terminalStage6Site (R6 k).extra t).2.1 = w)
    (TW : P1BStep2TwistedSixLevel D H5 (R6 k) m)
    {O : Set (((R6 k).extra.stage6 (p1bStep2_terminalStage6Site (R6 k).extra t).1).surface.sites.ambientSurface × ℂ)}
    (hO_open : IsOpen O)
    (hO_diffeo : DiffeoOn ((R6 k).extra.stage6 (p1bStep2_terminalStage6Site (R6 k).extra t).1).surface.chart O)
    (hO_W : ((R6 k).extra.stage6 (p1bStep2_terminalStage6Site (R6 k).extra t).1).surface.chart '' O ⊆ (R6 k).extra.T6.W)
    (hZ_O : ((R6 k).extra.stage6 (p1bStep2_terminalStage6Site (R6 k).extra t).1).surface.sites.zeroSection ⊆ O)
    {U_col : Set Euc4} {V_col : Set M} {Φ_inv : M → Euc4}
    {d_c R_c ε_c : ℝ}
    (hVcol_o : IsOpen V_col)
    (hdc1 : d_c < 1) (h1Rc : 1 < R_c) (hεc0 : 0 < ε_c)
    (hAnn_sub_U : {q : Euc4 | d_c < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R_c ∧
      ‖(euc4ToEuc2Prod q).2‖ < ε_c} ⊆ U_col)
    (hΦcol_bij : ∀ q ∈ U_col, Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary
          (p1bStep2_castTerminal TW.tower_eq.symm t)).chart ∘ complexTwoToEuc4CLE_A8.symm) q) ∘
        (TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary
          (p1bStep2_castTerminal TW.tower_eq.symm t)).chart ∘ complexTwoToEuc4CLE_A8.symm)) q))
    (hΦcol_maps : MapsTo
      (TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary
        (p1bStep2_castTerminal TW.tower_eq.symm t)).chart ∘ complexTwoToEuc4CLE_A8.symm) U_col V_col)
    (hΦinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_inv V_col)
    (hΦ_left : ∀ q ∈ U_col, Φ_inv
      ((TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary
        (p1bStep2_castTerminal TW.tower_eq.symm t)).chart ∘ complexTwoToEuc4CLE_A8.symm) q) = q)
    (hΦ_right : ∀ y ∈ V_col,
      (TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary
        (p1bStep2_castTerminal TW.tower_eq.symm t)).chart ∘ complexTwoToEuc4CLE_A8.symm)
        (Φ_inv y) = y)
    {s_a s_b ρ ρ_th r_m R_m q_g s_g : ℝ}
    (hsa0 : 0 < s_a) (hsab : s_a < s_b)
    (hrm1 : r_m < 1) (h1Rm : 1 < R_m) (hqg0 : 0 < q_g) (hsg0 : 0 < s_g)
    (extMap : Euc4 → M) (hext_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extMap)
    (hext_rod : ∀ z : Euc4, r_m < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < R_m →
      extMap z = p1bStep2_rodSurfaceMap
        ((R6 k).extra.stage6 (p1bStep2_terminalStage6Site (R6 k).extra t).1).surface
        (R6 k).extra.T6.Φ (p1bStep2_terminalStage6Site (R6 k).extra t).2.1 w s_a s_b ρ
        (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ_th • (euc4ToEuc2Prod z).2)))
    (hΨ_eq_box : ∀ z : Euc4, 1 - q_g < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < 1 + q_g →
      ‖(euc4ToEuc2Prod z).2‖ < s_g →
      (TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary (p1bStep2_castTerminal TW.tower_eq.symm t)).chart ∘
        complexTwoToEuc4CLE_A8.symm) z =
        (R6 k).extra.T6.Φ (((R6 k).extra.stage6 (p1bStep2_terminalStage6Site (R6 k).extra t).1).surface.chart
          (swarmNormalGauge (TW.h (p1bStep2_terminalStage6Site (R6 k).extra t).1)
            (TW.hh (p1bStep2_terminalStage6Site (R6 k).extra t).1)
            (((R6 k).extra.stage6 (p1bStep2_terminalStage6Site (R6 k).extra t).1).surface.sites.outletChart
              (p1bStep2_terminalStage6Site (R6 k).extra t).2.1 .second 1 (complexTwoToEuc4CLE_A8.symm z)))))
    (u₀ : Euc2) (hu₀_n : ‖u₀‖ = 1)
    (hextz₀_eq : extMap (euc2ProdToEuc4 (u₀, 0)) =
      (TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary (p1bStep2_castTerminal TW.tower_eq.symm t)).chart ∘
        complexTwoToEuc4CLE_A8.symm) (euc2ProdToEuc4 (u₀, 0))) :
    normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ extMap) (euc2ProdToEuc4 (u₀, 0))) =
      (ρ_th * ρ) • l4Disk_complexMulCLM (Complex.exp (((p1bStep2_rodNullPhase w u₀ : ℝ) : ℂ) * Complex.I)) := by
  let t' := p1bStep2_castTerminal TW.tower_eq.symm t
  let Ψ : Euc4 → M := TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary t').chart ∘ complexTwoToEuc4CLE_A8.symm
  let E := (R6 k).extra
  let sp := p1bStep2_terminalStage6Site E t
  let st := E.stage6 sp.1
  let h := TW.h sp.1
  let hh := TW.hh sp.1
  have hgen : h ∘ st.surface.sites.generatingCircle sp.2.1 .second = l4BodyPush_localizedCirclePow w := by
    rw [← hm]; exact TW.h_gen sp.1 sp.2.1 sp.2.2
  set z₀ : Euc4 := euc2ProdToEuc4 (u₀, 0)
  have hu₀_ne : u₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hu₀_n; norm_num at hu₀_n
  set z_u : ℂ := complexToEuc2CLE_A8.symm u₀
  set s₀ : unitCircle := radialDirection z_u
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, s₀ ≠ circleParam a₀ := by
    by_cases h0 : s₀ = circleParam 0
    · refine ⟨-(1 / 2 : ℝ), ?_⟩; rw [h0]; intro he
      have := (circleParam_eq_of_close (show |(0 : ℝ) - (-(1 / 2 : ℝ))| < 1 by norm_num)).mp he
      norm_num at this
    · exact ⟨0, h0⟩
  let τ : Euc4 → ℝ := fun z =>
    argumentLift a₀ (radialDirection (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z).1))
  let L_Ψ : Euc4 → Euc4 := fun z =>
    let u := (euc4ToEuc2Prod z).1
    let wn := (euc4ToEuc2Prod z).2
    euc2ProdToEuc4 (mkEuc2 (wn 0) (τ z),
      complexToEuc2CLE_A8 ((h (st.surface.sites.torusInclusion sp.2.1
        (circleParam (wn 0), radialDirection (complexToEuc2CLE_A8.symm u)))).val *
        toComplex (-(1 - ‖u‖)) (wn 1)))
  let L_rod : Euc4 → Euc4 := fun z =>
    let c := p1bStep2_rodCoords w s_a s_b ρ
      (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ_th • (euc4ToEuc2Prod z).2))
    euc2ProdToEuc4 (mkEuc2 c.1 (τ z), mkEuc2 c.2.1 c.2.2)
  have hL_eq0 : L_Ψ z₀ = L_rod z₀ := by
    have hlam1 : p1bStep2_rodLambda s_a s_b (1 - ‖u₀‖) = 1 :=
      p1bStep2_rodLambda_eq_one hsab (by linarith)
    simp only [L_Ψ, L_rod, z₀, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.zero_apply, smul_zero,
      p1bStep2_rodCoords, p1bStep2_euc2BallDiffeo_zero, map_zero, zero_mul, add_zero, hu₀_n,
      sub_self, neg_zero]
    have htc0 : toComplex 0 0 = 0 := by apply Complex.ext; exact rodProps_toComplex_re 0 0; exact rodProps_toComplex_im 0 0
    rw [htc0, mul_zero, map_zero]
    congr 1; refine Prod.ext rfl ?_
    ext i; fin_cases i <;> simp [mkEuc2]
  have hL0_tor_src : torusParam (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod (L_Ψ z₀)).1) ∈ torusChartSource := by
    have ht : torusParam (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod (L_Ψ z₀)).1) = (circleParam 0, s₀) := by
      simp only [L_Ψ, z₀, τ, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.zero_apply, torusParam,
        rodProps_complexToEuc2_symm_mkEuc2, rodProps_toComplex_re, rodProps_toComplex_im,
        circleParam_argumentLift, s₀, z_u]
    rw [ht]
    exact puncturedTorus_subset_chart (p1bStep2_torus_mem_puncturedTorus_of_abs_lt (by norm_num) s₀)
  have hL0_memO : (st.surface.sites.torusInclusion sp.2.1
      (torusParam (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod (L_Ψ z₀)).1)),
      complexToEuc2CLE_A8.symm (euc4ToEuc2Prod (L_Ψ z₀)).2) ∈ O := by
    have htc0 : toComplex 0 0 = 0 := by apply Complex.ext; exact rodProps_toComplex_re 0 0; exact rodProps_toComplex_im 0 0
    have h0 : (st.surface.sites.torusInclusion sp.2.1
        (torusParam (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod (L_Ψ z₀)).1)),
        complexToEuc2CLE_A8.symm (euc4ToEuc2Prod (L_Ψ z₀)).2) =
        (st.surface.sites.generatingCircle sp.2.1 .second s₀, (0 : ℂ)) := by
      apply Prod.ext
      · change st.surface.sites.torusInclusion sp.2.1 _ = st.surface.sites.torusInclusion sp.2.1 (1, s₀)
        congr 1
        simp only [L_Ψ, z₀, τ, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.zero_apply, torusParam,
          rodProps_complexToEuc2_symm_mkEuc2, rodProps_toComplex_re, rodProps_toComplex_im,
          circleParam_argumentLift, s₀, z_u, circleParam_zero]
      · simp only [L_Ψ, z₀, euc4ToEuc2Prod_euc2ProdToEuc4, hu₀_n, sub_self, neg_zero,
          PiLp.zero_apply, htc0, mul_zero, map_zero]
    rw [h0]
    exact hZ_O ⟨(st.surface.sites.axisCircles_subset_interior
      (st.surface.sites.generatingCircle_axisCircles sp.2.2 .second s₀)).1, rfl⟩
  obtain ⟨htcd, htbij⟩ := p1bStep2_torusChartMap_contMDiffAt_and_bij st.surface E.T6.openW
    E.T6.smooth E.T6.regular hO_open hO_diffeo hO_W sp.2.2 hL0_tor_src hL0_memO
  have hz₀1_ne : (euc4ToEuc2Prod z₀).1 ≠ 0 := by simpa [z₀] using hu₀_ne
  have ha₀_z₀ : radialDirection (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z₀).1) ≠ circleParam a₀ := by
    simpa [z₀, s₀, z_u] using ha₀
  have hτ_cd : ContDiffAt ℝ ∞ τ z₀ :=
    (((SmoothAt.of_contDiff (contDiff_fst.comp contDiff_euc4ToEuc2Prod)).thenComp
      (p1bStep2_radialDirection_smoothAt_euc hz₀1_ne)).thenComp (smoothAt_argumentLift ha₀_z₀)).contDiffAt
  have hmk_cd : ∀ {f g : Euc4 → ℝ}, ContDiffAt ℝ ∞ f z₀ → ContDiffAt ℝ ∞ g z₀ →
      ContDiffAt ℝ ∞ (fun z => mkEuc2 (f z) (g z)) z₀ := fun hf hg =>
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp z₀
      (contDiffAt_pi.mpr fun i => by fin_cases i <;> assumption)
  have hLΨ_cd : ContDiffAt ℝ ∞ L_Ψ z₀ := by
    have hu_cd : ContDiffAt ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) z₀ :=
      (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffAt
    have hv_cd : ContDiffAt ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2) z₀ :=
      (contDiff_snd.comp contDiff_euc4ToEuc2Prod).contDiffAt
    have hv0_cd : ContDiffAt ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2 0) z₀ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp z₀ hv_cd
    have hv1_cd : ContDiffAt ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2 1) z₀ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp z₀ hv_cd
    have hnorm_cd : ContDiffAt ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖) z₀ :=
      (contDiffAt_id.norm ℝ hz₀1_ne).comp z₀ hu_cd
    have hpair_sm : SmoothAt (fun z : Euc4 =>
        (circleParam ((euc4ToEuc2Prod z).2 0),
          radialDirection (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z).1))) z₀ :=
      ((SmoothAt.of_contDiff ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp
        (contDiff_snd.comp contDiff_euc4ToEuc2Prod))).thenComp (smoothAt_circleParam _)).mk
        ((SmoothAt.of_contDiff (contDiff_fst.comp contDiff_euc4ToEuc2Prod)).thenComp
          (p1bStep2_radialDirection_smoothAt_euc hz₀1_ne))
    have htor_sm : SmoothAt (fun z : Euc4 => st.surface.sites.torusInclusion sp.2.1
        (circleParam ((euc4ToEuc2Prod z).2 0),
          radialDirection (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z).1))) z₀ :=
      hpair_sm.thenComp ((st.surface.sites.diffeoOn_torusInclusion sp.2.2).localDiffeoAt _
        (by
          simp only [z₀, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.zero_apply]
          exact puncturedTorus_subset_chart (p1bStep2_torus_mem_puncturedTorus_of_abs_lt (by norm_num) _))).smoothAt
    have hh_cd : ContDiffAt ℝ ∞ (fun z : Euc4 =>
        (h (st.surface.sites.torusInclusion sp.2.1
          (circleParam ((euc4ToEuc2Prod z).2 0),
            radialDirection (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z).1)))).val) z₀ :=
      ((htor_sm.thenComp (TW.h_smooth sp.1 _)).thenComp (SmoothAt.sphere_inclusion _)).contDiffAt
    have htc_cd : ContDiffAt ℝ ∞ (fun z : Euc4 => toComplex (-(1 - ‖(euc4ToEuc2Prod z).1‖)) ((euc4ToEuc2Prod z).2 1)) z₀ :=
      Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp z₀
        ((contDiffAt_const.sub hnorm_cd).neg.prodMk hv1_cd)
    exact contDiff_euc2ProdToEuc4.contDiffAt.comp z₀
      ((hmk_cd hv0_cd hτ_cd).prodMk (complexToEuc2CLE_A8.contDiff.contDiffAt.comp z₀ (hh_cd.mul htc_cd)))
  have hLrod_cd : ContDiffAt ℝ ∞ L_rod z₀ := by
    let S_ρ : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLE_A8.toContinuousLinearMap.comp
      (((ContinuousLinearMap.id ℝ Euc2).prodMap (ρ_th • ContinuousLinearMap.id ℝ Euc2)).comp
        euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap)
    have hc_cd : ContDiffAt ℝ ∞ (fun z => p1bStep2_rodCoords w s_a s_b ρ (S_ρ z)) z₀ :=
      ((p1bStep2_rodCoords_contDiffOn w s_a s_b ρ).contDiffAt
        ((isOpen_ne.preimage (continuous_fst.comp continuous_euc4ToEuc2Prod)).mem_nhds
          (by simpa [S_ρ, z₀] using hu₀_ne))).comp z₀ S_ρ.contDiff.contDiffAt
    exact contDiff_euc2ProdToEuc4.contDiffAt.comp z₀
      ((hmk_cd (contDiff_fst.contDiffAt.comp z₀ hc_cd) hτ_cd).prodMk
        (hmk_cd ((contDiff_fst.comp contDiff_snd).contDiffAt.comp z₀ hc_cd)
          ((contDiff_snd.comp contDiff_snd).contDiffAt.comp z₀ hc_cd)))
  let U_box : Set Euc4 := {z : Euc4 | max (1 - q_g) r_m < ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ < min (1 + q_g) R_m ∧ ‖(euc4ToEuc2Prod z).2‖ < s_g}
  have hUbox_o : IsOpen U_box :=
    (isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm).inter
      ((isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).inter
        (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const))
  have hz₀_box : z₀ ∈ U_box := by
    refine ⟨by simpa [z₀, hu₀_n] using (max_lt (by linarith : 1 - q_g < 1) hrm1),
      by simpa [z₀, hu₀_n] using (lt_min (by linarith : 1 < 1 + q_g) h1Rm), by simpa [z₀] using hsg0⟩
  have hev_Ψ : Ψ =ᶠ[𝓝 z₀] p1bStep2_torusChartMap st.surface E.T6.Φ sp.2.1 ∘ L_Ψ := by
    refine Filter.eventually_of_mem (hUbox_o.mem_nhds hz₀_box) fun z hz => ?_
    dsimp only [Ψ, t']
    rw [hΨ_eq_box z (lt_of_le_of_lt (le_max_left _ _) hz.1)
      (lt_of_lt_of_le hz.2.1 (min_le_left _ _)) hz.2.2]
    have hz2 : complexTwoToEuc4CLE_A8.symm z =
        (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z).1, complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z).2) := rfl
    rw [hz2, l4BodyPush_swarmNormalGauge_rotates_collarRadial]
    have hre : (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z).2).re = (euc4ToEuc2Prod z).2 0 :=
      rodProps_toComplex_re _ _
    have him : (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z).2).im = (euc4ToEuc2Prod z).2 1 :=
      rodProps_toComplex_im _ _
    simp only [Function.comp_apply, p1bStep2_torusChartMap, L_Ψ, τ, euc4ToEuc2Prod_euc2ProdToEuc4,
      torusParam, rodProps_complexToEuc2_symm_mkEuc2, rodProps_toComplex_re, rodProps_toComplex_im,
      circleParam_argumentLift, complexToEuc2CLE_A8.symm_apply_apply, complexToEuc2CLE_A8_symm_norm,
      hre, him]
    rfl
  have hev_rod : extMap =ᶠ[𝓝 z₀] p1bStep2_torusChartMap st.surface E.T6.Φ sp.2.1 ∘ L_rod := by
    refine Filter.eventually_of_mem (hUbox_o.mem_nhds hz₀_box) fun z hz => ?_
    rw [hext_rod z (lt_of_le_of_lt (le_max_right _ _) hz.1) (lt_of_lt_of_le hz.2.1 (min_le_right _ _))]
    simp only [Function.comp_apply, p1bStep2_rodSurfaceMap, p1bStep2_rodBundleMap,
      p1bStep2_torusChartMap, L_rod, τ, euc4ToEuc2Prod_euc2ProdToEuc4, torusParam,
      rodProps_complexToEuc2_symm_mkEuc2, rodProps_toComplex_re, rodProps_toComplex_im,
      circleParam_argumentLift]
    rfl
  have hz₀_Ucol : z₀ ∈ U_col := hAnn_sub_U ⟨by simpa [z₀, hu₀_n] using hdc1,
    by simpa [z₀, hu₀_n] using h1Rc, by simpa [z₀] using hεc0⟩
  have hΨz₀_V : Ψ z₀ ∈ V_col := hΦcol_maps hz₀_Ucol
  have hH_z₀ : (Φ_inv ∘ extMap) z₀ = z₀ := by
    change Φ_inv (extMap z₀) = z₀; rw [hextz₀_eq]; exact hΦ_left z₀ hz₀_Ucol
  have hH_diff : DifferentiableAt ℝ (Φ_inv ∘ extMap) z₀ :=
    (contMDiffAt_iff_contDiffAt.mp ((hΦinv_cd.contMDiffAt (hVcol_o.mem_nhds (hextz₀_eq ▸ hΨz₀_V))).comp z₀
      hext_cd.contMDiffAt)).differentiableAt (by simp)
  have hFtor_eq : p1bStep2_torusChartMap st.surface E.T6.Φ sp.2.1 (L_Ψ z₀) = Ψ z₀ := hev_Ψ.self_of_nhds.symm
  have hdt : DifferentiableAt ℝ (chartAt Euc4 (Ψ z₀) ∘ p1bStep2_torusChartMap st.surface E.T6.Φ sp.2.1) (L_Ψ z₀) := by
    rw [← hFtor_eq]
    exact (contMDiffAt_iff_contDiffAt.mp
      ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
        (mem_chart_source Euc4 _))).comp _ htcd)).differentiableAt (by simp)
  have htbij' : Function.Bijective
      (fderiv ℝ (chartAt Euc4 (Ψ z₀) ∘ p1bStep2_torusChartMap st.surface E.T6.Φ sp.2.1) (L_Ψ z₀)) := by
    rw [← hFtor_eq]; exact htbij
  have hfd_Ψ : fderiv ℝ (chartAt Euc4 (Ψ z₀) ∘ Ψ) z₀ =
      (fderiv ℝ (chartAt Euc4 (Ψ z₀) ∘ p1bStep2_torusChartMap st.surface E.T6.Φ sp.2.1) (L_Ψ z₀)).comp
        (fderiv ℝ L_Ψ z₀) := by
    have h1 := hdt.hasFDerivAt.comp z₀ (hLΨ_cd.differentiableAt (by simp)).hasFDerivAt
    exact ((hev_Ψ.fun_comp (chartAt Euc4 (Ψ z₀))).fderiv_eq).trans h1.fderiv
  have hfd_rod : fderiv ℝ (chartAt Euc4 (Ψ z₀) ∘ extMap) z₀ =
      (fderiv ℝ (chartAt Euc4 (Ψ z₀) ∘ p1bStep2_torusChartMap st.surface E.T6.Φ sp.2.1) (L_Ψ z₀)).comp
        (fderiv ℝ L_rod z₀) := by
    have hdt' : HasFDerivAt (chartAt Euc4 (Ψ z₀) ∘ p1bStep2_torusChartMap st.surface E.T6.Φ sp.2.1)
        (fderiv ℝ (chartAt Euc4 (Ψ z₀) ∘ p1bStep2_torusChartMap st.surface E.T6.Φ sp.2.1) (L_Ψ z₀)) (L_rod z₀) := by
      rw [← hL_eq0]; exact hdt.hasFDerivAt
    have h1 := hdt'.comp z₀ (hLrod_cd.differentiableAt (by simp)).hasFDerivAt
    exact ((hev_rod.fun_comp (chartAt Euc4 (Ψ z₀))).fderiv_eq).trans h1.fderiv
  have hfd_ΨH : fderiv ℝ (chartAt Euc4 (Ψ z₀) ∘ extMap) z₀ =
      (fderiv ℝ (chartAt Euc4 (Ψ z₀) ∘ Ψ) z₀).comp (fderiv ℝ (Φ_inv ∘ extMap) z₀) := by
    have hev_comp : (chartAt Euc4 (Ψ z₀) ∘ extMap) =ᶠ[𝓝 z₀] (chartAt Euc4 (Ψ z₀) ∘ Ψ) ∘ (Φ_inv ∘ extMap) := by
      filter_upwards [hext_cd.continuous.continuousAt.preimage_mem_nhds
        (hVcol_o.mem_nhds (hextz₀_eq ▸ hΨz₀_V))] with z hz
      change chartAt Euc4 (Ψ z₀) (extMap z) = chartAt Euc4 (Ψ z₀) (Ψ (Φ_inv (extMap z)))
      dsimp only [Ψ]; rw [hΦ_right _ hz]
    have hdΨ : DifferentiableAt ℝ (chartAt Euc4 (Ψ z₀) ∘ Ψ) ((Φ_inv ∘ extMap) z₀) := by
      rw [hH_z₀]
      exact ((hdt.hasFDerivAt.comp z₀ (hLΨ_cd.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
        (hev_Ψ.fun_comp (chartAt Euc4 (Ψ z₀)))).differentiableAt
    have h1 := hdΨ.hasFDerivAt.comp z₀ hH_diff.hasFDerivAt
    rw [hH_z₀] at h1
    exact hev_comp.fderiv_eq.trans h1.fderiv
  have hLΨ_inj : Injective (fderiv ℝ L_Ψ z₀) := by
    have hbijΨ := hΦcol_bij z₀ hz₀_Ucol
    rw [hfd_Ψ] at hbijΨ
    exact Function.Injective.of_comp hbijΨ.1
  have hChain (v : Euc4) : fderiv ℝ L_Ψ z₀ (fderiv ℝ (Φ_inv ∘ extMap) z₀ v) = fderiv ℝ L_rod z₀ v := by
    have h1 := hfd_ΨH.symm.trans hfd_rod
    rw [hfd_Ψ, ContinuousLinearMap.comp_assoc] at h1
    have h2 := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T v) h1
    simp only [ContinuousLinearMap.comp_apply] at h2
    exact htbij'.1 h2
  set h₀ : ℂ := (l4BodyPush_localizedCirclePow w s₀).val
  set cw₀ : ℂ := (OAIBridge.circlePow w s₀).val
  have hcs₀ : h₀.re ^ 2 + h₀.im ^ 2 = 1 := rodProps_unitCircle_re_sq_add_im_sq _
  have hgen_s₀ : (h (st.surface.sites.torusInclusion sp.2.1 (circleParam 0, s₀))).val = h₀ := by
    have := congrFun hgen s₀
    simpa [Function.comp_apply, HandleSites.generatingCircle, TorusFactor.coordinateCircle,
      circleParam_zero, h₀] using congrArg Subtype.val this
  apply ContinuousLinearMap.ext; intro dv
  let dw : Euc2 := (ρ_th * ρ) •
    l4Disk_complexMulCLM (Complex.exp (((p1bStep2_rodNullPhase w u₀ : ℝ) : ℂ) * Complex.I)) dv
  have hEq_L : fderiv ℝ L_Ψ z₀ (euc2ProdToEuc4 (0, dw)) =
      fderiv ℝ L_rod z₀ (euc2ProdToEuc4 (0, dv)) := by
    have hLΨ_1d : HasDerivAt (fun t : ℝ => L_Ψ (z₀ + t • euc2ProdToEuc4 (0, dw)))
        (euc2ProdToEuc4 (mkEuc2 (dw 0) 0, complexToEuc2CLE_A8 (h₀ * toComplex 0 (dw 1)))) 0 := by
      have hH_sm : SmoothAt (fun t : ℝ =>
          (h (st.surface.sites.torusInclusion sp.2.1 (circleParam (t * dw 0), s₀))).val) 0 := by
        have hp : SmoothAt (fun t : ℝ => (circleParam (t * dw 0), s₀)) 0 :=
          ((SmoothAt.of_contDiff (contDiff_id.mul contDiff_const)).thenComp (smoothAt_circleParam _)).mk
            (SmoothAt.const 0 s₀)
        have hsrc0 : (circleParam ((0 : ℝ) * dw 0), s₀) ∈ torusChartSource := by
          rw [zero_mul]
          exact puncturedTorus_subset_chart (p1bStep2_torus_mem_puncturedTorus_of_abs_lt (by norm_num) s₀)
        exact ((hp.thenComp ((st.surface.sites.diffeoOn_torusInclusion sp.2.2).localDiffeoAt _ hsrc0).smoothAt).thenComp
          (TW.h_smooth sp.1 _)).thenComp (SmoothAt.sphere_inclusion _)
      have hH_d : DifferentiableAt ℝ (fun t : ℝ =>
          (h (st.surface.sites.torusInclusion sp.2.1 (circleParam (t * dw 0), s₀))).val) 0 :=
        hH_sm.contDiffAt.differentiableAt (by simp)
      have htc_d : HasDerivAt (fun t : ℝ => toComplex 0 (t * dw 1)) (toComplex 0 (dw 1)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => ((0 : ℝ), t * dw 1)) (0, dw 1) 0 :=
          (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
            (((hasDerivAt_id (0 : ℝ)).mul_const (dw 1)).congr_deriv (one_mul _))
        exact Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt 0 h1
      have hmul_d : HasDerivAt (fun t : ℝ =>
          (h (st.surface.sites.torusInclusion sp.2.1 (circleParam (t * dw 0), s₀))).val *
            toComplex 0 (t * dw 1)) (h₀ * toComplex 0 (dw 1)) 0 := by
        have h1 := hH_d.hasDerivAt.mul htc_d
        refine h1.congr_deriv ?_
        have htc0 : toComplex 0 (0 * dw 1) = 0 := by
          apply Complex.ext
          · exact rodProps_toComplex_re 0 (0 * dw 1)
          · simp
        rw [htc0, mul_zero, zero_add, zero_mul, hgen_s₀]
      have h1_d : HasDerivAt (fun t : ℝ => mkEuc2 (t * dw 0) (τ z₀)) (mkEuc2 (dw 0) 0) 0 := by
        have hpi : HasDerivAt (fun t : ℝ => ![t * dw 0, τ z₀]) ![dw 0, 0] 0 :=
          hasDerivAt_pi.mpr fun i => by
            fin_cases i
            · exact ((hasDerivAt_id (0 : ℝ)).mul_const (dw 0)).congr_deriv (one_mul _)
            · exact hasDerivAt_const 0 (τ z₀)
        exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 hpi
      have h2_d := complexToEuc2CLE_A8.hasFDerivAt.comp_hasDerivAt 0 hmul_d
      have hprod := euc2ProdToEuc4CLE_A8.hasFDerivAt.comp_hasDerivAt 0 (h1_d.prodMk h2_d)
      have hfun : (fun t : ℝ => L_Ψ (z₀ + t • euc2ProdToEuc4 (0, dw))) =
          fun t => euc2ProdToEuc4 (mkEuc2 (t * dw 0) (τ z₀),
            complexToEuc2CLE_A8 ((h (st.surface.sites.torusInclusion sp.2.1
              (circleParam (t * dw 0), s₀))).val * toComplex 0 (t * dw 1))) := by
        funext t
        have hf1 : (euc4ToEuc2Prod (z₀ + t • euc2ProdToEuc4 (0, dw))).1 = u₀ := by
          change (euc2ProdToEuc4CLE_A8.symm (euc2ProdToEuc4CLE_A8 (u₀, 0) +
            t • euc2ProdToEuc4CLE_A8 (0, dw))).1 = u₀; simp [map_add, map_smul]
        have hf2 : (euc4ToEuc2Prod (z₀ + t • euc2ProdToEuc4 (0, dw))).2 = t • dw := by
          change (euc2ProdToEuc4CLE_A8.symm (euc2ProdToEuc4CLE_A8 (u₀, 0) +
            t • euc2ProdToEuc4CLE_A8 (0, dw))).2 = t • dw; simp [map_add, map_smul]
        simp only [L_Ψ, τ, hf1, hf2, z₀, euc4ToEuc2Prod_euc2ProdToEuc4, hu₀_n, sub_self, neg_zero,
          PiLp.smul_apply, smul_eq_mul, s₀, z_u]
      rw [hfun]; exact hprod
    have hLΨ_eval : fderiv ℝ L_Ψ z₀ (euc2ProdToEuc4 (0, dw)) =
        euc2ProdToEuc4 (mkEuc2 (dw 0) 0, complexToEuc2CLE_A8 (h₀ * toComplex 0 (dw 1))) := by
      have hg : HasDerivAt (fun t : ℝ => z₀ + t • euc2ProdToEuc4 (0, dw)) (euc2ProdToEuc4 (0, dw)) 0 :=
        ((hasDerivAt_const (0 : ℝ) z₀).add ((hasDerivAt_id (0 : ℝ)).smul_const _)).congr_deriv (by simp)
      have hpt0 : z₀ + (0 : ℝ) • euc2ProdToEuc4 (0, dw) = z₀ := by simp
      have h1 := (hpt0.symm ▸ (hLΨ_cd.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt 0 hg
      rw [hpt0] at h1
      exact h1.unique hLΨ_1d
    set vp0 : Euc2 := (ρ_th * ρ) • l4Disk_complexMulCLM cw₀ dv
    have hLrod_eval : fderiv ℝ L_rod z₀ (euc2ProdToEuc4 (0, dv)) =
        euc2ProdToEuc4 (mkEuc2 (vp0 0 * h₀.re + vp0 1 * h₀.im) 0,
          mkEuc2 (vp0 0 * h₀.im ^ 2 + vp0 1 * (-(h₀.re * h₀.im)))
            (vp0 0 * (-(h₀.re * h₀.im)) + vp0 1 * h₀.re ^ 2)) := by
      have hball : HasDerivAt (fun t : ℝ => p1bStep2_euc2BallDiffeo 0 ρ (ρ_th • (t • dv)))
          ((ρ_th * ρ) • dv) 0 := by
        have hb_diff : DifferentiableAt ℝ (p1bStep2_euc2BallDiffeo 0 ρ) (ρ_th • ((0 : ℝ) • dv)) := by
          rw [zero_smul, smul_zero]; exact (p1bStep2_euc2BallDiffeo_contDiff 0 ρ).differentiable (by simp) 0
        have hlin : HasDerivAt (fun t : ℝ => ρ_th • (t • dv)) (ρ_th • dv) 0 := by
          have h := ((hasDerivAt_id (0 : ℝ)).smul_const (ρ_th • dv)).congr_deriv (one_smul ℝ _)
          have heq : (fun t : ℝ => id t • (ρ_th • dv)) = fun t => ρ_th • (t • dv) :=
            funext fun t => smul_comm t ρ_th dv
          rwa [heq] at h
        have h1 := hb_diff.hasFDerivAt.comp_hasDerivAt 0 hlin
        refine h1.congr_deriv ?_
        rw [zero_smul, smul_zero, p1bStep2_euc2BallDiffeo_fderiv_zero]
        simp [smul_smul, mul_comm]
      have hvp_d : HasDerivAt (fun t : ℝ => l4Disk_complexMulCLM cw₀
          (p1bStep2_euc2BallDiffeo 0 ρ (ρ_th • (t • dv)))) vp0 0 :=
        ((l4Disk_complexMulCLM cw₀).hasFDerivAt.comp_hasDerivAt 0 hball).congr_deriv (map_smul _ _ _)
      have hvp0_d := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hvp_d
      have hvp1_d := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hvp_d
      have h1_d : HasDerivAt (fun t : ℝ =>
          mkEuc2 (l4Disk_complexMulCLM cw₀ (p1bStep2_euc2BallDiffeo 0 ρ (ρ_th • (t • dv))) 0 * h₀.re +
            l4Disk_complexMulCLM cw₀ (p1bStep2_euc2BallDiffeo 0 ρ (ρ_th • (t • dv))) 1 * h₀.im) (τ z₀))
          (mkEuc2 (vp0 0 * h₀.re + vp0 1 * h₀.im) 0) 0 := by
        have hpi : HasDerivAt (fun t : ℝ =>
            ![l4Disk_complexMulCLM cw₀ (p1bStep2_euc2BallDiffeo 0 ρ (ρ_th • (t • dv))) 0 * h₀.re +
              l4Disk_complexMulCLM cw₀ (p1bStep2_euc2BallDiffeo 0 ρ (ρ_th • (t • dv))) 1 * h₀.im, τ z₀])
            ![vp0 0 * h₀.re + vp0 1 * h₀.im, 0] 0 :=
          hasDerivAt_pi.mpr fun i => by
            fin_cases i
            · exact (hvp0_d.mul_const _).add (hvp1_d.mul_const _)
            · exact hasDerivAt_const 0 (τ z₀)
        exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 hpi
      have h2_d : HasDerivAt (fun t : ℝ =>
          mkEuc2 (l4Disk_complexMulCLM cw₀ (p1bStep2_euc2BallDiffeo 0 ρ (ρ_th • (t • dv))) 0 * h₀.im ^ 2 +
            l4Disk_complexMulCLM cw₀ (p1bStep2_euc2BallDiffeo 0 ρ (ρ_th • (t • dv))) 1 * (-(h₀.re * h₀.im)))
            (l4Disk_complexMulCLM cw₀ (p1bStep2_euc2BallDiffeo 0 ρ (ρ_th • (t • dv))) 0 * (-(h₀.re * h₀.im)) +
            l4Disk_complexMulCLM cw₀ (p1bStep2_euc2BallDiffeo 0 ρ (ρ_th • (t • dv))) 1 * h₀.re ^ 2))
          (mkEuc2 (vp0 0 * h₀.im ^ 2 + vp0 1 * (-(h₀.re * h₀.im)))
            (vp0 0 * (-(h₀.re * h₀.im)) + vp0 1 * h₀.re ^ 2)) 0 := by
        have hpi : HasDerivAt (fun t : ℝ =>
            ![l4Disk_complexMulCLM cw₀ (p1bStep2_euc2BallDiffeo 0 ρ (ρ_th • (t • dv))) 0 * h₀.im ^ 2 +
              l4Disk_complexMulCLM cw₀ (p1bStep2_euc2BallDiffeo 0 ρ (ρ_th • (t • dv))) 1 * (-(h₀.re * h₀.im)),
              l4Disk_complexMulCLM cw₀ (p1bStep2_euc2BallDiffeo 0 ρ (ρ_th • (t • dv))) 0 * (-(h₀.re * h₀.im)) +
              l4Disk_complexMulCLM cw₀ (p1bStep2_euc2BallDiffeo 0 ρ (ρ_th • (t • dv))) 1 * h₀.re ^ 2])
            ![vp0 0 * h₀.im ^ 2 + vp0 1 * (-(h₀.re * h₀.im)),
              vp0 0 * (-(h₀.re * h₀.im)) + vp0 1 * h₀.re ^ 2] 0 :=
          hasDerivAt_pi.mpr fun i : Fin 2 => by
            fin_cases i
            · exact (hvp0_d.mul_const _).add (hvp1_d.mul_const _)
            · exact (hvp0_d.mul_const _).add (hvp1_d.mul_const _)
        exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 hpi
      have hLrod_1d := euc2ProdToEuc4CLE_A8.hasFDerivAt.comp_hasDerivAt 0 (h1_d.prodMk h2_d)
      have hlam1 : p1bStep2_rodLambda s_a s_b 0 = 1 := p1bStep2_rodLambda_eq_one hsab hsa0.le
      have hfun : (fun t : ℝ => L_rod (z₀ + t • euc2ProdToEuc4 (0, dv))) =
          fun t => euc2ProdToEuc4
            (mkEuc2 (l4Disk_complexMulCLM cw₀ (p1bStep2_euc2BallDiffeo 0 ρ (ρ_th • (t • dv))) 0 * h₀.re +
              l4Disk_complexMulCLM cw₀ (p1bStep2_euc2BallDiffeo 0 ρ (ρ_th • (t • dv))) 1 * h₀.im) (τ z₀),
             mkEuc2 (l4Disk_complexMulCLM cw₀ (p1bStep2_euc2BallDiffeo 0 ρ (ρ_th • (t • dv))) 0 * h₀.im ^ 2 +
              l4Disk_complexMulCLM cw₀ (p1bStep2_euc2BallDiffeo 0 ρ (ρ_th • (t • dv))) 1 * (-(h₀.re * h₀.im)))
              (l4Disk_complexMulCLM cw₀ (p1bStep2_euc2BallDiffeo 0 ρ (ρ_th • (t • dv))) 0 * (-(h₀.re * h₀.im)) +
              l4Disk_complexMulCLM cw₀ (p1bStep2_euc2BallDiffeo 0 ρ (ρ_th • (t • dv))) 1 * h₀.re ^ 2)) := by
        funext t
        have hf1 : (euc4ToEuc2Prod (z₀ + t • euc2ProdToEuc4 (0, dv))).1 = u₀ := by
          change (euc2ProdToEuc4CLE_A8.symm (euc2ProdToEuc4CLE_A8 (u₀, 0) +
            t • euc2ProdToEuc4CLE_A8 (0, dv))).1 = u₀; simp [map_add, map_smul]
        have hf2 : (euc4ToEuc2Prod (z₀ + t • euc2ProdToEuc4 (0, dv))).2 = t • dv := by
          change (euc2ProdToEuc4CLE_A8.symm (euc2ProdToEuc4CLE_A8 (u₀, 0) +
            t • euc2ProdToEuc4CLE_A8 (0, dv))).2 = t • dv; simp [map_add, map_smul]
        simp only [L_rod, τ, hf1, hf2, z₀, euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep2_rodCoords,
          hu₀_n, sub_self, zero_mul, zero_add, hlam1, p1bStep2_rodUnit_lam_one hcs₀,
          p1bStep2_rodF1_at_rot hcs₀, p1bStep2_rodF2_at_rot hcs₀, h₀, cw₀, s₀, z_u]
      have hg : HasDerivAt (fun t : ℝ => z₀ + t • euc2ProdToEuc4 (0, dv)) (euc2ProdToEuc4 (0, dv)) 0 :=
        ((hasDerivAt_const (0 : ℝ) z₀).add ((hasDerivAt_id (0 : ℝ)).smul_const _)).congr_deriv (by simp)
      have hpt0 : z₀ + (0 : ℝ) • euc2ProdToEuc4 (0, dv) = z₀ := by simp
      have h1 := (hpt0.symm ▸ (hLrod_cd.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt 0 hg
      rw [hpt0] at h1
      change HasDerivAt (fun t : ℝ => L_rod (z₀ + t • euc2ProdToEuc4 (0, dv))) _ 0 at h1
      rw [hfun] at h1
      exact h1.unique hLrod_1d
    rw [hLΨ_eval, hLrod_eval]
    have ⟨hcos, hsin⟩ := p1bStep2_rodNullPhase_cos_sin w u₀
    have hdw0 : dw 0 = vp0 0 * h₀.re + vp0 1 * h₀.im := by
      simp only [dw, vp0, PiLp.smul_apply, smul_eq_mul, l4Disk_complexMulCLM_apply,
        rodProps_complexToEuc2_apply_0, rodProps_complexToEuc2_apply_1, Complex.mul_re, Complex.mul_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hcos, hsin]
      change (ρ_th * ρ) * ((cw₀.re * h₀.re + cw₀.im * h₀.im) * (complexToEuc2CLE_A8.symm dv).re -
        (cw₀.im * h₀.re - cw₀.re * h₀.im) * (complexToEuc2CLE_A8.symm dv).im) =
        (ρ_th * ρ) * (cw₀.re * (complexToEuc2CLE_A8.symm dv).re - cw₀.im * (complexToEuc2CLE_A8.symm dv).im) * h₀.re +
        (ρ_th * ρ) * (cw₀.re * (complexToEuc2CLE_A8.symm dv).im + cw₀.im * (complexToEuc2CLE_A8.symm dv).re) * h₀.im
      ring
    have hdw1 : dw 1 = -(vp0 0 * h₀.im) + vp0 1 * h₀.re := by
      simp only [dw, vp0, PiLp.smul_apply, smul_eq_mul, l4Disk_complexMulCLM_apply,
        rodProps_complexToEuc2_apply_0, rodProps_complexToEuc2_apply_1, Complex.mul_re, Complex.mul_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hcos, hsin]
      change (ρ_th * ρ) * ((cw₀.re * h₀.re + cw₀.im * h₀.im) * (complexToEuc2CLE_A8.symm dv).im +
        (cw₀.im * h₀.re - cw₀.re * h₀.im) * (complexToEuc2CLE_A8.symm dv).re) =
        -((ρ_th * ρ) * (cw₀.re * (complexToEuc2CLE_A8.symm dv).re - cw₀.im * (complexToEuc2CLE_A8.symm dv).im) * h₀.im) +
        (ρ_th * ρ) * (cw₀.re * (complexToEuc2CLE_A8.symm dv).im + cw₀.im * (complexToEuc2CLE_A8.symm dv).re) * h₀.re
      ring
    congr 1; apply Prod.ext
    · rw [hdw0]
    · ext i; fin_cases i
      · change complexToEuc2CLE_A8 (h₀ * toComplex 0 (dw 1)) 0 =
          mkEuc2 (vp0 0 * h₀.im ^ 2 + vp0 1 * -(h₀.re * h₀.im))
            (vp0 0 * -(h₀.re * h₀.im) + vp0 1 * h₀.re ^ 2) 0
        rw [rodProps_complexToEuc2_apply_0, Complex.mul_re, rodProps_toComplex_re, rodProps_toComplex_im]
        simp only [mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero, mul_zero, zero_sub]
        rw [hdw1]; ring
      · change complexToEuc2CLE_A8 (h₀ * toComplex 0 (dw 1)) 1 =
          mkEuc2 (vp0 0 * h₀.im ^ 2 + vp0 1 * -(h₀.re * h₀.im))
            (vp0 0 * -(h₀.re * h₀.im) + vp0 1 * h₀.re ^ 2) 1
        rw [rodProps_complexToEuc2_apply_1, Complex.mul_im, rodProps_toComplex_re, rodProps_toComplex_im]
        simp only [mkEuc2, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, add_zero]
        rw [hdw1]; ring
  have hHit := hLΨ_inj ((hChain (euc2ProdToEuc4 (0, dv))).trans hEq_L.symm)
  change (euc4ToEuc2Prod (fderiv ℝ (Φ_inv ∘ extMap) z₀ (euc2ProdToEuc4 (0, dv)))).2 = dw
  rw [hHit, euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma p1bStep2_angleLift_near_sphere_of_family
    {d₁ R₁ ρ ρ_th : ℝ} {w : ℤ}
    (hd₁_pos : 0 < d₁) (hd₁_lt1 : d₁ < 1) (h1_lt_R₁ : 1 < R₁)
    (hρ0 : 0 < ρ) (hρth0 : 0 < ρ_th)
    (A : Euc2 → (Euc2 →L[ℝ] Euc2))
    (hA_cd : ContDiffOn ℝ ∞ (fun p : Euc2 × Euc2 => A p.1 p.2)
      ({u : Euc2 | d₁ < ‖u‖ ∧ ‖u‖ < R₁} ×ˢ Set.univ))
    (hA_sph : ∀ u₀ : Euc2, ‖u₀‖ = 1 →
      A u₀ = (ρ_th * ρ) • l4Disk_complexMulCLM (Complex.exp (((p1bStep2_rodNullPhase w u₀ : ℝ) : ℂ) * Complex.I))) :
    ∃ (d_t R_t : ℝ) (θ : Euc2 → ℝ),
      d₁ ≤ d_t ∧ d_t < 1 ∧ 1 < R_t ∧ R_t ≤ R₁ ∧
      (∀ u : Euc2, d_t < ‖u‖ → ‖u‖ < R_t → 0 < LinearMap.det (A u).toLinearMap) ∧
      ContDiffOn ℝ ∞ θ {u : Euc2 | d_t < ‖u‖ ∧ ‖u‖ < R_t} ∧
      (∀ u : Euc2, d_t < ‖u‖ → ‖u‖ < R_t →
        Real.cos (θ u) = A u (euc2BasisFun 0) 0 /
          Real.sqrt ((A u (euc2BasisFun 0) 0) ^ 2 + (A u (euc2BasisFun 0) 1) ^ 2) ∧
        Real.sin (θ u) = A u (euc2BasisFun 0) 1 /
          Real.sqrt ((A u (euc2BasisFun 0) 0) ^ 2 + (A u (euc2BasisFun 0) 1) ^ 2)) := by
  have he0_c : complexToEuc2CLE_A8.symm (euc2BasisFun 0) = 1 := by
    apply Complex.ext
    · change (toComplex (euc2BasisFun 0 0) (euc2BasisFun 0 1)).re = 1
      rw [rodProps_toComplex_re]; simp [euc2BasisFun]
    · change (toComplex (euc2BasisFun 0 0) (euc2BasisFun 0 1)).im = 0
      rw [rodProps_toComplex_im]; simp [euc2BasisFun]
  have he1_c : complexToEuc2CLE_A8.symm (euc2BasisFun 1) = Complex.I := by
    apply Complex.ext
    · change (toComplex (euc2BasisFun 1 0) (euc2BasisFun 1 1)).re = 0
      rw [rodProps_toComplex_re]; simp [euc2BasisFun]
    · change (toComplex (euc2BasisFun 1 0) (euc2BasisFun 1 1)).im = 1
      rw [rodProps_toComplex_im]; simp [euc2BasisFun]
  let Ann1 : Set Euc2 := {u : Euc2 | d₁ < ‖u‖ ∧ ‖u‖ < R₁}
  have hAnn1_o : IsOpen Ann1 :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hCol0_cd : ContDiffOn ℝ ∞ (fun u : Euc2 => A u (euc2BasisFun 0)) Ann1 :=
    hA_cd.comp (contDiffOn_id.prodMk contDiffOn_const) fun u hu => ⟨hu, mem_univ _⟩
  have hCol1_cd : ContDiffOn ℝ ∞ (fun u : Euc2 => A u (euc2BasisFun 1)) Ann1 :=
    hA_cd.comp (contDiffOn_id.prodMk contDiffOn_const) fun u hu => ⟨hu, mem_univ _⟩
  let a0 : Euc2 → ℝ := fun u => A u (euc2BasisFun 0) 0
  let a1 : Euc2 → ℝ := fun u => A u (euc2BasisFun 0) 1
  let b0 : Euc2 → ℝ := fun u => A u (euc2BasisFun 1) 0
  let b1 : Euc2 → ℝ := fun u => A u (euc2BasisFun 1) 1
  have ha0_cd : ContDiffOn ℝ ∞ a0 Ann1 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hCol0_cd
  have ha1_cd : ContDiffOn ℝ ∞ a1 Ann1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hCol0_cd
  have hb0_cd : ContDiffOn ℝ ∞ b0 Ann1 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hCol1_cd
  have hb1_cd : ContDiffOn ℝ ∞ b1 Ann1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hCol1_cd
  have hAnn1_ne : Ann1 ⊆ {u : Euc2 | u ≠ 0} := fun _ hu => norm_pos_iff.mp (hd₁_pos.trans hu.1)
  have hφ_cd : ContDiffOn ℝ ∞ (p1bStep2_rodNullPhase w) Ann1 :=
    (p1bStep2_rodNullPhase_contDiffOn w).mono hAnn1_ne
  let detF : Euc2 → ℝ := fun u => a0 u * b1 u - b0 u * a1 u
  let ipF : Euc2 → ℝ := fun u => a0 u * Real.cos (p1bStep2_rodNullPhase w u) +
    a1 u * Real.sin (p1bStep2_rodNullPhase w u)
  have hdetF_eq (u : Euc2) : detF u = LinearMap.det (A u).toLinearMap := (det_euc2_clm_A8 (A u)).symm
  have hdetF_cont : ContinuousOn detF Ann1 := ((ha0_cd.mul hb1_cd).sub (hb0_cd.mul ha1_cd)).continuousOn
  have hipF_cont : ContinuousOn ipF Ann1 :=
    ((ha0_cd.mul (Real.contDiff_cos.comp_contDiffOn hφ_cd)).add
      (ha1_cd.mul (Real.contDiff_sin.comp_contDiffOn hφ_cd))).continuousOn
  let G_pos : Set Euc2 := (Ann1 ∩ detF ⁻¹' Ioi 0) ∩ (Ann1 ∩ ipF ⁻¹' Ioi 0)
  have hGpos_o : IsOpen G_pos :=
    (hdetF_cont.isOpen_inter_preimage hAnn1_o isOpen_Ioi).inter
      (hipF_cont.isOpen_inter_preimage hAnn1_o isOpen_Ioi)
  have hS1_Gpos : Metric.sphere (0 : Euc2) 1 ⊆ G_pos := by
    intro u hu
    have hun : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have huAnn : u ∈ Ann1 := ⟨by linarith, by linarith⟩
    have hNB := hA_sph u hun
    have hcs : Real.cos (p1bStep2_rodNullPhase w u) ^ 2 + Real.sin (p1bStep2_rodNullPhase w u) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have hval_a0 : a0 u = (ρ_th * ρ) * Real.cos (p1bStep2_rodNullPhase w u) := by
      simp only [a0, hNB, smul_apply, PiLp.smul_apply, smul_eq_mul,
        l4Disk_complexMulCLM_apply, he0_c, mul_one, rodProps_complexToEuc2_apply_0,
        Complex.exp_ofReal_mul_I_re]
    have hval_a1 : a1 u = (ρ_th * ρ) * Real.sin (p1bStep2_rodNullPhase w u) := by
      simp only [a1, hNB, smul_apply, PiLp.smul_apply, smul_eq_mul,
        l4Disk_complexMulCLM_apply, he0_c, mul_one, rodProps_complexToEuc2_apply_1,
        Complex.exp_ofReal_mul_I_im]
    have hval_b0 : b0 u = -((ρ_th * ρ) * Real.sin (p1bStep2_rodNullPhase w u)) := by
      simp only [b0, hNB, smul_apply, PiLp.smul_apply, smul_eq_mul,
        l4Disk_complexMulCLM_apply, he1_c, rodProps_complexToEuc2_apply_0, Complex.mul_I_re,
        Complex.exp_ofReal_mul_I_im]; ring
    have hval_b1 : b1 u = (ρ_th * ρ) * Real.cos (p1bStep2_rodNullPhase w u) := by
      simp only [b1, hNB, smul_apply, PiLp.smul_apply, smul_eq_mul,
        l4Disk_complexMulCLM_apply, he1_c, rodProps_complexToEuc2_apply_1, Complex.mul_I_im,
        Complex.exp_ofReal_mul_I_re]
    have hdet_pos : 0 < detF u := by
      dsimp only [detF]; rw [hval_a0, hval_a1, hval_b0, hval_b1]
      have hsq : (ρ_th * ρ) ^ 2 > 0 := sq_pos_of_pos (mul_pos hρth0 hρ0)
      nlinarith
    have hip_pos : 0 < ipF u := by
      dsimp only [ipF]; rw [hval_a0, hval_a1]
      have hp : 0 < ρ_th * ρ := mul_pos hρth0 hρ0
      nlinarith
    exact ⟨⟨huAnn, hdet_pos⟩, ⟨huAnn, hip_pos⟩⟩
  obtain ⟨η, hη0, hη_sub⟩ := (isCompact_sphere (0 : Euc2) 1).exists_thickening_subset_open hGpos_o hS1_Gpos
  let δ : ℝ := min (η / 2) (min ((1 - d₁) / 2) ((R₁ - 1) / 2))
  have hδ0 : 0 < δ := lt_min (half_pos hη0) (lt_min (by linarith) (by linarith))
  have hδ_eta : δ < η := (min_le_left _ _).trans_lt (half_lt_self hη0)
  have hδ_d1 : δ < 1 - d₁ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hδ_R1 : δ < R₁ - 1 := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  let Ann_t : Set Euc2 := {u : Euc2 | 1 - δ < ‖u‖ ∧ ‖u‖ < 1 + δ}
  have hAnnt_sub : Ann_t ⊆ G_pos := fun u hu => by
    have hup : 0 < ‖u‖ := by linarith only [hd₁_pos, hδ_d1, hu.1]
    let u₀ : Euc2 := ‖u‖⁻¹ • u
    have hu₀_sph : u₀ ∈ Metric.sphere (0 : Euc2) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hup.ne']
    have hdist_lt : dist u u₀ < η := by
      rw [dist_eq_norm]
      have hsub : u - u₀ = (‖u‖ - 1) • u₀ := by
        rw [sub_smul, one_smul]; dsimp only [u₀]; rw [smul_smul, mul_inv_cancel₀ hup.ne', one_smul]
      rw [hsub, norm_smul, mem_sphere_zero_iff_norm.mp hu₀_sph, mul_one, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith only [hu.1, hδ_eta], by linarith only [hu.2, hδ_eta]⟩
    exact hη_sub (Metric.mem_thickening_iff.mpr ⟨u₀, hu₀_sph, hdist_lt⟩)
  have hAnnt_Ann1 : Ann_t ⊆ Ann1 := fun u hu => (hAnnt_sub hu).1.1
  let θ : Euc2 → ℝ := fun u => p1bStep2_rodNullPhase w u +
    Real.arctan ((-(a0 u) * Real.sin (p1bStep2_rodNullPhase w u) + a1 u * Real.cos (p1bStep2_rodNullPhase w u)) /
      (a0 u * Real.cos (p1bStep2_rodNullPhase w u) + a1 u * Real.sin (p1bStep2_rodNullPhase w u)))
  obtain ⟨hθ_cd, hθ_cs⟩ := p1bStep2_angleLift_of_pos_inner (S := Ann_t)
    (ha0_cd.mono hAnnt_Ann1) (ha1_cd.mono hAnnt_Ann1) (hφ_cd.mono hAnnt_Ann1)
    (fun u hu => (hAnnt_sub hu).2.2)
  exact ⟨1 - δ, 1 + δ, θ, by linarith only [hδ_d1], by linarith only [hδ0], by linarith only [hδ0],
    by linarith only [hδ_R1],
    fun u hu1 hu2 => by rw [← hdetF_eq u]; exact (hAnnt_sub ⟨hu1, hu2⟩).1.2,
    hθ_cd, fun u hu1 hu2 => hθ_cs u ⟨hu1, hu2⟩⟩

set_option maxHeartbeats 400000 in
/-- Computes the exact normal block `(ρ_th * ρ) • R_{φ(u)}` at `‖u‖ = 1` (`φ = p1bStep2_rodNullPhase w`)
and extracts an open two-sided collar `{d_t < ‖u‖ < R_t}` with exact `collar_match`, `det A > 0`,
and explicit `C^∞` null-winding angle lift `θ` for any globally smooth `extMap : Euc4 → M` matching
the fiber-scaled Rodrigues splice map near `S¹ × {0}`. -/
theorem p1bStep2_rodSurfaceMap_normalBlock_and_angleLift
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {R6 : ∀ l, P1BDirectRerootedSixLevelRim D H5 l}
    {k : OG.κ} {t : (R6 k).extra.T6.tower.Terminal}
    {w : ℤ} {m : (R6 k).extra.B_tower.Terminal → ScaledDisk → ℤ}
    (hm : m (p1bStep2_terminalStage6Site (R6 k).extra t).1
      (p1bStep2_terminalStage6Site (R6 k).extra t).2.1 = w)
    (TW : P1BStep2TwistedSixLevel D H5 (R6 k) m)
    {O : Set (((R6 k).extra.stage6 (p1bStep2_terminalStage6Site (R6 k).extra t).1).surface.sites.ambientSurface × ℂ)}
    (hO_open : IsOpen O)
    (hO_diffeo : DiffeoOn ((R6 k).extra.stage6 (p1bStep2_terminalStage6Site (R6 k).extra t).1).surface.chart O)
    (hO_W : ((R6 k).extra.stage6 (p1bStep2_terminalStage6Site (R6 k).extra t).1).surface.chart '' O ⊆ (R6 k).extra.T6.W)
    (hZ_O : ((R6 k).extra.stage6 (p1bStep2_terminalStage6Site (R6 k).extra t).1).surface.sites.zeroSection ⊆ O)
    {U_col : Set Euc4} {V_col : Set M} {Φ_inv : M → Euc4}
    {d_c R_c ε_c : ℝ}
    (_hUcol_o : IsOpen U_col) (hVcol_o : IsOpen V_col)
    (hdc0 : 0 < d_c) (hdc1 : d_c < 1) (h1Rc : 1 < R_c) (hεc0 : 0 < ε_c)
    (hAnn_sub_U : {q : Euc4 | d_c < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R_c ∧
      ‖(euc4ToEuc2Prod q).2‖ < ε_c} ⊆ U_col)
    (hΦcol_bij : ∀ q ∈ U_col, Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary
          (p1bStep2_castTerminal TW.tower_eq.symm t)).chart ∘ complexTwoToEuc4CLE_A8.symm) q) ∘
        (TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary
          (p1bStep2_castTerminal TW.tower_eq.symm t)).chart ∘ complexTwoToEuc4CLE_A8.symm)) q))
    (hΦcol_maps : MapsTo
      (TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary
        (p1bStep2_castTerminal TW.tower_eq.symm t)).chart ∘ complexTwoToEuc4CLE_A8.symm) U_col V_col)
    (hΦinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_inv V_col)
    (hΦ_left : ∀ q ∈ U_col, Φ_inv
      ((TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary
        (p1bStep2_castTerminal TW.tower_eq.symm t)).chart ∘ complexTwoToEuc4CLE_A8.symm) q) = q)
    (hΦ_right : ∀ y ∈ V_col,
      (TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary
        (p1bStep2_castTerminal TW.tower_eq.symm t)).chart ∘ complexTwoToEuc4CLE_A8.symm)
        (Φ_inv y) = y)
    {s_a s_b ρ ρ_th r_m R_m : ℝ}
    (hsa0 : 0 < s_a) (hsab : s_a < s_b) (hρ0 : 0 < ρ) (hρth0 : 0 < ρ_th)
    (hrm1 : r_m < 1) (h1Rm : 1 < R_m)
    (extMap : Euc4 → M) (hext_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extMap)
    (hext_rod : ∀ z : Euc4, r_m < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < R_m →
      extMap z = p1bStep2_rodSurfaceMap
        ((R6 k).extra.stage6 (p1bStep2_terminalStage6Site (R6 k).extra t).1).surface
        (R6 k).extra.T6.Φ (p1bStep2_terminalStage6Site (R6 k).extra t).2.1 w s_a s_b ρ
        (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ_th • (euc4ToEuc2Prod z).2))) :
    let t' := p1bStep2_castTerminal TW.tower_eq.symm t
    let Ψ : Euc4 → M := TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary t').chart ∘ complexTwoToEuc4CLE_A8.symm
    ∃ (d_t R_t : ℝ) (θ : Euc2 → ℝ),
      max d_c (max r_m (1 - s_a)) ≤ d_t ∧ d_t < 1 ∧ 1 < R_t ∧ R_t ≤ min R_c R_m ∧
      (∀ u : Euc2, d_t < ‖u‖ → ‖u‖ < R_t →
        extMap (euc2ProdToEuc4 (u, 0)) = Ψ (euc2ProdToEuc4 (u, 0))) ∧
      (∀ u : Euc2, d_t < ‖u‖ → ‖u‖ < R_t →
        0 < LinearMap.det
          (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ extMap) (euc2ProdToEuc4 (u, 0)))).toLinearMap) ∧
      ContDiffOn ℝ ∞ θ {u : Euc2 | d_t < ‖u‖ ∧ ‖u‖ < R_t} ∧
      (∀ u : Euc2, d_t < ‖u‖ → ‖u‖ < R_t →
        let A := normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ extMap) (euc2ProdToEuc4 (u, 0)))
        Real.cos (θ u) = A (euc2BasisFun 0) 0 /
          Real.sqrt ((A (euc2BasisFun 0) 0) ^ 2 + (A (euc2BasisFun 0) 1) ^ 2) ∧
        Real.sin (θ u) = A (euc2BasisFun 0) 1 /
          Real.sqrt ((A (euc2BasisFun 0) 0) ^ 2 + (A (euc2BasisFun 0) 1) ^ 2)) := by
  intro t' Ψ
  let E := (R6 k).extra
  let sp := p1bStep2_terminalStage6Site E t
  let st := E.stage6 sp.1
  let h := TW.h sp.1
  let hh := TW.hh sp.1
  have hgen : h ∘ st.surface.sites.generatingCircle sp.2.1 .second = l4BodyPush_localizedCirclePow w := by
    rw [← hm]; exact TW.h_gen sp.1 sp.2.1 sp.2.2
  have htb_eq : TW.T6_tw.tower.terminalBoundary t' = st.surface.outgoingBoundary (sp.2, .second) := by
    rw [p1bStep2_castTerminal_boundary TW.tower_eq.symm t]
    exact p1bStep2_terminalBoundary_eq_stage6_outgoing E t
  obtain ⟨q_g, s_g, hqg0, _, hsg0, _, hbox_g⟩ :=
    exists_annular_box_of_eventuallyEq_attachingCircle_ST (TW.outlet_germ sp.1 sp.2)
  have hΨ_eq_box : ∀ z : Euc4, 1 - q_g < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < 1 + q_g →
      ‖(euc4ToEuc2Prod z).2‖ < s_g →
      Ψ z = E.T6.Φ (st.surface.chart (swarmNormalGauge h hh
        (st.surface.sites.outletChart sp.2.1 .second 1 (complexTwoToEuc4CLE_A8.symm z)))) := by
    intro z h1 h2 h3
    change TW.T6_tw.Φ ((TW.T6_tw.tower.terminalBoundary t').chart (complexTwoToEuc4CLE_A8.symm z)) = _
    rw [htb_eq]
    exact hbox_g (complexTwoToEuc4CLE_A8.symm z)
      (by simpa [complexTwoToEuc4CLE_A8_symm_apply, complexToEuc2CLE_A8_symm_norm] using h1)
      (by simpa [complexTwoToEuc4CLE_A8_symm_apply, complexToEuc2CLE_A8_symm_norm] using h2)
      (by simpa [complexTwoToEuc4CLE_A8_symm_apply, complexToEuc2CLE_A8_symm_norm] using h3)
  let d₁ : ℝ := max (max d_c (max r_m (1 - s_a))) (1 - q_g / 2)
  let R₁ : ℝ := min (min R_c R_m) (1 + q_g / 2)
  have hd₁_ge_req : max d_c (max r_m (1 - s_a)) ≤ d₁ := le_max_left _ _
  have hR₁_le_req : R₁ ≤ min R_c R_m := min_le_left _ _
  have hd₁_pos : 0 < d₁ := hdc0.trans_le ((le_max_left _ _).trans hd₁_ge_req)
  have hd₁_lt1 : d₁ < 1 := max_lt (max_lt hdc1 (max_lt hrm1 (by linarith))) (by linarith)
  have h1_lt_R₁ : 1 < R₁ := lt_min (lt_min h1Rc h1Rm) (by linarith)
  have hCore_match1 : ∀ u : Euc2, d₁ < ‖u‖ → ‖u‖ < R₁ →
      extMap (euc2ProdToEuc4 (u, 0)) = Ψ (euc2ProdToEuc4 (u, 0)) := by
    intro u h1 h2
    have hr1 : r_m < ‖u‖ := lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_right _ _).trans hd₁_ge_req)) h1
    have hr2 : ‖u‖ < R_m := lt_of_lt_of_le h2 (hR₁_le_req.trans (min_le_right _ _))
    have hsa_u : 1 - s_a ≤ ‖u‖ := ((le_max_right _ _).trans ((le_max_right _ _).trans hd₁_ge_req)).trans h1.le
    have hq1 : 1 - q_g < ‖u‖ := by linarith [le_max_right (max d_c (max r_m (1 - s_a))) (1 - q_g / 2)]
    have hq2 : ‖u‖ < 1 + q_g := by linarith [min_le_right (min R_c R_m) (1 + q_g / 2)]
    rw [hext_rod (euc2ProdToEuc4 (u, 0)) (by simpa using hr1) (by simpa using hr2)]
    rw [hΨ_eq_box (euc2ProdToEuc4 (u, 0)) (by simpa using hq1) (by simpa using hq2) (by simpa using hsg0)]
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero, p1bStep2_rodSurfaceMap]
    rw [p1bStep2_rodBundleMap_core_eq_twisted_of_ge st.surface.sites sp.2.1 w hsab h hh hgen u hsa_u]
    have harg : (complexToEuc2CLE_A8.symm u, (0 : ℂ)) =
        complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (u, 0)) := by
      apply Prod.ext <;> simp [complexTwoToEuc4CLE_A8]
    rw [harg]
  have hNB_at_sphere : ∀ u₀ : Euc2, ‖u₀‖ = 1 →
      normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ extMap) (euc2ProdToEuc4 (u₀, 0))) =
        (ρ_th * ρ) • l4Disk_complexMulCLM (Complex.exp (((p1bStep2_rodNullPhase w u₀ : ℝ) : ℂ) * Complex.I)) :=
    fun u₀ hu₀_n => p1bStep2_rodSurfaceMap_normalBlock_on_sphere hm TW hO_open hO_diffeo hO_W hZ_O
      hVcol_o hdc1 h1Rc hεc0 hAnn_sub_U hΦcol_bij hΦcol_maps hΦinv_cd hΦ_left hΦ_right
      hsa0 hsab hrm1 h1Rm hqg0 hsg0 extMap hext_cd hext_rod hΨ_eq_box u₀ hu₀_n
      (hCore_match1 u₀ (by rw [hu₀_n]; exact hd₁_lt1) (by rw [hu₀_n]; exact h1_lt_R₁))
  let W_H : Set Euc4 := extMap ⁻¹' V_col
  have hWH_o : IsOpen W_H := hVcol_o.preimage hext_cd.continuous
  have hH_cd : ContDiffOn ℝ ∞ (Φ_inv ∘ extMap) W_H :=
    contMDiffOn_iff_contDiffOn.mp (hΦinv_cd.comp hext_cd.contMDiffOn fun _ h => h)
  have hAnn1_WH : ∀ u ∈ {u : Euc2 | d₁ < ‖u‖ ∧ ‖u‖ < R₁}, euc2ProdToEuc4 (u, 0) ∈ W_H := fun u hu => by
    change extMap (euc2ProdToEuc4 (u, 0)) ∈ V_col
    rw [hCore_match1 u hu.1 hu.2]
    exact hΦcol_maps (hAnn_sub_U ⟨by simpa using ((le_max_left _ _).trans hd₁_ge_req).trans_lt hu.1,
      by simpa using hu.2.trans_le (hR₁_le_req.trans (min_le_left _ _)), by simpa using hεc0⟩)
  have hNB_cd : ContDiffOn ℝ ∞
      (fun p : Euc2 × Euc2 =>
        normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ extMap) (euc2ProdToEuc4 (p.1, 0))) p.2)
      ({u : Euc2 | d₁ < ‖u‖ ∧ ‖u‖ < R₁} ×ˢ Set.univ) :=
    l4Disk_contDiffOn_normalBlock_fderiv hWH_o hH_cd hAnn1_WH
  obtain ⟨d_t, R_t, θ, hd1_le, hdt1, h1Rt, hRt_le, hdet, hθ_cd, hθ_cs⟩ :=
    p1bStep2_angleLift_near_sphere_of_family hd₁_pos hd₁_lt1 h1_lt_R₁ hρ0 hρth0
      (fun u => normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ extMap) (euc2ProdToEuc4 (u, 0))))
      hNB_cd hNB_at_sphere
  exact ⟨d_t, R_t, θ, hd₁_ge_req.trans hd1_le, hdt1, h1Rt, hRt_le.trans hR₁_le_req,
    fun u h1 h2 => hCore_match1 u (hd1_le.trans_lt h1) (h2.trans_le hRt_le), hdet, hθ_cd, hθ_cs⟩

end NormalBlockAndAngleLift

/-! ## Section 2 — Exact Finite Simple Transverse Stage-6 Surface Hits -/

section Stage6GoodHits

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 1200000 in
/-- Proves `P1BStep2GoodSurfaceHits orient C_in S Φ_emb` for any restricted cap `C_in` matching
`p1bStep2_rodSurfaceMap` on the outer splice annulus `{r_mid < ‖r_in • u‖ < 1}` and avoiding
`Φ_emb '' S.image` on the untouched inner region and off the localized arc `Icc (3/16) (5/16)`. -/
theorem p1bStep2_rodSurfaceMap_goodSurfaceHits
    (orient : SmoothOrientation4D M) {K_obs : Set M} {b_in : FramedDiskBoundary M K_obs}
    (C_in : SmoothCap4D b_in)
    (S : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    {O : Set (S.sites.ambientSurface × ℂ)} (hO_open : IsOpen O)
    (hO_diffeo : DiffeoOn S.chart O) (hO_W : S.chart '' O ⊆ W_amb)
    (hZ_O : S.sites.zeroSection ⊆ O)
    {p : ScaledDisk} (hp : p ∈ S.sites.sites)
    (w : ℤ) {s_a s_b s_max ρ r_mid r_in : ℝ}
    (hsa0 : 0 < s_a) (hsab : s_a < s_b) (hsa_le : s_a ≤ s_max) (hsmax : s_max < 1 / 4)
    (hrmid_gt : 1 - s_max < r_mid) (hrmid_lt : r_mid < 1 - s_b)
    (hrin_gt : 1 - s_a < r_in) (hrin_lt1 : r_in < 1)
    (hInO_core : ∀ y : Euc2, r_mid < ‖y‖ → ‖y‖ < 1 →
      p1bStep2_rodBundleMap S.sites p w s_a s_b ρ (euc2ProdToEuc4 (y, 0)) ∈ O)
    (hCore_match : ∀ u : Euc2, r_mid < ‖r_in • u‖ → ‖r_in • u‖ < 1 →
      discCoreMap4D C_in.disc u =
        p1bStep2_rodSurfaceMap S Φ_emb p w s_a s_b ρ (euc2ProdToEuc4 (r_in • u, 0)))
    (hInner_clear : ∀ u : ClosedD2, ‖r_in • u.1‖ ≤ 1 - s_b →
      C_in.disc.core u ∉ Φ_emb '' S.image)
    (hInner_disj_rod : ∀ u : ClosedD2, ‖r_in • u.1‖ ≤ r_mid →
      C_in.disc.core u ∉ (fun y : Euc2 =>
        p1bStep2_rodSurfaceMap S Φ_emb p w s_a s_b ρ (euc2ProdToEuc4 (y, 0))) ''
        {y : Euc2 | 1 - s_b ≤ ‖y‖ ∧ ‖y‖ ≤ 1}) :
    P1BStep2GoodSurfaceHits orient C_in S Φ_emb := by
  have hrin0 : 0 < r_in := by linarith
  have hsb_lt_smax : s_b < s_max := by linarith
  have hsb_lt_q : s_b < 1 / 4 := hsb_lt_smax.trans hsmax
  have hImg_sub : S.image ⊆ W_amb := by
    rw [S.image_eq]; exact (image_mono hZ_O).trans hO_W
  -- Helper: characterize hits of `C_in.disc.core u` with `Φ_emb '' S.image`:
  have hHit_char : ∀ u : ClosedD2, C_in.disc.core u ∈ Φ_emb '' S.image →
      let y := r_in • u.1
      let s := 1 - ‖y‖
      let τ := argumentLift 0 (radialDirection (complexToEuc2CLE_A8.symm y))
      1 - s_b < ‖y‖ ∧ ‖y‖ < 1 ∧
      (p1bStep2_rodUnit (Real.cos (2 * π * (w : ℝ) * p1bStep2_rodBeta τ))
        (Real.sin (2 * π * (w : ℝ) * p1bStep2_rodBeta τ))
        (p1bStep2_rodLambda s_a s_b s)).2.1 = 0 ∧
      (p1bStep2_rodUnit (Real.cos (2 * π * (w : ℝ) * p1bStep2_rodBeta τ))
        (Real.sin (2 * π * (w : ℝ) * p1bStep2_rodBeta τ))
        (p1bStep2_rodLambda s_a s_b s)).2.2 = 0 := by
    intro u hu y s τ
    have hy_gt : 1 - s_b < ‖y‖ := by
      by_contra hle; push Not at hle; exact hInner_clear u hle hu
    have hy_lt1 : ‖y‖ < 1 := by
      have h1 : ‖u.1‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
      rw [show y = r_in • u.1 from rfl, norm_smul, Real.norm_of_nonneg hrin0.le]
      nlinarith
    have hy_gt_rmid : r_mid < ‖y‖ := hrmid_lt.trans hy_gt
    have hEq_rod : C_in.disc.core u =
        p1bStep2_rodSurfaceMap S Φ_emb p w s_a s_b ρ (euc2ProdToEuc4 (y, 0)) := by
      rw [← discCoreMap4D_eq_core]; exact hCore_match u.1 hy_gt_rmid hy_lt1
    rw [hEq_rod, p1bStep2_rodSurfaceMap, S.image_eq] at hu
    rcases hu with ⟨_, ⟨z_s, hz_s, rfl⟩, hEq_m⟩
    have hmemO := hInO_core y hy_gt_rmid hy_lt1
    have hEq_ch : S.chart z_s = S.chart (p1bStep2_rodBundleMap S.sites p w s_a s_b ρ (euc2ProdToEuc4 (y, 0))) :=
      hΦ_inj (hO_W ⟨z_s, hZ_O hz_s, rfl⟩) (hO_W ⟨_, hmemO, rfl⟩) hEq_m
    have hEq_b : z_s = p1bStep2_rodBundleMap S.sites p w s_a s_b ρ (euc2ProdToEuc4 (y, 0)) :=
      hO_diffeo.injOn (hZ_O hz_s) hmemO hEq_ch
    have hxi0 : (p1bStep2_rodBundleMap S.sites p w s_a s_b ρ (euc2ProdToEuc4 (y, 0))).2 = 0 := by
      rw [← hEq_b]; exact hz_s.2
    have hc2 : (p1bStep2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (y, 0))).2.1 = 0 := by
      have := congrArg Complex.re hxi0
      simpa [p1bStep2_rodBundleMap, rodProps_toComplex_re] using this
    have hc3 : (p1bStep2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (y, 0))).2.2 = 0 := by
      have := congrArg Complex.im hxi0
      simpa [p1bStep2_rodBundleMap, rodProps_toComplex_im] using this
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have ⟨hcre, hcim⟩ := rodProps_localizedCirclePow_eq_cos_sin w y
    simp only [p1bStep2_rodCoords, euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep2_euc2BallDiffeo_zero,
      map_zero, PiLp.zero_apply, zero_mul, add_zero, hcre, hcim] at hc2 hc3
    exact ⟨hy_gt, hy_lt1, (mul_eq_zero.mp hc2).resolve_left hs_pos.ne',
      (mul_eq_zero.mp hc3).resolve_left hs_pos.ne'⟩
  -- Part 1: Finiteness of `{u : ClosedD2 | C_in.disc.core u ∈ Φ_emb '' S.image}` via `p1bStep2_rod_hits_finite`:
  have hFin : {u : ClosedD2 | C_in.disc.core u ∈ Φ_emb '' S.image}.Finite := by
    let g : ClosedD2 → ℝ × ℝ := fun u =>
      (1 - ‖r_in • u.1‖, argumentLift 0 (radialDirection (complexToEuc2CLE_A8.symm (r_in • u.1))))
    have hg_maps : MapsTo g {u : ClosedD2 | C_in.disc.core u ∈ Φ_emb '' S.image}
        {q : ℝ × ℝ |
          (p1bStep2_rodUnit (Real.cos (2 * π * (w : ℝ) * p1bStep2_rodBeta q.2))
            (Real.sin (2 * π * (w : ℝ) * p1bStep2_rodBeta q.2))
            (p1bStep2_rodLambda s_a s_b q.1)).2.1 = 0 ∧
          (p1bStep2_rodUnit (Real.cos (2 * π * (w : ℝ) * p1bStep2_rodBeta q.2))
            (Real.sin (2 * π * (w : ℝ) * p1bStep2_rodBeta q.2))
            (p1bStep2_rodLambda s_a s_b q.1)).2.2 = 0} := fun u hu =>
      ⟨(hHit_char u hu).2.2.1, (hHit_char u hu).2.2.2⟩
    have hg_inj : InjOn g {u : ClosedD2 | C_in.disc.core u ∈ Φ_emb '' S.image} := by
      intro u₁ _ u₂ _ hEq
      have hnorm : ‖r_in • u₁.1‖ = ‖r_in • u₂.1‖ := by
        have := congrArg Prod.fst hEq; dsimp [g] at this; linarith
      have hrad : radialDirection (complexToEuc2CLE_A8.symm (r_in • u₁.1)) =
          radialDirection (complexToEuc2CLE_A8.symm (r_in • u₂.1)) := by
        have h2 : argumentLift 0 (radialDirection (complexToEuc2CLE_A8.symm (r_in • u₁.1))) =
            argumentLift 0 (radialDirection (complexToEuc2CLE_A8.symm (r_in • u₂.1))) :=
          congrArg Prod.snd hEq
        rw [← circleParam_argumentLift 0 (radialDirection (complexToEuc2CLE_A8.symm (r_in • u₁.1))),
          ← circleParam_argumentLift 0 (radialDirection (complexToEuc2CLE_A8.symm (r_in • u₂.1))), h2]
      have hy_eq : r_in • u₁.1 = r_in • u₂.1 := by
        apply complexToEuc2CLE_A8.symm.injective
        have e1 := scale_radialDirection (complexToEuc2CLE_A8.symm (r_in • u₁.1))
        have e2 := scale_radialDirection (complexToEuc2CLE_A8.symm (r_in • u₂.1))
        rw [← e1, ← e2, complexToEuc2CLE_A8_symm_norm, complexToEuc2CLE_A8_symm_norm, hnorm, hrad]
      exact Subtype.ext (smul_right_injective Euc2 hrin0.ne' hy_eq)
    exact Set.Finite.of_finite_image ((p1bStep2_rod_hits_finite w hsab).subset
      (image_subset_iff.mpr hg_maps)) hg_inj
  -- Part 2: For every hit `u`, prove `OpenD2`, simplicity, `regularInterior`, and nonzero transverse sign!
  refine ⟨hFin, fun u₀ hu₀ => ?_⟩
  set y₀ : Euc2 := r_in • u₀.1
  set s₀ : ℝ := 1 - ‖y₀‖
  set τ₀ : ℝ := argumentLift 0 (radialDirection (complexToEuc2CLE_A8.symm y₀))
  obtain ⟨hy₀_gt, hy₀_lt1, hx₀, hy₀_u⟩ := hHit_char u₀ hu₀
  obtain ⟨hs₀_eq, hτ₀_mem, hw_ne, hcos₀, hsin₀, _⟩ := p1bStep2_rod_hit_props hsab hx₀ hy₀_u
  have hs₀_pos : 0 < s₀ := by dsimp only [s₀, y₀]; rw [hs₀_eq]; linarith
  have hs₀_lt_q : s₀ < 1 / 4 := by dsimp only [s₀, y₀]; rw [hs₀_eq]; linarith
  have hy₀_norm : ‖y₀‖ = 1 - (s_a + s_b) / 2 := by dsimp only [y₀]; linarith [hs₀_eq]
  have hu₀_open : u₀.1 ∈ OpenD2 := by
    rw [mem_ball_zero_iff]
    have h1 : ‖y₀‖ = r_in * ‖u₀.1‖ := by
      rw [show y₀ = r_in • u₀.1 from rfl, norm_smul, Real.norm_of_nonneg hrin0.le]
    nlinarith
  have hSimple : ∀ v : ClosedD2, C_in.disc.core v = C_in.disc.core u₀ → v = u₀ := by
    intro v hv_eq
    have hy₀_gt_rmid : r_mid < ‖y₀‖ := hrmid_lt.trans hy₀_gt
    have hv_gt_rmid : r_mid < ‖r_in • v.1‖ := by
      by_contra hle; push Not at hle
      refine hInner_disj_rod v hle ⟨y₀, ⟨hy₀_gt.le, hy₀_lt1.le⟩, ?_⟩
      dsimp only
      rw [show y₀ = r_in • u₀.1 from rfl, ← hCore_match u₀.1 hy₀_gt_rmid hy₀_lt1, discCoreMap4D_eq_core, ← hv_eq]
    have hv_lt1 : ‖r_in • v.1‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg hrin0.le]
      nlinarith [mem_closedBall_zero_iff.mp v.2]
    have hEq_m : p1bStep2_rodSurfaceMap S Φ_emb p w s_a s_b ρ (euc2ProdToEuc4 (r_in • v.1, 0)) =
        p1bStep2_rodSurfaceMap S Φ_emb p w s_a s_b ρ (euc2ProdToEuc4 (y₀, 0)) := by
      rw [← hCore_match v.1 hv_gt_rmid hv_lt1, ← hCore_match u₀.1 hy₀_gt_rmid hy₀_lt1,
        discCoreMap4D_eq_core, discCoreMap4D_eq_core, hv_eq]
    have hEq_b := hO_diffeo.injOn (hInO_core _ hv_gt_rmid hv_lt1) (hInO_core _ hy₀_gt_rmid hy₀_lt1)
      (hΦ_inj (hO_W ⟨_, hInO_core _ hv_gt_rmid hv_lt1, rfl⟩)
        (hO_W ⟨_, hInO_core _ hy₀_gt_rmid hy₀_lt1, rfl⟩) hEq_m)
    have hy_eq : r_in • v.1 = y₀ :=
      p1bStep2_rodBundleMap_core_injOn S.sites hp w hsa0 hsab hsa_le hsmax
        ⟨hrmid_gt.trans hv_gt_rmid, by linarith⟩ ⟨hrmid_gt.trans hy₀_gt_rmid, by linarith⟩ hEq_b
    exact Subtype.ext (smul_right_injective Euc2 hrin0.ne' hy_eq)
  -- Explicit surface hit point `w₀ = toComplex s₀ τ₀`:
  let w₀ : ℂ := toComplex s₀ τ₀
  have hw₀_open : w₀ ∈ openUnitSquare := by
    simp only [w₀, openUnitSquare, mem_ofPred_eq, rodProps_toComplex_re, rodProps_toComplex_im, mem_Ioo]
    exact ⟨⟨hs₀_pos, by linarith⟩, ⟨by linarith [hτ₀_mem.1], by linarith [hτ₀_mem.2]⟩⟩
  have hw₀_not_punc : w₀ ∉ punctureDisk.parametrize '' closedDisk (1 / 2) := by
    rintro ⟨q, hq, hqw⟩
    have hbd := punctureDisk_coordinate_bounds ((closedDisk_mem.mp hq).trans (by norm_num))
    rw [hqw] at hbd
    simp only [w₀, rodProps_toComplex_re, mem_Icc] at hbd
    linarith [hbd.1]
  have hw₀_dom : w₀ ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2) :=
    ⟨hw₀_open, hw₀_not_punc⟩
  have hw₀_tor : torusParam w₀ = (circleParam s₀, radialDirection (complexToEuc2CLE_A8.symm y₀)) := by
    simp only [torusParam, w₀, rodProps_toComplex_re, rodProps_toComplex_im, τ₀, circleParam_argumentLift]
  have hw₀_src : torusParam w₀ ∈ torusChartSource := by
    rw [hw₀_tor]
    exact puncturedTorus_subset_chart (p1bStep2_torus_mem_puncturedTorus_of_abs_lt
      (abs_lt.mpr ⟨by linarith, by linarith⟩) _)
  have hw₀_reg : S.sites.torusInclusion p (torusParam w₀) ∈ S.sites.regularInterior := by
    have hax : torusParam w₀ ∉ axes := by
      have hav := torusParam_avoids_axes hw₀_open
      rintro (h1 | h2) <;> [exact hav.1 h1; exact hav.2 h2]
    exact (S.sites.torusInclusion_regularInterior hp hw₀_src).mpr hax
  have hc_at_y₀ : p1bStep2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (y₀, 0)) = (s₀, 0, 0) := by
    have hlam : p1bStep2_rodLambda s_a s_b s₀ = 1 / 2 := (p1bStep2_rodLambda_eq_half_iff hsab).mpr hs₀_eq
    have ⟨hcre, hcim⟩ := rodProps_localizedCirclePow_eq_cos_sin w y₀
    simp only [p1bStep2_rodCoords, euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep2_euc2BallDiffeo_zero,
      map_zero, PiLp.zero_apply, zero_mul, add_zero, hcre, hcim]
    change (s₀ * (p1bStep2_rodUnit _ _ (p1bStep2_rodLambda s_a s_b s₀)).1,
      s₀ * (p1bStep2_rodUnit _ _ (p1bStep2_rodLambda s_a s_b s₀)).2.1,
      s₀ * (p1bStep2_rodUnit _ _ (p1bStep2_rodLambda s_a s_b s₀)).2.2) = (s₀, 0, 0)
    rw [hcos₀, hsin₀, hlam, p1bStep2_rodUnit_at_hit]
    simp
  have hPt_eq : Φ_emb (S.parametrization (S.sites.torusInclusion p (torusParam w₀))) = C_in.disc.core u₀ := by
    rw [← discCoreMap4D_eq_core, hCore_match u₀.1 (hrmid_lt.trans hy₀_gt) hy₀_lt1]
    change Φ_emb (S.parametrization (S.sites.torusInclusion p (torusParam w₀))) =
      p1bStep2_rodSurfaceMap S Φ_emb p w s_a s_b ρ (euc2ProdToEuc4 (y₀, 0))
    rw [p1bStep2_rodSurfaceMap, p1bStep2_rodBundleMap, hc_at_y₀, hw₀_tor, FramedSurface.parametrization,
      euc4ToEuc2Prod_euc2ProdToEuc4]
    have htc0 : toComplex 0 0 = 0 := by apply Complex.ext; exact rodProps_toComplex_re 0 0; exact rodProps_toComplex_im 0 0
    rw [htc0]
  have hTor_eq : discCoreMap4D C_in.disc u₀.1 =
      p1bStep2_torusChartMap S Φ_emb p (euc2ProdToEuc4 (complexToEuc2CLE_A8 w₀, 0)) := by
    rw [discCoreMap4D_eq_core, ← hPt_eq]
    simp [p1bStep2_torusChartMap, FramedSurface.parametrization]
  refine ⟨hu₀_open, hSimple, S.sites.torusInclusion p (torusParam w₀), hw₀_reg, hPt_eq, ?_⟩
  rw [p1bStep2_surfaceOrientedSign4D_torus orient S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub
    (discCoreMap4D C_in.disc) u₀.1 hp hw₀_dom hTor_eq, neg_ne_zero]
  rw [manifoldTransverseSign4D_ne_zero_iff_transverse orient hTor_eq]
  -- Prove `IsManifoldTransverseAt 4 (discCoreMap4D C_in.disc) (fun u => torusChartMap (u, 0)) u₀.1 (complexToEuc2CLE_A8 w₀)`:
  intro _
  let β : Euc2 → M := fun u => p1bStep2_torusChartMap S Φ_emb p (euc2ProdToEuc4 (u, 0))
  let q₀ : Euc4 := euc2ProdToEuc4 (complexToEuc2CLE_A8 w₀, 0)
  have hq₀_tor : torusParam (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod q₀).1) ∈ torusChartSource := by
    simpa [q₀] using hw₀_src
  have hq₀_memO : (S.sites.torusInclusion p (torusParam (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod q₀).1)),
      complexToEuc2CLE_A8.symm (euc4ToEuc2Prod q₀).2) ∈ O := by
    refine hZ_O ⟨?_, by simp [q₀]⟩
    simpa [q₀] using hw₀_reg.1.1
  obtain ⟨htcd, htbij⟩ := p1bStep2_torusChartMap_contMDiffAt_and_bij S hW_open hΦ_cd hΦ_reg
    hO_open hO_diffeo hO_W hp hq₀_tor hq₀_memO
  -- Local factorization `discCoreMap4D C_in.disc =ᶠ torusChartMap ∘ L₀` near `u₀.1`:
  have hy₀_ne : y₀ ≠ 0 := norm_pos_iff.mp (by linarith [hrmid_gt.trans (hrmid_lt.trans hy₀_gt)])
  have hrad₀_ne0 : radialDirection (complexToEuc2CLE_A8.symm y₀) ≠ circleParam 0 := by
    intro h0
    have := congrArg (argumentLift 0) h0
    rw [argumentLift_circleParam (by norm_num : (0 : ℝ) ∈ Ico 0 (0 + 1))] at this
    linarith [hτ₀_mem.1]
  let τ : Euc2 → ℝ := fun u => argumentLift 0 (radialDirection (complexToEuc2CLE_A8.symm (r_in • u)))
  let L₀ : Euc2 → Euc4 := fun u =>
    let c := p1bStep2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (r_in • u, 0))
    euc2ProdToEuc4 (mkEuc2 c.1 (τ u), mkEuc2 c.2.1 c.2.2)
  have hL₀_at : L₀ u₀.1 = q₀ := by
    simp only [L₀, q₀, show r_in • u₀.1 = y₀ from rfl, hc_at_y₀]
    congr 1; apply Prod.ext
    · ext i; fin_cases i
      · simp [w₀, rodProps_complexToEuc2_apply_0, mkEuc2]
      · rfl
    · ext i; fin_cases i <;> simp [mkEuc2]
  have hsc_cd : ContDiff ℝ ∞ (fun u : Euc2 => r_in • u) :=
    (r_in • ContinuousLinearMap.id ℝ Euc2).contDiff
  have hτ_cd : ContDiffAt ℝ ∞ τ u₀.1 := by
    have h1 : SmoothAt (fun u : Euc2 => r_in • u) u₀.1 := SmoothAt.of_contDiff hsc_cd
    have h2 : SmoothAt (fun u : Euc2 => radialDirection (complexToEuc2CLE_A8.symm (r_in • u))) u₀.1 :=
      h1.thenComp (p1bStep2_radialDirection_smoothAt_euc (show r_in • u₀.1 ≠ 0 from hy₀_ne))
    exact (h2.thenComp (smoothAt_argumentLift (show radialDirection (complexToEuc2CLE_A8.symm (r_in • u₀.1)) ≠ circleParam 0 from hrad₀_ne0))).contDiffAt
  have hc_cd : ContDiffAt ℝ ∞ (fun u => p1bStep2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (r_in • u, 0))) u₀.1 :=
    ContDiffAt.comp (g := p1bStep2_rodCoords w s_a s_b ρ) (f := fun u : Euc2 => euc2ProdToEuc4 (r_in • u, 0)) u₀.1
      ((p1bStep2_rodCoords_contDiffOn w s_a s_b ρ).contDiffAt
        ((isOpen_ne.preimage (continuous_fst.comp continuous_euc4ToEuc2Prod)).mem_nhds
          (show (euc4ToEuc2Prod (euc2ProdToEuc4 (r_in • u₀.1, 0))).1 ≠ 0 by
            rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hy₀_ne)))
      (contDiff_euc2ProdToEuc4.comp (hsc_cd.prodMk contDiff_const)).contDiffAt
  have hmk_cd : ∀ {f g : Euc2 → ℝ}, ContDiffAt ℝ ∞ f u₀.1 → ContDiffAt ℝ ∞ g u₀.1 →
      ContDiffAt ℝ ∞ (fun u => mkEuc2 (f u) (g u)) u₀.1 := fun hf hg =>
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp u₀.1
      (contDiffAt_pi.mpr fun i => by fin_cases i <;> assumption)
  have hL₀_cd : ContDiffAt ℝ ∞ L₀ u₀.1 :=
    contDiff_euc2ProdToEuc4.contDiffAt.comp u₀.1
      ((hmk_cd (contDiff_fst.contDiffAt.comp u₀.1 hc_cd) hτ_cd).prodMk
        (hmk_cd ((contDiff_fst.comp contDiff_snd).contDiffAt.comp u₀.1 hc_cd)
          ((contDiff_snd.comp contDiff_snd).contDiffAt.comp u₀.1 hc_cd)))
  have hev_α : discCoreMap4D C_in.disc =ᶠ[𝓝 u₀.1] p1bStep2_torusChartMap S Φ_emb p ∘ L₀ := by
    let U_u : Set Euc2 := {u : Euc2 | r_mid < ‖r_in • u‖ ∧ ‖r_in • u‖ < 1}
    have hUu_o : IsOpen U_u :=
      (isOpen_lt continuous_const (continuous_const_smul r_in).norm).inter
        (isOpen_lt (continuous_const_smul r_in).norm continuous_const)
    refine Filter.eventually_of_mem (hUu_o.mem_nhds ⟨hrmid_lt.trans hy₀_gt, hy₀_lt1⟩) fun u hu => ?_
    rw [hCore_match u hu.1 hu.2]
    simp only [Function.comp_apply, p1bStep2_rodSurfaceMap, p1bStep2_rodBundleMap,
      p1bStep2_torusChartMap, L₀, τ, euc4ToEuc2Prod_euc2ProdToEuc4, torusParam,
      rodProps_complexToEuc2_symm_mkEuc2, rodProps_toComplex_re, rodProps_toComplex_im,
      circleParam_argumentLift]
  -- Compute `snd4 ∘ fderiv L₀ u₀.1` via `G_hit ∘ polar` and prove it is surjective!
  let snd4 : Euc4 →L[ℝ] Euc2 :=
    (ContinuousLinearMap.snd ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap
  let fst4 : Euc4 →L[ℝ] Euc2 :=
    (ContinuousLinearMap.fst ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap
  let inl4 : Euc2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLE_A8.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ Euc2 Euc2)
  have hSnd_surj : Surjective (snd4.comp (fderiv ℝ L₀ u₀.1)) := by
    let polar : Euc2 → ℝ × ℝ := fun u => (1 - ‖r_in • u‖, τ u)
    let G_hit : ℝ × ℝ → ℝ × ℝ := fun q =>
      let u := p1bStep2_rodUnit (Real.cos (2 * π * (w : ℝ) * p1bStep2_rodBeta q.2))
        (Real.sin (2 * π * (w : ℝ) * p1bStep2_rodBeta q.2))
        (p1bStep2_rodLambda s_a s_b q.1)
      (q.1 * u.2.1, q.1 * u.2.2)
    let pairToFin2 : (ℝ × ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun q => ![q.1, q.2]
        invFun := fun f => (f 0, f 1)
        left_inv := fun _ => rfl
        right_inv := fun f => by ext i; fin_cases i <;> rfl
        map_add' := fun _ _ => by ext i; fin_cases i <;> simp
        map_smul' := fun _ _ => by ext i; fin_cases i <;> simp
        continuous_toFun := continuous_pi fun i => by
          fin_cases i
          · exact continuous_fst
          · exact continuous_snd
        continuous_invFun := (continuous_apply 0).prodMk (continuous_apply 1) }
    let pairToEuc2 : (ℝ × ℝ) ≃L[ℝ] Euc2 :=
      pairToFin2.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm
    have hpol_cd : ContDiffAt ℝ ∞ polar u₀.1 :=
      (contDiffAt_const.sub ((contDiffAt_id.norm ℝ (show r_in • u₀.1 ≠ 0 from hy₀_ne)).comp u₀.1
        hsc_cd.contDiffAt)).prodMk hτ_cd
    have hpol_diff : DifferentiableAt ℝ polar u₀.1 := hpol_cd.differentiableAt (by simp)
    obtain ⟨a_g, b_g, ha_g, hb_g, hG_fd⟩ := p1bStep2_rod_hit_normal_hasFDerivAt hsa0 hsab hx₀ hy₀_u
    have hpol_at : polar u₀.1 = (s₀, τ₀) := rfl
    have hEq_snd : snd4 ∘ L₀ = fun u => pairToEuc2 (G_hit (polar u)) := by
      funext u
      have ⟨hcre, hcim⟩ := rodProps_localizedCirclePow_eq_cos_sin w (r_in • u)
      simp only [Function.comp_apply, snd4, L₀, euc4ToEuc2Prod_euc2ProdToEuc4,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
        p1bStep2_rodCoords, p1bStep2_euc2BallDiffeo_zero, map_zero, PiLp.zero_apply,
        zero_mul, add_zero, hcre, hcim, pairToEuc2, G_hit, polar, τ]
      rfl
    have hfd_snd : snd4.comp (fderiv ℝ L₀ u₀.1) =
        pairToEuc2.toContinuousLinearMap.comp
          (((a_g • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (b_g • ContinuousLinearMap.snd ℝ ℝ ℝ)).comp
            (fderiv ℝ polar u₀.1)) := by
      have h1 := snd4.hasFDerivAt.comp u₀.1 (hL₀_cd.differentiableAt (by simp)).hasFDerivAt
      have h2 := pairToEuc2.hasFDerivAt.comp u₀.1 ((hpol_at ▸ hG_fd).comp u₀.1 hpol_diff.hasFDerivAt)
      rw [hEq_snd] at h1
      exact h1.unique h2
    rw [hfd_snd]
    -- Show `fderiv ℝ polar u₀.1` is surjective by evaluating along radial and angular 1D curves:
    have hpol_surj : Surjective (fderiv ℝ polar u₀.1) := by
      set z_y : ℂ := complexToEuc2CLE_A8.symm y₀
      have hzy_ne : z_y ≠ 0 := fun h0 => hy₀_ne (by simpa [z_y] using congrArg complexToEuc2CLE_A8 h0)
      have hrad_pos : ∀ {c : ℝ}, 0 < c → radialDirection (c • z_y) = radialDirection z_y := fun {c} hc => by
        apply Subtype.ext
        rw [radialDirection_val (smul_ne_zero hc.ne' hzy_ne), radialDirection_val hzy_ne,
          norm_smul, Real.norm_of_nonneg hc.le, mul_inv, smul_smul]
        congr 1; field_simp [hc.ne']
      -- Radial curve `t ↦ (1 + t) • u₀.1` gives `(-‖y₀‖, 0)`:
      have hv1 : fderiv ℝ polar u₀.1 u₀.1 = (-‖y₀‖, 0) := by
        have hg : HasDerivAt (fun t : ℝ => u₀.1 + t • u₀.1) u₀.1 0 :=
          ((hasDerivAt_const (0 : ℝ) u₀.1).add ((hasDerivAt_id (0 : ℝ)).smul_const u₀.1)).congr_deriv (by simp)
        have hpt0 : u₀.1 + (0 : ℝ) • u₀.1 = u₀.1 := by simp
        have h1 := (hpt0.symm ▸ hpol_diff.hasFDerivAt).comp_hasDerivAt 0 hg
        rw [hpt0] at h1
        have hev : (fun t : ℝ => polar (u₀.1 + t • u₀.1)) =ᶠ[𝓝 (0 : ℝ)] fun t => (1 - (1 + t) * ‖y₀‖, τ₀) :=
          Filter.eventually_of_mem (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)) fun t (ht : -1 < t) => by
            have hu_eq : r_in • (u₀.1 + t • u₀.1) = (1 + t) • y₀ := by
              rw [smul_add, add_smul, one_smul, smul_comm]
            have hnorm : ‖r_in • (u₀.1 + t • u₀.1)‖ = (1 + t) * ‖y₀‖ := by
              rw [hu_eq, norm_smul, Real.norm_of_nonneg (by linarith)]
            have hrad : radialDirection (complexToEuc2CLE_A8.symm (r_in • (u₀.1 + t • u₀.1))) =
                radialDirection z_y := by
              rw [hu_eq, map_smul]; exact hrad_pos (by linarith)
            exact Prod.ext (by dsimp only [polar]; rw [hnorm]) (by dsimp only [polar, τ]; rw [hrad])
        have h2 : HasDerivAt (fun t : ℝ => (1 - (1 + t) * ‖y₀‖, τ₀)) (-‖y₀‖, 0) 0 := by
          have hd1 : HasDerivAt (fun t : ℝ => 1 - (1 + t) * ‖y₀‖) (-‖y₀‖) 0 :=
            ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
              (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ))).mul_const ‖y₀‖)).congr_deriv (by ring)
          exact hd1.prodMk (hasDerivAt_const 0 τ₀)
        exact h1.unique (h2.congr_of_eventuallyEq hev)
      -- Angular curve `t ↦ r_in⁻¹ • complexToEuc2CLE_A8 (exp(2πi t) * z_y)` gives `(0, 1)`:
      let γ_θ : ℝ → Euc2 := fun t =>
        r_in⁻¹ • complexToEuc2CLE_A8 (Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) * z_y)
      have hγ0 : γ_θ 0 = u₀.1 := by
        simp only [γ_θ, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, z_y,
          complexToEuc2CLE_A8.apply_symm_apply, y₀, smul_smul, inv_mul_cancel₀ hrin0.ne', one_smul]
      let e_θ : Euc2 := r_in⁻¹ • complexToEuc2CLE_A8 ((2 * π) • (Complex.I * z_y))
      have hγ_d : HasDerivAt γ_θ e_θ 0 := by
        have hexp : HasDerivAt (fun t : ℝ => Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I))
            (((2 * π : ℝ) : ℂ) * Complex.I) 0 := by
          have hlin := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * π)).ofReal_comp.mul_const Complex.I
          simpa using hlin.cexp
        have hmul : HasDerivAt (fun t : ℝ => Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) * z_y)
            ((2 * π) • (Complex.I * z_y)) 0 :=
          (hexp.mul_const z_y).congr_deriv (by rw [Complex.real_smul]; ring)
        exact ((r_in⁻¹ • complexToEuc2CLE_A8.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt 0 hmul)
      have hv2 : fderiv ℝ polar u₀.1 e_θ = (0, 1) := by
        have h1 := (hγ0.symm ▸ hpol_diff.hasFDerivAt).comp_hasDerivAt 0 hγ_d
        rw [hγ0] at h1
        have hδt : 0 < min (τ₀ - 0) (1 - τ₀) := lt_min (by linarith [hτ₀_mem.1]) (by linarith [hτ₀_mem.2])
        have hev : (fun t : ℝ => polar (γ_θ t)) =ᶠ[𝓝 (0 : ℝ)] fun t => (s₀, τ₀ + t) := by
          refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδt) fun t ht => ?_
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
          have hlo : 0 ≤ τ₀ + t := by linarith [min_le_left (τ₀ - 0) (1 - τ₀)]
          have hhi : τ₀ + t < 0 + 1 := by linarith [min_le_right (τ₀ - 0) (1 - τ₀)]
          have hru : r_in • γ_θ t = complexToEuc2CLE_A8 (Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) * z_y) := by
            simp [γ_θ, smul_smul, mul_inv_cancel₀ hrin0.ne']
          have hexp_n : ‖Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I)‖ = 1 :=
            Complex.norm_exp_ofReal_mul_I _
          have hnorm : ‖r_in • γ_θ t‖ = ‖y₀‖ := by
            rw [hru, complexToEuc2CLE_A8_norm, norm_mul, hexp_n, one_mul, complexToEuc2CLE_A8_symm_norm]
          have hrad : radialDirection (complexToEuc2CLE_A8.symm (r_in • γ_θ t)) = circleParam (τ₀ + t) := by
            apply Subtype.ext
            rw [hru, complexToEuc2CLE_A8.symm_apply_apply,
              radialDirection_val (mul_ne_zero (Complex.exp_ne_zero _) hzy_ne), norm_mul, hexp_n, one_mul,
              circleParam_add, mul_comm (circleParam τ₀)]
            change ‖z_y‖⁻¹ • (Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) * z_y) =
              (circleParam t).val * (circleParam τ₀).val
            rw [p1bStep2_circleParam_val, circleParam_argumentLift, radialDirection_val hzy_ne, mul_smul_comm]
          exact Prod.ext (by dsimp only [polar, s₀]; rw [hnorm])
            (by dsimp only [polar, τ]; rw [hrad, argumentLift_circleParam ⟨hlo, hhi⟩])
        have h2 : HasDerivAt (fun t : ℝ => (s₀, τ₀ + t)) (0, 1) 0 :=
          (hasDerivAt_const (0 : ℝ) s₀).prodMk (((hasDerivAt_const (0 : ℝ) τ₀).add (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring))
        exact h1.unique (h2.congr_of_eventuallyEq hev)
      intro ⟨x, y⟩
      have hyn : ‖y₀‖ ≠ 0 := norm_ne_zero_iff.mpr hy₀_ne
      refine ⟨(-(x / ‖y₀‖)) • u₀.1 + y • e_θ, ?_⟩
      rw [map_add, map_smul, map_smul, hv1, hv2]
      apply Prod.ext
      · simp; field_simp [hyn]
      · simp
    have hdiag_surj : Surjective ((a_g • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (b_g • ContinuousLinearMap.snd ℝ ℝ ℝ)) :=
      fun ⟨x, y⟩ => ⟨(x / a_g, y / b_g), by
        apply Prod.ext
        · simp [mul_div_cancel₀ _ ha_g]
        · simp [mul_div_cancel₀ _ hb_g]⟩
    exact pairToEuc2.surjective.comp (hdiag_surj.comp hpol_surj)
  -- Assemble `range (fderiv (e ∘ α) u₀.1) ⊔ range (fderiv (e ∘ β) y₀) = ⊤`:
  let e := chartAt Euc4 (discCoreMap4D C_in.disc u₀.1)
  have hdt : DifferentiableAt ℝ (e ∘ p1bStep2_torusChartMap S Φ_emb p) q₀ := by
    change DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D C_in.disc u₀.1) ∘ p1bStep2_torusChartMap S Φ_emb p) q₀
    rw [hTor_eq]
    exact (contMDiffAt_iff_contDiffAt.mp
      ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
        (mem_chart_source Euc4 _))).comp _ htcd)).differentiableAt (by simp)
  have htbij' : Function.Bijective (fderiv ℝ (e ∘ p1bStep2_torusChartMap S Φ_emb p) q₀) := by
    change Function.Bijective (fderiv ℝ (chartAt Euc4 (discCoreMap4D C_in.disc u₀.1) ∘ p1bStep2_torusChartMap S Φ_emb p) q₀)
    rw [hTor_eq]; exact htbij
  have hfd_α : fderiv ℝ (e ∘ discCoreMap4D C_in.disc) u₀.1 =
      (fderiv ℝ (e ∘ p1bStep2_torusChartMap S Φ_emb p) q₀).comp (fderiv ℝ L₀ u₀.1) := by
    have h1 := (hL₀_at ▸ hdt.hasFDerivAt).comp u₀.1 (hL₀_cd.differentiableAt (by simp)).hasFDerivAt
    rw [hL₀_at] at h1
    exact (hev_α.fun_comp e).fderiv_eq.trans h1.fderiv
  have hfd_β : fderiv ℝ (e ∘ β) (complexToEuc2CLE_A8 w₀) =
      (fderiv ℝ (e ∘ p1bStep2_torusChartMap S Φ_emb p) q₀).comp inl4 := by
    have h1 := hdt.hasFDerivAt.comp (complexToEuc2CLE_A8 w₀) inl4.hasFDerivAt
    exact h1.fderiv
  rw [eq_top_iff]; intro v _
  obtain ⟨q, rfl⟩ := htbij'.2 v
  obtain ⟨x, hx⟩ := hSnd_surj (snd4 q)
  let y : Euc2 := fst4 q - fst4 (fderiv ℝ L₀ u₀.1 x)
  have hsum : fderiv ℝ L₀ u₀.1 x + inl4 y = q := by
    apply euc2ProdToEuc4CLE_A8.symm.injective
    apply Prod.ext
    · change fst4 (fderiv ℝ L₀ u₀.1 x + inl4 y) = fst4 q
      rw [map_add]; simp [y, fst4, inl4]
    · change snd4 (fderiv ℝ L₀ u₀.1 x + inl4 y) = snd4 q
      rw [map_add]; simp [snd4, inl4]; exact hx
  rw [← hsum, map_add]
  refine Submodule.add_mem_sup ?_ ?_
  · exact ⟨x, by change (fderiv ℝ (e ∘ discCoreMap4D C_in.disc) u₀.1) x = _; rw [hfd_α]; rfl⟩
  · exact ⟨y, by change (fderiv ℝ (e ∘ β) (complexToEuc2CLE_A8 w₀)) y = _; rw [hfd_β]; rfl⟩

end Stage6GoodHits

#print axioms p1bStep2_rodSurfaceMap_normalBlock_and_angleLift
#print axioms p1bStep2_rodSurfaceMap_goodSurfaceHits

end Poincare4DModern.Core
