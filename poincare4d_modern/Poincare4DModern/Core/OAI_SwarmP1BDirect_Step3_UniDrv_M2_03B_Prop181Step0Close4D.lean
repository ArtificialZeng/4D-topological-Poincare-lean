import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDrv_M2_03A_Stage1ChildLift4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_03B_CoreAvoidExtTMinus4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_05A_Height4ContractAndBaseRest4D

/-!
# Pillar 1B Direct V2 Step 3A — Unconditional BKKPR Prop. 18.1 Step 0 Closure
(`OAI_SwarmP1BDirect_Step3_UniDrv_M2_03B_Prop181Step0Close4D`)

Unconditionally closes **BKKPR Proposition 18.1 Step 0 (`P1BStep3Prop181_Step0_PrecontractDuals`)**:
1. **`p1bStep3_uniDrv_build_stage2_dualSphere`**: for any collar+`L`-shrunk `C1`, `S0`, `k : OG.κ`,
   and Stage-1 outlet `i₁ : (S0.dec k).r₁.Outlet`, builds a balanced Stage-2 immersed dual 2-sphere
   `S_raw k i₁ : P1BStep3Stage2DualSphere (C1.T6 k) (S0.dec k) i₁` inside mixed-chain radius `(1, 4)`
   avoiding ALL foreign `(C1.T6 l).baseCarrier`, ALL `(S0.cap7_gp l t).core` and `(dec.h₂ i₁' i₂).support`
   on `mvfClosedCarrier`, and ALL `(-)`-side Stage-2 children `(dec.h₂ l j₁ i₂⁻).support` on
   `closedCarrier`!
2. **`p1bStep3_uniDrv_prop181_step0_uncond`**: wires `p1bStep3_uniDrv_build_stage2_dualSphere` into
   compiled `routeB_prop181_step0_of_Sraw` (`RouteB_04A`) to export literal
   **`P1BStep3Prop181_Step0_PrecontractDuals`** unconditionally!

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

section Prop181Step0Close

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Every point of the FULL framing range `range (S0.cap7_gp k t).disc.disc.framing` lies within
mixed-chain radius `(1, 1)` of `anchor k`. -/
private lemma uniDrv_cap7_framing_mixedChain_1_1
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (S0 : P1BStep3Stage0Data C1) (k : OG.κ) (t : (C1.T6 k).tower.Terminal)
    {x : M} (hx : x ∈ Set.range (S0.cap7_gp k t).disc.disc.framing) :
    P1BStep3MixedChain r ε 1 1 x ((C1.T6 k).collar.collarMap p1bStep3_t6_anchorCollarPt) := by
  let z1 : BoundaryS1 := ⟨WithLp.toLp 2 ![(1 : ℝ), 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp⟩
  let p1 : complexTwoSpace := (complexToEuc2CLE_A8.symm z1.1, 0)
  have hp1_att : p1 ∈ attachingCircle := attachingCircle_iff.mpr
    ⟨by simp [p1, complexToEuc2CLE_A8_symm_norm, mem_sphere_zero_iff_norm.mp z1.2], rfl⟩
  have hp1_euc : complexTwoToEuc4CLE_A8 p1 =
      handleToEuc4 (boundaryS1ToD2 z1, ⟨0, mem_closedBall_self zero_le_one⟩) := by
    simp [p1, boundaryS1ToD2, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
  let y_bdy : M := (S0.cap7_gp k t).disc.disc.core (boundaryS1ToD2 z1)
  have hyb_fr : y_bdy ∈ Set.range (S0.cap7_gp k t).disc.disc.framing :=
    (S0.cap7_gp k t).disc.disc.range_core_subset (mem_range_self _)
  have hyb_U : y_bdy ∈ H5.U k := by
    have hcol := (S0.cap7_gp k t).collar.self_of_nhdsSet hp1_att
    change (C1.T6 k).Φ (((C1.T6 k).tower.terminalBoundary t).chart p1) =
      (S0.cap7_gp k t).disc.disc.extMap (complexTwoToEuc4CLE_A8 p1) at hcol
    rw [hp1_euc, (S0.cap7_gp k t).disc.disc.extMap_eq] at hcol
    rw [show y_bdy = (C1.T6 k).Φ (((C1.T6 k).tower.terminalBoundary t).chart p1) from hcol.symm]
    exact (C1.T6 k).image_sub
      ⟨_, (C1.T6 k).base_sub (Or.inl ((C1.T6 k).tower.outlet_subset t ⟨p1, hp1_att, rfl⟩)), rfl⟩
  exact p1bStep3_mixedChain_trans
    (p1bStep3_mixedChain_singleEps (S0.cap7_small k t x hx y_bdy hyb_fr)
      (S0.cap7_small k t y_bdy hyb_fr x hx))
    (p1bStep3_mixedChain_of_mem_H5U (C1.T6 k) hyb_U)

omit [SecondCountableTopology M] in
/-- For a framing-bijective `CInfFramedDisc b_F`, the open product `ball 0 r_hit ×ˢ OpenD2` has an
open image in `M`! -/
private lemma uniDrv_cinfFramedDisc_open_subimage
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
      refine ⟨complexTwoToEuc4CLE_A8.symm (handleToEuc4 p), ?_, ?_⟩
      · change handleToEuc4 p ∈ U_euc
        simpa [U_euc, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using And.intro h1 h2
      · simp [F.extMap_eq]
    · rintro ⟨q, hq, rfl⟩
      have h1 : (euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 q)).1 ∈ ball (0 : Euc2) r_hit := hq.1
      have h2 : (euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 q)).2 ∈ OpenD2 := hq.2
      let p : StandardHandle :=
        (⟨(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 q)).1, mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp h1).le.trans hr1)⟩,
         ⟨(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 q)).2, ball_subset_closedBall h2⟩)
      refine ⟨p, ⟨h1, h2⟩, ?_⟩
      rw [← F.extMap_eq p]
      exact congrArg F.extMap (by simp [p, handleToEuc4])
  rw [hImg_eq]
  refine p1bStep3_open_image_of_contMDiff_bij hUc_o
    (F.contMDiff_extMap.comp complexTwoToEuc4CLE_A8.contDiff.contMDiff).contMDiffOn
    (fun q hq => ?_) hUc_o Subset.rfl
  have h1 : (euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 q)).1 ∈ ball (0 : Euc2) r_hit := hq.1
  have h2 : (euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 q)).2 ∈ OpenD2 := hq.2
  let p : StandardHandle :=
    (⟨(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 q)).1, mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp h1).le.trans hr1)⟩,
     ⟨(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 q)).2, ball_subset_closedBall h2⟩)
  have hpeq : handleToEuc4 p = complexTwoToEuc4CLE_A8 q := by
    simp [p, handleToEuc4]
  have hdiff_F : DifferentiableAt ℝ (chartAt Euc4 (F.extMap (complexTwoToEuc4CLE_A8 q)) ∘ F.extMap)
      (complexTwoToEuc4CLE_A8 q) := by
    have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F.extMap (complexTwoToEuc4CLE_A8 q)))
        (F.extMap (complexTwoToEuc4CLE_A8 q)) :=
      contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
    exact (contMDiffAt_iff_contDiffAt.mp (hch.comp _ F.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
  change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F.extMap (complexTwoToEuc4CLE_A8 q)) ∘ F.extMap) ∘
    complexTwoToEuc4CLE_A8) q)
  rw [fderiv_comp q hdiff_F complexTwoToEuc4CLE_A8.differentiableAt, complexTwoToEuc4CLE_A8.fderiv]
  exact (hpeq ▸ hF_bij p).comp complexTwoToEuc4CLE_A8.bijective

set_option maxHeartbeats 800000 in
omit [SecondCountableTopology M] in
/-- Projects `K_proj` inside `S₁.toThickened.thickening` and proves it is disjoint from `Φ '' r₁_surf.image`
(every point of `K_proj` lies on normal radius `ρ_tor > 0` in the surface tube). -/
private lemma uniDrv_step0_Kproj_sub_and_disj_r1
    (r₁_surf : FramedSurface) {W_k : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hΦ_inj : InjOn Φ W_k)
    {e_r1 : OpenPartialHomeomorph (r₁_surf.sites.ambientSurface × ℂ) complexTwoSpace}
    {U_surf1 : Set r₁_surf.sites.ambientSurface} {ρ_tube1 : ℝ}
    (he_eq1 : (e_r1 : _ → _) = r₁_surf.chart)
    (hsurf1_sub : r₁_surf.sites.surface ⊆ U_surf1)
    (hρt1_pos : 0 < ρ_tube1)
    (htube1_sub : U_surf1 ×ˢ ball (0 : ℂ) ρ_tube1 ⊆ e_r1.source ∩ r₁_surf.chart ⁻¹' W_k)
    (p_j : r₁_surf.sites.sites) (f_tgt : TorusFactor)
    {K_obs : Set M} {b₁ b₁' : FramedDiskBoundary M K_obs}
    (S₁ : SmoothModelSurfaceStage4D b₁) (j : Fin S₁.toThickened.genus)
    (S₁' : SmoothModelSurfaceStage4D b₁') (j' : Fin S₁'.toThickened.genus)
    (hS1'_thick : S₁'.toThickened.thickening = S₁.toThickened.thickening)
    (hS1'_torMap : ∀ (θ φ wv : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 → ‖wv‖ ≤ 1 →
      S₁'.torusMap j' (torusThickMap θ φ wv) =
        match f_tgt with
        | .first => S₁.torusMap j (torusThickMap φ θ (-wv))
        | .second => S₁.torusMap j (torusThickMap θ φ wv))
    {ρ_tor : ℝ} (hρtor_pos : 0 < ρ_tor) (hρtor_le : ρ_tor ≤ 1 / (16 * Real.pi)) (hρtor_t1 : ρ_tor < ρ_tube1)
    (hS1_torEq : ∀ z : Euc4, S₁.torusMap j z =
      Φ (r₁_surf.chart (Prod.map (r₁_surf.sites.torusInclusion p_j.1) id
        (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor 1 z))))
    {α_ext ρ_ext : ℝ} (hαext0 : 0 < α_ext) (hαext16 : α_ext ≤ 1 / 16)
    (hρext0 : 0 < ρ_ext) (hρext_sin : ρ_ext ≤ Real.sin α_ext / 8) (hρext32 : ρ_ext ≤ 1 / 32) :
    (S₁'.torusMap j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α_ext ρ_ext) ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ⊆ S₁.toThickened.thickening) ∧
    Disjoint (Φ '' r₁_surf.image)
      (S₁'.torusMap j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α_ext ρ_ext) ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) := by
  let lam_tor : ℝ := 2 * Real.pi * ρ_tor
  have hlam0 : 0 < lam_tor := by positivity
  have hlam1 : lam_tor ≤ 1 := by
    dsimp only [lam_tor]
    have h1 : 2 * Real.pi * ρ_tor ≤ 2 * Real.pi * (1 / (16 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hρtor_le (by positivity)
    have h2 : 2 * Real.pi * (1 / (16 * Real.pi)) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
    linarith
  have hPunc : ∀ (z : Euc4), 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      let u := (euc4ToEuc2Prod z).1; let v := (euc4ToEuc2Prod z).2
      let θ : Euc2 := ‖u‖⁻¹ • u
      let φ_a : ℝ := (1 / 8 : ℝ) * (2 * (‖u‖ - 1)) * (Real.sin α_ext + ρ_ext * v 1)
      let φ : Euc2 := rotAngle2D φ_a torusAntiE0
      let wv : Euc2 := rotAngle2D (Real.pi * (1 - 2 * (‖u‖ - 1)) - (1 / 8 : ℝ) * ρ_ext * v 0) torusBaseE0
      ‖θ‖ = 1 ∧ ‖φ‖ = 1 ∧ ‖wv‖ = 1 ∧
      (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 := by
    intro z h1 h2 h3 u v θ φ_a φ wv
    have hθ1 : ‖θ‖ = 1 := by
      dsimp [θ]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)]
    have hφ1 : ‖φ‖ = 1 := by dsimp [φ]; rw [norm_rotAngle2D, norm_torusAntiE0]
    have hwv1 : ‖wv‖ = 1 := by dsimp [wv]; rw [norm_rotAngle2D, norm_torusBaseE0]
    have hφ_bd : |φ_a| ≤ 1 / 8 := by
      have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans h3
      have hsin : |Real.sin α_ext| ≤ 1 / 16 := Real.abs_sin_le_abs.trans (by rw [abs_of_pos hαext0]; exact hαext16)
      have h2u : |2 * (‖u‖ - 1)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hsum : |Real.sin α_ext + ρ_ext * v 1| ≤ 1 := by
        calc |Real.sin α_ext + ρ_ext * v 1| ≤ |Real.sin α_ext| + |ρ_ext * v 1| := abs_add_le _ _
          _ ≤ 1 / 16 + (1 / 32) * 1 := by
              rw [abs_mul, abs_of_pos hρext0]
              nlinarith only [hsin, hv1, hρext0, hρext32, abs_nonneg (v 1)]
          _ ≤ 1 := by norm_num
      dsimp only [φ_a]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
      nlinarith only [h2u, hsum, abs_nonneg (2 * (‖u‖ - 1)), abs_nonneg (Real.sin α_ext + ρ_ext * v 1)]
    have hcos : 1 / 2 ≤ Real.cos φ_a := by
      have hc1 := Real.one_sub_sq_div_two_le_cos (x := φ_a)
      have hsqa : φ_a ^ 2 ≤ (1 / 8) ^ 2 := by rw [← sq_abs]; nlinarith only [hφ_bd, abs_nonneg φ_a]
      linarith only [hc1, hsqa]
    have hsq : ‖φ - torusBaseE0‖ ^ 2 = 2 + 2 * Real.cos φ_a := by
      rw [euc2_norm_sq_expand]
      simp only [φ, rotAngle2D, torusAntiE0, torusBaseE0, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, mul_neg, mul_one, add_zero, sub_zero]
      have := Real.cos_sq_add_sin_sq φ_a; linear_combination this
    exact ⟨hθ1, hφ1, hwv1, by nlinarith only [hcos, hsq, sq_nonneg ‖θ - torusBaseE0‖]⟩
  constructor
  · rintro _ ⟨w, ⟨z, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩
    rw [← hS1'_thick, S₁'.thickening_eq]; right; refine mem_iUnion.mpr ⟨j', _, ?_, rfl⟩
    rw [Function.comp_apply, p1bStep3A_extRadUnitProj_modelLinkingAnnulus4D hαext0 hαext16 hρext0 hρext_sin h1 h2 h3]
    obtain ⟨hθ1, hφ1, hwv1, hq_pt⟩ := hPunc z h1 h2 h3
    exact ⟨((⟨_, mem_sphere_zero_iff_norm.mpr hθ1⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hφ1⟩),
      ⟨_, mem_closedBall_zero_iff.mpr hwv1.le⟩), ⟨hq_pt, trivial⟩, rfl⟩
  · rw [Set.disjoint_left]; rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩ ⟨w, ⟨z, ⟨h1, h2, h3⟩, rfl⟩, hEq⟩
    rw [Function.comp_apply, p1bStep3A_extRadUnitProj_modelLinkingAnnulus4D hαext0 hαext16 hρext0 hρext_sin h1 h2 h3] at hEq
    obtain ⟨hθ1, hφ1, hwv1, hq_pt⟩ := hPunc z h1 h2 h3
    set u := (euc4ToEuc2Prod z).1; set v := (euc4ToEuc2Prod z).2
    set θ : Euc2 := ‖u‖⁻¹ • u
    set φ : Euc2 := rotAngle2D ((1 / 8 : ℝ) * (2 * (‖u‖ - 1)) * (Real.sin α_ext + ρ_ext * v 1)) torusAntiE0
    set wv : Euc2 := rotAngle2D (Real.pi * (1 - 2 * (‖u‖ - 1)) - (1 / 8 : ℝ) * ρ_ext * v 0) torusBaseE0
    have hS1_eq : ∃ (t : twoTorus) (wc : ℂ), t ∈ puncturedTorus ∧ ‖wc‖ = ρ_tor ∧
        S₁'.torusMap j' (torusThickMap θ φ wv) = Φ (r₁_surf.chart (r₁_surf.sites.torusInclusion p_j.1 t, wc)) := by
      rw [hS1'_torMap θ φ wv hθ1 hφ1 hwv1.le]
      cases f_tgt
      · dsimp only; rw [hS1_torEq]
        have hq_sw : (⟨φ, mem_sphere_zero_iff_norm.mpr hφ1⟩, ⟨θ, mem_sphere_zero_iff_norm.mpr hθ1⟩) ∈ torusPunctured2D := by
          change (1 / 16 : ℝ) ≤ ‖φ - torusBaseE0‖ ^ 2 + ‖θ - torusBaseE0‖ ^ 2; linarith
        have hnv0 : |(-wv) 0| < 2 := by
          have h : |(-wv) 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (-wv) 0).trans (by rw [norm_neg]; exact hwv1.le)
          linarith
        have hnv1 : |(-wv) 1| < 2 := by
          have h : |(-wv) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (-wv) 1).trans (by rw [norm_neg]; exact hwv1.le)
          linarith
        have hpt := p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus (ρ := ρ_tor) (sgn := 1) hlam0 hlam1 hq_sw
          ⟨-wv, mem_closedBall_zero_iff.mpr (by rw [norm_neg]; exact hwv1.le)⟩
        rw [p1bStep3_sub1E_oaiTorusPinchedSigned_wide hφ1 hθ1 hnv0 hnv1] at hpt ⊢
        refine ⟨_, _, hpt, ?_, rfl⟩
        simp only [p1bStep3_normalSign, one_mul]
        change ‖(ρ_tor : ℝ) • euc2ToComplex_A9 (-wv)‖ = ρ_tor
        rw [norm_smul, Real.norm_of_nonneg hρtor_pos.le, euc2ToComplex_A9.norm_map, norm_neg, hwv1, mul_one]
      · dsimp only; rw [hS1_torEq]
        have hv0 : |wv 0| < 2 := by
          have h : |wv 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le wv 0).trans hwv1.le
          linarith
        have hv1 : |wv 1| < 2 := by
          have h : |wv 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le wv 1).trans hwv1.le
          linarith
        have hq_mem : (⟨θ, mem_sphere_zero_iff_norm.mpr hθ1⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφ1⟩) ∈ torusPunctured2D := hq_pt
        have hpt := p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus (ρ := ρ_tor) (sgn := 1) hlam0 hlam1 hq_mem
          ⟨wv, mem_closedBall_zero_iff.mpr hwv1.le⟩
        rw [p1bStep3_sub1E_oaiTorusPinchedSigned_wide hθ1 hφ1 hv0 hv1] at hpt ⊢
        refine ⟨_, _, hpt, ?_, rfl⟩
        simp only [p1bStep3_normalSign, one_mul]
        change ‖(ρ_tor : ℝ) • euc2ToComplex_A9 wv‖ = ρ_tor
        rw [norm_smul, Real.norm_of_nonneg hρtor_pos.le, euc2ToComplex_A9.norm_map, hwv1, mul_one]
    obtain ⟨t, wc, ht, hwc_n, hS1_eq'⟩ := hS1_eq
    rw [hS1_eq'] at hEq
    have hs1 := htube1_sub (show (r₁_surf.sites.torusInclusion p_j.1 t, wc) ∈ U_surf1 ×ˢ ball 0 ρ_tube1 from
      ⟨hsurf1_sub (r₁_surf.sites.torus_mem_surface p_j.2 _ ht),
        mem_ball_zero_iff.mpr (by rw [hwc_n]; exact hρtor_t1)⟩)
    have hs2 := htube1_sub (show (s, 0) ∈ U_surf1 ×ˢ ball 0 ρ_tube1 from
      ⟨hsurf1_sub hs, mem_ball_self hρt1_pos⟩)
    have hch := hΦ_inj hs1.2 hs2.2 hEq
    have hpair := e_r1.injOn hs1.1 hs2.1 (by rw [congrFun he_eq1, congrFun he_eq1]; exact hch)
    have hwc0 : wc = 0 := congrArg Prod.snd hpair
    rw [hwc0, norm_zero] at hwc_n; linarith

private lemma uniDrv_norm_zero_s_le_one {s : ℝ} (hs : |s| ≤ 1 / 8) :
    ‖WithLp.toLp 2 ![(0 : ℝ), s]‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
    zero_pow two_ne_zero, zero_add, sq_abs]
  rw [Real.sqrt_sq_eq_abs]; linarith

set_option maxHeartbeats 2400000 in
/-- Finish helper (Steps 9–10): given contracted `Δ0`, meridian `D_ext`, `S_B`, and clean opaque
avoidance sets, constructs `F_patch`, `z_patch`, `O_hit`, thinned `M0`, seam room `V_seam`, and
packages `S : P1BStep3Stage2DualSphere (C1.T6 k) (S0.dec k) i₁` with all 5 Step-0 bounds! -/
private theorem uniDrv_step0_finish_dualSphere
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (S0 : P1BStep3Stage0Data C1) (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet)
    (W_k : Set complexTwoSpace) (hWk_sub : W_k ⊆ (C1.T6 k).W)
    (hΦWk_o : IsOpen ((C1.T6 k).Φ '' W_k)) (hWk_obs : Disjoint ((C1.T6 k).Φ '' W_k) OG.obstacleWExt)
    (Z_core Z_nTor R2_in V_amb Z_ALL_BASE U_14 : Set M)
    (hZcore_cl : IsClosed Z_core) (hZnTor_cl : IsClosed Z_nTor)
    (hVamb_o : IsOpen V_amb) (hZallbase_cl : IsClosed Z_ALL_BASE)
    (hVamb_sub_Wk : V_amb ⊆ (C1.T6 k).Φ '' W_k)
    (hVamb_disj_nTor : Disjoint V_amb Z_nTor)
    (hVamb_disj_R2in : Disjoint V_amb R2_in)
    (hBase_sub_Zall : (C1.T6 k).baseCarrier ⊆ Z_ALL_BASE)
    (hFor_sub_Zall : ∀ l : OG.κ, k ≠ l → (C1.T6 l).baseCarrier ⊆ Z_ALL_BASE)
    (hFor_sub_nTor : ∀ l : OG.κ, k ≠ l → (C1.T6 l).baseCarrier ⊆ Z_nTor)
    (hCap7_sub_nTor : ∀ (l : OG.κ) (t : (C1.T6 l).tower.Terminal),
      Set.range (S0.cap7_gp l t).disc.disc.core ⊆ Z_nTor)
    (hH2_sub_nTor : ∀ (i₁' : (S0.dec k).r₁.Outlet) (i₂ : ((S0.dec k).r₂ i₁').Outlet),
      (C1.T6 k).Φ '' ((S0.dec k).h₂ i₁' i₂).support ⊆ Z_nTor)
    (hU14_obs : Disjoint U_14 OG.obstacleWExt)
    (hU14_mix : ∀ x ∈ U_14, P1BStep3MixedChain r ε 1 4 x ((C1.T6 k).collar.collarMap p1bStep3_t6_anchorCollarPt))
    (hWk_sub_U14 : (C1.T6 k).Φ '' W_k ⊆ U_14)
    (hBase_cover : (C1.T6 k).baseCarrier ⊆ Z_core ∪ Z_nTor ∪ (C1.T6 k).Φ '' ((S0.dec k).r₂ i₁).surface.image)
    {b₁' : FramedDiskBoundary M OG.obstacleWExt}
    (S₁' : SmoothModelSurfaceStage4D b₁') (j' : Fin S₁'.toThickened.genus)
    (S_B : SmoothModelSurfaceStage4D (S₁'.toThickened.basisB j'))
    (hr2_partition : (C1.T6 k).Φ '' ((S0.dec k).r₂ i₁).surface.image ⊆
      R2_in ∪ S₁'.toThickened.thickening ∪ S_B.toThickened.coreSurface)
    {ε_ext α_ext ρ_ext Λ_c ρ_tor lam_tor δ_B δ_B' : ℝ}
    (hε0 : 0 < ε_ext) (hΛc0 : 0 < Λ_c) (_hδB0 : 0 < δ_B) (hδB8 : δ_B ≤ 1 / 8)
    (hδB'0 : 0 < δ_B') (hδB'4 : δ_B' ≤ δ_B / 4) (hεΛ : ε_ext / Λ_c ≤ δ_B' / 2)
    (hlam0 : 0 < lam_tor) (hlam1 : lam_tor ≤ 1)
    {b_ext : FramedDiskBoundary M OG.obstacleWExt}
    (Δ0 D_ext : SmoothCap4D b_ext)
    (hDext_inj : Function.Injective D_ext.disc.framing)
    (hDext_sub : Set.range D_ext.disc.framing ⊆ V_amb \ (S₁'.toThickened.thickening ∪ ∅ ∪ Z_core))
    (hDext_formula : ∀ p : StandardHandle,
      D_ext.disc.framing p = S₁'.torusMap j' (extLinkingAnnulus4D ε_ext α_ext ρ_ext (extAffMerid (handleToEuc4 p))))
    (hDext_hits : ∀ (s : ℝ) (hs : |s| ≤ 1 / 8),
      let u_h := extMeridHitPt ε_ext Λ_c ρ_ext s
      let v_s : ClosedD2 := ⟨WithLp.toLp 2 ![0, s], mem_closedBall_zero_iff.mpr (uniDrv_norm_zero_s_le_one hs)⟩
      1 - δ_B' < ‖u_h‖ ∧ ‖u_h‖ < 1 ∧
      D_ext.disc.framing (⟨0, mem_closedBall_self zero_le_one⟩, v_s) = S_B.baseMap (euc2ProdToEuc4 (u_h, 0)) ∧
      (∀ (x : ClosedD2) (y : M), y ∈ S_B.toThickened.coreSurface →
        D_ext.disc.framing (x, v_s) = y →
        x = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = S_B.baseMap (euc2ProdToEuc4 (u_h, 0))) ∧
      IsManifoldTransverseAt 4
        (fun x : Euc2 => S₁'.torusMap j' (extLinkingAnnulus4D ε_ext α_ext ρ_ext
          (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, s])))))
        (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) 0 u_h)
    (hΔ_open : Δ0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_14 \ (Z_ALL_BASE ∪ Set.range D_ext.disc.framing))
    (hΔ_rng_U14 : Set.range Δ0.disc.framing ⊆ U_14)
    (hΔ_disj_Zall : Disjoint (Set.range Δ0.disc.framing) Z_ALL_BASE)
    (hbext_disj_Zall : Disjoint (Set.range b_ext.map) Z_ALL_BASE)
    (hΔ_sign : ∀ x y : ClosedD2, x ≠ y → Δ0.disc.core x = Δ0.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D Δ0.disc) (discCoreMap4D Δ0.disc) x.1 y.1 ≠ 0)
    (hΔ_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Δ0.disc.core p.1 = Δ0.disc.core p.2}.Finite)
    (hΔ_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z → Δ0.disc.core x = Δ0.disc.core y → Δ0.disc.core x ≠ Δ0.disc.core z)
    (hΔ_bal : discSelfInterSignSum P.orient Δ0.disc = 0)
    (hSB_collar_r2 : ∀ u : Euc2, (hu_lo : 1 - δ_B / 4 ≤ ‖u‖) → (hu_hi : ‖u‖ ≤ 1) →
      have hu_pos : 0 < ‖u‖ := by linarith only [hu_lo, hδB8]
      have hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
      let z_u : ℂ := (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
        (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val
      z_u ∈ ((S0.dec k).r₂ i₁).surface.sites.puncturedDisk ∧
      (‖u‖ < 1 → z_u ∈ ball (0 : ℂ) 1 ∩ ((S0.dec k).r₂ i₁).surface.sites.remainingPlane (closedDisk 2)) ∧
      S_B.baseMap (euc2ProdToEuc4 (u, 0)) =
        (C1.T6 k).Φ (((S0.dec k).r₂ i₁).surface.parametrization (((S0.dec k).r₂ i₁).surface.sites.planeInclusion z_u)))
    (huInv_open : ∀ U : Set Euc2, IsOpen U → (∀ u ∈ U, 1 - δ_B / 4 < ‖u‖ ∧ ‖u‖ < 1) →
      IsOpen ((fun u : Euc2 =>
        if hu : ‖u‖ = 0 then (0 : ℂ) else
        let hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr (norm_ne_zero_iff.mp hu)), inv_mul_cancel₀ hu]
        (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
          (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val) '' U))
    (hCore_in_F : ∀ u : Euc2, 1 - δ_B' < ‖u‖ → ‖u‖ < 1 →
      S_B.baseMap (euc2ProdToEuc4 (u, 0)) ∈ ((C1.T6 k).Φ '' W_k) \ (Z_core ∪ Z_nTor))
    (hOff_core : ∀ (u_p v_p : Euc2), 1 - δ_B' < ‖u_p‖ → ‖u_p‖ < 1 → ‖v_p‖ ≤ 1 → v_p ≠ 0 →
      S_B.baseMap (euc2ProdToEuc4 (u_p, v_p)) ∉ (C1.T6 k).Φ '' ((S0.dec k).r₂ i₁).surface.image) :
    ∃ S : P1BStep3Stage2DualSphere (C1.T6 k) (S0.dec k) i₁,
      (∀ l : OG.κ, k ≠ l → Disjoint S.closedCarrier (C1.T6 l).baseCarrier) ∧
      (∀ (l : OG.κ) (t : (C1.T6 l).tower.Terminal),
        Disjoint S.mvfClosedCarrier (Set.range (S0.cap7_gp l t).disc.disc.core)) ∧
      (∀ (i₁' : (S0.dec k).r₁.Outlet) (i₂ : ((S0.dec k).r₂ i₁').Outlet),
        Disjoint S.mvfClosedCarrier ((C1.T6 k).Φ '' ((S0.dec k).h₂ i₁' i₂).support)) ∧
      (∀ x ∈ S.closedCarrier,
        P1BStep3MixedChain r ε 1 4 x ((C1.T6 k).collar.collarMap p1bStep3_t6_anchorCollarPt)) ∧
      (∀ (l : OG.κ) (j₁ : (S0.dec l).r₁.Outlet) (i₂ : ((S0.dec l).r₂ j₁).Outlet),
        (S0.dec l).isPlus2 i₂ = false →
        Disjoint S.closedCarrier ((C1.T6 l).Φ '' ((S0.dec l).h₂ j₁ i₂).support)) := by
  classical
  let T6 := C1.T6 k
  let dec := S0.dec k
  let r₂ := dec.r₂ i₁
  let u_c : Euc2 := (1 - ε_ext / (2 * Λ_c)) • torusAntiE0
  let r_c : ℝ := ε_ext / (6 * Λ_c)
  have hrc0 : 0 < r_c := by dsimp [r_c]; positivity
  have hBall_bounds : ∀ u ∈ closedBall u_c (2 * r_c), 1 - δ_B' < ‖u‖ ∧ ‖u‖ < 1 := by
    intro u hu
    have hdu : ‖u - u_c‖ ≤ ε_ext / (3 * Λ_c) := by
      have h1 : ‖u - u_c‖ ≤ 2 * r_c := by simpa [dist_eq_norm] using mem_closedBall.mp hu
      have h2 : 2 * r_c = ε_ext / (3 * Λ_c) := by dsimp [r_c]; ring
      linarith
    have huc_n : ‖u_c‖ = 1 - ε_ext / (2 * Λ_c) := by
      have hhalf : ε_ext / (2 * Λ_c) = (ε_ext / Λ_c) / 2 := by ring
      dsimp only [u_c]; rw [norm_smul, norm_torusAntiE0, mul_one, Real.norm_of_nonneg (by linarith)]
    have hlo : ‖u_c‖ - ‖u - u_c‖ ≤ ‖u‖ := by
      have := norm_sub_norm_le u_c u; rw [norm_sub_rev] at this; linarith
    have hhi : ‖u‖ ≤ ‖u_c‖ + ‖u - u_c‖ := by
      have := norm_add_le u_c (u - u_c); rwa [add_sub_cancel] at this
    have hfrac1 : ε_ext / (2 * Λ_c) + ε_ext / (3 * Λ_c) = (5 / 6 : ℝ) * (ε_ext / Λ_c) := by ring
    have hfrac2 : ε_ext / (2 * Λ_c) - ε_ext / (3 * Λ_c) = (1 / 6 : ℝ) * (ε_ext / Λ_c) := by ring
    constructor <;> linarith [div_pos hε0 hΛc0]
  have hBall_lo : ∀ u ∈ closedBall u_c (2 * r_c), 1 / 2 < ‖u‖ := fun u hu => by
    have := (hBall_bounds u hu).1; linarith
  have hBall_hi : ∀ u ∈ closedBall u_c (2 * r_c), ‖u‖ < 1 := fun u hu => (hBall_bounds u hu).2
  obtain ⟨b_F, F_patch, τ_F, hτF0, hτF4, hF_inj, hF_bij, hF_rng_sub, hF_fr, hF_cm, hF_core⟩ :=
    p1bStep3_sub1E_build_flatPatch_on_collar S_B hrc0 hBall_lo hBall_hi
      (T6.Φ '' W_k) hΦWk_o hWk_obs (Z_core ∪ Z_nTor) (hZcore_cl.union hZnTor_cl)
      (fun u hu => hCore_in_F u (hBall_bounds u hu).1 (hBall_bounds u hu).2)
  have hu_in_ball : ∀ x : ClosedD2, u_c + r_c • x.1 ∈ closedBall u_c (2 * r_c) := fun x => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hrc0.le]
    nlinarith only [mem_closedBall_zero_iff.mp x.2, hrc0]
  have hF_disj_other_base : Disjoint (Set.range F_patch.framing) (T6.baseCarrier \ T6.Φ '' r₂.surface.image) := by
    rw [Set.disjoint_left]; rintro y hy ⟨hbase, hnr2⟩
    rcases hBase_cover hbase with (hZc | hNT) | hr2
    · exact (hF_rng_sub hy).2 (Or.inl hZc)
    · exact (hF_rng_sub hy).2 (Or.inr hNT)
    · exact hnr2 hr2
  have hF_off_core_disj_r2 : Disjoint (Set.range F_patch.framing \ Set.range F_patch.core) (T6.Φ '' r₂.surface.image) := by
    rw [Set.disjoint_left]; rintro y ⟨⟨p, rfl⟩, hncore⟩ hr2
    have hp2_ne : p.2.1 ≠ 0 := fun h0 => hncore ⟨p.1, by
      change F_patch.framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) = F_patch.framing p
      congr 1; exact Prod.ext rfl (Subtype.ext h0.symm)⟩
    rw [hF_fr p] at hr2
    have hup_bd := hBall_bounds (u_c + r_c • p.1.1) (hu_in_ball p.1)
    have hvp_le : ‖τ_F • p.2.1‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hτF0.le]
      nlinarith only [mem_closedBall_zero_iff.mp p.2.2, hτF0, hτF4]
    exact hOff_core (u_c + r_c • p.1.1) (τ_F • p.2.1) hup_bd.1 hup_bd.2 hvp_le (smul_ne_zero hτF0.ne' hp2_ne) hr2
  let zOf : Euc2 → ℂ := fun u =>
    if hu : ‖u‖ = 0 then 0 else
    let hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr (norm_ne_zero_iff.mp hu)), inv_mul_cancel₀ hu]
    (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
      (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val
  let z_patch : ClosedD2 → ℂ := fun x => zOf (u_c + r_c • x.1)
  have hz_props : ∀ x : ClosedD2,
      z_patch x ∈ ball (0 : ℂ) 1 ∩ r₂.surface.sites.remainingPlane (closedDisk (3 / 4)) ∧
      F_patch.core x = T6.Φ (r₂.surface.parametrization (r₂.surface.sites.planeInclusion (z_patch x))) := by
    intro x
    obtain ⟨hu_lo, hu_hi⟩ := hBall_bounds (u_c + r_c • x.1) (hu_in_ball x)
    have hu_ne : ‖u_c + r_c • x.1‖ ≠ 0 := by linarith
    have hcol := hSB_collar_r2 (u_c + r_c • x.1) (by linarith) hu_hi.le
    have hzp_eq : z_patch x = (1 - ρ_tor * (1 + Λ_c * (1 - ‖u_c + r_c • x.1‖))) •
        (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u_c + r_c • x.1‖⁻¹ • (u_c + r_c • x.1), mem_sphere_zero_iff_norm.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ hu_ne])⟩)).val := by
      dsimp only [z_patch, zOf]; rw [dite_eq_right hu_ne]
    rw [hzp_eq, hF_core x]
    obtain ⟨h1, hrem2⟩ := hcol.2.1 hu_hi
    refine ⟨⟨h1, ?_⟩, hcol.2.2⟩
    rw [r₂.surface.sites.remainingPlane_iff]; intro p hp hmem
    exact r₂.surface.sites.remainingPlane_iff.mp hrem2 p hp
      (closedDisk_mem.mpr ((closedDisk_mem.mp hmem).trans (by norm_num)))
  have hz_cont : Continuous z_patch := by
    have hsub_ne : ∀ x : ClosedD2, ‖u_c + r_c • x.1‖ ≠ 0 := fun x => by linarith [hBall_lo _ (hu_in_ball x)]
    have haff : Continuous (fun x : ClosedD2 => u_c + r_c • x.1) :=
      continuous_const.add ((continuous_subtype_val : Continuous (fun x : ClosedD2 => (x : Euc2))).const_smul r_c)
    have hdir_c : Continuous (fun x : ClosedD2 =>
        (⟨‖u_c + r_c • x.1‖⁻¹ • (u_c + r_c • x.1), mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [hBall_lo _ (hu_in_ball x)]),
            inv_mul_cancel₀ (hsub_ne x)])⟩ : BoundaryS1)) :=
      ((haff.norm.inv₀ hsub_ne).smul haff).subtype_mk _
    have hEq : z_patch = fun x : ClosedD2 =>
        (1 - ρ_tor * (1 + Λ_c * (1 - ‖u_c + r_c • x.1‖))) •
        (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u_c + r_c • x.1‖⁻¹ • (u_c + r_c • x.1), mem_sphere_zero_iff_norm.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [hBall_lo _ (hu_in_ball x)]),
              inv_mul_cancel₀ (hsub_ne x)])⟩)).val := by
      funext x; dsimp only [z_patch, zOf]; rw [dite_eq_right (hsub_ne x)]
    rw [hEq]
    exact (continuous_const.sub (continuous_const.mul (continuous_const.add
      (continuous_const.mul (continuous_const.sub haff.norm))))).smul
      (continuous_subtype_val.comp ((uniDual_pinchBridgeCircle_continuous hlam0 hlam1).comp
        (unitCircleEquivBoundaryS1_A9.symm.continuous.comp hdir_c)))
  have hz_inj : Function.Injective z_patch := fun x₁ x₂ hEq => by
    have h1 : F_patch.core x₁ = F_patch.core x₂ := by rw [(hz_props x₁).2, (hz_props x₂).2, hEq]
    exact (Prod.mk.inj (hF_inj h1)).1
  have hz_open_img : IsOpen (z_patch '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}) := by
    have hEq : z_patch '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} = zOf '' ball u_c r_c := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨u_c + r_c • x.1, by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hrc0.le]
          nlinarith only [mem_ball_zero_iff.mp hx, hrc0], rfl⟩
      · rintro ⟨u, hu, rfl⟩
        let x : Euc2 := r_c⁻¹ • (u - u_c)
        have hx1 : ‖x‖ < 1 := by
          dsimp [x]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrc0.le)]
          rw [inv_mul_lt_iff₀ hrc0, mul_one]; exact mem_ball.mp hu
        refine ⟨⟨x, mem_closedBall_zero_iff.mpr hx1.le⟩, mem_ball_zero_iff.mpr hx1, ?_⟩
        dsimp only [z_patch, x]; rw [smul_smul, mul_inv_cancel₀ hrc0.ne', one_smul, add_sub_cancel]
    rw [hEq]
    exact huInv_open (ball u_c r_c) isOpen_ball fun u hu => by
      have hm : u ∈ closedBall u_c (2 * r_c) := by
        rw [mem_closedBall]; exact (mem_ball.mp hu).le.trans (by linarith)
      exact ⟨by linarith [(hBall_bounds u hm).1], (hBall_bounds u hm).2⟩
  let x_end : Euc2 := 0
  let x_safe : Euc2 := WithLp.toLp 2 ![(3 / 4 : ℝ), 0]
  have hxend_open : x_end ∈ OpenD2 := mem_ball_self zero_lt_one
  have hxsafe_open : x_safe ∈ OpenD2 := by
    rw [mem_ball_zero_iff, EuclideanSpace.norm_eq]
    simp only [x_safe, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      zero_pow two_ne_zero, add_zero, sq_abs]
    rw [Real.sqrt_sq (by norm_num)]; norm_num
  have hxsafe_ne : (⟨x_safe, ball_subset_closedBall hxsafe_open⟩ : ClosedD2) ≠ ⟨x_end, ball_subset_closedBall hxend_open⟩ := by
    intro h; have h0 := congrArg (fun v : ClosedD2 => v.1 0) h; simp [x_safe, x_end] at h0
  let z0 : ℂ := z_patch ⟨x_end, ball_subset_closedBall hxend_open⟩
  let zs : ℂ := z_patch ⟨x_safe, ball_subset_closedBall hxsafe_open⟩
  have hzs_ne : zs ≠ z0 := fun h => hxsafe_ne (hz_inj h)
  have hUz_o : IsOpen (ball (0 : ℂ) 1 ∩ r₂.surface.sites.remainingPlane (closedDisk (3 / 4))) := by
    have hcomp_cpt : IsCompact (⋃ p ∈ r₂.surface.sites.sites, p.parametrize '' closedDisk (3 / 4)) :=
      r₂.surface.sites.finite.isCompact_biUnion fun p _ => (isCompact_closedDisk _).image p.continuous_parametrize
    exact isOpen_ball.inter hcomp_cpt.isClosed.isOpen_compl
  obtain ⟨r_z0, hrz0_pos, hrz0_sub⟩ := Metric.isOpen_iff.mp hUz_o z0 (hz_props ⟨x_end, ball_subset_closedBall hxend_open⟩).1
  obtain ⟨r_z, hrz_pos, hz_ball_sub, hxsafe_out⟩ :
      ∃ r_z : ℝ, 0 < r_z ∧
        closedBall z0 r_z ⊆ ball (0 : ℂ) 1 ∩ r₂.surface.sites.remainingPlane (closedDisk (3 / 4)) ∧
        zs ∉ closedBall z0 r_z :=
    ⟨min (r_z0 / 2) (dist zs z0 / 2), lt_min (half_pos hrz0_pos) (half_pos (dist_pos.mpr hzs_ne)),
      (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hrz0_pos))).trans hrz0_sub,
      by rw [mem_closedBall, not_le]; exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self (dist_pos.mpr hzs_ne))⟩
  obtain ⟨r_hit0, hrhit0_pos, hrhit0_sub⟩ :=
    Metric.continuousAt_iff.mp (hz_cont.continuousAt (x := ⟨x_end, ball_subset_closedBall hxend_open⟩)) r_z hrz_pos
  obtain ⟨r_hit, hrhit_pos, hrhit_4, hrhit_lt0⟩ :
      ∃ r_hit : ℝ, 0 < r_hit ∧ r_hit ≤ 1 / 4 ∧ r_hit < r_hit0 :=
    ⟨min (r_hit0 / 2) (1 / 4), lt_min (half_pos hrhit0_pos) (by norm_num), min_le_right _ _,
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self hrhit0_pos)⟩
  have hxend_cb : closedBall x_end r_hit ⊆ OpenD2 := fun u hu => by
    rw [mem_ball_zero_iff]; have := mem_closedBall_zero_iff.mp hu; linarith
  have hz_ball_cover : z_patch '' {u : ClosedD2 | (u : Euc2) ∈ ball x_end r_hit} ⊆ ball z0 r_z := by
    rintro _ ⟨u, hu, rfl⟩
    exact hrhit0_sub (lt_trans (show dist u ⟨x_end, ball_subset_closedBall hxend_open⟩ < r_hit from mem_ball.mp hu) hrhit_lt0)
  let O_hit : Set M := F_patch.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ ball x_end r_hit ∧ (p.2 : Euc2) ∈ OpenD2}
  have hOhit_o : IsOpen O_hit := uniDrv_cinfFramedDisc_open_subimage F_patch hF_bij (by linarith)
  have hOhit_base : ∀ y ∈ O_hit, y ∈ T6.baseCarrier →
      y ∈ F_patch.core '' {u : ClosedD2 | (u : Euc2) ∈ ball x_end r_hit} := by
    rintro y ⟨q, ⟨hq1, _⟩, rfl⟩ hbase
    have hr2 : F_patch.framing q ∈ T6.Φ '' r₂.surface.image := by
      by_contra hnr2
      exact Set.disjoint_left.mp hF_disj_other_base (mem_range_self q) ⟨hbase, hnr2⟩
    have hq2 : q.2.1 = 0 := by
      by_contra hne
      have hncore : F_patch.framing q ∉ Set.range F_patch.core := by
        rintro ⟨u, hu⟩
        have hpair := hF_inj hu
        exact hne (congrArg Subtype.val (Prod.mk.inj hpair).2).symm
      exact Set.disjoint_left.mp hF_off_core_disj_r2 ⟨mem_range_self q, hncore⟩ hr2
    refine ⟨q.1, hq1, ?_⟩
    change F_patch.framing (q.1, ⟨0, mem_closedBall_self zero_le_one⟩) = F_patch.framing q
    congr 1; exact Prod.ext rfl (Subtype.ext hq2.symm)
  have hs0 : |(0 : ℝ)| ≤ 1 / 8 := by norm_num
  obtain ⟨_, _, h0_hit_raw, h0_uniq_raw, h0_transv⟩ := hDext_hits 0 hs0
  have hv0_eq : (⟨WithLp.toLp 2 ![(0 : ℝ), 0], mem_closedBall_zero_iff.mpr (uniDrv_norm_zero_s_le_one hs0)⟩ : ClosedD2) =
      ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext (by ext i; fin_cases i <;> simp)
  have huh0_eq : extMeridHitPt ε_ext Λ_c ρ_ext 0 = u_c := by
    dsimp only [extMeridHitPt, extMeridHitRadius, u_c]; ring_nf
  have h0_hit : D_ext.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ = S_B.baseMap (euc2ProdToEuc4 (u_c, 0)) := by
    have h1 := h0_hit_raw; rw [hv0_eq, huh0_eq] at h1; exact h1
  have h0_uniq : ∀ (w : ClosedD2) (y : M), y ∈ S_B.toThickened.coreSurface → D_ext.disc.core w = y →
      w = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = S_B.baseMap (euc2ProdToEuc4 (u_c, 0)) := by
    intro w y hy hEq
    have h1 := h0_uniq_raw w y hy (by rw [hv0_eq]; exact hEq)
    rw [huh0_eq] at h1; exact h1
  have hDext_core_base : ∀ w : ClosedD2, D_ext.disc.core w ∈ T6.baseCarrier →
      w = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ D_ext.disc.core w ∈ O_hit := by
    intro w hbase
    have hV := hDext_sub (D_ext.disc.range_core_subset (mem_range_self w))
    have hSB_c : D_ext.disc.core w ∈ S_B.toThickened.coreSurface := by
      rcases hBase_cover hbase with (hZc | hNT) | hr2
      · exact (hV.2 (Or.inr hZc)).elim
      · exact (Set.disjoint_left.mp hVamb_disj_nTor hV.1 hNT).elim
      · rcases hr2_partition hr2 with (hR2 | hS1') | hSB
        · exact (Set.disjoint_left.mp hVamb_disj_R2in hV.1 hR2).elim
        · exact (hV.2 (Or.inl (Or.inl hS1'))).elim
        · exact hSB
    obtain ⟨hw0, hEq⟩ := h0_uniq w _ hSB_c rfl
    refine ⟨hw0, ?_⟩
    rw [hEq]
    refine ⟨(⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
      ⟨mem_ball_self hrhit_pos, mem_ball_self zero_lt_one⟩, ?_⟩
    change F_patch.core ⟨0, mem_closedBall_self zero_le_one⟩ = _
    rw [hF_core ⟨0, mem_closedBall_self zero_le_one⟩]; simp
  obtain ⟨M0, hM0_inj, hM0_rng, _, hM0_core, _, hM0_all, hM0_col⟩ :=
    uniDual_thinCap_avoid_all_and_col D_ext hDext_inj
      (T6.isCompact_baseCarrier.isClosed.sdiff hOhit_o) T6.isCompact_baseCarrier.isClosed
      (fun w ⟨hb, hno⟩ => hno (hDext_core_base w hb).2)
      (hbext_disj_Zall.mono_right (sdiff_subset.trans hBase_sub_Zall))
      (fun w hw hbase => by
        have hw0 := (hDext_core_base w hbase).1
        have : ‖(w : Euc2)‖ = 0 := by rw [hw0]; simp
        linarith)
      (hbext_disj_Zall.mono_right hBase_sub_Zall)
  let _ : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  obtain ⟨V_seam, hVseam_o, hVseam_bdy, hVseam_cl_cpt, hVseam_cl_sub⟩ :=
    routeB_exists_open_closure_subset (isCompact_range b_ext.isEmbedding.continuous)
      (hVamb_o.sdiff hZallbase_cl) (fun y hy =>
        ⟨(hDext_sub (by rcases hy with ⟨p, rfl⟩; exact ⟨p.1, D_ext.disc.agrees_boundary p⟩)).1,
         Set.disjoint_left.mp hbext_disj_Zall hy⟩)
  have hM_hit_eq : discCoreMap4D M0.disc 0 = discCoreMap4D F_patch x_end := by
    rw [discCoreMap4D_eq_core M0.disc ⟨0, mem_closedBall_self zero_le_one⟩, hM0_core, h0_hit,
      hF_cm x_end (by simp [x_end])]
    simp [x_end]
  have hM_hit_transv : manifoldTransverseSign4D P.orient (discCoreMap4D F_patch) (discCoreMap4D M0.disc) x_end 0 ≠ 0 := by
    have hEq_hit : discCoreMap4D F_patch x_end = discCoreMap4D M0.disc 0 := hM_hit_eq.symm
    refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq_hit).mpr ?_
    intro _
    have hHit_eq_M : S₁'.torusMap j' (extLinkingAnnulus4D ε_ext α_ext ρ_ext
        (extAffMerid (euc2ProdToEuc4 (0, WithLp.toLp 2 ![(0 : ℝ), 0])))) =
        S_B.baseMap (euc2ProdToEuc4 (extMeridHitPt ε_ext Λ_c ρ_ext 0, 0)) :=
      (hDext_formula (⟨0, mem_closedBall_self zero_le_one⟩,
        ⟨WithLp.toLp 2 ![0, 0], mem_closedBall_zero_iff.mpr (uniDrv_norm_zero_s_le_one hs0)⟩)).symm.trans h0_hit_raw
    have hspan := h0_transv hHit_eq_M
    have hEvM : discCoreMap4D M0.disc =ᶠ[𝓝 (0 : Euc2)]
        fun x : Euc2 => S₁'.torusMap j' (extLinkingAnnulus4D ε_ext α_ext ρ_ext
          (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![(0 : ℝ), 0])))) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with x hx
      let xC : ClosedD2 := ⟨x, ball_subset_closedBall hx⟩
      rw [discCoreMap4D_eq_core M0.disc xC, hM0_core xC]
      change D_ext.disc.framing (xC, ⟨0, mem_closedBall_self zero_le_one⟩) = _
      rw [← hv0_eq, hDext_formula]; rfl
    let g_aff : Euc2 → Euc2 := fun u => u_c + r_c • u
    have hEvF : discCoreMap4D F_patch =ᶠ[𝓝 x_end] (fun u => S_B.baseMap (euc2ProdToEuc4 (u, 0))) ∘ g_aff := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
        (by simp [x_end] : ‖x_end‖ < 6 / 5)] with u hu
      exact hF_cm u hu
    have hpt_eq : discCoreMap4D F_patch x_end =
        S₁'.torusMap j' (extLinkingAnnulus4D ε_ext α_ext ρ_ext
          (extAffMerid (euc2ProdToEuc4 (0, WithLp.toLp 2 ![(0 : ℝ), 0])))) := by
      rw [hEq_hit, hEvM.self_of_nhds]
    have hF_fd : LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D F_patch x_end) ∘ discCoreMap4D F_patch) x_end).toLinearMap =
        LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D F_patch x_end) ∘
          fun u => S_B.baseMap (euc2ProdToEuc4 (u, 0))) (extMeridHitPt ε_ext Λ_c ρ_ext 0)).toLinearMap := by
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (discCoreMap4D F_patch x_end))
          (S_B.baseMap (euc2ProdToEuc4 (extMeridHitPt ε_ext Λ_c ρ_ext 0, 0))) := by
        rw [← hHit_eq_M, ← hpt_eq]
        exact contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      have hSB_dom : euc2ProdToEuc4 (extMeridHitPt ε_ext Λ_c ρ_ext 0, 0) ∈ S_B.baseOpenDom := by
        have hb := hBall_bounds u_c (mem_closedBall_self (by positivity))
        rw [huh0_eq]
        let p_h : StandardHandle := (⟨u_c, mem_closedBall_zero_iff.mpr hb.2.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        exact S_B.base_subset_dom ⟨p_h, fun l => by
          by_contra hlt; push Not at hlt
          have := punctureBall_norm_lt_quarter S_B.genus_pos l hlt.le
          linarith, rfl⟩
      have hSB_at : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (fun u => S_B.baseMap (euc2ProdToEuc4 (u, 0)))
          (extMeridHitPt ε_ext Λ_c ρ_ext 0) :=
        ContMDiffAt.comp (extMeridHitPt ε_ext Λ_c ρ_ext 0)
          (S_B.contMDiffOn_baseMap.contMDiffAt (S_B.isOpen_baseOpenDom.mem_nhds hSB_dom))
          (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
      have hdiff_SB : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D F_patch x_end) ∘
          fun u => S_B.baseMap (euc2ProdToEuc4 (u, 0))) (extMeridHitPt ε_ext Λ_c ρ_ext 0) :=
        (contMDiffAt_iff_contDiffAt.mp (hch.comp (extMeridHitPt ε_ext Λ_c ρ_ext 0) hSB_at)).differentiableAt (by simp)
      have hg_der : HasFDerivAt g_aff (r_c • ContinuousLinearMap.id ℝ Euc2) x_end := by
        have h1 : HasFDerivAt (fun u : Euc2 => u_c + r_c • u)
            (0 + r_c • ContinuousLinearMap.id ℝ Euc2) x_end :=
          (hasFDerivAt_const u_c x_end).add ((hasFDerivAt_id x_end).const_smul r_c)
        rwa [zero_add] at h1
      have hgx : g_aff x_end = extMeridHitPt ε_ext Λ_c ρ_ext 0 := by simp [g_aff, x_end, huh0_eq]
      have hcomp_eq : (chartAt Euc4 (discCoreMap4D F_patch x_end) ∘ discCoreMap4D F_patch) =ᶠ[𝓝 x_end]
          (chartAt Euc4 (discCoreMap4D F_patch x_end) ∘ fun u => S_B.baseMap (euc2ProdToEuc4 (u, 0))) ∘ g_aff :=
        hEvF.fun_comp _
      rw [hcomp_eq.fderiv_eq, fderiv_comp x_end (hgx.symm ▸ hdiff_SB) hg_der.differentiableAt, hg_der.fderiv, hgx]
      ext v; constructor
      · rintro ⟨w, rfl⟩; exact ⟨r_c • w, rfl⟩
      · rintro ⟨w, rfl⟩; exact ⟨r_c⁻¹ • w, by simp [smul_smul, inv_mul_cancel₀ hrc0.ne']⟩
    have hM_fd : fderiv ℝ (chartAt Euc4 (discCoreMap4D F_patch x_end) ∘ discCoreMap4D M0.disc) 0 =
        fderiv ℝ (chartAt Euc4 (discCoreMap4D F_patch x_end) ∘ fun x => S₁'.torusMap j'
          (extLinkingAnnulus4D ε_ext α_ext ρ_ext (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![(0 : ℝ), 0]))))) 0 :=
      (hEvM.fun_comp _).fderiv_eq
    change LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D F_patch x_end) ∘ discCoreMap4D F_patch) x_end).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D F_patch x_end) ∘ discCoreMap4D M0.disc) 0).toLinearMap = ⊤
    rw [hF_fd, hM_fd, hpt_eq, sup_comm]
    exact hspan
  have hM_hit_uniq : ∀ (w u : ClosedD2), M0.disc.core w = F_patch.core u → (w : Euc2) = 0 ∧ u.1 = x_end := by
    intro w u hEq
    have hFu_core : F_patch.core u ∈ S_B.toThickened.coreSurface := by
      rw [hF_core u, S_B.coreSurface_eq]; left
      have hb := hBall_bounds (u_c + r_c • u.1) (hu_in_ball u)
      let p_u : StandardHandle := (⟨u_c + r_c • u.1, mem_closedBall_zero_iff.mpr hb.2.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      exact ⟨handleToEuc4 p_u, ⟨p_u, ⟨fun l => by
        by_contra hlt; push Not at hlt
        have := punctureBall_norm_lt_quarter S_B.genus_pos l hlt.le
        linarith, rfl⟩, rfl⟩, rfl⟩
    rw [hM0_core w] at hEq
    have hHit := h0_uniq w (F_patch.core u) hFu_core hEq
    refine ⟨congrArg Subtype.val hHit.1, ?_⟩
    have hFu_eq : F_patch.core u = F_patch.core ⟨x_end, ball_subset_closedBall hxend_open⟩ := by
      rw [hHit.2, hF_core ⟨x_end, ball_subset_closedBall hxend_open⟩]; simp [x_end]
    exact congrArg Subtype.val (Prod.mk.inj (hF_inj hFu_eq)).1
  have hM_base_loc : ∀ p : StandardHandle, M0.disc.framing p ∈ T6.baseCarrier →
      M0.disc.framing p ∈ F_patch.core '' {u : ClosedD2 | (u : Euc2) ∈ ball x_end r_hit} := by
    intro p hbase
    have hOhit : M0.disc.framing p ∈ O_hit := by
      by_contra hno
      exact Set.disjoint_left.mp hM0_all (mem_range_self p) ⟨hbase, hno⟩
    exact hOhit_base (M0.disc.framing p) hOhit hbase
  let S : P1BStep3Stage2DualSphere T6 dec i₁ :=
    { b_F := b_F, F_patch := F_patch, z_patch := z_patch, b_m := b_ext, Δ0 := Δ0, M0 := M0,
      V_seam := V_seam, x_end := x_end, r_hit := r_hit, r_z := r_z, x_safe := x_safe,
      F_inj := hF_inj, F_bij := hF_bij,
      F_range_sub := hF_rng_sub.trans (sdiff_subset.trans (image_mono hWk_sub)),
      F_disj_other_base := hF_disj_other_base,
      z_cont := hz_cont, z_inj := hz_inj, z_open_img := hz_open_img, z_props := hz_props,
      M_clV_sub_W := union_subset
        (hM0_rng.trans (fun _ hy => image_mono hWk_sub (hVamb_sub_Wk (hDext_sub hy).1)))
        (hVseam_cl_sub.trans (sdiff_subset.trans (hVamb_sub_Wk.trans (image_mono hWk_sub)))),
      V_seam_open := hVseam_o, V_seam_bdy := hVseam_bdy, V_seam_cpt_cl := hVseam_cl_cpt,
      V_seam_cl_obs := hWk_obs.mono_left (hVseam_cl_sub.trans (sdiff_subset.trans hVamb_sub_Wk)),
      M0_inj := hM0_inj,
      Δ_open_disj_M := Set.disjoint_left.mpr fun _ hΔ hM =>
        (hΔ_open hΔ).2 (Or.inr (hM0_rng (image_subset_range _ _ hM))),
      Δ_sign := hΔ_sign, Δ_fin := hΔ_fin, Δ_nt := hΔ_nt, Δ_bal := hΔ_bal,
      Δ_obs := hU14_obs.mono_left hΔ_rng_U14,
      Δ_clV_disj_base := Disjoint.union_left
        (hΔ_disj_Zall.mono_right hBase_sub_Zall)
        (Set.disjoint_left.mpr fun _ hV hbase => (hVseam_cl_sub hV).2 (hBase_sub_Zall hbase)),
      M_col_disj_base := hM0_col,
      hr_hit := hrhit_pos, hr_z := hrz_pos, x_end_open := ⟨hxend_open, hxend_cb⟩,
      M_hit_eq := hM_hit_eq, M_hit_transv := hM_hit_transv, M_hit_uniq := hM_hit_uniq,
      M_base_loc := hM_base_loc, z_ball_sub := hz_ball_sub, z_ball_cover := hz_ball_cover,
      hx_safe_open := hxsafe_open, hx_safe_out := hxsafe_out }
  have hS_mvf_disj_nTor : Disjoint S.mvfClosedCarrier Z_nTor :=
    Disjoint.union_left (Disjoint.union_left
      (Set.disjoint_left.mpr fun _ hy hNT => Set.disjoint_left.mp hVamb_disj_nTor (hDext_sub (hM0_rng hy)).1 hNT)
      (Set.disjoint_left.mpr fun _ hy hNT => Set.disjoint_left.mp hVamb_disj_nTor (hVseam_cl_sub hy).1 hNT))
      (Set.disjoint_left.mpr fun _ hy hNT => (hF_rng_sub hy).2 (Or.inr hNT))
  have hS_for : ∀ l : OG.κ, k ≠ l → Disjoint S.closedCarrier (C1.T6 l).baseCarrier := fun l hkl =>
    Disjoint.union_left (Disjoint.union_left (Disjoint.union_left
      (hΔ_disj_Zall.mono_right (hFor_sub_Zall l hkl))
      (hS_mvf_disj_nTor.mono (subset_union_left.trans subset_union_left) (hFor_sub_nTor l hkl)))
      (hS_mvf_disj_nTor.mono (subset_union_right.trans subset_union_left) (hFor_sub_nTor l hkl)))
      (hS_mvf_disj_nTor.mono subset_union_right (hFor_sub_nTor l hkl))
  have hS_cap7 : ∀ (l : OG.κ) (t : (C1.T6 l).tower.Terminal),
      Disjoint S.mvfClosedCarrier (Set.range (S0.cap7_gp l t).disc.disc.core) := fun l t =>
    hS_mvf_disj_nTor.mono_right (hCap7_sub_nTor l t)
  have hS_h2 : ∀ (i₁' : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁').Outlet),
      Disjoint S.mvfClosedCarrier (T6.Φ '' (dec.h₂ i₁' i₂).support) := fun i₁' i₂ =>
    hS_mvf_disj_nTor.mono_right (hH2_sub_nTor i₁' i₂)
  have hS_mix : ∀ x ∈ S.closedCarrier,
      P1BStep3MixedChain r ε 1 4 x (T6.collar.collarMap p1bStep3_t6_anchorCollarPt) := by
    rintro x (((hΔ | hM) | hV) | hF)
    · exact hU14_mix x (hΔ_rng_U14 hΔ)
    · exact hU14_mix x (hWk_sub_U14 (hVamb_sub_Wk (hDext_sub (hM0_rng hM)).1))
    · exact hU14_mix x (hWk_sub_U14 (hVamb_sub_Wk (hVseam_cl_sub hV).1))
    · exact hU14_mix x (hWk_sub_U14 (hF_rng_sub hF).1)
  have hS_minus : ∀ (l : OG.κ) (j₁ : (S0.dec l).r₁.Outlet) (i₂ : ((S0.dec l).r₂ j₁).Outlet),
      (S0.dec l).isPlus2 i₂ = false →
      Disjoint S.closedCarrier ((C1.T6 l).Φ '' ((S0.dec l).h₂ j₁ i₂).support) := by
    intro l j₁ i₂ _
    by_cases hlk : k = l
    · subst hlk
      have hh2_base : T6.Φ '' (dec.h₂ j₁ i₂).support ⊆ T6.baseCarrier := by
        rintro _ ⟨z, hz, rfl⟩
        exact Or.inl ⟨z, Or.inl (dec.eq₁.symm ▸ Tower.child_subset dec.h₁ j₁ (dec.eq₂ j₁ ▸ Tower.child_subset (dec.h₂ j₁) i₂ hz)), rfl⟩
      exact Disjoint.union_left (Disjoint.union_left (Disjoint.union_left
        (hΔ_disj_Zall.mono_right (hh2_base.trans hBase_sub_Zall))
        ((hS_h2 j₁ i₂).mono_left (subset_union_left.trans subset_union_left)))
        ((hS_h2 j₁ i₂).mono_left (subset_union_right.trans subset_union_left)))
        ((hS_h2 j₁ i₂).mono_left subset_union_right)
    · have hh2_base : (C1.T6 l).Φ '' ((S0.dec l).h₂ j₁ i₂).support ⊆ (C1.T6 l).baseCarrier := by
        rintro _ ⟨z, hz, rfl⟩
        exact Or.inl ⟨z, Or.inl ((S0.dec l).eq₁.symm ▸ Tower.child_subset (S0.dec l).h₁ j₁
          ((S0.dec l).eq₂ j₁ ▸ Tower.child_subset ((S0.dec l).h₂ j₁) i₂ hz)), rfl⟩
      exact (hS_for l hlk).mono_right hh2_base
  exact ⟨S, hS_for, hS_cap7, hS_h2, hS_mix, hS_minus⟩

omit [SecondCountableTopology M] in
private lemma uniDrv_Kproj_disj_of_disj_outletCircle_clean
    (r₁ : FramedSurface) (p_j : r₁.sites.sites) (f_tgt : TorusFactor)
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hr₁_W : r₁.image ⊆ W)
    {Z : Set M} (hZ_cl : IsClosed Z)
    (hZ_disj_circ : Disjoint Z (Φ '' (r₁.outgoingBoundary (p_j, p1bStep3_swapFactor f_tgt)).support)) :
    ∃ ρ_z : ℝ, 0 < ρ_z ∧
      ∀ {K_obs : Set M} {b₁ : FramedDiskBoundary M K_obs}
        (S₁ : SmoothModelSurfaceStage4D b₁) (j : Fin S₁.toThickened.genus)
        {ρ_tor : ℝ}, 0 < ρ_tor → ρ_tor ≤ 1 / (16 * Real.pi) → ρ_tor < ρ_z →
        (∀ z : Euc4, S₁.torusMap j z =
          Φ (r₁.chart (Prod.map (r₁.sites.torusInclusion p_j.1) id
            (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor 1 z)))) →
        ∃ δ_φ : ℝ, 0 < δ_φ ∧
          ∀ {α ρ : ℝ}, 0 < α → α ≤ 1 / 16 → α ≤ δ_φ / 2 → 0 < ρ → ρ ≤ Real.sin α / 8 →
            ∀ {b₁' : FramedDiskBoundary M K_obs}
              (S₁' : SmoothModelSurfaceStage4D b₁') (j' : Fin S₁'.toThickened.genus),
              (f_tgt = .first → ∀ (θ φ wv : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 → ‖wv‖ ≤ 1 →
                S₁'.torusMap j' (torusThickMap θ φ wv) = S₁.torusMap j (torusThickMap φ θ (-wv))) →
              (f_tgt = .second → ∀ (θ φ wv : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 → ‖wv‖ ≤ 1 →
                S₁'.torusMap j' (torusThickMap θ φ wv) = S₁.torusMap j (torusThickMap θ φ wv)) →
              Disjoint Z (S₁'.torusMap j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α ρ) ''
                {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
                  ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) := by
  cases f_tgt
  · obtain ⟨ρ_z, hρ, hfn⟩ :=
      uniDrv_Kproj_disj_of_disj_outletCircle r₁ p_j .first hWo hΦ_cd hr₁_W hZ_cl hZ_disj_circ
    refine ⟨ρ_z, hρ, fun {K_obs b₁} S₁ j {ρ_tor} h1 h2 h3 htor => ?_⟩
    obtain ⟨δ, hδ, hf⟩ := hfn S₁ j h1 h2 h3 htor
    exact ⟨δ, hδ, fun {α ρ} ha0 ha16 haφ hr0 hr {b₁'} S₁' j' ht1 _ =>
      hf ha0 ha16 haφ hr0 hr S₁' j' (ht1 rfl)⟩
  · obtain ⟨ρ_z, hρ, hfn⟩ :=
      uniDrv_Kproj_disj_of_disj_outletCircle r₁ p_j .second hWo hΦ_cd hr₁_W hZ_cl hZ_disj_circ
    refine ⟨ρ_z, hρ, fun {K_obs b₁} S₁ j {ρ_tor} h1 h2 h3 htor => ?_⟩
    obtain ⟨δ, hδ, hf⟩ := hfn S₁ j h1 h2 h3 htor
    exact ⟨δ, hδ, fun {α ρ} ha0 ha16 haφ hr0 hr {b₁'} S₁' j' _ ht2 =>
      hf ha0 ha16 haφ hr0 hr S₁' j' (ht2 rfl)⟩

omit [SecondCountableTopology M] in
private lemma uniDrv_Kproj_disj_r3Dual_of_torMap
    {K_obs : Set M} {b₁ b₁' : FramedDiskBoundary M K_obs}
    (r₁ r_dual : FramedSurface)
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hΦ_inj : InjOn Φ W)
    {e_r1 : OpenPartialHomeomorph (r₁.sites.ambientSurface × ℂ) complexTwoSpace}
    {U_surf1 : Set r₁.sites.ambientSurface} {ρ_tube1 : ℝ}
    (he1_eq : ⇑e_r1 = r₁.chart)
    (hsurf1_sub : r₁.sites.surface ⊆ U_surf1)
    (htube1_sub : U_surf1 ×ˢ ball (0 : ℂ) ρ_tube1 ⊆ e_r1.source ∩ r₁.chart ⁻¹' W)
    (p_j : r₁.sites.sites) (f_tgt : TorusFactor)
    (S₁ : SmoothModelSurfaceStage4D b₁) (j : Fin S₁.toThickened.genus)
    (S₁' : SmoothModelSurfaceStage4D b₁') (j' : Fin S₁'.toThickened.genus)
    (hS1'_torMap : ∀ (θ φ wv : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 → ‖wv‖ ≤ 1 →
      S₁'.torusMap j' (torusThickMap θ φ wv) =
        match f_tgt with
        | .first => S₁.torusMap j (torusThickMap φ θ (-wv))
        | .second => S₁.torusMap j (torusThickMap θ φ wv))
    {ρ_tor : ℝ} (hρtor0 : 0 < ρ_tor) (hρtor_le : ρ_tor ≤ 1 / (16 * Real.pi))
    (hρtor_tube : ρ_tor < ρ_tube1)
    (hS1_tor : ∀ z : Euc4, S₁.torusMap j z =
      Φ (r₁.chart (Prod.map (r₁.sites.torusInclusion p_j.1) id
        (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor 1 z))))
    (hRdual_split : ∀ y ∈ Φ '' r_dual.image,
      y ∉ S₁.toThickened.thickening ∨
      ∃ z_d : ℂ, 1 - ρ_tube1 < ‖z_d‖ ∧ ‖z_d‖ ≤ 1 ∧
        y = Φ (r₁.chart (r₁.sites.outletChart p_j.1 (p1bStep3_swapFactor f_tgt) 1 (z_d, 0))))
    {α ρ : ℝ} (hα0 : 0 < α) (hα16 : α ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ Real.sin α / 8) :
    Disjoint (Φ '' r_dual.image)
      (S₁'.torusMap j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α ρ) ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) := by
  have hraw := p1bStep3A_Kproj_disj_r3Dual r₁ r_dual hΦ_inj he1_eq hsurf1_sub htube1_sub
    p_j f_tgt S₁ j hρtor0 hρtor_le hρtor_tube hS1_tor hRdual_split hα0 hα16 hρ0 hρ
  rw [Set.disjoint_left] at hraw ⊢
  rintro y hy ⟨_, ⟨z, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩
  refine hraw hy ⟨_, ⟨z, ⟨h1, h2, h3⟩, rfl⟩, ?_⟩
  rw [Function.comp_apply, p1bStep3A_extRadUnitProj_modelLinkingAnnulus4D hα0 hα16 hρ0 hρ h1 h2 h3]
  set u := (euc4ToEuc2Prod z).1; set v := (euc4ToEuc2Prod z).2
  set θ : Euc2 := ‖u‖⁻¹ • u
  set φ_a : ℝ := (1 / 8 : ℝ) * (2 * (‖u‖ - 1)) * (Real.sin α + ρ * v 1)
  set φ : Euc2 := rotAngle2D φ_a torusAntiE0
  set wv : Euc2 := rotAngle2D (Real.pi * (1 - 2 * (‖u‖ - 1)) - (1 / 8 : ℝ) * ρ * v 0) torusBaseE0
  have hθ1 : ‖θ‖ = 1 := by
    dsimp [θ]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)]
  have hφ1 : ‖φ‖ = 1 := by dsimp [φ]; rw [norm_rotAngle2D, norm_torusAntiE0]
  have hwv1 : ‖wv‖ = 1 := by dsimp [wv]; rw [norm_rotAngle2D, norm_torusBaseE0]
  rw [hS1'_torMap θ φ wv hθ1 hφ1 hwv1.le]
  cases f_tgt
  · change S₁.torusMap j (p1bStep3A_torusSwapInv (torusThickMap θ φ wv)) = _
    rw [p1bStep3A_torusSwapInv_torusThickMap hθ1 hφ1 (by linarith)]
  · rfl

omit [SecondCountableTopology M] in
private lemma uniDrv_openCapsCarrier_subset_capsCarrier
    {K_obs : Set M} :
    ∀ {d : ℕ} {b : FramedDiskBoundary M K_obs} (G : SmoothModelGrope4D b d),
      SmoothModelGrope4D.openCapsCarrier G ⊆ SmoothModelGrope4D.capsCarrier G
  | 0, _, _ => image_subset_range _ _
  | _ + 1, _, G => union_subset_union
      (iUnion_mono fun j => uniDrv_openCapsCarrier_subset_capsCarrier (G.childA j))
      (iUnion_mono fun j => uniDrv_openCapsCarrier_subset_capsCarrier (G.childB j))

set_option maxHeartbeats 1500000 in
/-- Stage-1 obstacle & side-separated box setup (opaque `K_colL, K_for, W_k, Z_nTor, U_box_h1`). -/
private theorem uniDrv_step0_stage1_obstacles
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (S0 : P1BStep3Stage0Data C1)
    (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) :
    let T6 := C1.T6 k
    let dec := S0.dec k
    let r₁ := dec.r₁
    let i₁d : r₁.Outlet := ⟨(i₁.1.1, p1bStep3_swapFactor i₁.1.2), Or.inl rfl⟩
    ∃ (K_colL K_for : Set M) (W_k : Set complexTwoSpace) (Z_nTor : Set M)
      (ρ_nTor : ℝ) (U_c1 : r₁.Outlet → Set complexTwoSpace) (ρ_side : ℝ)
      (U_box_h1 : Set complexTwoSpace),
      IsClosed K_colL ∧ K_colL = Set.range T6.collar.collarMap ∪ T6.Φ '' T6.L ∧
      IsClosed K_for ∧ (∀ l : OG.κ, k ≠ l → (C1.T6 l).baseCarrier ⊆ K_for) ∧
      (∀ y ∈ K_for, ∃ l : OG.κ, k ≠ l ∧ y ∈ (C1.T6 l).baseCarrier) ∧
      IsOpen W_k ∧ W_k ⊆ T6.W ∧ IsOpen (T6.Φ '' W_k) ∧
      Disjoint (T6.Φ '' W_k) OG.obstacleWExt ∧ Disjoint (T6.Φ '' W_k) K_for ∧
      T6.tower.support ⊆ W_k ∧
      IsClosed Z_nTor ∧
      (∀ l : OG.κ, k ≠ l → (C1.T6 l).baseCarrier ⊆ Z_nTor) ∧
      (∀ (l : OG.κ) (t : (C1.T6 l).tower.Terminal),
        Set.range (S0.cap7_gp l t).disc.disc.core ⊆ Z_nTor) ∧
      (∀ (j₁ : r₁.Outlet) (i₂ : (dec.r₂ j₁).Outlet),
        T6.Φ '' (dec.h₂ j₁ i₂).support ⊆ Z_nTor) ∧
      (∀ j₁ : r₁.Outlet, j₁ ≠ i₁ → j₁ ≠ i₁d → T6.Φ '' (dec.h₁ j₁).support ⊆ Z_nTor) ∧
      0 < ρ_nTor ∧
      r₁.surface.chart '' ((r₁.surface.sites.torusInclusion i₁.1.1.1 '' puncturedTorus) ×ˢ
        closedBall (0 : ℂ) ρ_nTor) ⊆ W_k ∩ T6.Φ ⁻¹' Z_nTorᶜ ∧
      0 < ρ_side ∧
      (∀ o : r₁.Outlet, IsOpen (U_c1 o)) ∧
      (∀ o : r₁.Outlet, U_c1 o ⊆ W_k) ∧
      (∀ o : r₁.Outlet, (dec.h₁ o).interiorSupport ⊆ U_c1 o) ∧
      (∀ o : r₁.Outlet, Disjoint (U_c1 o) r₁.support) ∧
      Pairwise (fun o₁ o₂ : r₁.Outlet => Disjoint (U_c1 o₁) (U_c1 o₂)) ∧
      (∀ (o₁ o₂ : r₁.Outlet), o₁ ≠ o₂ → ∀ (t : twoTorus) (w : ℂ), t ∈ puncturedTorus → ‖w‖ ≤ ρ_side →
        (o₂.1.2 = .first → 0 < w.re) → (o₂.1.2 = .second → w.re < 0) →
        r₁.surface.chart (r₁.surface.sites.torusInclusion o₂.1.1.1 t, w) ∉ U_c1 o₁) ∧
      IsOpen U_box_h1 ∧ U_box_h1 ⊆ W_k ∧ U_box_h1 ⊆ U_c1 i₁d ∧
      Disjoint (T6.Φ '' U_box_h1) K_colL ∧
      (dec.h₁ i₁d).interiorSupport ⊆ U_box_h1 ∧
      Disjoint U_box_h1 r₁.support ∧
      (∀ j₁ : r₁.Outlet, j₁ ≠ i₁d → Disjoint U_box_h1 (dec.h₁ j₁).support) := by
  classical
  intro T6 dec r₁ i₁d
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
  have : Finite r₁.Outlet := inferInstance
  have (a : r₁.Outlet) : Finite (dec.r₂ a).Outlet := inferInstance
  have ha₁ : (Tower.attach r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  let K_colL : Set M := Set.range T6.collar.collarMap ∪ T6.Φ '' T6.L
  have hKcolL_cl : IsClosed K_colL :=
    ((isCompact_range T6.collar.isEmbedding.continuous).union
      (T6.compactL.image_of_continuousOn (T6.smooth.continuousOn.mono (subset_union_right.trans T6.base_sub)))).isClosed
  let K_for : Set M := ⋃ l : {l : OG.κ // l ≠ k}, (C1.T6 l.1).baseCarrier
  have hKfor_cl : IsClosed K_for :=
    ((p1bStep3_t6_baseCarrier_locallyFinite C1.T6).comp_injective Subtype.val_injective).isClosed_iUnion
      fun l => (C1.T6 l.1).isCompact_baseCarrier.isClosed
  have hCap_lf : LocallyFinite (fun a : Σ l : OG.κ, (C1.T6 l).tower.Terminal =>
      Set.range (S0.cap7_gp a.1 a.2).disc.disc.core) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite C1.T6 (m_eps := 1) (m_del := 1) (by omega) (by omega)
      (fun l t => Set.range (S0.cap7_gp l t).disc.disc.core)
      (fun l t _ hx => routeB_cap7_gp_mixedChain_1_1 S0 l t hx)
  let Z_cap7_all : Set M := ⋃ a : Σ l : OG.κ, (C1.T6 l).tower.Terminal,
    Set.range (S0.cap7_gp a.1 a.2).disc.disc.core
  have hZcap7_cl : IsClosed Z_cap7_all :=
    hCap_lf.isClosed_iUnion fun a => (isCompact_range (S0.cap7_gp a.1 a.2).disc.disc.core.continuous).isClosed
  let Z_all_h2 : Set M := ⋃ a : Σ j₁ : r₁.Outlet, (dec.r₂ j₁).Outlet, T6.Φ '' (dec.h₂ a.1 a.2).support
  have hh2_sub_W : ∀ (j₁ : r₁.Outlet) (i₂ : (dec.r₂ j₁).Outlet), (dec.h₂ j₁ i₂).support ⊆ T6.W := fun j₁ i₂ x hx =>
    (subset_union_left.trans T6.base_sub)
      (dec.eq₁.symm ▸ Tower.child_subset dec.h₁ j₁ (dec.eq₂ j₁ ▸ Tower.child_subset (dec.h₂ j₁) i₂ hx))
  have hZallh2_cl : IsClosed Z_all_h2 :=
    isClosed_iUnion_of_finite fun a =>
      ((dec.h₂ a.1 a.2).compact_support.image_of_continuousOn (T6.smooth.continuousOn.mono (hh2_sub_W a.1 a.2))).isClosed
  let Z_oth_h1 : Set M := ⋃ a : {j₁ : r₁.Outlet // j₁ ≠ i₁ ∧ j₁ ≠ i₁d}, T6.Φ '' (dec.h₁ a.1).support
  have hh1_sub_W : ∀ j₁ : r₁.Outlet, (dec.h₁ j₁).support ⊆ T6.W := fun j₁ x hx =>
    (subset_union_left.trans T6.base_sub) (dec.eq₁.symm ▸ Tower.child_subset dec.h₁ j₁ hx)
  have hZoth1_cl : IsClosed Z_oth_h1 :=
    isClosed_iUnion_of_finite fun a =>
      ((dec.h₁ a.1).compact_support.image_of_continuousOn (T6.smooth.continuousOn.mono (hh1_sub_W a.1))).isClosed
  let W_k : Set complexTwoSpace := T6.W ∩ T6.Φ ⁻¹' K_forᶜ
  have hWk_o : IsOpen W_k := T6.smooth.continuousOn.isOpen_inter_preimage T6.openW hKfor_cl.isOpen_compl
  have hWk_sub : W_k ⊆ T6.W := inter_subset_left
  have hTow_Wk : T6.tower.support ⊆ W_k := fun x hx =>
    ⟨T6.base_sub (Or.inl hx), fun hfor => by
      rcases mem_iUnion.mp hfor with ⟨⟨l, hlk⟩, hl⟩
      exact Set.disjoint_left.mp (p1bStep3_t6_baseCarrier_pairwise_disjoint C1.T6 hlk.symm)
        (Or.inl ⟨x, Or.inl hx, rfl⟩) hl⟩
  have hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ T6.Φ W_k := T6.smooth.mono hWk_sub
  have hΦ_bij : ∀ y ∈ W_k, Function.Bijective (fderiv ℝ (chartAt Euc4 (T6.Φ y) ∘ T6.Φ) y) :=
    fun y hy => T6.regular y (hWk_sub hy)
  have hΦWk_o : IsOpen (T6.Φ '' W_k) := p1bStep3_open_image_of_contMDiff_bij hWk_o hΦ_cd hΦ_bij hWk_o Subset.rfl
  have hWk_obs : Disjoint (T6.Φ '' W_k) OG.obstacleWExt := by
    rw [Set.disjoint_left]; intro y hy hObs
    exact H5.U_sub_ext k (T6.image_sub (image_mono hWk_sub hy)) hObs
  have hWk_for : Disjoint (T6.Φ '' W_k) K_for := by
    rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hF; exact hx.2 hF
  have hr₁_Wk : r₁.surface.image ⊆ W_k := fun x hx =>
    hTow_Wk (dec.eq₁.symm ▸ Tower.stage dec.h₁ (r₁.body hx))
  have hT1_Wk : (Tower.attach r₁ dec.h₁).support ⊆ W_k := dec.eq₁ ▸ hTow_Wk
  have hZcap7_disj_b5 : Disjoint Z_cap7_all (T6.Φ '' dec.body5Support) := by
    rw [Set.disjoint_left]; rintro y hy ⟨z, hz5, rfl⟩
    rcases mem_iUnion.mp hy with ⟨⟨l, t⟩, ⟨u, hEq⟩⟩
    by_cases hlk : l = k
    · subst hlk
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp u.2) with hlt1 | heq1
      · exact Set.disjoint_left.mp (S0.cap7_open_base l t l)
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hlt1, hEq⟩
          (Or.inl ⟨z, Or.inl (dec.body5Support_subset hz5), rfl⟩)
      · let q : complexTwoSpace := (complexToEuc2CLE_A8.symm u.1, 0)
        have hq_att : q ∈ attachingCircle := attachingCircle_iff.mpr
          ⟨by simp [q, complexToEuc2CLE_A8_symm_norm, heq1], rfl⟩
        have hcol_q := (S0.cap7_gp l t).collar.self_of_nhdsSet hq_att
        change T6.Φ ((T6.tower.terminalBoundary t).chart q) =
          (S0.cap7_gp l t).disc.disc.extMap (complexTwoToEuc4CLE_A8 q) at hcol_q
        have hq_euc : complexTwoToEuc4CLE_A8 q = handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
          simp [q, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
        rw [hq_euc, (S0.cap7_gp l t).disc.disc.extMap_eq] at hcol_q
        let sig := dec.terminalToSigma t
        have ht_eq : dec.terminalToSigma.symm sig = t := dec.terminalToSigma.symm_apply_apply t
        obtain ⟨_, hsupp_eq, _, hout_disj_b5, _⟩ :=
          uniDrv_stage6_outlet_disj_body5_and_other6 dec T6.admissible sig.1 sig.2
        have hmem_out : (T6.tower.terminalBoundary t).chart q ∈ ((dec.stage6 sig.1).outletCircle sig.2).support := by
          rw [← hsupp_eq, ht_eq]; exact ⟨q, hq_att, rfl⟩
        have hpt_W : (T6.tower.terminalBoundary t).chart q ∈ T6.W :=
          T6.base_sub (Or.inl (T6.tower.outlet_subset t ⟨q, hq_att, rfl⟩))
        have hz_W : z ∈ T6.W := T6.base_sub (Or.inl (dec.body5Support_subset hz5))
        have hzx := T6.injective hpt_W hz_W (hcol_q.trans hEq)
        exact Set.disjoint_left.mp hout_disj_b5 hmem_out (hzx ▸ hz5)
    · exact Set.disjoint_left.mp (S0.cap7_foreign_base l t k hlk)
        ((S0.cap7_gp l t).disc.disc.range_core_subset ⟨u, hEq⟩)
        (Or.inl ⟨z, Or.inl (dec.body5Support_subset hz5), rfl⟩)
  let Z_nTor : Set M := K_for ∪ Z_cap7_all ∪ Z_all_h2 ∪ Z_oth_h1
  have hZnTor_cl : IsClosed Z_nTor := ((hKfor_cl.union hZcap7_cl).union hZallh2_cl).union hZoth1_cl
  have hZnTor_disj_tor1 : Disjoint Z_nTor
      (T6.Φ '' (r₁.surface.chart '' ((r₁.surface.sites.torusInclusion i₁.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ)))) := by
    rw [Set.disjoint_left]
    rintro y hy ⟨_, ⟨⟨s, w⟩, ⟨⟨t_p, ht_p, rfl⟩, hw⟩, rfl⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    have hs_mem : r₁.surface.sites.torusInclusion i₁.1.1.1 t_p ∈ r₁.surface.sites.surface :=
      r₁.surface.sites.torus_mem_surface i₁.1.1.2 t_p ht_p
    have hx_r1 : r₁.surface.chart (r₁.surface.sites.torusInclusion i₁.1.1.1 t_p, 0) ∈ r₁.surface.image :=
      ⟨_, hs_mem, rfl⟩
    have hx_W : r₁.surface.chart (r₁.surface.sites.torusInclusion i₁.1.1.1 t_p, 0) ∈ T6.W :=
      hWk_sub (hr₁_Wk hx_r1)
    rcases hy with ((hF | hC) | hH2) | hO1
    · exact Set.disjoint_left.mp hWk_for ⟨_, hr₁_Wk hx_r1, rfl⟩ hF
    · exact Set.disjoint_left.mp hZcap7_disj_b5 hC
        ⟨_, Or.inl (Or.inl (Or.inl (Or.inl (r₁.body hx_r1)))), rfl⟩
    · rcases mem_iUnion.mp hH2 with ⟨⟨j₁, i₂⟩, ⟨z, hz, hEq⟩⟩
      have hzx := T6.injective (hh2_sub_W j₁ i₂ hz) hx_W hEq
      exact Set.disjoint_left.mp (ft01_h2_disj_r1 dec T6.admissible j₁ i₂) hz (hzx ▸ r₁.body hx_r1)
    · rcases mem_iUnion.mp hO1 with ⟨⟨j₁, hj₁_ne1, hj₁_ned⟩, ⟨z, hz, hEq⟩⟩
      have hzx := T6.injective (hh1_sub_W j₁ hz) hx_W hEq
      have hmem_c : z ∈ (dec.h₁ j₁).attachingBoundary.support :=
        ha₁.contact j₁ ▸ ⟨hzx ▸ r₁.body hx_r1, hz⟩
      rw [(ha₁.entry j₁).framedCircle_image_eq, TowerStage.outletCircle, FramedCircle.image_eq_range_circle] at hmem_c
      rcases hmem_c with ⟨θ, hθ⟩
      rw [FramedSurface.circle_outgoingBoundary] at hθ
      have hpl := r₁.surface.embeddingOn_parametrization.injOn
        (r₁.surface.sites.axisCircles_subset_interior (r₁.surface.sites.generatingCircle_axisCircles j₁.1.1.2 j₁.1.2 θ)).1
        hs_mem (hθ.trans hzx)
      have hp_eq := (r₁.surface.sites.torusInclusion_eq j₁.1.1.2 i₁.1.1.2
        (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes j₁.1.2 θ)))
        (puncturedTorus_subset_chart ht_p) hpl).1
      have hsite_eq : j₁.1.1 = i₁.1.1 := Subtype.ext hp_eq
      cases hf1 : j₁.1.2 <;> cases hf2 : i₁.1.2
      · exact hj₁_ne1 (Subtype.ext (Prod.ext hsite_eq (hf1.trans hf2.symm)))
      · exact hj₁_ned (Subtype.ext (Prod.ext hsite_eq (by simp [i₁d, hf1, hf2, p1bStep3_swapFactor])))
      · exact hj₁_ned (Subtype.ext (Prod.ext hsite_eq (by simp [i₁d, hf1, hf2, p1bStep3_swapFactor])))
      · exact hj₁_ne1 (Subtype.ext (Prod.ext hsite_eq (hf1.trans hf2.symm)))
  have hKtor1_cpt : IsCompact (r₁.surface.sites.torusInclusion i₁.1.1.1 '' puncturedTorus) :=
    isCompact_puncturedTorus.image_of_continuousOn
      ((r₁.surface.sites.diffeoOn_torusInclusion i₁.1.1.2).cont.mono puncturedTorus_subset_chart)
  have hKtor1_sub : r₁.surface.sites.torusInclusion i₁.1.1.1 '' puncturedTorus ⊆ r₁.surface.sites.surface := by
    rintro _ ⟨t_p, ht_p, rfl⟩; exact r₁.surface.sites.torus_mem_surface i₁.1.1.2 t_p ht_p
  obtain ⟨ρ_nTor, hρnTor_pos, hρnTor_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₁.surface hWk_o hr₁_Wk hKtor1_cpt hKtor1_sub
      (hΦ_cd.continuousOn.isOpen_inter_preimage hWk_o hZnTor_cl.isOpen_compl) (by
        rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        have hw0 : w = 0 := hw; subst hw0
        exact ⟨hr₁_Wk ⟨s, hKtor1_sub hs, rfl⟩,
          Set.disjoint_right.mp hZnTor_disj_tor1 ⟨_, ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩, rfl⟩⟩)
  obtain ⟨U_c1, ρ_side, hρside_pos, hUc1_o, hUc1_sub, hUc1_int, hUc1_disj, hUc1_pw, hUc1_side⟩ :=
    p1bStep3_oai_child_sideSeparatedBoxes ha₁ hWk_o hT1_Wk hWk_o ((Tower.nostrict _).trans hT1_Wk)
  let U_box_h1 : Set complexTwoSpace := U_c1 i₁d ∩ T6.Φ ⁻¹' K_colLᶜ
  have hUboxh1_o : IsOpen U_box_h1 :=
    (hΦ_cd.continuousOn.mono (hUc1_sub i₁d)).isOpen_inter_preimage (hUc1_o i₁d) hKcolL_cl.isOpen_compl
  have hUboxh1_Wk : U_box_h1 ⊆ W_k := inter_subset_left.trans (hUc1_sub i₁d)
  have hUboxh1_int : (dec.h₁ i₁d).interiorSupport ⊆ U_box_h1 := fun x hx =>
    ⟨hUc1_int i₁d hx, fun hCL => Set.disjoint_left.mp (hCol k dec i₁d) hCL ⟨x, hx.1, rfl⟩⟩
  have hUboxh1_disj_r1 : Disjoint U_box_h1 r₁.support := (hUc1_disj i₁d).mono_left inter_subset_left
  have hUboxh1_disj_other : ∀ j₁ : r₁.Outlet, j₁ ≠ i₁d → Disjoint U_box_h1 (dec.h₁ j₁).support := by
    intro j₁ hne; rw [Set.disjoint_left]; intro x hx1 hx2
    by_cases hb : x ∈ (dec.h₁ j₁).attachingBoundary.support
    · exact Set.disjoint_left.mp hUboxh1_disj_r1 hx1
        (((ha₁.entry j₁).framedCircle_image_eq ▸ (r₁.tips j₁).trans r₁.nostrict) hb)
    · exact Set.disjoint_left.mp (hUc1_pw hne.symm) hx1.1 (hUc1_int j₁ ⟨hx2, hb⟩)
  refine ⟨K_colL, K_for, W_k, Z_nTor, ρ_nTor, U_c1, ρ_side, U_box_h1,
    hKcolL_cl, rfl, hKfor_cl,
    fun l hkl y hy => mem_iUnion.mpr ⟨⟨l, hkl.symm⟩, hy⟩,
    fun y hy => by rcases mem_iUnion.mp hy with ⟨⟨l, hlk⟩, hl⟩; exact ⟨l, hlk.symm, hl⟩,
    hWk_o, hWk_sub, hΦWk_o, hWk_obs, hWk_for, hTow_Wk,
    hZnTor_cl,
    fun l hkl y hy => Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨l, hkl.symm⟩, hy⟩))),
    fun l t y hy => Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, t⟩, hy⟩))),
    fun j₁ i₂ y hy => Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j₁, i₂⟩, hy⟩)),
    fun j₁ h1 hd y hy => Or.inr (mem_iUnion.mpr ⟨⟨j₁, h1, hd⟩, hy⟩),
    hρnTor_pos,
    (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith only [hρnTor_pos])))).trans hρnTor_sub,
    hρside_pos, hUc1_o, hUc1_sub, hUc1_int, hUc1_disj, hUc1_pw, hUc1_side,
    hUboxh1_o, hUboxh1_Wk, inter_subset_left,
    Set.disjoint_left.mpr (by rintro _ ⟨x, hx, rfl⟩ hCL; exact hx.2 hCL),
    hUboxh1_int, hUboxh1_disj_r1, hUboxh1_disj_other⟩

set_option maxHeartbeats 6000000 in
/-- **Stage-2 Balanced Dual-Sphere Factory (`p1bStep3_uniDrv_build_stage2_dualSphere`)**:
Constructs a complete `S_raw k i₁ : P1BStep3Stage2DualSphere (C1.T6 k) (S0.dec k) i₁` inside
mixed-chain radius `(1, 4)` avoiding foreign `baseCarrier`, all `cap7_gp`/`h₂` on `mvfClosedCarrier`,
and ALL `(-)`-side Stage-2 children `(dec.h₂ l j₁ i₂⁻).support` on `closedCarrier`! -/
theorem p1bStep3_uniDrv_build_stage2_dualSphere
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (S0 : P1BStep3Stage0Data C1)
    (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) :
    ∃ S : P1BStep3Stage2DualSphere (C1.T6 k) (S0.dec k) i₁,
      (∀ l : OG.κ, k ≠ l → Disjoint S.closedCarrier (C1.T6 l).baseCarrier) ∧
      (∀ (l : OG.κ) (t : (C1.T6 l).tower.Terminal),
        Disjoint S.mvfClosedCarrier (Set.range (S0.cap7_gp l t).disc.disc.core)) ∧
      (∀ (i₁' : (S0.dec k).r₁.Outlet) (i₂ : ((S0.dec k).r₂ i₁').Outlet),
        Disjoint S.mvfClosedCarrier ((C1.T6 k).Φ '' ((S0.dec k).h₂ i₁' i₂).support)) ∧
      (∀ x ∈ S.closedCarrier,
        P1BStep3MixedChain r ε 1 4 x ((C1.T6 k).collar.collarMap p1bStep3_t6_anchorCollarPt)) ∧
      (∀ (l : OG.κ) (j₁ : (S0.dec l).r₁.Outlet) (i₂ : ((S0.dec l).r₂ j₁).Outlet),
        (S0.dec l).isPlus2 i₂ = false →
        Disjoint S.closedCarrier ((C1.T6 l).Φ '' ((S0.dec l).h₂ j₁ i₂).support)) := by
  classical
  let T6 := C1.T6 k
  let dec := S0.dec k
  let r₁ := dec.r₁
  let r₂ := dec.r₂ i₁
  let i₁d : r₁.Outlet := ⟨(i₁.1.1, p1bStep3_swapFactor i₁.1.2), Or.inl rfl⟩
  let r₂d := dec.r₂ i₁d
  have hi₁_ne : i₁d ≠ i₁ := fun h =>
    p1bStep3_swapFactor_ne i₁.1.2 (congrArg (fun o : r₁.Outlet => o.1.2) h)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have ha₁ : (Tower.attach r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have hne₁ : r₁.surface.sites.sites.Nonempty := let x := Classical.choice dec.ne₁; ⟨x.1, x.2⟩
  have hne₂ : r₂.surface.sites.sites.Nonempty := let x := Classical.choice (dec.ne₂ i₁); ⟨x.1, x.2⟩
  -- Steps 1–2: Opaque global obstacles, clean `W_k`, and side-separated Stage-1 boxes!
  obtain ⟨K_colL, K_for, W_k, Z_nTor, ρ_nTor, U_c1, ρ_side, U_box_h1,
      hKcolL_cl, hKcolL_eq, hKfor_cl, hFor_sub_Kfor, hKfor_elim,
      hWk_o, hWk_sub, hΦWk_o, hWk_obs, hWk_for, hTow_Wk,
      hZnTor_cl, hFor_sub_nTor, hCap7_sub_nTor, hH2_sub_nTor, hOth1_sub_nTor,
      hρnTor_pos, hρnTor_sub,
      hρside_pos, hUc1_o, hUc1_sub, hUc1_int, hUc1_disj, hUc1_pw, hUc1_side,
      hUboxh1_o, hUboxh1_Wk, hUboxh1_sub_Uc1, hUboxh1_disj_colL, hUboxh1_int,
      hUboxh1_disj_r1, hUboxh1_disj_other⟩ :=
    uniDrv_step0_stage1_obstacles C1 hCol S0 k i₁
  have hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ T6.Φ W_k := T6.smooth.mono hWk_sub
  have hΦ_bij : ∀ y ∈ W_k, Function.Bijective (fderiv ℝ (chartAt Euc4 (T6.Φ y) ∘ T6.Φ) y) :=
    fun y hy => T6.regular y (hWk_sub hy)
  have hΦ_inj : InjOn T6.Φ W_k := T6.injective.mono hWk_sub
  have hr₁_Wk : r₁.surface.image ⊆ W_k := fun x hx =>
    hTow_Wk (dec.eq₁.symm ▸ Tower.stage dec.h₁ (r₁.body hx))
  have hh1d_Wk : (dec.h₁ i₁d).support ⊆ W_k := fun x hx =>
    hTow_Wk (dec.eq₁.symm ▸ Tower.child_subset dec.h₁ i₁d hx)
  have hh1_Wk : (dec.h₁ i₁).support ⊆ W_k := fun x hx =>
    hTow_Wk (dec.eq₁.symm ▸ Tower.child_subset dec.h₁ i₁ hx)
  have hr₂_Wk : r₂.surface.image ⊆ W_k := fun x hx =>
    hh1_Wk (dec.eq₂ i₁ ▸ Tower.stage (dec.h₂ i₁) (r₂.body hx))
  -- Step 3: Parameters `η₁, η_c, δ_c, Λ_c`, collar tubes, `O_bs` for `S_B`, and Mode-II lift of `dec.h₁ i₁d`!
  obtain ⟨η₁_0, hη₁0_pos, hη₁0_half, hη₁0_sites⟩ := p1bStep3_sites_exists_eta r₁.surface.sites
  obtain ⟨η₂_0, hη₂0_pos, hη₂0_half, hη₂0_sites⟩ := p1bStep3_sites_exists_eta r₂.surface.sites
  obtain ⟨η₂d_0, hη₂d0_pos, hη₂d0_half, hη₂d0_sites⟩ := p1bStep3_sites_exists_eta r₂d.surface.sites
  obtain ⟨e_r1, U_surf1, _, _, ρ_tube1, _, _, he_eq1, _, hsurf1_sub, hρt1_pos, htube1_sub, _⟩ :=
    p1bStep3_oai_stage_openTube r₁.surface hWk_o hr₁_Wk
  obtain ⟨e_r2, U_surf2, _, _, ρ_tube2, _, _, he_eq2, _, hsurf2_sub, hρt2_pos, htube2_sub, _⟩ :=
    p1bStep3_oai_stage_openTube r₂.surface hWk_o hr₂_Wk
  obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
  have hOut1_eq (o : r₁.Outlet) :
      (r₁.outletCircle o).chart = r₁.surface.chart ∘ r₁.surface.sites.outletChart o.1.1.1 o.1.2 1 := by
    rw [TowerStage.outletCircle, r₁.surface.outgoingBoundary_eq, r₁.freeFactorUntwisted o.1 o.2]
  obtain ⟨V_gd, hVgd_nhd, hVgd_eq⟩ := Filter.eventually_iff_exists_mem.mp (ha₁.entry i₁d)
  obtain ⟨V_gd', hVgd'_o, hVgd'_att, hVgd'_mem⟩ := _root_.mem_nhdsSet_iff_exists.mp hVgd_nhd
  obtain ⟨ε_gd, hεgd_pos, hεgd_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hVgd'_o hVgd'_att
  obtain ⟨V_gs, hVgs_nhd, hVgs_eq⟩ := Filter.eventually_iff_exists_mem.mp (ha₁.entry i₁)
  obtain ⟨V_gs', hVgs'_o, hVgs'_att, hVgs'_mem⟩ := _root_.mem_nhdsSet_iff_exists.mp hVgs_nhd
  obtain ⟨ε_gs, hεgs_pos, hεgs_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hVgs'_o hVgs'_att
  -- Open thickening around `attachingCircle` in `r₂d.surface.attachingBoundary.chart` avoiding `K_colL`!
  obtain ⟨O_b1d, hOb1d_o, hatt_Ob1d, hOb1d_emb⟩ :=
    r₂d.surface.attachingBoundary.diffeoOn.embeddingOn.extends_to_open isCompact_attachingCircle
  let O_ga_colL : Set complexTwoSpace :=
    O_b1d ∩ r₂d.surface.attachingBoundary.chart ⁻¹' (W_k ∩ T6.Φ ⁻¹' K_colLᶜ)
  have hOgacl_o : IsOpen O_ga_colL :=
    hOb1d_emb.cont.isOpen_inter_preimage hOb1d_o
      (hΦ_cd.continuousOn.isOpen_inter_preimage hWk_o hKcolL_cl.isOpen_compl)
  have hatt_Ogacl : attachingCircle ⊆ O_ga_colL := by
    intro q hq
    have hmem : r₂d.surface.attachingBoundary.chart q ∈ (dec.h₁ i₁d).support :=
      dec.eq₂ i₁d ▸ Tower.stage (dec.h₂ i₁d) (r₂d.body (r₂d.surface.attachingBoundary_subset_image ⟨q, hq, rfl⟩))
    exact ⟨hatt_Ob1d hq, hh1d_Wk hmem, fun hCL => Set.disjoint_left.mp (hCol k dec i₁d) (hKcolL_eq ▸ hCL) ⟨_, hmem, rfl⟩⟩
  obtain ⟨ε_cl_ga, hεclga_pos, hεclga_thick⟩ :=
    isCompact_attachingCircle.exists_thickening_subset_open hOgacl_o hatt_Ogacl
  -- Pick `η₁`, `η_c`, `δ_c`, `Λ_c`:
  let η₁ : ℝ := η₁_0 / 2
  have hη₁_pos : 0 < η₁ := half_pos hη₁0_pos
  have hη₁_half : η₁ < 1 / 2 := by dsimp [η₁]; linarith only [hη₁0_half, hη₁0_pos]
  have hη₁_sites : ∀ p ∈ r₁.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η₁ :=
    fun p hp => by dsimp [η₁]; linarith only [hη₁0_sites p hp, hη₁0_pos]
  obtain ⟨ρ_bdy1, hρbdy1_pos, hBdy1⟩ :=
    fplus_stage_polarBoundary (K := OG.obstacleWExt) r₁.surface hWk_o hΦ_cd hΦ_inj hr₁_Wk hWk_obs hη₁_pos hη₁_half
  obtain ⟨ρ_surf1, ρ_tube1s, hρsurf1_pos, hρt1s_pos, hSurf1⟩ :=
    p1bStep3_oaiStage_to_smoothModelSurface r₁.surface hne₁ hWk_o hΦ_cd hΦ_bij hΦ_inj hr₁_Wk hWk_obs
      hη₁_pos hη₁_half hη₁_sites
  obtain ⟨ε_far, hεfar_pos, hεfar_η2, hεfar_gs, hεfar_t1, hεfar_t1s⟩ :
      ∃ ε_far : ℝ, 0 < ε_far ∧ ε_far ≤ η₂_0 / 4 ∧ ε_far ≤ ε_gs / 2 ∧
        ε_far ≤ ρ_tube1 / 2 ∧ ε_far ≤ ρ_tube1s / 2 :=
    ⟨min (min (η₂_0 / 4) (ε_gs / 2)) (min (min (ρ_tube1 / 2) (ρ_tube1s / 2)) (1 / 4)),
      lt_min (lt_min (div_pos hη₂0_pos four_pos) (half_pos hεgs_pos))
        (lt_min (lt_min (half_pos hρt1_pos) (half_pos hρt1s_pos)) (by norm_num)),
      (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _),
      ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _),
      ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)⟩
  obtain ⟨η_c, hηc0, hηc_4, hηc_half, hηc_sites2, hηc_sites2d,
      hηc_t1, hηc_t1s, hηc_nTor, hηc_far, hηc_side, hηc_gd, hηc_gs, hηc_clga⟩ :
      ∃ η_c : ℝ, 0 < η_c ∧ η_c ≤ 1 / 4 ∧ η_c < 1 / 2 ∧
        (∀ p ∈ r₂.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η_c) ∧
        (∀ p ∈ r₂d.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η_c) ∧
        η_c ≤ ρ_tube1 / 2 ∧ η_c ≤ ρ_tube1s / 2 ∧ η_c ≤ ρ_nTor / 2 ∧ η_c ≤ ε_far / 2 ∧
        η_c ≤ ρ_side / 2 ∧ η_c ≤ ε_gd / 2 ∧ η_c ≤ ε_gs / 2 ∧ η_c ≤ ε_cl_ga / 2 := by
    let x := min (min (1 / 4) (min (η₂_0 / 2) (η₂d_0 / 2)))
      (min (min (min (ρ_tube1 / 2) (ρ_tube1s / 2)) (min (ρ_nTor / 2) (ε_far / 2)))
        (min (min (ρ_side / 2) (ε_gd / 2)) (min (ε_gs / 2) (ε_cl_ga / 2))))
    have hx4 : x ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
    refine ⟨x,
      lt_min (lt_min (by norm_num) (lt_min (half_pos hη₂0_pos) (half_pos hη₂d0_pos)))
        (lt_min (lt_min (lt_min (half_pos hρt1_pos) (half_pos hρt1s_pos)) (lt_min (half_pos hρnTor_pos) (half_pos hεfar_pos)))
          (lt_min (lt_min (half_pos hρside_pos) (half_pos hεgd_pos)) (lt_min (half_pos hεgs_pos) (half_pos hεclga_pos)))),
      hx4, by linarith only [hx4],
      fun p hp => by
        have hx2 : x ≤ η₂_0 / 2 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
        linarith only [hx2, hη₂0_sites p hp, hη₂0_pos],
      fun p hp => by
        have hx2d : x ≤ η₂d_0 / 2 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
        linarith only [hx2d, hη₂d0_sites p hp, hη₂d0_pos],
      (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_left _ _),
      (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_right _ _),
      (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_left _ _),
      (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_right _ _),
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_left _ _),
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_right _ _),
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _),
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)⟩
  let δ_c : ℝ := η_c / 8
  have hδc0 : 0 < δ_c := div_pos hηc0 (by norm_num)
  have hδc8 : δ_c ≤ 1 / 8 := by dsimp [δ_c]; linarith only [hηc_4]
  let Λ_c : ℝ := 1 / 4
  have hΛc0 : 0 < Λ_c := by norm_num
  have hΛc2 : Λ_c ≤ 1 / 2 := by norm_num
  -- Inner-core box `O_bs` for `S_B` (`r₂.surface`) strictly inside `U_c1 i₁`!
  obtain ⟨hKs2_cpt, hKs2_sub, hKs2_disj⟩ :=
    p1bStep3_oai_surface_innerCore_compact r₂.surface hηc0 hηc_half hηc_sites2
  let K_s20 : Set complexTwoSpace := r₂.surface.chart ''
    ((r₂.surface.sites.planeInclusion '' (r₂.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η_c / 8)) ∪
      ⋃ p ∈ r₂.surface.sites.sites, r₂.surface.sites.torusInclusion p '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))
  have hKs20_cpt : IsCompact K_s20 :=
    (hKs2_cpt.prod isCompact_singleton).image_of_continuousOn
      (r₂.surface.diffeoOn.cont.mono fun _ h => ⟨hKs2_sub h.1, h.2⟩)
  have hKs20_sub_Uc1 : K_s20 ⊆ U_c1 i₁ := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact hUc1_int i₁ (dec.eq₂ i₁ ▸ Tower.stageInterior_subset (dec.h₂ i₁)
      (Or.inl ⟨⟨s, hKs2_sub hs, rfl⟩, Set.disjoint_left.mp hKs2_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩⟩))
  obtain ⟨O_bs, hObs_o, hKs20_Obs, hObs_cl_cpt, hObs_cl_sub⟩ :=
    p1bStep3_compact_sub_open_closure hKs20_cpt (hUc1_o i₁) hKs20_sub_Uc1
  obtain ⟨ρ_Obs, hρObs_pos, hρObs_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₂.surface hWk_o hr₂_Wk hKs2_cpt hKs2_sub hObs_o hKs20_Obs
  obtain ⟨ρ_sep_s, hρseps_pos, hSep_s⟩ :=
    p1bStep3_oai_compact_disj_surfaceTube r₁.surface hWk_o hr₁_Wk hObs_cl_cpt
      ((hUc1_disj i₁).mono hObs_cl_sub r₁.body)
  -- Call `uniDrv_lift_stage1_child_modeII_extCollar` on `dec.h₁ i₁d`!
  obtain ⟨ρ_d_max, K_bd, K_ext_GA, E_caps_h1, hρd_pos, hKbd_cpt, hKbd_sub, hKextGA_cpt, hKextGA_base,
      hE1_cpt, hE1_sub_cap7, hE1_colL, hE1_for, hE1_b5, hE1_oth6, hE1_clean, hLiftGA⟩ :=
    uniDrv_lift_stage1_child_modeII_extCollar C1 hCol S0 k i₁d
      hWk_o hWk_sub hh1d_Wk hUboxh1_o hUboxh1_Wk hUboxh1_int
      hηc0 hηc_half hηc_sites2d hδc0 le_rfl hΛc0 hΛc2
  -- Call `p1bStep3A_oaiStage_to_smoothModelSurface_extCollar` on `r₂.surface` (`S_B`):
  obtain ⟨_, _, ρ_s_max, _, _, _, _, hρs_pos, _, _, hSurfSB⟩ :=
    p1bStep3A_oaiStage_to_smoothModelSurface_extCollar r₂.surface hne₂ hWk_o hΦ_cd hΦ_bij hΦ_inj
      hr₂_Wk hWk_obs hηc0 hηc_half hηc_sites2 hδc0 le_rfl hΛc0 hΛc2
  -- Surface-tube separation thresholds around `r₁.surface`:
  obtain ⟨ρ_sep_Kbd, hρsKbd_pos, hSep_Kbd⟩ :=
    p1bStep3_oai_compact_disj_surfaceTube r₁.surface hWk_o hr₁_Wk hKbd_cpt
      (hUboxh1_disj_r1.mono hKbd_sub r₁.body)
  obtain ⟨ρ_sep_E1, hρsE1_pos, hSep_E1⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₁.surface hWk_o hr₁_Wk
      r₁.surface.sites.isCompact_surface Subset.rfl
      (hΦ_cd.continuousOn.isOpen_inter_preimage hWk_o hE1_cpt.isClosed.isOpen_compl) (by
        rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        have hw0 : w = 0 := hw; subst hw0
        exact ⟨hr₁_Wk ⟨s, hs, rfl⟩, Set.disjoint_right.mp hE1_b5
          ⟨_, Or.inl (Or.inl (Or.inl (Or.inl (r₁.body ⟨s, hs, rfl⟩)))), rfl⟩⟩)
  obtain ⟨ρ_sep_KextGA, hρsKext_pos, hSep_KextGA⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₁.surface hWk_o hr₁_Wk
      r₁.surface.sites.isCompact_surface Subset.rfl
      (hΦ_cd.continuousOn.isOpen_inter_preimage hWk_o hKextGA_cpt.isClosed.isOpen_compl) (by
        rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        have hw0 : w = 0 := hw; subst hw0
        exact ⟨hr₁_Wk ⟨s, hs, rfl⟩, Set.disjoint_right.mp (hKextGA_base k)
          (Or.inl ⟨_, Or.inl (dec.eq₁.symm ▸ Tower.stage dec.h₁ (r₁.body ⟨s, hs, rfl⟩)), rfl⟩)⟩)
  obtain ⟨ρ_z_colL, hρzcolL_pos, hKproj_colL_fn⟩ :=
    uniDrv_Kproj_disj_of_disj_outletCircle_clean r₁.surface i₁.1.1 i₁.1.2 hWk_o hΦ_cd hr₁_Wk hKcolL_cl (by
      have hsub : (r₁.surface.outgoingBoundary (i₁.1.1, p1bStep3_swapFactor i₁.1.2)).support ⊆ (dec.h₁ i₁d).support := by
        change (r₁.outletCircle i₁d).support ⊆ (dec.h₁ i₁d).support
        rw [← (ha₁.entry i₁d).framedCircle_image_eq]
        intro x hx
        rw [dec.eq₂ i₁d] at hx ⊢
        exact Tower.stage (dec.h₂ i₁d) (r₂d.body (r₂d.surface.attachingBoundary_subset_image hx))
      rw [hKcolL_eq]
      exact (hCol k dec i₁d).mono_right (image_mono hsub))
  -- Outer band `hr2_band_sub_chart` for `r₂.surface`:
  have hr2_band_sub_chart : ∀ z : ℂ, 1 - ε_far < ‖z‖ → ‖z‖ ≤ 1 →
      z ∈ r₂.surface.sites.puncturedDisk ∧
      (‖z‖ < 1 → z ∈ ball (0 : ℂ) 1 ∩ r₂.surface.sites.remainingPlane (closedDisk 2)) ∧
      r₂.surface.parametrization (r₂.surface.sites.planeInclusion z) =
        r₁.surface.chart (r₁.surface.sites.outletChart i₁.1.1.1 i₁.1.2 1 (z, 0)) := by
    intro z hz_lo hz_hi
    have hrem2 : z ∈ r₂.surface.sites.remainingPlane (closedDisk 2) := by
      rw [r₂.surface.sites.remainingPlane_iff]; intro p hp hmem
      rw [closedDisk_mem] at hmem
      have hinv : p.inverse.parametrize z = (p.radius⁻¹ : ℝ) • (z - p.center) := by
        change (-p.radius⁻¹) • p.center + p.radius⁻¹ • z = _; rw [neg_smul, smul_sub]; abel
      rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le),
        ← div_eq_inv_mul, div_le_iff₀ p.radius_pos] at hmem
      have h3 : ‖z‖ - ‖p.center‖ ≤ ‖z - p.center‖ := norm_sub_norm_le z p.center
      linarith [hη₂0_sites p hp, p.radius_pos, hεfar_η2]
    have hz_pd : z ∈ r₂.surface.sites.puncturedDisk :=
      ⟨mem_closedUnitDisk_iff.mpr hz_hi, by
        rw [HandleSites.puncturedPlane, r₂.surface.sites.remainingPlane_iff]
        intro p hp hmem
        exact (r₂.surface.sites.remainingPlane_iff.mp hrem2 p hp)
          (closedDisk_mem.mpr ((mem_ball_zero_iff.mp hmem).le.trans (by norm_num)))⟩
    refine ⟨hz_pd, fun hlt => ⟨mem_ball_zero_iff.mpr hlt, hrem2⟩, ?_⟩
    have hrad1 : ‖(radialDirection z).val‖ = 1 := unitSphere.unit _
    have hz_V : (z, (0 : ℂ)) ∈ V_gs := hVgs'_mem (hεgs_thick (Metric.mem_thickening_iff.mpr
      ⟨((radialDirection z).val, 0), attachingCircle_iff.mpr ⟨hrad1, rfl⟩, by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
        have hsub : z - (radialDirection z).val = (‖z‖ - 1) • (radialDirection z).val := by
          rw [sub_smul, one_smul, scale_radialDirection z]
        rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one, abs_of_nonpos (by linarith)]
        linarith⟩))
    have hEq := hVgs_eq (z, 0) hz_V
    rw [dec.eq₂ i₁] at hEq
    change r₂.surface.attachingBoundary.chart (z, 0) = (r₁.outletCircle i₁).chart (z, 0) at hEq
    rw [hOut1_eq i₁] at hEq
    exact hEq
  let O_band_far : Set r₂.surface.sites.ambientSurface :=
    r₂.surface.sites.planeInclusion '' {z : ℂ | 1 - ε_far < ‖z‖ ∧ ‖z‖ < 1 + ε_far}
  have hObf_open : IsOpen O_band_far := by
    have hsub_ch : {z : ℂ | 1 - ε_far < ‖z‖ ∧ ‖z‖ < 1 + ε_far} ⊆ r₂.surface.sites.planeChartSource := by
      intro z ⟨hz_lo, _⟩
      rw [HandleSites.planeChartSource, r₂.surface.sites.remainingPlane_iff]; intro p hp hmem
      rw [closedDisk_mem] at hmem
      have hinv : p.inverse.parametrize z = (p.radius⁻¹ : ℝ) • (z - p.center) := by
        change (-p.radius⁻¹) • p.center + p.radius⁻¹ • z = _; rw [neg_smul, smul_sub]; abel
      rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le),
        ← div_eq_inv_mul, div_le_iff₀ p.radius_pos] at hmem
      have h3 : ‖z‖ - ‖p.center‖ ≤ ‖z - p.center‖ := norm_sub_norm_le z p.center
      linarith [hη₂0_sites p hp, p.radius_pos, hεfar_η2]
    exact (r₂.surface.sites.diffeoOn_planeInclusion.mono hsub_ch).image
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
  let R2_far_c : Set complexTwoSpace := r₂.surface.parametrization '' (r₂.surface.sites.surface \ O_band_far)
  have hR2far_cpt : IsCompact R2_far_c :=
    (r₂.surface.sites.isCompact_surface.diff hObf_open).image_of_continuousOn
      (r₂.surface.continuousOn_parametrization.mono sdiff_subset)
  have hR2far_disj_r1 : Disjoint R2_far_c r₁.surface.image := by
    rw [Set.disjoint_left]; rintro _ ⟨x, ⟨hx_s, hx_nO⟩, rfl⟩ hy1
    have hy_int : r₂.surface.parametrization x ∈ (dec.h₁ i₁).interiorSupport := by
      refine ⟨dec.eq₂ i₁ ▸ Tower.stage (dec.h₂ i₁) (r₂.body ⟨x, hx_s, rfl⟩), fun hb => ?_⟩
      rw [dec.eq₂ i₁, Tower.attachingBoundary] at hb
      rcases hb with ⟨w, hw, hEq⟩; rcases attachingCircle_iff.mp hw with ⟨hw1, hw2⟩
      have hpl : r₂.surface.parametrization (r₂.surface.sites.planeInclusion w.1) = r₂.surface.parametrization x := by
        have h0 : r₂.surface.chart (r₂.surface.sites.planeInclusion w.1, w.2) = r₂.surface.parametrization x := hEq
        rwa [hw2] at h0
      have hx_eq := r₂.surface.embeddingOn_parametrization.injOn
        (r₂.surface.sites.plane_mem_surface (hr2_band_sub_chart w.1 (by linarith) hw1.le).1) hx_s hpl
      exact hx_nO ⟨w.1, ⟨by linarith, by linarith⟩, hx_eq⟩
    exact Set.disjoint_left.mp (ha₁.interior_disjoint i₁) hy_int (r₁.body hy1)
  obtain ⟨ρ_r2far, hρr2far_pos, hSep_r2far⟩ :=
    p1bStep3_oai_compact_disj_surfaceTube r₁.surface hWk_o hr₁_Wk hR2far_cpt hR2far_disj_r1
  -- Full-support compact split of `(dec.h₁ i₁d).support` away from `r₁.surface`:
  obtain ⟨K_hd_in, hKhdin_cpt, hKhdin_int, hKhdin_split⟩ :=
    p1bStep3_uniDrv_fullSupport_split (ha₁.sub i₁d)
      (lt_min (lt_min (by positivity : 0 < ε_gd / 2) (by positivity : 0 < η₂d_0 / 2))
        (by positivity : 0 < ρ_tube1 / 2))
  obtain ⟨ρ_hdin, hρhdin_pos, hSep_hdin⟩ :=
    p1bStep3_oai_compact_disj_surfaceTube r₁.surface hWk_o hr₁_Wk hKhdin_cpt
      ((ha₁.interior_disjoint i₁d).mono hKhdin_int r₁.body)
  -- Step 4: Choose single `ρ_base > 0` below ALL thresholds (balanced `min` tree, zero `Finset`!)
  obtain ⟨ρ_base, hρ0, hρ_surf1, hρ_pi, hρ_pt, hρ_t1, hρ_t1s, hρ_t2, hρ_side, hρ_nTor,
      hρ_bdy1, hρ_d_lt, hρ_s_lt, hρ_Obs, hρ_seps, hρ_sKbd, hρ_sE1, hρ_sKext,
      hρ_zcolL, hρ_r2far, hρ_hdin, hρ_far, hρ_gd, hρ_gs, hρ_clga⟩ :
      ∃ ρ_base : ℝ, 0 < ρ_base ∧ ρ_base < ρ_surf1 ∧ ρ_base < 1 / (2 * Real.pi) ∧
        ρ_base < δ_pt ∧ ρ_base < ρ_tube1 / 2 ∧ ρ_base < ρ_tube1s / 2 ∧ ρ_base < ρ_tube2 ∧
        ρ_base < ρ_side ∧ ρ_base < ρ_nTor / 2 ∧ ρ_base < ρ_bdy1 ∧
        ρ_base < 8 * ρ_d_max ∧ ρ_base < 8 * ρ_s_max ∧
        ρ_base < 4 * ρ_Obs ∧ ρ_base < ρ_sep_s ∧
        ρ_base < ρ_sep_Kbd ∧ ρ_base < ρ_sep_E1 ∧ ρ_base < ρ_sep_KextGA ∧ ρ_base < 8 * ρ_z_colL ∧
        ρ_base < ρ_r2far ∧ ρ_base < ρ_hdin ∧ ρ_base < 2 * ε_far ∧ ρ_base < ε_gd / 2 ∧
        ρ_base < ε_gs / 2 ∧ ρ_base < ε_cl_ga / 2 := by
    let m1 := min (min (min ρ_surf1 (1 / (2 * Real.pi))) (min δ_pt (ρ_tube1 / 2)))
                  (min (min (ρ_tube1s / 2) ρ_tube2) (min ρ_side (ρ_nTor / 2)))
    let m2 := min (min ρ_bdy1 (8 * ρ_d_max))
                  (min (min (8 * ρ_s_max) (4 * ρ_Obs)) (min ρ_sep_s ρ_sep_Kbd))
    let m3 := min (min (min ρ_sep_E1 ρ_sep_KextGA) (min (8 * ρ_z_colL) ρ_r2far))
                  (min (min ρ_hdin (2 * ε_far)) (min (ε_gd / 2) (min (ε_gs / 2) (ε_cl_ga / 2))))
    let ρ_max := min (min m1 m2) m3
    have hm1_pos : 0 < m1 :=
      lt_min (lt_min (lt_min hρsurf1_pos (one_div_pos.mpr (mul_pos two_pos Real.pi_pos))) (lt_min hδpt_pos (half_pos hρt1_pos)))
             (lt_min (lt_min (half_pos hρt1s_pos) hρt2_pos) (lt_min hρside_pos (half_pos hρnTor_pos)))
    have hm2_pos : 0 < m2 :=
      lt_min (lt_min hρbdy1_pos (mul_pos (by norm_num) hρd_pos))
             (lt_min (lt_min (mul_pos (by norm_num) hρs_pos) (mul_pos four_pos hρObs_pos)) (lt_min hρseps_pos hρsKbd_pos))
    have hm3_pos : 0 < m3 :=
      lt_min (lt_min (lt_min hρsE1_pos hρsKext_pos) (lt_min (mul_pos (by norm_num) hρzcolL_pos) hρr2far_pos))
             (lt_min (lt_min hρhdin_pos (mul_pos two_pos hεfar_pos))
                     (lt_min (half_pos hεgd_pos) (lt_min (half_pos hεgs_pos) (half_pos hεclga_pos))))
    have hρmax_pos : 0 < ρ_max := lt_min (lt_min hm1_pos hm2_pos) hm3_pos
    have hm1 : ρ_max ≤ m1 := (min_le_left _ _).trans (min_le_left _ _)
    have hm2 : ρ_max ≤ m2 := (min_le_left _ _).trans (min_le_right _ _)
    have hm3 : ρ_max ≤ m3 := min_le_right _ _
    have hlt_of : ∀ {x : ℝ}, ρ_max ≤ x → ρ_max / 2 < x := fun hx => by linarith only [hρmax_pos, hx]
    exact ⟨ρ_max / 2, half_pos hρmax_pos,
      hlt_of (hm1.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))),
      hlt_of (hm1.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))),
      hlt_of (hm1.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))),
      hlt_of (hm1.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))),
      hlt_of (hm1.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))),
      hlt_of (hm1.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))),
      hlt_of (hm1.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))),
      hlt_of (hm1.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))),
      hlt_of (hm2.trans ((min_le_left _ _).trans (min_le_left _ _))),
      hlt_of (hm2.trans ((min_le_left _ _).trans (min_le_right _ _))),
      hlt_of (hm2.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))),
      hlt_of (hm2.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))),
      hlt_of (hm2.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))),
      hlt_of (hm2.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))),
      hlt_of (hm3.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))),
      hlt_of (hm3.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))),
      hlt_of (hm3.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))),
      hlt_of (hm3.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))),
      hlt_of (hm3.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))),
      hlt_of (hm3.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))),
      hlt_of (hm3.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))),
      hlt_of (hm3.trans ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _))),
      hlt_of (hm3.trans ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)))⟩
  let ρ_tor : ℝ := ρ_base / 8
  let lam_tor : ℝ := 2 * Real.pi * ρ_tor
  have hρtor_pos : 0 < ρ_tor := div_pos hρ0 (by norm_num)
  have hρtor_le : ρ_tor ≤ 1 / (16 * Real.pi) := by
    dsimp only [ρ_tor]
    have h1 : (1 / (2 * Real.pi)) / 8 = 1 / (16 * Real.pi) := by ring
    linarith only [hρ_pi, h1]
  have hlam0 : 0 < lam_tor := mul_pos (mul_pos two_pos Real.pi_pos) hρtor_pos
  have hlam1 : lam_tor ≤ 1 := by
    dsimp only [lam_tor]
    have h1 : 2 * Real.pi * ρ_tor ≤ 2 * Real.pi * (1 / (16 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hρtor_le (mul_pos two_pos Real.pi_pos).le
    have h2 : 2 * Real.pi * (1 / (16 * Real.pi)) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
    linarith only [h1, h2]
  -- Step 5: Build Stage-1 surface `S₁` + swap `S₁'`, height-4 dual grope `G_A`, and `S_B`!
  obtain ⟨b₁, hb1_eq_fun⟩ := hBdy1 hρ0 hρ_bdy1
  obtain ⟨e₁, S₁, hG₁, hS1_W, hS1_tube, _, _, hS1_torNorm, hS1_basis, hS1_torEq, _, _⟩ :=
    hSurf1 ρ_base hρ0 hρ_surf1 (b := b₁) (TW := id) contDiff_id (fun _ => by rw [fderiv_id]; exact Function.bijective_id)
      Function.injective_id (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (sgn := 1) (by norm_num) hb1_eq_fun
  let j₀ := e₁.symm i₁.1.1
  let j : Fin S₁.toThickened.genus := j₀.cast hG₁.symm
  have hej : e₁ j₀ = i₁.1.1 := e₁.apply_symm_apply i₁.1.1
  obtain ⟨b₁', S₁', j', hS1'_thick, hS1'_tor_img, hS1'_basA, hS1'_basB, hS1'_ext, hS1'_torMap⟩ :=
    uniDrv_swapAB_for_factor S₁ j i₁.1.2
  have hS1_disj_Kbd : Disjoint S₁.toThickened.thickening (T6.Φ '' K_bd) := by
    rw [Set.disjoint_left]; rintro y hyS ⟨z, hz, rfl⟩
    rcases hS1_tube hyS with ⟨z', hz', hEq⟩
    have hz'W : z' ∈ W_k := by
      rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
      exact (htube1_sub (show (s, w) ∈ U_surf1 ×ˢ ball 0 ρ_tube1 from
        ⟨hsurf1_sub hs, mem_ball_zero_iff.mpr (by linarith only [mem_closedBall_zero_iff.mp hw, hρ_t1])⟩)).2
    have hsub : r₁.surface.chart '' (r₁.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
        r₁.surface.chart '' (r₁.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_Kbd)) :=
      image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
    exact Set.disjoint_left.mp hSep_Kbd hz (hΦ_inj (hUboxh1_Wk (hKbd_sub hz)) hz'W hEq.symm ▸ hsub hz')
  have hS1_disj_E1 : Disjoint S₁.toThickened.thickening E_caps_h1 := by
    rw [Set.disjoint_left]; intro y hyS hE
    rcases hS1_tube hyS with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩
    exact (hSep_E1 ⟨(s, w), ⟨hs, closedBall_subset_closedBall (by linarith) hw⟩, rfl⟩).2 hE
  have hS1_disj_KextGA : Disjoint S₁.toThickened.thickening K_ext_GA := by
    rw [Set.disjoint_left]; intro y hyS hE
    rcases hS1_tube hyS with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩
    exact (hSep_KextGA ⟨(s, w), ⟨hs, closedBall_subset_closedBall (by linarith) hw⟩, rfl⟩).2 hE
  have hS1'_tor_nTor : Disjoint Z_nTor (S₁'.torusMap j' '' modelPuncturedTorus4D) := by
    rw [hS1'_tor_img, Set.disjoint_right]; rintro _ ⟨z, hz, rfl⟩ hZ
    rw [hS1_torEq j₀, hej] at hZ
    rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, -⟩, rfl⟩
    set tw := p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor 1 (torusThickMap θ.1 φ.1 v.1)
    have htw1 : tw.1 ∈ puncturedTorus := p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus (ρ := ρ_tor) (sgn := 1) hlam0 hlam1 hq v
    have htw2 : ‖tw.2‖ ≤ ρ_tor := by
      dsimp only [tw, p1bStep3_oaiTorusPinchedMapSigned]
      rw [p1bStep3_oaiTorusPinchedMap_torusThickMap (mem_sphere_zero_iff_norm.mp θ.2)
        (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)]
      simp only [p1bStep3_normalSign, one_mul, Complex.eta]
      rw [norm_smul, Real.norm_of_nonneg hρtor_pos.le, LinearIsometryEquiv.norm_map]
      nlinarith only [mem_closedBall_zero_iff.mp v.2, hρtor_pos]
    exact (hρnTor_sub ⟨(r₁.surface.sites.torusInclusion i₁.1.1.1 tw.1, tw.2),
      ⟨⟨tw.1, htw1, rfl⟩, mem_closedBall_zero_iff.mpr (by dsimp [ρ_tor] at htw2; linarith)⟩, rfl⟩).2 hZ
  obtain ⟨hH_cd, hH_pos, hH_per⟩ := p1bStep3_pinchBridgeLift_props hlam0 hlam1
  let TW_n : Euc4 → Euc4 := p1bStep3_collarTwistEuc4 η_c (p1bStep3_pinchBridgeLift lam_tor)
  obtain ⟨hTWn_cd, hTWn_bij, hTWn_inj, hTWn_norm, hTWn_snd, hTWn_id⟩ :=
    p1bStep3_collarTwistEuc4_props hηc0 (by linarith) hH_cd hH_pos hH_per
  let sgn_d : ℝ := match i₁.1.2 with | .second => 1 | .first => -1
  let sgn_s : ℝ := match i₁.1.2 with | .second => -1 | .first => 1
  have hsgn_d : |sgn_d| = 1 := by dsimp only [sgn_d]; cases i₁.1.2 <;> norm_num
  have hsgn_s : |sgn_s| = 1 := by dsimp only [sgn_s]; cases i₁.1.2 <;> norm_num
  have hExtCol_props : ∀ (isSelf : Bool) (p : StandardHandle), 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      let o : r₁.Outlet := match isSelf with | true => i₁ | false => i₁d
      let sg : ℝ := match isSelf with | true => sgn_s | false => sgn_d
      let w_pol := p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sg (TW_n (handleToEuc4 p))
      let out := o.1.2.outletCoordinates w_pol
      ((match isSelf with | true => r₂.surface.attachingBoundary.chart w_pol | false => r₂d.surface.attachingBoundary.chart w_pol) =
        r₁.surface.chart (r₁.surface.sites.torusInclusion i₁.1.1.1 out.1, out.2)) ∧
      out.1 ∈ puncturedTorus ∧
      ‖out.2‖ < ρ_side ∧ ‖out.2‖ < ρ_tube1s ∧ ‖out.2‖ < ρ_tube1 ∧ ‖out.2‖ ≤ ρ_nTor ∧
      (o.1.2 = .first → 0 < out.2.re) ∧ (o.1.2 = .second → out.2.re < 0) ∧
      (‖(p.1 : Euc2)‖ < 1 → ρ_tor < ‖out.2‖) ∧
      (isSelf = false → T6.Φ (r₂d.surface.attachingBoundary.chart w_pol) ∉ K_colL) := by
    intro isSelf p hge o sg w_pol out
    have hu_lo : 1 - η_c / 8 ≤ ‖(euc4ToEuc2Prod (TW_n (handleToEuc4 p))).1‖ := by
      rw [hTWn_norm]; simpa [handleToEuc4] using hge
    have hu_hi : ‖(euc4ToEuc2Prod (TW_n (handleToEuc4 p))).1‖ ≤ 1 := by
      rw [hTWn_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
    have hv_le : ‖(euc4ToEuc2Prod (TW_n (handleToEuc4 p))).2‖ ≤ 1 := by
      rw [hTWn_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    have hsg : |sg| = 1 := by cases isSelf <;> [exact hsgn_d; exact hsgn_s]
    have hpr := uniDual_extPolarCollarMap_outlet_props hηc0 hηc_half hδc0 le_rfl hρtor_pos hρtor_le
      hΛc0 hΛc2 hsg o.1.2 hu_lo hu_hi hv_le
    have hrad1 : ‖(radialDirection w_pol.1).val‖ = 1 := unitSphere.unit _
    have hsub_rad : w_pol.1 - (radialDirection w_pol.1).val = (‖w_pol.1‖ - 1) • (radialDirection w_pol.1).val := by
      rw [sub_smul, one_smul, scale_radialDirection]
    have hd1 : dist w_pol.1 (radialDirection w_pol.1).val ≤ η_c / 8 + 2 * ρ_tor := by
      rw [dist_eq_norm, hsub_rad, norm_smul, Real.norm_eq_abs, hrad1, mul_one,
        abs_of_nonpos (by linarith [hpr.2.2.2.2.1])]
      linarith only [hpr.2.2.2.2.2.1]
    have hdist_att : dist w_pol ((radialDirection w_pol.1).val, (0 : ℂ)) < min (min ε_gd ε_gs) ε_cl_ga := by
      rw [Prod.dist_eq, dist_zero_right]
      exact max_lt
        (by dsimp [ρ_tor] at hd1; exact lt_min (lt_min (by linarith) (by linarith)) (by linarith))
        (by
          dsimp [ρ_tor] at hpr
          exact lt_min (lt_min (by linarith [hpr.2.2.2.2.2.2.1]) (by linarith [hpr.2.2.2.2.2.2.1]))
            (by linarith [hpr.2.2.2.2.2.2.1]))
    have hpt_tor : out.1 ∈ puncturedTorus :=
      hδpt o.1.2 _ _ (by dsimp [ρ_tor] at hpr; linarith [hpr.2.2.2.1])
    have hgerm_eq : (match isSelf with | true => r₂.surface.attachingBoundary.chart w_pol | false => r₂d.surface.attachingBoundary.chart w_pol) =
        r₁.surface.chart (r₁.surface.sites.torusInclusion i₁.1.1.1 out.1, out.2) := by
      cases isSelf
      · dsimp only [o] at *
        have hV : w_pol ∈ V_gd := hVgd'_mem (hεgd_thick (Metric.mem_thickening_iff.mpr
          ⟨((radialDirection w_pol.1).val, 0), attachingCircle_iff.mpr ⟨hrad1, rfl⟩,
            lt_of_lt_of_le hdist_att ((min_le_left _ _).trans (min_le_left _ _))⟩))
        have h1 := hVgd_eq w_pol hV
        rw [dec.eq₂ i₁d, hOut1_eq i₁d] at h1
        exact h1.trans (by
          simp only [HandleSites.outletChart, Function.comp_apply, rotateNormal_one, Prod.map,
            id_eq, out, o, i₁d])
      · dsimp only [o] at *
        have hV : w_pol ∈ V_gs := hVgs'_mem (hεgs_thick (Metric.mem_thickening_iff.mpr
          ⟨((radialDirection w_pol.1).val, 0), attachingCircle_iff.mpr ⟨hrad1, rfl⟩,
            lt_of_lt_of_le hdist_att ((min_le_left _ _).trans (min_le_right _ _))⟩))
        have h1 := hVgs_eq w_pol hV
        rw [dec.eq₂ i₁, hOut1_eq i₁] at h1
        exact h1.trans (by
          simp only [HandleSites.outletChart, Function.comp_apply, rotateNormal_one, Prod.map,
            id_eq, out, o])
    refine ⟨hgerm_eq, hpt_tor,
      by dsimp [ρ_tor] at hpr; linarith [hpr.2.2.1],
      by dsimp [ρ_tor] at hpr; linarith [hpr.2.2.1],
      by dsimp [ρ_tor] at hpr; linarith [hpr.2.2.1],
      by dsimp [ρ_tor] at hpr; linarith [hpr.2.2.1],
      hpr.1, hpr.2.1, fun hlt => hpr.2.2.2.2.2.2.2 (by rw [hTWn_norm]; simpa [handleToEuc4] using hlt),
      fun _ => (hεclga_thick (Metric.mem_thickening_iff.mpr
        ⟨((radialDirection w_pol.1).val, 0), attachingCircle_iff.mpr ⟨hrad1, rfl⟩,
          lt_of_lt_of_le hdist_att (min_le_right _ _)⟩)).2.2⟩
  have hExtCol_false : ∀ (p : StandardHandle), 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      let w_pol := p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_d (TW_n (handleToEuc4 p))
      let out := i₁d.1.2.outletCoordinates w_pol
      r₂d.surface.attachingBoundary.chart w_pol =
        r₁.surface.chart (r₁.surface.sites.torusInclusion i₁.1.1.1 out.1, out.2) ∧
      out.1 ∈ puncturedTorus ∧
      ‖out.2‖ < ρ_side ∧ ‖out.2‖ < ρ_tube1s ∧ ‖out.2‖ < ρ_tube1 ∧ ‖out.2‖ ≤ ρ_nTor ∧
      (i₁d.1.2 = .first → 0 < out.2.re) ∧ (i₁d.1.2 = .second → out.2.re < 0) ∧
      (‖(p.1 : Euc2)‖ < 1 → ρ_tor < ‖out.2‖) ∧
      T6.Φ (r₂d.surface.attachingBoundary.chart w_pol) ∉ K_colL := by
    intro p hge
    have h := hExtCol_props false p hge
    dsimp only at h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2 rfl⟩
  have hExtCol_true : ∀ (p : StandardHandle), 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      let w_pol := p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_s (TW_n (handleToEuc4 p))
      let out := i₁.1.2.outletCoordinates w_pol
      r₂.surface.attachingBoundary.chart w_pol =
        r₁.surface.chart (r₁.surface.sites.torusInclusion i₁.1.1.1 out.1, out.2) ∧
      out.1 ∈ puncturedTorus ∧
      ‖out.2‖ < ρ_side ∧ ‖out.2‖ < ρ_tube1s ∧ ‖out.2‖ < ρ_tube1 ∧ ‖out.2‖ ≤ ρ_nTor ∧
      (i₁.1.2 = .first → 0 < out.2.re) ∧ (i₁.1.2 = .second → out.2.re < 0) ∧
      (‖(p.1 : Euc2)‖ < 1 → ρ_tor < ‖out.2‖) := by
    intro p hge
    have h := hExtCol_props true p hge
    dsimp only at h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩
  have hbA_match : ∀ p : attachingRegion,
      (S₁'.toThickened.basisA j').map p = T6.Φ (r₂d.surface.attachingBoundary.chart
        (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_d (TW_n (handleToEuc4 p.1)))) := by
    intro p
    rw [hS1'_basA p]
    have hpol_eq : p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_d (TW_n (handleToEuc4 p.1)) =
        p1bStep3_polarCollarMap η_c ρ_tor sgn_d (TW_n (handleToEuc4 p.1)) :=
      uniDual_extPolarCollarMap_eq_polar_on_sphere hηc0 hδc0 le_rfl hδc8
        (by rw [hTWn_norm]; simpa [handleToEuc4] using mem_sphere_zero_iff_norm.mp p.2)
    have hgerm := (hExtCol_false p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)).1
    rw [hgerm, hpol_eq]; dsimp only [TW_n]
    rw [p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith only [hηc_4]) p]
    cases hf : i₁.1.2
    · have h1 := (hS1_basis j₀ η_c hηc0 p).2
      rw [show j₀.cast hG₁.symm = j from rfl, hej] at h1
      dsimp only [sgn_d, i₁d]; rw [hf]; dsimp only [p1bStep3_swapFactor]
      exact h1.trans (by simp only [HandleSites.outletChart, Function.comp_apply, rotateNormal_one, id_eq, lam_tor, ρ_tor]; rfl)
    · have h1 := (hS1_basis j₀ η_c hηc0 p).1
      rw [show j₀.cast hG₁.symm = j from rfl, hej] at h1
      dsimp only [sgn_d, i₁d]; rw [hf]; dsimp only [p1bStep3_swapFactor]
      exact h1.trans (by simp only [HandleSites.outletChart, Function.comp_apply, rotateNormal_one, id_eq, lam_tor, ρ_tor]; rfl)
  have hbB_match : ∀ p : attachingRegion,
      (S₁'.toThickened.basisB j').map p = T6.Φ (r₂.surface.attachingBoundary.chart
        (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_s (TW_n (handleToEuc4 p.1)))) := by
    intro p
    rw [hS1'_basB p]
    have hpol_eq : p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_s (TW_n (handleToEuc4 p.1)) =
        p1bStep3_polarCollarMap η_c ρ_tor sgn_s (TW_n (handleToEuc4 p.1)) :=
      uniDual_extPolarCollarMap_eq_polar_on_sphere hηc0 hδc0 le_rfl hδc8
        (by rw [hTWn_norm]; simpa [handleToEuc4] using mem_sphere_zero_iff_norm.mp p.2)
    have hgerm := (hExtCol_true p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)).1
    rw [hgerm, hpol_eq]; dsimp only [TW_n]
    rw [p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith only [hηc_4]) p]
    cases hf : i₁.1.2
    · have h1 := (hS1_basis j₀ η_c hηc0 p).1
      rw [show j₀.cast hG₁.symm = j from rfl, hej] at h1
      dsimp only [sgn_s]; rw [hf]; dsimp only
      exact h1.trans (by simp only [HandleSites.outletChart, Function.comp_apply, rotateNormal_one, id_eq, lam_tor, ρ_tor]; rfl)
    · have h1 := (hS1_basis j₀ η_c hηc0 p).2
      rw [show j₀.cast hG₁.symm = j from rfl, hej] at h1
      dsimp only [sgn_s]; rw [hf]; dsimp only
      exact h1.trans (by simp only [HandleSites.outletChart, Function.comp_apply, rotateNormal_one, id_eq, lam_tor, ρ_tor]; rfl)
  obtain ⟨G_A, η_colA, hηA0, hηA_le, hGA_col_raw, hGA_W, hGA_body, hGA_caps, hGA_open, hGA_rot⟩ :=
    hLiftGA ρ_tor hρtor_pos (by dsimp [ρ_tor]; linarith) hTWn_cd hTWn_bij hTWn_inj hTWn_norm hTWn_snd hTWn_id hsgn_d hbA_match
  obtain ⟨_, _, S_B, _, hSB_W, _, hSB_twoZone, _, _, _, ⟨η_colB, hηB0, hηB_le, hSB_col_raw⟩, _, _⟩ :=
    hSurfSB ρ_tor hρtor_pos (by dsimp [ρ_tor]; linarith) hTWn_cd hTWn_bij hTWn_inj hTWn_norm hTWn_snd hTWn_id hsgn_s hbB_match
  obtain ⟨δ_A, hδA0, hδA_col, hδA_dc, hδA8⟩ :
      ∃ δ_A : ℝ, 0 < δ_A ∧ δ_A ≤ 4 * η_colA ∧ δ_A ≤ δ_c ∧ δ_A ≤ 1 / 8 :=
    ⟨min (4 * η_colA) (min δ_c (1 / 8)), lt_min (by positivity) (lt_min hδc0 (by norm_num)),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨δ_B, hδB0, hδB_col, hδB_dc, hδB8⟩ :
      ∃ δ_B : ℝ, 0 < δ_B ∧ δ_B ≤ 4 * η_colB ∧ δ_B ≤ δ_c ∧ δ_B ≤ 1 / 8 :=
    ⟨min (4 * η_colB) (min δ_c (1 / 8)), lt_min (by positivity) (lt_min hδc0 (by norm_num)),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hS1'_ext_match : ∀ (side : Bool) (p : StandardHandle), 1 - δ_c / 4 ≤ ‖(p.1 : Euc2)‖ →
      S₁'.torusMap j' (extBasisModel4D side (collarLinMap Λ_c (handleToEuc4 p))) =
        T6.Φ ((if side then r₂ else r₂d).surface.attachingBoundary.chart
          (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c (if side then sgn_s else sgn_d) (TW_n (handleToEuc4 p)))) := by
    intro side p hge
    have hp_lo : 1 - δ_c / 4 ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ := by simpa [handleToEuc4] using hge
    have hp_hi : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ ≤ 1 := by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
    have hv0 : |(euc4ToEuc2Prod (handleToEuc4 p)).2 0| ≤ 1 := by
      simpa [handleToEuc4] using (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2)
    have hv1 : |(euc4ToEuc2Prod (handleToEuc4 p)).2 1| ≤ 1 := by
      simpa [handleToEuc4] using (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2)
    have hcl_norm : ‖(euc4ToEuc2Prod (collarLinMap Λ_c (handleToEuc4 p))).1‖ = 1 - Λ_c * (1 - ‖(p.1 : Euc2)‖) := by
      have hp1_pos : 0 < ‖(p.1 : Euc2)‖ := by linarith only [hge, hδc8]
      have h1mL_pos : 0 < 1 - Λ_c * (1 - ‖(p.1 : Euc2)‖) := by
        dsimp only [Λ_c]; linarith only [hge, hδc8]
      rw [collarLinMap_norm_fst (by simpa [handleToEuc4] using hp1_pos)
        (by simpa [handleToEuc4] using h1mL_pos), handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hcl_lo : 0 < ‖(euc4ToEuc2Prod (collarLinMap Λ_c (handleToEuc4 p))).1‖ := by
      rw [hcl_norm]; dsimp only [Λ_c]; linarith only [hge, hδc8]
    have hcl_hi : ‖(euc4ToEuc2Prod (collarLinMap Λ_c (handleToEuc4 p))).1‖ < 2 := by
      rw [hcl_norm]; dsimp only [Λ_c]; linarith only [mem_closedBall_zero_iff.mp p.1.2, hge, hδc8]
    have hge_η : 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ := by dsimp [δ_c] at hge; linarith
    rw [hS1'_ext side hcl_lo hcl_hi, hS1_torEq j₀, hej]
    cases hf : i₁.1.2
    · rw [p1bStep3A_oaiTorusPinchedMapSigned_extBasis_eq hηc0 (by linarith) hδc0 le_rfl hδc8 hρtor_pos hρtor_le
          hΛc0 hΛc2 (by norm_num) (!side) hp_lo hp_hi hv0 hv1]
      cases side
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        rw [(hExtCol_false p hge_η).1]
        simp only [Prod.map, id_eq, sgn_d, i₁d, p1bStep3_swapFactor, hf, TW_n, lam_tor]
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        rw [(hExtCol_true p hge_η).1]
        simp only [Prod.map, id_eq, sgn_s, hf, TW_n, lam_tor]
    · rw [p1bStep3A_oaiTorusPinchedMapSigned_extBasis_eq hηc0 (by linarith) hδc0 le_rfl hδc8 hρtor_pos hρtor_le
          hΛc0 hΛc2 (by norm_num) side hp_lo hp_hi hv0 hv1]
      cases side
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [(hExtCol_false p hge_η).1]
        simp only [Prod.map, id_eq, sgn_d, i₁d, p1bStep3_swapFactor, hf, TW_n, lam_tor]
      · simp only [↓reduceIte]
        rw [(hExtCol_true p hge_η).1]
        simp only [Prod.map, id_eq, sgn_s, hf, TW_n, lam_tor]
  have hGA_col : ∀ p : StandardHandle, 1 - δ_A / 4 ≤ ‖(p.1 : Euc2)‖ →
      G_A.stage.baseMap (handleToEuc4 p) = S₁'.torusMap j' (extBasisModel4D false (collarLinMap Λ_c (handleToEuc4 p))) := by
    intro p hp
    exact (hGA_col_raw p (by linarith)).trans (hS1'_ext_match false p (by linarith)).symm
  have hSB_col : ∀ p : StandardHandle, 1 - δ_B / 4 ≤ ‖(p.1 : Euc2)‖ →
      S_B.baseMap (handleToEuc4 p) = S₁'.torusMap j' (extBasisModel4D true (collarLinMap Λ_c (handleToEuc4 p))) := by
    intro p hp
    exact (hSB_col_raw p (by linarith)).trans (hS1'_ext_match true p (by linarith)).symm
  -- Step 6: Verify `hGA_inter_S1`, `hSB_inter_S1`, `hGA_disj_SB`, `hGA_openCaps_disj`, and `r₂` 3-piece partition!
  have hSB_twoZone_clean : ∀ y ∈ S_B.toThickened.thickening,
      y ∈ T6.Φ '' closure O_bs ∨
      ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        y = T6.Φ (r₂.surface.attachingBoundary.chart
          (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_s (TW_n (handleToEuc4 p)))) := by
    intro y hy
    rcases hSB_twoZone y hy with ⟨z, hz, rfl⟩ | hcol
    · left; refine ⟨z, subset_closure (hρObs_sub ?_), rfl⟩
      exact (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by dsimp [ρ_tor]; linarith)))) hz
    · exact Or.inr hcol
  have hGA_inter_S1 : SmoothModelGrope4D.bodyCarrier G_A ∩ S₁'.toThickened.thickening =
      Set.range (S₁'.toThickened.basisA j').map := by
    refine Subset.antisymm ?_ (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier G_A) (S₁'.toThickened.basisA_subset j'))
    rintro y ⟨hyA, hyS⟩; rw [hS1'_thick] at hyS
    rcases hGA_body y hyA with hK | ⟨p, hge, rfl⟩
    · exact (Set.disjoint_left.mp hS1_disj_Kbd hyS hK).elim
    · by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · obtain ⟨heq, ht, _, ht1s, _, _, _, _, hexit, _⟩ := hExtCol_false p hge
        rw [heq] at hyS
        have hle := hS1_torNorm j₀ _ _ ht (by simpa [hej] using hyS) ht1s
        have hx := hexit hlt; dsimp only [ρ_tor] at hx; linarith only [hx, hle]
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        exact ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, hbA_match ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩⟩
  have hSB_inter_S1 : S_B.toThickened.thickening ∩ S₁'.toThickened.thickening =
      Set.range (S₁'.toThickened.basisB j').map := by
    refine Subset.antisymm ?_ (subset_inter S_B.toThickened.bdry_subset (S₁'.toThickened.basisB_subset j'))
    rintro y ⟨hyB, hyS⟩; rw [hS1'_thick] at hyS
    rcases hSB_twoZone_clean y hyB with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
    · exfalso
      have hsub : r₁.surface.chart '' (r₁.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r₁.surface.chart '' (r₁.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_s)) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
      rcases hS1_tube hyS with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ W_k := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube1_sub (show (s, w) ∈ U_surf1 ×ˢ ball 0 ρ_tube1 from
        ⟨hsurf1_sub hs, mem_ball_zero_iff.mpr (by linarith only [mem_closedBall_zero_iff.mp hw, hρ_t1])⟩)).2
      exact Set.disjoint_left.mp hSep_s hz (hΦ_inj (hUc1_sub i₁ (hObs_cl_sub hz)) hz'W hEq.symm ▸ hsub hz')
    · by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · obtain ⟨heq, ht, _, ht1s, _, _, _, _, hexit⟩ := hExtCol_true p hge
        rw [heq] at hyS
        have hle := hS1_torNorm j₀ _ _ ht (by simpa [hej] using hyS) ht1s
        have hx := hexit hlt; dsimp only [ρ_tor] at hx; linarith only [hx, hle]
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        exact ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, hbB_match ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩⟩
  have hGA_disj_SB : Disjoint (SmoothModelGrope4D.bodyCarrier G_A) S_B.toThickened.thickening := by
    rw [Set.disjoint_left]; intro y hyA hyB
    rcases hGA_body y hyA with ⟨z₁, hz₁, rfl⟩ | ⟨p₁, hge₁, rfl⟩
    · rcases hSB_twoZone_clean _ hyB with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
      · have hzx := hΦ_inj (hUboxh1_Wk (hKbd_sub hz₁)) (hUc1_sub i₁ (hObs_cl_sub hz₂)) hEq.symm
        exact Set.disjoint_left.mp (hUc1_pw hi₁_ne) (hUboxh1_sub_Uc1 (hKbd_sub hz₁)) (hzx ▸ hObs_cl_sub hz₂)
      · obtain ⟨heq, ht, hside, _, ht1, _, hpos, hneg, _⟩ := hExtCol_true p₂ hge₂
        have hz2W : r₂.surface.attachingBoundary.chart
            (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_s (TW_n (handleToEuc4 p₂))) ∈ W_k := by
          rw [heq]; exact (htube1_sub (show (_, _) ∈ U_surf1 ×ˢ ball 0 ρ_tube1 from
            ⟨hsurf1_sub (r₁.surface.sites.torus_mem_surface i₁.1.1.2 _ ht), mem_ball_zero_iff.mpr ht1⟩)).2
        have hzx := hΦ_inj (hUboxh1_Wk (hKbd_sub hz₁)) hz2W hEq
        rw [heq] at hzx
        exact hUc1_side i₁d i₁ hi₁_ne _ _ ht hside.le hpos hneg (hzx ▸ hUboxh1_sub_Uc1 (hKbd_sub hz₁))
    · rcases hSB_twoZone_clean _ hyB with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
      · obtain ⟨heq, ht, hside, _, ht1, _, hpos, hneg, _, _⟩ := hExtCol_false p₁ hge₁
        have hz1W : r₂d.surface.attachingBoundary.chart
            (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_d (TW_n (handleToEuc4 p₁))) ∈ W_k := by
          rw [heq]; exact (htube1_sub (show (_, _) ∈ U_surf1 ×ˢ ball 0 ρ_tube1 from
            ⟨hsurf1_sub (r₁.surface.sites.torus_mem_surface i₁.1.1.2 _ ht), mem_ball_zero_iff.mpr ht1⟩)).2
        have hzx := hΦ_inj hz1W (hUc1_sub i₁ (hObs_cl_sub hz₂)) hEq.symm
        rw [heq] at hzx
        exact hUc1_side i₁ i₁d hi₁_ne.symm _ _ ht hside.le hpos hneg (hzx ▸ hObs_cl_sub hz₂)
      · obtain ⟨heq₁, ht₁, _, _, ht0₁, _, hpos₁, hneg₁, _, _⟩ := hExtCol_false p₁ hge₁
        obtain ⟨heq₂, ht₂, _, _, ht0₂, _, hpos₂, hneg₂, _⟩ := hExtCol_true p₂ hge₂
        have hs1 := htube1_sub (show (_, _) ∈ U_surf1 ×ˢ ball 0 ρ_tube1 from
          ⟨hsurf1_sub (r₁.surface.sites.torus_mem_surface i₁.1.1.2 _ ht₁), mem_ball_zero_iff.mpr ht0₁⟩)
        have hs2 := htube1_sub (show (_, _) ∈ U_surf1 ×ˢ ball 0 ρ_tube1 from
          ⟨hsurf1_sub (r₁.surface.sites.torus_mem_surface i₁.1.1.2 _ ht₂), mem_ball_zero_iff.mpr ht0₂⟩)
        have hs1W : r₂d.surface.attachingBoundary.chart
            (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_d (TW_n (handleToEuc4 p₁))) ∈ W_k := by
          rw [heq₁]; exact hs1.2
        have hs2W : r₂.surface.attachingBoundary.chart
            (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_s (TW_n (handleToEuc4 p₂))) ∈ W_k := by
          rw [heq₂]; exact hs2.2
        have hzx := hΦ_inj hs1W hs2W hEq
        rw [heq₁, heq₂] at hzx
        have hpair := e_r1.injOn hs1.1 hs2.1 (by rw [congrFun he_eq1, congrFun he_eq1]; exact hzx)
        have hre := congrArg (fun q : r₁.surface.sites.ambientSurface × ℂ => q.2.re) hpair
        dsimp only at hre
        cases hf : i₁.1.2
        · linarith [hneg₁ (by simp [i₁d, p1bStep3_swapFactor, hf]), hpos₂ hf]
        · linarith [hpos₁ (by simp [i₁d, p1bStep3_swapFactor, hf]), hneg₂ hf]
  have hGA_openCaps_disj : Disjoint (SmoothModelGrope4D.openCapsCarrier G_A)
      (S₁'.toThickened.thickening ∪ SmoothModelGrope4D.bodyCarrier G_A) :=
    Disjoint.union_right
      (Disjoint.mono_left hGA_open (Disjoint.union_left (hS1'_thick ▸ hS1_disj_Kbd.symm) (hS1'_thick ▸ hS1_disj_KextGA.symm)))
      (p1bStep3_grope_openCaps_disj_body G_A)
  -- Exact collar formula for `S_B` + 3-piece partition of `T6.Φ '' r₂.surface.image`:
  have hSB_collar_r2 : ∀ (u : Euc2) (hu_lo : 1 - δ_B / 4 ≤ ‖u‖), ‖u‖ ≤ 1 →
      have hu_pos : 0 < ‖u‖ := by linarith only [hu_lo, hδB8]
      have hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
      let z_u : ℂ := (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
        (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val
      z_u ∈ r₂.surface.sites.puncturedDisk ∧
      (‖u‖ < 1 → z_u ∈ ball (0 : ℂ) 1 ∩ r₂.surface.sites.remainingPlane (closedDisk 2)) ∧
      S_B.baseMap (euc2ProdToEuc4 (u, 0)) =
        T6.Φ (r₂.surface.parametrization (r₂.surface.sites.planeInclusion z_u)) := by
    intro u hu_lo hu_hi hu_pos hdir z_u
    have hrout_hi : 1 + Λ_c * (1 - ‖u‖) ≤ 2 := by dsimp only [Λ_c]; linarith only [hu_lo, hδB8]
    have hrout_lo : 1 ≤ 1 + Λ_c * (1 - ‖u‖) := by nlinarith only [hΛc0, hu_hi]
    have h1m_pos : 0 < 1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖)) := by
      have hpi4 : 1 / (2 * Real.pi) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.two_le_pi])
      have : ρ_tor < 1 / 4 := by dsimp [ρ_tor]; linarith only [hρ_pi, hpi4]
      nlinarith only [hrout_hi, hρtor_pos, this]
    have hz_norm : ‖z_u‖ = 1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖)) := by
      dsimp only [z_u]; rw [norm_smul, Real.norm_of_nonneg h1m_pos.le, unitSphere.unit, mul_one]
    have hz_gt_far : 1 - ε_far < ‖z_u‖ := by
      rw [hz_norm]; dsimp only [ρ_tor]
      have hmul : (ρ_base / 8) * (1 + Λ_c * (1 - ‖u‖)) ≤ (ρ_base / 8) * 2 :=
        mul_le_mul_of_nonneg_left hrout_hi (by linarith only [hρ0])
      linarith only [hmul, hρ_far, hεfar_pos]
    have hz_le1 : ‖z_u‖ ≤ 1 := by rw [hz_norm]; nlinarith only [hrout_lo, hρtor_pos]
    obtain ⟨hz_pd, hz_rem, hz_chart⟩ := hr2_band_sub_chart z_u hz_gt_far hz_le1
    refine ⟨hz_pd, fun _ => hz_rem (by rw [hz_norm]; nlinarith only [hrout_lo, hρtor_pos]), ?_⟩
    let p_u : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_hi⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hcol := hSB_col p_u hu_lo
    change S_B.baseMap (euc2ProdToEuc4 (u, 0)) =
      S₁'.torusMap j' (extBasisModel4D true (collarLinMap Λ_c (euc2ProdToEuc4 (u, 0)))) at hcol
    rw [hcol, hz_chart]
    have hcore := p1bStep3_sub1E_oaiTorusPinched_extBasis_core hρtor_pos hρtor_le hΛc0 hΛc2 i₁.1.2 (by linarith only [hu_lo, hδB8]) hu_hi
    have hcl_n : ‖(euc4ToEuc2Prod (collarLinMap Λ_c (euc2ProdToEuc4 (u, 0)))).1‖ = 1 - Λ_c * (1 - ‖u‖) := by
      rw [collarLinMap_norm_fst (by simpa using hu_pos)
        (by simpa using show (0 : ℝ) < 1 - Λ_c * (1 - ‖u‖) by dsimp only [Λ_c]; linarith only [hu_lo, hδB8]),
        euc4ToEuc2Prod_euc2ProdToEuc4]
    have hcl_lo : 0 < ‖(euc4ToEuc2Prod (collarLinMap Λ_c (euc2ProdToEuc4 (u, 0)))).1‖ := by
      rw [hcl_n]; dsimp only [Λ_c]; linarith only [hu_lo, hδB8]
    have hcl_hi : ‖(euc4ToEuc2Prod (collarLinMap Λ_c (euc2ProdToEuc4 (u, 0)))).1‖ < 2 := by
      rw [hcl_n]; nlinarith only [hΛc0, hu_hi]
    rw [hS1'_ext true hcl_lo hcl_hi, hS1_torEq j₀, hej]
    cases hf : i₁.1.2
    · rw [hf] at hcore
      simp only [Bool.not_true, HandleSites.outletChart, Function.comp_apply, rotateNormal_one, id_eq]
      rw [← p1bStep3_sub1E_torusSwapAB4D_extBasisTrue_core hΛc0 hΛc2 (by linarith only [hu_lo, hδB8]) hu_hi]
      dsimp only [ρ_tor, lam_tor, z_u] at hcore ⊢
      exact congrArg (fun q => T6.Φ (r₁.surface.chart (Prod.map (r₁.surface.sites.torusInclusion i₁.1.1.1) id q))) hcore
    · rw [hf] at hcore
      simp only [HandleSites.outletChart, Function.comp_apply, rotateNormal_one, id_eq]
      dsimp only [ρ_tor, lam_tor, z_u] at hcore ⊢
      exact congrArg (fun q => T6.Φ (r₁.surface.chart (Prod.map (r₁.surface.sites.torusInclusion i₁.1.1.1) id q))) hcore
  obtain ⟨uInv, _, _, huInv_surj, huInv_open⟩ :=
    p1bStep3A_polarCollar_homeo_props hρtor_pos hρtor_le hΛc0 hΛc2 hδB0 hδB8
  let δ_band : ℝ := ρ_tor * (1 + Λ_c * (δ_B / 4))
  have hδb_lt_far : δ_band < ε_far := by
    dsimp only [δ_band, ρ_tor]; nlinarith only [hρ0, hρ_far, hΛc0, hΛc2, hδB0, hδB8]
  let O_band_in : Set r₂.surface.sites.ambientSurface :=
    r₂.surface.sites.planeInclusion '' {z : ℂ | 1 - δ_band < ‖z‖ ∧ ‖z‖ < 1 + ε_far}
  have hObi_open : IsOpen O_band_in := by
    have hsub_ch : {z : ℂ | 1 - δ_band < ‖z‖ ∧ ‖z‖ < 1 + ε_far} ⊆ r₂.surface.sites.planeChartSource := by
      intro z ⟨hz_lo, _⟩
      rw [HandleSites.planeChartSource, r₂.surface.sites.remainingPlane_iff]; intro p hp hmem
      rw [closedDisk_mem] at hmem
      have hinv : p.inverse.parametrize z = (p.radius⁻¹ : ℝ) • (z - p.center) := by
        change (-p.radius⁻¹) • p.center + p.radius⁻¹ • z = _; rw [neg_smul, smul_sub]; abel
      rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le),
        ← div_eq_inv_mul, div_le_iff₀ p.radius_pos] at hmem
      have h3 : ‖z‖ - ‖p.center‖ ≤ ‖z - p.center‖ := norm_sub_norm_le z p.center
      linarith [hη₂0_sites p hp, p.radius_pos, hεfar_η2]
    exact (r₂.surface.sites.diffeoOn_planeInclusion.mono hsub_ch).image
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
  let R2_in_c : Set complexTwoSpace := r₂.surface.parametrization '' (r₂.surface.sites.surface \ O_band_in)
  have hR2in_cpt_c : IsCompact R2_in_c :=
    (r₂.surface.sites.isCompact_surface.diff hObi_open).image_of_continuousOn
      (r₂.surface.continuousOn_parametrization.mono sdiff_subset)
  let R2_in : Set M := T6.Φ '' R2_in_c
  have hR2in_cl : IsClosed R2_in :=
    (hR2in_cpt_c.image_of_continuousOn (hΦ_cd.continuousOn.mono (by
      rintro _ ⟨x, hx, rfl⟩; exact hr₂_Wk ⟨x, hx.1, rfl⟩))).isClosed
  have hR2in_disj_tor : Disjoint R2_in (S₁'.torusMap j' '' modelPuncturedTorus4D) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨x, ⟨hx_s, hx_nO⟩, rfl⟩, rfl⟩ hy_tor
    have hy_S1 : T6.Φ (r₂.surface.parametrization x) ∈ S₁.toThickened.thickening := by
      rw [← hS1'_thick, S₁'.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j', hy_tor⟩)
    by_cases hx_far : x ∈ O_band_far
    · rcases hx_far with ⟨z, ⟨hz_lo, _⟩, rfl⟩
      have hz_le1 : ‖z‖ ≤ 1 := by
        have hmem := (r₂.surface.sites.planeInclusion_mem_surface_iff (by
          rw [HandleSites.planeChartSource, r₂.surface.sites.remainingPlane_iff]; intro p hp hmem
          rw [closedDisk_mem] at hmem
          have hinv : p.inverse.parametrize z = (p.radius⁻¹ : ℝ) • (z - p.center) := by
            change (-p.radius⁻¹) • p.center + p.radius⁻¹ • z = _; rw [neg_smul, smul_sub]; abel
          rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le),
            ← div_eq_inv_mul, div_le_iff₀ p.radius_pos] at hmem
          have h3 : ‖z‖ - ‖p.center‖ ≤ ‖z - p.center‖ := norm_sub_norm_le z p.center
          linarith [hη₂0_sites p hp, p.radius_pos, hεfar_η2])).mp hx_s
        exact mem_closedUnitDisk_iff.mp hmem
      have hz_n_in : ‖z‖ ≤ 1 - δ_band := by
        by_contra hgt; push Not at hgt; exact hx_nO ⟨z, ⟨hgt, by linarith⟩, rfl⟩
      have hch := (hr2_band_sub_chart z hz_lo hz_le1).2.2
      rw [hch, HandleSites.outletChart_base] at hy_S1
      have hgen_pt : i₁.1.2.coordinateCircle (radialDirection z) ∈ puncturedTorus :=
        axes_subset_puncturedTorus (coordinateCircle_axes i₁.1.2 (radialDirection z))
      have hnorm_w : ‖((i₁.1.2.signedDistance (1 - ‖z‖) : ℝ) : ℂ)‖ = 1 - ‖z‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        cases i₁.1.2
        · dsimp only [TorusFactor.signedDistance, id_eq]; exact abs_of_nonneg (by linarith only [hz_le1])
        · dsimp only [TorusFactor.signedDistance]; rw [abs_neg]; exact abs_of_nonneg (by linarith only [hz_le1])
      have hlt_tube : ‖((i₁.1.2.signedDistance (1 - ‖z‖) : ℝ) : ℂ)‖ < ρ_tube1s := by
        rw [hnorm_w]; linarith [hεfar_t1s, hρt1s_pos]
      have hle_tor := hS1_torNorm j₀ _ _ hgen_pt (by simpa [hej, HandleSites.generatingCircle] using hy_S1) hlt_tube
      rw [hnorm_w] at hle_tor
      have hgt_tor : ρ_tor < δ_band := by dsimp only [δ_band]; nlinarith only [hρtor_pos, hΛc0, hδB0]
      dsimp only [ρ_tor] at hgt_tor
      linarith only [hle_tor, hz_n_in, hgt_tor]
    · have hsub : r₁.surface.chart '' (r₁.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r₁.surface.chart '' (r₁.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_r2far)) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
      rcases hS1_tube hy_S1 with ⟨z', hz', hEq'⟩
      have hz'W : z' ∈ W_k := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube1_sub (show (s, w) ∈ U_surf1 ×ˢ ball 0 ρ_tube1 from
        ⟨hsurf1_sub hs, mem_ball_zero_iff.mpr (by linarith only [mem_closedBall_zero_iff.mp hw, hρ_t1])⟩)).2
      have hzx := hΦ_inj (hr₂_Wk ⟨x, hx_s, rfl⟩) hz'W hEq'.symm
      exact Set.disjoint_left.mp hSep_r2far ⟨x, ⟨hx_s, hx_far⟩, rfl⟩ (hzx ▸ hsub hz')
  have hr2_partition : T6.Φ '' r₂.surface.image ⊆ R2_in ∪ S₁'.toThickened.thickening ∪ S_B.toThickened.coreSurface := by
    rintro _ ⟨_, ⟨x, hx_s, rfl⟩, rfl⟩
    by_cases hx_in : x ∈ O_band_in
    · rcases hx_in with ⟨z, ⟨hz_lo, _⟩, rfl⟩
      have hz_le1 : ‖z‖ ≤ 1 := by
        have hmem := (r₂.surface.sites.planeInclusion_mem_surface_iff (by
          rw [HandleSites.planeChartSource, r₂.surface.sites.remainingPlane_iff]; intro p hp hmem
          rw [closedDisk_mem] at hmem
          have hinv : p.inverse.parametrize z = (p.radius⁻¹ : ℝ) • (z - p.center) := by
            change (-p.radius⁻¹) • p.center + p.radius⁻¹ • z = _; rw [neg_smul, smul_sub]; abel
          rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le),
            ← div_eq_inv_mul, div_le_iff₀ p.radius_pos] at hmem
          have h3 : ‖z‖ - ‖p.center‖ ≤ ‖z - p.center‖ := norm_sub_norm_le z p.center
          linarith [hη₂0_sites p hp, p.radius_pos, hεfar_η2])).mp hx_s
        exact mem_closedUnitDisk_iff.mp hmem
      by_cases hz_tor : 1 - ρ_tor ≤ ‖z‖
      · left; right; rw [hS1'_thick, S₁.thickening_eq]; right; refine mem_iUnion.mpr ⟨j, ?_⟩
        obtain ⟨z_m, hz_m, hz_eq⟩ := p1bStep3_sub1E_outlet_innerBand_mem_modelTorus hρtor_pos hρtor_le i₁.1.2 hz_tor hz_le1
        refine ⟨z_m, hz_m, ?_⟩
        rw [hS1_torEq j₀, hej, (hr2_band_sub_chart z (by linarith) hz_le1).2.2]
        dsimp only [ρ_tor] at hz_eq
        simp only [HandleSites.outletChart, Function.comp_apply, rotateNormal_one, id_eq]
        rw [hz_eq]
      · push Not at hz_tor; right
        obtain ⟨hu_lo, hu_hi, hu_eq⟩ := huInv_surj z hz_lo hz_tor
        set u := uInv z
        have hu_ne : ‖u‖ ≠ 0 := by linarith
        have hcol := (hSB_collar_r2 u hu_lo.le hu_hi.le).2.2
        have hu_ne0 : u ≠ 0 := norm_ne_zero_iff.mp hu_ne
        have hzu : (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
            (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
              ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr (by
                rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ hu_ne])⟩)).val = z := by
          simpa [dite_eq_right hu_ne0, lam_tor] using hu_eq
        rw [hzu] at hcol
        rw [← hcol, S_B.coreSurface_eq]; left
        let p_u : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_hi.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hp_punc : p_u ∈ puncturedDiscBase S_B.toThickened.genus S_B.genus_pos := fun l => by
          by_contra hlt; push Not at hlt
          have := punctureBall_norm_lt_quarter S_B.genus_pos l hlt.le
          linarith
        exact ⟨handleToEuc4 p_u, ⟨p_u, ⟨hp_punc, rfl⟩, rfl⟩, rfl⟩
    · left; left; exact ⟨_, ⟨x, ⟨hx_s, hx_in⟩, rfl⟩, rfl⟩
  -- Step 7: Pick `α_ext, ρ_ext`, build `Z_core`, `V_amb`, and run `p1bStep3A_exterior_TMinus_coreAvoid` (`a := 3`)!
  obtain ⟨δ_φ, hδφ_pos, hKproj_colL⟩ :=
    hKproj_colL_fn S₁ j hρtor_pos hρtor_le (by dsimp [ρ_tor]; linarith) (fun z => by dsimp only [j]; rw [hS1_torEq j₀, hej])
  obtain ⟨α_ext, hαext0, hαext_bd, hαext16, hαext_φ⟩ :
      ∃ α_ext : ℝ, 0 < α_ext ∧ α_ext ≤ gropeShiftBound 4 ∧ α_ext ≤ 1 / 16 ∧ α_ext ≤ δ_φ / 2 :=
    ⟨min (gropeShiftBound 4) (δ_φ / 2),
      lt_min (by dsimp [gropeShiftBound]; positivity) (by positivity),
      min_le_left _ _,
      ((min_le_left _ _).trans (gropeShiftBound_le_200 4)).trans (by norm_num),
      min_le_right _ _⟩
  obtain ⟨ρ_ext, hρext0, hρext_sin, hρext32⟩ :
      ∃ ρ_ext : ℝ, 0 < ρ_ext ∧ ρ_ext ≤ Real.sin α_ext / 8 ∧ ρ_ext ≤ 1 / 32 := by
    have hα_lt_pi : α_ext < Real.pi := by linarith [Real.two_le_pi]
    exact ⟨min (Real.sin α_ext / 8) (1 / 32),
      lt_min (by have := Real.sin_pos_of_pos_of_lt_pi hαext0 hα_lt_pi; positivity) (by norm_num),
      min_le_left _ _, min_le_right _ _⟩
  let Z_core : Set M := T6.Φ '' (dec.h₁ i₁d).support ∪ K_colL ∪ T6.Φ '' r₁.surface.image
  have hZcore_cl : IsClosed Z_core :=
    ((((dec.h₁ i₁d).compact_support.image_of_continuousOn (hΦ_cd.continuousOn.mono hh1d_Wk)).isClosed).union hKcolL_cl).union
      ((r₁.surface.isCompact_image.image_of_continuousOn (hΦ_cd.continuousOn.mono hr₁_Wk)).isClosed)
  have hZcore_disj_proj : Disjoint Z_core
      (S₁'.torusMap j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α_ext ρ_ext) ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) := by
    obtain ⟨hKproj_sub_S1, hKproj_disj_r1⟩ :=
      uniDrv_step0_Kproj_sub_and_disj_r1 r₁.surface hΦ_inj he_eq1 hsurf1_sub hρt1_pos htube1_sub
        i₁.1.1 i₁.1.2 S₁ j S₁' j' hS1'_thick hS1'_torMap hρtor_pos hρtor_le
        (by dsimp [ρ_tor]; linarith) (fun z => by dsimp only [j]; rw [hS1_torEq j₀, hej])
        hαext0 hαext16 hρext0 hρext_sin hρext32
    have hRdual_split : ∀ y ∈ T6.Φ '' r₂d.surface.image,
        y ∉ S₁.toThickened.thickening ∨
        ∃ z_d : ℂ, 1 - ρ_tube1 < ‖z_d‖ ∧ ‖z_d‖ ≤ 1 ∧
          y = T6.Φ (r₁.surface.chart (r₁.surface.sites.outletChart i₁.1.1.1 (p1bStep3_swapFactor i₁.1.2) 1 (z_d, 0))) := by
      rintro _ ⟨x, hx, rfl⟩
      have hxb : x ∈ (dec.h₁ i₁d).support := dec.eq₂ i₁d ▸ Tower.stage (dec.h₂ i₁d) (r₂d.body hx)
      rcases hKhdin_split x hxb with hIn | ⟨z_d, hlo, hhi, hEq⟩
      · left; intro hyS
        have hsub : r₁.surface.chart '' (r₁.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
            r₁.surface.chart '' (r₁.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_hdin)) :=
          image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
        rcases hS1_tube hyS with ⟨z', hz', hEq'⟩
        have hz'W : z' ∈ W_k := by
          rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
          exact (htube1_sub (show (s, w) ∈ U_surf1 ×ˢ ball 0 ρ_tube1 from
        ⟨hsurf1_sub hs, mem_ball_zero_iff.mpr (by linarith only [mem_closedBall_zero_iff.mp hw, hρ_t1])⟩)).2
        have hzx := hΦ_inj (hh1d_Wk hxb) hz'W hEq'.symm
        exact Set.disjoint_left.mp hSep_hdin hIn (hzx ▸ hsub hz')
      · right
        have h1 : 1 - ε_gd / 2 < ‖z_d‖ := by linarith [min_le_left (ε_gd / 2) (η₂d_0 / 2), min_le_left (min (ε_gd / 2) (η₂d_0 / 2)) (ρ_tube1 / 2)]
        have h2 : 1 - ρ_tube1 < ‖z_d‖ := by linarith [min_le_right (min (ε_gd / 2) (η₂d_0 / 2)) (ρ_tube1 / 2)]
        have hrad1 : ‖(radialDirection z_d).val‖ = 1 := unitSphere.unit _
        have hz_V : (z_d, (0 : ℂ)) ∈ V_gd := hVgd'_mem (hεgd_thick (Metric.mem_thickening_iff.mpr
          ⟨((radialDirection z_d).val, 0), attachingCircle_iff.mpr ⟨hrad1, rfl⟩, by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
            have hsub : z_d - (radialDirection z_d).val = (‖z_d‖ - 1) • (radialDirection z_d).val := by
              rw [sub_smul, one_smul, scale_radialDirection z_d]
            rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one, abs_of_nonpos (by linarith)]
            linarith⟩))
        have hEq2 := hVgd_eq (z_d, 0) hz_V
        rw [hOut1_eq i₁d] at hEq2
        exact ⟨z_d, h2, hhi, by rw [hEq, hEq2]; rfl⟩
    have hKproj_r2d : Disjoint (T6.Φ '' r₂d.surface.image)
        (S₁'.torusMap j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α_ext ρ_ext) ''
          {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
            ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) :=
      uniDrv_Kproj_disj_r3Dual_of_torMap r₁.surface r₂d.surface hΦ_inj
        he_eq1 hsurf1_sub htube1_sub i₁.1.1 i₁.1.2 S₁ j S₁' j' hS1'_torMap hρtor_pos hρtor_le
        (by dsimp [ρ_tor]; linarith) (fun z => by dsimp only [j]; rw [hS1_torEq j₀, hej]) hRdual_split
        hαext0 hαext16 hρext0 hρext_sin
    refine Disjoint.union_left (Disjoint.union_left ?_
      (hKproj_colL hαext0 hαext16 hαext_φ hρext0 hρext_sin S₁' j'
        (fun hf θ φ wv hθ hφ hw => by simpa [hf] using hS1'_torMap θ φ wv hθ hφ hw)
        (fun hf θ φ wv hθ hφ hw => by simpa [hf] using hS1'_torMap θ φ wv hθ hφ hw)))
      hKproj_disj_r1
    rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hyP
    rcases hKhdin_split x hx with hIn | ⟨z_d, hlo, hhi, hEq⟩
    · have hyS := hKproj_sub_S1 hyP
      have hsub : r₁.surface.chart '' (r₁.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r₁.surface.chart '' (r₁.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_hdin)) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
      rcases hS1_tube hyS with ⟨z', hz', hEq'⟩
      have hz'W : z' ∈ W_k := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube1_sub (show (s, w) ∈ U_surf1 ×ˢ ball 0 ρ_tube1 from
        ⟨hsurf1_sub hs, mem_ball_zero_iff.mpr (by linarith only [mem_closedBall_zero_iff.mp hw, hρ_t1])⟩)).2
      exact Set.disjoint_left.mp hSep_hdin hIn (hΦ_inj (hh1d_Wk hx) hz'W hEq'.symm ▸ hsub hz')
    · have hx_r2d : x ∈ r₂d.surface.image := by
        have h1 : 1 - η₂d_0 / 2 < ‖z_d‖ := by
          linarith [min_le_right (ε_gd / 2) (η₂d_0 / 2), min_le_left (min (ε_gd / 2) (η₂d_0 / 2)) (ρ_tube1 / 2)]
        have hz_pd : z_d ∈ r₂d.surface.sites.puncturedDisk := by
          refine ⟨mem_closedUnitDisk_iff.mpr hhi, ?_⟩
          rw [HandleSites.puncturedPlane, r₂d.surface.sites.remainingPlane_iff]
          intro p hp hmem
          rw [mem_ball_zero_iff] at hmem
          have hinv : p.inverse.parametrize z_d = (p.radius⁻¹ : ℝ) • (z_d - p.center) := by
            change (-p.radius⁻¹) • p.center + p.radius⁻¹ • z_d = _; rw [neg_smul, smul_sub]; abel
          rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le),
            ← div_eq_inv_mul, div_lt_iff₀ p.radius_pos] at hmem
          have h3 : ‖z_d‖ - ‖p.center‖ ≤ ‖z_d - p.center‖ := norm_sub_norm_le z_d p.center
          linarith [hη₂d0_sites p hp, p.radius_pos]
        rw [hEq, dec.eq₂ i₁d]
        exact ⟨r₂d.surface.sites.planeInclusion z_d, r₂d.surface.sites.plane_mem_surface hz_pd, rfl⟩
      exact Set.disjoint_left.mp hKproj_r2d ⟨x, hx_r2d, rfl⟩ hyP
  -- `G_A.carrier` avoids `K_colL` AND `T6.Φ '' r₁.surface.image`!
  have hGA_car_disj_colL_r1 : Disjoint G_A.carrier (K_colL ∪ T6.Φ '' r₁.surface.image) := by
    rw [Set.disjoint_left]; rintro y (hb | hc) (hCL | hr1)
    · rcases hGA_body y hb with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
      · exact Set.disjoint_left.mp hUboxh1_disj_colL ⟨z, hKbd_sub hz, rfl⟩ hCL
      · exact (hExtCol_false p hge).2.2.2.2.2.2.2.2.2 hCL
    · rcases hGA_body y hb with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
      · rcases hr1 with ⟨w, hw, hEq⟩
        exact Set.disjoint_left.mp hUboxh1_disj_r1 (hKbd_sub hz) (hΦ_inj (hr₁_Wk hw) (hUboxh1_Wk (hKbd_sub hz)) hEq ▸ r₁.body hw)
      · obtain ⟨heq, ht, _, _, ht1, _, hpos, hneg, _, _⟩ := hExtCol_false p hge
        rcases hr1 with ⟨_, ⟨s, hs, rfl⟩, hEq⟩
        have hs1 := htube1_sub (show (_, _) ∈ U_surf1 ×ˢ ball 0 ρ_tube1 from
          ⟨hsurf1_sub (r₁.surface.sites.torus_mem_surface i₁.1.1.2 _ ht), mem_ball_zero_iff.mpr ht1⟩)
        have hs2 := htube1_sub (show (s, 0) ∈ U_surf1 ×ˢ ball 0 ρ_tube1 from
          ⟨hsurf1_sub hs, mem_ball_self hρt1_pos⟩)
        have hs1W : r₂d.surface.attachingBoundary.chart
            (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_d (TW_n (handleToEuc4 p))) ∈ W_k := by
          rw [heq]; exact hs1.2
        have hch := hΦ_inj hs2.2 hs1W hEq
        rw [heq] at hch
        have hpair := e_r1.injOn hs2.1 hs1.1 (by rw [congrFun he_eq1, congrFun he_eq1]; exact hch)
        have hre := congrArg (fun q : r₁.surface.sites.ambientSurface × ℂ => q.2.re) hpair
        dsimp only at hre
        cases hf : i₁.1.2
        · linarith [hneg (by simp [i₁d, p1bStep3_swapFactor, hf]), Complex.zero_re]
        · linarith [hpos (by simp [i₁d, p1bStep3_swapFactor, hf]), Complex.zero_re]
    · rcases hGA_caps hc with ⟨z, hz, rfl⟩ | hE1
      · exact Set.disjoint_left.mp hUboxh1_disj_colL ⟨z, hKbd_sub hz, rfl⟩ hCL
      · exact Set.disjoint_left.mp hE1_colL hE1 (hKcolL_eq ▸ hCL)
    · rcases hGA_caps hc with ⟨z, hz, rfl⟩ | hE1
      · rcases hr1 with ⟨w, hw, hEq⟩
        exact Set.disjoint_left.mp hUboxh1_disj_r1 (hKbd_sub hz) (hΦ_inj (hr₁_Wk hw) (hUboxh1_Wk (hKbd_sub hz)) hEq ▸ r₁.body hw)
      · exact Set.disjoint_left.mp hE1_b5 hE1 (image_mono (fun x hx => Or.inl (Or.inl (Or.inl (Or.inl (r₁.body hx))))) hr1)
  have hZcore_rot_disj : ∀ {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32)
      {β : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ gropeShiftBound 4)
      (hρs : ρ_ext ≤ |Real.sin β| / 8),
      have hρ32 : ρ_ext ≤ 1 / 32 := by
        have h1 : |Real.sin β| ≤ 1 / 200 := Real.abs_sin_le_abs.trans (hβ.trans (gropeShiftBound_le_200 4))
        linarith
      Disjoint ((G_A.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρext0 hρ32).1.carrier Z_core := by
    intro c hc0 hc β hβ0 hβ hρs hρ32
    have hsub_car : ((G_A.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρext0 hρ32).1.carrier ⊆ G_A.carrier :=
      (union_subset_union ((G_A.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρext0 hρ32).2.1
        ((G_A.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρext0 hρ32).2.2.1).trans
        (union_subset_union ((G_A.shrinkOuterCollar hc0 hc).2.1.trans sdiff_subset) (G_A.shrinkOuterCollar hc0 hc).2.2.1.subset)
    have hdisj_cr := hGA_car_disj_colL_r1.mono_left hsub_car
    exact Disjoint.union_right (Disjoint.union_right (hGA_rot hc0 hc hβ0 hβ hρext0 hρs)
      (hdisj_cr.mono_right subset_union_left)) (hdisj_cr.mono_right subset_union_right)
  -- Open room `V_amb` around `S₁'.torusMap j' '' modelPuncturedTorus4D` avoiding `K_bd`, `E_caps_h1`, `R2_in`, `Z_nTor`!
  let Z_Vexcl : Set M := T6.Φ '' K_bd ∪ E_caps_h1 ∪ R2_in ∪ Z_nTor
  have hZVexcl_cl : IsClosed Z_Vexcl :=
    ((((hKbd_cpt.image_of_continuousOn (hΦ_cd.continuousOn.mono (hKbd_sub.trans hUboxh1_Wk))).isClosed).union
      hE1_cpt.isClosed).union hR2in_cl).union hZnTor_cl
  let V_amb : Set M := (T6.Φ '' W_k) \ Z_Vexcl
  have hVamb_o : IsOpen V_amb := hΦWk_o.sdiff hZVexcl_cl
  have hVamb_tor : S₁'.torusMap j' '' modelPuncturedTorus4D ⊆ V_amb := by
    intro y hy
    have hS1_m : y ∈ S₁.toThickened.thickening := by
      rw [← hS1'_thick, S₁'.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j', hy⟩)
    refine ⟨hS1_W hS1_m, ?_⟩
    rintro (((hK | hE) | hR2) | hNT)
    · exact Set.disjoint_left.mp hS1_disj_Kbd hS1_m hK
    · exact Set.disjoint_left.mp hS1_disj_E1 hS1_m hE
    · exact Set.disjoint_left.mp hR2in_disj_tor hR2 hy
    · exact Set.disjoint_left.mp hS1'_tor_nTor hNT hy
  have hVamb_disj_GAcaps : Disjoint V_amb (SmoothModelGrope4D.capsCarrier G_A) := by
    rw [Set.disjoint_left]; intro y hyV hyC
    rcases hGA_caps hyC with hK | hE
    · exact hyV.2 (Or.inl (Or.inl (Or.inl hK)))
    · exact hyV.2 (Or.inl (Or.inl (Or.inr hE)))
  obtain ⟨ε_ext, δ_B', b_ext, T_ext, D_ext, hε0, _, hε8, hδB'0, hδB'4, hεΛ,
      hText_body_sub, hText_caps_sub, _, hText_body_Z, hText_caps_Z,
      hText_disj_S1, hText_disj_SB, hText_inter_D, hDext_injOn, hDext_sub, hDext_Z, _,
      hDext_formula, hDext_hits⟩ :=
    p1bStep3A_exterior_TMinus_coreAvoid (a := 3) S₁' j' G_A S_B
      hδA0 hδA8 hΛc0 hΛc2 hδB0 hδB8 hΛc0 hΛc2 hGA_col hSB_col
      hGA_inter_S1 hSB_inter_S1 hGA_disj_SB hGA_openCaps_disj
      (ε_max := 1 / 8) (by norm_num) hαext0 hαext_bd hρext0 hρext_sin
      V_amb hVamb_o hVamb_tor (hWk_obs.mono_left sdiff_subset)
      (hVamb_disj_GAcaps.mono_right (uniDrv_openCapsCarrier_subset_capsCarrier G_A))
      ∅ isClosed_empty (Set.empty_disjoint _) Z_core hZcore_cl hZcore_disj_proj hZcore_rot_disj
  -- Step 8: Verify `T_ext.carrier` avoids ALL of `Z_ALL_BASE := T6.baseCarrier ∪ K_for` and contract `T_ext → Δ0`!
  let Z_ALL_BASE : Set M := T6.baseCarrier ∪ K_for
  have hZallbase_cl : IsClosed Z_ALL_BASE := T6.isCompact_baseCarrier.isClosed.union hKfor_cl
  have hBase_cover : T6.baseCarrier ⊆ Z_core ∪ Z_nTor ∪ T6.Φ '' r₂.surface.image := by
    rintro y (⟨z, hz | hL, rfl⟩ | hCol_pt)
    · rw [dec.eq₁] at hz
      rcases hz with hr1 | hch1
      · have hr1_img : z ∈ r₁.surface.image := by rcases hr1 with h | ⟨hEq, _⟩; exact h; cases hEq
        exact Or.inl (Or.inl (Or.inr ⟨z, hr1_img, rfl⟩))
      · rcases mem_iUnion.mp hch1 with ⟨j₁, hj₁⟩
        by_cases h1 : j₁ = i₁
        · subst h1; rw [dec.eq₂ j₁] at hj₁
          rcases hj₁ with hr2 | hch2
          · have hr2_img : z ∈ r₂.surface.image := by rcases hr2 with h | ⟨hEq, _⟩; exact h; cases hEq
            exact Or.inr ⟨z, hr2_img, rfl⟩
          · rcases mem_iUnion.mp hch2 with ⟨i₂, hi₂⟩
            exact Or.inl (Or.inr (hH2_sub_nTor j₁ i₂ ⟨z, hi₂, rfl⟩))
        · by_cases h1d : j₁ = i₁d
          · subst h1d; exact Or.inl (Or.inl (Or.inl (Or.inl ⟨z, hj₁, rfl⟩)))
          · exact Or.inl (Or.inr (hOth1_sub_nTor j₁ h1 h1d ⟨z, hj₁, rfl⟩))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (hKcolL_eq.symm ▸ Or.inr ⟨z, hL, rfl⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (hKcolL_eq.symm ▸ Or.inl hCol_pt))))
  have hGA_body_disj_Zall_sdiff : ∀ y ∈ SmoothModelGrope4D.bodyCarrier G_A, y ∉ Z_core → y ∉ Z_ALL_BASE := by
    intro y hyA hynZ hbase
    rcases hbase with hown | hfor
    · rcases hown with ⟨w, hw | hL, hEq⟩ | hCol_pt
      · rw [dec.eq₁] at hw
        rcases hw with hr1 | hch1
        · have hr1_img : w ∈ r₁.surface.image := by rcases hr1 with h | ⟨hE, _⟩; exact h; cases hE
          exact hynZ (Or.inr ⟨w, hr1_img, hEq⟩)
        · rcases mem_iUnion.mp hch1 with ⟨j₁, hj₁⟩
          by_cases hjd : j₁ = i₁d
          · subst hjd; exact hynZ (Or.inl (Or.inl ⟨w, hj₁, hEq⟩))
          · rcases hGA_body y hyA with ⟨z, hz, hEq2⟩ | ⟨p, hge, hEq2⟩
            · have hzx := hΦ_inj (hUboxh1_Wk (hKbd_sub hz))
                (hTow_Wk (dec.eq₁.symm ▸ Tower.child_subset dec.h₁ j₁ hj₁)) (hEq2.trans hEq.symm)
              exact Set.disjoint_left.mp (hUboxh1_disj_other j₁ hjd) (hKbd_sub hz) (hzx ▸ hj₁)
            · obtain ⟨heq, ht, hside, _, ht1, hle_nTor, hpos, hneg, _, _⟩ := hExtCol_false p hge
              by_cases hj1 : j₁ = i₁
              · subst j₁
                by_cases hbd : w ∈ (dec.h₁ i₁).attachingBoundary.support
                · have hr1_w : w ∈ r₁.surface.image := by
                    have h1 : w ∈ r₁.support :=
                      ((ha₁.entry i₁).framedCircle_image_eq ▸ (r₁.tips i₁).trans r₁.nostrict) hbd
                    rcases h1 with h | ⟨hE, _⟩; exact h; cases hE
                  exact hynZ (Or.inr ⟨w, hr1_w, hEq⟩)
                · have hs1 := htube1_sub (show (_, _) ∈ U_surf1 ×ˢ ball 0 ρ_tube1 from
                    ⟨hsurf1_sub (r₁.surface.sites.torus_mem_surface i₁.1.1.2 _ ht), mem_ball_zero_iff.mpr ht1⟩)
                  have hs1W : r₂d.surface.attachingBoundary.chart
                      (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_d (TW_n (handleToEuc4 p))) ∈ W_k := by
                    rw [heq]; exact hs1.2
                  have hzx := hΦ_inj hs1W (hh1_Wk hj₁) (hEq2.symm.trans hEq.symm)
                  rw [heq] at hzx
                  exact hUc1_side i₁ i₁d hi₁_ne.symm _ _ ht hside.le hpos hneg (hzx ▸ hUc1_int i₁ ⟨hj₁, hbd⟩)
              · have hmem_oth : y ∈ Z_nTor := hOth1_sub_nTor j₁ hj1 hjd ⟨w, hj₁, hEq⟩
                exact (hρnTor_sub ⟨(r₁.surface.sites.torusInclusion i₁.1.1.1 _, _),
                  ⟨⟨_, ht, rfl⟩, mem_closedBall_zero_iff.mpr hle_nTor⟩, rfl⟩).2
                  (by rw [← heq, ← hEq2]; exact hmem_oth)
      · exact hynZ (Or.inl (Or.inr (hKcolL_eq.symm ▸ Or.inr ⟨w, hL, hEq⟩)))
      · exact hynZ (Or.inl (Or.inr (hKcolL_eq.symm ▸ Or.inl hCol_pt)))
    · exact Set.disjoint_left.mp hWk_for (hGA_W hyA) hfor
  -- Open `(1, 4)`-mixed-chain room `U_14` avoiding `OG.obstacleWExt`, and contraction `T_ext → Δ0`!
  let U_14 : Set M :=
    {x : M | P1BStep3MixedChain r ε 1 4 x (T6.collar.collarMap p1bStep3_t6_anchorCollarPt)} \ OG.obstacleWExt
  have hU14_o : IsOpen U_14 :=
    (p1bStep3_mixedChain_isOpen_left P.continuous_r (Or.inl le_rfl) _).sdiff OG.isClosed_obstacleWExt
  have hU14_obs : Disjoint U_14 OG.obstacleWExt := disjoint_sdiff_self_left
  have hWk_sub_U14 : T6.Φ '' W_k ⊆ U_14 := fun x hx =>
    ⟨p1bStep3_mixedChain_mono (Nat.zero_le 1) (by omega)
      (p1bStep3_mixedChain_of_mem_H5U T6 (T6.image_sub (image_mono hWk_sub hx))),
     Set.disjoint_left.mp hWk_obs hx⟩
  have hE1_sub_U14 : E_caps_h1 ⊆ U_14 := fun x hx => by
    rcases mem_iUnion.mp (hE1_sub_cap7 hx) with ⟨t, ht⟩
    exact ⟨p1bStep3_mixedChain_mono le_rfl (by omega) (uniDrv_cap7_framing_mixedChain_1_1 S0 k t ht),
      Set.disjoint_left.mp (S0.cap7_gp k t).disc.disc.disjoint_K ht⟩
  have hText_UZ : T_ext.carrier \ Set.range b_ext.map ⊆ U_14 \ (Z_ALL_BASE ∪ Set.range D_ext.disc.framing) := by
    rintro y ⟨hy, hynb⟩
    rcases hy with hb | hc
    · have hynZ : y ∉ Z_core := Set.disjoint_left.mp hText_body_Z hb
      have hynD : y ∉ Set.range D_ext.disc.framing := fun hD => hynb (hText_inter_D ▸ ⟨hb, hD⟩)
      rcases hText_body_sub hb with hGA | hV
      · exact ⟨hWk_sub_U14 (hGA_W hGA), fun hbad =>
          hbad.elim (hGA_body_disj_Zall_sdiff y hGA hynZ) hynD⟩
      · refine ⟨hWk_sub_U14 hV.1.1, fun hbad => hbad.elim (fun hZall => ?_) hynD⟩
        rcases hZall with hown | hfor
        · rcases hBase_cover hown with (hZc | hNT) | hr2
          · exact hynZ hZc
          · exact hV.1.2 (Or.inr hNT)
          · rcases hr2_partition hr2 with (hR2 | hS1') | hSB
            · exact hV.1.2 (Or.inl (Or.inr hR2))
            · exact hV.2 (Or.inl (Or.inl hS1'))
            · exact Set.disjoint_left.mp hText_disj_SB hb (S_B.toThickened.coreSurface_subset hSB)
        · exact Set.disjoint_left.mp hWk_for hV.1.1 hfor
    · have hynZ : y ∉ Z_core := Set.disjoint_left.mp hText_caps_Z hc
      have hGA_c : y ∈ SmoothModelGrope4D.capsCarrier G_A := hText_caps_sub hc
      have hynD : y ∉ Set.range D_ext.disc.framing := fun hD =>
        Set.disjoint_left.mp hVamb_disj_GAcaps (hDext_sub hD).1 hGA_c
      rcases hGA_caps hGA_c with ⟨z, hz, rfl⟩ | hE1
      · refine ⟨hWk_sub_U14 ⟨z, hUboxh1_Wk (hKbd_sub hz), rfl⟩, fun hbad => hbad.elim (fun hZall => ?_) hynD⟩
        rcases hZall with hown | hfor
        · rcases hown with ⟨w, hw | hL, hEq⟩ | hCol_pt
          · rw [dec.eq₁] at hw
            rcases hw with hr1 | hch1
            · have hr1_img : w ∈ r₁.surface.image := by rcases hr1 with h | ⟨hE, _⟩; exact h; cases hE
              exact hynZ (Or.inr ⟨w, hr1_img, hEq⟩)
            · rcases mem_iUnion.mp hch1 with ⟨j₁, hj₁⟩
              by_cases hjd : j₁ = i₁d
              · subst hjd; exact hynZ (Or.inl (Or.inl ⟨w, hj₁, hEq⟩))
              · have hzx := hΦ_inj (hUboxh1_Wk (hKbd_sub hz))
                  (hTow_Wk (dec.eq₁.symm ▸ Tower.child_subset dec.h₁ j₁ hj₁)) hEq.symm
                exact Set.disjoint_left.mp (hUboxh1_disj_other j₁ hjd) (hKbd_sub hz) (hzx ▸ hj₁)
          · exact hynZ (Or.inl (Or.inr (hKcolL_eq.symm ▸ Or.inr ⟨w, hL, hEq⟩)))
          · exact hynZ (Or.inl (Or.inr (hKcolL_eq.symm ▸ Or.inl hCol_pt)))
        · exact Set.disjoint_left.mp hWk_for ⟨z, hUboxh1_Wk (hKbd_sub hz), rfl⟩ hfor
      · refine ⟨hE1_sub_U14 hE1, fun hbad => hbad.elim (fun hZall => ?_) hynD⟩
        have hyn1d : y ∉ T6.Φ '' (dec.h₁ i₁d).support := fun h => hynZ (Or.inl (Or.inl h))
        rcases hZall with hown | hfor
        · exact hE1_clean y hE1 hyn1d k hown
        · rcases hKfor_elim y hfor with ⟨l, _, hl⟩
          exact hE1_clean y hE1 hyn1d l hl
  have hbext_disj_Zall : Disjoint (Set.range b_ext.map) Z_ALL_BASE := by
    rw [Set.disjoint_left]; intro y hyb hZall
    have hD : y ∈ Set.range D_ext.disc.framing := by rcases hyb with ⟨p, rfl⟩; exact ⟨p.1, D_ext.disc.agrees_boundary p⟩
    have hTb : y ∈ SmoothModelGrope4D.bodyCarrier T_ext := SmoothModelGrope4D.bdry_subset_bodyCarrier T_ext hyb
    have hV := hDext_sub hD
    rcases hZall with hown | hfor
    · rcases hBase_cover hown with (hZc | hNT) | hr2
      · exact hV.2 (Or.inr hZc)
      · exact hV.1.2 (Or.inr hNT)
      · rcases hr2_partition hr2 with (hR2 | hS1') | hSB
        · exact hV.1.2 (Or.inl (Or.inr hR2))
        · exact hV.2 (Or.inl (Or.inl hS1'))
        · exact Set.disjoint_left.mp hText_disj_SB hTb (S_B.toThickened.coreSurface_subset hSB)
    · exact Set.disjoint_left.mp hWk_for hV.1.1 hfor
  have hDext_cl : IsClosed (Set.range D_ext.disc.framing) :=
    (isCompact_range D_ext.disc.framing.continuous).isClosed
  obtain ⟨Δ0, _, _, _, hΔ_open, hΔ_rng, hΔ_sign, hΔ_fin, hΔ_nt, hΔ_bal⟩ :=
    p1bStep3_uniDrv_contract_height4_to_balanced_cap P.orient T_ext U_14 hU14_o hU14_obs
      (Z_ALL_BASE ∪ Set.range D_ext.disc.framing) (hZallbase_cl.union hDext_cl) hText_UZ
  have hΔ_rng_U14 : Set.range Δ0.disc.framing ⊆ U_14 := fun y hy => by
    rcases hΔ_rng hy with h1 | hb
    · exact h1.1
    · have hD : y ∈ Set.range D_ext.disc.framing := by rcases hb with ⟨p, rfl⟩; exact ⟨p.1, D_ext.disc.agrees_boundary p⟩
      exact hWk_sub_U14 (hDext_sub hD).1.1
  have hΔ_disj_Zall : Disjoint (Set.range Δ0.disc.framing) Z_ALL_BASE := by
    rw [Set.disjoint_left]; intro y hy hZall
    rcases hΔ_rng hy with h1 | hb
    · exact h1.2 (Or.inl hZall)
    · exact Set.disjoint_left.mp hbext_disj_Zall hb hZall
  -- Step 9: Prove `hCore_in_F` & `hOff_core` on `S_B`'s outer collar and invoke `uniDrv_step0_finish_dualSphere`!
  have hCore_in_F : ∀ u : Euc2, 1 - δ_B' < ‖u‖ → ‖u‖ < 1 →
      S_B.baseMap (euc2ProdToEuc4 (u, 0)) ∈ (T6.Φ '' W_k) \ (Z_core ∪ Z_nTor) := by
    intro u hu_lo hu_hi
    have hu_loB : 1 - δ_B / 4 ≤ ‖u‖ := by linarith only [hu_lo, hδB'4]
    obtain ⟨hz_pd, _, hcol⟩ := hSB_collar_r2 u hu_loB hu_hi.le
    rw [hcol]
    set z_u : ℂ := (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
      (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
        ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith only [hu_lo, hδB'4, hδB8]),
            inv_mul_cancel₀ (by linarith only [hu_lo, hδB'4, hδB8])])⟩)).val
    have hamp_le2 : 1 + Λ_c * (1 - ‖u‖) ≤ 2 := by dsimp only [Λ_c]; linarith only [hu_lo, hδB'4, hδB8]
    have h1m_pos : 0 < 1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖)) := by
      have hpi4 : 1 / (2 * Real.pi) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.two_le_pi])
      have : ρ_tor < 1 / 4 := by dsimp [ρ_tor]; linarith only [hρ_pi, hpi4]
      nlinarith only [hamp_le2, hρtor_pos, this]
    have hz_norm : ‖z_u‖ = 1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖)) := by
      dsimp only [z_u]; rw [norm_smul, Real.norm_of_nonneg h1m_pos.le, unitSphere.unit, mul_one]
    have hz_gt_far : 1 - ε_far < ‖z_u‖ := by
      rw [hz_norm]; dsimp only [ρ_tor]
      have hmul : (ρ_base / 8) * (1 + Λ_c * (1 - ‖u‖)) ≤ (ρ_base / 8) * 2 :=
        mul_le_mul_of_nonneg_left hamp_le2 (by linarith only [hρ0])
      linarith only [hmul, hρ_far, hεfar_pos]
    have hz_lt1 : ‖z_u‖ < 1 := by rw [hz_norm]; dsimp only [Λ_c]; nlinarith only [hρtor_pos, hu_hi]
    have hpt_Wk : r₂.surface.parametrization (r₂.surface.sites.planeInclusion z_u) ∈ W_k :=
      hr₂_Wk ⟨r₂.surface.sites.planeInclusion z_u, r₂.surface.sites.plane_mem_surface hz_pd, rfl⟩
    refine ⟨⟨_, hpt_Wk, rfl⟩, fun hbad => ?_⟩
    rcases hbad with hZc | hNT
    · have hint : r₂.surface.parametrization (r₂.surface.sites.planeInclusion z_u) ∈ (dec.h₁ i₁).interiorSupport := by
        refine ⟨(dec.eq₂ i₁ ▸ Tower.stage _) (r₂.body ⟨_, r₂.surface.sites.plane_mem_surface hz_pd, rfl⟩), fun hb => ?_⟩
        rw [dec.eq₂ i₁, Tower.attachingBoundary] at hb
        rcases hb with ⟨w, hw, hEq⟩; rcases attachingCircle_iff.mp hw with ⟨hw1, hw2⟩
        have hpl : r₂.surface.parametrization (r₂.surface.sites.planeInclusion w.1) =
            r₂.surface.parametrization (r₂.surface.sites.planeInclusion z_u) := by
          have h0 : r₂.surface.chart (r₂.surface.sites.planeInclusion w.1, w.2) = _ := hEq; rwa [hw2] at h0
        have heq_p := r₂.surface.embeddingOn_parametrization.injOn
          (r₂.surface.sites.plane_mem_surface (hr2_band_sub_chart w.1 (by linarith only [hw1, hεfar_pos]) hw1.le).1)
          (r₂.surface.sites.plane_mem_surface hz_pd) hpl
        have heq_z := r₂.surface.sites.diffeoOn_planeInclusion.injOn
          (r₂.surface.sites.puncturedDisk_subset_chart (hr2_band_sub_chart w.1 (by linarith only [hw1, hεfar_pos]) hw1.le).1)
          (r₂.surface.sites.puncturedDisk_subset_chart hz_pd) heq_p
        rw [← heq_z, hw1] at hz_lt1; exact lt_irrefl _ hz_lt1
      rcases hZc with (⟨x, hx, hEq⟩ | hCL) | ⟨x, hx, hEq⟩
      · have hzx := hΦ_inj (hh1d_Wk hx) hpt_Wk hEq
        exact Set.disjoint_left.mp (ha₁.sibling_interior_disjoint hi₁_ne.symm) hint (hzx ▸ hx)
      · exact Set.disjoint_left.mp (hCol k dec i₁) (hKcolL_eq ▸ hCL) ⟨_, hint.1, rfl⟩
      · have hzx := hΦ_inj (hr₁_Wk hx) hpt_Wk hEq
        exact Set.disjoint_left.mp (ha₁.interior_disjoint i₁) hint (hzx ▸ r₁.body hx)
    · have hch := (hr2_band_sub_chart z_u hz_gt_far hz_lt1.le).2.2
      rw [hch, HandleSites.outletChart_base] at hNT
      have hwn : ‖((i₁.1.2.signedDistance (1 - ‖z_u‖) : ℝ) : ℂ)‖ ≤ ρ_nTor := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have : |i₁.1.2.signedDistance (1 - ‖z_u‖)| = 1 - ‖z_u‖ := by
          cases i₁.1.2
          · dsimp only [TorusFactor.signedDistance, id_eq]; exact abs_of_nonneg (by linarith only [hz_lt1])
          · dsimp only [TorusFactor.signedDistance]; rw [abs_neg]; exact abs_of_nonneg (by linarith only [hz_lt1])
        rw [this, hz_norm]; dsimp only [ρ_tor]
        have hmul : (ρ_base / 8) * (1 + Λ_c * (1 - ‖u‖)) ≤ (ρ_base / 8) * 2 :=
          mul_le_mul_of_nonneg_left hamp_le2 (by linarith only [hρ0])
        linarith only [hmul, hρ_nTor, hρnTor_pos]
      exact (hρnTor_sub ⟨(r₁.surface.sites.generatingCircle i₁.1.1.1 i₁.1.2 (radialDirection z_u), _),
        ⟨⟨i₁.1.2.coordinateCircle (radialDirection z_u),
          axes_subset_puncturedTorus (coordinateCircle_axes _ _), rfl⟩, mem_closedBall_zero_iff.mpr hwn⟩, rfl⟩).2 hNT
  have hOff_core : ∀ (u_p v_p : Euc2), 1 - δ_B' < ‖u_p‖ → ‖u_p‖ < 1 → ‖v_p‖ ≤ 1 → v_p ≠ 0 →
      S_B.baseMap (euc2ProdToEuc4 (u_p, v_p)) ∉ T6.Φ '' r₂.surface.image := by
    rintro u_p v_p hup_lo hup_hi hvp_le hvp_ne ⟨_, ⟨s, hs, rfl⟩, hEq_s⟩
    let p_in : StandardHandle := (⟨u_p, mem_closedBall_zero_iff.mpr hup_hi.le⟩, ⟨v_p, mem_closedBall_zero_iff.mpr hvp_le⟩)
    have hδB'_ηB : δ_B' ≤ η_colB := by linarith
    have hδB'_δc : δ_B' ≤ δ_c := by linarith
    have hraw := hSB_col_raw p_in (by dsimp [p_in]; linarith)
    change S_B.baseMap (euc2ProdToEuc4 (u_p, v_p)) = _ at hraw
    rw [hraw] at hEq_s
    set z_tw := TW_n (handleToEuc4 p_in)
    set w_pol := p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_s z_tw
    have hztw_n : ‖(euc4ToEuc2Prod z_tw).1‖ = ‖u_p‖ := by
      dsimp only [z_tw, TW_n, p_in, handleToEuc4]; rw [hTWn_norm, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hztw_v : (euc4ToEuc2Prod z_tw).2 = v_p := by
      dsimp only [z_tw, TW_n, p_in, handleToEuc4]; rw [hTWn_snd, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hw2_ne : w_pol.2 ≠ 0 := by
      by_cases hv1 : v_p 1 = 0
      · have hv0 : v_p 0 ≠ 0 := fun h0 => hvp_ne (by ext i; fin_cases i <;> assumption)
        intro h0
        have hre : w_pol.2.re = 0 := congrArg Complex.re h0
        have hre_eq : w_pol.2.re = (ρ_tor / 8) * v_p 0 := by
          dsimp only [w_pol]
          rw [p1bStep3A_extPolarCollarMap_eq_outer hηc0 hδc0 le_rfl hδc8 (by rw [hztw_n]; linarith), hztw_v]
        rw [hre_eq] at hre; exact mul_ne_zero (by positivity) hv0 hre
      · intro h0
        have him : w_pol.2.im = 0 := congrArg Complex.im h0
        have hiff := p1bStep3A_extPolarCollarMap_im_eq_zero_iff hηc0 hδc0 hρtor_pos hΛc0 hΛc2 hsgn_s
          (z := z_tw) (by rw [hztw_n]; linarith only [hup_hi])
          (by rw [hztw_v]; exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_p 1).trans hvp_le).trans (by norm_num))
        exact hv1 (hztw_v ▸ hiff.mp him)
    have hprop := uniDual_extPolarCollarMap_outlet_props hηc0 hηc_half hδc0 le_rfl hρtor_pos hρtor_le
      hΛc0 hΛc2 hsgn_s i₁.1.2 (by rw [hztw_n]; dsimp [δ_c] at hδB'_δc; linarith)
      (by rw [hztw_n]; exact hup_hi.le) (by rw [hztw_v]; exact hvp_le)
    have hw1_pd : w_pol.1 ∈ r₂.surface.sites.puncturedDisk :=
      (hr2_band_sub_chart w_pol.1 (by dsimp [ρ_tor] at *; linarith [hprop.2.2.2.2.2.1, hηc_far, hρ_far]) hprop.2.2.2.2.1).1
    have hw2_lt : ‖w_pol.2‖ < ρ_tube2 := by
      dsimp [ρ_tor] at *; linarith [hprop.2.2.2.2.2.2.1, hρ_t2, hρ0]
    have hs1 := htube2_sub (show (_, _) ∈ U_surf2 ×ˢ ball 0 ρ_tube2 from
      ⟨hsurf2_sub (r₂.surface.sites.plane_mem_surface hw1_pd), mem_ball_zero_iff.mpr hw2_lt⟩)
    have hs2 := htube2_sub (show (s, 0) ∈ U_surf2 ×ˢ ball 0 ρ_tube2 from
      ⟨hsurf2_sub hs, mem_ball_self hρt2_pos⟩)
    have h1 := hΦ_inj hs1.2 hs2.2 hEq_s.symm
    have h2 := e_r2.injOn hs1.1 hs2.1 (by rw [congrFun he_eq2, congrFun he_eq2]; exact h1)
    exact hw2_ne (congrArg Prod.snd h2)
  exact uniDrv_step0_finish_dualSphere C1 S0 k i₁ W_k hWk_sub hΦWk_o hWk_obs
    Z_core Z_nTor R2_in V_amb Z_ALL_BASE U_14 hZcore_cl hZnTor_cl hVamb_o hZallbase_cl
    sdiff_subset
    (Set.disjoint_left.mpr fun _ hyV hNT => hyV.2 (Or.inr hNT))
    (Set.disjoint_left.mpr fun _ hyV hR2 => hyV.2 (Or.inl (Or.inr hR2)))
    subset_union_left
    (fun l hkl => (hFor_sub_Kfor l hkl).trans subset_union_right)
    hFor_sub_nTor hCap7_sub_nTor hH2_sub_nTor
    hU14_obs (fun _ hx => hx.1) hWk_sub_U14 hBase_cover S₁' j' S_B hr2_partition
    hε0 hΛc0 hδB0 hδB8 hδB'0 hδB'4 hεΛ hlam0 hlam1 Δ0 D_ext
    (fun p₁ p₂ h => hDext_injOn (mem_univ _) (mem_univ _) h)
    hDext_sub hDext_formula hDext_hits
    hΔ_open hΔ_rng_U14 hΔ_disj_Zall hbext_disj_Zall hΔ_sign hΔ_fin hΔ_nt hΔ_bal
    hSB_collar_r2 huInv_open hCore_in_F hOff_core

/-- **UNCONDITIONAL CLOSURE OF BKKPR PROPOSITION 18.1 STEP 0 (`P1BStep3Prop181_Step0_PrecontractDuals`)**:
Zero `sorry`, zero `admit`, standard Lean axioms `[propext, Classical.choice, Quot.sound]` only! -/
theorem p1bStep3_uniDrv_prop181_step0_uncond :
    P1BStep3Prop181_Step0_PrecontractDuals := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 hCol S0
  choose S_raw hFor hCap7 hH2 hMix hMinus using fun k i₁ =>
    p1bStep3_uniDrv_build_stage2_dualSphere C1 hCol S0 k i₁
  exact routeB_prop181_step0_of_Sraw C1 hCol S0 S_raw hFor hCap7 hH2 hMix hMinus

end Prop181Step0Close

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_build_stage2_dualSphere
#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_prop181_step0_uncond
