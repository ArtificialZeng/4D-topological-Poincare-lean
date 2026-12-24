import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_04C2a_Step0Triple4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Prop. 18.1 Step 0 Closer
(`OAI_SwarmP1BDirect_Step3A_RouteB_04C2_CloseProp181Step04D`)

Closes **`Poincare4DModern.Core.P1BStep3Prop181_Step0_PrecontractDuals`** unconditionally
(standard 3 axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`) using:
- `routeB_step0_mk_triple` (`RouteB_04C2a`),
- `p1bStep3A_exterior_TMinus_coreAvoid` (`RouteB_03B`, `a = 3`),
- `routeB_step0_package_dualSphere` (`RouteB_04C1`),
- `routeB_prop181_step0_of_Sraw` (`RouteB_04A`).
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section Step0Closer

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

private lemma rb04c2_ga_out_pt
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5} {S0 : P1BStep3Stage0Data C1}
    {k : OG.κ} {i₁ : (S0.dec k).r₁.Outlet}
    {sc : RB04C2Sc} {tb : RB04C2Tubes S0 k i₁} {cp : RB04C2Sets (M := M) S0 k i₁}
    (hsc : RB04C2ScProp sc tb.ρ_tube1 tb.ρ_tube1' tb.ρ_tube2 tb.ρ_side)
    (hgm : RB04C2GeomProp S0 k i₁ sc tb cp)
    (p : StandardHandle) (hp : 1 - sc.η_c / 8 ≤ ‖(p.1 : Euc2)‖) :
    let i₁d := fplus_dualStage1Outlet (S0.dec k) i₁
    let w_pol := p1bStep3A_extPolarCollarMap sc.η_c sc.δ_c sc.ρ_tor sc.Λ_c sc.sgn_A (cp.TW_c (handleToEuc4 p))
    let out := i₁d.1.2.outletCoordinates w_pol
    out.1 ∈ puncturedTorus ∧ ‖out.2‖ ≤ sc.η_c / 8 + 4 * sc.ρ_tor ∧
    (i₁d.1.2 = .first → 0 < out.2.re) ∧ (i₁d.1.2 = .second → out.2.re < 0) ∧
    (‖(p.1 : Euc2)‖ < 1 → sc.ρ_tor < ‖out.2‖) ∧
    ((S0.dec k).r₂ i₁d).surface.attachingBoundary.chart w_pol =
      (S0.dec k).r₁.surface.chart ((S0.dec k).r₁.surface.sites.torusInclusion i₁.1.1.1 out.1, out.2) ∧
    ((S0.dec k).r₂ i₁d).surface.attachingBoundary.chart w_pol ∈
      (C1.T6 k).W ∩ (C1.T6 k).Φ ⁻¹' (rb04c2_KcolL C1 k)ᶜ := by
  have hp_lo : 1 - sc.η_c / 8 ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ := by
    simpa only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp
  have hp1 : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ ≤ 1 := by
    simpa only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2
  have hpv : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by
    simpa only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2
  have hpr := uniDual_extPolarCollarMap_outlet_props hsc.hηc0 (by linarith only [hsc.hηc_q])
    hsc.hδc0 hsc.hδc_η hsc.hρtor0 hsc.hρtor_pi hsc.hΛc0 hsc.hΛc2 hsc.hsgnA
    (fplus_dualStage1Outlet (S0.dec k) i₁).1.2 (z := cp.TW_c (handleToEuc4 p))
    (by rwa [hgm.hTW_norm]) (by rwa [hgm.hTW_norm]) (by rwa [hgm.hTW_snd])
  dsimp only at hpr
  let w_pol := p1bStep3A_extPolarCollarMap sc.η_c sc.δ_c sc.ρ_tor sc.Λ_c sc.sgn_A (cp.TW_c (handleToEuc4 p))
  have hge := hgm.hδgA_eq w_pol.1 w_pol.2
    (by linarith only [hpr.2.2.2.2.2.1, hsc.hηc_dgA, hsc.hρtor_ηc, hsc.hηc0, hsc.hρtor0])
    hpr.2.2.2.2.1
    (by linarith only [hpr.2.2.2.2.2.2.1, hsc.hηc_dgA, hsc.hρtor_ηc, hsc.hηc0, hsc.hρtor0])
  rw [rb04c2_outletChart_one_eq] at hge
  refine ⟨hgm.hδpt _ _ _ (by linarith only [hpr.2.2.2.1, hsc.hρtor_pt, hsc.hρtor0]), hpr.2.2.1,
    hpr.1, hpr.2.1,
    fun hlt => hpr.2.2.2.2.2.2.2 (by rw [hgm.hTW_norm]; simpa only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hlt),
    hge, hgm.hδcolA_sub w_pol (rb04c2_mem_thickening_attachingCircle
      (by linarith only [hpr.2.2.2.2.2.1, hsc.hηc_q, hsc.hρtor_ηc, hsc.hηc0, hsc.hρtor0])
      hpr.2.2.2.2.1
      (by linarith only [hpr.2.2.2.2.2.1, hsc.hηc_colA, hsc.hρtor_ηc, hsc.hηc0, hsc.hρtor0])
      (by linarith only [hpr.2.2.2.2.2.2.1, hsc.hηc_colA, hsc.hρtor_ηc, hsc.hηc0, hsc.hρtor0]))⟩

private lemma rb04c2_sb_out_pt
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5} {S0 : P1BStep3Stage0Data C1}
    {k : OG.κ} {i₁ : (S0.dec k).r₁.Outlet}
    {sc : RB04C2Sc} {tb : RB04C2Tubes S0 k i₁} {cp : RB04C2Sets (M := M) S0 k i₁}
    (hsc : RB04C2ScProp sc tb.ρ_tube1 tb.ρ_tube1' tb.ρ_tube2 tb.ρ_side)
    (hgm : RB04C2GeomProp S0 k i₁ sc tb cp)
    (p : StandardHandle) (hp : 1 - sc.η_c / 8 ≤ ‖(p.1 : Euc2)‖) :
    let w_pol := p1bStep3A_extPolarCollarMap sc.η_c sc.δ_c sc.ρ_tor sc.Λ_c sc.sgn_B (cp.TW_c (handleToEuc4 p))
    let out := i₁.1.2.outletCoordinates w_pol
    out.1 ∈ puncturedTorus ∧ ‖out.2‖ ≤ sc.η_c / 8 + 4 * sc.ρ_tor ∧
    (i₁.1.2 = .first → 0 < out.2.re) ∧ (i₁.1.2 = .second → out.2.re < 0) ∧
    (‖(p.1 : Euc2)‖ < 1 → sc.ρ_tor < ‖out.2‖) ∧
    ((S0.dec k).r₂ i₁).surface.attachingBoundary.chart w_pol =
      (S0.dec k).r₁.surface.chart ((S0.dec k).r₁.surface.sites.torusInclusion i₁.1.1.1 out.1, out.2) := by
  have hp_lo : 1 - sc.η_c / 8 ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ := by
    simpa only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp
  have hp1 : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ ≤ 1 := by
    simpa only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2
  have hpv : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by
    simpa only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2
  have hpr := uniDual_extPolarCollarMap_outlet_props hsc.hηc0 (by linarith only [hsc.hηc_q])
    hsc.hδc0 hsc.hδc_η hsc.hρtor0 hsc.hρtor_pi hsc.hΛc0 hsc.hΛc2 hsc.hsgnB
    i₁.1.2 (z := cp.TW_c (handleToEuc4 p))
    (by rwa [hgm.hTW_norm]) (by rwa [hgm.hTW_norm]) (by rwa [hgm.hTW_snd])
  dsimp only at hpr
  let w_pol := p1bStep3A_extPolarCollarMap sc.η_c sc.δ_c sc.ρ_tor sc.Λ_c sc.sgn_B (cp.TW_c (handleToEuc4 p))
  have hge := hgm.hδgB_eq w_pol.1 w_pol.2
    (by linarith only [hpr.2.2.2.2.2.1, hsc.hηc_dgB, hsc.hρtor_ηc, hsc.hηc0, hsc.hρtor0])
    hpr.2.2.2.2.1
    (by linarith only [hpr.2.2.2.2.2.2.1, hsc.hηc_dgB, hsc.hρtor_ηc, hsc.hηc0, hsc.hρtor0])
  rw [rb04c2_outletChart_one_eq] at hge
  exact ⟨hgm.hδpt _ _ _ (by linarith only [hpr.2.2.2.1, hsc.hρtor_pt, hsc.hρtor0]), hpr.2.2.1,
    hpr.1, hpr.2.1,
    fun hlt => hpr.2.2.2.2.2.2.2 (by rw [hgm.hTW_norm]; simpa only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hlt),
    hge⟩

private lemma rb04c2_ga_disj_sb
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5} {S0 : P1BStep3Stage0Data C1}
    {k : OG.κ} {i₁ : (S0.dec k).r₁.Outlet}
    {sc : RB04C2Sc} {tb : RB04C2Tubes S0 k i₁} {cp : RB04C2Sets (M := M) S0 k i₁}
    {st : RB04C2Stages OG.obstacleWExt}
    (hsc : RB04C2ScProp sc tb.ρ_tube1 tb.ρ_tube1' tb.ρ_tube2 tb.ρ_side)
    (hgm : RB04C2GeomProp S0 k i₁ sc tb cp)
    (hst : RB04C2StageProp S0 k i₁ sc tb cp st) :
    Disjoint st.G_A.bodyCarrier st.S_B.toThickened.thickening := by
  let i₁d := fplus_dualStage1Outlet (S0.dec k) i₁
  have hne : i₁d ≠ i₁ := fplus_dualStage1Outlet_ne (S0.dec k) i₁
  rw [Set.disjoint_left]; intro y hyG hyB
  rcases hst.hGA_twoZone y hyG with ⟨xA, hxA, rfl⟩ | ⟨pA, hpA, rfl⟩
  · have hA := hgm.hKbd_in hxA
    rcases hst.hSB_twoZone _ hyB with ⟨xB, hxB, hEq⟩ | ⟨pB, hpB, hEq⟩
    · have hxB_u := (hgm.hKs2_tube_sub hxB).2
      exact Set.disjoint_left.mp (hgm.hUc0_pw hne) hA.1
        ((C1.T6 k).injective (hgm.hUc0_W i₁ hxB_u) hA.2.1 hEq ▸ hxB_u)
    · have ho := rb04c2_sb_out_pt hsc hgm pB hpB; dsimp only at ho
      let wB := p1bStep3A_extPolarCollarMap sc.η_c sc.δ_c sc.ρ_tor sc.Λ_c sc.sgn_B (cp.TW_c (handleToEuc4 pB))
      let outB := i₁.1.2.outletCoordinates wB
      have hsrc := hgm.htube1_sub (show ((S0.dec k).r₁.surface.sites.torusInclusion i₁.1.1.1 outB.1, outB.2) ∈
          tb.U_surf1 ×ˢ ball (0 : ℂ) tb.ρ_tube1 from
        ⟨hgm.hsurf1_sub ((S0.dec k).r₁.surface.sites.torus_mem_surface i₁.1.1.2 outB.1 ho.1),
          mem_ball_zero_iff.mpr (by linarith only [ho.2.1, hsc.hηc_t1, hsc.hρtor_ηc, hsc.hηc0, hsc.hρtor0])⟩)
      have hwB : ((S0.dec k).r₂ i₁).surface.attachingBoundary.chart wB ∈ (C1.T6 k).W := by
        rw [ho.2.2.2.2.2]; exact hsrc.2
      have hxx := (C1.T6 k).injective hA.2.1 hwB hEq
      rw [ho.2.2.2.2.2] at hxx
      exact hgm.hUc0_side i₁d i₁ hne outB.1 outB.2 ho.1
        (by linarith only [ho.2.1, hsc.hηc_side, hsc.hρtor_ηc, hsc.hηc0, hsc.hρtor0])
        ho.2.2.1 ho.2.2.2.1 (hxx ▸ hA.1)
  · have hoA := rb04c2_ga_out_pt hsc hgm pA hpA; dsimp only at hoA
    let wA := p1bStep3A_extPolarCollarMap sc.η_c sc.δ_c sc.ρ_tor sc.Λ_c sc.sgn_A (cp.TW_c (handleToEuc4 pA))
    let outA := i₁d.1.2.outletCoordinates wA
    have hsrcA := hgm.htube1_sub (show ((S0.dec k).r₁.surface.sites.torusInclusion i₁.1.1.1 outA.1, outA.2) ∈
        tb.U_surf1 ×ˢ ball (0 : ℂ) tb.ρ_tube1 from
      ⟨hgm.hsurf1_sub ((S0.dec k).r₁.surface.sites.torus_mem_surface i₁.1.1.2 outA.1 hoA.1),
        mem_ball_zero_iff.mpr (by linarith only [hoA.2.1, hsc.hηc_t1, hsc.hρtor_ηc, hsc.hηc0, hsc.hρtor0])⟩)
    have hwA : ((S0.dec k).r₂ i₁d).surface.attachingBoundary.chart wA ∈ (C1.T6 k).W := by
      rw [hoA.2.2.2.2.2.1]; exact hsrcA.2
    rcases hst.hSB_twoZone _ hyB with ⟨xB, hxB, hEq⟩ | ⟨pB, hpB, hEq⟩
    · have hxB_u := (hgm.hKs2_tube_sub hxB).2
      have hxx := (C1.T6 k).injective (hgm.hUc0_W i₁ hxB_u) hwA hEq
      rw [hoA.2.2.2.2.2.1] at hxx
      exact hgm.hUc0_side i₁ i₁d hne.symm outA.1 outA.2 hoA.1
        (by linarith only [hoA.2.1, hsc.hηc_side, hsc.hρtor_ηc, hsc.hηc0, hsc.hρtor0])
        hoA.2.2.1 hoA.2.2.2.1 (hxx ▸ hxB_u)
    · have hoB := rb04c2_sb_out_pt hsc hgm pB hpB; dsimp only at hoB
      let wB := p1bStep3A_extPolarCollarMap sc.η_c sc.δ_c sc.ρ_tor sc.Λ_c sc.sgn_B (cp.TW_c (handleToEuc4 pB))
      let outB := i₁.1.2.outletCoordinates wB
      have hsrcB := hgm.htube1_sub (show ((S0.dec k).r₁.surface.sites.torusInclusion i₁.1.1.1 outB.1, outB.2) ∈
          tb.U_surf1 ×ˢ ball (0 : ℂ) tb.ρ_tube1 from
        ⟨hgm.hsurf1_sub ((S0.dec k).r₁.surface.sites.torus_mem_surface i₁.1.1.2 outB.1 hoB.1),
          mem_ball_zero_iff.mpr (by linarith only [hoB.2.1, hsc.hηc_t1, hsc.hρtor_ηc, hsc.hηc0, hsc.hρtor0])⟩)
      have hwB : ((S0.dec k).r₂ i₁).surface.attachingBoundary.chart wB ∈ (C1.T6 k).W := by
        rw [hoB.2.2.2.2.2]; exact hsrcB.2
      have hxx := (C1.T6 k).injective hwA hwB hEq
      rw [hoA.2.2.2.2.2.1, hoB.2.2.2.2.2] at hxx
      have hw_eq : outA.2 = outB.2 :=
        (Prod.mk.inj (tb.e_r1.injOn hsrcA.1 hsrcB.1 (by rw [hgm.he_eq1]; exact hxx))).2
      cases h : i₁.1.2
      · have h1 := hoB.2.2.1 h
        have h2 := hoA.2.2.2.1 (by simp [fplus_dualStage1Outlet, p1bStep3_swapFactor, h])
        rw [← hw_eq] at h1; linarith only [h1, h2]
      · have h1 := hoB.2.2.2.1 h
        have h2 := hoA.2.2.1 (by simp [fplus_dualStage1Outlet, p1bStep3_swapFactor, h])
        rw [← hw_eq] at h1; linarith only [h1, h2]

section Step0ExtIrred
attribute [local irreducible] smoothModelGropeLevel
  SmoothModelGrope4D.subGropeRot SmoothModelGrope4D.shrinkOuterCollar

private lemma rb04c2_zcore_rot_disj
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5} {S0 : P1BStep3Stage0Data C1}
    {k : OG.κ} {i₁ : (S0.dec k).r₁.Outlet}
    {sc : RB04C2Sc} {tb : RB04C2Tubes S0 k i₁} {cp : RB04C2Sets (M := M) S0 k i₁}
    {st : RB04C2Stages OG.obstacleWExt}
    (hsc : RB04C2ScProp sc tb.ρ_tube1 tb.ρ_tube1' tb.ρ_tube2 tb.ρ_side)
    (hgm : RB04C2GeomProp S0 k i₁ sc tb cp)
    (hst : RB04C2StageProp S0 k i₁ sc tb cp st)
    {ρ_ext : ℝ} (hρext0 : 0 < ρ_ext)
    {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32)
    {β : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ gropeShiftBound 4) (hρs : ρ_ext ≤ |Real.sin β| / 8)
    (hρ32 : ρ_ext ≤ 1 / 32) :
    Disjoint ((st.G_A.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρext0 hρ32).1.carrier
      (rb04c2_Zcore S0 k i₁) := by
  let T6 := C1.T6 k; let dec := S0.dec k; let r₁ := dec.r₁
  let i₁d := fplus_dualStage1Outlet dec i₁
  have hr₁_W : r₁.surface.image ⊆ T6.W :=
    (subset_union_left.trans (Tower.stage dec.h₁)).trans (dec.eq₁ ▸ (subset_union_left.trans T6.base_sub))
  obtain ⟨hRot_h1d, hRot_sub⟩ := hst.hGA_rot hc0 hc hβ0 hβ hρext0 hρs hρ32
  have hShr := hst.hGA_shrink hc0 hc
  rw [rb04c2_Zcore, Set.disjoint_left]; intro y hyR hyZ
  rcases hyZ with hCL | ⟨x, hx1 | hx1d, rfl⟩
  · rcases hRot_sub hyR with hyB | hyC
    · rcases hst.hGA_twoZone y (hShr hyB) with ⟨xK, hxK, rfl⟩ | ⟨p, hp, rfl⟩
      · exact (hgm.hKbd_in hxK).2.2 (Or.inl (Or.inl hCL))
      · exact (rb04c2_ga_out_pt hsc hgm p hp).2.2.2.2.2.2.2 hCL
    · rcases hst.hGA_caps hyC with ⟨xK, hxK, rfl⟩ | hyE
      · exact (hgm.hKbd_in hxK).2.2 (Or.inl (Or.inl hCL))
      · exact (hgm.hEcaps_Vext hyE).2 (Or.inl (Or.inl (Or.inr hCL)))
  · rcases hRot_sub hyR with hyB | hyC
    · rcases hst.hGA_twoZone _ (hShr hyB) with ⟨xK, hxK, hEq⟩ | ⟨p, hp, hEq⟩
      · exact Set.disjoint_left.mp (hgm.hUc0_disj_r1 i₁d) (hgm.hKbd_in hxK).1
          (T6.injective (hgm.hKbd_in hxK).2.1 (hr₁_W hx1) hEq ▸ Or.inl hx1)
      · have ho := rb04c2_ga_out_pt hsc hgm p hp; dsimp only at ho
        rcases hx1 with ⟨s, hs, rfl⟩
        let wA := p1bStep3A_extPolarCollarMap sc.η_c sc.δ_c sc.ρ_tor sc.Λ_c sc.sgn_A (cp.TW_c (handleToEuc4 p))
        let outA := i₁d.1.2.outletCoordinates wA
        have hsrc1 := hgm.htube1_sub (show (r₁.surface.sites.torusInclusion i₁.1.1.1 outA.1, outA.2) ∈
            tb.U_surf1 ×ˢ ball (0 : ℂ) tb.ρ_tube1 from
          ⟨hgm.hsurf1_sub (r₁.surface.sites.torus_mem_surface i₁.1.1.2 outA.1 ho.1),
            mem_ball_zero_iff.mpr (by linarith only [ho.2.1, hsc.hηc_t1, hsc.hρtor_ηc, hsc.hηc0, hsc.hρtor0])⟩)
        have hsrc2 := hgm.htube1_sub (show (s, (0 : ℂ)) ∈ tb.U_surf1 ×ˢ ball (0 : ℂ) tb.ρ_tube1 from
          ⟨hgm.hsurf1_sub hs, mem_ball_zero_iff.mpr (by rw [norm_zero]; exact hgm.hρt1_pos)⟩)
        have hwA : (dec.r₂ i₁d).surface.attachingBoundary.chart wA ∈ T6.W := by
          rw [ho.2.2.2.2.2.1]; exact hsrc1.2
        have hxx := T6.injective hwA (hr₁_W ⟨s, hs, rfl⟩) hEq.symm
        rw [ho.2.2.2.2.2.1] at hxx
        have hw0 : outA.2 = 0 :=
          (Prod.mk.inj (tb.e_r1.injOn hsrc1.1 hsrc2.1 (by rw [hgm.he_eq1]; exact hxx))).2
        cases h : i₁d.1.2
        · have := ho.2.2.1 h; rw [hw0] at this; simp at this
        · have := ho.2.2.2.1 h; rw [hw0] at this; simp at this
    · rcases hst.hGA_caps hyC with ⟨xK, hxK, hEq⟩ | hyE
      · exact Set.disjoint_left.mp (hgm.hUc0_disj_r1 i₁d) (hgm.hKbd_in hxK).1
          (T6.injective (hgm.hKbd_in hxK).2.1 (hr₁_W hx1) hEq ▸ Or.inl hx1)
      · exact (hgm.hEcaps_Vext hyE).2 (Or.inr ⟨x, Or.inl hx1, rfl⟩)
  · exact Set.disjoint_left.mp hRot_h1d hyR ⟨x, hx1d, rfl⟩

private def rb04c2_Kr2in {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (S0 : P1BStep3Stage0Data C1) (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) (sc : RB04C2Sc) :
    Set ((S0.dec k).r₂ i₁).surface.sites.ambientSurface :=
  let δ_band := sc.ρ_tor * (1 + sc.Λ_c * (sc.δ_B / 4))
  ((S0.dec k).r₂ i₁).surface.sites.planeInclusion ''
      (((S0.dec k).r₂ i₁).surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - δ_band)) ∪
    ⋃ p ∈ ((S0.dec k).r₂ i₁).surface.sites.sites, ((S0.dec k).r₂ i₁).surface.sites.torusInclusion p '' puncturedTorus

private def rb04c2_R2in {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (S0 : P1BStep3Stage0Data C1) (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) (sc : RB04C2Sc) : Set M :=
  (C1.T6 k).Φ '' (((S0.dec k).r₂ i₁).surface.parametrization '' rb04c2_Kr2in S0 k i₁ sc)

private def rb04c2_Vamb {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (S0 : P1BStep3Stage0Data C1) (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet)
    (sc : RB04C2Sc) (cp : @RB04C2Sets ε M _ _ _ _ r δ_geom K ι P OG D H5 M C1 S0 k i₁) : Set M :=
  ((C1.T6 k).Φ '' (C1.T6 k).W) \ ((C1.T6 k).Φ '' cp.K_bd ∪ cp.K_ext ∪ (rb04c2_Aavoid S0 k i₁ ∪ rb04c2_R2in S0 k i₁ sc))

set_option genInjectivity false in
private structure RB04C2ExtData (K_obs : Set M) where
  α_ext : ℝ
  ρ_ext : ℝ
  ε_ext : ℝ
  δ_B' : ℝ
  b_ext : FramedDiskBoundary M K_obs
  T_ext : SmoothModelGrope4D b_ext 4
  D_ext : SmoothCap4D b_ext

private structure RB04C2ExtProp {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (S0 : P1BStep3Stage0Data C1) (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet)
    (sc : RB04C2Sc) (cp : RB04C2Sets (M := M) S0 k i₁)
    (st : RB04C2Stages OG.obstacleWExt) (ed : RB04C2ExtData (M := M) OG.obstacleWExt) : Prop where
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

set_option maxHeartbeats 600000 in
private lemma rb04c2_mk_ext
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5} {S0 : P1BStep3Stage0Data C1}
    {k : OG.κ} {i₁ : (S0.dec k).r₁.Outlet}
    {sc : RB04C2Sc} {tb : RB04C2Tubes S0 k i₁} {cp : RB04C2Sets (M := M) S0 k i₁}
    {st : RB04C2Stages OG.obstacleWExt}
    (hsc : RB04C2ScProp sc tb.ρ_tube1 tb.ρ_tube1' tb.ρ_tube2 tb.ρ_side)
    (hgm : RB04C2GeomProp S0 k i₁ sc tb cp)
    (hst : RB04C2StageProp S0 k i₁ sc tb cp st) :
    ∃ ed : RB04C2ExtData (M := M) OG.obstacleWExt, RB04C2ExtProp S0 k i₁ sc cp st ed := by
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
      (rb04c2_Vamb S0 k i₁ sc cp) hVamb_o hVamb_tor (hgm.hW_obs.mono_left sdiff_subset)
      (Set.disjoint_left.mpr fun _ hV hO => hV.2 (Or.inl (hst.hGA_openCaps hO)))
      (rb04c2_Aavoid S0 k i₁ ∪ rb04c2_R2in S0 k i₁ sc) (hgm.hA_cl.union hR2in_cl) hAext_disj_tor
      (rb04c2_Zcore S0 k i₁) hgm.hZcore_cl hZcore_disj_proj
      (fun {_} hc0 hc {_} hβ0 hβ hρs => rb04c2_zcore_rot_disj hsc hgm hst hρext0 hc0 hc hβ0 hβ hρs _)
  have hs0 := hDext_slice 0 (by norm_num); dsimp only at hs0
  have hv0_eq : ∀ hle, (⟨WithLp.toLp 2 ![(0 : ℝ), 0], hle⟩ : ClosedD2) =
      ⟨0, mem_closedBall_self zero_le_one⟩ := fun _ => Subtype.ext (by ext i; fin_cases i <;> simp)
  refine ⟨⟨α_ext, ρ_ext, ε_ext, δ_B', b_ext, T_ext, D_ext⟩,
    ⟨hε0, hδB'0, hδB'_le, hεΛ_le, hText_body_sub, hText_caps_sub, hText_open_sub,
     hText_body_Z, hText_caps_Z, hText_body_SB, hText_inter_D,
     fun _ _ h => hDext_injOn trivial trivial h, hDext_sub, hDext_eq,
     ?_, ?_, hs0.2.2.2.2⟩⟩
  · have h := hs0.2.2.1; rw [hv0_eq] at h; exact h
  · intro x hx
    have h := (hs0.2.2.2.1 x (D_ext.disc.core x) hx (by rw [hv0_eq]; rfl)).1
    exact congrArg Subtype.val h

end Step0ExtIrred

private lemma rb04c2_sb_collar_core
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5} {S0 : P1BStep3Stage0Data C1}
    {k : OG.κ} {i₁ : (S0.dec k).r₁.Outlet}
    {sc : RB04C2Sc} {tb : RB04C2Tubes S0 k i₁} {cp : RB04C2Sets (M := M) S0 k i₁}
    {st : RB04C2Stages OG.obstacleWExt}
    (hsc : RB04C2ScProp sc tb.ρ_tube1 tb.ρ_tube1' tb.ρ_tube2 tb.ρ_side)
    (hgm : RB04C2GeomProp S0 k i₁ sc tb cp)
    (hst : RB04C2StageProp S0 k i₁ sc tb cp st)
    (u : Euc2) (hu_lo : 1 - sc.δ_B / 4 ≤ ‖u‖) (hu_hi : ‖u‖ < 1) :
    let lam := 2 * Real.pi * sc.ρ_tor
    let hu_ne : ‖u‖ ≠ 0 := by linarith only [hu_lo, hsc.hδB8]
    let hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith only [hu_lo, hsc.hδB8]),
        inv_mul_cancel₀ hu_ne]
    let z_u : ℂ := (1 - sc.ρ_tor * (1 + sc.Λ_c * (1 - ‖u‖))) •
      (p1bStep3_pinchBridgeCircle lam (unitCircleEquivBoundaryS1_A9.symm
        ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val
    z_u ∈ ((S0.dec k).r₂ i₁).surface.sites.puncturedDisk ∧
    z_u ∈ ball (0 : ℂ) 1 ∩ ((S0.dec k).r₂ i₁).surface.sites.remainingPlane (closedDisk (3 / 4)) ∧
    st.S_B.baseMap (euc2ProdToEuc4 (u, 0)) =
      (C1.T6 k).Φ (((S0.dec k).r₂ i₁).surface.parametrization (((S0.dec k).r₂ i₁).surface.sites.planeInclusion z_u)) ∧
    st.S_B.baseMap (euc2ProdToEuc4 (u, 0)) ∈
      ((C1.T6 k).Φ '' (C1.T6 k).W) \ (rb04c2_Aavoid S0 k i₁ ∪ rb04c2_Zcore S0 k i₁) := by
  let T6 := C1.T6 k; let dec := S0.dec k; let r₁ := dec.r₁
  let i₁d := fplus_dualStage1Outlet dec i₁; let r₂ := dec.r₂ i₁
  have ha₁ : (Tower.attach r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have hs₁ : (Tower.attach r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hr₁_W : r₁.surface.image ⊆ T6.W := (subset_union_left.trans (Tower.stage dec.h₁)).trans hs₁
  have hh₁_W (o : r₁.Outlet) : (dec.h₁ o).support ⊆ T6.W := (Tower.child_subset dec.h₁ o).trans hs₁
  have hr₂_W : r₂.surface.image ⊆ T6.W :=
    (dec.eq₂ i₁ ▸ (subset_union_left.trans (Tower.stage (dec.h₂ i₁)))).trans (hh₁_W i₁)
  intro lam hu_ne hdir z_u
  have h1le2 : 1 + sc.Λ_c * (1 - ‖u‖) ≤ 2 := by
    nlinarith only [hu_lo, hu_hi, hsc.hδB0, hsc.hδB8, hsc.hΛc0, hsc.hΛc2]
  have hzu_pos : 0 < 1 - sc.ρ_tor * (1 + sc.Λ_c * (1 - ‖u‖)) := by
    nlinarith only [h1le2, hsc.hρtor0, hsc.hρtor_ηc, hsc.hηc_q]
  have hzu_norm : ‖z_u‖ = 1 - sc.ρ_tor * (1 + sc.Λ_c * (1 - ‖u‖)) := by
    dsimp only [z_u]; rw [norm_smul, Real.norm_of_nonneg hzu_pos.le, unitSphere.unit, mul_one]
  have hzu_lt1 : ‖z_u‖ < 1 := by
    have hp : 0 < sc.Λ_c * (1 - ‖u‖) := mul_pos hsc.hΛc0 (by linarith only [hu_hi])
    rw [hzu_norm]; nlinarith only [hsc.hρtor0, hp]
  have hzu_gt : 1 - sc.η_c < ‖z_u‖ := by
    rw [hzu_norm]; nlinarith only [h1le2, hsc.hρtor0, hsc.hρtor_ηc, hsc.hηc0]
  obtain ⟨hrem2, hpd, hrem34⟩ := rb04c2_mem_remainingPlane_closedDisk2_of_outer
    r₂.surface.sites hgm.hηc_sites2 hzu_gt hzu_lt1.le
  let p_u : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_hi.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hSB_eq : st.S_B.baseMap (euc2ProdToEuc4 (u, 0)) =
      T6.Φ (r₂.surface.parametrization (r₂.surface.sites.planeInclusion z_u)) := by
    have h1 : st.S_B.baseMap (euc2ProdToEuc4 (u, 0)) =
        st.S₁'.torusMap st.j' (extBasisModel4D true (collarLinMap sc.Λ_c (euc2ProdToEuc4 (u, 0)))) :=
      hst.hSB_col p_u hu_lo
    obtain ⟨hcl_pos, hcl_lt2⟩ := rb04c2_collarLinMap_norm hsc.hΛc0 hsc.hΛc2 (z := euc2ProdToEuc4 (u, 0))
      (by simp only [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hu_lo, hsc.hδB8])
      (by simp only [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hu_hi.le)
    have hcore := p1bStep3_sub1E_oaiTorusPinched_extBasis_core hsc.hρtor0 hsc.hρtor_pi hsc.hΛc0 hsc.hΛc2
      i₁.1.2 (by linarith only [hu_lo, hsc.hδB8] : 1 / 2 ≤ ‖u‖) hu_hi.le
    dsimp only at hcore
    rw [h1, hst.hS1'_extB true hcl_pos hcl_lt2]
    have htor_eq : st.S₁.torusMap st.j (extBasisModel4D (if i₁.1.2 = .first then !true else true)
        (collarLinMap sc.Λ_c (euc2ProdToEuc4 (u, 0)))) =
        T6.Φ (r₁.surface.chart (r₁.surface.sites.outletChart i₁.1.1.1 i₁.1.2 1 (z_u, 0))) := by
      cases h : i₁.1.2
      · simp only [↓reduceIte, Bool.not_true]
        rw [← p1bStep3_sub1E_torusSwapAB4D_extBasisTrue_core hsc.hΛc0 hsc.hΛc2
            (by linarith only [hu_lo, hsc.hδB8]) hu_hi.le, hst.hS1_tor_j]
        rw [h] at hcore; rw [hcore, rb04c2_outletChart_one_eq]; rfl
      · simp only [reduceCtorEq, ↓reduceIte]
        rw [hst.hS1_tor_j]; rw [h] at hcore; rw [hcore, rb04c2_outletChart_one_eq]; rfl
    rw [htor_eq]
    exact congrArg T6.Φ (hgm.hδgB_eq z_u 0 (by linarith only [hzu_gt, hsc.hηc_dgB]) hzu_lt1.le
      (by rw [norm_zero]; exact hsc.hδgB0)).symm
  have hpt_r2 : r₂.surface.parametrization (r₂.surface.sites.planeInclusion z_u) ∈ r₂.surface.image :=
    ⟨_, r₂.surface.sites.plane_mem_surface hpd, rfl⟩
  have hpt_h1int : r₂.surface.parametrization (r₂.surface.sites.planeInclusion z_u) ∈
      (dec.h₁ i₁).interiorSupport := by
    refine ⟨by rw [dec.eq₂ i₁]; exact Tower.stage _ (Or.inl hpt_r2), fun hb => ?_⟩
    rw [dec.eq₂ i₁] at hb
    rcases hb with ⟨⟨w1, w2⟩, hw_att, hEq⟩
    obtain ⟨hw1_n, hw2_0⟩ := attachingCircle_iff.mp hw_att; subst hw2_0
    have hm1 := (rb04c2_mem_remainingPlane_closedDisk2_of_outer r₂.surface.sites hgm.hηc_sites2
      (by rw [hw1_n]; linarith only [hsc.hηc0]) hw1_n.le).2.1
    have hinj := r₂.surface.embeddingOn_parametrization.injOn
      (r₂.surface.sites.plane_mem_surface hm1) (r₂.surface.sites.plane_mem_surface hpd) hEq
    have hze := r₂.surface.sites.diffeoOn_planeInclusion.injOn
      (r₂.surface.sites.puncturedDisk_subset_chart hm1)
      (r₂.surface.sites.puncturedDisk_subset_chart hpd) hinj
    rw [← hze, hw1_n] at hzu_lt1; exact lt_irrefl 1 hzu_lt1
  refine ⟨hpd, ⟨mem_ball_zero_iff.mpr hzu_lt1, hrem34⟩, hSB_eq, ?_⟩
  rw [hSB_eq]; refine ⟨⟨_, hr₂_W hpt_r2, rfl⟩, ?_⟩
  rintro ((((hC | hH) | hF) | hR) | (hCL | ⟨x, hx1 | hx1d, hEq⟩))
  · exact Set.disjoint_left.mp hgm.hZcap_r2 hC ⟨_, hpt_r2, rfl⟩
  · exact Set.disjoint_left.mp hgm.hKh2_r2plane hH ⟨_, ⟨_, ⟨z_u, hrem2, rfl⟩, rfl⟩, rfl⟩
  · exact Set.disjoint_left.mp hgm.hZfor_base hF
      (Or.inl ⟨_, Or.inl (by rw [dec.eq₁]; exact Tower.child_subset _ i₁ hpt_h1int.1), rfl⟩)
  · rcases hR with ⟨x, hx_o | hx_2, hEq⟩
    · rcases mem_iUnion₂.mp hx_o with ⟨i₁', ⟨hne1, _⟩, hx_in⟩
      exact Set.disjoint_left.mp (ha₁.sibling_interior_disjoint hne1.symm) hpt_h1int
        (T6.injective (hh₁_W i₁' hx_in) (hr₂_W hpt_r2) hEq ▸ hx_in)
    · rcases mem_iUnion.mp hx_2 with ⟨i₂, hx_in⟩
      exact Set.disjoint_left.mp hgm.hKh2_r2plane
        (mem_iUnion.mpr ⟨i₁, mem_iUnion.mpr ⟨i₂, ⟨x, hx_in, hEq⟩⟩⟩)
        ⟨_, ⟨_, ⟨z_u, hrem2, rfl⟩, rfl⟩, rfl⟩
  · exact Set.disjoint_left.mp hgm.hKcolL_h1 hCL ⟨_, hpt_h1int.1, rfl⟩
  · exact Set.disjoint_left.mp (ha₁.interior_disjoint i₁) hpt_h1int
      (T6.injective (hr₁_W hx1) (hr₂_W hpt_r2) hEq ▸ Or.inl hx1)
  · exact Set.disjoint_left.mp (ha₁.sibling_interior_disjoint (fplus_dualStage1Outlet_ne dec i₁).symm)
      hpt_h1int (T6.injective (hh₁_W i₁d hx1d) (hr₂_W hpt_r2) hEq ▸ hx1d)

private lemma rb04c2_sb_base_iff
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5} {S0 : P1BStep3Stage0Data C1}
    {k : OG.κ} {i₁ : (S0.dec k).r₁.Outlet}
    {sc : RB04C2Sc} {tb : RB04C2Tubes S0 k i₁} {cp : RB04C2Sets (M := M) S0 k i₁}
    {st : RB04C2Stages OG.obstacleWExt}
    (hsc : RB04C2ScProp sc tb.ρ_tube1 tb.ρ_tube1' tb.ρ_tube2 tb.ρ_side)
    (hgm : RB04C2GeomProp S0 k i₁ sc tb cp)
    (hst : RB04C2StageProp S0 k i₁ sc tb cp st)
    (u v : Euc2) (hu_lo : 1 - sc.δ_B / 4 ≤ ‖u‖) (hu_hi : ‖u‖ < 1) (hv_le : ‖v‖ ≤ 1)
    (hmem : st.S_B.baseMap (euc2ProdToEuc4 (u, v)) ∈ (C1.T6 k).Φ '' ((S0.dec k).r₂ i₁).surface.image) :
    v = 0 := by
  let T6 := C1.T6 k; let r₂ := (S0.dec k).r₂ i₁
  have hr₂_W : r₂.surface.image ⊆ T6.W :=
    ((S0.dec k).eq₂ i₁ ▸ (subset_union_left.trans (Tower.stage ((S0.dec k).h₂ i₁)))).trans
      ((Tower.child_subset (S0.dec k).h₁ i₁).trans ((S0.dec k).eq₁ ▸ (subset_union_left.trans T6.base_sub)))
  let p_uv : StandardHandle :=
    (⟨u, mem_closedBall_zero_iff.mpr hu_hi.le⟩, ⟨v, mem_closedBall_zero_iff.mpr hv_le⟩)
  have hsb : st.S_B.baseMap (euc2ProdToEuc4 (u, v)) = _ := hst.hSB_base p_uv hu_lo
  rw [hsb] at hmem
  let q := p1bStep3A_extPolarCollarMap sc.η_c sc.δ_c sc.ρ_tor sc.Λ_c sc.sgn_B (cp.TW_c (euc2ProdToEuc4 (u, v)))
  have hpr := uniDual_extPolarCollarMap_outlet_props hsc.hηc0 (by linarith only [hsc.hηc_q])
    hsc.hδc0 hsc.hδc_η hsc.hρtor0 hsc.hρtor_pi hsc.hΛc0 hsc.hΛc2 hsc.hsgnB i₁.1.2
    (z := cp.TW_c (euc2ProdToEuc4 (u, v)))
    (by rw [hgm.hTW_norm, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hu_lo, hsc.hδB_le, hsc.hδc_η, hsc.hηc0])
    (by rw [hgm.hTW_norm, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hu_hi.le)
    (by rw [hgm.hTW_snd, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv_le)
  dsimp only at hpr
  have hq_pd := (rb04c2_mem_remainingPlane_closedDisk2_of_outer r₂.surface.sites hgm.hηc_sites2
    (by linarith only [hpr.2.2.2.2.2.1, hsc.hρtor_ηc, hsc.hηc0, hsc.hρtor0]) hpr.2.2.2.2.1).2.1
  rcases hmem with ⟨_, ⟨s, hs, rfl⟩, hEq⟩
  have hsrc1 := hgm.htube2_sub (show (r₂.surface.sites.planeInclusion q.1, q.2) ∈
      tb.U_surf2 ×ˢ ball (0 : ℂ) tb.ρ_tube2 from
    ⟨hgm.hsurf2_sub (r₂.surface.sites.plane_mem_surface hq_pd),
      mem_ball_zero_iff.mpr (by linarith only [hpr.2.2.2.2.2.2.1, hsc.hρtor_t2, hsc.hρtor0])⟩)
  have hsrc2 := hgm.htube2_sub (show (s, (0 : ℂ)) ∈ tb.U_surf2 ×ˢ ball (0 : ℂ) tb.ρ_tube2 from
    ⟨hgm.hsurf2_sub hs, mem_ball_zero_iff.mpr (by rw [norm_zero]; exact hgm.hρt2_pos)⟩)
  have hq2 : q.2 = 0 := ((Prod.mk.inj (tb.e_r2.injOn hsrc2.1 hsrc1.1
    (by rw [hgm.he_eq2]; exact T6.injective (hr₂_W ⟨s, hs, rfl⟩) hsrc1.2 hEq))).2).symm
  have hre0 : q.2.re = 0 := by rw [hq2]; rfl
  have him0 : q.2.im = 0 := by rw [hq2]; rfl
  rw [rb04c2_extPolarCollarMap_re_eq, hgm.hTW_snd, euc4ToEuc2Prod_euc2ProdToEuc4] at hre0
  have hv0 : v 0 = 0 := (mul_eq_zero.mp hre0).resolve_left (by linarith only [hsc.hρtor0])
  have hv1_bd : |(euc4ToEuc2Prod (cp.TW_c (euc2ProdToEuc4 (u, v)))).2 1| ≤ 3 / 2 := by
    rw [hgm.hTW_snd, euc4ToEuc2Prod_euc2ProdToEuc4]
    exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans (by linarith only [hv_le])
  have hv1 : v 1 = 0 := by
    have h := (p1bStep3A_extPolarCollarMap_im_eq_zero_iff hsc.hηc0 hsc.hδc0 hsc.hρtor0 hsc.hΛc0 hsc.hΛc2 hsc.hsgnB
      (by rw [hgm.hTW_norm, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hu_hi]) hv1_bd).mp him0
    rwa [hgm.hTW_snd, euc4ToEuc2Prod_euc2ProdToEuc4] at h
  ext i; fin_cases i <;> simp [hv0, hv1]

private lemma rb04c2_r2_band_cover
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5} {S0 : P1BStep3Stage0Data C1}
    {k : OG.κ} {i₁ : (S0.dec k).r₁.Outlet}
    {sc : RB04C2Sc} {tb : RB04C2Tubes S0 k i₁} {cp : RB04C2Sets (M := M) S0 k i₁}
    {st : RB04C2Stages OG.obstacleWExt}
    (hsc : RB04C2ScProp sc tb.ρ_tube1 tb.ρ_tube1' tb.ρ_tube2 tb.ρ_side)
    (hgm : RB04C2GeomProp S0 k i₁ sc tb cp)
    (hst : RB04C2StageProp S0 k i₁ sc tb cp st)
    {y : M} (hy : y ∈ (C1.T6 k).Φ '' ((S0.dec k).r₂ i₁).surface.image) :
    y ∈ rb04c2_R2in S0 k i₁ sc ∨ y ∈ st.S₁'.toThickened.thickening ∨
      (y ∈ st.S_B.toThickened.coreSurface ∧ y ∈ st.S_B.toThickened.thickening) := by
  let T6 := C1.T6 k; let r₂ := (S0.dec k).r₂ i₁
  rcases hy with ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  by_cases hkr : s ∈ rb04c2_Kr2in S0 k i₁ sc
  · exact Or.inl ⟨_, ⟨s, hkr, rfl⟩, rfl⟩
  · rcases r₂.surface.sites.mem_surface_iff.mp hs with ⟨z, hz_pd, rfl⟩ | ⟨p2, hp2, t2, ht2, rfl⟩
    · have hz_gt : 1 - sc.ρ_tor * (1 + sc.Λ_c * (sc.δ_B / 4)) < ‖z‖ := by
        by_contra hle; push Not at hle
        exact hkr (Or.inl ⟨z, ⟨hz_pd, mem_closedBall_zero_iff.mpr hle⟩, rfl⟩)
      have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz_pd.1
      by_cases hzin : 1 - sc.ρ_tor ≤ ‖z‖
      · right; left
        obtain ⟨zt, hzt_m, hzt_eq⟩ :=
          p1bStep3_sub1E_outlet_innerBand_mem_modelTorus hsc.hρtor0 hsc.hρtor_pi i₁.1.2 hzin hz1
        have hpar := hgm.hδgB_eq z 0 (by linarith only [hzin, hsc.hρtor_ηc, hsc.hηc_dgB, hsc.hηc0, hsc.hρtor0])
          hz1 (by rw [norm_zero]; exact hsc.hδgB0)
        rw [hst.hS1'_th, st.S₁.thickening_eq]
        refine Or.inr (mem_iUnion.mpr ⟨st.j, zt, hzt_m, ?_⟩)
        rw [hst.hS1_tor_j zt, hzt_eq]
        exact congrArg T6.Φ (by rw [rb04c2_outletChart_one_eq] at hpar; exact hpar.symm)
      · push Not at hzin; right; right
        obtain ⟨uInv, _, _, huInv_surj, _⟩ :=
          p1bStep3A_polarCollar_homeo_props hsc.hρtor0 hsc.hρtor_pi hsc.hΛc0 hsc.hΛc2 hsc.hδB0 hsc.hδB8
        obtain ⟨hu_lo, hu_hi, hzu_eq⟩ := huInv_surj z hz_gt hzin
        have hu_ne : ‖uInv z‖ ≠ 0 := by linarith only [hu_lo, hsc.hδB8]
        dsimp only at hzu_eq; rw [dite_eq_right hu_ne] at hzu_eq
        have hcol := (rb04c2_sb_collar_core hsc hgm hst (uInv z) hu_lo.le hu_hi).2.2.1
        rw [hzu_eq] at hcol
        let pu : StandardHandle :=
          (⟨uInv z, mem_closedBall_zero_iff.mpr hu_hi.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hpu : pu ∈ puncturedDiscBase st.S_B.toThickened.genus st.S_B.genus_pos := fun l => by
          by_contra hlt; push Not at hlt
          linarith only [punctureBall_norm_lt_quarter st.S_B.genus_pos l hlt.le, hu_lo, hsc.hδB8]
        rw [← hcol]
        exact ⟨by rw [st.S_B.coreSurface_eq]; exact Or.inl ⟨handleToEuc4 pu, ⟨pu, ⟨hpu, rfl⟩, rfl⟩, rfl⟩,
          by rw [st.S_B.thickening_eq]; exact Or.inl ⟨handleToEuc4 pu, ⟨pu, hpu, rfl⟩, rfl⟩⟩
    · exact absurd (show r₂.surface.sites.torusInclusion p2 t2 ∈ rb04c2_Kr2in S0 k i₁ sc from
        Or.inr (mem_iUnion₂.mpr ⟨p2, hp2, t2, ht2, rfl⟩)) hkr

private lemma rb04c2_text_clean
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5} {S0 : P1BStep3Stage0Data C1}
    {k : OG.κ} {i₁ : (S0.dec k).r₁.Outlet}
    {sc : RB04C2Sc} {tb : RB04C2Tubes S0 k i₁} {cp : RB04C2Sets (M := M) S0 k i₁}
    {st : RB04C2Stages OG.obstacleWExt} {ed : RB04C2ExtData (M := M) OG.obstacleWExt}
    (hsc : RB04C2ScProp sc tb.ρ_tube1 tb.ρ_tube1' tb.ρ_tube2 tb.ρ_side)
    (hgm : RB04C2GeomProp S0 k i₁ sc tb cp)
    (hst : RB04C2StageProp S0 k i₁ sc tb cp st)
    (hed : RB04C2ExtProp S0 k i₁ sc cp st ed) :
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

/-- Builds one balanced Stage-2 dual 2-sphere `S : P1BStep3Stage2DualSphere (C1.T6 k) (S0.dec k) i₁`
inside the `(1, 4)` mixed-chain ball around `anchor k`, globally avoiding foreign `baseCarrier`
and avoiding all `cap7_gp` cores and all Stage-2 children `h₂` on `mvfClosedCarrier`. -/
theorem routeB_step0_build_stage2_dualSphere
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (S0 : P1BStep3Stage0Data C1)
    (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) :
    let T6 := C1.T6 k; let dec := S0.dec k
    ∃ S : P1BStep3Stage2DualSphere T6 dec i₁,
      S.closedCarrier ⊆ rb04c2_Room0 C1 k ∧
      Disjoint S.closedCarrier (rb04c2_Zfor C1 k) ∧
      Disjoint S.mvfClosedCarrier (rb04c2_Zcap S0 ∪ rb04c2_Kh2 S0 k) := by
  obtain ⟨sc, tb, cp, st, hsc, hgm, hst⟩ := routeB_step0_mk_triple C1 hCol S0 k i₁
  obtain ⟨ed, hed⟩ := rb04c2_mk_ext hsc hgm hst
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
  have hText_clean := rb04c2_text_clean hsc hgm hst hed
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
  obtain ⟨S, hS_room, hS_for, hS_mvf⟩ :=
    routeB_step0_package_dualSphere (C1.T6 k) (S0.dec k) i₁ hgm.hA_cl hgm.hZcore_cl hgm.hZfor_cl hgm.hRoom_o
      (subset_union_right.trans subset_union_left) hgm.hW_sub_Room hBase_cov st.S_B
      hsc.hρtor0 hsc.hρtor_pi hsc.hΛc0 hsc.hΛc2 hsc.hδB0 hsc.hδB8 hed.hδB'0 hed.hδB'_le hed.hε0 hed.hεΛ_le
      (rb04c2_sb_collar_core hsc hgm hst) (rb04c2_sb_base_iff hsc hgm hst) ed.T_ext ed.D_ext
      hed.hDext_inj hDext_clean hed.hText_inter_D hOpen_disj hText_clean hbext_clean hDext_hit
  exact ⟨S, hS_room, hS_for, hS_mvf.mono_right (subset_union_left.trans subset_union_left)⟩

end Step0Closer

/-- **Unconditional Closure of BKKPR Proposition 18.1 Step 0
(`P1BStep3Prop181_Step0_PrecontractDuals`)**:
Constructs Stage-2 dual 2-spheres `S_raw` at mixed-chain radius `(1, 4)` together with clean
`(-)`-side open rooms `U_clean` and `r₁`-free `π₁`-nullity rooms `W_pi1_clean`. -/
theorem routeB_prop181_step0_precontractDuals_uncond :
    P1BStep3Prop181_Step0_PrecontractDuals := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 hCol S0
  classical
  choose S_raw hS_room hS_for hS_mvf using
    fun k (i₁ : (S0.dec k).r₁.Outlet) => routeB_step0_build_stage2_dualSphere C1 hCol S0 k i₁
  refine routeB_prop181_step0_of_Sraw C1 hCol S0 S_raw ?_ ?_ ?_ ?_ ?_
  · intro k i₁ l hkl
    exact (hS_for k i₁).mono_right (subset_iUnion_of_subset ⟨l, hkl.symm⟩ Subset.rfl)
  · intro k i₁ l t
    exact (hS_mvf k i₁).mono_right (fun _ hy => Or.inl (mem_iUnion.mpr ⟨⟨l, t⟩, hy⟩))
  · intro k i₁ i₁' i₂
    exact (hS_mvf k i₁).mono_right (fun _ hy => Or.inr (mem_iUnion.mpr ⟨i₁', mem_iUnion.mpr ⟨i₂, hy⟩⟩))
  · intro k i₁ x hx; exact hS_room k i₁ hx
  · intro k i₁ l j₁ i₂ _
    have hh2_base : (C1.T6 l).Φ '' ((S0.dec l).h₂ j₁ i₂).support ⊆ (C1.T6 l).baseCarrier := by
      rintro _ ⟨x, hx, rfl⟩
      exact Or.inl ⟨x, Or.inl (by
        rw [(S0.dec l).eq₁]
        exact Tower.child_subset _ j₁ (by rw [(S0.dec l).eq₂ j₁]; exact Tower.child_subset _ i₂ hx)), rfl⟩
    by_cases hkl : k = l
    · subst hkl
      rw [Set.disjoint_left]; rintro y (((hΔ | hM) | hV) | hF) hy2
      · exact Set.disjoint_left.mp (S_raw k i₁).Δ_clV_disj_base (Or.inl hΔ) (hh2_base hy2)
      · exact Set.disjoint_left.mp (hS_mvf k i₁) (Or.inl (Or.inl hM))
          (Or.inr (mem_iUnion.mpr ⟨j₁, mem_iUnion.mpr ⟨i₂, hy2⟩⟩))
      · exact Set.disjoint_left.mp (S_raw k i₁).Δ_clV_disj_base (Or.inr hV) (hh2_base hy2)
      · exact Set.disjoint_left.mp (hS_mvf k i₁) (Or.inr hF)
          (Or.inr (mem_iUnion.mpr ⟨j₁, mem_iUnion.mpr ⟨i₂, hy2⟩⟩))
    · exact ((hS_for k i₁).mono_right (subset_iUnion_of_subset ⟨l, Ne.symm hkl⟩ Subset.rfl)).mono_right hh2_base

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.routeB_step0_build_stage2_dualSphere
#print axioms Poincare4DModern.Core.routeB_prop181_step0_precontractDuals_uncond
