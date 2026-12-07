import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_02_Prop181Interface4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_04A_Prop181Step0_CleanRooms4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_04C1_Step0PatchAndDual4D

/-!
# Pillar 1B Direct V2 Step 3A — BKKPR Prop. 18.1 Step 0 Assembly Theorem (`k = 1`)
(`OAI_SwarmP1BDirect_Step3_Sub1DClose_03_Step0Assembly4D`)

Assembles literal **`P1BStep3Prop181_Step0_PrecontractDuals`** (`Step3_Sub1DClose_02`) by actively
wiring the compiled Step 0 engines:
- `routeB_step0_obstacles` (`RouteB_04C1`),
- `fplus_stage1_baseRest_props` (`FPlus_05A`),
- `routeB_step0_package_dualSphere` (`RouteB_04C1`),
- `routeB_prop181_step0_of_Sraw` (`RouteB_04A`),

reducing the entire Step 0 cell to a **single (`k = 1`) named geometric obligation**:
- **`P1BStep3Prop181_Step0_ExtHeight4Triple`**: per-`(k, i₁)` construction of the `extCollar`
  Stage-2 surface `S_B` and exterior height-4 `(T_ext, D_ext)` avoiding `T6.baseCarrier ∪ Z_forBase`
  and `A_avoid` with unique 4D-transverse collar hit on `(dec.r₂ i₁).surface`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section Prop181Step0Assembly

/-- **Single Remaining Step 0 Geometric Piece (`P1BStep3Prop181_Step0_ExtHeight4Triple`, `k = 1`)**:
For each `(k, i₁)`, constructs the `extCollar` Stage-2 surface `S_B` on `(dec.r₂ i₁).surface` and
the exterior height-4 `(T_ext, D_ext)` avoiding `T6.baseCarrier ∪ Z_forBase` (on `T_ext`) and
`A_avoid ∪ Z_core` (on `D_ext`), with unique 4D-transverse collar hit on `(dec.r₂ i₁).surface`. -/
def P1BStep3Prop181_Step0_ExtHeight4Triple : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (_hCol : P1BStep3CollarAndLShrunk C1)
    (S0 : P1BStep3Stage0Data C1)
    (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet),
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
    let A_avoid : Set M := Z_forBase ∪ Z_cap7_all ∪ K_colL ∪ K_rest ∪ K_h2_all
    let Z_core : Set M := T6.Φ '' (dec.r₁.surface.image ∪ (dec.h₁ i₁d).support)
    let Room0 : Set M := {x : M | P1BStep3MixedChain r ε 1 4 x
      (T6.collar.collarMap p1bStep3_t6_anchorCollarPt)}
    ∃ (b_B : FramedDiskBoundary M OG.obstacleWExt)
      (S_B : SmoothModelSurfaceStage4D b_B)
      (ρ_tor Λ_c δ_B δ_B' ε_ext ρ_ext : ℝ)
      (hρtor0 : 0 < ρ_tor) (_hρtor_le : ρ_tor ≤ 1 / (16 * Real.pi))
      (hΛc0 : 0 < Λ_c) (_hΛc2 : Λ_c ≤ 1 / 2)
      (hδB0 : 0 < δ_B) (hδB8 : δ_B ≤ 1 / 8)
      (_hδB'0 : 0 < δ_B') (_hδB'_le : δ_B' ≤ δ_B / 4)
      (_hε0 : 0 < ε_ext) (_hεΛ_le : ε_ext / Λ_c ≤ δ_B' / 2)
      (b_ext : FramedDiskBoundary M OG.obstacleWExt)
      (T_ext : SmoothModelGrope4D b_ext 4)
      (D_ext : SmoothCap4D b_ext),
      (∀ (u : Euc2) (hu_lo : 1 - δ_B / 4 ≤ ‖u‖), ‖u‖ < 1 →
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
        S_B.baseMap (euc2ProdToEuc4 (u, 0)) ∈ (T6.Φ '' T6.W) \ (A_avoid ∪ Z_core)) ∧
      (∀ u v : Euc2, 1 - δ_B / 4 ≤ ‖u‖ → ‖u‖ < 1 → ‖v‖ ≤ 1 →
        S_B.baseMap (euc2ProdToEuc4 (u, v)) ∈ T6.Φ '' (dec.r₂ i₁).surface.image → v = 0) ∧
      Function.Injective D_ext.disc.framing ∧
      range D_ext.disc.framing ⊆ (T6.Φ '' T6.W) \ (A_avoid ∪ Z_core) ∧
      T_ext.bodyCarrier ∩ range D_ext.disc.framing = range b_ext.map ∧
      Disjoint T_ext.openCapsCarrier (range D_ext.disc.framing) ∧
      T_ext.carrier ⊆ (Room0 \ OG.obstacleWExt) \ (T6.baseCarrier ∪ Z_forBase) ∧
      range b_ext.map ⊆ (T6.Φ '' T6.W) \ (A_avoid ∪ Z_core ∪ T6.Φ '' (dec.r₂ i₁).surface.image) ∧
      (let u_c := extMeridHitPt ε_ext Λ_c ρ_ext 0
       D_ext.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ = S_B.baseMap (euc2ProdToEuc4 (u_c, 0)) ∧
       (∀ x : ClosedD2, D_ext.disc.core x ∈ T6.Φ '' (dec.r₂ i₁).surface.image → (x : Euc2) = 0) ∧
       IsManifoldTransverseAt 4 (discCoreMap4D D_ext.disc)
         (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) 0 u_c)

/-- **BKKPR Prop. 18.1 Step 0 Assembly Theorem (`step3_prop181_step0_of_pieces`, `k = 1`)**:
Reduces literal **`P1BStep3Prop181_Step0_PrecontractDuals`** to the single named geometric piece
`P1BStep3Prop181_Step0_ExtHeight4Triple` by wiring `routeB_step0_obstacles`,
`fplus_stage1_baseRest_props`, `routeB_step0_package_dualSphere`, and
`routeB_prop181_step0_of_Sraw`. -/
theorem step3_prop181_step0_of_pieces
    (hExtTriple : P1BStep3Prop181_Step0_ExtHeight4Triple) :
    P1BStep3Prop181_Step0_PrecontractDuals := by
  classical
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 hCol S0
  have hDual_ex : ∀ (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet),
      ∃ S : P1BStep3Stage2DualSphere (C1.T6 k) (S0.dec k) i₁,
        (∀ x ∈ S.closedCarrier, P1BStep3MixedChain r ε 1 4 x
          ((C1.T6 k).collar.collarMap p1bStep3_t6_anchorCollarPt)) ∧
        (∀ l, k ≠ l → Disjoint S.closedCarrier (C1.T6 l).baseCarrier) ∧
        (∀ l t, Disjoint S.mvfClosedCarrier (range (S0.cap7_gp l t).disc.disc.core)) ∧
        (∀ i₁' i₂, Disjoint S.mvfClosedCarrier ((C1.T6 k).Φ '' ((S0.dec k).h₂ i₁' i₂).support)) := by
    intro k i₁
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
    let A_avoid : Set M := Z_forBase ∪ Z_cap7_all ∪ K_colL ∪ K_rest ∪ K_h2_all
    let Z_core : Set M := T6.Φ '' (dec.r₁.surface.image ∪ (dec.h₁ i₁d).support)
    let Room0 : Set M := {x : M | P1BStep3MixedChain r ε 1 4 x
      (T6.collar.collarMap p1bStep3_t6_anchorCollarPt)}
    obtain ⟨hZfor_cl, hZcap_cl, hKcolL_cl, hKh2_cl, hRoom_o, _⟩ :=
      routeB_step0_obstacles C1 hCol S0 k i₁
    obtain ⟨hKrest_cl, _, _, hBase_part⟩ := fplus_stage1_baseRest_props T6 dec i₁
    have hA_cl : IsClosed A_avoid :=
      (((hZfor_cl.union hZcap_cl).union hKcolL_cl).union hKrest_cl).union hKh2_cl
    have hZcore_cl : IsClosed Z_core := by
      have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W :=
        dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
      have hsubW : dec.r₁.surface.image ∪ (dec.h₁ i₁d).support ⊆ T6.W :=
        union_subset ((subset_union_left.trans (Tower.stage dec.h₁)).trans hs₁)
          ((Tower.child_subset dec.h₁ i₁d).trans hs₁)
      exact ((dec.r₁.surface.isCompact_image.union (dec.h₁ i₁d).compact_support).image_of_continuousOn
        (T6.smooth.continuousOn.mono hsubW)).isClosed
    have hFor_sub_A : Z_forBase ⊆ A_avoid :=
      subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))
    have hW_sub_Room : T6.Φ '' T6.W ⊆ Room0 := fun _ hx =>
      p1bStep3_mixedChain_mono (by omega) (by omega)
        (p1bStep3_mixedChain_of_mem_H5U T6 (T6.image_sub hx))
    have hBase_cov : T6.baseCarrier ⊆ A_avoid ∪ Z_core ∪ T6.Φ '' (dec.r₂ i₁).surface.image := by
      intro y hy
      rcases hBase_part hy with ((hrest | hcol) | hzc) | hr2
      · exact Or.inl (Or.inl (Or.inl (Or.inr hrest)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hcol))))
      · exact Or.inl (Or.inr hzc)
      · exact Or.inr hr2
    obtain ⟨b_B, S_B, ρ_tor, Λ_c, δ_B, δ_B', ε_ext, ρ_ext,
        hρtor0, hρtor_le, hΛc0, hΛc2, hδB0, hδB8, hδB'0, hδB'_le, hε0, hεΛ_le,
        b_ext, T_ext, D_ext,
        hSB_collar, hSB_base_iff, hDext_inj, hDext_sub, hText_inter_D, hText_openCaps_disj_D,
        hText_clean, hbext_clean, hDext_hit⟩ :=
      hExtTriple ε P OG D H5 C1 hCol S0 k i₁
    obtain ⟨S, hS_room, hS_for, hS_A⟩ :=
      routeB_step0_package_dualSphere T6 dec i₁ hA_cl hZcore_cl hZfor_cl hRoom_o hFor_sub_A
        hW_sub_Room hBase_cov S_B hρtor0 hρtor_le hΛc0 hΛc2 hδB0 hδB8 hδB'0 hδB'_le hε0 hεΛ_le
        hSB_collar hSB_base_iff T_ext D_ext hDext_inj hDext_sub hText_inter_D hText_openCaps_disj_D
        hText_clean hbext_clean hDext_hit
    refine ⟨S, fun x hx => hS_room hx, fun l hkl => ?_, fun l t => ?_, fun i₁' i₂ => ?_⟩
    · exact hS_for.mono_right (subset_iUnion (fun q : {l : OG.κ // l ≠ k} => (C1.T6 q.1).baseCarrier) ⟨l, hkl.symm⟩)
    · refine hS_A.mono_right ?_
      have hsub : range (S0.cap7_gp l t).disc.disc.core ⊆ Z_cap7_all :=
        subset_iUnion (fun a : Σ l : OG.κ, (C1.T6 l).tower.Terminal => range (S0.cap7_gp a.1 a.2).disc.disc.core) ⟨l, t⟩
      exact hsub.trans (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
    · refine hS_A.mono_right ?_
      have hsub : T6.Φ '' (dec.h₂ i₁' i₂).support ⊆ K_h2_all :=
        (subset_iUnion (fun j₂ => T6.Φ '' (dec.h₂ i₁' j₂).support) i₂).trans
          (subset_iUnion (fun j₁ => ⋃ j₂, T6.Φ '' (dec.h₂ j₁ j₂).support) i₁')
      exact hsub.trans subset_union_right
  choose S_raw hSraw_mixed hSraw_for hSraw_MVF_cap7 hSraw_MVF_h2 using hDual_ex
  have hSraw_disj_minus : ∀ k i₁ l j₁ i₂, (S0.dec l).isPlus2 i₂ = false →
      Disjoint (S_raw k i₁).closedCarrier ((C1.T6 l).Φ '' ((S0.dec l).h₂ j₁ i₂).support) := by
    intro k i₁ l j₁ i₂ _
    have hh2_sub_base : (C1.T6 l).Φ '' ((S0.dec l).h₂ j₁ i₂).support ⊆ (C1.T6 l).baseCarrier := by
      rintro _ ⟨x, hx, rfl⟩
      refine Or.inl ⟨x, Or.inl ?_, rfl⟩
      rw [(S0.dec l).eq₁]
      exact Tower.child_subset (S0.dec l).h₁ j₁ ((S0.dec l).eq₂ j₁ ▸ Tower.child_subset ((S0.dec l).h₂ j₁) i₂ hx)
    by_cases hkl : k = l
    · subst hkl
      have hcov : (S_raw k i₁).closedCarrier ⊆
          (range (S_raw k i₁).Δ0.disc.framing ∪ closure (S_raw k i₁).V_seam) ∪
          (S_raw k i₁).mvfClosedCarrier := by
        rintro y (((hΔ | hM) | hV) | hF)
        · exact Or.inl (Or.inl hΔ)
        · exact Or.inr (Or.inl (Or.inl hM))
        · exact Or.inl (Or.inr hV)
        · exact Or.inr (Or.inr hF)
      exact Disjoint.mono_left hcov (Disjoint.union_left
        ((S_raw k i₁).Δ_clV_disj_base.mono_right hh2_sub_base)
        (hSraw_MVF_h2 k i₁ j₁ i₂))
    · exact (hSraw_for k i₁ l hkl).mono_right hh2_sub_base
  exact routeB_prop181_step0_of_Sraw C1 hCol S0 S_raw hSraw_for hSraw_MVF_cap7 hSraw_MVF_h2
    hSraw_mixed hSraw_disj_minus

end Prop181Step0Assembly

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.step3_prop181_step0_of_pieces
