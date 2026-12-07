import Poincare4DModern.Core.OAI_SwarmTower_Level4OnlyPreparation4D

/-! Partial acceptance of Route (b). The actual re-rooted three-level
tower and fixed-collar product guard are now kernel-checked from the
frozen inputs. Only the final Level-4 disk data and carrier separation
remain hypotheses. The open chart room is kept separate from the fixed
collar, since the old outward seam has no ambient-open allowed
neighborhood (see `swarm_open_preparation_room_impossible`). -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Accept

open Set Function Filter Topology Metric
open Poincare4DModern.Core Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold

/-- Residual geometric producer before the proved final-stage resolution
and grafting. The complete frozen V2 input list is unchanged. This
chooses the now-proved actual re-rooted three-level realization, with
its whole fixed-collar product guard and controlled terminal outlets.
The residual only asks for balanced, framed, separated second-layer
outlet disks on that chart, and their controlled, locally finite compact
packet carriers. An ambient-open room is required around the chart and
disk cores only, not the entire fixed collar at the old seam. -/
def P1BSeparatedGeometricTowerPreparationV3_v2_ST : Prop :=
      ∀ (ε : ControlRadius),
        let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
        let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
        let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
        let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
        let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
        let η₀ : ControlRadius := chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega)
        let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
        ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
          [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
          {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
          (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
          (OG : TwoScaleProp16_1Output P δ_out η_fill)
          (N₀ : OG.κ → Set M)
          (_hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
          (_hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
          (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
          (_hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
          (_hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k))
          (_hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
          (_hN₀_other : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap))
          (_hBody_pw : Pairwise (fun k₁ k₂ =>
            Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
              (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
          (_hCapBody_cross : ∀ k₁ k₂, k₁ ≠ k₂ →
            Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
              (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
            (G_W k).stage1.toThickened.intSet)
          (Q : P1BGeometricHandoffV3 OG N₀ G_W)
          (H : OG.κ → C(ClosedD2 × ClosedD2, M))
          (_hH_bdy : ∀ k (z : BoundaryS1) (v : ClosedD2),
            H k (boundaryS1ToD2 z, v) =
              (G_W k).stage1.baseMap
                (euc2ProdToEuc4 (Q.hitBase k + Q.patchRadius k • v.1, z.1)))
          (_hH_sub : ∀ k, range (H k) ⊆ interior (N₀ k))
          (_hH_obs : ∀ k, Disjoint (range (H k)) OG.obstacleWExt)
          (_hH_body : ∀ k (v : ClosedD2),
            range (fun u : ClosedD2 => H k (u, v)) ∩ (G_W k).toEmbeddedCappedGrope4D.bodyCarrier ⊆
              range (fun z : BoundaryS1 => H k (boundaryS1ToD2 z, v)))
          (_hH_highA : ∀ k j, Disjoint (range (H k)) ((G_W k).stage2A j).toThickened.thickening)
          (_hH_highB : ∀ k j, Disjoint (range (H k)) ((G_W k).stage2B j).toThickened.thickening)
          (_hH_foreign : ∀ k l, k ≠ l → Disjoint (range (H k)) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hH_caps : ∀ k l, Disjoint (range (H k)) (G_W l).toEmbeddedCappedGrope4D.capsCarrier)
          (_hH_col : ∀ k, Disjoint (range (H k)) (range (OG.outerCollar k).collarMap))
          (W : OG.κ → Set Euc4) (inv : OG.κ → M → Euc4)
          (_hW_open : ∀ k, IsOpen (W k))
          (_hW_contains : ∀ k (p : outerCollarAnnulus), handleToEuc4 p.1 ∈ W k)
          (_hW_sub : ∀ k, W k ⊆ Q.collarDomain k)
          (_hW_inj : ∀ k, InjOn (Q.collarExt k) (W k))
          (_hW_image : ∀ k, IsOpen (Q.collarExt k '' W k))
          (_hInv_smooth : ∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (inv k) (Q.collarExt k '' W k))
          (_hInv_left : ∀ k z, z ∈ W k → inv k (Q.collarExt k z) = z)
          (_hInv_right : ∀ k y, y ∈ Q.collarExt k '' W k → Q.collarExt k (inv k y) = y)
          (_hInv_collar : ∀ k (p : outerCollarAnnulus), inv k ((OG.outerCollar k).collarMap p) = handleToEuc4 p.1)
          (CA : ∀ (k : OG.κ) (j : Fin (G_W k).stage1.toThickened.genus),
            SmoothCap4D ((G_W k).stage1.toThickened.basisA j))
          (CB : ∀ (k : OG.κ) (j : Fin (G_W k).stage1.toThickened.genus),
            SmoothCap4D ((G_W k).stage1.toThickened.basisB j))
          (_hCA_sub : ∀ k j, range (CA k j).disc.framing ⊆ N₀ k)
          (_hCB_sub : ∀ k j, range (CB k j).disc.framing ⊆ N₀ k)
          (_hCA_disj : ∀ k j, Disjoint
            ((CA k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
            (G_W k).stage1.toThickened.thickening)
          (_hCB_disj : ∀ k j, Disjoint
            ((CB k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
            (G_W k).stage1.toThickened.thickening)
          (_hCA_int : ∀ k j, (CA k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
            ⊆ interior (N₀ k))
          (_hCB_int : ∀ k j, (CB k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
            ⊆ interior (N₀ k))
          (_hCA_cross : ∀ k l, k ≠ l → ∀ j, Disjoint (range (CA k j).disc.framing)
            (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hCB_cross : ∀ k l, k ≠ l → ∀ j, Disjoint (range (CB k j).disc.framing)
            (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hNlf : LocallyFinite N₀)
          (_hRelative : ∀ k, HasInessentialNeighborhood OG.obstacleWExtᶜ
            ((G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map))
          (D : ∀ k : OG.κ, ClosedD2 → C(ClosedD2, M))
          (_hD_bdy : ∀ k (v : ClosedD2) (z : BoundaryS1), D k v (boundaryS1ToD2 z) =
            (G_W k).stage1.baseMap
              (euc2ProdToEuc4 (Q.hitBase k + Q.patchRadius k • v.1, z.1)))
          (_hD_sub : ∀ k v, range (D k v) ⊆ interior (N₀ k))
          (_hD_obs : ∀ k v, Disjoint (range (D k v)) OG.obstacleWExt)
          (_hD_proper : ∀ k v, Disjoint ((D k v) '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2})
            (G_W k).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hD_foreign : ∀ k v l, k ≠ l → Disjoint (range (D k v))
            (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hD_caps : ∀ k v l, Disjoint (range (D k v)) (G_W l).toEmbeddedCappedGrope4D.capsCarrier)
          (_hD_col : ∀ k v, Disjoint (range (D k v)) (range (OG.outerCollar k).collarMap))
          (N_sep : OG.κ → Set M)
          (E : V3BalancedCoreCaps_v2 Q N_sep)
          (_hPair : Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
            Disjoint (range (E.cap j.1 j.2).disc.framing) (range (E.cap j'.1 j'.2).disc.framing)))
          (_hFrameLF : LocallyFinite (fun j : Σ k, Height2CapIndex (G_W k) =>
            range (E.cap j.1 j.2).disc.framing)),
          let T : ∀ k, SwarmActualRerootedThreeLevel_ST N₀ N_sep k :=
            fun k => Classical.choice (swarm_exists_actual_rerooted_threeLevel
              E _hGW_sub _hGW_int _hN₀_disj _hPair k)
          ∃ Ω : OG.κ → Set M,
            (∀ k, Ω k ∪ range (T k).collar.collarMap ⊆ N₀ k ∪ OG.obstacleWExtᶜ) ∧
            (∀ k, HasControlDiameter r ε_int (Ω k ∪ range (T k).collar.collarMap)) ∧
            LocallyFinite (fun k => Ω k ∪ range (T k).collar.collarMap) ∧
            ∃ F : ∀ k, SwarmRouteBLevel4Only_ST (T k) (Ω k),
              Pairwise (fun k l => Disjoint (F k).toUniv.carrier (F l).toUniv.carrier)

/-- Exact reduction of Frontier #5 Route (b) to its remaining geometric
producer. This theorem invokes the compiled manifold-side Level-4
resolver, rather than a global chart around the continuous fills. -/
theorem P1BSeparatedGeometricTowerAssemblyV3_v2_of_preparation_ST
    (hPrep : P1BSeparatedGeometricTowerPreparationV3_v2_ST) :
    P1BSeparatedGeometricTowerAssemblyV3_v2 := by
  intro ε ε_W ε_int ε_T ε₁ η_fill η₀ δ_out M _ _ _ _ r δ_geom K ι P OG
    N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw
    hCapBody_cross hInner_GW Q
    H hHbdy hHsub hHobs hHbody hHA hHB hHforeign hHcaps hHcol
    W inv hWo hWcontains hWsub hWinj hWimage hinvcd hinvl hinvr hinvcol
    CA CB hCA hCB hCAd hCBd hCAi hCBi hCAx hCBx hlf hrel
    D hDbdy hDsub hDobs hDproper hDforeign hDcaps hDcol N_sep E hPair hFrameLF
  let T : ∀ k, SwarmActualRerootedThreeLevel_ST N₀ N_sep k :=
    fun k => Classical.choice (swarm_exists_actual_rerooted_threeLevel E hGW_sub hGW_int hN₀_disj hPair k)
  obtain ⟨Ω,hΩsub,hΩsmall,hΩlf,F,hFpair⟩ := hPrep ε P OG N₀ hN₀_disj hN₀_small
    G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw hCapBody_cross hInner_GW Q
    H hHbdy hHsub hHobs hHbody hHA hHB hHforeign hHcaps hHcol
    W inv hWo hWcontains hWsub hWinj hWimage hinvcd hinvl hinvr hinvcol
    CA CB hCA hCB hCAd hCBd hCAi hCBi hCAx hCBx hlf hrel
    D hDbdy hDsub hDobs hDproper hDforeign hDcaps hDcol N_sep E hPair hFrameLF
  exact swarm_level4_only_assembly T Ω F hΩsub ε_int hΩsmall hΩlf hFpair

/-- Conditional bridge to the unchanged frozen `hP1B_v3`. Neither the
Frontier #4 proof nor the remaining geometric producer is asserted here. -/
theorem swarm_p1b_tower_of_preparation_ST
    (hSep : P1BHeight2CoreCapSeparationV3_v2)
    (hPrep : P1BSeparatedGeometricTowerPreparationV3_v2_ST) : hP1B_v3 :=
  hP1B_v3_of_separatedGeometricTowerAssembly_v2 hSep
    (P1BSeparatedGeometricTowerAssemblyV3_v2_of_preparation_ST hPrep)

#print axioms P1BSeparatedGeometricTowerAssemblyV3_v2_of_preparation_ST
#print axioms swarm_p1b_tower_of_preparation_ST

end Poincare4DModern.Accept

/-! Full kernel dependency audit of exported theorem/lemma declarations
in the transferred and Level-4 modules. -/

-- OAI_SwarmTower_CapCollarExtend4D.lean
#print axioms Poincare4DModern.Core.squashBall2D_ST_eq_id
#print axioms Poincare4DModern.Core.squashBall2D_ST_norm_lt
#print axioms Poincare4DModern.Core.squashBall2D_ST_contDiff
#print axioms Poincare4DModern.Core.extendLocalSmoothToGlobal_ST
#print axioms Poincare4DModern.Core.capRadMid_ST_bounds
#print axioms Poincare4DModern.Core.capRadDelta_ST_bounds
#print axioms Poincare4DModern.Core.capRadLinearEnd_ST_bounds
#print axioms Poincare4DModern.Core.capRadFun_ST_eq_linear
#print axioms Poincare4DModern.Core.capRadFun_ST_eq_outer
#print axioms Poincare4DModern.Core.capRadFun_ST_at_three_quarters
#print axioms Poincare4DModern.Core.capRadFun_ST_at_linearEnd_gt
#print axioms Poincare4DModern.Core.capRadFun_ST_contDiff
#print axioms Poincare4DModern.Core.capRadFun_ST_deriv_pos
#print axioms Poincare4DModern.Core.capRadFun_ST_strictMono
#print axioms Poincare4DModern.Core.capRadFun_ST_pos
#print axioms Poincare4DModern.Core.capRadMap_ST_eq_linear
#print axioms Poincare4DModern.Core.capRadMap_ST_norm
#print axioms Poincare4DModern.Core.capRadMap_ST_contDiff
#print axioms Poincare4DModern.Core.capRadMap_ST_injective
#print axioms Poincare4DModern.Core.capRadMap_ST_bijective_fderiv
#print axioms Poincare4DModern.Core.normalSquash_ST_eq_id
#print axioms Poincare4DModern.Core.normalSquash_ST_contDiff
#print axioms Poincare4DModern.Core.normalSquash_ST_deriv_pos
#print axioms Poincare4DModern.Core.normalSquash_ST_strictMono
#print axioms Poincare4DModern.Core.normalSquash_ST_lt_of_le_one
#print axioms Poincare4DModern.Core.normalSquashMap_ST_eq_id
#print axioms Poincare4DModern.Core.normalSquashMap_ST_norm
#print axioms Poincare4DModern.Core.normalSquashMap_ST_contDiff
#print axioms Poincare4DModern.Core.normalSquashMap_ST_injective
#print axioms Poincare4DModern.Core.normalSquashMap_ST_bijective_fderiv
#print axioms Poincare4DModern.Core.complexToEuc2CLE_A8_eq_euc2ToComplex_symm
#print axioms Poincare4DModern.Core.euc4ToEuc2Prod_complexTwoToEuc4CLE_A8
#print axioms Poincare4DModern.Core.SmoothCap4D.dp_in_openD2_ST
#print axioms Poincare4DModern.Core.SmoothCap4D.exists_regular_open_nbhd_ST
#print axioms Poincare4DModern.Core.SmoothCap4D.exists_dp_radius_and_bdy_inj_ST
#print axioms Poincare4DModern.Core.signedScale2D_ST_norm
#print axioms Poincare4DModern.Core.signedScale4D_ST_projLeft
#print axioms Poincare4DModern.Core.signedScale4D_ST_projRight
#print axioms Poincare4DModern.Core.det_signedScale4D_ST
#print axioms Poincare4DModern.Core.isManifoldTransverseAt_and_sign_comp_signedScale_ST
#print axioms Poincare4DModern.Core.capAngMap_ST_eq_id
#print axioms Poincare4DModern.Core.capAngMap_ST_eq_bridge
#print axioms Poincare4DModern.Core.capAngMap_ST_norm
#print axioms Poincare4DModern.Core.capAngMap_ST_contDiff
#print axioms Poincare4DModern.Core.capAngMap_ST_injective
#print axioms Poincare4DModern.Core.capAngMap_ST_bijective_fderiv
#print axioms Poincare4DModern.Core.capDomainMap_ST_norm
#print axioms Poincare4DModern.Core.capDomainMap_ST_eq_linear
#print axioms Poincare4DModern.Core.capDomainMap_ST_at_three_quarters
#print axioms Poincare4DModern.Core.capDomainMap_ST_contDiff
#print axioms Poincare4DModern.Core.capDomainMap_ST_injective
#print axioms Poincare4DModern.Core.capDomainMap_ST_bijective_fderiv
#print axioms Poincare4DModern.Core.stage2NormalAdj_ST_zero
#print axioms Poincare4DModern.Core.stage2NormalAdj_ST_contDiffOn
#print axioms Poincare4DModern.Core.stage2NormalAdj_ST_norm_le_one
#print axioms Poincare4DModern.Core.stage2NormalAdj_ST_bijective_fderiv
#print axioms Poincare4DModern.Core.stage2NormalAdj_ST_injOn
#print axioms Poincare4DModern.Core.SmoothCap4D.exists_collar_disjoint_normal_radius_ST
#print axioms Poincare4DModern.Core.stage2NormalAdj_ST_norm_le_128_mul
#print axioms Poincare4DModern.Core.normalSquash_ST_lt_two_mul_of_le_two
#print axioms Poincare4DModern.Core.stage2CollarH_ST_torus_prop_cap
#print axioms Poincare4DModern.Core.extend_cap_across_torus_collar_ST

-- OAI_SwarmTower_DualExterior4D.lean
#print axioms Poincare4DModern.Core.P1BGeometricHandoffV3.exists_parallelMeridianExteriorFills_retained_ST
#print axioms Poincare4DModern.Core.V3BalancedCoreCaps_v2.exists_dualExteriorOpenRoom_ST

-- OAI_SwarmTower_KinkyOutlet4D.lean
#print axioms Poincare4DModern.Core.V3BalancedCoreCaps_v2.cap_transverse_tripleFree_ST
#print axioms Poincare4DModern.Core.exists_kinkyOutletStage_ST

-- OAI_SwarmTower_Level4Graft4D.lean
#print axioms Poincare4DModern.Core.exists_swarm_level4_graft_chart

-- OAI_SwarmTower_RouteB4D.lean
#print axioms Poincare4DModern.Core.swarm_inward_neighborhood_avoiding
#print axioms Poincare4DModern.Core.SwarmRouteBLocalPreparation.near_clear
#print axioms Poincare4DModern.Core.SwarmRouteBLocalPreparation.exists_inward_fixedCollar
#print axioms Poincare4DModern.Core.SwarmRouteBLocalPreparation.carrier_compact
#print axioms Poincare4DModern.Core.SwarmRouteBLocalPreparation.carrier_sub
#print axioms Poincare4DModern.Core.swarm_routeB_assembly_of_prepared_carriers
#print axioms Poincare4DModern.Core.exists_threeLevel_collaredTower_chart_of_V3BalancedCoreCaps_v2_ST
#print axioms Poincare4DModern.Core.exists_secondLayer_controlledFills_v2_ST
#print axioms Poincare4DModern.Core.swarm_level4_resolve_puncturedDual_ST
#print axioms Poincare4DModern.Core.continuous_swarmBoundaryUnit
#print axioms Poincare4DModern.Core.exists_secondLayer_controlledFills_of_threeLevel_v2_ST
#print axioms Poincare4DModern.Core.swarm_level4_secondGauge_cancels_all_frames

-- OAI_SwarmTower_Stage2CollarGlue4D.lean
#print axioms Poincare4DModern.Core.turnBridgeShifted_ST_contDiff
#print axioms Poincare4DModern.Core.turnBridgeShifted_ST_hasDerivAt
#print axioms Poincare4DModern.Core.turnBridgeShifted_ST_deriv_pos
#print axioms Poincare4DModern.Core.turnBridgeShifted_ST_add_one
#print axioms Poincare4DModern.Core.oaiCircleBridge_A9_eq_turnBridgeShifted
#print axioms Poincare4DModern.Core.bridgeUnit_ST_eq
#print axioms Poincare4DModern.Core.bridgeUnit_ST_norm
#print axioms Poincare4DModern.Core.bridgeUnit_ST_contDiffOn
#print axioms Poincare4DModern.Core.bridgeUnit_ST_fderiv_inj_orth
#print axioms Poincare4DModern.Core.exists_oaiEuc2Iso_rotation_ST
#print axioms Poincare4DModern.Core.stage2TauDenom_pos_ST
#print axioms Poincare4DModern.Core.stage2TauAmp_pos_ST
#print axioms Poincare4DModern.Core.stage2Tau_ST_contDiff
#print axioms Poincare4DModern.Core.stage2Tau_ST_at_three_quarters
#print axioms Poincare4DModern.Core.stage2Tau_ST_eq_one_sub
#print axioms Poincare4DModern.Core.stage2Tau_ST_deriv_le
#print axioms Poincare4DModern.Core.stage2Tau_ST_strictAnti
#print axioms Poincare4DModern.Core.stage2Tau_ST_nonneg
#print axioms Poincare4DModern.Core.stage2Tau_ST_le_one
#print axioms Poincare4DModern.Core.stage2Phi_ST_contDiff
#print axioms Poincare4DModern.Core.stage2Phi_ST_zero
#print axioms Poincare4DModern.Core.stage2Phi_ST_one
#print axioms Poincare4DModern.Core.exists_stage2Phi_ST_deriv_bound
#print axioms Poincare4DModern.Core.stage2Rho_ST_contDiffOn
#print axioms Poincare4DModern.Core.stage2Rho_ST_at_three_quarters
#print axioms Poincare4DModern.Core.stage2Rho_ST_eq_one_sub
#print axioms Poincare4DModern.Core.stage2Rho_ST_norm_le_one
#print axioms Poincare4DModern.Core.exists_stage2Rho_ST_strict_deriv
#print axioms Poincare4DModern.Core.stage2Rho_ST_strictAnti
#print axioms Poincare4DModern.Core.stage2Rho_ST_pos
#print axioms Poincare4DModern.Core.stage2Rho_ST_norm_lt_one
#print axioms Poincare4DModern.Core.stage2CollarDir_ST_norm
#print axioms Poincare4DModern.Core.stage2CollarCross_ST_norm
#print axioms Poincare4DModern.Core.stage2CollarCross_ST_dist_e0
#print axioms Poincare4DModern.Core.stage2CollarV_ST_norm_sq
#print axioms Poincare4DModern.Core.stage2CollarH_ST_mem_modelPuncturedTorus4D
#print axioms Poincare4DModern.Core.stage2CollarH_ST_at_seam
#print axioms Poincare4DModern.Core.stage2CollarH_ST_eq_outlet
#print axioms Poincare4DModern.Core.stage2CollarDom_ST_open
#print axioms Poincare4DModern.Core.stage2CollarH_ST_contDiffOn
#print axioms Poincare4DModern.Core.stage2CollarV_ST_norm_lt_two
#print axioms Poincare4DModern.Core.stage2CollarOpenDom_ST_open
#print axioms Poincare4DModern.Core.stage2CollarOpenDom_ST_sub
#print axioms Poincare4DModern.Core.stage2CollarH_ST_injOn
#print axioms Poincare4DModern.Core.stage2CollarH_ST_bijective_fderiv
#print axioms Poincare4DModern.Core.stage2RadMap_ST_eq_id
#print axioms Poincare4DModern.Core.stage2RadMap_ST_eq_four_thirds
#print axioms Poincare4DModern.Core.stage2RadScale_ST_ge_one
#print axioms Poincare4DModern.Core.stage2RadMap_ST_norm
#print axioms Poincare4DModern.Core.stage2RadMap_ST_contDiff
#print axioms Poincare4DModern.Core.stage2RadMap_ST_injective
#print axioms Poincare4DModern.Core.stage2RadMap_ST_bijective_fderiv
#print axioms Poincare4DModern.Core.stage2NormBridge_ST_zero
#print axioms Poincare4DModern.Core.stage2NormBridge_ST_eq_adj
#print axioms Poincare4DModern.Core.stage2NormBridge_ST_eq_in
#print axioms Poincare4DModern.Core.stage2NormBridge_ST_contDiffOn
#print axioms Poincare4DModern.Core.stage2NormBridge_ST_norm_le_one
#print axioms Poincare4DModern.Core.stage2NormBridge_ST_bijective_fderiv
#print axioms Poincare4DModern.Core.IntrinsicStageAtlas_ST.isOpen_openDomain
#print axioms Poincare4DModern.Core.IntrinsicStageAtlas_ST.zeroSection_sub_openDomain
#print axioms Poincare4DModern.Core.IntrinsicStageAtlas_ST.local_cont_and_inj
#print axioms Poincare4DModern.Core.IntrinsicStageAtlas_ST.exists_injOn_thickened_surface_ST
#print axioms Poincare4DModern.Core.pullback_by_oai_framedSurface_ST
#print axioms Poincare4DModern.Core.atlas_outletChart_eventuallyEq_collarH_ST
#print axioms Poincare4DModern.Core.exists_stage2_atlas_ST

-- OAI_SwarmTower_StandardBodyTower4D.lean
#print axioms Poincare4DModern.Core.contDiff_bendFactor_ST
#print axioms Poincare4DModern.Core.bendFactor_ST_bounds
#print axioms Poincare4DModern.Core.bendFactor_ST_pos
#print axioms Poincare4DModern.Core.bendFactor_ST_eq_one
#print axioms Poincare4DModern.Core.bendFactor_ST_eq_three_quarters
#print axioms Poincare4DModern.Core.bendNormalInv_left_ST
#print axioms Poincare4DModern.Core.bendNormalInv_right_ST
#print axioms Poincare4DModern.Core.contDiff_bendNormal_ST
#print axioms Poincare4DModern.Core.contDiff_bendNormalInv_ST
#print axioms Poincare4DModern.Core.isDiffeomorphism_bendNormal_ST
#print axioms Poincare4DModern.Core.bendNormal_ST_eq_id
#print axioms Poincare4DModern.Core.bendNormal_ST_germ
#print axioms Poincare4DModern.Core.bendNormal_ST_norm_fst_lt_one
#print axioms Poincare4DModern.Core.ofMultiPuncturedBase_baseMap_eq_on_collar_ST
#print axioms Poincare4DModern.Core.contDiff_squeezeFactorOuter_ST
#print axioms Poincare4DModern.Core.squeezeFactorOuter_ST_pos
#print axioms Poincare4DModern.Core.squeezeFactorOuter_ST_eq_s_of_le
#print axioms Poincare4DModern.Core.squeezeFactorOuter_ST_eq_one_of_ge
#print axioms Poincare4DModern.Core.contDiff_squeezeNormalOuter_ST
#print axioms Poincare4DModern.Core.contDiff_squeezeNormalOuterInv_ST
#print axioms Poincare4DModern.Core.squeezeNormalOuterInv_left_ST
#print axioms Poincare4DModern.Core.squeezeNormalOuterInv_right_ST
#print axioms Poincare4DModern.Core.isDiffeomorphism_squeezeNormalOuter_ST
#print axioms Poincare4DModern.Core.squeezeNormalOuter_ST_sameBoundaryGerm
#print axioms Poincare4DModern.Core.affPunctureMap_ST_contDiff
#print axioms Poincare4DModern.Core.affPunctureInv_ST_contDiff
#print axioms Poincare4DModern.Core.affPunctureDiffeo_ST_bijective_fderiv
#print axioms Poincare4DModern.Core.exists_std_genus_surface_and_caps_ST
#print axioms Poincare4DModern.Core.diffeoOn_and_box_of_contDiff_bij_inj_ST
#print axioms Poincare4DModern.Core.exists_normal_radius_disj_compact_ST
#print axioms Poincare4DModern.Core.exists_annular_box_of_eventuallyEq_attachingCircle_ST
#print axioms Poincare4DModern.Core.oaiHandleSites_scaled_A9_congr
#print axioms Poincare4DModern.Core.exists_box_sub_open_of_zeroSlice_ST
#print axioms Poincare4DModern.Core.exists_two_normal_radii_disj_compact_ST
#print axioms Poincare4DModern.Core.stage2CollarH_ST_torus_prop_closed_ST
#print axioms Poincare4DModern.Core.exists_std_uncapped_stage_box_ST
#print axioms Poincare4DModern.Core.framedCircle_ext_ST
#print axioms Poincare4DModern.Core.towerMapOnConvexOpen_ST_support
#print axioms Poincare4DModern.Core.towerMapOnConvexOpen_ST_attachingChart
#print axioms Poincare4DModern.Core.towerMapOnConvexOpen_ST_interiorSupport
#print axioms Poincare4DModern.Core.towerMapOnConvexOpen_ST_terminalChart
#print axioms Poincare4DModern.Core.towerMapOnConvexOpen_ST_hasLevels
#print axioms Poincare4DModern.Core.towerMapOnConvexOpen_ST_admissible
#print axioms Poincare4DModern.Core.towerMapOnConvexOpen_ST_matchesTree
#print axioms Poincare4DModern.Core.exists_std_uncapped_tower_box_ST

-- OAI_SwarmP1B_Level4DualResolve4D.lean
#print axioms Poincare4DModern.Core.swarm_level4_local_resolution_family
#print axioms Poincare4DModern.Core.SwarmLevel4SlitCharts.exists_small_scale
#print axioms Poincare4DModern.Core.SwarmLevel4SlitCharts.exists_embedded_resolution
#print axioms Poincare4DModern.Core.swarm_level4_frameTransition_mul
#print axioms Poincare4DModern.Core.swarm_level4_cancel_actual_transition
#print axioms Poincare4DModern.Core.swarm_level4_cancel_manifold_collar_transition
#print axioms Poincare4DModern.Core.swarm_level4_hasNullFrameLoop_of_blockTransition
#print axioms Poincare4DModern.Core.swarm_level4_dual_double_avoids_root
#print axioms Poincare4DModern.Core.swarm_level4_v2_capFrame_locallyFinite
#print axioms Poincare4DModern.Core.swarm_level4_dual_surgeryRoom
#print axioms Poincare4DModern.Core.swarm_level4_dual_preserves_hit
#print axioms Poincare4DModern.Core.swarm_level4_exists_puncturedDual

-- OAI_SwarmP1B_Level4Gauge4D.lean
#print axioms Poincare4DModern.Core.swarm_level4_secondGauge
#print axioms Poincare4DModern.Core.swarm_level4_secondGauge_cancels_loop
#print axioms Poincare4DModern.Core.swarm_level4_secondGauge_cancels_frame
#print axioms Poincare4DModern.Core.swarm_local_resolved_cap
#print axioms Poincare4DModern.Core.swarmNormalGauge_zero
#print axioms Poincare4DModern.Core.swarmNormalGauge_norm
#print axioms Poincare4DModern.Core.swarmNormalGauge_carrier
#print axioms Poincare4DModern.Core.swarmNormalGauge_agreesNear

-- OAI_SwarmP1B_Level4Separation4D.lean
#print axioms Poincare4DModern.Core.swarm_level4_separate_rooms
#print axioms Poincare4DModern.Core.swarm_level4_resolve_outlet
#print axioms Poincare4DModern.Core.swarm_level4_stage_freeOutlet
#print axioms Poincare4DModern.Core.swarm_level4_separatedStages
