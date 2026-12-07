import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_62_RetainLiftTori4D

/-!
# Open common chart for subsequent exterior construction

After retaining a full lifted torus during surgery, the exterior
construction can use an ambient open room lying in both charts,
avoiding the actual contracted shifted-cap family, all replacement
supports, the private source guard, and any supplied closed obstacle
already disjoint from the torus.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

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

def cdxUltra3A_shiftedCaps (L : CdxUltra3AGraftReadyLifts P0)
    (h : CdxUltra3AHandleIdx S0)
    (O : RouteB07C1OutletsPkg (L.B h) (cdxS1_outPriv L h)) : Set M :=
  ⋃ x, (O.out x).chNeg_h1.capsCarrier ∪ (O.out x).chPos_h1.capsCarrier

def cdxUltra3A_shiftedOpenCaps (L : CdxUltra3AGraftReadyLifts P0)
    (h : CdxUltra3AHandleIdx S0)
    (O : RouteB07C1OutletsPkg (L.B h) (cdxS1_outPriv L h)) : Set M :=
  ⋃ x, (O.out x).chNeg_h1.openCapsCarrier ∪ (O.out x).chPos_h1.openCapsCarrier

def cdxUltra3A_replacementSupports (L : CdxUltra3AGraftReadyLifts P0)
    (h : CdxUltra3AHandleIdx S0)
    (O : RouteB07C1OutletsPkg (L.B h) (cdxS1_outPriv L h)) : Set M :=
  ⋃ q, O.Φ_new q '' (O.stage_new q).support

theorem cdxUltra3A_shiftedCaps_compact (L : CdxUltra3AGraftReadyLifts P0)
    (h : CdxUltra3AHandleIdx S0)
    (O : RouteB07C1OutletsPkg (L.B h) (cdxS1_outPriv L h)) :
    IsCompact (cdxUltra3A_shiftedCaps L h O) :=
  isCompact_iUnion fun x =>
    (SmoothModelGrope4D.isCompact_capsCarrier (O.out x).chNeg_h1).union
      (SmoothModelGrope4D.isCompact_capsCarrier (O.out x).chPos_h1)

theorem cdxUltra3A_shiftedOpenCaps_sub (L : CdxUltra3AGraftReadyLifts P0)
    (h : CdxUltra3AHandleIdx S0)
    (O : RouteB07C1OutletsPkg (L.B h) (cdxS1_outPriv L h)) :
    cdxUltra3A_shiftedOpenCaps L h O ⊆ cdxUltra3A_shiftedCaps L h O :=
  iUnion_mono fun x => union_subset_union (step1_grope_openCaps_sub_caps (O.out x).chNeg_h1)
    (step1_grope_openCaps_sub_caps (O.out x).chPos_h1)

theorem cdxUltra3A_replacementSupports_compact (L : CdxUltra3AGraftReadyLifts P0)
    (h : CdxUltra3AHandleIdx S0)
    (O : RouteB07C1OutletsPkg (L.B h) (cdxS1_outPriv L h)) :
    IsCompact (cdxUltra3A_replacementSupports L h O) := by
  classical
  let dec := S0.dec h.1
  let i₂d := p1bStep3_dualStage2Outlet dec h.2.2.1
  have : Finite (dec.r₃ h.2.1 i₂d).Outlet := inferInstance
  have : ∀ i₃, Finite (dec.r₄ h.2.1 i₂d i₃).Outlet := fun _ => inferInstance
  have : ∀ i₃ i₄, Finite (dec.r₅ h.2.1 i₂d i₃ i₄).Outlet := fun _ _ => inferInstance
  have : Finite (CdxS1OutIdx h) := inferInstance
  exact isCompact_iUnion fun q => (O.stage_new q).compact_support.image_of_continuousOn
    ((O.hRaw_props q).2.2.2.2.2.1.continuousOn.mono (O.hRaw_props q).2.2.2.1)

theorem cdxUltra3A_replacementSupports_disjTorus (L : CdxUltra3AGraftReadyLifts P0)
    (h : CdxUltra3AHandleIdx S0)
    (O : RouteB07C1OutletsPkg (L.B h) (cdxS1_outPriv L h)) :
    Disjoint (cdxUltra3A_replacementSupports L h O) (cdxUltra3A_liftTorus L h) := by
  rw [cdxUltra3A_replacementSupports, disjoint_iUnion_left]
  intro q
  rw [disjoint_left]
  intro y hyS hyT
  have hyV := (O.hRaw_props q).2.2.2.2.2.2.2.2.1
    (image_mono (O.hRaw_props q).2.2.2.1 hyS)
  exact ((L.B h).hVroom_sub _ hyV).2
    (Or.inl (Or.inl (Or.inl (Or.inr (cdxUltra3A_liftTorus_sub L h hyT)))))

theorem cdxUltra3A_shiftedCaps_disjTorus (L : CdxUltra3AGraftReadyLifts P0)
    (h : CdxUltra3AHandleIdx S0)
    (O : RouteB07C1OutletsPkg (L.B h) (cdxS1_outPriv L h)) :
    Disjoint (cdxUltra3A_shiftedCaps L h O) (cdxUltra3A_liftTorus L h) := by
  classical
  let B := L.B h
  rw [cdxUltra3A_shiftedCaps, disjoint_iUnion_left]
  intro x
  let b_c := Sum.elim B.G_A.stage.toThickened.basisA B.G_A.stage.toThickened.basisB x
  let bN := b_c.subDisc (routeB07C1_αNeg_16 x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32
  let bP := b_c.subDisc (routeB07C1_αPos_16 x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32
  let chN := ((uniEngStageChild B.G_A x).subGrope (routeB07C1_αNeg_gb x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32).1
  let chP := ((uniEngStageChild B.G_A x).subGrope (routeB07C1_αPos_gb x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32).1
  rw [disjoint_left]
  intro y hyCap hyT
  have hyV : y ∈ B.V_room x := by
    rcases hyCap with hyN | hyP
    · by_cases hyb : y ∈ range bN.map
      · exact B.hVroom_child x (Or.inl (((uniEngStageChild B.G_A x).subGrope (routeB07C1_αNeg_gb x)
          routeB07C1_ρExt_pos routeB07C1_ρExt_le32).2.1 (SmoothModelGrope4D.bdry_subset_bodyCarrier chN hyb)))
      · exact ((O.out x).hNeg_car ⟨Or.inr hyN, hyb⟩).1.1
    · by_cases hyb : y ∈ range bP.map
      · exact B.hVroom_child x (Or.inl (((uniEngStageChild B.G_A x).subGrope (routeB07C1_αPos_gb x)
          routeB07C1_ρExt_pos routeB07C1_ρExt_le32).2.1 (SmoothModelGrope4D.bdry_subset_bodyCarrier chP hyb)))
      · exact ((O.out x).hPos_car ⟨Or.inr hyP, hyb⟩).1.1
  exact (B.hVroom_sub x hyV).2
    (Or.inl (Or.inl (Or.inl (Or.inr (cdxUltra3A_liftTorus_sub L h hyT)))))

set_option maxHeartbeats 1400000 in
/-- Choose the actual ambient exterior room **after** the common graft,
inside the overlap of both charts, avoiding all compact replacement
supports and shifted caps as well as the private source guard. -/
theorem cdxUltra3A_commonExteriorRoom (L : CdxUltra3AGraftReadyLifts P0)
    (h : CdxUltra3AHandleIdx S0)
    (O : RouteB07C1OutletsPkg (L.B h) (cdxS1_outPriv L h))
    (B : CdxS1GraftedBase L.Q.P0_thin h.1)
    (hTor : cdxUltra3A_liftTorus L h ⊆ B.T6.Φ '' B.T6.W)
    (Z : Set M) (hZcl : IsClosed Z) (hZtor : Disjoint Z (cdxUltra3A_liftTorus L h)) :
    ∃ V : Set M, IsOpen V ∧ cdxUltra3A_liftTorus L h ⊆ V ∧
      V ⊆ ((C1.T6 h.1).Φ '' (C1.T6 h.1).W ∩ B.T6.Φ '' B.T6.W) ∩ L.Q.R.U_room h ∧
      Disjoint V OG.obstacleWExt ∧
      Disjoint V (cdxUltra3A_shiftedCaps L h O ∪ cdxUltra3A_replacementSupports L h O ∪
        (C1.T6 h.1).Φ '' (L.G h.1).K_priv ∪ Z) := by
  let A := cdxUltra3A_shiftedCaps L h O ∪ cdxUltra3A_replacementSupports L h O ∪
        (C1.T6 h.1).Φ '' (L.G h.1).K_priv ∪ Z
  have hA_cl : IsClosed A :=
    (((cdxUltra3A_shiftedCaps_compact L h O).isClosed.union
      (cdxUltra3A_replacementSupports_compact L h O).isClosed).union
        ((L.G h.1).hK_cpt.image_of_continuousOn
          ((C1.T6 h.1).smooth.continuousOn.mono (L.G h.1).hK_W)).isClosed).union hZcl
  have hAtor : Disjoint A (cdxUltra3A_liftTorus L h) :=
    (((cdxUltra3A_shiftedCaps_disjTorus L h O).union_left
      (cdxUltra3A_replacementSupports_disjTorus L h O)).union_left
        (((L.B h).hS2_disj_Kpriv.mono_left (cdxUltra3A_liftTorus_sub L h)).symm)).union_left hZtor
  obtain ⟨V,hVo,hTV,hVsub⟩ := cdxUltra3A_commonTorusRoom L h B hTor
  refine ⟨V \ A, hVo.sdiff hA_cl, ?_, sdiff_subset.trans hVsub, ?_,
    disjoint_left.mpr (fun _ hy hA => hy.2 hA)⟩
  · intro y hy
    exact ⟨hTV hy,fun hA => disjoint_left.mp hAtor hA hy⟩
  · rw [disjoint_left]
    intro y hy hObs
    exact H5.U_sub_ext h.1 ((L.Q.R.hRoom_sub h) (subset_closure (hVsub hy.1).2)) hObs

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_shiftedCaps_compact
#print axioms Poincare4DModern.Core.cdxUltra3A_shiftedOpenCaps_sub
#print axioms Poincare4DModern.Core.cdxUltra3A_replacementSupports_compact
#print axioms Poincare4DModern.Core.cdxUltra3A_replacementSupports_disjTorus
#print axioms Poincare4DModern.Core.cdxUltra3A_shiftedCaps_disjTorus
#print axioms Poincare4DModern.Core.cdxUltra3A_commonExteriorRoom
