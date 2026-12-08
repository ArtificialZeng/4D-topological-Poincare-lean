import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_48A_LowCoreSweepCapObstruction4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_49C_LowSweepLiftClear4D

/-! Exact retained-domain test for punctured low sweeps. A puncture
cannot hide the mandatory B-filling intersection if its missing
patch is contained in a region that the strict inner B filling
already avoids. This applies to arbitrary distributions of the
retained sweep over all Stage-2 body carriers, without any assumption
on the framing or chart location of the pushed B core. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_branch η_r1 η_body : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- The union of the regions that every actual V3 inner B filling
avoids, apart from the Stage-2 body union. -/
def cdxUltra25_protectedBInner (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Set M :=
  (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
  (⋃ m : Qv.Q.S.κ,
    (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)) ∪
  (⋃ m : Qv.Q.S.κ, (Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent) ∪
  (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)

/-- All A/B bodies, with no choice of puncture or target involved. -/
def cdxUltra25_allStage2Bodies
    (S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch) : Set M :=
  ⋃ l : Qv.Q.S.κ, ⋃ j : Fin (S1.T l).stage.toThickened.genus,
    (S2.GA l j).bodyCarrier ∪ (S2.GB l j).bodyCarrier

theorem cdxUltra25_v3_innerB_clear_protected
    {S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    (W : V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2) (m : Qv.Q.S.κ) :
    Disjoint ((W.toV2.M_B m).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < 1/2})
      (cdxUltra25_protectedBInner S1) := by
  let B := (W.toV2.M_B m).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < 1/2}
  have hB : B ⊆ Set.range (W.toV2.M_B m).disc.core := by
    rintro _ ⟨u,_,rfl⟩
    exact ⟨u,rfl⟩
  have hExact : B ⊆ SwarmV5.swarmRound2ExactDualCore Qv m (W.toV2.M_B m) :=
    hB.trans subset_union_right
  have hStage : Disjoint B (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) := by
    apply Set.disjoint_iUnion_right.mpr
    intro l
    rw [S1.stage1_thickening_eq l]
    refine ((W.toV2.hRetBase_clear_MB m l).symm.mono_left hB).union_right ?_
    exact Set.disjoint_iUnion_right.mpr fun j =>
      (W.toV2.hTor_clear_exact m l j).symm.mono_left hExact
  have hWall : Disjoint B (⋃ n : Qv.Q.S.κ,
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface n) (extra05_capAIdx Qv n)).map ∪
        Set.range (preparedCapBoundary (Qv.Q.transverseSurface n) (extra05_capBIdx Qv n)).map)) :=
    Set.disjoint_iUnion_right.mpr fun n => W.toV2.hMB_inner_clear_capBdy m n
  have hCres : Disjoint B (⋃ n : Qv.Q.S.κ,
      (Qv.Q.cornerChart n).chart.scaledEmbed '' v0ModelArchedCrescent) :=
    Set.disjoint_iUnion_right.mpr fun n => W.toV2.hMB_inner_clear_crescent m n
  have hSlab : Disjoint B (⋃ n : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv n) :=
    Set.disjoint_iUnion_right.mpr fun n => W.toV2.validMB.hInner_clear_neckSlab m n
  exact ((hStage.union_right hWall).union_right hCres).union_right hSlab

theorem cdxUltra25_v3_Bcore_clear_allStage2Bodies
    {S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    (W : V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2) (m : Qv.Q.S.κ) :
    Disjoint (Set.range (W.toV2.M_B m).disc.core) (cdxUltra25_allStage2Bodies S2) := by
  unfold cdxUltra25_allStage2Bodies
  apply Set.disjoint_iUnion_right.mpr
  intro l
  apply Set.disjoint_iUnion_right.mpr
  intro j
  obtain ⟨hA,hB⟩ := W.toV2.hS2Body_clear_exact m l j
  exact (hA.symm.mono_left subset_union_right).union_right
    (hB.symm.mono_left subset_union_right)

/-- A strict-inner B point must occur on the omitted patch of any
retained low sweep, outside all the protected Stage-1 and fixed
carriers. Neither patch position nor B filling is prescribed. -/
theorem cdxUltra25_v3_lowSweep_forced_unprotected_patch
    {S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    (W : V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2)
    (m : Qv.Q.S.κ) (α : ℝ) (D : Set Euc4)
    (hRet : (Qv.Q.cornerChart m).chart.scaledEmbed '' (cdxUltra25_lowSweepSet α \ D) ⊆
      cdxUltra25_allStage2Bodies S2) :
    ∃ u : ClosedD2, ‖(u : Euc2)‖ < 1/2 ∧
      (W.toV2.M_B m).disc.core u ∈
        (Qv.Q.cornerChart m).chart.scaledEmbed '' (cdxUltra25_lowSweepSet α ∩ D) \
          cdxUltra25_protectedBInner S1 := by
  obtain ⟨u,hu,hSweep⟩ := cdxUltra25_lowSweep_hits_validB_inner W.toV2.validMB m α
  obtain ⟨z,hz,hEq⟩ := hSweep
  change z ∈ cdxUltra25_lowSweepSet α at hz
  have hzD : z ∈ D := by
    by_contra h
    exact Set.disjoint_left.mp (cdxUltra25_v3_Bcore_clear_allStage2Bodies W m)
      ⟨u,rfl⟩ (hRet ⟨z,⟨hz,h⟩,hEq⟩)
  exact ⟨u,hu,⟨⟨z,⟨hz,hzD⟩,hEq⟩,fun h =>
    Set.disjoint_left.mp (cdxUltra25_v3_innerB_clear_protected W m) ⟨u,hu,rfl⟩ h⟩⟩

/-- Shape-independent necessary criterion on the entire omitted patch.
If it is protected by the frozen witness's own inner-B clearance,
no literal V3 witness can have the given retained sweep. -/
theorem cdxUltra25_no_v3_of_lowSweep_protected_patch
    (S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (m : Qv.Q.S.κ) (α : ℝ) (D : Set Euc4)
    (hRet : (Qv.Q.cornerChart m).chart.scaledEmbed '' (cdxUltra25_lowSweepSet α \ D) ⊆
      cdxUltra25_allStage2Bodies S2)
    (hPatch : (Qv.Q.cornerChart m).chart.scaledEmbed '' (cdxUltra25_lowSweepSet α ∩ D) ⊆
      cdxUltra25_protectedBInner S1) :
    IsEmpty (V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2) := by
  refine ⟨fun W => ?_⟩
  obtain ⟨u,_,hu⟩ := cdxUltra25_v3_lowSweep_forced_unprotected_patch W m α D hRet
  exact hu.2 (hPatch hu.1)

#print axioms cdxUltra25_v3_innerB_clear_protected
#print axioms cdxUltra25_v3_Bcore_clear_allStage2Bodies
#print axioms cdxUltra25_v3_lowSweep_forced_unprotected_patch
#print axioms cdxUltra25_no_v3_of_lowSweep_protected_patch

end Poincare4DModern.Core
