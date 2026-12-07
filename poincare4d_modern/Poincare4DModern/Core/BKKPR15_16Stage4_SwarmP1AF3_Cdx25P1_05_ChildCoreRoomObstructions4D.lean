import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_04_ChildFactoriesExactConsequences4D

/-!
# Sub2.5: exact core-room obstruction test for both frozen child packages

A circle retraction certificate on the allowed core room obstructs an
immersed cap just as it obstructs an embedded cap. The room includes the
entire prescribed attaching region and excludes every forbidden open-core
obstacle away from that region.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section DiscExtension

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}

/-- The actual parameter of the prescribed zero-normal boundary circle. -/
def cdx25p1_zeroAtt (z : BoundaryS1) : attachingRegion :=
  ⟨(boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩), z.2⟩

/-- Continuous degree-one projection of the whole proposed core room gives
an impossibility certificate for any smooth framed cap in that room. -/
theorem cdx25p1_no_cap_core_of_S1_projection
    {b : FramedDiskBoundary M K} {U : Set M}
    (ρ : C(U, BoundaryS1))
    (hρ : ∀ z : BoundaryS1, ∃ hz : b.map (cdx25p1_zeroAtt z) ∈ U,
      ρ ⟨b.map (cdx25p1_zeroAtt z), hz⟩ = z)
    (C : SmoothCap4D b) (hC : Set.range C.disc.core ⊆ U) : False := by
  let F : C(ClosedD2, U) :=
    ⟨fun u => ⟨C.disc.core u, hC ⟨u, rfl⟩⟩,
      C.disc.core.continuous.subtype_mk _⟩
  refine no_retraction_stdDisk 1 ⟨ρ.comp F, fun z => ?_⟩
  obtain ⟨hz, hEq⟩ := hρ z
  change ρ (F (boundaryS1ToD2 z)) = z
  have h : F (boundaryS1ToD2 z) = ⟨b.map (cdx25p1_zeroAtt z), hz⟩ :=
    Subtype.ext (C.disc.toFramedImmersedDisc.core_agrees_boundary z)
  rw [h, hEq]

end DiscExtension

section ChildRooms
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}


/-- Common open-core obstacle (including foreign Stage-1 extensions). -/
def cdx25p1_childCoreObstacle
    (Body : Extra05ESub25BodyData G)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : Set M :=
  (⋃ l, (S1.T l).stage.toThickened.thickening) ∪
  (⋃ y, (Body.branch y).bodyEnv) ∪
  SwarmV5Close.v5cStage1ExtObstacle S1 x.1

/-- All open core points avoid the common obstacle; attaching points are
retained explicitly, so this room does not falsely require boundary clearance. -/
theorem cdx25p1_childCore_sub_room
    (Body : Extra05ESub25BodyData G)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (C : SmoothCap4D b)
    (hS1 : ∀ l, Disjoint
      (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (S1.T l).stage.toThickened.thickening)
    (hBody : ∀ y, Disjoint
      (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (Body.branch y).bodyEnv)
    (hExt : Disjoint
      (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (SwarmV5Close.v5cStage1ExtObstacle S1 x.1)) :
    Set.range C.disc.core ⊆ (cdx25p1_childCoreObstacle Body x)ᶜ ∪ Set.range b.map := by
  rintro _ ⟨u, rfl⟩
  by_cases hu : (u : Euc 2) ∈ OpenD2
  · left
    have hm : C.disc.core u ∈
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} :=
      ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩
    show C.disc.core u ∉ cdx25p1_childCoreObstacle Body x
    intro hZ
    rcases hZ with (hZ | hZ) | hZ
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hZ
      exact Set.disjoint_left.mp (hS1 l) hm hl
    · obtain ⟨y, hy⟩ := mem_iUnion.mp hZ
      exact Set.disjoint_left.mp (hBody y) hm hy
    · exact Set.disjoint_left.mp hExt hm hZ
  · right
    have hb : (u : Euc 2) ∈ BoundaryS1 :=
      mem_sphere_zero_iff_norm.mpr
        (le_antisymm (mem_closedBall_zero_iff.mp u.2)
          (le_of_not_gt fun h => hu (mem_ball_zero_iff.mpr h)))
    let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hb⟩
    exact ⟨q, (C.disc.agrees_boundary q).symm⟩

/-- The frozen ChildB package is impossible whenever its literal allowed core
room has a degree-one circle projection on one B attaching core. -/
theorem cdx25p1_childB_empty_of_coreRoom_projection
    (Body : Extra05ESub25BodyData G)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus)
    (ρ : C(((cdx25p1_childCoreObstacle Body x)ᶜ ∪
      Set.range ((Body.branch x).bB j).map : Set M), BoundaryS1))
    (hρ : ∀ z : BoundaryS1,
      ρ ⟨((Body.branch x).bB j).map (cdx25p1_zeroAtt z),
        Or.inr ⟨cdx25p1_zeroAtt z, rfl⟩⟩ = z) :
    IsEmpty (Extra05ESub25ChildBData Body) := by
  refine ⟨fun D => ?_⟩
  exact cdx25p1_no_cap_core_of_S1_projection ρ
    (fun z => ⟨Or.inr ⟨cdx25p1_zeroAtt z, rfl⟩, hρ z⟩) (D.CB x j)
    (cdx25p1_childCore_sub_room Body x (D.CB x j)
      (D.hOpen_disj_stage1 x j) (D.hOpen_disj_body x j) (D.hOpen_disj_ext x j))

/-- For ChildA the core room is further intersected with its mandatory opposite
cap carrier. A degree-one projection on this smaller room already obstructs
the whole A package. -/
theorem cdx25p1_childA_empty_of_coreRoom_projection
    (Body : Extra05ESub25BodyData G)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus)
    (U : Set M)
    (hU : let y := (Body.branch x).target j
      let l := r2bChildATargetLabel sep y
      ((cdx25p1_childCoreObstacle Body x)ᶜ ∪ Set.range ((Body.branch x).bA j).map) ∩
        (if y.2.1.isRight then Set.range (sep.M_A1 l).disc.framing
         else Set.range (sep.M_B1 l).disc.framing) ⊆ U)
    (ρ : C(U, BoundaryS1))
    (hρ : ∀ z : BoundaryS1, ∃ hz : ((Body.branch x).bA j).map (cdx25p1_zeroAtt z) ∈ U,
      ρ ⟨((Body.branch x).bA j).map (cdx25p1_zeroAtt z), hz⟩ = z) :
    IsEmpty (Extra05ESub25ChildAData Body) := by
  refine ⟨fun D => ?_⟩
  apply cdx25p1_no_cap_core_of_S1_projection ρ hρ (D.CA x j)
  intro z hz
  apply hU
  exact ⟨cdx25p1_childCore_sub_room Body x (D.CA x j)
      (D.hOpen_disj_stage1 x j) (D.hOpen_disj_body x j) (D.hOpen_disj_ext x j) hz,
    D.hSub_Mcap x j ((D.CA x j).disc.toFramedImmersedDisc.range_core_subset hz)⟩

end ChildRooms

section ExactBObstruction

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
  (hLift : SwarmCliffordModelLiftEq_v5 Qv)
  (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
  (outCaps : Sub24OutwardCaps Qv hLift)
  (probe : Sub24ForeignBaseProbe Qv hLift)
  {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
  (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
  (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
  (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
  (hClear : P1AStage4Stage1Clear ε
    (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
  (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
  (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
  (Sel : Extra05EPunctureSelection G)
  (Body : Extra05ESub25BodyData G)

include hFull probe hε hεA hClear Sel

/-- An actual admissible input carrying the above projection refutes the
unmodified global ChildB factory. No compactness or embeddedness assumption
on a proposed cap is needed for this obstruction. -/
theorem cdx25p1_childBFactory_obstruction_of_coreRoom_projection
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus)
    (ρ : C(((cdx25p1_childCoreObstacle Body x)ᶜ ∪
      Set.range ((Body.branch x).bB j).map : Set M), BoundaryS1))
    (hρ : ∀ z : BoundaryS1,
      ρ ⟨((Body.branch x).bB j).map (cdx25p1_zeroAtt z),
        Or.inr ⟨cdx25p1_zeroAtt z, rfl⟩⟩ = z) :
    ¬ Extra05ESub25_ChildBCapFactory := by
  intro hP3
  obtain ⟨D⟩ := hP3 η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel Body
  exact (cdx25p1_childB_empty_of_coreRoom_projection Body x j ρ hρ).false D

end ExactBObstruction

#print axioms cdx25p1_zeroAtt
#print axioms cdx25p1_no_cap_core_of_S1_projection
#print axioms cdx25p1_childCoreObstacle
#print axioms cdx25p1_childCore_sub_room
#print axioms cdx25p1_childB_empty_of_coreRoom_projection
#print axioms cdx25p1_childA_empty_of_coreRoom_projection
#print axioms cdx25p1_childBFactory_obstruction_of_coreRoom_projection

end Poincare4DModern.Core
