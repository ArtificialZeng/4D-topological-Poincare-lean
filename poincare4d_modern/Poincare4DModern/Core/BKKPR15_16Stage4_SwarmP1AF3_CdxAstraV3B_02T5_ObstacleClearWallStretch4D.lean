import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02T4_StretchFullWallSegment4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_08_Stage1ClearOffsetWallBox4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02T1_ActualWallCoordinateGerms4D

/-! Ambient wall stretch relative to the Stage-1, local-fill, and round-one obstacles. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private assigned_offset_angle from Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02T1_ActualWallCoordinateGerms4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}

/-- For each small offset, the entire support of the ambient stretch is
disjoint from all the indicated obstacles. The patch has a clear annular
collar after stretching. -/
theorem cdxAstraV3B_obstacle_clear_wall_stretch
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    (hExtra : SwM1DonorSepExtra sep)
    (hRet_clear_bdy : ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) (v0AllCapBdy Qv))
    (hCorner : Pairwise fun i j : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart i).chart.imgBall (Qv.Q.cornerChart j).chart.imgBall)
    (l_y : Qv.Q.S.κ)
    {Z_extra : Set M} (hZ_cl : IsClosed Z_extra)
    (hZ_clear : Disjoint Z_extra (v6StepDKbB Qv \ swCaseAAlt08Stage1AndLocalFillObs S1)) :
    let Z := swCaseAAlt06P1WallObstacles sep ∪ (swCaseAAlt08Stage1AndLocalFillObs S1 ∪ Z_extra)
    ∃ (α_cut e_cut R L : ℝ), 0 < α_cut ∧ 0 < e_cut ∧ 1 < R ∧ R < L ∧ L < 2 ∧
      ∀ {α θ₀ e : ℝ}, 0 < α → α ≤ α_cut → e ≠ 0 → |e| ≤ min (4*α) e_cut →
        let θ := Real.arcsin (-(8*α))
        let wall := swCaseAAltRealWallChart Qv l_y θ θ₀ e
        let source (η : ℝ) (u n : Euc 2) := wall (WithLp.toLp 2 ![1+η*u 0,η*u 1,n 0,n 1])
        ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
          let B := {z:Euc4 | z 0 ∈ Ioo (1-2*η) (1+2*η) ∧ |z 1| < L ∧ |z 2| < 2*η ∧ |z 3| < 2*η}
          ∃ Φ : SmoothDiffeo4D M, Disjoint (wall '' B) Z ∧ (∀ y ∈ Z, Φ y = y) ∧
            (∀ y ∉ wall '' B, Φ y = y) ∧ MapsTo Φ (wall '' B) (wall '' B) ∧
            ∀ (u n : Euc 2), ‖u‖ ≤ 1 → ‖n‖ ≤ η →
              Φ (source η u n) = wall (WithLp.toLp 2 ![1+η*u 0,R*u 1,n 0,n 1]) ∧
              (Φ (source η u n) ∈ v6StepDKbB Qv ↔ u 0 = 0 ∧ (R*u 1)^2 + Real.sin θ^2 ≤ 1) ∧
              (1 < R*‖u‖ → Φ (source η u n) ∉ v6StepDKbB Qv) := by
  intro Z
  obtain ⟨a,ec,L,ha,ha200,hec,he8,hL,hL32,hBox⟩ :=
    swCaseAAlt08_universal_stage1_and_P1_clear_offsetWallBox
      hFull hExtra hRet_clear_bdy l_y hZ_cl hZ_clear
  let R := (1 + L)/2
  have hR : 1 < R := by dsimp only [R]; linarith
  have hRL : R < L := by dsimp only [R]; linarith
  have hL2 : L < 2 := by linarith
  refine ⟨a,ec,R,L,ha,hec,hR,hRL,hL2,?_⟩
  intro α θ₀ e hα ha' he' he θ wall source
  obtain ⟨δ,hδ,_,hClear⟩ := hBox (θ₀ := θ₀) hα ha' he
  let η₀ := min (δ/2) (1/8)
  refine ⟨η₀,lt_min (half_pos hδ) (by norm_num),?_⟩
  intro η hη hle B
  have hηδ := hle.trans (min_le_left (δ/2) (1/8))
  have hη8 := hle.trans (min_le_right (δ/2) (1/8))
  have hθ : |θ| ≤ 3/4 := (assigned_offset_angle (α := α) (by rw [abs_of_pos hα]; linarith)).1
  obtain ⟨Φ,hOff,hMaps,hPatch⟩ := cdxAstraV3B_realWall_stretch_full_segment Qv hLift hCorner l_y
    (θ₀ := θ₀) hθ he' ((he.trans (min_le_right _ _)).trans (by linarith)) hη hη8 hR hRL hL2
  have hDis : Disjoint (wall '' B) Z := by
    apply disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩
    let v : Euc 2 := WithLp.toLp 2 ![z 2,z 3]
    have hv : ‖v‖ ≤ 1 := by
      have hsq : ‖v‖^2 = z 2 ^ 2 + z 3 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v,Real.norm_eq_abs]
      have h2 : |z 2| ≤ 1/4 := by linarith [hz.2.2.1]
      have h3 : |z 3| ≤ 1/4 := by linarith [hz.2.2.2]
      have hs2 := sq_le_sq' (abs_le.mp h2).1 (abs_le.mp h2).2
      have hs3 := sq_le_sq' (abs_le.mp h3).1 (abs_le.mp h3).2
      nlinarith [norm_nonneg v]
    let n : ClosedD2 := ⟨v, mem_closedBall_zero_iff.mpr hv⟩
    have hh := (hClear (z 0) ⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩
      (z 1) (abs_le.mp hz.2.1.le) n).1
    have heq : WithLp.toLp 2 ![z 0,z 1,n.1 0,n.1 1] = z := by ext i; fin_cases i <;> rfl
    rw [heq] at hh
    exact hh
  exact ⟨Φ,hDis,fun y hy => hOff y (fun h => disjoint_left.mp hDis h hy),hOff,hMaps,hPatch⟩

#print axioms cdxAstraV3B_obstacle_clear_wall_stretch
end Poincare4DModern.Core
