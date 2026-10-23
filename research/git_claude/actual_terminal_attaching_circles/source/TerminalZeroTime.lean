import TerminalZeroTimeTarget
import TerminalAttachingCircles
import Poincare4D.FiniteTubeCoreCoordinates
import Poincare4D.LocalArcProjection

/-!
# CL-ACTUAL-TERMINAL-ATTACHING-CIRCLES: second step, the exact zero-time collision

For the SAME literal terminal circle `γ` (`(γ z).val = stageBlock T N N le_rfl v (coreCircle (T.sign N v) k z)`),
root's sealed `actualProjection` at the top level is the original block core retraction at time one
(`projection_val`: `actualRay_zero`, `actualRay_local`, top `localRay = blockRay`, `blockRay (b,0) = homotopyFun (1,b)`).

For a NEGATIVE kink (`T.sign N v k = true`) this is NOT injective:
- the circle's first half is the original local center arc `oldLocalCore true t` (canonical
  `coreProjection_first_half`, with `coreCircle_eq_original`);
- its local coordinates are `shear (s,0,0)` with `s = longitudinal true t = π/2 − 1/8 + t(π + 1/4)`. For `t = 1/4` and
  `t = 1/2`, `s` lies in the middle phase `[π/2, 3π/2]`, where `shear (s,0,0) = (0,s,s)` is the corner torus
  `‖z‖ = ‖w‖ = normalRadius`;
- the ACTUAL time-one axes retraction there is exactly `0` (`polar_equal_retraction_zero`), so both parameters map to
  the same local point (`local_collision`);
- hence `actualProjection (γ (1/8)) = actualProjection (γ (1/4))`, while `1/8 ≠ 1/4` in `loopCircle`.

No circle or ray is changed and no projection-injection input is used. Positive-sign ports are NOT treated here and
remain OPEN.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualTerminalZeroTimeProof
open Set Topology Function unitInterval
open DifferentialGeometry.Topology (loopCircle)
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualFiniteStageMappingCylinder
open GlobalSelfPlumbing (normalRadius portRadius)

/-- The two local-half parameters `t = 1/4` and `t = 1/2`. -/
def tA : I := ⟨1/4, by norm_num, by norm_num⟩
def tB : I := ⟨1/2, by norm_num, by norm_num⟩

theorem longitudinal_true (t : I) :
    BoundaryPeriodicLocal.longitudinal true t = Real.pi/2 - 1/8 + (t:ℝ) * (Real.pi + 1/4) := by
  simp only [BoundaryPeriodicLocal.longitudinal, BoundaryPeriodicLocal.leftParameter,
    BoundaryPeriodicLocal.rightParameter, BoundaryPeriodicLocal.gap, ite_true, AffineMap.lineMap_apply_module,
    smul_eq_mul]
  norm_num
  ring

theorem tA_middle : Real.pi/2 ≤ BoundaryPeriodicLocal.longitudinal true tA ∧
    BoundaryPeriodicLocal.longitudinal true tA ≤ 3*Real.pi/2 := by
  rw [longitudinal_true]
  change Real.pi/2 ≤ Real.pi/2 - 1/8 + (1/4:ℝ) * (Real.pi + 1/4) ∧
    Real.pi/2 - 1/8 + (1/4:ℝ) * (Real.pi + 1/4) ≤ 3*Real.pi/2
  constructor <;> nlinarith [Real.two_le_pi, Real.pi_pos]

theorem tB_middle : Real.pi/2 ≤ BoundaryPeriodicLocal.longitudinal true tB ∧
    BoundaryPeriodicLocal.longitudinal true tB ≤ 3*Real.pi/2 := by
  rw [longitudinal_true]
  change Real.pi/2 ≤ Real.pi/2 - 1/8 + (1/2:ℝ) * (Real.pi + 1/4) ∧
    Real.pi/2 - 1/8 + (1/2:ℝ) * (Real.pi + 1/4) ≤ 3*Real.pi/2
  constructor <;> nlinarith [Real.two_le_pi, Real.pi_pos]

/-- **Negative kink, middle phase**: the original center arc point lies on the corner torus, and the ACTUAL time-one
local axes retraction sends it to `0`. -/
theorem middle_retraction_zero (t : I) (hl : Real.pi/2 ≤ BoundaryPeriodicLocal.longitudinal true t)
    (hr : BoundaryPeriodicLocal.longitudinal true t ≤ 3*Real.pi/2) :
    KinkyPlumbing.closedRealization true (by norm_num : normalRadius ≤ portRadius)
      (GlobalPlumbingRetraction.localHomotopy true (1,TwoKinkGeneratorTubes.oldLocalCore true t)) = 0 := by
  rw [TwoKinkTubeGenerators.localHomotopy_one_realization]
  have ho : KinkyPlumbing.closedRealization true (by norm_num : normalRadius ≤ portRadius)
      (TwoKinkGeneratorTubes.oldLocalCore true t) =
    BoundaryPeriodicLocal.polarMap (BoundaryPeriodicLocal.localCoordinates true
      (BoundaryPeriodicLocal.longitudinal true t,0,0)) :=
    congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph true
      (by norm_num : normalRadius ≤ portRadius)).apply_symm_apply _)
  rw [ho, TwoKinkTubeGenerators.localCoordinates_zero_true, BoundaryLocalFlowbox.shear_zero_middle hl hr]
  exact TwoKinkTubeGenerators.polar_equal_retraction_zero _

theorem local_collision :
    GlobalPlumbingRetraction.localHomotopy true (1,TwoKinkGeneratorTubes.oldLocalCore true tA) =
      GlobalPlumbingRetraction.localHomotopy true (1,TwoKinkGeneratorTubes.oldLocalCore true tB) := by
  apply (KinkyPlumbing.closedPlumbingHomeomorph true (by norm_num : normalRadius ≤ portRadius)).injective
  apply Subtype.ext
  exact (middle_retraction_zero tA tA_middle.1 tA_middle.2).trans
    (middle_retraction_zero tB tB_middle.1 tB_middle.2).symm

theorem pointA : ((1/8 : ℝ) : loopCircle) = ((((tA : ℝ))/2 : ℝ) : loopCircle) :=
  congrArg (fun x : ℝ => (x : loopCircle)) (by change (1/8:ℝ) = (1/4)/2; norm_num)

theorem pointB : ((1/4 : ℝ) : loopCircle) = ((((tB : ℝ))/2 : ℝ) : loopCircle) :=
  congrArg (fun x : ℝ => (x : loopCircle)) (by change (1/4:ℝ) = (1/2)/2; norm_num)

/-- **Block-level collision** for a negative kink: the actual time-one core retraction identifies the original
generator circle's points `1/8` and `1/4`. -/
theorem block_collision {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (hk : sign k = true) :
    FiniteKinkRetraction.homotopyFun sign (1,ExplicitFiniteGeneratorTubes.coreCircle sign k ((1/8 : ℝ) : loopCircle)) =
      FiniteKinkRetraction.homotopyFun sign (1,ExplicitFiniteGeneratorTubes.coreCircle sign k ((1/4 : ℝ) : loopCircle)) := by
  rw [ExplicitFiniteGeneratorTubes.coreCircle_eq_original, pointA, pointB,
    FiniteKinkGeneratorTubes.coreProjection_first_half, FiniteKinkGeneratorTubes.coreProjection_first_half]
  have key : ∀ b : Bool, b = true →
      GlobalPlumbingRetraction.localHomotopy b (1,TwoKinkGeneratorTubes.oldLocalCore b tA) =
        GlobalPlumbingRetraction.localHomotopy b (1,TwoKinkGeneratorTubes.oldLocalCore b tB) := by
    rintro b rfl
    exact local_collision
  exact congrArg (FiniteKinkPlumbing.localInclusion sign k) (key (sign k) hk)

variable (T : LevelTree) (N : ℕ)

/-- The zero-time value of the SAME literal circle: root's `actualProjection` at the top level is the original block
core retraction at time one. -/
theorem projection_val (v : Vertex T N) (k : Fin (T.kinkCount N v)) (γ : C(loopCircle, PositiveBoundary T N))
    (hγ : ∀ z, (γ z).val = stageBlock T N N le_rfl v (ExplicitFiniteGeneratorTubes.coreCircle (T.sign N v) k z))
    (z : loopCircle) :
    (ActualFiniteStageRays.actualProjection T N (γ z)).val =
      stageBlock T N N le_rfl v (FiniteKinkRetraction.homotopyFun (T.sign N v)
        (1,ExplicitFiniteGeneratorTubes.coreCircle (T.sign N v) k z)) := by
  classical
  have hz : γ z = ActualFiniteStageRays.indexIn T N ⟨⟨N,Nat.lt_succ_self N⟩,v⟩
      (ActualTerminalAttachingCirclesProof.localCircle T N v k z) := Subtype.ext (hγ z)
  rw [← ActualFiniteStageRays.actualRay_zero, hz, ActualFiniteStageRays.actualRay_local]
  have h : ¬ N < N := lt_irrefl N
  change stageBlock T N N _ v (ActualFiniteStageRays.localRay T N N v
    (ActualTerminalAttachingCirclesProof.localCircle T N v k z,0)) = _
  simp only [ActualFiniteStageRays.localRay,dite_eq_right h,ContinuousMap.comp_apply,ContinuousMap.coe_mk]
  change stageBlock T N N _ v (FiniteKinkRetraction.homotopyFun (T.sign N v) (unitInterval.symm 0,_)) = _
  rw [unitInterval.symm_zero]
  rfl

theorem points_ne : ((1/8 : ℝ) : loopCircle) ≠ ((1/4 : ℝ) : loopCircle) := by
  intro h
  have h' := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ)) (a := 0)
    (show (1/8:ℝ) ∈ Ico 0 (0+1) by constructor <;> norm_num)
    (show (1/4:ℝ) ∈ Ico 0 (0+1) by constructor <;> norm_num)).mp h
  norm_num at h'

/-- **The frozen second-step target**: the exact zero-time collision for negative-sign terminal ports. -/
theorem terminalZeroTimeCollisionTarget_holds : ActualTerminalZeroTimeNext.terminalZeroTimeCollisionTarget := by
  intro T N v k hk γ hγ
  have heq : ActualFiniteStageRays.actualProjection T N (γ ((1/8 : ℝ) : loopCircle)) =
      ActualFiniteStageRays.actualProjection T N (γ ((1/4 : ℝ) : loopCircle)) := by
    apply Subtype.ext
    rw [projection_val T N v k γ hγ, projection_val T N v k γ hγ]
    exact congrArg (stageBlock T N N le_rfl v) (block_collision (T.sign N v) k hk)
  exact ⟨points_ne,heq,fun hinj => points_ne (hinj heq)⟩

end Poincare4D.ActualTerminalZeroTimeProof

#print axioms Poincare4D.ActualTerminalZeroTimeProof.terminalZeroTimeCollisionTarget_holds
