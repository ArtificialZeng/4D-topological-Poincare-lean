import EdgeCalibrationPartialTarget
import Mathlib.Analysis.Convex.Contractible

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
namespace Poincare4D.EdgeCalibration
open GlobalSelfPlumbing FramingInvariant DifferentialGeometry.Topology

theorem oneKinkCorrection_holds : oneKinkCorrectionStatement := by
  intro σ
  simp [FiniteCorrectedOuterMark.correction]

theorem oneKinkCorrectionNonzero_holds : oneKinkCorrectionNonzeroStatement := by
  intro σ
  rw [oneKinkCorrection_holds]
  split_ifs <;> norm_num

theorem normalLoopObstruction_holds : normalLoopObstructionStatement := by
  intro σ a ha har h
  have he := normalWinding_homotopic h
  rw [normalWinding_rotation,normalWinding_rotation] at he
  exact oneKinkCorrectionNonzero_holds σ he

theorem normalWinding_refl {r : ℝ} (w : PuncturedDisk r) :
    normalWinding (Path.refl w) = 0 := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  change AddCircle.windingNumber (1 : FundamentalGroup DifferentialGeometry.Topology.loopCircle _) = 0
  simp [AddCircle.windingNumber]

theorem diskExtensionObstruction_holds : diskExtensionObstructionStatement := by
  intro σ a ha har h
  obtain ⟨f,hf⟩ := h
  have hr : 0 < FiniteKinkPorts.outerRadius 1 := FiniteKinkPorts.outerRadius_pos _
  let : ContractibleSpace BaseDisk := (convex_closedBall (0 : ℂ) _).contractibleSpace
    ⟨0,by rw [mem_closedBall_zero_iff]; simpa using hr.le⟩
  let p := baseCircleLoop.map boundaryBase.continuous
  have hp := SimplyConnectedSpace.paths_homotopic p (Path.refl (boundaryBase 0))
  have hmap : (baseCircleLoop.map (f.comp boundaryBase).continuous).Homotopic
      (Path.refl ((f.comp boundaryBase) 0)) := by
    have hrefl : (Path.refl (boundaryBase 0)).map f.continuous =
        Path.refl ((f.comp boundaryBase) 0) := by ext; rfl
    simpa only [p,Path.map_map,hrefl] using hp.map f
  have he : f.comp boundaryBase = FiniteCorrectedOuterMark.normalCircle σ
      (positivePoint normalRadius a ha har) := by
    apply ContinuousMap.ext
    intro θ
    exact hf θ
  rw [he] at hmap
  have hw := normalWinding_homotopic hmap
  rw [FiniteCorrectedOuterMark.normalCircle_winding_positive,normalWinding_refl] at hw
  exact oneKinkCorrectionNonzero_holds σ hw

end Poincare4D.EdgeCalibration
