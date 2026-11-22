import I5XCollarDegenerate
import Mathlib.Analysis.Convex.Contractible

noncomputable section
set_option autoImplicit false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap FundamentalGroupoid

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

abbrev WitnessHyperplane := LinearMap.ker (witnessCoord 0).toLinearMap

def witnessFrontierPoint (v : WitnessHyperplane) (s : unitInterval) :
    frontier witnessTail :=
  ⟨witnessPoint (v.val, s), by
    rw [neat_frontier_eq boundaryWitnessNeat]
    exact v.property⟩

def witnessFrontierHomeomorph : frontier witnessTail ≃ₜ (WitnessHyperplane × unitInterval) where
  toFun x := (⟨x.val.val.1, boundaryWitnessNeat.frontier_subset x.property⟩, x.val.val.2)
  invFun y := witnessFrontierPoint y.1 y.2
  left_inv x := rfl
  right_inv y := rfl
  continuous_toFun :=
    (((continuous_subtype_val.comp continuous_subtype_val).fst).subtype_mk _).prodMk
      (continuous_subtype_val.comp continuous_subtype_val).snd
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact witnessPoint_smooth.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

theorem witnessFrontier_simplyConnected : SimplyConnectedSpace (frontier witnessTail) := by
  letI : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by constructor <;> norm_num⟩
  letI : ContractibleSpace (frontier witnessTail) := witnessFrontierHomeomorph.contractibleSpace
  infer_instance

def witnessSideBase (s : unitInterval) : frontier witnessTail := witnessFrontierPoint 0 s

theorem witnessSideBase_bottom : (witnessSideBase 0).val = bottom (witnessU : Set Euclidean4) 0 := rfl

theorem witnessSideBase_top : (witnessSideBase 1).val = top (witnessU : Set Euclidean4) (witnessBasePoint 0) := rfl

theorem normal_generates_of_subsingleton {A : Type*} [TopologicalSpace A] {k : ℕ}
    (base : Fin k → A) (loop : ∀ i, Path (base i) (base i))
    (h : ∀ x : A, Subsingleton (FundamentalGroup A x)) :
    I5C.GeneratesPi1Normal base loop := by
  intro x
  letI := h x
  apply top_unique
  intro g _
  rw [Subsingleton.elim g 1]
  exact Subgroup.one_mem _

private theorem map_refl_frontier (x : frontier witnessTail) :
    (Path.refl x).map continuous_subtype_val = Path.refl x.val := by
  apply Path.ext
  rfl

/-- A positive generator count, with the original basepoint on either physical
face and the contraction contained in an arbitrarily small open ball. -/
theorem witness_refl_loop_in_thin_band (s : unitInterval) (ε : ℝ) (hε : 0 < ε) :
    IsClosed witnessTail ∧ IsOpen (ball (witnessSideBase s).val ε) ∧
    I5C.GeneratesPi1Normal (fun _ : Fin 1 => witnessSideBase s)
      (fun _ => Path.refl (witnessSideBase s)) ∧
    ∃ F : (((Path.refl (witnessSideBase s)).map continuous_subtype_val)).Homotopy
      (Path.refl (witnessSideBase s).val),
      ∀ z, F z ∈ ball (witnessSideBase s).val ε := by
  rw [map_refl_frontier]
  letI := witnessFrontier_simplyConnected
  refine ⟨isClosed_le continuous_const witnessDefining_smooth.continuous, isOpen_ball,
    normal_generates_of_subsingleton _ _ (fun _ => inferInstance),
    Path.Homotopy.refl _, fun _ => mem_ball_self hε⟩

/-- Even at a bottom basepoint, a supplied contraction of the constant loop
can meet both strict sides of the frontier. -/
theorem witness_nullhomotopy_two_sided :
    ∃ F : (((Path.refl (witnessSideBase 0)).map continuous_subtype_val)).Homotopy
      (Path.refl (witnessSideBase 0).val),
      (∃ z, witnessDefining (F z) < 0) ∧ ∃ z, 0 < witnessDefining (F z) := by
  rw [map_refl_frontier]
  let a (z : unitInterval × unitInterval) : ℝ :=
    z.1.val * (1 - z.1.val) * z.2.val * (1 - z.2.val) * (2 * z.2.val - 1)
  let F : (Path.refl (witnessSideBase 0).val).Homotopy
      (Path.refl (witnessSideBase 0).val) := {
    toFun := fun z => witnessPoint (a z • witnessNormal, 0)
    continuous_toFun := by
      apply witnessPoint_smooth.continuous.comp
      refine Continuous.prodMk ?_ continuous_const
      dsimp only [a]
      fun_prop
    map_zero_left := by intro s; simp [a, witnessSideBase, witnessFrontierPoint]
    map_one_left := by intro s; simp [a, witnessSideBase, witnessFrontierPoint]
    prop' := by
      intro t u hu
      rcases (show u = 0 ∨ u = 1 from hu) with rfl | rfl <;>
        simp [a, witnessSideBase, witnessFrontierPoint] }
  let mid : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
  let low : unitInterval := ⟨1/4, by constructor <;> norm_num⟩
  let high : unitInterval := ⟨3/4, by constructor <;> norm_num⟩
  refine ⟨F, ⟨(mid,low),?_⟩, ⟨(mid,high),?_⟩⟩
  · change witnessCoord 0 (a (mid,low) • witnessNormal) < 0
    rw [map_smul, witness_normal_coord, smul_eq_mul, mul_one]
    norm_num [a,mid,low]
  · change 0 < witnessCoord 0 (a (mid,high) • witnessNormal)
    rw [map_smul, witness_normal_coord, smul_eq_mul, mul_one]
    norm_num [a,mid,high]

end Poincare4D.H1.Handle.I5X
