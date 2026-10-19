import NativePhysicalEndCharts

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualBoundedEndPair

open DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open NativeCriticalAttachment ProperMorseHandleAttachment ProperMorseSlabCrossing ProperJointHandles
open CommonEndCutProducer ProperCobordism AllStrataCommonCut HCCommonEndCutContract
open ActualJointRoundingContract ActualCompactCollarScaleContract
open Poincare4D.ActualEndRoundingPatch EndLocalRounding EndRoundingSameCut

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ} {N : Set (CappedCylinder (U : Set P))}
variable {F : JointFamily U g f₀ f₁ u v N} {c η : ℝ} (A : JointRoundings F c η)

/-- The chart-side open neighbourhood of a strict-energy region point. -/
def chartCoreBottom (p : BottomAt (f₀ := f₀) (u := u) (v := v) c)
    (z : endRegion 4 (A.qB p).R₂) : Set (MorseModel 4) :=
  (F.bottom.D p.val).χ.target ∩
    {y | morseNorm 4 y ^ 2 + 2 * z.val.2 < (A.qB p).R₂ ^ 2}

theorem isOpen_chartCoreBottom (p : BottomAt (f₀ := f₀) (u := u) (v := v) c)
    (z : endRegion 4 (A.qB p).R₂) : IsOpen (chartCoreBottom A p z) := by
  refine (F.bottom.D p.val).χ.open_target.inter ?_
  have hm : Continuous (fun y : MorseModel 4 => morseNorm 4 y ^ 2 + 2 * z.val.2) := by
    have := continuous_norm.comp (PiLp.continuous_toLp (p := (2 : ENNReal))
      (β := fun _ : Fin 4 => ℝ))
    fun_prop
  exact isOpen_lt hm continuous_const

end Poincare4D.ActualBoundedEndPair
