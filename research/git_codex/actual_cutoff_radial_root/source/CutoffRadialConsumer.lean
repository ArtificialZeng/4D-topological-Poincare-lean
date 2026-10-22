import CutoffRadialRoot

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCutoffRadialRoot
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open NativeCriticalAttachment ActualJointRoundingContract

variable {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel 5) H} {f : X → ℝ} {c η : ℝ}
  {D : MorseChart 5 2 (by decide) c I f}

theorem original_rounding_expanded_consumer :
  ∀ (q : RoundingData D η) (b : ℝ), 0 < b → Ratios q b →
  ∀ (t : ℝ) (u : Neg), t ∈ Icc 0 1 → ‖u‖^2 ≤ 3*b/4 →
  ∃ w : ℝ,
    w ∈ Icc (smoothCap q.ε q.r q.δ (‖u‖^2)) (‖u‖^2+b/2) ∧
    b/5 ≤ w ∧ 0 < w ∧
    (∀ y : Pos, ‖y‖=1 →
      modelSublevelFamily (by decide : 2≤5) c q.ε q.r q.δ q.R₀ q.R₁ t
        (radialPoint u y w)=0) ∧
    (∀ w' : ℝ, w' ∈ Icc (smoothCap q.ε q.r q.δ (‖u‖^2)) (‖u‖^2+b/2) →
      (∀ y : Pos, ‖y‖=1 →
        modelSublevelFamily (by decide : 2≤5) c q.ε q.r q.δ q.R₀ q.R₁ t
          (radialPoint u y w')=0) → w'=w) ∧
    2*b < q.R₁^2 ∧
    (∀ y : Pos, ‖y‖=1 →
      morseNorm 5 (radialPoint u y w)^2 ≤ 2*b ∧
      w ≤ fderiv ℝ (modelSublevelFamily (by decide : 2≤5) c q.ε q.r q.δ q.R₀ q.R₁ t)
        (radialPoint u y w)
        (recombine (by decide : 2≤5) (0 : Neg) (posPart (by decide : 2≤5) (radialPoint u y w))) ∧
      deriv (fun s : ℝ =>
        modelSublevelFamily (by decide : 2≤5) c q.ε q.r q.δ q.R₀ q.R₁ s
          (radialPoint u y w)) t ≤ -b/8)
 := by
  exact actualCutoffRadialTarget_holds

end Poincare4D.ActualCutoffRadialRoot
