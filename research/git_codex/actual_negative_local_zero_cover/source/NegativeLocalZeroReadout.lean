import NegativeLocalZeroTarget
import FullLocalArc

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
namespace Poincare4D.ActualNegativeLocalZeroCover
open Set Metric Topology unitInterval
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)
open ThreeStageSmoothAtlas
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily FIndex fSrc fMap fVal)
open ActualFullLocalArcFormula
open ActualTruncatedThirdCoreIncidence (truncC3Map truncC3Map_inr t₁)
open ActualChildBoundaryPieceCover (crossIndex)

def arcRadii (t τ : ℝ) : ℝ × ℝ :=
  ((1-t)/8+(1+t)*max (arcCoordinates true τ).1 0,
   (1-t)/8+(1+t)*max (-(arcCoordinates true τ).1) 0)

def arcPhysical (t τ : ℝ) : ℂ × ℂ :=
  ((arcRadii t τ).1 • (Circle.exp (arcCoordinates true τ).2.1 : ℂ),
   (arcRadii t τ).2 • (Circle.exp (arcCoordinates true τ).2.2 : ℂ))

/-- Literal quotient equality for a proved original physical readout. At depth zero
`crossChart_parent` uses the original seam equality, not an auxiliary track. -/
theorem original_readout (T : LevelTree) (w : Vertex T 2)
    (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true)
    (c : LCentre T w) (t : I) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) (1/2)) (ht : (t : ℝ) ≤ t₁)
    (q : ℂ × ℂ) (hq : q.1.im ≤ 0) (hrealq : crossParent true q = arcPhysical (t : ℝ) τ)
    (hm : q ∈ fSrc T (T.children 1 w).1 (crossIndex T w c)) :
    fMap T (T.children 1 w).1 (crossIndex T w c) ⟨q, hm⟩ =
      truncC3Map T w (Sum.inr ⟨(t,
        (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm (τ : loopCircle)), ht⟩) := by
  let D := lcData c
  apply Subtype.ext
  apply Subtype.ext
  change crossChart D ⟨q, hm⟩ = fVal T (T.children 1 w).1 (truncC3Map T w _)
  rw [truncC3Map_inr, crossChart_parent D _ hq]
  obtain ⟨hmem, hform⟩ := D.form
    ⟨((q.1.re, q.2), -q.1.im), parent_mem D hm hq⟩
  rw [hform]
  obtain ⟨p, hp, hreal⟩ := fullLocalArcTarget_holds T w τ hτ t
  rw [hp]
  apply congrArg (blockIn T 1 (T.children 1 w).1)
  apply congrArg (FiniteKinkPlumbing.localInclusion (T.sign 1 (T.children 1 w).1) (T.children 1 w).2)
  apply (KinkyPlumbing.closedPlumbingHomeomorph (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)
    (by norm_num : normalRadius ≤ portRadius)).injective
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  change crossParent (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) q =
    KinkyPlumbing.closedRealization (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)
      (by norm_num : normalRadius ≤ portRadius) p
  have he : crossParent (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) q = arcPhysical (t : ℝ) τ :=
    by rw [hk]; exact hrealq
  apply he.trans
  symm
  convert hreal using 1; simp only [hk, arcPhysical, arcRadii]
end Poincare4D.ActualNegativeLocalZeroCover
