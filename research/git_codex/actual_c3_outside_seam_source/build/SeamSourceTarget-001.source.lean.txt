import GlobalRoundingMain
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualC3OutsideSeamSource
open Set Metric Topology
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open FiniteKinkPorts (outerRadius)
open GlobalSelfPlumbing (normalRadius)
open ThreeStageSmoothAtlas (eArg)
open ActualOriginalC3TransverseAssembly (OriginalExpandedDisk)

def sourceBox : Set (ℝ × ℝ) := Ioo (-1/64 : ℝ) (1/64) ×ˢ Ioo (1/2 : ℝ) 1

def radius (m : ℕ) (d : ℝ) : ℝ :=
  if 0 ≤ d then outerRadius m-d else (1-d/normalRadius)*outerRadius m

def depth (m : ℕ) (r : ℝ) : ℝ :=
  if r ≤ outerRadius m then outerRadius m-r else normalRadius*(1-r/outerRadius m)

def sourceMap (m : ℕ) (x : ℝ × ℝ) : ℂ := radius m x.1 • eArg x.2

def targetSet (T : LevelTree) (w : Vertex T 2) : Set (OriginalExpandedDisk T w) :=
  {z | outerRadius (T.kinkCount 2 w)-1/64 < ‖(z:ℂ)‖ ∧
    ‖(z:ℂ)‖ < (9/8)*outerRadius (T.kinkCount 2 w) ∧ (z:ℂ).im < 0}

def seamSourceChartTarget : Prop :=
  ∀ (T : LevelTree) (w : Vertex T 2),
    ∃ ψ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w),
      ψ.source = sourceBox ∧ ψ.target = targetSet T w ∧
      (∀ x ∈ ψ.source, (ψ x : ℂ) = sourceMap (T.kinkCount 2 w) x)

end Poincare4D.ActualC3OutsideSeamSource
#print Poincare4D.ActualC3OutsideSeamSource.seamSourceChartTarget
