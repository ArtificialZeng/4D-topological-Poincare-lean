import A9XAnnulusWindow
import A9XStageWindow
import A9XFoldMarks
import GPLRow3InwardRoundingRead

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

/-- This window contains both interfaces of the original radius-`foldWidth`
rim band and fits outside the support of the separate cap-fold repair. -/
def rimWindowWidth : ℝ := 1 / 15

def foldMarked : Set CylinderSphere :=
  foldExterior ∪ sourceRadius ⁻¹' {(7 : ℝ) / 8}

variable {Q : LevelTree}
  (S : SmoothStage Q 2) (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2))
  (a : PortIndex Q 1)

def rimModel (b : Bool) : (ℝ × ℝ) → FourSpace :=
  inwardRoundingRead (R.compression a.1 a.2).phase foldWidth b

/-- Marked compression data for the original complement and its prescribed
smooth stage. Rim coordinates are read through the literal one-sided strip.
The two cap collar windows are in the strict arm of the same handle. -/
structure MarkedOneSidedCompression where
  sphere : C(CylinderSphere,Complement Q)
  fromOriginal : (R.compression a.1 a.2).sphere.HomotopyRel sphere
    (TorusCompression.piece true)
  fromRounded : (baseRounded R a).HomotopyRel sphere foldMarked
  rim_read : ∀ (b : Bool) (θ s : ℝ), |s| < rimWindowWidth →
    ∃ x : row3InwardStrip, x.val = rimModel R a b (θ,s) ∧
      sphere (compressionMeridian (Circle.exp θ) b s) = row3InwardStripMap Q a x
  rim_regular : ∀ (b : Bool) (q : ℝ × ℝ), |q.2| < rimWindowWidth →
    ContDiffAt ℝ ∞ (rimModel R a b) q ∧
      Function.Injective (fderiv ℝ (rimModel R a b) q)
  collar_read : ∀ (b : Bool) (z : ℂ), z ∈ collarWindow →
    (sphere (capCartesian b z)).val.val =
      strictNativeChart a (foldCoordinates (R.compression a.1 a.2).phase 1 z)
  collar_regular : ∀ (b : Bool) (z : ℂ), z ∈ collarWindow →
    let f := fun w : ℂ => (strictNativeChart a).symm (sphere (capCartesian b w)).val.val
    ContDiffAt ℝ ∞ f z ∧ Function.Injective (fderiv ℝ f z)
  collar_stage : ∀ (b : Bool) (z : ℂ), z ∈ collarWindow →
    letI := S.charts
    let f := fun w : ℂ => (sphere (capCartesian b w)).val
    ContMDiffAt 𝓘(ℝ,ℂ) (𝓡∂ 4) ∞ f z ∧
      Function.Injective (mfderiv 𝓘(ℝ,ℂ) (𝓡∂ 4) f z)

def pinnedOneSidedCompressionTarget : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 2), BlockPin G →
    ∃ R : Row3Output (SpinesR3Assembly.finiteSpines Q 2),
      ∀ a : PortIndex Q 1, Nonempty (MarkedOneSidedCompression G.smoothStage R a)

end Poincare4D.A9X
