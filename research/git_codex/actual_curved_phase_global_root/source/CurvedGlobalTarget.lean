import CurvedLocalMain
import CurvedCompactMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCurvedPhaseGlobalRoot
open Set Function Filter Metric Topology
open scoped ContDiff
open ActualCurvedTorusPhaseReduction ActualCurvedPhaseLocalImplicit

def phaseMap (p : Plane) : Circle × ℝ := (Circle.exp p.1,p.2)

/-- The SAME local branch, including its actual C1 and regularity output,
is the entire global phase zero set on the closed vertical interval. -/
def globalBranchControl {beta : ℂ} (L : PhaseLocalRootData beta) (delta : ℝ) : Prop :=
  0<delta ∧ delta<L.delta ∧
  ∀ epsilon : ℝ,|epsilon|<delta →
    (L.branch epsilon).1∈Ioo (Real.pi/4) (3*Real.pi/4) ∧
    (L.branch epsilon).2∈Ioo (1/4 : ℝ) (3/4) ∧
    ContDiffAt ℝ 1 L.branch epsilon ∧
    (fderiv ℝ (phaseLift beta epsilon) (L.branch epsilon)).IsInvertible ∧
    ∀ (z : Circle) (v : ℝ),v∈Icc (0 : ℝ) 2 →
      (phaseReduced beta epsilon z v=(0,0) ↔
        z=Circle.exp (L.branch epsilon).1 ∧ v=(L.branch epsilon).2)

/-- Any supplied SAME local IFT data is retained, and its delta is shrunk. -/
def curvedPhaseGlobalForLocalTarget : Prop :=
  ∀ beta : ℂ,‖beta‖=1 → beta.re=0 →
    ∀ L : PhaseLocalRootData beta,∃ delta : ℝ,globalBranchControl L delta

/-- Primitive entry: no local-root, compact-control or inverse success input. -/
def curvedPhaseGlobalPrimitiveTarget : Prop :=
  ∀ beta : ℂ,‖beta‖=1 → beta.re=0 →
    ∃ L : PhaseLocalRootData beta,∃ delta : ℝ,globalBranchControl L delta
end Poincare4D.ActualCurvedPhaseGlobalRoot
#print axioms Poincare4D.ActualCurvedPhaseGlobalRoot.curvedPhaseGlobalForLocalTarget
#print axioms Poincare4D.ActualCurvedPhaseGlobalRoot.curvedPhaseGlobalPrimitiveTarget
