import SBA5TopologyR2
import SBA5BaseR3

/-! Revision 3 residual: only openness and the two relative compatibility
families remain. StageBase existence, collar algebra, avoidance, boundary,
and both piece chart constructions are discharged in separate modules.
No inhabitant or new axiom is provided. No logical insufficiency claim. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.SBA5.R3
open FiniteBranchingPlumbingTower (LevelTree)
open SmoothStageLead ParentCollarLead
open R2

/-- Joint openness and relative compatibility for a CHOICE of valid leaf
witnesses. Requiring every ParentCollarR2 to satisfy these fields would be
unnecessarily strong: A3 thresholds may require a suitable profile choice.
Halves and parent-chart existence are supplied by the proved leaf transports;
no base-existence, boundary, avoidance or chart-formula input is requested. -/
def CollarResidualTargetR3 : Prop :=
  pcollCornerSmoothTarget → pcollA3OutsideTarget → pcollA3JunctionTargetR2 →
  ∀ (hA1 : SBase.A1) (T : LevelTree) (m : ℕ) (s : SeamIndex T m),
    Nonempty (Halves s) → (∀ H : Halves s, Nonempty (ParentCharts s H)) →
    ∃ (H : Halves s) (Q : ParentCharts s H) (O : CollarOpenness s H),
      (∀ τ j, Compat (Q.chart τ) ((baseOfA1Certified T m hA1).chart j)) ∧
      (∀ τ θ j, Compat (childChart s H (collarEmbedding_of_open s H O) τ θ)
        ((baseOfA1Certified T m hA1).chart j))
end Poincare4D.SBA5.R3
