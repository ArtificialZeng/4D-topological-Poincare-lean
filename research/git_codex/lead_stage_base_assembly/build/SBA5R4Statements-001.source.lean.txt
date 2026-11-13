import SBA5R4Certified
import SBA5AssemblyR3
noncomputable section
set_option autoImplicit false
namespace Poincare4D.SBA5.R4
open FiniteBranchingPlumbingTower (LevelTree)
open SmoothStageLead ParentCollarLead

def ParentCompatibilityTargetR4 : Prop :=
  ∀ (hA1 : SBase.A1) (T : LevelTree) (m : ℕ) (s : SeamIndex T m) (P : R2.Parent s),
    ParentJunctionCertified P →
    ∃ Q : R2.ParentCharts s (R3.concreteHalves s P),
      ∀ τ j, Compat (Q.chart τ) ((baseOfA1Certified T m hA1).chart j)
end Poincare4D.SBA5.R4
