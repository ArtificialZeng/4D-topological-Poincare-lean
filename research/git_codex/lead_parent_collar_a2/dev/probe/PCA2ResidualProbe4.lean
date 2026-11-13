import PCA2MainS
namespace Poincare4D.ParentCollarLead
-- Diagnostic attempt at the one-hypothesis target, not an official module.
example (hJ : junctionSmallTarget) : pcollA2TargetR2 := by
  apply pcollA2TargetR2_of_junctionSmall hJ
  all_goals aesop (config := {maxRuleApplications := 10})
end Poincare4D.ParentCollarLead
