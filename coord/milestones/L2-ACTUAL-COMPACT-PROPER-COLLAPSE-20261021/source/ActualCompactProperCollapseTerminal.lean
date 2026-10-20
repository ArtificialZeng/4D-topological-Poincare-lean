import ActualProperHalfhandleHomotopy

noncomputable section
set_option autoImplicit false
namespace Poincare4D.CompactProperCollapseAcceptance
/-- Exact full original generic-family theorem type; acceptance alias only. -/
def actualCompactProperRelativeCollapse :=
  @Poincare4D.ActualCompactProperHalfhandleHomotopy.exists_actual_compact_proper_relative_collapse
/-- Exact full jointly proper theorem type; no time-slice weakening. -/
def actualJointProper :=
  @Poincare4D.ActualCompactProperHalfhandleHomotopy.actualCollapse_isProperMap
end Poincare4D.CompactProperCollapseAcceptance
