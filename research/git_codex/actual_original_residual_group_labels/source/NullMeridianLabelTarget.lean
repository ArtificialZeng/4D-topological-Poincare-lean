import SimplyConnectedSourceComparison

noncomputable section
set_option autoImplicit false
open Topology

namespace Poincare4D.ActualOriginalResidualGroupLabels
open WhiskeredWhitney
universe u v w

/-- A based null mapped meridian between the two true source feet leaves the
actual whiskered label unchanged for any chosen source approaches. -/
def nullMeridianLabelTarget : Prop :=
  ∀ (X : Type u) (Y : Type v) (V : Type w)
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace V]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (f : C(X,V)) (g : C(Y,V)) (W : SheetWhiskers f g)
    (aL aU : X) (b : Y) (hL : f aL=g b) (hU : f aU=g b) (P : Path aL aU),
    ((P.map f.continuous).cast rfl (hL.trans hU.symm)).Homotopic (Path.refl (f aL)) →
    ∀ (pL : Path W.leftAnchor aL) (pU : Path W.leftAnchor aU)
      (q : Path W.rightAnchor b),
      whiskeredIntersectionLabel W hL pL q = whiskeredIntersectionLabel W hU pU q

end Poincare4D.ActualOriginalResidualGroupLabels
#print axioms Poincare4D.ActualOriginalResidualGroupLabels.nullMeridianLabelTarget
