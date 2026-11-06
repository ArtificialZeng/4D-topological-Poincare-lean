import TrackedWhiskerTarget

noncomputable section
set_option autoImplicit false
open Topology unitInterval

namespace Poincare4D.ActualOriginalRepairedSphereLedger
open WhiskeredWhitney
open ActualOriginalResidualGroupLabels (retainedUnitWhiskers)
universe u v w j

/-- Transport the actual old label function across a homotopy that fixes the
reserved anchor and all mixed feet, with the same paired source values. -/
def repairedWhiskerTarget : Prop :=
  ∀ (A : Type u) (B : Type v) (X : Type w) (ι : Type j)
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
    [SimplyConnectedSpace A] [SimplyConnectedSpace B]
    (S S' : C(A,X)) (f : C(B,X))
    (E : ι ≃ {p : A × B // S p.1 = f p.2})
    (E' : ι ≃ {p : A × B // S' p.1 = f p.2}),
    (∀ i, (E' i).val = (E i).val) →
    ∀ (qUnit : A) (y0 : B) (hu : S qUnit = f y0) (hu' : S' qUnit = f y0)
      (H : C(unitInterval × A,X)),
    (∀ a, H (0,a) = S a ∧ H (1,a) = S' a) →
    (∀ t, H (t,qUnit) = S qUnit) →
    (∀ t i, H (t,(E i).val.1) = S (E i).val.1) →
    ∀ L : ι → FundamentalGroup X (f y0),
    (∀ i (p : Path qUnit (E i).val.1) (q : Path y0 (E i).val.2),
      L i = whiskeredIntersectionLabel (retainedUnitWhiskers S f qUnit y0 hu)
        (E i).property p q) →
    ∀ i (p : Path qUnit (E' i).val.1) (q : Path y0 (E' i).val.2),
      L i = whiskeredIntersectionLabel (retainedUnitWhiskers S' f qUnit y0 hu')
        (E' i).property p q

end Poincare4D.ActualOriginalRepairedSphereLedger
#print axioms Poincare4D.ActualOriginalRepairedSphereLedger.repairedWhiskerTarget
