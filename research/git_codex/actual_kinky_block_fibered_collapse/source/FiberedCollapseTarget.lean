import KinkyBlockCylinderMain
import Poincare4D.MappingCylinderHomotopy

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualKinkyBlockFiberedCollapse
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology ActualReembeddingContract
open ActualKinkyBlockMappingCylinder

/-- The SAME original block admits a fiber-preserving collapse, with the entire
corrected outer marking and original mapping-cylinder rays retained pointwise. -/
def actualFiberedCollapseTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool),
  ∃ R : C(Block sign, ActualCore sign), ∃ H : C(I × Block sign, Block sign),
    (∀ c : ActualCore sign, R c.val = c) ∧
    (∀ x, H (0,x) = x) ∧
    (∀ x, H (1,x) = (R x).val) ∧
    (∀ t (c : ActualCore sign), H (t,c.val) = c.val) ∧
    (∀ t x, R (H (t,x)) = R x) ∧
    (∀ b : PositiveBoundary sign, R b.val = blockProjection sign b) ∧
    (∀ t (b : PositiveBoundary sign) s,
      H (t,blockRay sign (b,s)) =
        blockRay sign (b,MappingCylinderHomotopy.contractionTime t s)) ∧
    (∀ t (p : FiniteKinkPorts.OuterTorus n),
      H (t,FiniteCorrectedOuterMark.correctedMark sign p) =
        FiniteCorrectedOuterMark.correctedMark sign
          (p.1,GlobalPlumbingRetraction.normalContraction t p.2))
end Poincare4D.ActualKinkyBlockFiberedCollapse
