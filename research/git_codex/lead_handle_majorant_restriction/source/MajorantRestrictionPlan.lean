import IdealHandleTargets
import IdealAmbientLocalization
import MajorantLocalization
import RelativeBing

noncomputable section
set_option autoImplicit false
namespace Poincare4D.HandleMajorantRestriction
open Set Topology
open Poincare4D.IdealWholeModel
open Poincare4D.IdealHandleModel

/-- The sole deep residual: ordinary (non-relative) manifold MSP, Freedman 7.3.
No theorem of this type is asserted in this file. -/
def OrdinaryManifoldMSP : Prop :=
  ∀ {X Y : Type} [MetricSpace X] [MetricSpace Y] [LocallyCompactSpace X]
    (q : X → Y), IsFourManifold X → IsProperMap q → IsQuotientMap q →
    MajorantNearHomeomorphismRel q ∅ →
    ∀ U : Set X, IsOpen U → q ⁻¹' (q '' U) = U →
      MajorantNearHomeomorphismRel (imageRestriction q U) ∅

/-- Topological bookkeeping does not assume MSP. -/
def RestrictionTopologyStatement : Prop :=
  ∀ {X Y : Type} [MetricSpace X] [MetricSpace Y] (q : X → Y),
    IsProperMap q → IsQuotientMap q →
    ∀ U : Set X, IsOpen U → q ⁻¹' (q '' U) = U →
      IsOpen (q '' U) ∧ IsQuotientMap (imageRestriction q U) ∧
      IsProperMap (imageRestriction q U)

/-- Controlled extension across a closed set of singleton fibres. -/
def ComplementExtensionStatement : Prop :=
  ∀ {X Y : Type} [MetricSpace X] [MetricSpace Y] (q : X → Y),
    Continuous q → IsClosedMap q → Function.Surjective q →
    ∀ A : Set X, IsClosed A →
    (∀ x ∈ A, ∀ y, q y = q x → y = x) →
    ∀ h : ↥Aᶜ ≃ₜ ↥(q '' Aᶜ),
    (∀ x : ↥Aᶜ, ∀ a ∈ A, dist (q x) (h x : Y) ≤ dist (q x) (q a) / 2) →
    ∃ H : X ≃ₜ Y,
      (∀ x : ↥Aᶜ, H x = (h x : Y)) ∧ ∀ a ∈ A, H a = q a

/-- Once ordinary ABH is known on the complement, relative ABH is elementary
controlled extension; it does not require an additional deformation theorem. -/
def RelativeRepairStatement : Prop :=
  ∀ {X Y : Type} [MetricSpace X] [MetricSpace Y] (q : X → Y),
    IsProperMap q → IsQuotientMap q →
    ∀ A : Set X, IsClosed A →
    (∀ x ∈ A, ∀ y, q y = q x → y = x) →
    MajorantNearHomeomorphismRel (imageRestriction q Aᶜ) ∅ →
      MajorantNearHomeomorphismRel q A

/-- Exact conditional endpoint; ordinary MSP is the only intended residual. -/
def RestrictionReductionStatement : Prop := OrdinaryManifoldMSP → majorantOpenRestrictionTarget

end Poincare4D.HandleMajorantRestriction
