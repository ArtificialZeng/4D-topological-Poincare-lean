import RegularBoundaryMain
import ClosedReadoutTransitions

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteBoundaryTransitions
open Set Topology Function
open scoped ContDiff
open ActualFiniteRegularBoundaryAtlas
open ActualClosedReadoutTransitionsNext (Index change)

variable {n : ℕ} {sign : Fin n → Bool}

/-- The original halfspace coordinates, viewed in the fixed real four-space. -/
def param (C : RegularChart sign) (p : C.domain) : E := raw p.val
/-- Off the actual image, the inverse has an arbitrary default only. -/
def sourceParam (C : RegularChart sign) [Nonempty C.domain] : E → C.domain := invFun (param C)
def pointMap (C : RegularChart sign) [Nonempty C.domain] (x : E) := C.map (sourceParam C x)
def targetParam (D : RegularChart sign) [Nonempty D.domain] : FiniteKinkPlumbing.Space sign → D.domain := invFun D.map

def coordChange (C D : RegularChart sign) [Nonempty C.domain] [Nonempty D.domain] (x : E) : E :=
  param D (targetParam D (pointMap C x))

def overlap (C D : RegularChart sign) [Nonempty C.domain] : Set E :=
  range (param C) ∩ pointMap C ⁻¹' range D.map

abbrev RefinementIndex (n : ℕ) := Bool × Bool × Index n

/-- Closed relative to the actual overlap, with the literal physical equality. -/
def refinement (C D : RegularChart sign) [Nonempty C.domain] [Nonempty D.domain]
    (r : RefinementIndex n) : Set E :=
  {x | x ∈ overlap C D ∧ (sourceParam C x).val ∈ C.piece r.1 ∧
    (targetParam D (pointMap C x)).val ∈ D.piece r.2.1 ∧
    D.extension r.2.1 (coordChange C D x) = change sign r.2.2 (C.extension r.1 x)}

/-- Frozen exact obligation: true coordinate changes (including corners), finite
closed relative refinement, and C∞ within each whole piece. The real boundary
cover is included to rule out an empty or purely hypothetical atlas.
This does not assert triangulability, whole Stage PS, prescribed framing or DET. -/
def boundaryTransitionsTarget : Prop :=
  regularBoundaryAtlasTarget ∧
  (∀ (n : ℕ) (sign : Fin n → Bool) (C D : RegularChart sign)
      [Nonempty C.domain] [Nonempty D.domain],
    (∀ (p : C.domain) (q : D.domain), C.map p = D.map q →
      param C p ∈ overlap C D ∧ coordChange C D (param C p) = param D q) ∧
    ContinuousOn (coordChange C D) (overlap C D) ∧
    MapsTo (coordChange C D) (overlap C D) (overlap D C) ∧
    (∀ x ∈ overlap C D, coordChange D C (coordChange C D x) = x) ∧
    Finite (RefinementIndex n) ∧
    (∀ r : RefinementIndex n, IsClosed {x : overlap C D | x.val ∈ refinement C D r}) ∧
    (⋃ r : RefinementIndex n, refinement C D r) = overlap C D ∧
    (∀ (r : RefinementIndex n) (x : E), x ∈ refinement C D r →
      ContDiffWithinAt ℝ ∞ (coordChange C D) (refinement C D r) x))
end Poincare4D.ActualFiniteBoundaryTransitions
