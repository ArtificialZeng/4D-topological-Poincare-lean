import Poincare4D.FiniteKinkCoreRange
import Poincare4D.FiniteKinkBoundaryDefs
import Poincare4D.FiniteCorrectedOuterMark
import Poincare4D.MappingCylinderHomotopy

/-! Necessary topological first leaf, not the specification or proof of
Freedman 4.4 or 5.1. The printed domain on p.379 is the CLOSURE of the
physical boundary minus the full negative face. Every carrier below is
an existing literal finite-kink quotient; no capped window is used.
Piecewise smoothness and multi-stage connecting cylinders are still absent. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualReembeddingContract
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius)

variable {n : ℕ}

abbrev Block (sign : Fin n → Bool) := FiniteKinkPlumbing.Space sign

/-- The entire actual corrected attaching solid torus. -/
def negativeFace (sign : Fin n → Bool) : Set (Block sign) :=
  range (FiniteCorrectedOuterMark.correctedMark sign)

/-- Printed p.379 overline(boundary k minus negative boundary k).
Closure is in the actual block. The physical boundary is closed. -/
def positiveBoundary (sign : Fin n → Bool) : Set (Block sign) :=
  closure (FiniteKinkBoundary.boundarySet sign \ negativeFace sign)

abbrev PositiveBoundary (sign : Fin n → Bool) := positiveBoundary sign
abbrev ActualCore (sign : Fin n → Bool) := range (FiniteKinkCore.coreDisk sign)

/-- The actual core boundary circle, with the corrected marking kept. -/
def coreBoundary (sign : Fin n → Bool) : Set (Block sign) :=
  range (fun z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius n) =>
    FiniteCorrectedOuterMark.correctedMark sign (z, GlobalPlumbingCore.normalZero))

/-- The common edge, defined by the actual physical subsets. Its identification
with the literal parameter torus is an explicit required output below. -/
def edge (sign : Fin n → Bool) : Set (PositiveBoundary sign) :=
  {a | a.val ∈ negativeFace sign}

def coreEdge (sign : Fin n → Bool) : Set (ActualCore sign) :=
  {c | c.val ∈ coreBoundary sign}

/-- Relative mapping-cylinder portion over the common edge, including its
zero end in the actual core boundary. -/
def negativeCylinder (sign : Fin n → Bool)
    (p : C(PositiveBoundary sign, ActualCore sign)) : Set (MappingCylinder p) :=
  mappingCylinderProduct p '' (edge sign ×ˢ (univ : Set I)) ∪
    mappingCylinderOriginal p '' coreEdge sign

/-- A faithful topological PREFIX of the p.379 piecewise smooth statement.
All requested identifications are outputs. No presentation is assumed. -/
structure BlockMappingCylinderPresentation (sign : Fin n → Bool) where
  projection : C(PositiveBoundary sign, ActualCore sign)
  realization : MappingCylinder projection ≃ₜ Block sign
  on_core : ∀ c : ActualCore sign, realization (mappingCylinderOriginal projection c) = c.val
  on_positive_boundary : ∀ a : PositiveBoundary sign,
    realization (MappingCylinderHomotopy.freeEnd projection a) = a.val
  corner_eq : positiveBoundary sign ∩ negativeFace sign =
    FiniteCorrectedOuterMark.correctedMark sign '' FiniteCorrectedOuterMark.torusBoundary n
  projection_edge : MapsTo projection (edge sign) (coreEdge sign)
  relative_negative_face : realization '' negativeCylinder sign projection = negativeFace sign

/-- UNPROVED target. Freezing and kernel checking this declaration does not
prove existence of a presentation. -/
def actualBlockMappingCylinderTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool), Nonempty (BlockMappingCylinderPresentation sign)

end Poincare4D.ActualReembeddingContract
