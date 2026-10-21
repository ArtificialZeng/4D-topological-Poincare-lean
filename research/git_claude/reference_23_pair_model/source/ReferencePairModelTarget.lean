import StandardPairModelTarget
import DifferentialGeometry.Topology.Handle.Defs

/-!
# CL-W11-REFERENCE-HANDLE-MODEL frozen target

This target normalizes the W11 standard cancelling-pair model (`e2a29097a`, proved at `0611f9a70`) to the project's
reference handle vocabulary: `ClosedCell`, `StandardHandle k l`, `attachingRegion`, `beltSphereInclusion` and
`attachingSphereInclusion` (`DifferentialGeometry/Topology/Handle/Defs.lean`).

* **CP1.** Homeomorphisms from the boxy cylinder `[0,1] × D²` and from the cone `cone3` onto the reference closed
  3-cell. Each carries the FULL literal boundary onto the unit sphere, and carries the model's common incidence point
  (the cylinder point `(0, 0)` and the cone apex `(0, 1)`) to the declared north pole.
* **CP2.** Homeomorphisms `StandardHandle 2 3 ≃ₜ H2` and `StandardHandle 3 2 ≃ₜ H3` onto the SAME model subsets. They
  carry the exact images of the reference attaching regions, attaching spheres and belt spheres, and the reference
  incidence.
* **CP3.** The standard geometrically cancelling pair in the reference vocabulary, together with the model product
  homeomorphism and its lower-face, vertical-side and off-support laws.

All three are MODEL theorems. Placing actual belt and attaching spheres in a common regular level of W (M1/M2), and
the actual realization transfer (M3), remain OPEN and are not inputs here.
-/

noncomputable section
set_option autoImplicit false
open Set Topology Metric
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle

namespace Poincare4D.Geometric23Cancellation.ReferencePair
open Poincare4D.Geometric23Cancellation.StandardPair

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The closed cylinder factor `[0,1] × D²` of the boxy 2-handle `handle2Dom`. -/
def cyl : Set (ℝ × E2) := {x | 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ ‖x.2‖ ≤ 1}

/-- Its full literal boundary. -/
def cylBoundary : Set (ℝ × E2) := {x | x ∈ cyl ∧ (x.1 = 0 ∨ x.1 = 1 ∨ ‖x.2‖ = 1)}

/-- The declared north pole of the reference closed 3-cell. -/
def northPole : ClosedCell 3 := ⟨EuclideanSpace.single 2 1, by simp⟩

theorem cylTop_mem : ((0:ℝ), (0:E2)) ∈ cyl := ⟨le_rfl, by norm_num, by simp⟩

theorem coneApex_mem : ((0:E2), (1:ℝ)) ∈ cone3 := ⟨by norm_num, by simp⟩

/-- CP1: marked full-boundary normalization of both boxy 3-cells to the reference closed 3-cell. -/
def cp1Target : Prop :=
  (∃ f : cyl ≃ₜ ClosedCell 3,
    (∀ x : cyl, (x : ℝ × E2) ∈ cylBoundary ↔ ‖((f x : ClosedCell 3) : E3)‖ = 1) ∧
    f ⟨(0, 0), cylTop_mem⟩ = northPole) ∧
  (∃ g : cone3 ≃ₜ ClosedCell 3,
    (∀ y : cone3, (y : E2 × ℝ) ∈ cone3Boundary ↔ ‖((g y : ClosedCell 3) : E3)‖ = 1) ∧
    g ⟨(0, 1), coneApex_mem⟩ = northPole)

/-- CP2: the model handles in the reference handle vocabulary, with exact sub-object images. -/
def cp2Target : Prop :=
  ∃ (φ2 : StandardHandle 2 3 ≃ₜ H2) (φ3 : StandardHandle 3 2 ≃ₜ H3),
    ((fun p => (φ2 p : Pt)) '' DifferentialGeometry.Topology.Handle.attachingRegion 2 3 = H2 ∩ slab Base) ∧
    ((fun p => (φ2 p : Pt)) '' range (beltSphereInclusion 2 3) = StandardPair.beltSphere) ∧
    ((fun p => (φ2 p : Pt)) '' range (attachingSphereInclusion 2 3) =
      {p : Pt | ∃ u : E2, ‖u‖ = 1 ∧ p = (((3/2:ℝ) • u, 0), 0)}) ∧
    ((fun p => (φ3 p : Pt)) '' DifferentialGeometry.Topology.Handle.attachingRegion 3 2 = H3 ∩ (slab Base ∪ H2)) ∧
    ((fun p => (φ3 p : Pt)) '' range (attachingSphereInclusion 3 2) = StandardPair.attachingSphere) ∧
    ((fun p => (φ3 p : Pt)) '' range (beltSphereInclusion 3 2) =
      {p : Pt | ∃ w : E2, ‖w‖ = 1 ∧ p = ((0, (15/8:ℝ) • w), 1/4)}) ∧
    ((φ2 (closedCellCenter 2, northPole) : Pt) = incidencePoint) ∧
    ((φ3 (northPole, closedCellCenter 2) : Pt) = incidencePoint) ∧
    ((fun p => (φ2 p : Pt)) '' range (beltSphereInclusion 2 3) ∩
      (fun p => (φ3 p : Pt)) '' range (attachingSphereInclusion 3 2) = {incidencePoint})

/-- CP3: the standard geometrically cancelling pair in the reference vocabulary, with the model product. -/
def cp3Target : Prop :=
  ∃ (φ2 : StandardHandle 2 3 ≃ₜ H2) (φ3 : StandardHandle 3 2 ≃ₜ H3)
    (h : (slab Base ∪ H2 ∪ H3 : Set Pt) ≃ₜ slab Base),
    ((fun p => (φ2 p : Pt)) '' DifferentialGeometry.Topology.Handle.attachingRegion 2 3 = H2 ∩ slab Base) ∧
    ((fun p => (φ3 p : Pt)) '' DifferentialGeometry.Topology.Handle.attachingRegion 3 2 = H3 ∩ (slab Base ∪ H2)) ∧
    ((fun p => (φ2 p : Pt)) '' range (beltSphereInclusion 2 3) ∩
      (fun p => (φ3 p : Pt)) '' range (attachingSphereInclusion 3 2) = {incidencePoint}) ∧
    (∀ p : (slab Base ∪ H2 ∪ H3 : Set Pt), ((h p : Pt)).1 = (p : Pt).1) ∧
    (∀ p : (slab Base ∪ H2 ∪ H3 : Set Pt), (p : Pt).2 = -1 → (h p : Pt) = (p : Pt)) ∧
    (∀ p : (slab Base ∪ H2 ∪ H3 : Set Pt), φstd (p : Pt).1 = 0 → (h p : Pt) = (p : Pt)) ∧
    (∀ z : Base, φstd z ≠ 0 → ‖z.1‖ < 2 ∧ ‖z.2‖ < 2)

end Poincare4D.Geometric23Cancellation.ReferencePair

#print Poincare4D.Geometric23Cancellation.ReferencePair.cp1Target
#print Poincare4D.Geometric23Cancellation.ReferencePair.cp2Target
#print Poincare4D.Geometric23Cancellation.ReferencePair.cp3Target
