import Geometric23CancellationTarget
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# CX-CLAUDE-W11 frozen target, checkpoint 2: the standard geometrically cancelling 2/3 pair model

An explicit local model in `ℝ⁵ = ℝ²_a × ℝ²_c × ℝ_t`, over the base `Base = ℝ²_a × ℝ²_c`, of a 2-handle and a 3-handle
attached in standard geometrically cancelling position on top of the collar slab `Base × [-1,0]`.

* **The 2-handle `H2`.** It is the image of the boxy standard 2-handle `D² × ([0,1] × D²)` under the explicit chart
  `chart2`. Its attaching region is `S¹ × ([0,1] × D²)`, and it meets the slab exactly there, on the top face.
* **The 3-handle `H3`.** It is the image of the standard 3-handle `cone3 × D²` under `chart3`, where `cone3` is a
  compact convex 3-cell. Its attaching region is `∂cone3 × D²`, and it meets `slab ∪ H2` exactly there.
* **Belt and attaching spheres.** The belt sphere of `H2` is `chart2 '' ({0} × ∂([0,1] × D²))`. The attaching sphere
  of `H3` is `chart3 '' (∂cone3 × {0})`. They meet in exactly ONE point.
* **Transversality.** On a neighbourhood of that point in the common face `H2 ∩ H3`, a coordinate chart onto
  `ball × ball ⊂ ℝ²_a × ℝ²_c` carries the belt sphere to `{a = 0}` and the attaching sphere to `{c = 0}`. This is the
  standard transverse point.
* **Union.** `slab ∪ H2 ∪ H3 = domeRegion φstd` for an explicit continuous, nonnegative, compactly supported profile
  `φstd`. Together with checkpoint 1 (`domeAbsorptionTarget_holds`) this gives the model product.

Boundary pieces are literal inequality sets. The comparison of these boxy domains with the reference
`StandardHandle 2 3`/`StandardHandle 3 2` (convex bodies, frontier to frontier) is a separate next producer. So is the
realization transfer M3 from actual on-W handles (see REPORT.md). Nothing here is an input certificate: every clause is
a property of explicitly defined objects.
-/

noncomputable section
set_option autoImplicit false
open Set Topology Metric

namespace Poincare4D.Geometric23Cancellation.StandardPair

abbrev E2 := EuclideanSpace ℝ (Fin 2)
/-- The base `(a, c)`. -/
abbrev Base := E2 × E2
/-- Points `((a, c), t)`. -/
abbrev Pt := Base × ℝ

/-- The model 2-handle. -/
def H2 : Set Pt :=
  {p | 0 ≤ p.2 ∧ 1 ≤ ‖p.1.1‖+p.2 ∧ ‖p.1.1‖+p.2 ≤ 2 ∧ ‖p.1.2‖ ≤ 2-p.2/2}

/-- The model 3-handle. -/
def H3 : Set Pt :=
  {p | 0 ≤ p.2 ∧ ‖p.1.1‖+p.2 ≤ 1 ∧ ‖p.1.2‖ ≤ 2-p.2/2}

/-- The dome profile. -/
def φstd (z : Base) : ℝ := max 0 (min (2-‖z.1‖) (4-2*‖z.2‖))

/-- Boxy standard 2-handle `D² × ([0,1] × D²)`. -/
def handle2Dom : Set (E2 × (ℝ × E2)) :=
  {x | ‖x.1‖ ≤ 1 ∧ 0 ≤ x.2.1 ∧ x.2.1 ≤ 1 ∧ ‖x.2.2‖ ≤ 1}

/-- Its attaching region `S¹ × ([0,1] × D²)`. -/
def handle2Attach : Set (E2 × (ℝ × E2)) := {x | x ∈ handle2Dom ∧ ‖x.1‖ = 1}

/-- Its belt sphere `{0} × ∂([0,1] × D²)`. -/
def handle2Belt : Set (E2 × (ℝ × E2)) :=
  {x | x ∈ handle2Dom ∧ x.1 = 0 ∧ (x.2.1 = 0 ∨ x.2.1 = 1 ∨ ‖x.2.2‖ = 1)}

/-- The 2-handle chart. -/
def chart2 (x : E2 × (ℝ × E2)) : Pt :=
  (((1+x.2.1) • x.1, (2-(1-‖x.1‖)*(1+x.2.1)/2) • x.2.2), (1-‖x.1‖)*(1+x.2.1))

/-- The compact convex 3-cell (a cone). -/
def cone3 : Set (E2 × ℝ) := {y | 0 ≤ y.2 ∧ ‖y.1‖+y.2 ≤ 1}

/-- Its boundary sphere. -/
def cone3Boundary : Set (E2 × ℝ) := {y | y ∈ cone3 ∧ (y.2 = 0 ∨ ‖y.1‖+y.2 = 1)}

/-- Standard 3-handle `cone3 × D²`. -/
def handle3Dom : Set ((E2 × ℝ) × E2) := {x | x.1 ∈ cone3 ∧ ‖x.2‖ ≤ 1}

/-- Its attaching region `∂cone3 × D²`. -/
def handle3Attach : Set ((E2 × ℝ) × E2) := {x | x ∈ handle3Dom ∧ x.1 ∈ cone3Boundary}

/-- Its attaching sphere `∂cone3 × {0}`. -/
def handle3AttachSphere : Set ((E2 × ℝ) × E2) := {x | x.1 ∈ cone3Boundary ∧ x.2 = 0}

/-- The 3-handle chart. -/
def chart3 (x : (E2 × ℝ) × E2) : Pt := ((x.1.1, (2-x.1.2/2) • x.2), x.1.2)

/-- Belt sphere of the model 2-handle. -/
def beltSphere : Set Pt := chart2 '' handle2Belt

/-- Attaching sphere of the model 3-handle. -/
def attachingSphere : Set Pt := chart3 '' handle3AttachSphere

/-- The unique incidence point. -/
def incidencePoint : Pt := ((0, 0), 1)

/-- The neighbourhood of the incidence point in the common face. -/
def faceChartDomain : Set Pt := {p | p ∈ H2 ∩ H3 ∧ ‖p.1.1‖ < 1/2 ∧ ‖p.1.2‖ < 1/2}

/-- Frozen checkpoint-2 target: the explicit model is a standard geometrically cancelling 2/3 pair whose union with
the slab is a dome. -/
def standardCancellingPairTarget : Prop :=
  (slab Base ∪ H2 ∪ H3 = domeRegion φstd) ∧
  Continuous φstd ∧ (∀ z, 0 ≤ φstd z) ∧ (∀ z, φstd z ≠ 0 → ‖z.1‖ < 2 ∧ ‖z.2‖ < 2) ∧
  (∃ e : handle2Dom ≃ₜ H2, ∀ x, (e x : Pt) = chart2 x) ∧
  (H2 ∩ slab Base = chart2 '' handle2Attach) ∧
  (∃ e : handle3Dom ≃ₜ H3, ∀ x, (e x : Pt) = chart3 x) ∧
  (H3 ∩ (slab Base ∪ H2) = chart3 '' handle3Attach) ∧
  (beltSphere ∩ attachingSphere = {incidencePoint}) ∧
  incidencePoint ∈ faceChartDomain ∧
  (∃ κ : faceChartDomain ≃ₜ (ball (0:E2) (1/2) ×ˢ ball (0:E2) (1/2) : Set Base),
    (∀ p, (κ p : Base) = (p : Pt).1) ∧
    (∀ p : faceChartDomain, (p : Pt) ∈ beltSphere ↔ (p : Pt).1.1 = 0) ∧
    (∀ p : faceChartDomain, (p : Pt) ∈ attachingSphere ↔ (p : Pt).1.2 = 0))

end Poincare4D.Geometric23Cancellation.StandardPair

#print Poincare4D.Geometric23Cancellation.StandardPair.standardCancellingPairTarget
