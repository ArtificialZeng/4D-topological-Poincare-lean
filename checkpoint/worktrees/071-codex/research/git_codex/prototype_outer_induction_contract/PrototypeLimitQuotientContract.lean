import WhiteheadWhSlices
import WhiteheadQuotient

/-! Exact next original prototype consumer after WhSlices 443a83ef.
This file states targets as Prop-valued definitions only; it proves none of them.
Freedman 1982 §6, printed p.409: properties (3)/(4) imply injectivity of i ∘ π
on the union of the threaded disks. The quotient below uses the existing actual
collapseMap on the existing whSpatial; no expected fibre law is assumed.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead.PrototypeLimitQuotientContract

open Set Metric Topology

/-- Same prototype spatial continuum already defined by the author, unchanged. -/
abbrev Spatial := Real.Angle × ℂ

/-- The actual existing collapse of the same spatial Whitehead continuum,
retaining the original radial coordinate. -/
def levelCollapse (x : Ambient) : Collapse whSpatial × ℝ :=
  (collapseMap whSpatial (x.1, x.2.2), x.2.1)

/-- The whole original one-disk-per-gap family, in the same parent charts. -/
def originalDisks (θ : List Bool → ℝ × ℝ → ℝ) : Set Ambient :=
  ⋃ v : List Bool, placedDisk v (θ v)

/-- CP1: certify the literal limiting spatial set, and finish the whole original
parameter disk trace equivalence (reuse the author's existing forward implication).
Compactness/nonemptiness/connectedness justify that each radial slice is ONE
actual Whitehead continuum, instead of calling arbitrary closed subsets components. -/
def LimitTraceCheckpoint : Prop :=
  IsCompact whSpatial ∧ whSpatial.Nonempty ∧ IsConnected whSpatial ∧
  ∀ (v : List Bool) (θ : ℝ × ℝ → ℝ) (p : ℝ × ℝ), p ∈ truncDisk 2 →
    (((parentLift v.length (heightLift θ p)).1,
       (parentLift v.length (heightLift θ p)).2.2) ∈ whSpatial ↔ p ∈ hatchLimitSet)

/-- CP2: the actual levelwise collapse is continuous, has exactly its original
spatial-collapse fibres, and is injective on the WHOLE union of the original
one-tag-per-gap placed disks. This is the p.409 injectivity consumer, not an
assumed quotient-identification certificate. -/
def QuotientInjectivityCheckpoint : Prop :=
  Continuous levelCollapse ∧
  (∀ x y : Ambient, levelCollapse x = levelCollapse y ↔
    x = y ∨ ((x.1, x.2.2) ∈ whSpatial ∧ (y.1, y.2.2) ∈ whSpatial ∧ x.2.1 = y.2.1)) ∧
  ∃ (W : List Bool → ℝ) (θ : List Bool → ℝ × ℝ → ℝ) (ε κ : List Bool → ℝ),
    (∀ v, 0 < ε v ∧ 0 < κ v ∧ ε v + κ v < (1 / 3 : ℝ) ^ (v.length + 1) ∧
      TaggedOutput Unit v (ε v) (κ v) (W v) (fun _ => θ v)) ∧
    (∀ v, ∀ x ∈ placedDisk v (θ v),
      x.2.1 ∈ Ioo 0 1 ∧ x ∉ middleThirdBoxes ∧ x ∉ futureUpperBoxes v) ∧
    (∀ v v' : List Bool, v ≠ v' → Disjoint (placedDisk v (θ v)) (placedDisk v' (θ v'))) ∧
    InjOn levelCollapse (originalDisks θ)

end Poincare4D.BingShrinking.Whitehead.PrototypeLimitQuotientContract
