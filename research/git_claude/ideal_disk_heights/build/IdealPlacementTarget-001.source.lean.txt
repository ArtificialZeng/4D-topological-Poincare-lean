import IdealDiskFamilyTarget

/-!
# Ideal design P5b-1: the placement of the capsules (frozen target)

Specification `research/git_claude/ideal_path_design/SPEC.md` §4, §7. The disk of the tube `q ++ [st]` is the model
capsule placed by `placeMap q st = pathMap q ∘ outer st`, where `outer st` is the part of the step chart after the
tube chart: `stepMap st = outer st ∘ tubeChart ∘ twistH ∘ gaugeH st.s`.

* `outer st (a, z) = (a + idealShift, childA st.k + childC • (z or its conjugate))`.
* `subTorus st`: the straight solid torus `S¹ × closedBall (childA st.k) (childC · 17/64)` in the frame of the
  parent.
* `lift4 f`: the four-dimensional lift of a spatial map; the height coordinate is kept.

**`idealPlacementTarget`.**
1. `stepMap st p = outer st (tubeChart (twistH (gaugeH st.s p)))`.
2. The tubes below, seen in the capsule frame, are the design tubes:
   `placeMap q st '' coreTube st.s r = pathMap (q ++ st :: r) '' stageT`.
3. `outer st` carries the core solid torus `S¹ × closedBall 0 (17/64)`, the model capsule `spanMap '' spanDomain`
   and every `coreTube st.s r` into `subTorus st`.
4. `subTorus st` lies in the open parent tube, and the sub-solid-tori of two steps with the same valence and
   different ports are disjoint.
5. Every path map is continuous on the frame, maps the open tube into itself and is an open map on open subsets
   of the open tube.
6. The lifted capsule disk lies over the core solid torus of radius `1/4`; the lifted placement is injective on the
   lift of `outer st ⁻¹' (open tube)`; and it carries a flat lifted disk to a flat 2-cell.

Not claimed: disjointness of the placed disks, holes, nullity, the decomposition, shrinking, standardness, DET,
Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric Real
open Poincare4D.BingShrinking (IsFlatTwoCell)
open Poincare4D.BingShrinking.Whitehead (tubeChart stageT spanMap spanDomain heightLift truncDisk Ambient)
open Poincare4D.ActualDesignOpenCharts (gaugeH twistH childA childC)

/-- The part of a step chart after the tube chart: a rotation of the angle by `idealShift`, a conjugation when
the sign bit is not set, and the affine map `z ↦ childA st.k + childC • z`. -/
def outer (st : Step) (x : Real.Angle × ℂ) : Real.Angle × ℂ :=
  (x.1 + ((idealShift : ℝ) : Real.Angle),
    childA st.k + childC (n := st.n) • (if (st.s ^^ true) = true then (starRingEnd ℂ) x.2 else x.2))

/-- The placement of the capsule of the tube `q ++ [st]`. -/
def placeMap (q : List Step) (st : Step) : Real.Angle × ℂ → Real.Angle × ℂ := pathMap q ∘ outer st

/-- The sub-solid-torus of a step in the frame of its parent. -/
def subTorus (st : Step) : Set (Real.Angle × ℂ) :=
  univ ×ˢ closedBall (childA st.k) (childC (n := st.n) * (17 / 64))

/-- The four-dimensional lift of a spatial map: the height is kept. -/
def lift4 (f : Real.Angle × ℂ → Real.Angle × ℂ) (x : Ambient) : Ambient :=
  ((f (x.1, x.2.2)).1, x.2.1, (f (x.1, x.2.2)).2)

/-- **The placement of the capsules.** -/
def idealPlacementTarget : Prop :=
  (∀ (st : Step) (p : Real.Angle × ℂ), stepMap st p = outer st (tubeChart (twistH (gaugeH st.s p)))) ∧
  (∀ (q : List Step) (st : Step) (r : List Step),
    placeMap q st '' coreTube st.s r = pathMap (q ++ st :: r) '' stageT) ∧
  (∀ st : Step, outer st '' (univ ×ˢ closedBall (0 : ℂ) (17 / 64)) ⊆ subTorus st) ∧
  (∀ st : Step, outer st '' (spanMap '' spanDomain) ⊆ subTorus st) ∧
  (∀ (st : Step) (r : List Step), outer st '' coreTube st.s r ⊆ subTorus st) ∧
  (∀ st : Step, subTorus st ⊆ univ ×ˢ ball (0 : ℂ) 2) ∧
  (∀ st st' : Step, st.n = st'.n → (st.k : ℕ) ≠ (st'.k : ℕ) → Disjoint (subTorus st) (subTorus st')) ∧
  (∀ q : List Step, ContinuousOn (pathMap q) stageT ∧
    MapsTo (pathMap q) (univ ×ˢ ball (0 : ℂ) 2) (univ ×ˢ ball (0 : ℂ) 2) ∧
    ∀ B : Set (Real.Angle × ℂ), IsOpen B → B ⊆ univ ×ˢ ball (0 : ℂ) 2 → IsOpen (pathMap q '' B)) ∧
  (∀ θ : ℝ × ℝ → ℝ, heightLift θ '' truncDisk 2 ⊆
    {x : Ambient | (x.1, x.2.2) ∈ (univ : Set Real.Angle) ×ˢ closedBall (0 : ℂ) (1 / 4)}) ∧
  (∀ (q : List Step) (st : Step),
    InjOn (lift4 (placeMap q st)) {x : Ambient | outer st (x.1, x.2.2) ∈ (univ : Set Real.Angle) ×ˢ ball (0 : ℂ) 2}) ∧
  (∀ (q : List Step) (st : Step) (θ : ℝ × ℝ → ℝ), IsFlatTwoCell (heightLift θ '' truncDisk 2) →
    IsFlatTwoCell (lift4 (placeMap q st) '' (heightLift θ '' truncDisk 2)))

end Poincare4D.IdealDesign
