import OutsideSeamAtlas

/-!
# CL-ACTUAL-LOCAL-ARC-HALF-COLLAR: frozen target

Task: integration `b44d67a3c` (`coord/lead/tasks/CL-ACTUAL-LOCAL-ARC-HALF-COLLAR/TASK.md`, `SPEC.md`). Every
earlier target and source is unchanged.

**The original local arc.** Fix a depth-2 vertex `w`, its parent `v`, the generator `k` and `negative = sign k`. On
`τ ∈ [0, 1/2]` the original single-kink periodic family is the local family at time `2τ`. Its realization
coordinates are

```
polarMap (localCoordinates negative (longitudinal negative (2τ), Re ζ, Im ζ)).
```

This expression carries four original non-smooth loci:
- the PL weight `min 1 (max 0 ((gap/2 − σ)/gap))`;
- the graph `π − t + 2 max (t − π/2) 0 − 2 max (t − 3π/2) 0` inside `negativeBaseMap`;
- the radii `normalRadius + max (±σ) 0` (concave corner);
- the `Path.trans` junctions. The junctions are NOT part of this packet.

**The regularized collar (definitions frozen here; every property is to be proved).** For inward depth `d`:
- `smoothMax d t = (t + √(t² + d²))/2`;
- `smoothGraph d t = π − t + 2 smoothMax d (t − π/2) − 2 smoothMax d (t − 3π/2)`;
- `smoothWeight d σ = 1/2 + (√((σ − gap/2)² + d²) − √((σ + gap/2)² + d²))/(2 gap)`;
- `collarRadius1 d σ = normalRadius + (σ + √(σ² + d²))/2 − d`, and `collarRadius2 d σ` the same with `−σ`.

`collarReal negative ((τ, ζ), d)` composes the regularized base map, the regularized angle map and these radii, in
polar form. At `d = 0` each regularized expression is the original one; this is to be proved, not assumed.

`collarInv negative c₁ c₂` is the explicit inverse:
- the radii give `σ = ρ₁ − ρ₂` and `d = (−2m + √(m² + 3σ²))/3`, where `m = ρ₁ + ρ₂ − 2 normalRadius`;
- the phases are read in the windows `(cᵢ − π, cᵢ + π)` through `argAt cᵢ`;
- the regularized angle and base inverses follow;
- the affine longitudinal map is inverted last.

**Frozen target (`localArcHalfCollarTarget`).** It takes only original data `T, w` and a centre
`τ₀ ∈ (0, 1/2)`, `‖ζ₀‖ < seamDelta T w`, and asks for `ε > 0`, an open `V ∋ (τ₀, ζ₀)` inside
`(0, 1/2) × ball 0 δ`, windows `c₁, c₂` and a map `C` on `V × [0, ε)` into the ORIGINAL parent block such that:
1. `C` is an open embedding into the ORIGINAL parent block, physical boundary included.
2. At every depth, `C` is the original `localInclusion` of the regularized realization `collarReal`.
3. At depth zero, `C` is the ORIGINAL `explicitAttachMap` at `circleCoordinate.symm τ` and normal
   `(normalRadius/δ)·ζ`, everywhere on `V`.
4. `C p` is a physical-boundary point iff the depth is zero. Positive depth lies in `blockInterior` and equals the
   original CP3 `localChart` at `collarReal`.
5. `collarInv` is a left inverse on the whole half-collar and is continuous on its image. On positive depth, the
   image is open and both `collarReal` and `collarInv` are `C^∞` there.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageSmoothAtlas

open Set Metric Function Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open BoundaryPeriodicLocal (gap epsilon phaseConstant leftParameter rightParameter)

/-! ### The regularized collar -/

/-- `max t 0` regularized at depth `d`. -/
def smoothMax (d t : ℝ) : ℝ := (t + Real.sqrt (t ^ 2 + d ^ 2)) / 2

/-- The original flowbox graph regularized at depth `d`. -/
def smoothGraph (d t : ℝ) : ℝ :=
  Real.pi - t + 2 * smoothMax d (t - Real.pi / 2) - 2 * smoothMax d (t - 3 * Real.pi / 2)

/-- The original PL weight regularized at depth `d`. -/
def smoothWeight (d σ : ℝ) : ℝ :=
  1 / 2 + (Real.sqrt ((σ - gap / 2) ^ 2 + d ^ 2) - Real.sqrt ((σ + gap / 2) ^ 2 + d ^ 2)) / (2 * gap)

/-- The original base map with the graph regularized at depth `d`. -/
def collarBase (negative : Bool) (d : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if negative then
    ((smoothGraph d (p.1 + p.2 / 2) - p.1 + p.2 / 2) / 2, (smoothGraph d (p.1 + p.2 / 2) + p.1 + 3 * p.2 / 2) / 2)
  else (-p.1, Real.pi / 2 + p.2 / 2)

/-- The original angle map with the weight regularized at depth `d`. -/
def collarAngle (negative : Bool) (d : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1 + epsilon negative * smoothWeight d p.1 * p.2.2,
    -epsilon negative * p.2.1 + phaseConstant negative + (1 - smoothWeight d p.1) * p.2.2)

/-- The regularized first radius. -/
def collarRadius1 (d σ : ℝ) : ℝ := normalRadius + (σ + Real.sqrt (σ ^ 2 + d ^ 2)) / 2 - d

/-- The regularized second radius. -/
def collarRadius2 (d σ : ℝ) : ℝ := normalRadius + (-σ + Real.sqrt (σ ^ 2 + d ^ 2)) / 2 - d

/-- The regularized realization of the half-collar point `((τ, ζ), d)`. -/
def collarReal (negative : Bool) (p : (ℝ × ℂ) × ℝ) : Ambient :=
  let b := collarBase negative p.2
    (AffineMap.lineMap (leftParameter negative) (rightParameter negative) (2 * p.1.1), p.1.2.re)
  let a := collarAngle negative p.2 (b.1, b.2, p.1.2.im)
  (collarRadius1 p.2 a.1 • (Circle.exp a.2.1 : ℂ), collarRadius2 p.2 a.1 • (Circle.exp a.2.2 : ℂ))

/-! ### The explicit inverse -/

/-- The argument of `z`, read in the window `(c − π, c + π]`. -/
def argAt (c : ℝ) (z : ℂ) : ℝ := c + Complex.arg (z * (Circle.exp (-c) : ℂ))

/-- From the two radii to `(σ, d)`. -/
def collarRadialInv (ρ₁ ρ₂ : ℝ) : ℝ × ℝ :=
  (ρ₁ - ρ₂, (-2 * (ρ₁ + ρ₂ - 2 * normalRadius) +
    Real.sqrt ((ρ₁ + ρ₂ - 2 * normalRadius) ^ 2 + 3 * (ρ₁ - ρ₂) ^ 2)) / 3)

/-- The regularized angle inverse. -/
def collarAngleInv (negative : Bool) (d : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1 - epsilon negative * smoothWeight d p.1 * (p.2.2 + epsilon negative * p.2.1 - phaseConstant negative),
    p.2.2 + epsilon negative * p.2.1 - phaseConstant negative)

/-- The regularized base inverse. -/
def collarBaseInv (negative : Bool) (d : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if negative then
    (p.2 - p.1 - (p.2 + p.1 - smoothGraph d (p.2 - p.1)) / 2, p.2 + p.1 - smoothGraph d (p.2 - p.1))
  else (-p.1, 2 * p.2 - Real.pi)

/-- The explicit inverse of `collarReal`, with phase windows `c₁, c₂`. -/
def collarInv (negative : Bool) (c₁ c₂ : ℝ) (x : Ambient) : (ℝ × ℂ) × ℝ :=
  let r := collarRadialInv ‖x.1‖ ‖x.2‖
  let a := collarAngleInv negative r.2 (r.1, argAt c₁ x.1, argAt c₂ x.2)
  let b := collarBaseInv negative r.2 (a.1, a.2.1)
  (((b.1 - leftParameter negative) / (rightParameter negative - leftParameter negative) / 2, ⟨b.2, a.2.2⟩), r.2)

/-! ### The frozen target -/

/-- **Target (frozen).** The original parent inward half-collar over an open piece of the local arc. -/
def localArcHalfCollarTarget : Prop :=
  ∀ (T : LevelTree) (w : Vertex T 2) (τ₀ : ℝ) (ζ₀ : ℂ), τ₀ ∈ Ioo (0 : ℝ) (1 / 2) → ‖ζ₀‖ < seamDelta T w →
    ∃ ε : ℝ, 0 < ε ∧ ∃ V : Set (ℝ × ℂ), IsOpen V ∧ (τ₀, ζ₀) ∈ V ∧
      V ⊆ Ioo (0 : ℝ) (1 / 2) ×ˢ ball (0 : ℂ) (seamDelta T w) ∧
      ∃ c₁ c₂ : ℝ, ∃ C : (V ×ˢ Ico (0 : ℝ) ε : Set ((ℝ × ℂ) × ℝ)) →
          FiniteKinkPlumbing.Space (T.sign 1 (T.children 1 w).1),
        IsOpenEmbedding C ∧
        (∀ p : (V ×ˢ Ico (0 : ℝ) ε : Set ((ℝ × ℂ) × ℝ)),
          ∃ h : collarReal (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) p ∈
              KinkyPlumbing.closedCrossSet normalRadius portRadius,
            C p = FiniteKinkPlumbing.localInclusion (T.sign 1 (T.children 1 w).1) (T.children 1 w).2
              ((KinkyPlumbing.closedPlumbingHomeomorph (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)
                (by norm_num : normalRadius ≤ portRadius)).symm ⟨_, h⟩)) ∧
        (∀ p : (V ×ˢ Ico (0 : ℝ) ε : Set ((ℝ × ℂ) × ℝ)), (p : (ℝ × ℂ) × ℝ).2 = 0 →
          ∃ a : FiniteKinkPorts.OuterTorus (T.kinkCount 2 w),
            a.1 = (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm
              (((p : (ℝ × ℂ) × ℝ).1.1 : ℝ) : loopCircle) ∧
            (a.2 : ℂ) = (normalRadius / seamDelta T w) • (p : (ℝ × ℂ) × ℝ).1.2 ∧
            C p = CoreFramedTubeBridge.explicitAttachMap (T.sign 1 (T.children 1 w).1)
              (fun _ => T.kinkCount 2 w) (T.children 1 w).2 a) ∧
        (∀ p : (V ×ˢ Ico (0 : ℝ) ε : Set ((ℝ × ℂ) × ℝ)),
          C p ∈ FiniteKinkBoundary.boundarySet (T.sign 1 (T.children 1 w).1) ↔ (p : (ℝ × ℂ) × ℝ).2 = 0) ∧
        (∀ p : (V ×ˢ Ico (0 : ℝ) ε : Set ((ℝ × ℂ) × ℝ)), 0 < (p : (ℝ × ℂ) × ℝ).2 →
          C p ∈ blockInterior (T.sign 1 (T.children 1 w).1) ∧
          ∃ h : collarReal (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) p ∈
              GlobalPlumbingInteriorCharts.localSource,
            C p = FiniteNormalGerms.localChart (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 ⟨_, h⟩) ∧
        (∀ p ∈ V ×ˢ Ico (0 : ℝ) ε,
          collarInv (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) c₁ c₂
            (collarReal (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) p) = p) ∧
        ContinuousOn (collarInv (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) c₁ c₂)
          (collarReal (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) '' (V ×ˢ Ico (0 : ℝ) ε)) ∧
        IsOpen (collarReal (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) '' (V ×ˢ Ioo (0 : ℝ) ε)) ∧
        ContDiffOn ℝ ∞ (collarReal (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)) (V ×ˢ Ioo (0 : ℝ) ε) ∧
        ContDiffOn ℝ ∞ (collarInv (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) c₁ c₂)
          (collarReal (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) '' (V ×ˢ Ioo (0 : ℝ) ε))

end Poincare4D.ThreeStageSmoothAtlas

#print Poincare4D.ThreeStageSmoothAtlas.collarReal
#print Poincare4D.ThreeStageSmoothAtlas.collarInv
#print Poincare4D.ThreeStageSmoothAtlas.localArcHalfCollarTarget
