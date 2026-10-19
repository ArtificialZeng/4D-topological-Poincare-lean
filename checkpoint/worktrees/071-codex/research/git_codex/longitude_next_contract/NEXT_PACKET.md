# Literal capsule boundary and global clockwise winding

This is a proposed bounded successor to Claude proof `2ffbebeb`; it changes no
existing geometry, target or project completion percentage. The consumer is the
global boundary orientation premise needed before the classical
linking/intersection correspondence can be applied to the literal original
longitude. Local determinant signs alone do not supply that premise.

## Ownership and imports

Claude owns a NEW `research/git_claude/shrinking/WhiteheadBoundaryParametrization.lean`.
Import `WhiteheadLongitudeIntersection`. The optional root helper is
`BoundaryRadialSeed.lean` in this directory; copying its four small proofs into
the new module with attribution is acceptable if importing the root object is
inconvenient. Do not edit the old coface contract or reprove the two-tip/local
derivative results. Do not claim a new framing integer from local signs.

Minimum source locations, all in Claude's shrinking directory:

- `WhiteheadSpanningDisk.lean:58`: literal `spanDomain`, `spanInner`, `spanEdge`.
- `:277` and `:316`: both directions of the boundary image statement.
- `:363`: `spanMap_image_spanEdge`.
- `:521`: `injOn_spanEdge`.
- `WhiteheadTube.lean:1563`: `mem_tubeChart_source`.
- `WhiteheadLongitudeIntersection.lean:728`: `coreQA`, `coreQB` and derivatives.
- `:807`: local piecewise orientation information already proved.

## Checkpoint 1: an actual parametrized closed boundary

Construct a HOMEOMORPHISM, not merely an existential setwise image equality:

```lean
noncomputable def coreBoundaryParam :
    Real.Angle ≃ₜ {p : ℝ × ℝ // p ∈ spanEdge}

theorem spanMap_coreBoundaryParam (u : Real.Angle) :
    spanMap (coreBoundaryParam u).val = tubeChart (u, 0)
```

No extra geometric input is permitted. Its source and target are already
nonempty: the old actual core point at `cA`, and the explicit hook tip
`(spanB + spanD, 0)`. Prove the four original formula laws, including endpoints
where the formulas coincide:

```lean
theorem coreBoundaryParam_arcI {s : ℝ}
    (h₁ : sW4 < s) (h₂ : s < sW1) :
    (coreBoundaryParam (s : Real.Angle)).val = (ΘI s, 1)

theorem coreBoundaryParam_hookA {s : ℝ}
    (h₁ : sW1 ≤ s) (h₂ : s ≤ sW2) :
    (coreBoundaryParam (s : Real.Angle)).val = coreQA s

theorem coreBoundaryParam_arcIII {s : ℝ}
    (h₁ : sW2 < s) (h₂ : s < sW3) :
    (coreBoundaryParam (s : Real.Angle)).val = (ΘIII s, -1)

theorem coreBoundaryParam_hookB {s : ℝ}
    (h₁ : sW3 ≤ s) (h₂ : s ≤ sW4 + 2 * Real.pi) :
    (coreBoundaryParam (s : Real.Angle)).val = coreQB s
```

A bounded construction: the inverse map from the edge is
`p ↦ (tubeChart.symm (spanMap p.val)).1`. The boundary image law puts it in the
original tube target. Prove its bijectivity using chart inverses and
`injOn_spanEdge`. The edge is compact, by the literal closed inequalities,
openness of the strict inequalities and the existing `spanDomain_bounds`.
Compact-to-Hausdorff then gives inverse continuity. This is a suggested proof,
not a hypothesis that the theorem may assume.

## Checkpoint 2: a GLOBAL winding witness of minus one

Let `radial p := ((p.1 - Real.pi : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I`.
The companion seed ALREADY proves that it never vanishes on the literal edge.
Provide a continuous real lift with its actual one-period increment:

```lean
theorem exists_clockwise_boundary_lift :
    ∃ β : ℝ → ℝ, Continuous β ∧
      (∀ s : ℝ,
        (β s : Real.Angle) =
          (Complex.arg
            (radial (coreBoundaryParam (s : Real.Angle)).val) : Real.Angle)) ∧
      (∀ s : ℝ, β (s + 2 * Real.pi) = β s - 2 * Real.pi)
```

Here `radial` must mean the literal displayed coordinate above. A new `degree`
definition assigned the constant `-1` is not a proof. Nor may the decrement be
an extra input. The actual four source pieces, their endpoint matching, and the
fact the center `(pi,0)` lies inside the capsule must establish the decrement.
An explicit lift on `[sW4,sW4+2*pi]` followed by its periodic extension, or a
correct existing covering-space lift API plus an actual increment computation,
is acceptable. Derivative statements at the two crossings do not replace this
global obligation. If only checkpoint 1 closes, hand it off and report the exact
remaining lift calculation, without repeating local signs.

## What this packet does and does not discharge

It produces a real boundary parametrization and a global clockwise winding
certificate. It DOES NOT itself prove singular-chain degree, the classical
linking/intersection theorem, `fr = -2`, actual-coface `fr = 0`, a corrected
framed coface identification, arbitrary Casson standardness, DET or Poincare.
Those remain named later consumers; neither the original target nor the
auxiliary tube is changed by this task.

Official Lean 4.35 compilation, exact terminal types, standard-three axiom
outputs, proof SHA and handoff are required. Continue between the two already
authorized checkpoints without waiting for ordinary review. Preserve all old
source and exploratory scratch files.

## Root seed verification

`BoundaryRadialSeed.lean` actually proves center-in-interior, center-not-on-edge,
nonvanishing of `radial` on the edge, and continuity of `radial`. Official Lean
4.35 exit 0, no warnings, all four `#print axioms` use only `propext`,
`Classical.choice`, `Quot.sound`; see `compile.txt` and `verification.json`.
This seed supplies geometric data for checkpoint 2; it is not a target Prop
wrapper. No old math source was modified. One initial author build failed on
routine tactic syntax and definitional continuity and was repaired before the
reported successful build.
