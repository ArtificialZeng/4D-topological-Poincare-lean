# LEAD-CX-ROWS34-LEAVES

Claude leads. All writes stay in this scope. Original Poincare theorem incomplete.

## A1 exact statements

The supplier `spine_pullback T x y hy hxy` says that membership of `y` in `lowerSpine (carriedSpines T 2) 1`, together with `compare T x = y.val`, implies `x ∈ ThreeStageMeridian.lowSpine T`.

```lean
spine_pushforward (T : LevelTree) :
  compare T '' ThreeStageMeridian.lowSpine T =
    Subtype.val '' lowerSpine (carriedSpines T 2) 1
rootSpine_pushforward (T : LevelTree) :
  compare T '' ThreeStageMeridian.coreImage T 0 (rootVertex T) =
    Subtype.val '' lowerSpine (carriedSpines T 2) 0
```

Mirror cores at levels zero and one. Reverse `attach_congr`, reverse the retraction time, and use `connecting_track` for cylinders. Obtain reverse containment via explicit block witnesses and `spine_pullback`.

## A2

Construct homeomorphisms of both complement carriers using A1 and prefix equality. The inclusion square commutes pointwise. Transport bijectivity through the two homeomorphisms and `FundamentalGroup.map` composition. Retain the supplier's `NoTerminalVertices` hypothesis. The weaker frozen target remains open.

## A8

Identify the solid cylinder with the unit closed ball for a product max norm after affine recentering of the interval. Transfer its boundary sphere to the Euclidean sphere by radial projection, using the local Mathlib API.

## B1

Use the zero-stage coordinates. The exterior satisfies `‖w‖ > scale z * normalRadius`. Move the base by `(1-t) • z` and the normal coordinate by `(1-t+t*normalRadius/‖w‖) • w`. Both the exterior and core complement reach the common circle at base zero. Prove the literal inclusion is a homotopy equivalence and transport path-connectedness through the coordinate homeomorphism.

## Verification

Probe first. Per leaf, stop at three failed official builds or fifteen failed probes. Official builds retain source snapshots and receipts. Final throwing audit checks exact available result types, all owned declarations, and explicit transitive constant closures with unknown constants rejected.
