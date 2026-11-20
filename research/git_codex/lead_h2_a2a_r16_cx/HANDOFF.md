# LEAD-R16-CX-H2-A2A handoff

## Frozen constructor on the actual cap

```lean
Poincare4D.A2X.boundaryCollar :
  ∀ {P : Type} [TopologicalSpace P] (U : Opens P),
    Poincare4D.H2R5.BoundaryCollar U
```

Import `A2XCollar`. The result is a term of the frozen type in
`H2R5TargetR21` and uses the same literal `W U` as R2. The producer
`boundaryCollar_nonempty` establishes inhabitance for the cap at the entry of
the anchored realization, independently of the existence of the H1 outputs
or of any slab data.

The single continuous map embeds `(P ⊕ U) × [0,2]`. For parameter `a`, it
has cylinder coordinates `(p,a/8)` at the bottom and `(u.val,1-a/8)` at the
top. Its parameter zero recovers the existing `bottom` and `top` maps.
The two strips have disjoint open ambient neighborhoods. Their exact ranges
are the points with level at most `1/4` and the points over `U` with level
at least `3/4`, respectively. Their union contains an ambient neighborhood
of the actual boundary. Here level is the vertical projection `x.val.2`
viewed in `ℝ`. The frozen structure has no independent Morse-level equation.

Import `A2XSmooth` for `boundaryCollar_smooth` in the actual product atlas
restricted to `CappedBoundary.cappedOpen U`. The two branch differentials
have continuous left inverses by `bottomStrip_split` and `topStrip_split`,
including at both endpoints of the width-two parameter. The source uses
the standard interval charts and the inherited charts on the open cap.

## Exact A2b input

Use `K := Poincare4D.A2X.boundaryCollar U` in the following consumer
interface. With `L : H2F.Layout w` on the chosen anchored output, construct
`S : H2F.SlabLayout L` with `S.collar := K` and
`S.Yslabs, S.Qslabs : ℕ → H2F.SlabPair K`. Each pair has away and
toward pieces and a `CarvedSlab K` witness for each. Each carved slab
requires a compact base, two ordered parameters in `[0,2]`, the image
formula for its carrier, the endpoint images as its two marks in either
order, and full collar lines for its side.

For chunk `i`, `SlabPushR2 S i` specifies the two inclusions into
`w.whole i`, one map `push : C(unitInterval × w.whole i, W U)` starting
at the inclusion, a closed embedding on each time slice, and
`∀ t x, x.val ∉ range K.map → push (t,x) = x.val`.
`A2TargetR2 L S E` then specifies the Y⁺, Q⁺ and joint carrier formulas,
avoidance of the slab interiors at time one, towards containment,
the four `SlabOn` incidences, and the nonempty away extension at some
index. The A2a result supplies `K` and its single embedding to those types.
The carved pieces and the push remain open A2b obligations.

## Official verification

- `A2XCollar-002.json` exited 0 with the frozen constructor, disjointness,
  range formulas, and boundary neighborhood.
- `A2XSmooth-001.json` exited 0 with smoothness of the joint map and split
  differentials on both strips.
- `A2XAudit-001.json` exited 0. It checked the exact frozen output type
  with its topology parameter, the smoothness and immersion certificates,
  and the specialization of `SlabLayout.mk` and `SlabPushR2.fixed` to this
  collar. It covered 50 owned declarations and 31,480 dependencies.
  The axiom set was `propext`, `Classical.choice`, and `Quot.sound`.

Both targets are complete. No frozen statement requires a repair for A2a.
