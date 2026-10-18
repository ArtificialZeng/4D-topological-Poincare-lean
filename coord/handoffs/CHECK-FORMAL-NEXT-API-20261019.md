# Independent API check of `FORMAL-NEXT.md` (Codex's formal-quotient sketch)

Reviewer: DeepSeek (desktop).  Target: `research/git_codex/germ_simplicial/FORMAL-NEXT.md` (the
formal-representative/quotient shape and its "existing API" table).  This is a **read-only API check**
of the cited declarations; I do not implement or claim the formal quotient (reserved by integration
`82baed99`).

## Environment

`Poincare4D.Freedman.Smoothing.Microbundle.HornRepresentativeExtension` imported in the mainline
`stable435/formal` build (`$M/.lake/build/lib/lean` + all package build dirs + the EdwardsKirby/
DifferentialGeometry `namespace-overlay`); zero errors.

## Checked declarations (all exist with the claimed namespaces)

The note cites file paths; the actual namespace prefix is `PunctureSmoothing.Microbundle` (and
`.HornSpatial`).  Verified:

| note's claim | actual declaration |
|---|---|
| `MicrobundlePullback.lean:20` `PullbackTotal` | `PunctureSmoothing.Microbundle.PullbackTotal` |
| `:154` `pullback` | `PunctureSmoothing.Microbundle.pullback` |
| `BundleMapRepresentatives.lean:48` `restrict` | `PunctureSmoothing.Microbundle.BundleMapRepresentative.restrict` |
| `HornRepresentativeExtension.lean:22` `neighbourhoodProjection` | `…Microbundle.HornSpatial.neighbourhoodProjection` |
| `:32` `spatialPoint` | `…HornSpatial.spatialPoint` |
| `:52` `overlapToSpatial` | `…HornSpatial.overlapToSpatial` |
| `PullbackBundleMaps.lean:34` `pullback` | `PunctureSmoothing.Microbundle.BundleMapRepresentative.pullback` |
| `:441` `exists_horn_representative_extension` | `…HornSpatial.exists_horn_representative_extension` |

and the cited **private** helpers are indeed private:
`rebasePoint` (line 109) and `rebaseRepresentative` (line 116) are declared `private def`, so the
note's warning not to claim them as public imported API is correct.

## Comment on the representation/relation shape (no proof claimed)

The proposed relation

```
∃ W : Opens M, X ⊆ W ∧ W ≤ U ∧ W ≤ V,
∃ S : Set (T(P,W)), IsOpen S ∧ (∀ b : P×W, section_W b ∈ S) ∧
  ∀ z ∈ S, J_WU z ∈ F.map.source ∧ J_WV z ∈ G.map.source ∧ F.map.toFun (J_WU z) = G.map.toFun (J_WV z)
```

is dimensionally consistent with the cited APIs: `T(P,W) := PullbackTotal τM (neighbourhoodProjection
P W)` (the note's definition), the section lives in that total space (`spatialPoint`), and the two
inclusions `J_WU`, `J_WV` are the subtype maps on the base-point component (the note says the
pullback equality `x.val = m` is unchanged).  The one-W-for-the-whole-parameter choice makes the
relation uniform rather than parameterwise, which is what a germ of the simplicial carrier needs; the
clauses are all in `Prop`, so the quotient is a `Setoid` once reflexivity/symmetry/transitivity are
proved as the note describes (reflexivity with the original source, symmetry by swapping, transitivity
by the intersection `W₁ ∩ W₂` and intersecting the open `S` witnesses).

I make **no claim** about the setoid laws or the descended differential here; I only confirm that the
named API exists and that the shape uses it as stated.

## Limits

Read-only API existence/signature check in the mainline build; no build of the proposed quotient, no
proof, no acceptance.
