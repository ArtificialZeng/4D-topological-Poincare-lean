# Independent local plumbing retraction review

Verdict: pass for the actual closed physical crossing and its exact outer-port
contraction. Reviewed SHA256:
`b0d1edd40adfccdd273abc1bb0a435e6d364997b055058e8e5c78915fe790b46`.

The clipped coefficient lies in `[0,1]` for all inputs. The scalar coefficient
itself need not be continuous where its coordinate norm vanishes; the code
correctly proves continuity of its product with the vanishing coordinate,
using the uniform bound by that coordinate's norm. Away from that locus the
actual denominator is nonzero, so the usual continuous quotient applies.
No continuity at a zero denominator is assumed.

The two scaled coordinates cannot both remain nonzero: comparing their norms
makes at least one coefficient vanish. For the selected coefficient
`C=R/(R-r)`, the hypotheses `0<=r<R` give `C>=1`, so each complete axis is fixed.
Both coordinate norms can only decrease, hence each actual closed tube is
preserved. The straight-line homotopy from the identity to the retraction
remains in whichever convex tube contained the original point. It therefore
preserves the actual union even on the overlap, and fixes the whole axis set
throughout. These actual maps and endpoint identities construct the reference
strong-deformation-retract package; there is no assumed retraction field.

At the actual outer port, the base norm equals `R` and the normal norm is at
most `r`. The first coefficient is proved exactly one and the second exactly
zero. Thus the actual full homotopy fixes the base coordinate and multiplies
the normal coordinate by `1-t`. The signed coordinate exchange preserves
norms and commutes with real linear combinations, so the same precise formula
holds on the right signed port. It is not merely a statement about setwise
port preservation.

The packaged retraction is on the subtype `closedCrossSet r R`, the actual
physical crossing. The separate proved `closedPlumbingHomeomorph` identifies
that crossing with the compact local quotient, but this file does not itself
package a transported quotient retraction or a global manifold retraction.
No framing, global normal-neighborhood comparison, or Casson-tower standardness
is inferred from these local formulas.

An independent direct Lean 4.35.0-rc3 check of the frozen source exited zero
with an empty diagnostic log. Independent checks of
`strongDeformationRetractAxes` and `homotopy_signed_outer` both reported only
`propext`, `Classical.choice`, and `Quot.sound`. Both recorded source/dependency
hashes remained unchanged, and no source was edited. Evidence is in
`research/local_plumbing_retraction_semantic/`.
