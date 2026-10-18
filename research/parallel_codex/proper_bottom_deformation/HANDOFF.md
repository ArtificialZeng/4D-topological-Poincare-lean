# Both actual end-fixed proper strong deformations

Author gate PASS: official Lean 4.35.0; three complete fresh sources, all
18 public declarations, zero source diagnostics and only standard axioms.
The single private helper proves compactness of an actual lower collar box.
No additional proof axiom or desired geometric conclusion is an input.
Independent review is pending.

Frozen sources: `source-freeze.json`. Reproduction: `python3 verify.py` in a
new evidence output (the verifier refuses to overwrite completed objects).
Full record: `evidence/verification.json`; exact ordered Lean paths and old
source/object provenance are in the accompanying environment/cache records.
6076 actual recursive source headers include Init; 6073 old objects are reused
read-only. 12194 source/object/configuration/control hashes remain fixed.
This is fresh verification of the THREE new sources, not of all dependencies.

## Original-hypothesis consumer

`Poincare4D.ProperCobordism.exists_actual_both_strong_deformations h p`
constructs a single nonempty open chart cap U with its genuine closed-ball
extension and the literal `CappedCylinder U`. On this SAME W it gives:

- an exact bottom retraction r with `r.comp (bottom U) = id`, and a proper
  `HomotopyRel id ((bottom U).comp r) (range (bottom U))`;
- an exact top retraction s with `s.comp (top U) = id`, and a proper
  `HomotopyRel id ((top U).comp s) (range (top U))`.

Both inclusions and retractions are proper. Each homotopy is proper as ONE
map on the whole closed-time cylinder; each fixes EVERY point of its own
entire end for every time. They are two separate deformations with different
end images, not a claim that a single deformation retracts onto both ends.
The theorem uses only the original Hausdorff charted four-manifold, its
homotopy equivalence h to the sphere, and p. Smoothing, recognition, HEP,
pre-existing strong deformation retractions, or desired product structures
are not added hypotheses.

## Actual bottom construction

Let t be W's original height and s the homotopy time. Put

```
mu(t) = min(2*t, 1)
tau(s,t) = 1 - s*mu(t).
```

The already constructed inverse homotopy H goes from GF to id and preserves
the cap exactly at every time. Stage A evaluates H at tau(s,t), retaining
height t. It fixes the whole bottom because tau(s,0)=1. At s=1, it is GF
on the upper half and H(1-2t,x) on the lower half. Its properness is obtained
from the full proper capped H and a proper compact-time reparametrization.

`CollaredCapSlide` constructs an actual radial product homeomorphism using
the original formulas at modified height max(2t-1,0), while retaining the
real height t in the product. The inverse is the actual radial inverse at
that modified height. Consequently its proper bottom slide is purely vertical
on the ENTIRE lower half, and still sends approaches to the deleted top face
to infinity in product coordinates.

Stage B is vertical with stationary spatial value H(1-2t,x) below t=1/2;
above it, use G composed with this model radial slide composed with F.
At the seam both spatial values are GF(x) and heights agree for every s.
Continuous pasting therefore applies. It fixes the whole bottom. It finishes
at height zero and defines the exact retraction from its actual endpoint.

Whole-cylinder properness of B is proved directly, not inferred from slices.
For compact C in W, lower-half preimages have x in the compact projection of
`H^-1(spatialProjection(C))` and t<=1/2. Their compact box lies completely in
actual W. Upper-half preimages are contained in the compact preimage under
the proper composite radial map. The entire B preimage is a closed subset of
the union of those two compact sets. Concatenation with A preserves properness
and every bottom point. This discharges the previous bottom-fixed gap.

The top construction is reused from its independently passed three-source
predecessor, through the same actual stationary cap data. Its fresh objects
come from `proper_top_deformation_peer_review`, not the author preliminary
output. The final existential chooses one U,F,G,H tuple and invokes both
constructions on that tuple.

## Scope

The end-fixed deformation input at the beginning of the proper h-cobordism
argument is now constructed, subject to independent acceptance of this batch.
No global Morse exhaustion, finite handle exchange, topological Whitney
cancellation, smoothing, W product, Casson standardness, DET or original
Poincare endpoint is proved by this batch. No latest-Lean or submission claim.
