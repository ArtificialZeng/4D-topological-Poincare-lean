# Actual top-fixed proper deformation

Author gate PASS: official Lean 4.35.0, three complete fresh sources, all four
public theorems, zero source diagnostics, only `propext`, `Classical.choice`
and `Quot.sound`. No private declaration or extra proof axiom. Independent
review is requested; this file is not its acceptance record.

Final sources and hashes: `source-freeze.json`. Complete gate and exact
environment: `evidence/verification.json`, `evidence/environment.json`.
Reused old proof sources/objects are tracked read-only; fresh objects were
isolated from preliminary objects. The gate resolves 6073 actual recursive
headers including Init, reuses 6070 old objects and freezes 12188 hashes.
This is not a rebuild of all those dependencies.

## Exact consumer

`Poincare4D.ProperCobordism.exists_actual_top_strong_deformation h p`
uses only the original Hausdorff charted four-manifold, its homotopy equivalence
to the sphere, and the puncture point. It constructs a nonempty open cap U,
a closed chart ball whose interior is U, the literal capped W, the bottom
proper homotopy equivalence, and on the SAME W:

```
∃ (r : C(CappedCylinder U, U))
  (R : (ContinuousMap.id (CappedCylinder U)).HomotopyRel
    ((top U).comp r) (range (top U))),
  r.comp (top U) = ContinuousMap.id U ∧
  IsProperMap (top U) ∧ IsProperMap r ∧ IsProperMap R
```

The time orientation is identity to inclusion composed with retraction.
`HomotopyRel` fixes the entire top range at every time. Properness is for R as
one map from the whole compact-time cylinder, not merely each time slice.

## Proof and intentional source reuse

`StationaryCapControl` strengthens the existing existential producer by
retaining one property of its actual construction. The chosen cap is disjoint
from the core. The existing `controlled_puncture_homotopy` is stationary on the
entire tail, so it is stationary at every cap point. Affine normalization only
changes F and G by inverse coordinate shifts; the cast of H retains exactly
the same pointwise function. The original producer's existential conclusion
hides this property; it cannot be recovered from that conclusion alone.
Accordingly the two producer proof bodies are reproduced with a stronger
conclusion, without editing the already frozen old source. No additional
stationarity premise is assumed in either actual producer or final consumer.

`CappedTopDeformation` keeps the concrete standard radial slide rather than
eliminating its existence theorem. At height one its time interpolation is
identically one, so it fixes the model top face. The lifted puncture homotopy
also fixes the actual top face. Whiskering and concatenating these particular
homotopies retains stationarity and whole-cylinder properness. The constructed
inverse is an exact retraction, by the actual cap chart's two inverse formulas.

## Remaining scope

This supplies only the top strong deformation retraction required in the
proper h-cobordism proof. The bottom end still has the earlier proper homotopy
equivalence; its strong deformation relative to the whole bottom is not
constructed here. Smoothing, proper Morse/handle cancellation, topological
product, Casson standardness, DET and the original Poincare conclusion remain
unproved. This batch has no latest-Lean validation or submission claim.
