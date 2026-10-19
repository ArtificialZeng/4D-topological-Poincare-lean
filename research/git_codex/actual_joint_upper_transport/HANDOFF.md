# Actual original-F joint upper transport

Owner: Codex proof-engineering subagent (not external Claude), `agent/codex`.
Exclusive scope: `research/git_codex/actual_joint_upper_transport/`.

Proof and actual verification commit: `198393cc4927b09df1f5c07f64f9c979880b96ab`.

## Actual original-data terminal

`Poincare4D.ActualJointUpperTransport.exists_actual_joint_upper_transport`
takes ONLY original F/hends/c∈allCriticalValues/η>0/native smooth g/compact g
sublevels/two original endpoint baseline identities, together with the original
Euclidean4 smooth structure on P and T2. There are NO suspension, flow, spatial
field, local-field, compact-strip, sigma-compactness or chosen-rounding inputs.

It constructs a positive ρ≤η, actual `A : JointRoundings F c ρ`, and on the SAME
original `W := CappedCylinder U`:

- a genuine ambient `E : W ≃ₜ W`;
- `g(E x) ≤ c+A.b/4 ↔ normalizedFamily A (x,0) ≤ 0` for EVERY original x;
- separate original bottom/top membership equivalences for E and E.symm;
- an actual literal homeomorphism

```lean
e : ({w : W | normalizedFamily A (w,0) ≤ 0} : Set W) ≃ₜ
    ({w : W | g w ≤ c+A.b/4} : Set W)
```

- exact original point-value formulas `(e x).val = E x.val` and
  `(e.symm y).val = E.symm y.val`;
- separate original bottom/top membership equivalences for e and e.symm.

Thus neither the original embedding values nor the same A are lost by the
subtype restriction. The result preserves the original ends setwise; it does
not assert pointwise identity on them.

## Genuine dependency closure

The original-data suspension producer
`f814c71bcfe172c3ceda2db0bd968809c47c482b` internally provides the actual A and S.
The genuine endpoint/sublevel producer
`861fc5054fdf9e7fb19b3ae4de736b736cf90253` supplies the ambient endpoint map from
S's actually constructed native dynamics, its inverse and original-end
preservation. No dynamics, ODE or cutoff argument was rewritten here.

The SAME normalized family's already proved terminal identity is
`normalizedFamily A (w,1) = g w-c-A.b/4`. Linear arithmetic turns this EXACTLY
into the original upper cut `g w ≤ c+A.b/4`. Restricting the actual ambient E
with the proved membership equivalence produces the literal e; both value
formulas are definitional and both end-membership directions are retained.
There is no assumed embedding, homeomorphism or abstract model substituted for
the actual original sets. Exact imported source hashes/commits are retained
in dependency-sources.json.

## Verification and precise remaining boundary

One NEW mathematical source, one owned theorem. Official pinned Lean4.35
`ActualJointUpperTransport-001` and `Audit-001` both return exit0, zero warnings,
standard-three transitive axioms. The owned safety gate passes and prints the complete actual type,
checks all transitive axioms and rejects owned axioms, unsafe/partial or
implementedBy declarations. Exact source hashes, final successful receipts and
axiom results are recorded in VERIFICATION.json/build. Unchanged dependency
banks are imported, not repeatedly rebuilt.

This CLOSES the original-data moving upper transport, with literal initial
normalized sublevel and original g upper cut. It does NOT identify that initial
set with the full union of local Morse cells, prove lower-cut pointwise fixing,
or supply the still-separate actual finite initial local-pair global pasting.
No full handle calculus, cancellation, proper h-cobordism product, DET,
smoothing or original Poincare completion is claimed. The original P smooth
structure remains an explicit upstream assumption. No mathematical architecture
or module completion percentages were changed.
