# Actual double-point normal form

Task: CX-CODEX3-ACTUAL-DOUBLE-POINT-NORMAL-FORM, root contract
`26c7fa75502c1c1bb7793b0aaa43a319738351dd`.

The frozen `DoublePointTarget.lean` is proved by `doublePointTarget_holds`.
For the same original globally smooth maps into the native four-manifold, the
actual equality-transported native difference derivative is the sole
transversality premise. The output is a genuine smooth partial ambient
diffeomorphism centered at the given common image, a common positive source
disk radius, exact translated original branch coordinates `(u,0)` and `(0,v)`,
actual source and target membership, inverse axis formulas, embeddings of both
restricted original branches, and intersection exactly `{q}`. Openness and
smoothness of both chart directions are fields of the partial diffeomorphism.
No global Boundaryless instance on the native target is assumed.

The construction uses the actual native interior chart and
`F(u,v)=e(f(x+u))+e(g(y+v))-e(q)`. The native chain rule transports raw
surjectivity into the chart, changing the sign of the second input turns the
difference into a sum, and equal real dimension four gives an actual continuous
linear equivalence. `smooth_inverse_on_open` applies Mathlib's genuine inverse
function theorem and restricts to an actual open domain of smoothness and
invertible derivatives. The final chart is the native chart composed with the
inverse partial diffeomorphism. A common radius is chosen using source
membership of both coordinate axes and both original branches. Thus the proof
uses literal source translations, with no branch reparametrization.

`normal_form_of_actual_self_pair` consumes the existing actual
`NativeSelfTransverse` API at a distinct pair, deriving native difference
surjectivity from its common-fibre range sum. It does not assume an ambient
normal form. `exact_original_raw_consumer` expands the original raw premises.
`smooth_finite_generic_disk_with_normal_forms` and
`continuous_finite_generic_disk_with_normal_forms` call the existing C2 finite
genericity producers and retain the same produced map, rank, interior-image,
relative replacement, transversality, finite pairs, actual pair involution and
finite images, adding a normal form at every actual self-pair.

The new exclusive scope contains all changes. Sealed predecessors, other
authors' files and integration coordination are unchanged. No Git commands,
model dispatch, push, dependency rebuild, or account changes were used.
Named C2 entry sources, passing receipts and objects are pinned in
`SUPPLIER_PINS.json`; their existing fixed supplier overlay is retained.

Checkpoint 01 is the actual raw normal-form proof. Checkpoint 02 adds the exact
self-pair and both generic-disk consumers. `VERIFICATION.json` and the checkpoint
files record the executed all-owned std3/safety count and accepted receipts.
`MANIFEST.json` binds the final packet, including all failed attempts and source
snapshots. The official Lean 4.35.0 wrapper bounds each compiler run at 240 s,
5 GiB resident memory and 8,000,000 heartbeats. Harmless tactic-linter warnings
are retained in the accepted logs; they are counted in the verification receipt.
No theorem with unresolved goals or `sorryAx` is accepted.

Remaining DAG: this node proves local simultaneous straightening of the two
selected original branches. It does not exclude another sheet at the same
image or prove a global no-triple theorem. Finite isolated image neighborhoods,
compatible neighborhood choices and kinky-handle data remain subsequent C4
consumers. Framing obstruction, embedded Whitney disks, Whitney moves and DET
remain open. Neither the global product theorem nor the full topological
Poincare theorem is claimed here.

Executed final gate: `build/AuditDoublePoint-001.json`, ALL57 across five owned mathematical modules, including 10 generated/internal declarations (and zero private declarations). The standard axiom closure is exactly contained in `propext`, `Classical.choice`, `Quot.sound`; all owned declarations pass axiom/unsafe/partial/implementedBy rejection. There are 13 harmless linter warnings across the seven accepted current-source modules.
