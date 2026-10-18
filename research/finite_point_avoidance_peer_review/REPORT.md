# FinitePointAvoidance independent review

FINAL PASS, Lean 4.35.0. The frozen source was read in full and independently
compiled into a fresh reviewer object directory. All one public declaration
was queried and uses only `propext`, `Classical.choice`, and `Quot.sound`.
The complete source produced zero diagnostics. All 16 explicitly tracked
source, direct-dependency object, configuration, and evidence hashes are
unchanged. Evidence: `evidence/verification.json`; reproduce with `verify.py`.

Reviewed source: `research/core_reembedding/FinitePointAvoidance.lean`.
SHA256: `e35b469bf606f558826dfbfdb732e2ee00e0c22610bb775229890f467f594983`.
Public result:
`Poincare4D.CoreReembedding.FinitePointAvoidance.exists_relative_avoiding_countable_set`.

## Mathematical reading

The theorem constructs, rather than assumes, its cutoff and small translation.
The cutoff is one near the designated compact movable core `K`, has compact
support in the permitted open set `W`, and that support lies in the immersion
region `S`. A zero second cutoff lets the previously established double-cutoff
estimate supply one small parameter threshold retaining global smoothness,
immersion on `S`, arbitrary global C0/C1 error bounds, and entire fixed germs
outside the support.

The forbidden translation family is indexed by the actual countable set
`B : Set (ℂ × ℂ)`, with member `z ↦ δ z - b`. Each member is differentiable and
has real source dimension two, strictly less than the target dimension four.
The countable-image avoidance theorem therefore provides a single small
translation outside every range. On `K`, the exact cutoff value one makes
`g z = δ z - v`; any forbidden `g z ∈ B` would give `δ z - g z = v`, contradicting
that same range avoidance. The two-parameter maximum norm with second
parameter zero is checked explicitly. The final support is the actual compact
`tsupport ρ`, including the stated full-germ fixation.

Empty cores and empty forbidden sets introduce no omitted cases. The theorem
does not assert avoidance outside `K`, properness of `g`, triple-point
avoidance, or a complete Whitney construction. No defect or source change
was found.

## Verification scope and dependency provenance

The reviewer reused independently checked direct-dependency objects for
`DoubleCutoffPerturbation` and `CountableImageAvoidance`, plus the normal
historical geometry caches required transitively. The reviewer authored
`DoubleCutoffPerturbation`; it is only a checked prerequisite here and is not
being independently reviewed by its author. The independent conclusion is
only about this new cell-authored consumer. The reviewed module's fresh
object has first search priority and no author object is used for it.
This is the requested small explicit dependency scope, not a recursive
rebuild or hash audit of the entire geometry library. No source was edited.
