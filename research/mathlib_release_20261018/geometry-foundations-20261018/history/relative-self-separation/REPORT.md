# RelativeSelfSeparation independent review

FINAL PASS, official Lean 4.35.0. The complete frozen source was read and
compiled freshly into reviewer-owned objects, with zero diagnostics. Its sole
public declaration uses only `propext`, `Classical.choice`, and `Quot.sound`.
All eight explicitly tracked source, prerequisite, configuration, author-freeze,
and evidence hashes remain unchanged. No source or bundle file was edited.

Source: `research/mathlib_foundations/RelativeSelfSeparation.lean`.
SHA256: `c29fb307a97e49f5d8ea7749cc5c801c2811fd5fc07ffc908fb82b6ed33653e1`.
Theorem: `IsCompact.exists_pos_self_separation_of_eqOn_protected`.
Evidence: `evidence_relative_self_separation_435/verification.json`.
Reproduce with `verify_relative_self_separation_435.py`.

## Exact conclusion and assumptions

For a compact source set `s`, compact buffer `K`, and protected open set `P`,
assume `s ⊆ P ∪ interior K`. The old map is locally injective on `s ∩ P` in
the stated relative sense `InjOn f (V ∩ s)`. Its actual derivative field is
continuous and injective on `K`. The theorem constructs positive `ε` and `r`
such that every map `g` agreeing with `f` on `s ∩ P`, differentiable on `K`,
and derivative-close to `f` on `K` has all distinct coincident source pairs
in `s` separated by at least `r`.

Neither threshold depends on the subsequently chosen `g`. The entire source
set need not be convex; the target need not be finite-dimensional or complete.
No differentiability at protected corner points outside `K`, no global `C¹`
assumption, and no value-closeness assumption on the regular buffer are added.
Protected local injectivity is a real hypothesis on the source neighborhood,
not inferred merely from injectivity of a single boundary curve.

## Proof audit

At protected points, the source restricts the old injectivity neighborhood to
`V ∩ P`. Both points of any candidate collision are then in `s ∩ P`, so exact
fixed values transfer injectivity without using derivatives there.

At other points, the covering hypothesis places the center in `interior K`.
An explicit open ball is selected there; its half-radius closed ball lies in
`K`. This compact convex ball supports the existing quantitative derivative
lower-Lipschitz estimate. A further smaller open ball ensures all pairs have
distance strictly below that estimate's radius. Coincident values therefore
force equal source points. The proof checks the closed-ball containment and
the pair-distance triangle estimate; it does not assume `K` itself convex.

The local neighborhoods and their positive thresholds are chosen using only
the old data. Compactness supplies a finite subcover. Finite induction gives
one positive lower bound for its thresholds, including an empty-cover case.
The Lebesgue-number lemma supplies one positive source radius for that same
cover. A hypothetical closer distinct collision lies in a common selected
neighborhood and contradicts its established injectivity. Thus mixed cases
near the boundary of the protected region are covered as well.

No mathematical defect or source correction was found. Separation alone does
not assert finiteness of self-pairs or continuity of `g`; consumers needing
compactness/finiteness must still provide the additional appropriate data.

## Verification scope

The reviewer also rebuilt the unchanged `CompactImmersion` prerequisite into
the same fresh directory before the reviewed source. It is a prerequisite,
not an additional newly reviewed module. The search path contains only those
fresh objects, normal Mathlib package caches, and the official toolchain;
no author foundation objects or project/reference objects are reused.
The present independent kernel check is 4.35 only. The author's separate
4.36.0-rc1 PASS was read but is not represented as an independent 4.36 check.
This is an explicit small-scope check, not a rebuild or hash audit of the full
Mathlib dependency closure.
