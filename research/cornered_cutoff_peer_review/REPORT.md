# CorneredCutoffPerturbation independent review

FINAL PASS, official Lean 4.35.0. The complete new source was read and freshly
compiled into reviewer-owned objects, with zero diagnostics. Its sole public
theorem uses only `propext`, `Classical.choice`, and `Quot.sound`. All 16
explicitly tracked source, prerequisite object, configuration, and evidence
hashes remain unchanged. No author source or configuration was edited.

Source: `research/core_reembedding/CorneredCutoffPerturbation.lean`.
SHA256: `1a584578f7326262a98690fa69221dfd3bd281cd0ebad4f8e364a7d9eb9e7e33`.
Public theorem:
`Poincare4D.CoreReembedding.CorneredCutoffPerturbation.exists_small_relative_doublePerturbation`.
Reproduction: `python3 research/cornered_cutoff_peer_review/verify.py`.
Evidence: `evidence/verification.json`.

## Mathematical verification

The background map is globally continuous and smooth only on the specified
open set `O`. The two actual topological cutoff supports are compact and
contained in `S ∩ O`. The proof forms their entire closed union `C`, then
constructs a new scalar cutoff `β` supported in `O` and equal to one on a
neighborhood of every point of `C`, including its boundary.

The extension `d = β • δ` is globally smooth by the existing supported-product
theorem. Crucially, `d` agrees with `δ` as a whole neighborhood germ at every
point of `C`, not merely as a point value. This proves actual derivative
injectivity of `d` on `C` from the assumed injectivity of `δ` on `S ∩ O`.
The existing uniform double-cutoff theorem is then applied to `d` with
working set exactly `C`, producing one positive parameter bound valid for
all parameter pairs below that bound.

On `C`, the perturbed extension and perturbed original have equal germs;
the source explicitly transfers both derivative fields and values. Off `C`,
the literal perturbation has the original germ, so the derivative and value
differences are zero and the old immersion persists wherever required.
This covers both transition regions, the entire support boundaries, and
arbitrary points outside the supports. Global continuity and smoothness on
`O` are proved directly for the same literal perturbed map. Empty supports
require no extra case or immersion hypothesis outside `S ∩ O`.

The global derivative estimate is a norm bound between the total `fderiv`
fields. At nonsmooth points outside `O`, it holds by exact germ equality;
it is not an assertion that either map is differentiable there. The theorem
correctly asserts immersion only on `S ∩ O` and smoothness only on `O`.
No corner immersion, finite-intersection property, Whitney boundary normal
form, or complete Whitney theorem is inferred.

## Scope and provenance

The reviewed module has fresh first-priority reviewer objects and its own
complete-source/public-query checks. Existing independently checked objects
for `DoubleCutoffPerturbation` and `RelativeSmoothGerm`, plus normal historical
geometry and Mathlib caches, are reused. Those two prerequisite proofs were
authored by this reviewer and are not being independently self-reviewed here;
the independent conclusion concerns only the root-authored new consumer.
The scope is the requested explicit small source/object/configuration check,
not a fresh recursive rebuild or hash audit of all geometric dependencies.
No mathematical defect or source change was found necessary.
