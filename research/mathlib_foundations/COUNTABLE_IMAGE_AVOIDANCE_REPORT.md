# Countable lower-dimensional image avoidance

`CountableImageAvoidance.lean` has exactly two public theorems and imports only
`Mathlib.Topology.MetricSpace.HausdorffDimension`.

* `Differentiable.dense_compl_iUnion_range_of_finrank_lt_finrank`: for a
  countable family of differentiable maps from one finite-dimensional real
  normed space `E` to a real normed space `F`, the complement of the union of
  their ranges is dense when `finrank ℝ E < finrank ℝ F`.
* `exists_norm_sub_lt_forall_ne_of_finrank_lt`: every positive-radius ball
  contains a point outside all these ranges, with the exact output
  `∃ v, ‖v-c‖ < r ∧ ∀ i x, f i x ≠ v`.

The proof combines the existing countable-union equality `dimH_iUnion`, the
existing differentiable-image bound `Differentiable.dimH_range_le`, and
`dense_compl_of_dimH_lt_finrank`. It is a small API corollary of existing
Hausdorff-dimension results, not a new proof of Sard's theorem. It does not use
Poincare project or reference-library declarations.

The target has no explicit completeness or finite-dimensional instance
assumption. The stated strict `finrank` inequality is the same numerical
condition as Mathlib's single-map result; it should not be read as an
additional nonvacuous theorem for infinite-dimensional targets.

The intended next application is the countable family of actual bad maps
`((z,w),u) ↦ (δ z-f_i u, δ w-f_i u)`, with real dimensions `6 < 8`. The new
theorems only select independent translation parameters outside these images.
They do not supply the two cutoff plateaus, protected-branch geometry, or
mixed triple avoidance; those obligations remain as described in
`../mathlib_foundations_peer_review/TRIPLE_AVOIDANCE_NOTE.md`.

## Author verification

Source SHA-256:
`a6c3dc12a26e459c9b00dd4e8663cf9e2990b16622966d4192839168c22476f2`.

Lean 4.35.0: fresh whole-source compilation has exit code 0 and an empty log;
both public declarations use only `propext`, `Classical.choice`, `Quot.sound`.
The actual recursive source closure has 4168 headers; all 4172 tracked source
and verification/config hashes are unchanged. Evidence is in
`countable-image-avoidance-435/verification.json`.

Lean 4.36.0-rc1: the same source also passes fresh whole-source compilation
with an empty log and both public declarations using only those three standard
axioms. The actual recursive closure has 4230 headers; all 4234 tracked hashes
are unchanged. Evidence is in
`countable-image-avoidance-436/verification.json`. Final dual-version author
run 94858 terminated with exit code 0; `CountableImageAvoidance-freeze.json`
records `final_author_pass_frozen`.

The initial 4.36 failure was a missing dependency object, not a source
elaboration failure; it is preserved in
`countable-image-avoidance-436/initial_missing_mathlib_cache/`. Only the needed
`HausdorffDimension` cache and its 197 missing imported objects were retrieved,
using the official Azure backend after the default transfer stalled. The
latest Mathlib checkout remains clean; no source/configuration was changed.

An independent Lean 4.35 review also passes both declarations; see
`../mathlib_foundations_peer_review_countable_image/REPORT.md` and its
`evidence/verification.json`. That peer result is restricted to 4.35; the
4.36 result here is author verification.

`verify_countable_image_avoidance.py` rebuilds the own source separately for
both versions, queries every public declaration and its complete type, and
records before/after hashes of the actual recursively imported source closure
and Mathlib project configuration. Ordinary cached Mathlib dependencies are
reused; this is an author verification, not an independent peer review.
