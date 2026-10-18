# Half-disk ordinary filling — independent review

FINAL PASS under official Lean 4.35.0. Reviewed complete root-authored source `HalfDiskOrdinaryFilling.lean`, SHA256 `6bd908733a8849bdea6da8693dd4dd6aef546a4c843b24a3b38cc12899f21c41`. Its single public theorem is `Poincare4D.WhitneyFillingPosition.exists_halfDisk_ordinary_filling`.

The final version, including its actual call to `parameterized_filling_data`, was read in full before the successful independent run. No author source or supplied environment was edited.

## What is actually constructed

The input filling `δ` is merely globally continuous and agrees in **values** with the globally smooth `σ` on the entire half-disk boundary. Only `σ` is assumed immersed and injective on that boundary. The original filling is not assumed immersed inside, in self-position, transverse to external surfaces, or to have finite exceptional fibers. The external finite family consists of globally smooth proper immersed maps with the explicitly stated self-coincidence derivative condition. The designated first-source core `K` is genuinely compact inside the strict half-disk.

1. Boundary germ installation constructs the first globally smooth filling, immersed on the closed half-disk, with an actual open boundary neighborhood equal to `σ`. This uses no initial open-germ condition.
2. Boundary injectivity of `σ` makes every hypothetical distinct fully protected coincident pair impossible. Thus the protected self-transversality input is discharged, not silently assumed.
3. `CompactSimultaneousPosition` constructs immersion, self-position and external transversality for an intermediate map while retaining its boundary germs.
4. Two actual differentiable real curves, `t ↦ σ(t)` and `t ↦ σ(UpperArc.circle t)`, cover all protected boundary values. `CompactOrdinaryPosition` uses real curve avoidance to discharge the initially protected mixed-triple condition, then performs its two-sided ordinary-position construction. The final `g` is the one map supplying all final statements.
5. The final open boundary neighborhood is explicitly `J \ (C₁ ∪ C₂)`; the constructed compact perturbation supports lie in the strict interior. Hence the entire boundary, including the corners, remains in the open equality neighborhood.
6. The final proof actually applies `parameterized_filling_data` to that **same `g` and same `E`**. It returns finiteness of `corners ∪ psi '' E`, smoothness of `g ∘ phi` on its whole-plane complement, the stated closed-unit-disk derivative/fiber properties away from that set, and both exact interior/boundary image equalities. It does not assume a parameterization comparison as input or assert global smoothness at the two corner parameters.

## Prerequisite semantic check

The complete independent-author proofs of `CompactWhitneySelfPosition`, `CompactSimultaneousPosition`, and `CompactOrdinaryPosition` were read, including private stability helpers and the final curve-avoidance consumer.

- Compact self-position constructs an actual ambient regular buffer around the compact source. Uniform derivative control on that buffer yields a uniform separation radius. It does not incorrectly assume the half-disk or an arbitrary compact set is convex. Distinct coincident pairs then lie in an actual compact set away from the diagonal; the finite exceptional set is derived from the final self-pairs.
- Simultaneous position first constructs external transversality and then preserves it during self-position. Properness gives compact external preimages of a one-thickened compact target image; the perturbation budget below one captures **every** external second-source parameter of a new hit, rather than just preselected external compact patches.
- Ordinary position preserves immersion, self-transversality, external transversality and existing disk-side ordinarity under its chosen common small parameter. Curve avoidance genuinely establishes the protected mixed condition. The subsequent finite-set avoidance removes actual external multiple values in the compact target window, yielding uniqueness on the entire external source. Its finite exceptional set is computed from the final map, not inherited without verification from an earlier perturbation.

`BoundaryGermInstallation` was authored by this reviewer. It is recorded and reused only as a prerequisite; this report is **not** an independent review of that author's module. No independent kernel rebuild of all preceding position modules is claimed here; they were semantically reviewed and their exact cached sources/objects were hashed.

## Exact scope and remaining inputs

The finite exceptional set controls fibers on the **entire closed half-disk**: a regular source point outside `E` has no other preimage anywhere on that compact source. No statement of injectivity against source points outside the half-disk is made.

External finiteness, transversality, avoidance of `E`, and external-source uniqueness are asserted for first parameter in the **given `K` only**, with no restriction on the external second source. The theorem does not assert all strict-interior hits lie in `K`; a stable interior-capture producer must supply that further implication. It also does not construct a selected ordinary boundary exit, `FamilyPosition`, the raw geometric boundary-band data, a global boundary normal framing, or the required original boundary embedding `InjOn σ halfBoundary`. These remain genuine inputs or separate consumers.

No nullhomotopy-to-filling existence or manifold-to-one-Euclidean-chart containment is proved by this source. No regular homotopy from the merely continuous initial `δ` is asserted. These limits agree with the actual theorem statement and do not invalidate the constructed ordinary filling.

## Independent execution

Successful session `31838` freshly rebuilt the whole reviewed source into an emptied independent `evidence/objects` directory. The source log is empty and the single public axiom query uses only `propext`, `Classical.choice`, and `Quot.sound`. All 23 explicit source/object/config/checker/query hashes are unchanged. No forbidden proof token or warning was found.

The author directory for the reviewed source was excluded. Exact prior parameter/source-geometry objects and frozen compact-position objects were reused as recorded dependencies. The legacy boundary `RelativeSmoothGerm` priority was preserved. This focused result is not a recursive import-closure rebuild. The initial failed run only omitted the cached `HalfDiskCollarDomain` import path; its failed verification/log are preserved as `attempt-01-missing-cached-prerequisite.*`. Adding the already independent prior object path fixed the environment; no Lean source was repaired.

Evidence: `evidence/verification.json`. Reproduction: `python3 research/whitney_filling_position/ordinary_filling_peer_review/verify.py`. No mathematical repair is requested.
