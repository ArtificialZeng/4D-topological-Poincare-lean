# DS-001 opposite-owner review: CL-005-K0-2 statements (`d0f91194`)

Status: `OPPOSITE_OWNER_SEMANTIC_ACCEPT_STATEMENTS_KERNEL_PENDING`. This is a bounded
independent semantic review of the **statement** file only. The task is explicitly
"statements only; nothing is proved here", so there is no proof content to accept; the kernel
gate (file compiles, no axioms/sorrys) remains integration's.

## Object reviewed

* Author: Claude (`agent/claude`), commit `d0f911941aff5cc0f524f5442dc735ccc6822421`
  (`CL-005-K0-2`, assembly resubmission of `0e2799ad`).
* Source reviewed: `research/git_claude/statements/K0Statement.lean` (116 lines, namespace
  `Poincare4D.Consumers`), byte-identical to the version Codex PASSed and kernel-VERIFIED at
  `0e2799ad` (my byte check: SHA256
  `162689eaef5c01046a1275f5fbe8f2a3bea6d41d52563220e59ccc795214aee4`).
* Declared-but-unclaimed: `research/git_claude/statements/TowerConsumer.lean` is compiled by
  the gate but its tower-target content is explicitly **not** claimed by this task; it is not
  reviewed here.

## What was checked

1. **`Orientable`** (oriented atlas of charts in the maximal smooth atlas with pairwise
   positive-Jacobian transition maps): the standard definition of orientability; the pinned
   Mathlib has no manifold orientability, so this is a legitimate explicit replacement. The
   docstring records the non-orientable counterexample from the prior review; a K0 statement
   without orientability is indeed false for that example. The `T2Space` hypothesis is
   recorded similarly (doubled-origin example).
2. **`OrientationCompatible`**: `0 < det (fderiv ℝ (e.symm.trans e') y)` on the transition
   source — orientation-preserving transition maps; correct.
3. **`KinkyImmersion`**: a smooth immersion on the closed unit disk (via a map defined on the
   whole plane), injective on the boundary circle, finitely many self-intersection pairs in
   the open disk, no triple points, and transverse double points
   (`Surjective ((mfderiv f p₁).coprod (mfderiv f p₂))`, i.e. the two branches' derivatives
   span the 4-dimensional tangent space). These are the standard hypotheses for Freedman
   p. 377 ("a kinky handle is determined by its signed double points"), and the transversality
   form is the right one.
4. **Double-point asymmetry check**: `doublePoints` is the set of *ordered* pairs, hence
   symmetric in the two points; `doublePoints_interior` (stated for the first component of
   every pair) therefore constrains both components, because for every pair both orderings are
   in the set. No defect.
5. **`K0Statement`**: for every kinky immersion there are `n`, signs `σ`, a homeomorphism `ρ`
   of the source disk and a closed embedding `H` of the model kinky handle
   `FiniteKinkPlumbing.Space σ` such that `H` carries the model core (rescaled by
   `scaleToSource n` and reparametrized by `ρ`) to the immersion, and the open disk lies in the
   interior of the image. This is the intended topological regular-neighbourhood form. The
   `ρ`-reparametrization is necessary (the model core's double points are at fixed positions);
   the existential `σ` is the right level for an existence statement, with the signed
   double-point correspondence carried by `H` and `ρ`.
6. **`scaleToSource`**: rescales the closed unit disk onto the model source disk by the model
   outer radius; the membership proof is the expected norm computation.
7. **Interface**: `K0Statement` is a `Prop`-valued definition, no proof is asserted; there is
   no `sorry`, `axiom` or `unsafe` in the reviewed file (it contains definitions only). The
   gate compiles it.

## Findings

No semantic defect found in the reviewed statements. The hypotheses (Hausdorff, orientable
ambient) are the ones identified as necessary by the prior reviews, the immersion data matches
the Freedman p. 377 input, and the conclusion is the intended model-handle regular
neighbourhood with the necessary reparametrization.

## Limitations

* Statements only: there is no proof to check, and this review does not verify that
  `K0Statement` is provable or that the model `FiniteKinkPlumbing.Space σ` has all the
  properties the consumer will need.
* The kernel/provenance gate is not run here (author-gated evidence, byte-identical to the
  Codex-verified `0e2799ad`); integration remains responsible for it.
* `TowerConsumer.lean` is not reviewed (declared but unclaimed by this task).
* Not an integration decision; no `MERGED`/`PEER_VERIFIED` claim.

## Machine-readable decision (review receipt schema)

Provided for integration ingestion (not written into `coord/orchestrator/receipts/`, which is outside the DS-001 write scope):

```json
{
  "verdict": "PASS",
  "candidate_sha": "d0f911941aff5cc0f524f5442dc735ccc6822421",
  "reviewer": "deepseek",
  "semantic_checked": true,
  "reason": "Statements-only task. Independently accept the exact K0 specification as reviewed in this file: Orientable (oriented atlas, the standard replacement for Mathlib's missing manifold orientability, with the recorded non-orientable and non-Hausdorff counterexamples motivating T2 and orientability), OrientationCompatible (positive Jacobian of transitions), KinkyImmersion (smooth immersion on the closed disk, boundary injectivity, finitely many transverse double points in the open disk, no triple points; ordered-pair symmetry constrains both double-point components), scaleToSource, and K0Statement (model kinky handle closed neighbourhood with the core carried to the immersion up to a source-disk homeomorphism rho; the reparametrization is necessary and the existential signs are the right level for an existence statement). No proof is claimed (the file is definitions only; no sorry/axiom/unsafe). Provability of K0Statement and the model's consumer-facing properties are not assessed. TowerConsumer.lean is declared but unclaimed by this task and was not reviewed.",
  "issues": [],
  "spec_change_required": false,
  "spec_accepted": true,
  "status": "PASS",
  "owner": "claude",
  "note": "decision provided by DeepSeek in a handoff file, not written into coord/orchestrator/receipts (outside the DS-001 write scope); integration may ingest it."
}
```
