# Protected local-germ normal seed checkpoint

Task: `CX-PROTECTED-BOUNDARY-NORMAL-SEED-20261101`. Author: `/root/marked_frontier_spec_20261031`. Exclusive scope: `actual_protected_boundary_normal_seed`.

**The exact local-germ-to-global protected seed target is author-compiled and complete.** Five final owned modules are ZERO with zero warnings. The strict owned/raw/locality/actual-closure gate and source/provider verifier have actually passed. Independent mathematical semantic review remains distinct and pending. The original 4D Poincare theorem is not complete.

## Actual result and inputs eliminated

Given ONLY:

- a compact set Kfoot in the complex plane, disjoint from the actual unit circle;
- an OPEN O containing that circle;
- a total function f that is real infinitely smooth **ON O only**, with nonzero actual boundary values;
- positive caller epsilon and rBound;

we construct actual positive r below rBound, one complex delta different from zero with norm below epsilon, and a GLOBAL infinitely smooth h0 such that:

- for EVERY complex z, norm(h0 z) is at most epsilon/4, hence strictly below epsilon;
- h0 equals that SAME delta on the ENTIRE Kfoot;
- for every ORIGINAL theta on the unit circle, h0 theta is literally r smul f theta;
- h0 is nonzero on Kfoot UNION the circle.

The final target has no successful cutoff, bound M, global extension, seed, mask, regular field, degree, Euler or integer-zero input. It does not assume f globally smooth or bounded. Empty Kfoot is included. Zeros away from the protected union are allowed; arbitrary boundary degree is allowed.

The exact new packet went **0% -> 100%**. This is a bounded task percentage, not a complete-project estimate.

| New bounded component | Before | Now |
|---|---:|---:|
| Actual smooth cutoff from separated compact/open geometry | 0% | 100% |
| Closed compact support genuinely inside O and away from ALL Kfoot | 0% | 100% |
| Global smooth masked germ using only local f smoothness | 0% | 100% |
| Internally chosen actual compact-image bound | 0% | 100% |
| Actual small delta, positive controlled r and uniform quarter-bound seed | 0% | 100% |
| Whole-foot constancy, original-theta boundary trace and protected nonzero | 0% | 100% |

## Genuine construction

Let `Osmall = (O inter Kfoot.compl) inter ball 0 2`. It is open and contains the actual unit circle. Use the EXISTING Mathlib theorem `exists_contMDiffMap_zero_one_nhds_of_isClosed`, on Osmall's closed complement and the closed unit circle, to construct a real smooth chi with values in [0,1], zero on a neighbourhood of the complement and one on a neighbourhood of the circle.

The neighbourhood-zero fact proves the ENTIRE CLOSED tsupport of chi lies inside Osmall. Since it is closed and contained in the radius-2 closed ball it is actually compact. This controls f at every support point and separates the whole support from Kfoot; it is stronger than merely saying chi vanishes pointwise off O.

Define `g(z) = chi(z) smul f(z)`. At points of tsupport use the actual local smoothness of f in the open O. Outside tsupport, chi is zero on a REAL neighbourhood, so g is identically zero there even if f is arbitrarily nonsmooth outside O. `masked_germ_smooth` proves global infinite smoothness by those actual local cases; no fictitious global smooth extension of f is used.

The actual compact image of tsupport under f is bounded by some internally chosen positive M. The range [0,1] of chi and exact zero values off tsupport give `norm(g z) <= M` for EVERY complex z. This does not assume a global bound on f.

Then choose:

`delta = ((epsilon / 8 : Real) : Complex)`

`r = min (rBound / 2) ((epsilon / 8) / (M + 1))`

`h0(z) = r smul g(z) + (1 - chi(z)) smul delta`.

The chosen delta is nonzero with norm epsilon/8; r is positive and strictly below rBound, and r*M is at most epsilon/8. The two terms in h0 each have norm at most epsilon/8, proving the uniform epsilon/4 bound. Since chi is exactly zero on all Kfoot, h0 there is exactly delta. Since chi is exactly one on the original circle, the exact trace is r smul f at the SAME theta, with no phase/source reparametrization. Positivity of r and the original boundary nonzero f give protected nonzero values.

Only the cutoff's compact support is asserted. The seed itself equals a nonzero constant away from the cutoff region, so it is not falsely described as a compactly supported function.

## Public actual interface

Namespace: `Poincare4D.ActualProtectedBoundaryNormalSeed`.

- `protectedBoundarySeedTarget_holds`: final producer with the primitive local-germ/compact-foot/caller-bound inputs only.
- `ProtectedBoundarySeed`: r/r-positive/r-caller-bound, actual delta/nonzero/small, true h0/global smoothness, uniform quarter/strict bound, whole-foot equality, literal original-circle trace, and nonzero on the protected union.
- `exists_boundary_foot_cutoff`: actual Mathlib smooth Urysohn application with closed compact support inside Osmall.
- `masked_germ_smooth`: actual support-neighbourhood local-to-global smoothness.
- `masked_germ_bound`: actual compact-image bound selected internally.

The existing actual protected-normal-field author was notified immediately after Main002 ZERO and can consume this real supplier without waiting for a routine independent review. Root's separately proved masked-Sard producer constructs its separating beta internally; together with the separately owned actual Dov-germ/whole-foot adapter this seed removes the former h0-gluing success input. This generic packet does not claim that merely knowing continuity of a normal reading has supplied the required original germ.

## Formal evidence

| Owned module | Final receipt | State |
|---|---|---|
| ProtectedBoundarySeedTarget | build/ProtectedBoundarySeedTarget-001.json | ZERO; exact raw before proof |
| ProtectedBoundarySeedCutoff | build/ProtectedBoundarySeedCutoff-002.json | ZERO |
| ProtectedBoundarySeedExtension | build/ProtectedBoundarySeedExtension-002.json | ZERO |
| ProtectedBoundarySeedMain | build/ProtectedBoundarySeedMain-002.json | ZERO; actual producer |
| AuditProtectedBoundarySeed | build/AuditProtectedBoundarySeed-001.json | ZERO |

Gate: **ALL58 / private0 / generated7 / closure47370 / std3**, **12 actual suppliers / 1 exact frozen raw**. It traverses the actual full type/value dependency closure without skipping unknown constants. All owned public/private/generated declarations are checked for only `propext`, `Classical.choice`, `Quot.sound` and absence of new axioms, unsafe, partial or implementedBy replacements. Unsafe constants are rejected from the actual closure.

The gate also inspects the frozen raw body itself: local `ContDiffOn` must occur and global `ContDiff` must NOT occur as a requirement on f. The actual Urysohn supplier is checked to come from `Mathlib.Geometry.Manifold.PartitionOfUnity`, not a local substitute. The actual support-neighbourhood smoothness, compact-image bound and norm-scaling proofs are required in the producer's closure. All checks actually passed.

`environment/verify_receipts.py` actually passed final source/post-source/snapshot, logs, environment/post-environment/snapshot, wrapper and first-effective-object checks, frozen raw Git bytes, preserved aliases/path tail and absence of same-name provider shadowing. It pins seven selected existing Mathlib source/object pairs and Mathlib git HEAD `56a005855ea17e0b0958f73ec801ae140b0a1679`. Mathlib was imported from the validated existing environment; no fresh Mathlib rebuild or new library source-to-object compilation receipt is claimed. Every owned compiler proof has a fresh source-bound receipt.

All owned build logs are explicitly unignored and preserved. Five final modules took eight official compiler attempts. Cutoff001 used the wrong named radius argument for isClosed_sphere, Extension001 needed normalization of function-zero evaluation, and Main001 needed an explicitly typed real constant smooth function for smul inference. These were concrete elaboration repairs, with every source snapshot/log/receipt retained and no raw weakening. All finite guards remain 240 seconds / 8 GiB / 8 million heartbeats. No model was spawned, provider installed/restarted or whole library rebuilt.

## Git/source checkpoint

- Frozen new raw: `ecdbd85da321a161f77e6f646d39d79379c129b8` (actual Target001 before Core).
- Main source/receipt/object: `source/ProtectedBoundarySeedMain.lean`, `build/ProtectedBoundarySeedMain-002.json`, and ignored runtime object `objects/ProtectedBoundarySeedMain.olean`.
- Exact evidence: VERIFICATION.json, environment/mathlib_selected_providers.json, ACTIVITY.json and HANDOFF.json.
- Parent hosts the proof; this author made no commit or push. No foreign scope, old proof, checkpoint, chart, source or worktree was overwritten.

## Current-route progress and honest remaining scope

The physical prescribed Gamma ↔ ORIGINAL-source graph homotopy in the SAME U and complement of the WHOLE cap/g has already been proved by root at **f9348f9f58e6564ea37a7b433a282fc923b521a2**. This is DONE and is not reported as a current missing homotopy. Older reports preserve their historical status; this new checkpoint records the subsequent closure. This generic seed does not reprove or substitute for that physical result.

This packet proves actual global protected h0 from a locally smooth germ. It does not alone prove the original Dov-germ/whole-foot adapter or complete the separately owned masked-Sard assembly of a finite-regular protected field; their actual current sources/receipts determine those separate statuses. The existing actual native variable-field Euler identity can consume the real regular field once that assembly supplies its explicit inputs.

No conclusion that the resulting whole field has no zeros, that its boundary degree is zero, that the ambient relative pairing/linking vanishes, that the native free-frame ambient factor is +1, or that the prescribed Whitney obstruction vanishes is made here. Actual cap repair, embedded Whitney/DET, infinite Casson standardness/controlled shrinking, actual handle cancellation/same-W product and the full original theorem are not supplied by this generic seed.

## Handoff

The exact seed task is complete and its exclusive writer is released. Root may host the full packet and the active actual-field assembly may consume Main immediately. Do not reopen the already completed physical Gamma complement-homotopy gap or confuse this seed with a zero-framing proof.
