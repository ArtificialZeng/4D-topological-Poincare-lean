# Actual interior clearing pushforward

Author-verified proof of both frozen targets; ALL14 standard axioms/safety, private 0, generated 1. All five final modules compiled under the configured official Lean 4.35 with zero warnings. Independent semantic acceptance is pending. The original Freedman/Poincare theorem is not claimed complete.

## Exact result and consumer

Namespace: `Poincare4D.ActualInteriorClearingPushforward`.

`regularStep_postcompose` transports the existing `RegularStep` through a smooth local diffeomorphism from the working region Y to the original manifold X. It composes the very same real-time family G with e and preserves its same compact source support S and its same pointwise protected set P. Each resulting time slice is continuous from compact N to Hausdorff X, so `Continuous.isProperMap` proves its properness internally. No properness of e or compactness of X is assumed. This core regular-step lemma does not require e to be injective; injection is needed for the other clearing conclusions.

`clearingConclusionsPushforwardTarget_holds` transports the actual cleared result along an injective local diffeomorphism. Given each original disk delta and its lifted representative deltaI agreeing after e on the whole closed unit disk, it proves the original-disk interior disjointness, relative homotopy, pointwise P fixation, full `BoundaryAgreement` (all boundary fibers and source-neighborhood equality germs), and `RegularStep` for e composed with fI and gI. The family may be empty. The set-theoretic helper lemmas in fact do not require the family to be finite.

`original_clearing_pushforward` is the direct assembly interface: it accepts the named original map f and its pointwise equality with e composed with fI, and returns a continuous map g in X with the pointwise formula g = e composed with gI, together with all these original conclusions. The original support, source, protected set, disk parameters, and boundary values are retained.

The literal exported statements are `actual_regular_step_pushforward` and `actual_clearing_conclusions_pushforward`. Both exactly expand their frozen target bodies; the compiled audit checks their types against the corresponding Main theorem. Existing `ManifoldDiskPosition.RegularStep`, `ManifoldFiniteFamilyDiskClearing.BoundaryAgreement` and `ContinuousMap.HomotopyRel` are used directly, with no replacement relation. The actual `NoncompactFiniteRegularClearing` and `FamilyPosition` definitions were read to match the downstream result interface; no new reference-chain build was needed.

## Scope boundary

This is a theorem transporting conclusions already produced by the actual working-region clearing. It neither assumes a cleared map in an upstream existence theorem nor proves that upstream existence by itself. The parent's actual assembly must supply the real gI and its existing clearing conclusions. By agreement with root, full `FamilyPosition` stays in Y and is not transported in this scope. The resulting g may be immersed without being embedded. No embedding, ambient isotopy, DET, Casson or full original theorem conclusion is claimed.

## Recorded verification and failures

Final receipts: Target001, Core003, Main002, Raw001 and Audit001. The target was compiled and frozen before Core was written. `verify_evidence.py` checks current source/snapshot/receipt/object/environment agreement, local import build order, exact target hashes and literal raw bodies, and the five direct supplier pins. It does not rebuild any dependency or audit a reference bank.

Three failed attempts are preserved: nonexported PushforwardProbe001 tried some unavailable API names; Core002 placed an `omit` command between a documentation comment and its theorem (a parser error); Main001 omitted the explicit source parameter N in two target applications, producing stuck ChartedSpace inference. Core001's three unused-section-variable warnings are also retained. Core003 removes those unused assumptions without changing the mathematics. Main001 ran against the earlier successfully built Core001 and failed; the accepted Main002 was built after the final Core003, and the verifier checks that order. The diagnostic probe is retained under `probes/` and imported by no production module.

All build logs are retained in place and copied byte-for-byte to tracked `.output.txt` files. Only standard `propext`, `Classical.choice` and `Quot.sound` appear in transitive axiom checks of all owned declarations, including the generated target proof. The audit rejects owned axioms, unsafe/partial declarations and implementedBy substitutions. No Git index, foreign scope, new model, dependency source or public push was used during proof development.
