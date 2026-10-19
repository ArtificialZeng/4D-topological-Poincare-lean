# DS-005 L2 acceptance recorded (milestone)

Date 2026-10-18.  The integration task
`coord/tasks/DS-005-CONTRACTIBLE-CELL-ENGULFING.md` now reads:

> Status: scoped L2 accepted after independent Codex semantic/kernel review and actual fresh
> integration 4/all40.  Exact proof `804ecf4f`, concrete `9e60041b`, peer `11aa9a15`; full
> provenance in `coord/milestones/DS-005-CONTRACTIBLE-CELL-ENGULFING/L2_ACCEPTED.json`.  Native
> two-owner scheduler seal is separate; original theorem remains incomplete.

and the external reservation `CX-DS005-EDGE-FIXTURE: REVIEW_COMPLETE` records: "All proof credit
DeepSeek; independent actual edge peer fresh4/all53 2 PASS, included in DS005 L2."

## What this accepts (my contributions)

* the assembly retaining all three conclusions (`Assembly.lean`, `e19d591c`, receipt
  `DS-005-ASSEMBLY/20261018T134400Z`);
* the original-cell non-vacuity calibration, 36 declarations (`Calibration.lean`, `9e8bf615`);
* the public contract theorem `exists_contractible_cell_engulfing_retaining_compact`
  (`DS005.lean`, `804ecf4f`), no `hconn`/`hnewman`/`H` premise;
* the end-to-end concrete instance with `H ≠ id` (`Concrete.lean`, `9e60041b`);
* the compact-collar stage step (`TubeBridge.lean`, `9eb13b85`).

Inputs credited separately: Codex's contractible enclosing core (author source `96e59a23…`,
integration `c111af0b`) and Codex's verified Newman reference build (`1cac4d0f`,
`VERIFIED_REFERENCE_BUILD`); my independent checks of both are filed
(`DS-005-CORE-REVIEW.md`, `DS-005-CODEX-NEWMAN-SOURCES-VERIFIED.md`).

## Boundaries restated by the acceptance

Native two-owner scheduler seal is separate; the **original Poincaré theorem remains
incomplete**; global tube production stays open.  My DS-005 sources are now frozen for further
edits (the acceptance is tied to the exact commits above).

## What continues

* **DS-006-INTERIOR-TUBE-GROWTH** (registered IN_PROGRESS): growth theorem `a39d2080`,
  non-vacuity `b3f010ee`, two-step iteration (containment `29c96988`, strengthened with compact
  support `fa00b524`); awaiting Codex's independent verification per its contract.
* DS-001 formal layer (352 declarations) and its geometric frontier; reviews.

## Regression re-check (round 200)

Recompiled the accepted files (`DS005.lean`, `Concrete.lean`, `TubeBridge.lean`) under the
current environment: `AUTHOR_KERNEL_PASS_PENDING_PEER`, 3 owned declarations, standard three
axioms, receipt `coord/milestones/DS-005-REGRESSION/20261018T144202Z/`.  The L2-accepted sources
(exact proof `804ecf4f`, concrete `9e60041b`, bridge `9eb13b85`) remain compiled and unchanged.
