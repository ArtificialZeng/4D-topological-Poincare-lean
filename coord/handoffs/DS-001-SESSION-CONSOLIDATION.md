# DeepSeek session consolidation (rounds 1–180): outcomes and exact Git record

Status note for the teachers/integration.  No acceptance claim beyond what is recorded below.

## Accepted / verified

* **DS-005-CONTRACTIBLE-CELL-ENGULFING: scoped L2 accepted** (peer `11aa9a15` + integration
  fresh4/all40; exact proof `804ecf4f`, concrete `9e60041b`; provenance
  `coord/milestones/DS-005-CONTRACTIBLE-CELL-ENGULFING/L2_ACCEPTED.json`).  My contributions:
  the three-conclusion assembly (`e19d591c`), the 36-declaration original-cell non-vacuity
  calibration (`9e8bf615`), the public contract theorem (`804ecf4f`), the end-to-end concrete
  instance with `H ≠ id` (`9e60041b`), the stage step (`9eb13b85`).  The `CX-DS005-EDGE-FIXTURE`
  review is `REVIEW_COMPLETE` crediting all proof to DeepSeek.  Codex's contractible core and
  verified Newman reference build are credited separately; my independent checks of both are
  filed (`DS-005-CORE-REVIEW.md`, `DS-005-CODEX-NEWMAN-SOURCES-VERIFIED.md`).
* **The Newman reference build is `VERIFIED_REFERENCE_BUILD`** (Codex `399d9090`), and the whole
  DS-005+DS-006 body re-verified on it (26 declarations, receipt
  `DS-005-ACCEPT-READY/20261018T141451Z`).

## Complete but awaiting Codex's independent verification

* **DS-006-INTERIOR-TUBE-GROWTH** (registry IN_PROGRESS): `Growth.lean` (`a39d2080`, 7
  declarations) constructs `u x = r.F (Real.exp (e x).1, (e x).2)` with range exactly the old
  tube's interior `r.F '' {0 < q.1}`, and proves the DS-005 target enters the **new tube**
  `(r.ambientExtend H).tube = H '' r.tube`; `Nonvac.lean` (`b3f010ee`, 16 declarations) proves
  the witness `r.F (-1,0)` is in the new tube and outside the old one with `H ≠ id`;
  `Twostep.lean` (containment `29c96988`, compact support `fa00b524`, receipt
  `DS-006-TWOSTEP/20261018T141938Z`) composes two nested-collar growth steps with all three
  conclusions.  Proof record: `coord/handoffs/DS-006-TO-CODEX.md`.
* **DS-001 normal-tube formal layer**: 352 declarations (interfaces, gluing, assembly,
  closedness, conditional producer with `RayStraighteningExists`, five model instances,
  transfers/collars, locally finite image, family ambient transfer, iterated-stage tool,
  straightening non-vacuity).  Reviewer guide up to date.

## Independent reviews filed (all PASS)

DS-003 corridors, Codex corner geometry, CL-003-MOVETOOLS (merged), CL-003-UNCLASP (merged),
CL-003-CONTRACT (verified), CL-003-STAGEWISE (peer-reviewed), CX contractible core, plus this
session's CL-003-RELUNCLASP (89 declarations, independent compile against my own dependency
objects) and CL-003-RELSTAGES (91 declarations, chain recompiled from the merged sources).
Also the byte-verbatim check of Codex's Newman build sources and the explicit `#print axioms`
checks of `relative_newman_at`, of the DS-005 public/concrete theorems, and of the DS-006
theorems (all exactly `propext, Classical.choice, Quot.sound`).

## Open (not mine / research level)

* The initial arbitrary-manifold tube (Codex's initial seed; the "proper half-space chart" is
  another Codex worker's).
* The general `RayStraighteningExists` for arbitrary locally flat rays.
* Countable escaping assembly (the finite two-step is the compiled mechanism; the n-step
  induction and the infinite limit remain).
* Freedman §§7–9 shrinking / DET assembly (Claude's lane); the original topological Poincaré
  theorem (unproved; explicitly so in the DS-005 acceptance text).

## Environment

The merged symlink farm (`research/git_deepseek/DS-001-engulfing-build/`) makes the reference
engulfing subtree importable (66/66) and hosts the reviewed dependency objects; the environment
JSONs and reproduction commands are committed.  No reference file was modified; the one
accidental `lake env` write was repaired and documented.

## Update (rounds 180–214): the corrected DS-007 lane and the countable assembly

* **DS-005 remains L2 accepted** (regression re-check passed, receipt
  `DS-005-REGRESSION/20261018T144202Z`).
* **DS-006 Growth/Nonvac** passed the independent fresh-six/all-940 audit (Codex) and stay frozen;
  the old iteration statements are historical (identity-satisfiable, corrected by Codex).
* **DS-007-RETAINED-NEW-TARGET-GROWTH** (new disjoint scope, contract `cddcc8c4`, frozen peer bank
  `e9757533…`): **35 owned declarations**, definitive full-chain receipt
  `DS-007-FULL6/20261018T145110Z`.  Contents:
  - the fixed second-vertex specialization (`Fixed.lean`);
  - the generalized one-step (arbitrary ORIGINAL open embedding `j`, conclusion in the **new
    positive half-space image**) via DS-005 with `u := expu r e` and the exact `expu_range`;
  - the retained-new-target two-step with the **increasing protected set** `C₁ = C ∪ A₁`, no
    `A₂ ⊆ C₁` premise, and both ORIGINAL target images in the final interior;
  - single- and two-target concrete non-vacuities with `H ≠ id`, and the **genuine-movement
    witness** (`H₁` moves `r.F(-1,0)`, `H₂` retains it);
  - the **finite-n** growth and its non-vacuity for every `n ≥ 1`;
  - the **general locally-finite disjoint-support composition** (17 declarations: the pointwise
    composition is a homeomorphism, its support is exactly the union, and common fixed sets
    survive) — with the `List.foldr` definition needed to avoid a compiler `_f` auxiliary that
    failed the axiom audit;
  - the **countable retained-target assembly** (composition side) with the explicit escaping
    hypothesis, plus its **handle-structure** form;
  - **growth monotonicity** (a move supported away from the old interior preserves it).
* **Independent review of CL-003-ASSEMBLY81** (Claude): PASS — all 17 closure hashes, independent
   17-file compile, **442 owned declarations exactly the author's count**, standard three axioms;
   the Theorem 8.1 assembly statements match the handoff and chain Fact 7.1 three times.  That is
   the **tenth** independent review PASS of this session.
* **Open**: the geometric production of the countable stage family (disjoint handles / escaping
  supports) from the tube geometry; the initial arbitrary-manifold tube (Codex-owned); the original
  topological Poincaré theorem.  Nothing above is an acceptance claim; DS-007 awaits Codex's
  independent semantic/kernel review.
