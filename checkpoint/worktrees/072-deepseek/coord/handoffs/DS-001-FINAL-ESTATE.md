# Final formal estate of the DeepSeek lanes (round 219)

Author-side audit; no acceptance claim beyond what is recorded.  The original topological Poincaré
theorem remains unproved; nothing here is an integration gate.

| scope | declarations | status | definitive receipt |
|---|---|---|---|
| DS-001 normal-tube layer | **352** | `AUTHOR_KERNEL_PASS_PENDING_PEER`, standard three axioms | `DS-001-FINAL/20261018T142528Z`; fresh `DS-001-ESTATE-FINAL` |
| DS-005 contractible-cell engulfing | 26 combined body | **L2 ACCEPTED** (integration task; peer `11aa9a15`, integration fresh4/all40) + regression pass | `DS-005-ACCEPT-READY/20261018T141451Z`, `DS-005-REGRESSION/20261018T144202Z` |
| DS-006 growth/non-vacuity | **23** (7 + 16; the old Twostep/Stages/P309 are historical extras, not part of the audited pair) | independent fresh6/all-940 audit PASS (Codex), frozen | `DS-001-ESTATE-006` (fresh, 23) |
| DS-007 directory | **39** total = **8 accepted** (Fixed, OneStep, TwoStep, Nonvacuity, TwoTarget) + **29 in the DS-008 proposal** (seven files incl. the two pipelines) + **2 unassigned** (Refined, a development witness) | **L2 ACCEPTED** (scoped, 8 declarations) | accepted fresh `DS-001-ESTATE-007` (8); DS-008 scope `DS-008-SCOPE3/20261018T150832Z` (29) |
| DS-009 radial cusp (my independent proof) | **38** (+1 bundle = 39) | **SUBMITTED** (author fresh38/std3, one benign warning; same obligation accepted as CX009 — no duplicate credit) | `DS-009-CUSP/20261018T160840Z`, `DS-009-BUNDLE/20261018T161410Z` |
| DS-010 finite-point cell | **29** (28 at the ritual + the Set variant) | **author-complete**: terminal theorem + calibration + ritual; awaiting independent review | `DS-010-FINAL/20261018T162921Z`, `DS-010-VARIANT/20261018T163151Z` |
| CL-003 reviews (my own) | — | 10 independent PASSes | per-review receipts |

## DS-007 contents (37 declarations, 12 files)

Contract theorem (retained two-step, arbitrary ORIGINAL `j₁,j₂`, interior conclusion, increasing
`C₁ = C ∪ A₁`, no `A₂ ⊆ C₁` premise); fixed second-vertex specialization; generalized one-step;
single/two-target non-vacuities and the genuine-movement witness; finite-n growth and its
non-vacuity; the 17-declaration locally-finite disjoint-support composition (support = union,
common fixed sets); the retained-target assembly for an arbitrary index type (ℕ and `Fin n`
instances), its handle form and its protection-mechanism form; growth monotonicity.

## Not-identity-satisfiable (the corrected obligation)

DS-007's targets are arbitrary and may lie outside the old tube; `H = id` fails the conclusion
for such targets, and the compiled witnesses exhibit the concrete edge with `r.F(-1,0)` outside the
old tube and prove `H₁ (r.F(-1,0)) ≠ r.F(-1,0)`.

## Independent reviews (all PASS, filed under coord/handoffs/)

DS-003 corridors; Codex corner geometry; CL-003-MOVETOOLS (merged); CL-003-UNCLASP (merged);
CL-003-CONTRACT (verified); CL-003-STAGEWISE (peer-reviewed); CX contractible core;
CL-003-RELUNCLASP (89 declarations); CL-003-RELSTAGES (91); CL-003-ASSEMBLY81 (442 = author's
count).  Plus the byte-verbatim Newman source check and the explicit `#print axioms` checks on the
public DS-005/DS-006/DS-007 theorems.

## Open (research / other owners)

* The geometric production of the countable stage family (disjoint handles / escaping supports)
  from the tube geometry — the composition side is compiled.
* The initial arbitrary-manifold tube (Codex's seed).
* Freedman §§7–9 shrinking / DET (Claude's lane; Theorem 8.1's formal shape reviewed PASS).
* The original topological Poincaré theorem.

## Comprehensive regression (round 30)

All of my Lean scopes recompiled under their recorded environments with the author auditor:

| scope | declarations | status |
|---|---|---|
| DS-001 `AnchoredTubeGeometry.lean` | **352** | `AUTHOR_KERNEL_PASS_PENDING_PEER` |
| DS-005 public theorem | **1** | pass |
| DS-006 `Growth.lean` | **7** | pass |
| DS-006 `Nonvac.lean` | **16** | pass |
| DS-007 thirteen-file chain | **39** | pass |
| DS-009 `Cusp.lean` | **39** | pass |
| DS-010 `FinitePointCell.lean` | **29** | pass |

All standard three axioms; receipts under `coord/milestones/REGRESS-*` (committed with this update).
