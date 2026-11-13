# HANDOFF — LEAD-CX-PCOLL-A2 R2

Status: **PARTIAL / BLOCKED at the prescribed three-strike limit for PCA2Candidate**. No questions pending. Stop here; no task dispatch or priority change.

## What the lead can use

Official successful modules (current exact bytes):
- `source/PCA2Profile.lean` — flexible profile scaling and every scalar smallness inequality.
- `source/PCA2Formula.lean` — depth bound and exact inner/far/outside cone identities.
- `source/PCA2Width.lean` — arbitrarily small width follows from one genuine collar; G is preserved exactly.
- `source/PCA2Junction.lean` — simultaneous two-junction profile preparation and injectivity for the common-scale cone on the common half-box.
- `source/PCA2Audit.lean` — successful throwing audit of those four modules, official `build/PCA2Audit-002.json`, exit 0. Only the three allowed standard axioms; closure 42753 constants.

Exact final conditional theorem: `Poincare4D.ParentCollarLead.PCA2.prepare_junctions`.
Hypotheses: `pcollA3JunctionTargetR2`, `negative : Bool`, real δ, ρ, ε₀, and **0 < δ; δ < ρ; ρ < 1/16; 0 < ε₀**. Conclusion is `Nonempty (PCA2.JunctionPreparation negative δ ρ ε₀)`, NOT a ParentCollarR2.

Requested `pcollA2TargetR2_of_junction` is absent/unproved. Original `poincare_4d_topological` remains INCOMPLETE.

## Exact stop and next mathematical obligations

`source/PCA2Candidate.lean` remains the exact third-attempt source. Official exits 1,1,1, latest `build/PCA2Candidate-003.json`. No fourth attempt is authorized by this task cap. Last name error is line 37: `Metric.mem_closedBall_zero_iff.mpr`. The unqualified root lemma used by accepted files is the likely fix; not compiled here. The candidate and its trace/periodicity scripts have NO successful receipt and are excluded from the successful audit.

A fresh authorized continuation must still:
1. Repair/elaborate the candidate without representing its fallback branches as genuine geometry.
2. Prove local/cone/outside coordinate membership throughout the assigned pieces and remove all parent-side fallbacks.
3. Control the common-scale transition annulus. The A3 hypothesis supplies separate cutoff scales; the proved scale transport covers only the common half-box. Taking a minimum alone does not transport the map-dependent certificate on the full new box.
4. Prove global and cross-piece separation, boundary/off_tubes/off_outer, and all periodic pinned formulas.
5. Prove phase-window open embeddings including the closed core, plus canonical negative-depth smooth compatibility.
6. Construct the actual ParentCollarR2, invoke the proved width reduction, and audit the exact requested implication.

These are unproved obligations, not a claimed logical impossibility of the target. See PLAN.md for every field supplier and REPORT.md for exact statements, audit scope, and all receipts. All WIP and failed snapshots are preserved.

## Official exit codes

- `PCA2Profile`: 001: 1, 002: 0
- `PCA2Formula`: 001: 1, 002: 0
- `PCA2Width`: 001: 0
- `PCA2Junction`: 001: 1, 002: 1, 003: 0
- `PCA2Candidate`: 001: 1, 002: 1, 003: 1
- `PCA2Audit`: 001: 1, 002: 0

All writes stayed inside the assigned scope. No network, agents, Git state changes, dependency rebuilds, or environment edits. All modules ≤400 lines. No watchdog kills.
