# LEAD-CX-PCOLL-A2 revision 2 plan

Claude is lead. Scope-local work only; no network, agents, Git mutation, environment edits, or dependency rebuilds. Original `poincare_4d_topological` remains incomplete.

## Field suppliers

| Field | Supplier / required new work |
| --- | --- |
| `ε`, `ε_pos`, `ε_lt`, `ε_small` | New positive minimum construction using radius positivity and strict radius bound. Width can subsequently shrink using accepted `ParentCollarR2.restrict`. |
| `η₀`, `η₀_pos`, `η₀_small` | Junction hypothesis supplies a scale for each junction. NEW common-scale transport or symmetry is required before using a single scale in both pinned cones. Also require negative-sign scale < 9/1000. |
| `κ`, `lam`, `lam_profile` | Accepted `RevPC.exists_profile`, NEW positive scaling to any prescribed positive Lipschitz constant and positive bound. |
| `cone_fits` | NEW scalar minimum: κ < η₀/8 and ε ≤ η₀/2. |
| `G` | NEW piecewise construction, periodic reduction to [0,1), closed core trace, corrected local inclusion, outside inclusion, two redesigned cones. Prove all membership obligations first. |
| `periodic` | NEW phase reduction identities. |
| `inj` | Accepted corner injectivity and junction injectivity, outside local injectivity; NEW global separation and cross-piece overlap proof. |
| `emb` | Accepted corner homeomorphism and junction openness; NEW closed-core continuity, boundary-relative openness and all gluing charts. |
| `trace` | Accepted `RevPC.collarRealR_core`, `RevPC.jPolarR_core`, R2 sanity `jPolarR2_core`; NEW conversion to block quotient attach map. |
| `boundary` | NEW coordinate/quotient membership analysis for all pieces. |
| `off_tubes` | NEW tube separation and boundary/core classification. |
| `off_outer` | NEW separation from the corrected outer mark. |
| `local_formula` | NEW piecewise branch and overlap equality, then definition of G. |
| `outside_formula` | NEW piecewise branch and overlap equality, then definition of G. |
| `cone_formula` | NEW piecewise branch and overlap equality, using accepted `jLocalR2_far` and the uniform junction hypothesis. |
| `smooth_neg` | Accepted `pcollCornerSmoothTarget_holds`, `pcollA3OutsideTarget_holds`, assumed `pcollA3JunctionTargetR2`; NEW canonical block chart compatibility and all overlap transitions. |

## Module sequence

1. `PCA2Profile`: scaled admissible profiles, weakened Lipschitz constants, and scalar smallness data.
2. Subsequent `PCA2*`: actual common junction scale and piecewise block construction only if the interface can be closed.
3. `PCA2Audit`: throwing transitive axiom audit of every owned declaration, exact final theorem if established.

Every module is at most 400 lines and has at most three official attempts. Record every official receipt in REPORT and HANDOFF. Probe runs are diagnostic only. No claim that local diffeomorphism implies global separation.

## Final execution status

Completed and audited PCA2Profile, PCA2Formula, PCA2Width, and PCA2Junction (18 hand-written theorems). PCA2Candidate exhausted three failed official attempts and is preserved unbuilt. PCA2Audit attempt 002 passes for the four compiled support modules only. The requested A2 implication and every global collar field beyond scalar data remain open; candidate periodicity/trace scripts are not accepted because the module did not compile. See HANDOFF.md for the exact stop and remaining proof obligations.

## Continuation allocation (Claude, 2026-11-13)

Accepted support is frozen; PCA2Candidate remains frozen and unbuilt. New module caps: 300 lines, three official attempts each for PCA2Coords, PCA2Transition, PCA2Separation, PCA2Embedding, PCA2Smooth, PCA2Main. Each built module gets a separate throwing audit and updated report/handoff.

Frozen junction quantifier rechecked: `∀ negative j ρ, ρ < 1/16 → ∃ η₀ c, ... ∀ δ lam L κ, ...`. There is no universal η₀ parameter. Reapplying the hypothesis cannot by itself certify a chosen minimum scale. This does not establish impossibility of A2; a mathematical transition or scale-uniformity lemma remains required.

## Continuation terminal status

PCA2Coords stopped after three failed official builds (1,1,1), exact 003 source preserved. PCA2Transition compiles (001 exit 0), supplying common-half smoothness/invertibility and an exact shell scale-discrepancy identity; its full allocated annulus obligation remains open. Cumulative PCA2TransitionAudit 001 exit 0. Separation/Embedding/Smooth/Main blocked and not started. Frozen A3 is existential in eta, so prescribed-minimum-scale reapplication is not justified by its universal profile quantifiers. Requested A2 implication remains unproved.

## Continuation 2 — fresh allocation

Freeze PCA2JunctionUniform (same analytic body, one eta/c for both j), probe before every official build. Preserve excluded Candidate and Coords. New Coords2 has a fresh three-official-attempt budget. Then construct actual separation/embedding/smoothness and Main on junctionUniformTarget; report every unresolved input explicitly.

## Continuation 2 terminal status

Uniform statement freeze and forgetting proof DONE. Coords2, UniformData and all scalar preparation compile. Separation compiles with actual map periodicity/trace and all three pinned formulas, conditional on actual cone membership. Embedding and Smooth provide genuine local analytic results, not full block/global fields. Main compiles a collar constructor and a conditional target reduction requiring UniformAssemblyAvailable; that additional strong assembly input is UNPROVED. The requested uniform-only A2 theorem is absent. Final MainAudit 001 exit 0, only standard axioms, exact target absence logged. Remaining work: actual cone polar bounds and six global fields.
