# LEAD-CX-H1-I2, continuation 2 (lead: Claude, 2026-11-16): `NetworkLeaf` and the transfer leaf (the arc leaf goes to another worker)

Accepted (gate `AcceptH1I2Reduction`, commit `c5c8616aae`): `improveTargets_of_geometry`, the frozen statements, `i2GeometryW_of_leaves`, the
Inv1/Inv2 transfer, compact frontier and finite-component lemmas. `H1I2Arc`, `H1I2Network`, `H1I2Transfer` are EXCLUDED (three failed
official builds each; keep the sources, never import them). Same scope, boundaries, prefix `H1I2`, output cap 8 KB. NEW RULE for this run:
probe every module until `exit=0` BEFORE any official build (your three leaves burned their strikes on official builds that had not passed
a probe). `ArcSiteLeaf` is now another worker's task: do not work on it.
1. `NetworkLeaf R` (new modules `H1I2Local*`, `H1I2Net*`, ≤ 300 lines each). Your stop reason was the missing local path-connectedness of
   an arbitrary neat `X` near its frontier. Supplier: the ACCEPTED compact level collars — `hcCompactLevelCollarsTarget_holds` (scope
   `codex-3/research/git_codex/lead_h1_level_field`, module `HLFMain`, on your path) and its consumer form `handleCollarTarget_holds`: near the
   compact frontier `{ρ = c}` the collar flow gives coordinates `frontier-neighbourhood × (−ε, ε)` in which `X` is `{s ≥ 0}` (or `≤`), so every
   frontier point has a neighbourhood basis of sets whose intersection with `X` is path connected, and each component of `X` near the frontier
   is open-closed. Steps: (a) local product structure of `X` at frontier points from the collar; (b) `X` is locally path connected; with the
   compact frontier, the components of `X ∩ band` meeting the frontier are finitely many; (c) the finite network of paths between component
   representatives (existence of paths from the `InvUpTo 1 n X` hypothesis: say exactly which clause gives them), disjoint supports by
   shrinking (paths are compact; choose disjoint open neighbourhoods after making the paths disjoint — if disjointness of the PATHS is not
   available from general topology alone, say so and state the minimal extra lemma, e.g. general position of paths in dimension 5).
2. `ComponentTransferLeaf U` / `GraphReplacementLeaf U`: your `H1I2GraphReduction` reduces the first to the second; prove the second:
   replacing each path by the handle core with the same endpoints in the same support preserves `InvUpTo 2 n` (π₀ statements only: the
   union with a connected set meeting the same two components has the same component structure; use your accepted core-transfer lemmas).
3. Update `i2GeometryW` status: a compiled theorem with ONLY `ArcSiteLeaf U` as hypothesis if 1–2 succeed. Audit `H1I2Audit2`, `REPORT.md`
   (40–70-line Mathlib-level sub-lemmas for a weaker prover: exact statements and hints), `HANDOFF.md`. Final message (≤ 20 lines).
