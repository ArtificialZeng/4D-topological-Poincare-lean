# LEAD-CX-CYLSPHERE author report

Status: AUTHOR_VERIFIED; ready for Claude's independent review/integration.
Helper A8 is complete. The original Poincare theorem remains outside this result.

## Delivered interface

Import `CylSHomeo`. In namespace `Poincare4D.Thm51Rows34`:

```lean
cylinderSphereHomeomorph :
  CylinderSphere ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

cylinderSphereHomeomorph_apply (p : CylinderSphere) :
  (cylinderSphereHomeomorph p : EuclideanSpace ℝ (Fin 3)) =
    ‖CylSv p‖⁻¹ • CylSv p
```

`CylSv p` is exactly `WithLp.toLp 2 ![(p.val.1 : ℂ).re,
(p.val.1 : ℂ).im, (p.val.2 : ℝ) - 1/2]`. The audit checks this by reflexivity.
There are no additional mathematical hypotheses or unresolved proof obligations.

## Proof

- `CylSGauge` defines the specified square-root/max gauge, proves its continuity,
  nonnegativity, positive homogeneity, and zero iff zero. `CylSN_eq` identifies
  the planar square root with the complex norm.
- `CylSMaps` proves the exact boundary/gauge-unit equivalence using the unit disk
  and interval bounds. It proves nonvanishing and injectivity of centred
  coordinates and reconstructs every gauge-unit vector as a boundary point.
- `CylSHomeo` defines the Euclidean normalization and gauge normalization, proves
  both inverse identities, and establishes forward continuity. The boundary is
  closed in the compact solid cylinder; the continuous equivalence into the
  Hausdorff round sphere therefore gives the homeomorphism. The application
  formula is definitional.

## Verification

| Module | Lines | Final successful probe | Official receipt | Exit |
|---|---:|---|---|---:|
| CylSGauge | 58 | 004 | build/CylSGauge-001.json | 0 |
| CylSMaps | 109 | 006 | build/CylSMaps-001.json | 0 |
| CylSHomeo | 73 | 008 | build/CylSHomeo-001.json | 0 |
| CylSAudit | 78 | 010 | build/CylSAudit-001.json | 0 |

All official builds passed at their first attempt, with no warnings. Earlier
probe-only failures and their source snapshots/logs are preserved in
`dev/probe/runs/`; no official failure/strike occurred.

The throwing audit verifies exact consumer types and rejects forbidden owned
constants and nonstandard transitive axioms. It checks both named roots and all
56 declarations in the three proof modules. Closure sizes: homeomorphism 19,442;
application theorem 19,443; all owned 19,541. Each closure uses exactly
`propext`, `Classical.choice`, `Quot.sound`. Unsafe/partial declarations are
rejected in the traversed closures; owned axioms and implementation overrides
are rejected. The audit module introduces zero persistent local declarations.

The final source/object hashes match the successful receipts; see
`MANIFEST.json`. Every source module is below 300 lines. Static inspection finds
none of the prohibited declaration/tactic tokens.

## Provenance and boundaries

The supplied environment was used unchanged. The resolved `R34Row3.olean` is in
`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_thm51_rows34/objects`.
No dependency was rebuilt. Lean was invoked only through the provided probe and
official build wrappers, with their 240-second/8-GiB watchdogs.

All writes stayed inside `research/git_codex/lead_cylinder_sphere`. No network,
installs, environment edits, Git mutations or subagents were used. No leader
allocation or external file was changed. Independent review/integration is pending.
