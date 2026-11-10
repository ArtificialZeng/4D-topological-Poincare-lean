# LEAD-CX-SKELETON — compiled conditional skeleton

**The original theorem is INCOMPLETE. This packet proves no node and no
unconditional mathematical result.** It supplies the requested top-down map,
compiled DESIGN-OPEN signatures where geometry is missing, and only the
already available last implications.

Scope: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_section10_skeleton`.
All writes stayed inside this scope. No environment edits, Git state changes,
installs, configuration changes, sub-agents or dependency rebuilds were made.
The restored environment was used unchanged.

## Deliverables and node status

`SKELETON.md` gives the source sentence locations on printed pp.440–451,
mathematical content, same-object bindings, ledger ownership, partial existing
theorems and every missing implication. `source/Section10Geometry.lean`
provides the data and explicit missing-definition signature;
`source/Section10SkeletonTarget.lean` provides H1–H9 and the exact existing
solver binders. `source/Section10Skeleton.lean` contains four implications.
`source/Section10SkeletonAudit.lean` is the throwing all-owned gate.

| Node | Statement status | Link status |
|---|---|---|
| H1 improved ends | DESIGN-OPEN | R→H1 and H1→H2 open |
| H2 blueprint / relative 2/3 presentation | DESIGN-OPEN | H2→H3 open |
| H3 both middle-level tower constructions | DESIGN-OPEN | H3+H4→H5 open |
| H4 flat framed threading and return transport | DESIGN-OPEN; separate input | H3+H4→H5 open |
| H5 deferred topological Whitney isotopy | DESIGN-OPEN | H5→H6 open |
| H6 actual exchanged, marked chunk products | DESIGN-OPEN | H6→H7 open |
| H7 actual compact block charts to P×I | stated; existence open | H7→H8 proved by reuse |
| H8 product of the same W | stated; existence open | exact universally quantified solver→H9 proved by reuse |
| H9 original conclusion | stated; INCOMPLETE | no unconditional proof |

**Critical qualification:** the seven fields of `MissingDefinitions R` are
uninterpreted, indexed relation signatures for missing geometry. H1–H6 are
schemas relative to a fixed external interpretation D, not completed faithful
predicates or verified existence claims. No D is supplied, existentially hidden,
assigned `True`, or used by an implication in this packet. An arbitrary
interpretation can misstate the intended geometry; semantic review and real
definitions are required before proving or consuming these targets. The rich
concrete structures retain the existing actual W, relative singular homology,
literal π₁ inclusions, sphere neighborhoods and existing tower consumer types.
Compilation does not settle those design obligations.

## Five main design decisions

1. **Keep the realization and all subsequent choices fixed.** H2 takes E,
   H3 takes B, H4/H5 take T, and H6 takes that B. The actual manifold is always
   `CappedCylinder U`. The solver quantifiers are aliases of the existing
   `OwnRealizationBlockCharts`/`OwnRealizationProduct`, including h, p, c, hc,
   U and R. A single local realization is never promoted to the universal
   theorem by quantifier weakening.
2. **Leave the compact-triad bridge open.** The proper exhaustion increases
   inward at both physical ends. `Relative23` is explicit preliminary data;
   `relative_morse` still owes a genuine relative handle filtration, all end
   critical points, collar comparisons and comparison with R.data/inputs/
   realization. Interior index normalization of g does not fill this gap.
3. **Distinguish geometric systems from model consumers.** Towers use the
   existing `TowerIn ... T 5` (six layers), and bare threading uses the actual
   `HandleThrough`. Group-ring/Whitney-framing/main-section correspondence,
   raw-versus-corrected Casson comparison, local flatness and return transport
   remain explicit missing relations. `ModelTowerStandard` transport is only
   a partial supplier, and H4 remains an independent deep input to H5.
4. **Retain marked sides and the actual H7 gap.** `TriadProduct` agrees with
   the prescribed side collar and lower marking. H6 has no target-valued
   charts or global interval map as input. H7 asks for the terminal's exact
   compact block charts to P×I. Yesterday's quotient realization is recorded
   only as partial progress, including its restrictive horizontal-face seams
   and the missing continuous one-/two-chunk normalization.
5. **Prove only the available final links.** `H7_to_H8` reuses the existing
   exhaustion construction and product theorem. The two solver links use
   `originalRealizationTerminal_holds` literally; the fourth theorem composes
   them. No theorem stands in for a missing geometric link. Safety/std3 and
   source/module provenance are checked separately from semantic faithfulness.

## Independent reviewer: check these first

1. Read `MissingDefinitions` and its seven field comments before interpreting
   any H1–H6 target. Decide the concrete definitions and nonvacuity obligations.
   In particular review `relative_morse` against lead note §3 question4.
2. Check Diagram10.6 from the primary scan, Spec5's three endpoint families,
   parity, the seven-arrow/eight-space convention and the M middle-level
   subdivisions. `deathSource`/`deathTarget` do not yet encode the diagram by
   themselves. The `closure` carving/exchange formulas are proposed conventions
   to check against actual collar/handle constructions, not established facts.
3. Review the correspondence between actual handles and the singular-homology
   basis/pairing, both tower constructions, union negligibility and the
   integral/mod-p duality argument. An arbitrary matrix or embedded tower
   family does not establish these correspondences.
4. Review the root marking, local flatness/Whitney framing and topological
   return/isotopy interfaces; the `LevelIsotopy.boundary` set must be identified
   with the actual boundary by the missing interpretation.
5. Compare H7 to the previous H7 packet's open point2 and verify the final
   quantifier aliases. No quotient-to-P×I normalization or unconditional
   terminal input has been produced.

No independent review was run: this run prohibited sub-agents and was limited
to statements. These are review instructions for the lead, not a dispatch.

## Official compilation and audit

Lean `4.35.0`, release commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, arm64 macOS; `--version` exit0.
Commands below were run sequentially after each successful prerequisite from
this scope using the provided `environment/build.py` (an earlier target import
attempt was premature; see failures below). All final snapshots match their
sources. The runner enforced 240s / 8GiB; no watchdog kills occurred.

| Command suffix | Accepted receipt | Exit |
|---|---|---|
| `Section10Geometry` | `build/Section10Geometry-003.json` | 0 |
| `Section10SkeletonTarget` | `build/Section10SkeletonTarget-002.json` | 0 |
| `Section10Skeleton` | `build/Section10Skeleton-002.json` | 0 |
| `Section10SkeletonAudit` | `build/Section10SkeletonAudit-001.json` | 0 |

Each full command is `python3 environment/build.py <suffix>`.
Maximum final observed RSS: 4,540,496KiB (about 4.33GiB).

The audit enumerated **362** declarations of the three mathematical modules,
including constructors, recursors, projections, generated/private names. It
throws for a missing/empty module, owned axiom, unsafe/partial/implementedBy
constant, or transitive axiom outside `propext`, `Classical.choice`,
`Quot.sound`. It prints all 11 node/solver names with their module and type,
checks supplier modules, and throws if each link does not actually reference
its specified existing supplier. All four links depend on precisely the three
standard axioms. The command-only audit introduces no mathematical declarations.

Success markers:
`SECTION10_CONDITIONAL_SKELETON_ALL_OWNED_SAFE_STD3_PASS` and
`DESIGN_OPEN_H1_H6; NO_NODE_PROVED; ORIGINAL_THEOREM_INCOMPLETE`.
This gate does not prove semantic equivalence of the missing relations,
nonvacuity, or a clean-checkout rebuild of the historical dependency closure.

Preserved unsuccessful attempts (all exit1; no module exceeded three attempts):

* Geometry001: grouped field syntax parsed as binders; expanded to individual
  structure fields. Geometry002: `Basis` needed the `Module` namespace.
  Geometry003 passed. No mathematical condition was removed to repair these.
* Target001: launched before the local Geometry object existed, so the import
  failed. Target002 was run after Geometry passed and succeeded. This was a
  local prerequisite-order error, not a failure of the restored environment.
* Skeleton001: the terminal's second conjunction projection left an unused
  universe metavariable. Specified universe0 for that projection and u for
  the original-conclusion projection; Skeleton002 passed.
* Import probe001 requested a nonexistent Mathlib isotopy module. Removed that
  exploratory import/check; probe002 passed with the actual required imports.
  No environment was changed. The concrete `LevelIsotopy` signature was defined
  locally. Probes are archived under `dev/probe/runs/` and are not proof evidence.

`VALIDATION.json` records hashes, receipts, exits and the explicit incomplete
status. Original theorem remains INCOMPLETE; all geometric producers remain open.
