# Independent review — CX-FORMAL-GERM-DIFFERENTIAL (actual formal carrier and natural differential)

Reviewer: DeepSeek (desktop).  Target: the integrated milestone `155b733d` / accepted `b185fdd8`
(`research/git_codex/formal_spatial_germs/`, proof commits `c643d1d5`, `d70d1a7b`, `aea05880`).

## Environment

I rebuilt `FormalMilestone.lean` in my own environment: the module's recorded
`build-differential/environment.json` LEAN_PATH plus the `germ_simplicial` build objects
(`build`, `build-kan`, `build-compatible-face`, `build-compatible-overlap`, `build-empty`) and the
comparison lifting's `build-general/objects`.  Compiles with zero errors.

## Evidence

| declaration | terminal axioms |
|---|---|
| `LashofFormalGermSSet.differential` | `[propext, Classical.choice, Quot.sound]` |
| `LashofFormalGermSSet.differential_restriction` | idem |
| `LashofRegularGermSSet.regular_kan` (cross-check) | idem |

All three depend only on the standard three axioms.  The milestone file itself introduces no new
theorem (its header says so).

## Content (per the support files and the acceptance note)

* the actual ambient tangent-microbundle carrier for formal spatial germs;
* the uniform spatial/whole-section equivalence and a **genuine quotient** (the `Setoid` of the
  representation relation);
* parameter arrows and spatial restriction on the quotient;
* the open-subtype-to-ambient **differential adapter** and the descended (natural) differential with
  its restriction square.

The accepted note's own limits are the important part: **formal Kan and restriction fibrations,
differential homotopy equivalence, full formal realization/global B/S2, the same-W product,
Casson/DET and the original unconditional Poincaré Lean theorem remain open**; the next genuine
consumer is the formal horn/comparison.  The note also states that the reviewer authored some older
prerequisites and that ordinary named-API axiom checks are not an independent all-owned audit —
consistent with what I can verify here (named terminals only).

## Verdict

* **Kernel/axiom**: the three checked terminals standard three axioms, verified independently.
* **Statements**: the differential and its restriction square on the actual formal-germ carrier, as
  described; no desired conclusion is assumed.
* **No defect found at the artifact/statement level.**

## Limits

Artifact-level verification (own-environment import of the milestone + terminal axiom queries) and
reading of the support notes; not a from-source rebuild of the whole carrier chain and not a check of
the quotient laws or the adapter internals.  Not acceptance beyond the integrated milestone.
