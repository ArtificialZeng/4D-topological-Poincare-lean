# Compile and axiom receipt 60 — E2.1: the source window as flow columns over the whole Seifert page

- Same task, CL-ACTUAL-BOUNDARY-PSI. Builds on receipts 53–59 (E1 slab, exact pants image).
- Source: `research/git_claude/shrinking/ActualBoundaryPsiWindowCols.lean`, 695 lines, sha256
  `f6a9002ed2c701b58b9790c0f0d1ec7d2c06a745c0050e49a759e3a4512d7696`. Imports only `ActualBoundaryPsiTilted`.
- Official Lean 4.35.0 via `compile-small2.sh`: exit 0, empty log (`compile-psi-e2a.txt`).
- Owned audit (`AuditWindowCols.lean.txt`): `AUDIT-WINDOWCOLS owned declarations=82 nonstandard=0`
  (`audit-psi-e2a.txt`). Only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`/`admit`/`axiom` in the file.
- Controls (`ControlPsi-e2a.lean.txt`, `control-psi-e2a.txt`; exit 1). Both fail semantically, at linear arithmetic:
  1. a column WITHOUT the extra flow turn (floor below the ceiling over the same page point) — false, the ceiling is
     strictly below the floor;
  2. the floor equal to the tube top on the whole tube width `[-ρ, ρ]` instead of the floor shadow `[eL θF, eR θF]`.

## Proved

- **Floor and ceiling heights** on the strip, one explicit formula each:
  `floorH x = max (levelHgt θF x) √(ρ²-x²)`, `ceilH x = min (levelHgt θC x) (-√(ρ²-x²) + 2·max 0 (|x|-ρ)/ρ)`,
  with `θF = 2π - 1/4`, `θC = 1/4`; on the page `floorAt`, `ceilAt` (chart formula, constants off the chart),
  continuous (`continuous_floorAt`, `continuous_ceilAt`), and `ceilAt_lt_floorAt` everywhere.
- **The return map** `pageTau p = flow (2π, p)` of the page (library `parentAction_surface_iff`), continuous.
- **The window column map** `windowCol (p, t) = flow ((1-t)·floorAt p + t·(2π + ceilAt (τ p)), p)` on `Page × I`:
  - `continuous_windowCol`, `injective_windowCol` (a coincidence one flow turn apart would put the floor over `τ p`
    below its ceiling), `isClosedEmbedding_windowCol` (the page is compact);
  - `windowCol_zero`, `windowCol_one` (the top is the ceiling point over `τ p`).
- **The column ends are the slab levels and the small tube**:
  - `windowCol_zero_kept`: over the stretched kept page the column bottom is `slabMap θF k`;
  - `windowCol_one_kept`: if `τ p = pageStr θC k` (kept `k`) the column top is `slabMap θC k`;
  - `floorAt_tube`, `ceilAt_tube`: on the floor (ceiling) tube shadow the column bottom (top) height is `√(ρ²-x²)`
    (`-√(ρ²-x²)`), i.e. the top (bottom) of the small tube.

## Not claimed

The image of `windowCol` as the complement of slab, parent and coface (CP2 gluing); the normalized pants map; any
target-side window map; the E2 mapping-class isotopy; ψ.
