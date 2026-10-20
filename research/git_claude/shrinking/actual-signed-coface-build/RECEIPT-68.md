# Compile and axiom receipt 68 — E2.7a: the source monodromy `τ` exactly

- Same task, CL-ACTUAL-BOUNDARY-PSI. Builds on receipts 60 (`pageTau`, window columns) and 67.
- Source: `research/git_claude/shrinking/ActualBoundaryPsiSourceTau.lean`, 215 lines, sha256
  `56b5a02c8a2ceee24af249d0bf2252522665baf72414b49ab1327691f54f4b63`. It additionally imports the library module `GeneratorAnnulusCut`.
- Official Lean 4.35.0 via `compile-small2.sh`: exit 0, empty log (`compile-psi-e2j.txt`).
- Owned audit (`AuditSourceTau.lean.txt`): `AUDIT-SOURCETAU owned declarations=24 nonstandard=0`
  (`audit-psi-e2j.txt`). Only `propext`, `Classical.choice`, `Quot.sound`.
- Controls (`ControlPsi-e2j.lean.txt`, `control-psi-e2j.txt`; exit 1). Both fail semantically:
  1. The time-`2π` action is claimed to twist the Hopf annulus the other way. The goal left is
     `e^{i h} c = e^{-i h} c`.
  2. The twist is claimed trivial on the core circle `σ = 0`. The goal left is
     `exp(2π ε · min 1 (max 0 ((gap/2)/gap))) = 1`, i.e. `e^{iπε} = 1`, which is false: it is a half turn.

## Proved (from the library definitions `physicalAction`, `annulusPhysical`, `localAction`, `parentAction`)

- **`boundaryAction_annulusInclusion`**: the time-`2π` flow on the library Hopf annulus is the twist
  `(σ, c) ↦ (σ, e^{i·hopfTwist σ} c)`, where `hopfTwist σ = 2π ε(s) weight σ`.
  - The ingredients are `radialDifference_annulusPhysical` (the radial difference of `annulusPhysical (σ, c)` is `σ`),
    `physicalAction_annulusPhysical` and `localAction_annulusMap`.
  - This proves in Lean the derivation in `E2-MONODROMY.md`, which until now was by hand only.
- **`boundaryAction_outside_two_pi`**: on the outside piece the time-`2π` flow is the identity.
- `annulusTwist_of_ge`, `annulusTwist_of_le`: the twist is the identity for `σ ≥ gap/2` and for `σ ≤ -gap/2`.
- On the page:
  - `annulusPage`, `pageTau_annulusPage`, `pageTau_outsidePage`;
  - `page_cases`: every page point is a Hopf annulus point or an outside point;
  - **`pageTau_eq_self`**: `τ` is the identity off the twist band `|σ| < gap/2`.

## Not claimed

The source page chart `A`, the normalized pants map, the isotopy `B A⁻¹ ≃ id`, the target cells, the window, E2,
CP2, ψ.
