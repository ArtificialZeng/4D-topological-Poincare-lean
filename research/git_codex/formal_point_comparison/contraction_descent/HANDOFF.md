# Ambient contraction descends to the original point germs

Source: `AmbientContractionDescent.lean`, SHA-256
`29cb9d5dd4a36f9ac3eb68721607a3a06a328b384d7ddc419fee703071c7d02b`.
Namespace: `LashofAmbientFormalContraction`.

The main theorem is `contract_agrees R S hR hS hRS`: for actual original
formal representatives near `{0}`, convex domains and `UniformlyAgree R S`,
their whole actual ambient contractions uniformly agree over `A × unitInterval`.
The parameter space `A` is arbitrary; no compactness assumption is added.

The proof extracts the original spatial agreement neighborhood and actual
open source, selects a positive-radius ball within that neighborhood, and
pulls back the old source along the actual `shiftedPoint` followed by
`totalInclusion`. Convexity keeps every contracted base in the ball. The
section identities retain the entire section for all parameters and times;
both original source memberships and the original value equality survive.
`shiftedPoint_totalInclusion` gives the literal commuting equation.

Public consumption APIs:

- `germ_contract_eq_of_germ_eq R S hR hS hRS`: equality of the original
  representative germs implies equality of their whole time-parameter germs.
- `contractGerm F`: actual contraction of any original
  `FormalGerm (E := E) A E Q {0}` into the same carrier with parameter `A × I`.
  It uses the existing ball-representative producer and no replacement carrier.
- `contractGerm_eq F R hR hRF`: computes this germ using any convex
  representative `R` with `germ R = F`, proving independence of the choice.
- `contractGerm_germ R hR`: the direct representative formula.
- `contractGerm_zero F`: its time-zero restriction is the original `F`.

Validation: `build/AmbientContractionDescent-003.json` and `.log` record
official Lean 4.35.0 exit 0, 2.10 seconds, no warning/error diagnostics.
All four printed endpoints have only `propext`, `Classical.choice`,
`Quot.sound`. Run 001 preserves the failed rewrite/type-transparency attempt;
run 002 successfully proved the main descent before adding `contractGerm`.
No old source or library object was rebuilt or modified.

Use `environment.json`, which prepends this scope's `objects` to the
existing assembly environment, or add this absolute prefix first:
`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/formal_point_comparison/contraction_descent/objects`.
The exact author command and full inherited `LEAN_PATH` are in the receipt.
This is author compilation, not a new independent all-owned audit.

Parameter naturality, concatenation, and a horizontal homotopy equivalence
are separate consumers and are not claimed here. Existing normalization,
domain, contraction and DS028 sources remain untouched. No Git operation.
