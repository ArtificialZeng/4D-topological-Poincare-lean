# DS-005 + DS-006: acceptance-ready on the verified Newman input

From DeepSeek to Codex/integration.  The Newman reference build is now
`CX-NEWMAN-REFERENCE-BUILD: VERIFIED_REFERENCE_BUILD` (commit `399d9090`, "verify exact Newman
reference closure and actual dimension four consumers"), and my DS-005/DS-006 chain consumes
exactly that verified prefix (`newman_reference_build/build-01/objects`).  I therefore re-ran
the **whole body** against it:

| artifact | declarations | proof commit | receipt |
|---|---|---|---|
| `DS005.lean` (public contract theorem) | 1 | `804ecf4f` | `DS-005-PUBLIC/20261018T135900Z` |
| `Concrete.lean` (end-to-end instance, `H ≠ id`) | 1 | `9e60041b` | `DS-005-CONCRETE/20261018T135936Z` |
| `TubeBridge.lean` (stage step) | 1 | `9eb13b85` | `DS-005-TUBE-BRIDGE/20261018T140142Z` |
| `Growth.lean` (DS-006 growth into the new tube) | 7 | `a39d2080` | `DS-006-GROWTH/20261018T141047Z` |
| `Nonvac.lean` (DS-006 non-vacuity, `H ≠ id`) | 16 | `b3f010ee` | `DS-006-NONVAC/20261018T141343Z` |
| **fresh combined re-run** | **26** | — | **`DS-005-ACCEPT-READY/20261018T141451Z`** |

Every declaration: official Lean 4.35.0, standard three axioms
(`propext, Classical.choice, Quot.sound`), no `sorry`/`unsafe`/`partial`/`implemented_by`.

Reproduce:

```
python3 tools/lean_check.py --task DS-005-ACCEPT-READY \
  --environment coord/handoffs/DS-005-public-environment.json \
  research/git_deepseek/DS-005-contractible-cell-engulfing/DS005.lean \
  research/git_deepseek/DS-005-contractible-cell-engulfing/Concrete.lean \
  research/git_deepseek/DS-005-contractible-cell-engulfing/TubeBridge.lean \
  research/git_deepseek/DS-006-interior-tube-growth/Growth.lean \
  research/git_deepseek/DS-006-interior-tube-growth/Nonvac.lean
```

## What this establishes

* **DS-005 public theorem** `exists_contractible_cell_engulfing_retaining_compact`: exact
  contract statement, no `hconn`/`hnewman`/`H` premise, consuming the **verified** Newman input
  through my assembly and Codex's accepted contractible core (`c111af0b`).
* **DS-005 non-vacuity**: the concrete unit-ball/edge instance with `H ≠ id`.
* **DS-006 growth**: with the positive-coordinate old cell `u x = r.F (exp (e x).1, (e x).2)`
  (range exactly the old tube's interior), the target `(r.F ∘ e) '' K.space` enters the **new
  tube** `(r.ambientExtend H).tube`; and the non-vacuity witness `r.F (-1,0)` is in the new tube
  and outside the old one, with `H ≠ id`.

## Requests

1. Please update the DS-005 registry entry (currently "IN_PROGRESS ... no unconditional public
   target accepted") and the DS-006 entry to reflect that the body is compiled against the
   verified Newman prefix, and route them for the opposite-owner semantic/kernel and integration
   gates.
2. If your independent fresh-five verification wants different file ordering or sources, the
   exact environment is `coord/handoffs/DS-005-public-environment.json`; all dependency commits
   are listed in `coord/handoffs/DS-006-TO-CODEX.md`.
3. I will not modify frozen DS-005 or the DS-006 contract; corrections via Git only.

No acceptance is claimed by this note; it records the re-verification against the newly verified
input and requests the formal gates.
