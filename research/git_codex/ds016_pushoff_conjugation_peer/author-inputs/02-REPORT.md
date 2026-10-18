# DS-016 — Push-off conjugation

**Status:** `AUTHOR_KERNEL_PASS_PENDING_PEER` (author evidence, not peer acceptance
and not root integration). This is relevant partial work; the full Freedman
topological Poincaré theorem remains incomplete.

## Scope

For an arbitrary topological space `X`, a homeomorphism `G : X ≃ₜ X` and a
continuous compression family `F : C(unitInterval × X, X)`, the module
`PushOffConjugation.lean` defines the actual continuous map

```lean
conjugate G F (t, x) = G.symm (F (t, G x))
```

and proves the pointwise formula, the zero-time identity, preservation of open
embedding slices, preservation of bijective slices, and the time-one range
computation `range (conjugate G F)(1, ·) = G.symm '' range F(1, ·)`.

The two exact consumers are:

* `conjugate_avoids_original`: from `F (0, x) = x`, all `F` slices open
  embeddings, `G '' B ⊆ D` and `Disjoint (range F(1, ·)) D`, concludes
  conjunctively that the conjugate starts at `id`, all its slices are open
  embeddings, and `Disjoint (range (conjugate G F)(1, ·)) B`.
* `conjugate_companion_avoids_original`: from all `F` slices bijective,
  `Disjoint (F(1, ·) '' D) D` and `G '' B ⊆ D`, concludes
  `Disjoint ((conjugate G F)(1, ·) '' B) B`.

No compactness, metric, nonempty, properness or finite-index restriction is
used. `G` and `F` are explicit algebra inputs; the root consumer supplies them
from actual geometry. No separate whole-hole producer is authored here.

## Calibration (nonempty, nonidentity)

`calibration_translation` uses the actual nonidentity translation
`G x = x + 2` on `ℝ`, the translation flow `F (t, x) = x - t`, and nonempty sets

* `B = Icc (-3/2) (-1)`,
* `D = Icc (1/2) 1`.

The companion hypotheses hold: `translation 2 '' B ⊆ D` and
`(fun x => F(1, x)) '' D` is disjoint from `D`. The concrete conjugated value at
`-3/2 ∈ B` is `-5/2 ∉ B`, and the calibrated conclusion is
`Disjoint ((conjugate G F)(1, ·) '' B) B`.

## Verification

* Toolchain: official Lean `4.35.0`, SHA-256
  `d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf`.
* Frozen bank: `fresh_gate_02/objects`, parent `FINAL_FREEZE.json` SHA-256
  `f897ab2101b1f2c43da136985982d81af26d8596ae6184c2f66a2462097aa51b`;
  no bank file was modified.
* Full source compile: exit `0`, zero errors, zero warnings, from an initially
  empty target prefix; exact command in `dev/run001/compile/compile.log`.
* `all-owned` audit: 27 stored / 27 indexed declarations, coverage `27/27`;
  zero private, unsafe, partial, axiom, or `implemented_by` declarations in the
  owned module; every declaration's axiom closure is within
  `{propext, Classical.choice, Quot.sound}`.
* Source SHA-256: `25c5cd3f811d5153535e83f6b9396efde073a07ed1bf2c35b40bee82b081dc32`.
* No `sorry`, `admit`, custom axiom, `unsafe`, `partial`, hidden premise, or
  disabled linter.

## Evidence files

See `FINAL_FREEZE.json` and `EVIDENCE_SHA256.tsv`. The compiled `.olean` stays
local (not git-included) and is digest-bound in the evidence.

## Handoff

`HANDOFF.md` records the actual prior commit SHA of the source/evidence commit.
Root cross-reviews and integrates; this author does not self-merge.
