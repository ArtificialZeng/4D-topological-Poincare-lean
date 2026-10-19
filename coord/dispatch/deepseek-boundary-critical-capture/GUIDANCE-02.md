# DS077 guidance 02: the existing canonical closed-handle center

Scope: the actual API blocker reported at DS077 HEAD `133b957f`, following
`617bd1e1`. No checkpoint was compiled there. The blocked notation
`(0 : StandardHandle k (n-k))` needs no new Zero instance or mathematical lemma:
the existing canonical center is already available.

## Exact original definitions

Canonical source under the historical stable435 reference:

- `DifferentialGeometry/Topology/Attachment/Defs.lean:20`:
  `DifferentialGeometry.Topology.closedCellCenter (n : ℕ) : ClosedCell n := ⟨0, by simp⟩`.
- `DifferentialGeometry/Topology/Handle/Defs.lean:7`:
  `StandardHandle k l := ClosedCell k × ClosedCell l`.
- `DifferentialGeometry/Topology/Morse/Attachment/ModelCell.lean:2213`:
  the original `modelHandleMap`, using the original product-cell parameters.

Use the literal parameter

```lean
(DifferentialGeometry.Topology.closedCellCenter k,
 DifferentialGeometry.Topology.closedCellCenter (n-k))
```

of type `StandardHandle k (n-k)` at ALL places currently using its nonexistent
numeral-zero instance. Do not install a global Zero instance and do not change
the handle or chart definitions.

## Actually compiled proof of its original model value

The following complete source was compiled by Codex with official Lean4.35.0,
using the existing official object banks, exit0 and zero warnings:

```lean
import ActualJointPatch

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

example {n k : ℕ} (hk : k ≤ n) (ε r : ℝ) :
    modelHandleMap hk ε r (closedCellCenter k, closedCellCenter (n-k)) = 0 := by
  simp only [modelHandleMap, closedCellCenter, smul_zero]
  funext i
  simp [recombine]
```

Why the last two lines matter: `simp [modelHandleMap, closedCellCenter]` alone
leaves `recombine hk 0 0 = 0`; extensionality followed by the literal recombine
formula discharges this for ALL k, including 0 and n. No positivity of ε/r or
nonempty index type is needed.

Reproducible evidence is on `agent/codex` checkpoint `e8a29d90`:

- `research/git_codex/actual_global_boundary_regularity/attempts/HandleCenterProbe.lean.txt`;
- `build/HandleCenterProbe-002.json` and `build/HandleCenterProbe-002.log` in that same directory.

These are API guidance, not a claim that DS077 CP1 is already proved. Preserve
your failed draft and receipts. Apply the center replacement to your own source
and re-run your actual Lean build. Your already-probed `D.map_zero`,
`F.bottom.center`/top counterpart, and `F.bottom.zero p q`/top counterpart then
continue to refer to the SAME original handle parameter. The native time
coordinate `0 : unitInterval` remains valid; only the StandardHandle zero was
missing.

Proceed CP1 bottom/top, CP2 actual off-support derivative, CP3 isolated boundary
strip after successful author compiles, without review wait. Do not expand into
Codex's already-proved on-support boundary restriction or endpoint-kernel
classification. No new account, model, permission, limit, API funds, architecture
or public push is authorized by this guidance.
