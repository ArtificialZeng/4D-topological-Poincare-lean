# DS071 — common rounding scale inside the original physical end boxes

Owner: DeepSeek. State: READY, after DS070. This is a proof task, not a repeated review.

## Exact target and two checkpoints

Prove `Poincare4D.ActualEndRoundingScalesContract.PhysicalUniformRoundingInput`
from `ActualEndRoundingScalesContract.lean`. That definition has actually been
checked by official Lean 4.35.0; it is not asserted to hold by this packet.

CP1: construct a radius-only refinement of an ORIGINAL native `MorseChart`,
retaining its literal `χ`, `p`, `smoothRadius`, ambient space and function. Make
the radius small relative to its original positive `handleRadius` and physical
extent `e`. The original normal-form and source witnesses restrict to this
smaller radius; no new chart, manifold, or handle parameterization is assumed.
The author may expose the exact local helper signature best suited to CP2.

CP2: prove the exact `PhysicalUniformRoundingInput` proposition for a finite
possibly empty family. Family members may have different `n`, `H`, `X`, `I` and
`g`; this is deliberate so actual bottom charts on P and top charts on U use
ONE common `b`. Use existing `exists_roundingData_with_scales` pointwise after
refinement and a positive finite minimum; do not redo its long numeric proof.
Return the common five fixed ratios together with all three additional ORIGINAL
bounds: `R₂ < handleRadius D`, `R₂^2 < e`, `ε < handleHeight D / 2`.

The old `exists_uniform_roundings` already supplies common ratios for a
homogeneous nonempty family. Merely restating it is NOT this task. Empty families
must not acquire a nonemptiness assumption. Repeated critical values and Morse
indices are unrestricted; no distinctness or geometric crossing is inferred.

## Real consumer already proved in this packet

`PhysicalCutAdapter.cutData_at_rounding_cut` (actual namespace is
`Poincare4D.ActualEndRoundingScalesContract`) is a proved adapter to
`CommonEndCutProducer.exists_cutData`. Given precisely CP2's original-height
bound, it chooses the physical cut data on the ORIGINAL chart with
`d.δ = q.ε` and `d.R^2*d.s^2 + d.e*d.s < η` for any prescribed positive η.
Its fresh kernel audit is exactly `propext`, `Classical.choice`, `Quot.sound`.

The common crossing cut is **ε = b/4**, whereas the rounding auxiliary thickness
is **δ = b/20**. Do not identify the old cut family's independently chosen δ
with ε. A later consumer must construct its cut family using this adapter.

In the literal original end box the physical coordinate is `e*tparam/2`
(`ActualEndBoxFamily.boxFamily`), and `EndModelSupport.endRegion` has physical
height at most `R₁^2/2`. The stronger CP2 bound `R₂^2 < e`, with `R₁<R₂`, keeps
the entire rounding correction below original physical height `e/2`.
`actual_common_end_cut` confirmed these exact bounds for its cone patch.
This packet does not prove the full cone patch, smooth global gluing, handle
crossing, cancellation, DET, or the original Poincaré theorem.

## Narrow source allowlist

1. This packet's contract and `PhysicalCutAdapter.lean`.
2. `research/terminal_codex_wave_20261018/proper_joint_handles/resume-007/NativeRoundingData.lean:17`:
   `roundingChart` is the same-χ radius-only construction; `RoundingData` follows.
3. `.../resume-010/UniformClusterRounding.lean:201`:
   `exists_roundingData_with_scales`; line 225: old `exists_uniform_roundings`.
4. `research/git_codex/common_end_cut_producer/LocalCommonCut.lean:18`:
   `handleHeight_pos`, then the proved arbitrary-small physical `exists_cutData`.
5. For interpretation only, `research/git_codex/end_local_rounding_family/ActualEndBoxFamily.lean:20`
   (`boxFamily`) and `EndModelSupport.lean:12` (`endRegion`).
6. `research/git_codex/capped_end_rounding_atlas_adapter/NativeEndFamilies.lean`
   only if needed to identify actual bottom/top consumer; do not reprove it.

This is a finite-minimum and radius-restriction consequence of existing proved
native Morse data, rather than a new literature input. Leave legacy source
files untouched. Do not scan the whole project or repeat prior all-strata,
compactness, properness, or quotient proofs.

## Delivery

Use a new exclusive DS071 implementation directory in your assigned worktree;
import the immutable contract. Author compile with official 4.35.0 and audit
`#print axioms` on CP1/CP2 terminals (only the standard three axioms permitted).
Commit proof, exact receipt and bounded handoff. Then continue only an already
specified nonconflicting successor; no routine peer-review wait is required.

`python3 compile.py ActualEndRoundingScalesContract PhysicalCutAdapter`
reproduces this packet's two small checks and does not rebuild dependencies.
Update only the fresh proof scope if you copy the environment; its first object
prefix must point to your own output directory.
