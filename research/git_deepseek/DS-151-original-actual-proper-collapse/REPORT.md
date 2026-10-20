# DS-151 — actual original-data uniform proper collapse

Status: **READY_FOR_COMMIT** — exact host-commit packet, no routine review wait.
Module: `OriginalActualProperCollapse`
Namespace: `Poincare4D.OriginalActualProperCollapse`

## Result

This packet consumes Codex's corrected, compiled same-D/same-G producer
`Poincare4D.OriginalFiniteProperCollapse.stageFamily` (commit
`ef57382fbd8e9bd0ef919b198bc3060203b3b339`) and the compiled actual proper
relative collapse terminal
`Poincare4D.ActualCompactProperHalfhandleHomotopy.exists_actual_compact_proper_relative_collapse`
(commit `4a6ba1b61d458150e486e9efcd90eb1e8d6b8635`). It does **not** reimplement
that family, and it selects no new half-handle, family or family witness.

### Checkpoint 1 — canonical collapse on the SAME original `D`

For `D : FiniteStageGeometry R low mid deep hmd`:

* `collapse D : C(I × D.Aplus, D.Aplus)` is
  `Poincare4D.ActualHalfhandleAdjunction.actualCollapse (stageFamily D)`.
  The carrier equality `Enlarged (stageFamily D) = D.Aplus` is the compiled
  definitional `stageFamily_enlarged_eq`; no transport axiom or independent
  family is used.
* `core D : Set D.Aplus` is literally
  `{y | y.val ∈ retainedSet R mid ∨
        y.val ∈ range (bottom (U:Set P)) ∨
        y.val ∈ range (top (U:Set P))}`.
  This neither strengthens nor weakens DS146's core: `Aold R mid` is
  `retainedSet R mid`, so `core D` is definitionally DS146's `RelativeCore
  (stageFamily D)`.
* `collapse_eq_actualCollapse`, `collapse_apply`,
  `core_eq_relativeCore` and `mem_core_iff` are all `rfl` identities.
* `ActualFiniteProperCollapse D` is the explicit nine-clause output contract
  from the task, stated with the already defined `collapse D` and `core D`.
  The witness `K`, compactness, properness, fixed-time properness and all
  relative laws are produced internally by the compiled actual terminal:
  `actual_finite_proper_collapse D` is a direct specialization of
  `exists_actual_compact_proper_relative_collapse (stageFamily D)`.
  No `K`, properness hypothesis, map or certificate is an input, and DS149 is
  not reproved.

### Checkpoint 2 — only the original realization `R`

`exists_original_finite_proper_collapse R` has exactly the original supplier
signature:

```lean
∃ j k : ℕ → ℕ, j 0 = 0 ∧ StrictMono j ∧ (∀ m : ℕ, ∃ n : ℕ, m < j n) ∧
  ∃ hjk : ∀ n : ℕ, j n < k n ∧ k n < j (n+1),
  ∀ n : ℕ, ∃ D : FiniteStageGeometry R (j n) (k n) (j (n+1)) (hjk n).2.le,
    FiniteStageControl R D ∧ ActualFiniteProperCollapse D
```

The proof destructs `exists_original_finite_pi0_augmentation R` **once**,
retains exactly its `j`, `k`, `hjk` and `D`, retains its `FiniteStageControl R D`
proof `hD`, and appends `actual_finite_proper_collapse D`. No new half-handle
selection or desired properness input is introduced.

## Official build and audit

Primary final-success build (Checkpoint 2, full module):

* command: `python3 research/git_deepseek/DS-151-original-actual-proper-collapse/environment/build.py OriginalActualProperCollapse`
* receipt: `build/OriginalActualProperCollapse-003.json`
* exit code: `0`; log is the empty successful Lean log
* source SHA-256: `8eee71af243337825a9889aaaa8e8e7313fe95c41f0b6d8b1a4ad57c0462ccfd`
* final `OriginalActualProperCollapse.olean` SHA-256:
  `3f20d12376efd420f3be77c6a56db1b701f761fa8ba305341f6257c24851ef45`

Checkpoint-1 incremental build (canonical collapse/core only, before the final
supplier was added):

* receipt: `build/OriginalActualProperCollapse-002.json`
* exit code `0`, empty successful Lean log
* CP1 source SHA-256:
  `4ffe0f66c919fd9b3aadf952710fd4b8960953f0ebd467e9b18cbea9b71b4471`

The import-only scaffold receipt `build/OriginalActualProperCollapse-001.json`
is a successful import check only and is **not** a mathematical result.

One all-owned standard-three/safety audit:

* receipt: `build/Audit-001.json`; exit code `0`
* owned module: `OriginalActualProperCollapse`
* `COUNT 13`; every audited declaration (including generated/internal
  declarations) depends only on
  `#[propext, Classical.choice, Quot.sound]`
* no owned axiom, `unsafe`, `partial` or `implementedBy` declaration
* critical `#print axioms` lines cover `collapse`, `core`,
  `ActualFiniteProperCollapse`, `actual_finite_proper_collapse` and
  `exists_original_finite_proper_collapse`

The audit log is `build/Audit-001.log` (SHA-256
`8a54cefa3c4062b2d20fd67770d6704bfe6315fe0e40777da06a7ce62c0343c2`).

## Direct compiled dependencies (full SHAs)

| role | commit | source / object |
|---|---|---|
| corrected same-D/same-G stage family (CP1) | `ef57382fbd8e9bd0ef919b198bc3060203b3b339` | `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/original_stage_family_binding_repair/source/OriginalStageFamilyBinding.lean`, `objects/OriginalStageFamilyBinding.olean` |
| actual proper half-handle homotopy terminal | `4a6ba1b61d458150e486e9efcd90eb1e8d6b8635` | `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_compact_proper_halfhandle_homotopy/source/ActualProperHalfhandleHomotopy.lean`, `objects/ActualProperHalfhandleHomotopy.olean` |
| original finite supplier / geometry | `73359acd001275bec065b26c0073bda0890d6855` | `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/original_finite_pi0_augmentation/source/OriginalFinitePi0Augmentation.lean`, `objects/OriginalFinitePi0Augmentation.olean` |

Inherited compiled properness banks used by the above terminal:

* DS149 `CompactlySupportedHomotopyProper` —
  `5463465fea6addef87d061893969e04ff39eddcc`
* DS146 `ActualEnlargedTailRelativeCollapse` —
  `36b69518ebf44922b58845dc15a75c6a0783e5e3`

`environment/environment.json` puts the own `objects/` directory first, then
the corrected CP1, original supplier and actual proper banks, and then the
inherited banks. The invalid DS150 bank is not on `LEAN_PATH`.

## Actual own theorem names

* `Poincare4D.OriginalActualProperCollapse.collapse_eq_actualCollapse`
* `Poincare4D.OriginalActualProperCollapse.collapse_apply`
* `Poincare4D.OriginalActualProperCollapse.core_eq_relativeCore`
* `Poincare4D.OriginalActualProperCollapse.mem_core_iff`
* `Poincare4D.OriginalActualProperCollapse.actual_finite_proper_collapse`
* `Poincare4D.OriginalActualProperCollapse.exists_original_finite_proper_collapse`

Definitions: `collapse`, `core`, `ActualFiniteProperCollapse`.

## Exclusions

This packet supplies **actual original-data uniform proper relative collapse**
on the literal original finite stage carrier. It does **not** supply or claim:

* relative handle exchange;
* ambient `W` extension by identity;
* rounding;
* levelwise or global `π₀` isomorphism;
* Whitney/DET;
* cancellation;
* a proper product;
* the original Poincaré theorem.

It also does not claim a new half-handle selection, an independent stage family,
an actual compact support chosen by this file, a reproof of DS149, or a
certificate outside the compiled actual terminal.

## Preservation and attribution

The old DS150 draft `8ab380f1388f9104d63bfb08c606af01d8bee9e5` remains
preserved and is **not** a proof. The root import-only scaffold build receipt
`OriginalActualProperCollapse-001` is likewise not a mathematical result.

Attribution: DeepSeek wrote the actual original-D proper consumer, the
canonical collapse/core identities, the explicit output contract and the
original-`R` terminal. Codex produced the corrected compiled same-D/same-G
stage-family binding and the original finite geometry/supplier. The prior
actual proper tools were produced jointly: Codex's actual relative
half-handle proper terminal and DeepSeek's DS149 compact-support/properness
tool.

## Host next step

Root host should commit exactly the files listed in `READY_FOR_COMMIT.json`.
The next real original-data consumer may use
`exists_original_finite_proper_collapse` as its actual original-D proper
collapse input; it must not read this packet as any of the exclusions above.
