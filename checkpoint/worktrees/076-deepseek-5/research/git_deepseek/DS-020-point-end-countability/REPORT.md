# DS-020 — OriginalPointEndData: point-end control and countability

## Status

READY for root cross-review. Development result, not final acceptance.
No claim that the original Poincaré theorem is proved. No `H`, chart-family
transport, radial family or `Ψ` object was created here.

## Scope implemented

Owned source: `sources/OriginalPointEndData.lean`
(namespace `OriginalPointEndData`).

Original data: `M` metric, compact and `ChartedSpace E4 M`; original point
`p : M`; original puncture `P p = ({p}ᶜ : Set M)`; arbitrary `ι`; original
`f : ι → P p` with `LocallyFinite (fun i => {f i})`.  No `Countable ι`,
`Nonempty ι` or extra topology on `P p` is assumed.

Main results:

1. `exists_chart` — actual `u : E4 → M` with `IsOpenEmbedding u` and
   `u 0 = p`, obtained only from the frozen
   `Poincare4D.PunctureRaySeedPrimitive.exists_point_chart`.
2. `sigmaCompactSpace_P` — `SigmaCompactSpace (P p)` derived from compact
   metric `M`, openness of the puncture, and the existing Mathlib instances
   `IsOpen.locallyCompactSpace`,
   `Subtype.secondCountableTopology`, and
   `sigmaCompactSpace_of_locallyCompact_secondCountable`.  It is not assumed.
3. `countable_of_locallyFinite_singletons` — `Countable ι`, from Mathlib's
   `LocallyFinite.countable_univ`
   (`Mathlib/Topology/Compactness/SigmaCompact.lean:275`) applied to the
   derived sigma compactness.  The compact-exhaustion lemma is reused, not
   reproved.
4. `isOpen_P_image_ball`, `nonempty_P_image_ball`,
   `isCompact_complement_P_image_ball`, `finite_bad_centers` — for every
   `R > 0`, the original puncture end
   `{x : P p | (x : M) ∈ u '' ball 0 R}` is open and nonempty, its complement
   in the original puncture is compact, and
   `{i : ι | (f i : M) ∉ u '' ball 0 R}` is finite.
   The compactness and finiteness producers are DS013's
   `isCompact_complement_image_ball` and `finite_bad_centers`, compiled from
   the byte-identical DS013 source against the joint bank and transported
   through `u 0 = p` (`subst`).
5. `controls` — the four controls bundled for a fixed actual chart.
6. `exists_point_end_data` — generic combined terminal: actual chart,
   `u 0 = p`, all original-p end controls for all `R > 0`, and `Countable ι`.
7. `emptyFamily`, `empty_instantiation`, `fin2_instantiation` — the combined
   terminal instantiated at `Empty` and `Fin 2`.  Every family over these
   finite index types is locally finite via `locallyFinite_of_finite`.

## Exact artifacts

| artifact | SHA-256 |
|---|---|
| `sources/OriginalPointEndData.lean` | `6971d8a9c7ad9a8f0186e66ca13a481817318aa6e453b5ee4669b74c990726c9` |
| `objects/OriginalPointEndData.olean` | `a9f2c2829ac5b73c5aabb5f576b8e3d717aca5c38298a12bff82e270195a47f1` |
| `sources/EndCenterControl.lean` (byte-identical DS013 copy) | `ae948aa61ff0511667edcc83c470cf2b997e40e1058e8a2826afd4c76f870a5b` |
| `objects/EndCenterControl.olean` | `814ca334780f7c383a94b50ed2f40e064b29b672f6a6e3de5f946c5f1f57e0d5` |
| `sources/Audit.lean` | `dfff99842020ebcd8dafad1aba97d9fc2311147302a01fd60c0b75e484ed447a` |

Tool: official Lean 4.35.0,
`d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf`.
Actual whole-source compile: exit `0` (nine non-fatal linter warnings only).
The failed round-1 compile is preserved in
`logs/compile-OriginalPointEndData-round1.log` (exit 1); the final round-2
compile and audit both exit 0.

## Axiom / census result

`evidence/census.json` is an exhaustive environment census filtered by the
owned namespace prefix: 15 constants (the two definitions `E4`, `P` and the
13 theorem/definition declarations).  Every entry has

* `unsafe = false`, `partial = false`;
* transitive axioms contained in
  `{propext, Classical.choice, Quot.sound}`;
* no `sorryAx`.

No `sorry`, `admit`, `sorryAx`, `axiom`, `unsafe` or `partial` occurs in the
owned mathematical source (token scan in `evidence/compile-runs.json` and
log files).

## Dependency / bank binding

All imports resolved from
`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/radial_family_joint_bank/fresh_gate_02/objects`
(plus the local compiled DS013 reference).  `evidence/joint-bank-binding.json`
binds:

* joint bank `environment.json`
  (`4a3f969e9ab8c4e5749e15261b4693632e541442a127cbd0583b95bee27b0a69`);
* `selected-source-object-pairs.json`
  (`9f2c250b27d94de8fff1ccc06070da82619aea9ac78c083b9e9a6931fd59d220`);
* fresh-gate pairs manifest for the `Mathlib.Tactic` fresh reference;
* root disposition `ROOT_DISPOSITION.json`
  (`840f46b88fd2d29c376682e86f4b61606dbd13cf67adebcab2fccce0ab95c6b7`,
  commit `61aa16b224ac31b5cd1964fc1be2d88a097cd232`,
  `raw_strict_result = FAIL_9_PRESERVED`);
* strict-fail diagnostic `diagnostic_01/verification.json`
  (`62ef29759b92b03e22d7db32ac557e4c05e6c606ed92ac3adfdbd8667e8703a4`);
* exact source/object/native-family pairs for the ten direct imports.  The
  old selected pair is used for every module except `Mathlib.Tactic`, whose
  actual bank object is exactly the fresh-gate entry (all hashes match).  No
  broad exemption is claimed for any module.

The original strict FAIL9 is preserved; this task does not reclassify it as a
strict whole-library PASS.

## Git

Current HEAD: `b06f53f312a2a6dccf3379b31f770a264da66a0a`, branch
`agent/deepseek-5`.  No commit was created because worktree Git metadata
writes are denied by the sandbox; root performs the administrative exact-path
commit after worker exit.  Only
`research/git_deepseek/DS-020-point-end-countability/` was written.  The
pre-existing untracked evidence files under DS-014 and DS-017 were not
touched.

## Limits

This is elementary original-puncture end control and countability only.  It
uses no properness, no second-countability or sigma-compactness hypothesis
on `P p` (sigma compactness is derived), and makes no assertion about the
remaining Poincaré assembly or any consumer beyond the bounded Lashof
puncture interface.
