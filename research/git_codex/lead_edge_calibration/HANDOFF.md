# Handoff — LEAD-CX-EDGE-CALIBRATION

2026-11-12. Author Codex, under Claude's lead. **Status: C / HONEST_PARTIAL / AUTHOR_COMPILED_AND_AUDITED.** Independent review remains to be done. The original Poincare theorem is INCOMPLETE.

**Decision.** No raw sign case is proved or refuted. The corrected explicit carrier passes the full finite one-one marked calibration in all four cases. The child twist is ±2; its positive normal parallel cannot extend across the base disk while remaining in the punctured normal disk. That limited obstruction does not refute the raw marked pair or arbitrary handle-homeomorphism extensions.

Read SPEC.md for the exact source/relation and guidance correction; REPORT.md for proof scope, remaining goals and receipts. No other author's files were changed. No Git operations, installs, environment/config edits, sub-agents, or session operations were used.

**What can be consumed.** All names have prefix `Poincare4D.EdgeCalibration`.

- `EdgeCalibrationTarget`: frozen exact raw question `edgeCalibrationOneOneTarget`; original target bytes unchanged after freeze.
- `EdgeCalibrationSpecialization`: `eraseQuotient` fixes the parent; `specialization_holds`, `normalization_holds`, `calibration_at_one_one_node` literally specialize the tree contract. `target_of_all_calibrations` proves `(∀ T, Nonempty (ZeroFramingCalibration T)) → edgeCalibrationOneOneTarget`, using actual unary trees for every sign pair. It supplies no universal calibration.
- `EdgeCalibrationCorrected`: `correctedHomeomorph`, `correctedHomeomorph_outer`, `edgeCalibrationOneOneCorrected_holds`. These are actual whole corrected quotient homeomorphisms and full outer equations, using existing cap/block embeddings and exact fibres, not an assumed success certificate.
- `EdgeCalibrationTwist`: correction ±2, nonzero normal-loop winding, and `diskExtensionObstruction_holds`; the punctured-normal/no-normal-zero qualification is essential.
- `rawFromComparison_holds`: transfers from an explicitly supplied `RawCorrectedComparison s σ`; existence of the comparison remains unproved.
- `AuditEdgeCalibration`: throwing type/safety/provenance gate, explicit C marker, no raw A/B claim.

The existing `finitePair` and `ActualFiniteCaps` **are importable**, using promoted module names. No missing-import fallback or environment mutation was needed. Old unprefixed research module names were not used to change the import search path.

**Exact residual goals.**

```lean
Poincare4D.EdgeCalibration.edgeCalibrationOneOneTarget
```

or a refutation of that proposition / of a specific

```lean
Poincare4D.EdgeCalibration.Calibrated s σ
```

A sufficient stronger route, also frozen and still open, is

```lean
∀ s σ : Fin 1 → Bool, Poincare4D.EdgeCalibration.RawCorrectedComparison s σ
```

Its equality fixes every point of the original parent, not only the central loop or outer mark. The diagnostic `raw_attachment_on_corrected_mark` does not supply it. Nor does the winding obstruction by itself negate it: a general glued-space comparison could change more geometry than the restricted normal-component extension tested here.

**Carrier consequence for the lead.** Keep the raw `edgeFill/edge_outer_eq` field uncertified. There is no proof here selecting raw or forcing its rejection. The corrected finite carrier has a genuine positive baseline. Its child-replacement seam is `explicitAttachMap s count k a ~ standardMark a`; at the kinky-child level it is `explicitAttachMap s count k a ~ correctedMark child a`. In raw-child coordinates this corresponds to the explicit parent leg composed with the inverse marking twist. Removing the twist from the *old raw tube* alone is not the corrected theorem proved here. This scope does not cover arbitrary counts, smoothness or infinite towers.

**Leaf lemmas for a weak prover:** none. The elementary singleton-quotient, corrected finite gluing, source constants and winding steps are already proved. The remaining raw full-tube/framing comparison or an invariant of the actual marked glued space is not a bounded tactic lemma with a justified proof plan of at most ten steps. The exact residual Lean propositions above are provided without pretending that a weak prover can settle them by simplification.

**Validation, failures and file binding.**

| Official module | Latest receipt | Exit | Official attempts / failures |
|---|---|---:|---:|
| `EdgeCalibrationTarget` | `build/EdgeCalibrationTarget-001.json` | 0 | 1 / 0 |
| `EdgeCalibrationSpecialization` | `build/EdgeCalibrationSpecialization-002.json` | 0 | 2 / 0 |
| `EdgeCalibrationPartialTarget` | `build/EdgeCalibrationPartialTarget-001.json` | 0 | 1 / 0 |
| `EdgeCalibrationCorrected` | `build/EdgeCalibrationCorrected-001.json` | 0 | 1 / 0 |
| `EdgeCalibrationTwist` | `build/EdgeCalibrationTwist-001.json` | 0 | 1 / 0 |
| `EdgeCalibrationFrozenTypes` | `build/EdgeCalibrationFrozenTypes-001.json` | 0 | 1 / 0 |
| `AuditEdgeCalibration` | `build/AuditEdgeCalibration-001.json` | 0 | 1 / 0 |

All eight official calls passed; **zero failed official builds**, no guard kills. Latest source/snapshot/object/log hashes match their receipts. The first successful Specialization001 is preserved and superseded by Specialization002, which adds arbitrary-node and universal-tree necessity consequences.

**Audit result:** `EDGE_CALIBRATION_ALL_OWNED 131; DELIVERED_THEOREMS 24; ALL_FROZEN_THEOREMS 52`; `EDGE_CALIBRATION_SAFE_STD3_PASS`; `DECISION_C_HONEST_PARTIAL; RAW_FOUR_CASES_UNRESOLVED; CORRECTED_FOUR_CASES_PROVED`. The four printed dependency lists contain precisely `propext`, `Classical.choice`, `Quot.sound`.

| Probe module | Attempts | Failed probes |
|---|---:|---:|
| `Imp` | 1 | 0 |
| `Imports` | 1 | 1 |
| `EdgeCalibrationTarget` | 2 | 1 |
| `QuotAPI` | 2 | 2 |
| `EdgeCalibrationSpecialization` | 4 | 2 |
| `CorrectedImports` | 1 | 0 |
| `EdgeCalibrationPartialTarget` | 1 | 0 |
| `EdgeCalibrationCorrected` | 2 | 1 |
| `WindingAPI` | 1 | 1 |
| `EdgeCalibrationTwist` | 3 | 2 |
| `ReflAPI` | 1 | 1 |
| `EdgeCalibrationFrozenTypes` | 1 | 0 |
| `AuditEdgeCalibration` | 2 | 1 |
| `GeneratedTypes` | 1 | 0 |
| `FreezeGeneratedTypes` | 1 | 0 |

Probe total: 24 including the prepared `Imp` run; 12 failures. Every module stays below fifteen failed probes and three failed official builds. Failed run directories: `002-Imports`, `003-EdgeCalibrationTarget`, `004-QuotAPI`, `006-EdgeCalibrationSpecialization`, `007-QuotAPI`, `011-EdgeCalibrationCorrected`, `012-WindingAPI`, `014-EdgeCalibrationTwist`, `015-ReflAPI`, `016-EdgeCalibrationTwist`, `018-EdgeCalibrationSpecialization`, `021-AuditEdgeCalibration`.

Failure diagnoses: initial API-name discovery (Homeomorph coercion / quotient and winding lemma names), one attempted import before its target probe object existed, explicit Fin 1 and sigma continuity elaboration, quotient-lift proof argument, one dependent-record rewrite, one Lean branch-layout error, the winding-one simplification, and the audit initially requiring manually named ledger entries for generated proof helpers. The final audit additionally compares all 52 exact theorem type Expr snapshots, so the generated/private declarations are covered rather than exempted. No mathematical assumption or frozen raw target was weakened to repair these errors.

Warnings: the corrected target intentionally quantifies an unused child sign; the frozen expected-type mirror retains unused hypothesis binders from the exact theorem signatures. These are linter warnings, not missing proofs. The final proof modules and final audit report no proof errors. `VALIDATION.json` records the machine-readable counts and hash checks.

`TARGET_FREEZE.sha256` binds the two existence/obligation statement modules; its original raw entry was written immediately after official Target001. `FROZEN_TYPES.sha256` binds the explicit type ledger, the exact serialized Lean Expr type ledger for every theorem constant (generated/private included), and the delivered theorem-name list, before the final audit. The audit checks all 24 delivered theorem signatures against kernel-elaborated expected propositions, all 52 theorem constants against their exact frozen Expr snapshots, and all 131 owned constants for safety and standard-three transitive axioms. Capturing a type is not a proof of it; the separate official source builds and safety audit provide that evidence. No scratch olean is used by the official runner.

`HASHES.sha256` records SHA-256 for every other regular file in this scope, including all source files, environment/runner files, objects, receipts, logs and preserved probes. `HANDOFF.sha256` binds this handoff and HASHES.sha256; these checksum files do not claim self-referential hashes. Core file digests are also listed below. All historical failures and superseded successes are preserved. Scratch is not official evidence; no imported dependency closure was rebuilt.

| Core file | SHA-256 |
|---|---|
| `source/AuditEdgeCalibration.lean` | `9a42cb00c04f680be2ff8cbd0a2cfa58f177a33a2ab2c2067dccc6dd8e728b23` |
| `source/EdgeCalibrationCorrected.lean` | `b21802da10f600aa40569bd5631a485c0e3c3e5ccec1637379c29bc9acb9ff20` |
| `source/EdgeCalibrationFrozenTypes.lean` | `0e7c20682229d939d267eee61bb7250958284891e5f5456ec45c0134f50a175c` |
| `source/EdgeCalibrationPartialTarget.lean` | `1793c34e985ae83e47a108eff773cdf7188b80d6202f31b830f7cfab2819cf67` |
| `source/EdgeCalibrationSpecialization.lean` | `89d5c07ba149809d7a969fb09582b27e638d7f0a15f5e2d9586ef0acd2019e92` |
| `source/EdgeCalibrationTarget.lean` | `fa9aa073ce9bdea19fa2246c066692e8f1976d2955ba335b379dd29fed906c34` |
| `source/EdgeCalibrationTwist.lean` | `8216f351a28aecb5200328ae98f95c2e73e8904208bbc98990f40e74f890968c` |
| `SPEC.md` | `bb346e2674d64486a0558e55d7a35c40a9129699b442d075797b39aa3c24db84` |
| `REPORT.md` | `2c45139f113269b9d8f624c1798a3251e07d4c9987b888690812e1f2d9e2e521` |
| `TARGET_FREEZE.sha256` | `d8d8d1a377ce0762ddf49b3d84faba01cd1266b1909a519520253ed0bf740fbe` |
| `FROZEN_TYPES.sha256` | `e337edaa8e65a6653b9c0f780459c52907cb9e0f518fb231111fd4496a1b3478` |
| `FROZEN_THEOREM_TYPES.json` | `7666dc0d1a20194d65e616f3d4dc916590ea67374978ed4d6d4554a04afc69d0` |
| `THEOREM_NAMES.txt` | `e56ffed1ca86ba5b8e3872eef39146186350102fe473a53b216fb085d59c3121` |
| `INPUT_PROVENANCE.sha256` | `1101b52650a1f93b10a00caf30deb385fa5b8f77c4c7da0d62c9ca464dd8dd11` |
| `PROOF_FREEZE.sha256` | `85f9c93e461ed021c5aa15ab6ed0435aad49b9e255d068157f93bfe3757be236` |
| `VALIDATION.json` | `470d0f56e33e0b5321b4e33e9042fbab7f2da20dcd41249926dfb9dfafa31588` |
