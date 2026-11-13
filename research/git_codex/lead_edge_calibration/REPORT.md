# Edge calibration report — outcome C

2026-11-12. Codex, author under Claude's lead. **C: honest partial.** The raw one-one target is neither proved nor refuted, in any of the four sign cases. The corrected explicit-tube alternative is proved in all four cases. The original theorem is INCOMPLETE.

Only `lead_edge_calibration` was written. The old placement/review packages and other authors' scopes were read-only. No Git state changes, installs, configuration/environment edits, sub-agents or session control were used.

**Frozen question and literal specialization.** `EdgeCalibrationTarget` was officially compiled before TARGET_FREEZE.sha256 was written. The source is exactly `Block s ⊕ StandardCompactHandle 1`, with the raw generator `attachMap s (fun _ => 1) 0 ∘ markingTwist σ` glued to the standard full closed attaching torus. `Calibrated s σ` asks for a whole homeomorphism to the standard compact handle, fixing every corrected parent outer parameter.

The tree source additionally has a sigma indexed by its kinks. `eraseQuotient` constructs the actual quotient homeomorphism eliminating Fin 1, with explicit continuous inverses; it fixes every parent point. `native_of_calibration` takes exactly the frozen `ZeroFramingCalibration.edgeFill/edge_outer_eq`, with no new premise. `normalization_holds` proves every arity-one/count-one dependent node datum has a literal `oneData s σ` presentation. `specialization_holds` and `calibration_at_one_one_node` give the corresponding marked one-one calibration. `unaryTree` realizes all four pairs of signs, and

```lean
theorem target_of_all_calibrations
    (h : ∀ T : LevelTree, Nonempty (ZeroFramingCalibration T)) :
    edgeCalibrationOneOneTarget
```

is proved. This is the precise necessary-consequence statement; a calibration for one fixed node does not imply all four unrelated sign cases without a universal supplier.

**What is proved.** All names below are in `Poincare4D.EdgeCalibration`. “Official” means actual source build with a saved receipt, not a probe.

| Statement | Status and scope |
|---|---|
| `specialization_holds : specializationStatement` | Official; literal tree-to-block restriction including full marking. |
| `normalization_holds : normalizationStatement` | Official; no one-one node omitted by dependent count/sign packaging. |
| `target_of_all_calibrations` | Official conditional implication above; not a supplier of that assumption. |
| `edgeCalibrationOneOneCorrected_holds : edgeCalibrationOneOneCorrectedTarget` | Official; the whole corrected quotient and the full closed outer-mark equation, all four signs. |
| `rawFromComparison_holds : rawFromComparisonStatement` | Official; an explicitly supplied parent-fixed raw/corrected quotient comparison would transfer the corrected calibration. It constructs no comparison. |
| `oneKinkCorrection_holds : oneKinkCorrectionStatement` | Official; σ 0=true gives +2, σ 0=false gives −2. |
| `oneKinkCorrectionNonzero_holds : oneKinkCorrectionNonzeroStatement` | Official; exponent nonzero in both cases. |
| `normalLoopObstruction_holds : normalLoopObstructionStatement` | Official; the normal trajectory is not based-homotopic to the zero-twist trajectory. |
| `diskExtensionObstruction_holds : diskExtensionObstructionStatement` | Official; no extension of that prescribed positive parallel across the base disk taking values in the punctured normal disk. |

**Corrected proof, without a success certificate.** The corrected quotient's generating parent map is `CoreFramedTubeBridge.explicitAttachMap s (fun _ => 1) 0`, without the child twist. This is a change of both the old raw tube presentation and the child parametrization. The proof uses the importable promoted modules under `Poincare4D.Freedman.Casson.TreeRealization` and `...FiniteCancellation`; no environment modification was necessary.

1. Evaluate the parent by the existing actual `ArbitraryTree.block s` and the child standard handle by the existing actual `ArbitraryTree.cap s 0 1` into the same standard compact handle.
2. The exact cap trace makes this evaluation constant on the independently defined generating relation.
3. Descend it through `Quot` with the quotient topology.
4. `block_caps_cover` proves surjectivity; Fin 1 has only one cap.
5. Existing closed embeddings give injectivity on each piece. `block_mem_cap_iff` and `cap_trace` identify every mixed coincidence with the precise seam, proving injectivity of the descended map.
6. Compactness of the source quotient and Hausdorffness of the target turn that continuous bijection into `correctedHomeomorph`.
7. `block_outer`, whose proof comes from `finitePair_outer`, gives the full pointwise parent outer equation, including the normal rim.

The child sign does not enter this corrected replacement test: replacement is through its corrected marking. The theorem retains an explicit universal σ binder so that its scope is all four cases. This unused binder produces a harmless linter warning in the frozen target.

**The guidance needs a qualification.** The raw diagnostic proves the raw seam exactly; it does not identify the raw tube with the explicit one or extend a torus automorphism over a handle. `markingTwist σ` preserves the base and fixes normal zero but multiplies a positive normal parallel by phase(θ)^(±2). Thus the central-circle agreement erases exactly the information being tested.

The disk obstruction is proved by contractibility of the base disk: any boundary loop mapped through an extension to the punctured normal disk would be nullhomotopic there. The existing `normalCircle_winding_positive` computes its winding as ±2, while a constant loop has winding zero. This contradicts homotopy invariance. This proof is topological and uses no smoothness assumption.

Its limit is essential: it forbids an extension whose chosen normal component stays nonzero on that spanning base disk. A general handle homeomorphism may move the core disk or have a normal component with zeros in these coordinates. The theorem is therefore **not** a proof that every homeomorphism extending the solid-torus twist is impossible, and is not a refutation of the raw glued marked pair. An invariant of that actual pair would be needed for (B). Nonzero winding of an isolated torus map is insufficient by itself.

**Why the raw/explicit comparison is still real work.** Source inspection (ARGUED, not a new theorem) finds `FiniteKinkActualChildren.attachMap` defined using `FiniteKinkGeneratorTubes.tube` (`FiniteKinkChildrenAttachment.lean:18`). That tube is transported from `BoundaryProtectedTube`, ultimately from the selected `BoundaryPeriodicTube.tube` (`BoundaryPeriodicTube.lean:55–75`). Its exposed existence predicate remembers closed embedding, the core and open interior; it does not remember the whole transverse formula or a normal framing. The explicit tube retains the actual periodic transverse-coordinate formula. `ExplicitFiniteGeneratorTubes.coreCircle_eq_original` identifies their central circles and explicitly avoids identifying the full tubes. No theorem giving the required full framed old/new comparison was found or assumed here. A property about one selected opaque tube cannot be decided just by replacing it with a convenient witness to its existence predicate.

This makes (A)'s suggested identity-parent/child-extension route unsupported by the diagnostic alone. The winding calculation rules out the simplest no-normal-zero extension in that route. It does not settle the possibility of another route to (A), nor establish the invariant needed for (B). I cannot soundly rank the actual raw proposition as true or false from these data. **No raw sign case, and no unmarked raw whole-space homeomorphism, is claimed.**

| Parent sign s 0 | Child sign σ 0 | Raw marked target | Corrected marked target | Child correction |
|---|---|---|---|---:|
| false | false | unresolved | proved | −2 |
| false | true | unresolved | proved | +2 |
| true | false | unresolved | proved | −2 |
| true | true | unresolved | proved | +2 |

**Exact remaining goals.** The main frozen goal remains

```lean
Poincare4D.EdgeCalibration.edgeCalibrationOneOneTarget
-- ∀ s σ : Fin 1 → Bool, ∃ e : OneOneFilled s σ ≃ₜ Handle 1,
--   ∀ a, e (parentMark s σ a) = standardMark 1 a
```

The sufficient stronger comparison goal is

```lean
∀ s σ : Fin 1 → Bool, RawCorrectedComparison s σ
-- ∃ E : OneOneFilled s σ ≃ₜ CorrectedFilled s,
--   ∀ p : Block s, E (Quot.mk _ (Sum.inl p)) = Quot.mk _ (Sum.inl p)
```

It is not known necessary. A proof of it would imply the raw target by `rawFromComparison_holds`. The competing refutation goal is `¬ edgeCalibrationOneOneTarget`, or `¬ Calibrated s σ` for a specified sign pair. None of these goals is silently assumed by a delivered theorem.

**Consequence for row 8.** Keep the raw carrier's `edgeFill/edge_outer_eq` uncertified. This packet supplies no basis for declaring it false or selecting raw universally. The corrected explicit carrier passes the finite one-one marked test and is a proved finite baseline for a revised contract. A corrected field should use the actual corrected explicit seam (`correctedMark child a ~ explicitAttachMap parent count k a`), whose replacement by a standard child has no extra marking twist. In raw-child coordinates the equivalent parent leg has the inverse child twist. Merely removing a twist from the original raw `attachMap` is not the statement proved here. General counts, original-carrier comparison, smooth compatibility, Theorem 5.1 and infinite standardness remain open.

**Validation and failures.** `AuditEdgeCalibration` checks all delivered theorem types against the frozen type ledger and checks all owned declarations, including generated/private declarations, for safety and the standard three transitive axioms. It prints outcome C and rejects any new raw A/B claim. Latest receipts and exact counts appear below. Probes are not official evidence. Source/snapshot/object/log hashes bind the official receipts; no dependency-closure rebuild is claimed.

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
