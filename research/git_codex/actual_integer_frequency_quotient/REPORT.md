# Actual integer-frequency normal quotient and complete frontier — proved

Contract `c9155cb3fec23398f8dd524b498ac310bff3c78b`. Exclusive new scope: `research/git_codex/actual_integer_frequency_quotient/`.

The unchanged frozen `integerFrequencyFullQuotientTarget` is **PROVED** for every `m : ℤ`, including zero and negative frequencies. All required exports are actual Lean theorems:

- `integerFrequencyQuotientTarget_holds` — CP1;
- `integerFrequencyBoundaryTarget_holds` — CP2;
- `integerFrequencyFullQuotientTarget_holds` — the combined target;
- `integer_frequency_expanded_raw_consumer` — the literal expansion of both frozen raw targets, without any desired conclusion as an input.

The SPEC `source/IntegerFrequencyQuotientTarget.lean` was copied byte-for-byte and compiled FIRST, before proof modules. [TARGET_FREEZE.json](TARGET_FREEZE.json), [SPEC_ACCEPTANCE.json](SPEC_ACCEPTANCE.json), and [IntegerFrequencyQuotientTarget-001.json](build/IntegerFrequencyQuotientTarget-001.json) record the exact source and receipt bindings. The SPEC author is `949beb1743e76689fb9f4f873a768f7fc97fbd6a`; the actual sealed C2 producer is `c6b3d6d0e370b839de1005112d30f224dda52c78`. The actual C2 `multiPatch`, integer clock and amplitude are unchanged.

CP1 uses the SAME actual `fderiv ℝ (multiPatch m)` throughout. [FrequencyColumns.lean](source/FrequencyColumns.lean) derives actual columns, their explicit coefficients and continuity from C2 `multi_fderiv`/`multi_smooth`; the true C2 vertical-column nonzero theorem yields positive length. The actual coefficients, trig identity and original amplitude positivity exclude the bad reflection pole. [FrequencyHouseholder.lean](source/FrequencyHouseholder.lean) adapts the specialized shear/column arguments and reuses the old GENERIC reflection identities, yielding exact equality of the reading kernel with the actual derivative range and the explicit frozen right-inverse identity. [IntegerFrequencyQuotientMain.lean](source/IntegerFrequencyQuotientMain.lean) constructs the actual quotient lift/CLE with the all-vector `mk` formula and proves both whole-rectangle continuity assertions. The real-linear right inverse is the literal frozen `unshear ∘ normalReflect ∘ outLift`; it is not selected from a surjectivity premise.

CP1's genuine main/object receipt was delivered immediately on pass and recorded in [CP1_CHECKPOINT.json](CP1_CHECKPOINT.json), then CP2 continued without review wait.

CP2 computes the actual `e1` reading at EVERY real bottom parameter. With `s=sin(angle_m m u)`, `c=cos(angle_m m u)`, `n=sqrt(1+s²/4)`, and `den=n*(n-s/2)>0`, [FrequencyBottomReading.lean](source/FrequencyBottomReading.lean) proves exactly

`multiReading m (u,0) e1 = complex(-s*c/den, -1+s²/den)`.

Nonvanishing is proved via the ACTUAL bottom derivative range: e1 cannot lie in it, and the already proved exact kernel transfers that fact to the actual quotient reading. This is not a sheet-normal reading or an auxiliary ellipse. [IntegerFrequencyBoundaryMain.lean](source/IntegerFrequencyBoundaryMain.lean) proves the actual other three edges identically `-Complex.I` on their entire required closed intervals. The helper identities even hold for all real parameters on those edges. Closed-rectangle frontier membership then gives nonzero at EVERY frontier point, retaining every vertex. No old unique-zero or one-zero excision theorem is applied.

| Checkpoint | Receipt | Result |
|---|---|---|
| Unchanged raw SPEC frozen first | [IntegerFrequencyQuotientTarget-001](build/IntegerFrequencyQuotientTarget-001.json) | exit 0 |
| True derivative columns and pole clearance | [FrequencyColumns-001](build/FrequencyColumns-001.json) | exit 0 |
| Actual kernel and explicit right inverse | [FrequencyHouseholder-001](build/FrequencyHouseholder-001.json) | exit 0 |
| CP1 actual CLE and both continuity assertions | [IntegerFrequencyQuotientMain-001](build/IntegerFrequencyQuotientMain-001.json) | exit 0 |
| Exact bottom formula/positive denominator/nonzero | [FrequencyBottomReading-003](build/FrequencyBottomReading-003.json) | exit 0 |
| CP2 full frontier and combined primary | [IntegerFrequencyBoundaryMain-003](build/IntegerFrequencyBoundaryMain-003.json) | exit 0 |
| Literal expanded frozen raw consumer | [IntegerFrequencyRawConsumer-001](build/IntegerFrequencyRawConsumer-001.json) | exit 0 |
| Every owned/private/generated std3 and safety | [IntegerFrequencyAudit-001](build/IntegerFrequencyAudit-001.json) | exit 0, ALL111/8 |

Official Lean 4.35 kernel checking passed. The final all-owned audit scans 111 declarations across 8 modules, including 33 generated declarations; no private declarations are present. Every audited declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`. The gate rejects axiom/unsafe/partial/implementedBy declarations and checks every required producer plus the exact raw consumer. All four exports print only these three axioms.

[FINAL_VERIFICATION.json](FINAL_VERIFICATION.json) binds every current source/object/successful receipt, the target freeze and actual compile ordering, the official executable hash, the unchanged SPEC, and selected direct source/object/receipt suppliers. There were 12 bounded build attempts: 8 successful current modules and 4 failed attempts, all preserved with actual source snapshots, logs, receipt hashes and environment snapshots. The failures concern inverse-expression normalization, a simplified zero-product disjunction, and explicit real-pair/complex normalization. No watchdog kills occurred. Peak observed RSS was 4,416,077,824 bytes, below 5 GiB; each invocation is capped at 240 seconds. The run is bounded by 1800 seconds. The remaining final compiler warnings are tactic-style warnings in the bottom formula proof.

No gap remains in the assigned quotient/boundary target. [REMAINING_DAG.json](REMAINING_DAG.json) records the next root-owned task: winding of the ACTUAL complete frontier reading, expected `-m`, is **not proved or assumed here**. No native integer/Euler difference, zero framing, new global insertion/ledger, iteration, DET or full Freedman/Poincare claim is made. Optional interior zero classification was not performed.

[PROVENANCE.json](PROVENANCE.json), [DIRECT_SUPPLIER_PINS.json](DIRECT_SUPPLIER_PINS.json), [CHECKPOINTS.json](CHECKPOINTS.json), and [CP2_CHECKPOINT.json](CP2_CHECKPOINT.json) record the exact mathematical correspondence, sealed dependencies and real checkpoints. No predecessor or other-author source was changed. No Git, models, pushes, foreign writes, dependency rebuilds or network/account/API changes were used. The coordinator commits; no new commit SHA is claimed. [HOST_COMMIT_FILES.txt](HOST_COMMIT_FILES.txt) and [MANIFEST.sha256](MANIFEST.sha256) give the exact handoff without compiled objects; [RUN_ACCOUNTING.json](RUN_ACCOUNTING.json) records the bounded run.
