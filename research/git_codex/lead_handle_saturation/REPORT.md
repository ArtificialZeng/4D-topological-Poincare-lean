# LEAD-CX-OB-SATURATION — proof report

**Status DONE: official proof builds and throwing audit PASS.** Original Poincaré theorem **INCOMPLETE**.

## Exact result

```lean
Poincare4D.IdealHandleModel.annularSaturation_holds :
  Poincare4D.IdealHandleModel.annularSaturationTarget
```

For every admissible ideal design, an Ambient-minus equivalence class meeting the literal annular domain
`0 < height < 1` and `‖base‖ < 4` stays in that domain. The proof also exports the stronger equivalence
`ambientMinusRel_annular_iff` for membership at the two endpoints of any related pair.
The frozen `IdealHandleTargets` statement and the model/decomposition files were neither copied as substitute
definitions nor edited. Their reviewed source hashes were checked before proof and again at delivery.

## Generator-by-generator argument

1. **Wh — `wh_generator_annular`.** The existing `IdealDesign.same_height` gives equal heights for points in the
   same stage piece at every depth. Their depth-zero pieces give spatial norm `< 3` using
   `piece4_subset_coreU`. Thus strict annular height is transferred from one endpoint to the other. A padded
   stage-height interval is never treated as a subset of `(0,1)`.
2. **Disk — `disk_generator_annular`.** `AnnularGapBounds` proves that a finite-word middle-third gap is at least
   its width from both global endpoints: `r-l ≤ l` and `r-l ≤ 1-r`. The last clause of `IsDiskFamily` supplies
   `y ∈ [l,r]` with `|height-y| < ε+κ ≤ ρ < r-l`. Hence the height is strictly between 0 and 1. The existing
   `placedDisk_subset_coreU` gives spatial norm `< 3` for paths excluded from being empty. This proves the whole
   placed disk, including its boundary, lies in the annular domain.
3. **Closed hole — `hole_generator_annular`.** Heights are in the CLOSED finite-word gap. Its left endpoint is
   positive and its right endpoint is less than 1; existing hole support gives spatial norm `< 3`. Both gap
   endpoints are retained in this argument.
4. **Equivalence closure.** `ambientMinusRel_annular_iff` unpacks the existing admissibility witnesses, applies
   the appropriate one of those THREE lemmas in the relation case, and treats reflexivity, symmetry and
   transitivity of `Relation.EqvGen`. The frozen forward saturation target follows immediately.

The new scalar gap bounds use the existing explicit ternary `wordMap_eq`, `wordShift_nonneg`, and `wordShift_le`.
No missing leaf lemma is assumed. No Step 3, shrinking, approximation, quotient recognition, flat-cell or new
successful-input hypothesis is used. The separator clause of admissibility is available but not needed here.
The Ambient supplier REPORT was read; the proof reuses its existing geometric support ingredients directly.

## Official receipts

Commands were run in order, each module officially compiled before starting the next:
`python3 environment/build.py <Module>`. Every official attempt succeeded at its first run.

| Module | Receipt | Exit | Seconds | Peak RSS KiB |
|---|---|---:|---:|---:|
| `AnnularGapBounds` | `build/AnnularGapBounds-001.json` | 0 | 11.777 | 3,827,744 |
| `AnnularSaturation` | `build/AnnularSaturation-001.json` | 0 | 14.897 | 3,789,152 |
| `AuditAnnularSaturation` | `build/AuditAnnularSaturation-001.json` | 0 | 12.846 | 4,141,456 |

The two mathematical build logs are empty. The audit log contains the check ledger and
`ANNULAR_SATURATION_AUDIT_PASS`. All receipt source-before/source-after, source snapshot, log, object and
environment hashes were checked against the delivered files. The 240-second / 8-GiB caps were retained.
`build/toolchain-version.txt` records Lean 4.35.0 Release, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, arm64-apple-darwin24.6.0.

## Audit

`AuditAnnularSaturation` throws unless the exported endpoint is a theorem whose type is exactly
`mkConst Poincare4D.IdealHandleModel.annularSaturationTarget`, and that target originates in `IdealHandleTargets`.
It also pins the origins of the annular domain, admissibility and both Ambient relations.

Every declaration in both owned mathematical modules is enumerated using imported module metadata, including
private/generated declarations. The gate rejects owned axioms, unsafe/partial/implementedBy declarations, missing
constants and nonstandard transitive axioms. A single shared traversal of ALL owned types and bodies validates
the union of their axiom closures; this implies the property for every individual owned constant. The audit is
an elaborator command and declares no mathematical theorem or axiom of its own.

Official counts: **10 owned constants**, **0 private/generated**, **21,506 transitive dependencies**. The only
axioms encountered are `propext`, `Classical.choice`, `Quot.sound`. The gate also follows owned proof auxiliaries
and throws unless the endpoint actually consumes EACH of the Wh, disk and hole generator lemmas.

## Probe/failure record and integrity

The prepared `001-Imp` predates this run. The requested first import check was explicitly run as `002-Imp`, exit 0.
`003-AnnularGapBounds` failed on an accidental nonexistent inequality projection in the last line. It is retained;
`004-AnnularGapBounds` passed after replacing that line by the direct strict-inequality chain.
`005-AnnularSaturation` and `006-AuditAnnularSaturation` passed on their first attempts.
Official failures: **zero for all three modules**. Probe failures: **1 / 0 / 0** respectively. No watchdog kill or
strike threshold. No forbidden proof feature or new axiom. The stronger lemma statements do not add premises to
the frozen theorem.

`SOURCE_FREEZE.sha256` freezes the delivered Lean sources. `INPUT_PROVENANCE.sha256` records the bounded read-only
input ledger. `FILE_HASHES.sha256` lists every regular file in this scope, including REPORT and HANDOFF, except
that manifest itself to avoid a self-reference. `EVIDENCE.json` contains the receipt and probe ledger.

All writes stayed in the assigned scope. No Git command/state change, installation, config/environment edit,
sub-agent, external message or session control was used. The frozen source scope, review scope, Ambient proof
scope and prior adapter scope were read-only.

## Scope

Only the annular saturation obligation is closed. This is not Theorem 8.1 or its reduction, handle-quotient
metrizability/properness, collar gluing, central-cell completion, an actual/ideal comparison, Casson standardness,
DET, a proper product, or the original theorem. Independent review passed the frozen statement; this packet is
author official compilation/audit evidence and does not claim a fresh independent review of its proofs.
