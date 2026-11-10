# LEAD-CX-OB-SATURATION — DONE

2026-11-11. Scope: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_handle_saturation`.
**Status DONE.** Original theorem remains **INCOMPLETE**. Only the annular saturation obligation is proved.

Exact endpoint: `Poincare4D.IdealHandleModel.annularSaturation_holds : annularSaturationTarget`.
The frozen target comes from `IdealHandleTargets`; its bytes, and those of the model/decomposition, are unchanged.
Separate Wh/disk/hole lemmas prove annular membership equivalence; EqvGen induction gives the exact target.
`REPORT.md` gives proof details, reused suppliers and validation limits.

## Official results

| Module | Receipt | Exit | Seconds | Peak RSS KiB |
|---|---|---:|---:|---:|
| `AnnularGapBounds` | `build/AnnularGapBounds-001.json` | 0 | 11.777 | 3,827,744 |
| `AnnularSaturation` | `build/AnnularSaturation-001.json` | 0 | 14.897 | 3,789,152 |
| `AuditAnnularSaturation` | `build/AuditAnnularSaturation-001.json` | 0 | 12.846 | 4,141,456 |

The official audit passed: exact frozen type; five frozen declaration origins; all 10 owned mathematical
constants safe and with only standard-three transitive axioms; 21,506 dependency constants; actual consumption
of all three generator lemmas. No extra target hypotheses. All official source/snapshot/log/object/environment
hashes match the final bytes. All runs retained the prepared 240-second / 8-GiB limits.

## SHA256 and complete file ledger

```
5b9d66b7ebde6fcc90cca212f607a71710e1c76b59c27de29fe4da489152263a  source/AnnularGapBounds.lean
f99451a18619b878b2c9630f1035446ff3a787ef9a254f964f0de047334c0baf  source/AnnularSaturation.lean
4d1bbd66ede8b39ec4dd9f9a4f990b89ee38ea596e8154fd336d13feb454ca38  source/AuditAnnularSaturation.lean

```

`SOURCE_FREEZE.sha256` SHA256: `7295a1d82e48a4ff6870a6b11537ea2a1a05f6b26383551ff13f2d72992f1882`.
`INPUT_PROVENANCE.sha256` SHA256: `8bd98eeebf0e643e29e97aedb7b3e137c57b5f3123fec775e407aa882c545afe`.

**SHA256 of EVERY file** (sources, objects, receipts, snapshots, logs, prepared environment, probes, REPORT and this
HANDOFF) is in `FILE_HASHES.sha256`. The manifest excludes itself to avoid a hash self-reference; HANDOFF's own
hash is listed there. No file content was changed after generating that final manifest.

## Failed-build counts

| Module | Failed official builds | Failed probe compiles |
|---|---:|---:|
| AnnularGapBounds | 0 | 1 |
| AnnularSaturation | 0 | 0 |
| AuditAnnularSaturation | 0 | 0 |

Failed run `003`: the last inequality chain accidentally projected a nonexistent field. Successful run `004`
corrects it using strict transitivity. Its exact failed snapshot/log are retained. Successful later probes:
`005` saturation and `006` audit. The first requested import probe was `002`, exit 0; prepared `001` also exit 0.
No strike cap or watchdog limit was reached. There is no remaining error or mathematical obstruction.

## leaf lemmas for a weak prover

None required, assumed or left open in this target.

## Stop and boundaries

**STOPPED after the passing official audit and final documentation.** Ready for the lead's review/commit decision.
No broader handle/alpha theorem or other obligation was started. No Git commands, foreign writes, installation,
config/environment edit, sub-agent, external message or session control. The input scopes remain read-only.

---

## Preserved chronological progress record

# LEAD-CX-OB-SATURATION — active handoff

Status: PARTIAL (work in progress), 2026-11-11. Original theorem INCOMPLETE.
Scope: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_handle_saturation`.

Read the frozen model/decomposition/targets, both sanity sources, SPEC and proof DAG; read the saturation
and scope findings plus obligation table of the independent review, and the Ambient proof REPORT.
The prepared import probe was explicitly run: `002-Imp`, exit 0 (the prepared `001-Imp` also exited 0).

Plan: prove the endpoint margins for a middle-third gap and the resulting strict (0,1) bound for nearby disk
heights; then one preservation lemma each for Wh, disk and hole generators; conclude by EqvGen induction.
Use the existing Wh `same_height` and existing spatial support, not a shrinking theorem.

No questions, sub-agents, Git commands, installations, configuration/environment edits or foreign writes.
Frozen source files remain read-only. No new axiom or prohibited proof feature.

## Counts

Official failed builds: 0. New failed probes: 0. No strike cap reached.

## leaf lemmas for a weak prover

None required or assumed.

## Module 1 complete

`AnnularGapBounds-001`: official exit 0, empty log, no watchdog kill. Proves both gap endpoint margins,
strict (0,1) bounds for heights less than one gap-width from a closed gap, and strict placed-disk heights.
Failed probe `003-AnnularGapBounds`: one accidental invalid inequality projection; fixed in successful `004`.
Failed official builds: 0. Failed probes for AnnularGapBounds: 1 (below cap).
Next: separate Wh/disk/hole generator lemmas and the exact frozen saturation theorem.

## Module 2 complete

`AnnularSaturation-001`: official exit 0, empty log, no watchdog kill. Successful probe `005`, exit 0;
no failed probes of this module. The theorem `Poincare4D.IdealHandleModel.annularSaturation_holds` has the
stated frozen target type. The Wh, disk and closed-hole cases each have their own lemma; the stronger
membership equivalence is carried through all EqvGen constructors, including symmetry and transitivity.
Next: the throwing exact-type/provenance/all-owned safety and standard-axiom audit.
