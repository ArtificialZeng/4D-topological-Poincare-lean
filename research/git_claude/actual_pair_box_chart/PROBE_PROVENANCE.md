# Probe provenance (CL-ACTUAL-PAIR-BOX-CHART)

Every scratch run is archived in `build/probes/` (`NNN-<stem>.lean` snapshot taken BEFORE the run, plus `.log`).
- The runner `build/probes/probe.py` uses this scope's `lean`/`LEAN_PATH` (env `287cdfdf`), writes no receipts or
  objects, has an 8 GiB / 600 s self-watchdog, and writes `### scope=…` as the first log line.
- `pre021-Q13` is the first API query of this task. It ran from the LB-2 probe directory (scope line
  `actual_pair_lower_block`) before this scope existed, and is copied here unchanged.

| run | file | exit | what it checked / what failed | fix |
|---|---|---|---|---|
| pre021 | Q13 | 1 | `adjunctionCell_eq_lower_iff` (under `Manifold.Attachment`), `adjunction_coherence` (under `DifferentialGeometry.Topology`), `φ2 : StandardHandle 2 3 ≃ₜ H2`, `φ3 : … ≃ₜ H3`, `Homeomorph.compactSpace`, `continuous_adjunctionCell`, `toUnion` | — (query) |
| 001 | T (= frozen `PairBoxChartTarget`) | 0 | the frozen statement compiles, std3, after one closing parenthesis was removed in the generator before this first compile | — |
| 002 | Inputs (= `PairBoxChartInputs`) | 0 | input inhabitance proved from LB-2; ONE linter warning (unused binder `hZlow` in the inhabitance statement) | renamed `_hZlow` in the inhabitance statement only; the frozen target is unchanged (sha re-checked) |
| 003 | Tools (= `PairBoxChartTools`) | 0 | model compactness and `exists_box_union_chart`, first try | — |
| 004 | Box (= generated `PairBoxChart`) | 1 | `rw [e] at h` on the face element (the motive is ill-typed under implicit transparency: `incomingFace` membership vs `onFace`); four `congrArg Subtype.val` resolved against the WRONG subtype | a `subst` lemma over `incomingFace` elements; `Subtype.ext_iff.mp` |
| 005 | Box | 1 | `Subtype.ext_iff.mp` STILL elaborated against the expected outer subtype (4 sites) | elaborate each equation first, without an expected type (`have e := …`) |
| 006 | Box | 0 | the full proof, zero warnings, 5.05 GB | — |
| 007 | Ret (= `PairBoxChartRetains`) | 0 | the projection onto frozen LB-2 | — |
| 008 | Con | 1 | `Con` is a reserved file name on some operating systems (probe file name only) | renamed the probe copy `SameW` |
| 009 | SameW (= `PairBoxChartConsumer`) | 0 | the SAME-witness consumer, 5.38 GB | — |
| 010 | Gate (= `GatePairBoxChart`) | 0 | the full all-owned gate | — |

**Official receipts** (`build/`), all exit 0 with zero warnings:
- `PairBoxChartTarget-001`, `PairBoxChartRaw-001`, `PairBoxChartInputs-001` (frozen, freeze `945c6a5b3`);
- `PairBoxChartTools-001`;
- `PairBoxChart-001` (5.07 GB, 120 s);
- `PairBoxChartRetains-001`, `PairBoxChartConsumer-001` (5.46 GB);
- `GatePairBoxChart-001`.

Every final receipt's `source_sha256` equals the committed source. No build was killed or failed.
