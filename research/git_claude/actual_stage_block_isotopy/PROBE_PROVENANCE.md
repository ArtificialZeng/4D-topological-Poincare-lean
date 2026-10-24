# Probe provenance — CL-ACTUAL-STAGE-BLOCK-ISOTOPY

Development probes are NOT evidence. Evidence is only the `environment/build.py` receipts in `build/`.

**Runner.** `build/probes/probe.py`:
- the same `lean` and `LEAN_PATH` as `environment/environment.json` (root `3b361e753`'s committed path verbatim, own
  objects prepended);
- a self-watchdog: default 240 s (`PROBE_TIMEOUT` lowered it for bisection runs) and 6 GiB;
- no receipts. Every run is archived before it starts.

**Official builds** (all exit 0, zero warnings, std3):
- Target-001 and Raw-001 (freeze `63757c511`, committed BEFORE the proof).
- Proof `StageBlockIsotopy`-001.
- **Gate-001**, the accepted gate:
  - ALL26 (private 0, generated 7);
  - closure 81,240; 16 direct USES;
  - per the efficiency clause, no import whitelist or census.

| run | result | what failed / changed |
|---|---|---|
| 001-TargetProbe | exit 0, 0 warnings | The draft Target. The official Target is byte-identical. |
| 002-M | TIME (240 s) | First full draft. No output before the kill. |
| 003-Seam | TIME (150 s) | The seam lemma alone. The slow step is inside it. |
| 004-SeamA | exit 0 | Case skeleton with four `sorry`s. The trichotomy and its `rfl` substitutions are fast. |
| 005-SeamB2 | exit 0 | The far-levels branch alone is fast. |
| 006-SeamB3 | exit 0 | The same-level branch alone is fast. |
| 007-SeamB1 | TIME (60 s) | The child-side branch is the slow one. |
| 008–011 SeamV1–V4 | exit 0 | Child branch bisected step by step, with the split rewritten to `obtain rfl \| h2 : e = d+1 ∨ d+2 ≤ e := by omega`. Fast after each step: `adjacent_level`, `subst`, `adjacent_block_equal_iff`, `rw [hp]`. |
| 012-SeamV5 | exit 0 | Closed with `explicitAttachMap_mem_boundary` given EXPLICIT arguments (sign, count `fun _ => T.kinkCount (d+1) w`, port). The 007 form had used `_ _ _`. The split form changed at the same time (V1), so the two changes were not isolated separately. |
| 013-Seam2 | exit 0 | Full seam lemma, both adjacent sides. The parent side also uses explicit `corrected_mem_boundary (T.sign (e+1) v) a`. |
| 014-M | exit 1 | Errors: a subtype lambda annotation, unknown `continuous_iff_continuousOn_univ` (replaced by `← continuousOn_univ`), and `symm_fix` arity (it takes no `N`). Deprecations (`dif_pos`/`dif_neg`/`restrict`) were replaced by `dite_eq_left`/`dite_eq_right`/`domRestrict`. |
| 015-M | exit 0, 0 warnings, std3 | Whole target and `exact_consumer`. |
| 016-M | exit 0, 0 warnings, std3, no `sorryAx` | Adds `expanded_consumer`, which destructures `exactRaw` at full arity (12). The official proof is byte-identical. |
| 017-GateProbe | exit 0 | The generated gate (no receipt). The official gate is byte-identical. |

No run was deleted.
