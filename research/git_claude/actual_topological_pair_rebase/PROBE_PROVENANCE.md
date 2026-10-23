# Probe provenance (CL-ACTUAL-TOPOLOGICAL-PAIR-REBASE)

Every scratch probe run is archived in `build/probes/` as `NNN-<stem>.lean` (the source snapshot, taken BEFORE the run)
plus `NNN-<stem>.log`. The runner is `build/probes/probe.py`:
- the same `lean` and `LEAN_PATH` as `environment/environment.json`;
- no receipts and no objects;
- a self-watchdog of 240 s and 5 GiB.

Probes 001–004 ran under the first environment; 005–009 ran under the final one, which appends only the root collar
objects dir at the END of the LEAN_PATH. Official receipts are in `build/` (see `REPORT.md`).

| run | file | exit | what it checked / what failed | fix |
|---|---|---|---|---|
| 001 | RF1 (= `RebaseAtRefl`) | 0 | L0 calibration | — |
| 002 | RO1 (= `RebaseOverlap`) | 1 | ONE error: `rw [← e1]` gave "motive is not type correct", because the rewritten term occurs inside the subtype proof `hx'` | `refine Eq.trans ?_ e1` |
| 003 | RO1 | 0 | moved overlap; zero warnings | — |
| 004 | RP1 (= `RebasePackage`) | 0 | moved enlarged-radius package, first try; zero warnings | — |
| 005 | PR1 (= `PairRebaseProof`) | 1 | three errors, listed below | all three fixed in `spec/moved_branch.lean.txt` |
| 006 | PR1 | 0 | full T1 proof; zero warnings | — |
| 007 | GatePairRebase | 1 | `ConstantInfo.getUsedConstants` does not exist in Lean 4.35 | match `.thmInfo`/`.defnInfo`/`.opaqueInfo` and use `Expr.getUsedConstants` |
| 008 | GatePairRebase | 1 | the closure check threw on `Lean.Name.anonymous`, a core computed-field constructor that carries `implemented_by` | closure check limited to `unsafe`; `implemented_by` there is counted (5), while OWNED modules keep the full unsafe/partial/implementedBy check |
| 009 | GatePairRebase | 0 | full gate; zero warnings | — |

The three errors of run 005:
1. `exact Subtype.property _` hit a higher-order metavariable; replaced by `(Ts _).val.property`.
2. `congrArg Subtype.val …` was elaborated against an unfolded `inFace`; replaced by a `have h1 := …` with no expected type.
3. `have hlam := T.one_lt` had been dropped while hand-copying the `ca` block, so `linarith` failed; restored.
