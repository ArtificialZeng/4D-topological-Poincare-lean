# Probe provenance: CL-RESUME-JUNCTION-LOCAL-INVERSE

Every probe run is kept as `build/probes/runs/NNN-<stem>.lean` and `.log`.
- The source snapshot is taken BEFORE the run.
- The last log line records `exit`, the watchdog `reason`, peak RSS and wall time.
- Runner: `build/probes/probe.py`, with the same `lean` and LEAN_PATH as `environment/build.py`, no receipt and no olean, and a 6 GiB / 240 s self-watchdog (`PROBE_TIMEOUT` lowered to 200/230 s for the bisection runs).
- The official builds use the supplier environment's watchdog (5 GiB, 240 s). Every official peak stayed below it; the gate's 5.02 GB is the closest.
- No killed run was re-run unchanged: each run after a kill changed the source.

| run | file | exit | peak | note |
|---|---|---|---|---|
| 001 | Defs | 1 | 4.28 GB | diagnostic `#print`s: `signedSwap`, `planeTwist`, `homeo`, `cReg`, `jPolarOK`, `boundarySet`, and the readout/chart lemma signatures. The only error is a deliberately probed name (`InfiniteCorrected.blockIn_injective`) that does not exist |
| 002 | Defs2 | 1 | 4.27 GB | diagnostic: `eamW`, `jPoint`, `eam_jPoint`, `homotopyFun_local`, `localHomotopy`, `isEmbedding_blockIn`, `localInclusion_interior_iff`, `jChart_eq_parent_interior`, `jDiskInv_jDisk`, `cdisk_injective`, `original_attach_arc`, `arc_realization`. The only error is an unimported name (`exp_three_pi_div_two` from my terminal scope), so it is re-proved locally |
| 003 | JunctionLocalInvFreeze | 0 | 4.27 GB | the freeze module; byte-identical to the official `JunctionLocalInvFreeze-001` source |
| 004 | JunctionLocalInvProof (lemmas only) | 1 | 4.33 GB | `epsilon`/`phaseConstant` not opened; `rfl` against goals that `simp only` had already turned into `True` |
| 005 | JunctionLocalInvProof (lemmas only) | 0 | 4.33 GB | angles, twist, `jDiskInv_angles` and `arc_left`/`arc_right` compile, with one unused-`ring` warning that was removed |
| 006 | JunctionLocalInvProof (full) | -9 | 4.37 GB | TIME at 240 s, with parse errors: the reserved token `σ` (in `set σ := …`) |
| 007 | JunctionLocalInvProof (`σ → sg`) | -9 | 4.40 GB | TIME at 240 s, so I bisected instead of re-running |
| 008 | BisectB (up to `track_port`) | 0 | 4.33 GB | 17.7 s |
| 009 | BisectA (through `track_port`) | 0 | 4.37 GB | after moving the radius inequalities into the clean-context lemma `big_radius_bounds`; 16.5 s, one unused-binder warning (statement changed to `∧`) |
| 010 | BisectC (through `trackG`) | 1 | 4.38 GB | `apply Prod.ext rfl` failed to unify in `seam_readout` |
| 011 | BisectC | 0 | 4.38 GB | `Prod.ext` with separate `rfl`/`Subtype.ext` branches; 16.4 s |
| 012 | BisectM1 | 0 | 4.40 GB | main theorem with `him` and `hphase` stubbed (`sorry`, probe only): 19.8 s |
| 013 | BisectM2 | 0 | 4.40 GB | real `him`, `hphase` stubbed: 20.3 s |
| 014 | BisectM3 | 1 | 4.40 GB | full file with `maxHeartbeats 1000000`: deterministic timeout at `whnf`, located at `cdisk_injective _ _ (hc'.trans (cdisk_diskPoint _ _ p hreg).symm)`, an implicit-argument unification. THIS was the 240 s cause |
| 015 | BisectM4 | 1 | 4.41 GB | explicit arguments, typed `hcd`/`hX`: fast (18.5 s). The remaining error was `congrArg Subtype.val` leaving `↑⟨_, _⟩` unreduced |
| 016 | BisectM5 | 0 | 4.40 GB | `hX'` with an explicit type: std3, 17.3 s |
| 017 | JunctionLocalInvProof | 0 | 4.41 GB | the real source (no heartbeat override): std3, zero warnings; byte-identical to the official `JunctionLocalInvProof-001` source |
| 018 | AuditJunctionLocalInv | 1 | 5.02 GB | supplier name needed the `Poincare4D.` prefix (`Poincare4D.DistinguishedTorus.isEmbedding_blockIn`) |
| 019 | AuditJunctionLocalInv | 0 | 5.02 GB | gate passes; byte-identical to the official `AuditJunctionLocalInv-001` source |

- The frozen target (Codex-2's) was never changed, and the phase assertion was never adjusted.
- The `sorry` stubs exist only in the probe-only bisection files `BisectM1`/`BisectM2`. The official sources contain none, as the gate's std3 check confirms.
- No write outside this scope.
