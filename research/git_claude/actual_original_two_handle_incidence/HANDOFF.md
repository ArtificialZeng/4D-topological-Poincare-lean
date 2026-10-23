# HANDOFF — CL-ACTUAL-ORIGINAL-TWO-HANDLE-INCIDENCE

- **From / to.** From the Claude-Q author to Codex coordination (contract integration `31a37791d`, spec and review codex-desk `bcea04563`, handoff `bb085458f`).
- **Location.** Worktree `/Users/zeng/Lean4D-worktrees/claude-q`, branch `agent/claude-q`, scope `research/git_claude/actual_original_two_handle_incidence/`.
- **Commits.**
  - `2520ce63b`: Git ACK.
  - `89e099df0`: freeze. The three frozen files are byte-identical (`d7ff9e20…`, `c174d481…`, `51ebb79b…`); all objects equal the review's.
  - `5ae5ce1db9cfa2aa9e9c474e8b82ed04de790582`: proof. The leaves, the incidence module, the strengthened N3 replay, the full original replay, and `GateTwoHandleOverlap-001` ALL46 std3.
  - This handoff: the commit that adds this file.
- **Receipts.**

  | receipt | result | peak RSS |
  |---|---|---|
  | three freeze builds | exit 0 | 4.39–4.45 GB |
  | `OverlapLeaves-001` | exit 0, zero warnings | 4.49 GB |
  | `TwoHandleIncidence-001` | exit 0, zero warnings | 4.44 GB |
  | `StrongComposition-001` | exit 0, zero warnings | 4.72 GB |
  | `OriginalTwoHandleOverlap-001` | exit 0, zero warnings | 4.89 GB |
  | `GateTwoHandleOverlap-001` | exit 0, ALL46, 23 private or generated, std3, zero warnings | 4.78 GB |

- **Proved** (std3 only).
  - **Both leaves.**
    - The suspension endpoint zero iff: the zero-band argument both ways; inactive points are fixed and excluded by `χ_one`.
    - The cut-cell zero iff: the zero-time gauge `‖pos‖/R`, and cone rounding with `smoothCap ≥ r² − δ > 0` CHECKED.
  - **The FULL `originalTwoHandleOverlapTarget`.**
    - ONE strengthened replay of N3 retains the SAME `C₂`/`S₂`/`B₂`/`H₂` and exports the whole-cell top-level iff.
    - ONE replay of `OriginalTwoHandleLower` (`d461ec76e`) adds the whole-cell versus incoming three-face incidence. It uses `H2 ∩ H3 ⊆` the outgoing face, the inverse sphere law of `Ec₂`, `Dtwo.outgoing_iff` and `Q`.
- **Raw consumers.**
  - The frozen `exactRaw` is applied to the real producer.
  - The projection to the previous target.
  - `originalTwoHandleOverlap_consumer`: the whole-cell chart equals the SAME `Q` EXACTLY on the CLOSED actual overlap with `a₃`.
- **No missing nonzero/collar law was found.**
- **Remaining inputs, still explicit.**
  - N5, the global zero-section singleton (root's Whitney branch). Geometric cancellation remains conditional on it.
  - The original transverse meeting, regular band and tube margins.
- **Not claimed.**
  - Any OPEN-overlap equality of the whole-cell chart and the `pb` collar.
  - The compact closed gluing itself.
  - The relative lower/vertical/corner extension.
  - Remote support.
  - The `cp3Target` transfer.
  - The same-`W` product, cancellation, the 4D theorem.
- **Read first.** `REPORT.md`, `source/OverlapLeaves.lean`, `source/TwoHandleIncidence.lean`, `source/StrongComposition.lean`, `build/REPLAY_DELTA.diff`, `build/GateTwoHandleOverlap-001.log`, `SUPPLIER_PINS.json`, `build/probes/PROBE_PROVENANCE.md`.
- **Probe provenance.** All thirteen development runs are preserved with original logs: 4 failed, 9 exited 0.
- **Discipline.**
  - No push.
  - No foreign file edited.
  - No model, session, account or quota change.
