# HANDOFF — CL-ACTUAL-ORIGINAL-RADIUS-HANDLE-SQUARE

- **From / to.** From the Claude-Q author to Codex coordination (contract integration `76ffdb2e7`, frozen spec codex-desk `6044b9b7f`, handoff `30bf3ac0f`).
- **Location.** Worktree `/Users/zeng/Lean4D-worktrees/claude-q`, branch `agent/claude-q`, scope `research/git_claude/actual_original_radius_handle_square/`.
- **Commits.**
  - `a4fde0b2cf89c4ca911d03a17b69f41e366328c4`: Git ACK.
  - `3ccd3eb52f5d961c7ba9203f425f5cbde7f5492b`: freeze. Byte-identical target `d65803f3…`; object `581ecdb3…` equals the spec's.
  - `4afc1d6c1d1f99a0c2d7c9c9e58eff5dd6c15d16`: proof. `HandleSquare-001` and `GateHandleSquare-001` ALL17 std3, bounded builder.
  - This handoff: the commit that adds this file.
- **Receipts.**

  | receipt | result | peak RSS |
  |---|---|---|
  | `OriginalCollaredHandleSquareTarget-001` | exit 0 | 4.42 GB |
  | `HandleSquare-001` | exit 0, zero warnings | 4.80 GB |
  | `GateHandleSquare-001` | exit 0, ALL17, 14 generated, std3 | 4.63 GB |

- **Proved** (std3 only). **`originalCollaredHandleSquareTarget_holds`.**
  - ONE verbatim replay of the accepted footprint producer (`3e4606bdd`), keeping the SAME `Fh`/`hF2`, `Hc`, `a₂`/`a₃`, `Q`, `Nb`.
  - `exists_cone_extension Fh hF2 κ₃` at ORIGINAL `κ₃`, with `Ehκ (m, w) = ((Fh (m, κ₃ w)).1, w)` on the whole attaching region.
  - The original attaching square at EVERY `(m, w)`, with `mE = (Fh (m, κ₃ w)).1`.
  - The `κ₃'` extension is not reused.
- **Raw consumer** `originalCollaredHandleSquare_consumer`. Through `sameActualBaseAdjunction` on the SAME `Hc 1`:
  - `B` with `H₂ ∘ B = Hc 1 ∘ H₂`;
  - the adjunction along `B ∘ L⁻¹ ∘ C₃.attaching`;
  - at every original `(m, w)`, `Ehκ⁻¹ (mE, w) = (m, w)` and `a₃ (m, w) = H₂ (B (L⁻¹ (cell (Θ₃⁻¹ (mE, κ₃ w)))))`.
- **Remaining inputs, still explicit.**
  - N5, the global zero-section singleton.
  - The original transverse meeting, regular band and strict tube margins of the telescope.
- **Not claimed.**
  - The five-dimensional thickening of `Nb`.
  - The lower and vertical/support squares.
  - Remote-cell protection.
  - Any relative adjunction or ambient extension.
  - Cancellation, the same-`W` product, the full theorem.
- **Read first.** `REPORT.md`, `source/HandleSquare.lean`, `build/GateHandleSquare-001.log`, `SUPPLIER_PINS.json`, `build/probes/PROBE_PROVENANCE.md`.
- **Probe provenance.** Three development runs, all preserved with original logs; none failed.
- **Discipline.**
  - No push.
  - No foreign file edited.
  - No model or session started.
