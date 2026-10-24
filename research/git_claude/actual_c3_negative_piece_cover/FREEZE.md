# Freeze: CL-RESUME-C3-NEGATIVE-PIECE-COVER (Target001)

- **Build.** `source/C3NegPieceCoverTarget.lean` is built as `build/C3NegPieceCoverTarget-001.json`:
  - exit 0, zero warnings, std3, peak 4.05 GB;
  - source `f63f9de9e684…`, olean `009c1c55ec35…`, environment `b5348beab271…`;
  - byte-identical to probe run `001`.
- It is committed BEFORE any proof.
- **Environment.** My objects directory, then the committed `actual_c3_terminal_negative_boundary` LEAN_PATH verbatim, i.e. its objects followed by root's COMMITTED `actual_c3_rounding_native` LEAN_PATH (856 entries). The three new module names `C3NegPieceCover*` were checked unused on the path.
- **Data.**
  - `negLeft x = ((1 - x.1)/8 • e^{i(3π/2 + x.2 - 1/8)}, same)` and `negRight x = ((1 - x.1)/8 • e^{i3π/2}, ((1 - x.1)/8 + (1 + x.1)(x.2 - 1/8)) • e^{i3π/2})`, the contract's literal branches;
  - `pieceRect = {z | re z ∈ Icc (1/16) (1/4) ∧ im z ∈ Icc (31/256) (33/256)}`, the contract's `K`;
  - `originalWindow T w`, the literal set of `truncC3Map (Sum.inr ⟨(⟨t, h0⟩, radialSource (kinkCount 2 w) true r), h1⟩)` over the window (`t` up to `t₁ = 1/4`).
- **Target `negativePieceCoverTarget`.**
  1. `negativePhysical x = negLeft x` for `x.2 ≤ 1/8`, and `= negRight x` for `1/8 ≤ x.2`.
  2. `IsCompact pieceRect`.
  3. For all `T`, `w`, `hk` (sign `true`), under the ORIGINAL `lChartedSpace`, there are `eLeft eRight : ℂ → ieSet T (parent w)` with:
     - both `ContMDiff IPlane JFour ∞` (global);
     - on `pieceRect`, `eLeft z = lChartDiffeo … (readoutIndex T w hk) (negLeft (re z, im z) + readoutShift T w)`, and the same for `eRight` with `negRight`;
     - for ALL proofs `h0 h1` and `t ∈ Icc (1/16) (1/4)`, `r ∈ Icc (31/256) (33/256)`: the ORIGINAL value is `eLeft (t + r i)` if `r ≤ 1/8`, and `eRight (t + r i)` if `1/8 ≤ r`;
     - `originalWindow T w ⊆ eLeft '' pieceRect ∪ eRight '' pieceRect`.
- **Constant check.** The contract's buffer `t ∈ (3/64, 17/64)`, `|r - 1/8| < 1/192` is correct; it holds by a JOINT bound (`ACK.md`), and the statement does not depend on it. No contract input was strengthened.
