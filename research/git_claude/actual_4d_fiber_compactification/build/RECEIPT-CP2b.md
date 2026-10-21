# Receipt FC-CP2b — CL-ACTUAL-4D-FIBER-COMPACTIFICATION: the interior block-sum version of the open piece

- Root dispatch `eefee34ab`. This addendum is explicitly permitted ("If you state an interior block-sum version, it must
  be the ACTUAL inverse-image subspace of V through that fixed old homeomorphism with exact original block formulas").
  It builds on CP0–CP2 `54421ae9c` and CP3 `0e2e31535`.
- Fixed old input: the canonical `InfiniteCorrected.homeomorph T : BlockUnion T ≃ₜ Complement T`
  (`InfiniteCorrectedBlockQuotient`), with `Complement T = S.limitSetᶜ`. It is reused as compiled, and no new
  BlockUnion identification is made.
- Source: `BlockInterior.lean`, 121 lines, sha256 `21801440947d5179ee76bd1c51c4cd75f707de592be655b54a302d1e786c3b71`.
- Official Lean 4.35.0 (`compile-fc.sh`): exit 0, empty log (`build/compile-BlockInterior.txt`).
- **Strict ALL-owned gate** (`build/GateCP2b.lean.txt`, `build/gate-CP2b.txt`; exit 0). It throws on a nonstandard
  axiom set, an owned axiom, unsafe, partial or implementedBy. It passes with `COUNT 16` on the standard three axioms,
  with terminal types and axioms printed.
- Controls (`build/ControlCP2b.lean.txt`, `build/control-CP2b.txt`; exit 1). All three are failed shortcuts:
  1. The WHOLE block union is claimed homeomorphic to `Y`.
  2. The interior is claimed to be all of the block union.
  3. The open piece is claimed to equal the old complement `Lᶜ`.

## Proved

- `blockInterior T` is the actual inverse image of `V = (B ∪ L)ᶜ` through the fixed old homeomorphism
  (`blockInterior_eq_preimage`).
- **`blockInteriorHomeomorph T : blockInterior T ≃ₜ quotientOpenPiece T`** is the old homeomorphism followed by
  `openPieceHomeomorph`. Its laws:
  - `blockInteriorHomeomorph_apply`: the value is the 4D class of the old homeomorphism's value;
  - **`blockInteriorHomeomorph_block`** (by `rfl`): the exact original block formula. A block point
    `blockIn T d v p` off the boundary goes to the class of `nodeBlock T d v p`;
  - `blockIn_mem_blockInterior_iff`: such a block point is in the interior iff `nodeBlock T d v p ∉ B`.

## Not claimed

None of the following is claimed: a standard `ℝ⁴` or open-handle recognition, recognition of `K_Q`, a manifold
frontier, a complete design, six-stage control, Casson standardness, DET, a proper product, or Poincaré.
