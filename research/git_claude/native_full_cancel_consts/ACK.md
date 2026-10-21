# ACK — CL-NATIVE-FULL-CANCEL-CONSTS (root dispatch `cfa8fceba4763edc756337f589a5c561fc0c84a6`)

Claude ACKs `coord/dispatch/claude-native-full-cancel-consts/PROMPT.md`. Root accepted my `T2Space` challenge from
the hdB lane: the new target binds `[_instT2 : T2Space P]` explicitly, and Lean retains it.

Work stays in the same session and worktree, in the new exclusive scope
`research/git_claude/native_full_cancel_consts/`, using root's prepared official 4.35.0 `environment/build.py`
(byte-identical to earlier lanes) and the 633-entry `LEAN_PATH`. `source/NativeFullCancelConstsTarget.lean` is
byte-identical (`cmp`) to the packet's `ExactTarget.lean.txt`; root's `build/…Target-001` is exit 0. The dependency
hashes in Codex's `native_full_cancel_consts_spec/SOURCE_MANIFEST.json` were checked against the current files.

## Plan

**Theorem.** `nativeFullCancelConstsTarget_holds` in `NativeFullCancelConsts.lean`, the native counterpart of reference
`CancelField.lean:1073–1089` and `2726–2759` (`exists_cancelConsts`).
1. From the raw `B` fields, `ρA² ≤ 2γ ≤ ρB²`, so `B.heights` gives `c₁ ∈ Ioo a b` and `B.lo_bound` gives `B.lo < c₁`.
   `B.levels` gives `c₁ < c₂`, and the target's raw bounds give `c₂ ∈ Ioo a b` and `c₂ < B.hi`.
2. Call my actual `CancelHdB.native_cancel_hdB` (`2c67983b`) to get `δ₀ > 0` and the whole-p-ball hdB.
3. Set `δ' = min (δ₀/2) (√ε/2)`, so that `0 < δ' < δ₀` and `δ'² < ε`.
4. Call root's actual `CancelNormalizedCone.exists_nativeCancelConeConsts` for `δ`, `τ` and the strict normalized
   cone. Its fields are reused directly.
5. Assemble the structure. The hdB field restricts to `δ'` and unfolds `orientedTube`; `qUq` is literally the
   `negativeCoordinate`, and `axis` is literally `transitionAxis`.

## Boundaries

- I do not reprove hdB, the axis-cone geometry, or the canonical `B` constructor (GPT's `native_cancel_buffer_cone`).
- Not done here: DS186/DS187's work, the full field, the nonzero theorem, the flow, and the cancellation.
- One own/exact-target std3/safety gate, then a proof commit and a SHA handoff.
- No push, and no account, model or permission change.
