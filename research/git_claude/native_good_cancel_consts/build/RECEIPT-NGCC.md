# RECEIPT — CL-NATIVE-GOOD-CANCEL-CONSTS-FINAL (dispatch `00c20e36f`, FINAL_READY.md; frozen target `77cad6085`)

- **Mathematical author.** Claude, the same single desktop writer. ACK `218074c79` (phase-1 ACK `c35f3721c`).
- **Status.** Human expert NOT_REVIEWED. Independent semantic review PENDING. This is a genuine milestone for review.
- **Original theorem.** NOT_COMPLETE.

## Suppliers called (not reproved)

| supplier | identity | used for |
|---|---|---|
| DS192 `NativeSheetNeighborhoodTargets.nativeSheetNeighborhoodTarget_proof` | DS-192 objects (inherited environment) | `r₁` and the full `hHσ` family |
| DS195 `NativeSheetDefectSignTargets.nativeSheetDefectSignTarget_proof` | `4b4d75c81a2c85f4596d8c03d4e7c4c7d426978e`; olean `6964a652…`; source `d33f5069…`; target `b09fc649…` | `rL` and the raw `hLσ` sign family |
| my `OtherArmSupportEscape.nativeOtherArmSupportEscapeTarget_holds` | `ad95199395aca76214ecc8d6b1992b71705304d0` | the carrier ceiling `rC`, and `(ρ₁, T₂, harm₁)` for K₁ |
| my `GoodWidthNumeric.nativeGoodWidthNumericTarget_holds` (DS194 `21b50022` inside) | `6f69c38cb837f43814b0796845f678ba824c83da` | width constants K₁ |
| my `CancelZetaLowerBound.nativeCancelZetaLowerBoundTarget_proof` | `e54dcbfbcb45f5c85b87882f12f29ba064cb2781` | `mζ` for `⟨C, K₁⟩` |
| my `GoodWidthNumeric.exists_final_shrink` (Codex `FullConstsDeltaShrink.shrink`, `3e104100`, inside) | `6f69c38cb` | final K: same δ′/τ, `hζmin`, `hδq`, `harm`, `hδarm` |

- **Not redone.** The DS195 sign geometry, DS192, DS194, the normalized cone, hdB and any earlier lane.
- **Frozen exact target.** `NativeGoodCancelConstsTarget`, imported from Codex
  `native_good_cancel_consts/objects`.
  - Source sha256 `87b1897eb3e5566cdae3e79b8be214671a4b22bb2142f804b883d64dcc8dd5e9` equals the bytes at `77cad6085`
    and `target/NativeGoodCancelConstsTarget.lean.txt`.
  - Olean `2a9c7a46…` equals PROVENANCE.
  - Not recompiled, copied or edited.

## Runtime

- Official Lean 4.35.0. Root `environment/build.py` (`7fdfd9d03e0a5347…`) is unchanged.
- `environment/environment.json` (now `ce830965f9fe8cc5…`) appends ONLY DS195's published object directory, before this
  scope's objects. The provenance is recorded in its `additional_existing_environment_final` key.
- Of 13254 DS195-resolvable modules, 13253 resolve to the same files in this environment. The only exception is the
  unimported `Audit.olean`.
- No dependency rebuild. Self-watchdog: main 13 s, gate 23 s, peak RSS < 4.2 GB.

## Source and every attempt (all kept under `build/`)

| build | exit | what happened |
|---|---|---|
| `NativeGoodCancelConsts-001` | 1 | structure-instance fields misaligned by one column (parse error) |
| `NativeGoodCancelConsts-002` | 0 | FINAL; the log holds only `#print axioms` (std3). Source sha256 `d052c0974f4458c555ad2b6cc5501fd129b87797b07ffb84b5d5cea1bbfca7ec` |
| `GateNGCC-001` | 0 | gate, first run; source sha256 `e9a6bbe0698f5727af24cadc8f428165490e8aa4882503b8d413533745054f5b` |

The oleans are not committed: `NativeGoodCancelConsts.olean` `99ad8ed13be75615…`, `GateNGCC.olean` `bb9b8bcc0441da18…`.

## Gate (`build/GateNGCC-001.log`)

- All-owned and module-indexed, including private and generated declarations. It throws on a non-std3 axiom, an owned
  axiom, and an `unsafe`, `partial` or `implementedBy` declaration.
- Result: `MODULE NativeGoodCancelConsts 2`, `MODULE NativeGoodWidthNumeric 27`, `MODULE NativeGoodCancelConstsTarget 37`,
  `COUNT 66`, `STD3 #[propext, Classical.choice, Quot.sound]`.
- `#print axioms nativeGoodCancelConstsTarget_holds` gives std3 only.
- `#print nativeGoodCancelConstsTarget` shows the full original type, with explicit `[_instT2 : T2Space P]`, the good
  pair and `∃ K, Nonempty (NativeGood C K hg hε hchart hlt)`.
- An independent exact `example` re-proves the ORIGINAL target.
- The source contains no `sorry`, `admit` or `axiom`.

## What is proved

**Terminal.** `Poincare4D.NativeRelativeCriticalSwap.GoodCancelConsts.nativeGoodCancelConstsTarget_holds [T2Space P]`
proves EXACTLY the unchanged frozen `nativeGoodCancelConstsTarget`. For the literal raw `D/F/g/W`, `hg`, `hε`, the good
pair, the chart/gap bounds and the SAME supplied canonical `C`, it gives `∃ K : NativeFullCancelConsts C.data C.σ ε` with
`Nonempty (NativeGood C K hg hε hchart hlt)`.

**Route.**
1. **Radii.** DS192 gives `r₁`, DS195 gives `rL`, the whole-carrier escape gives `rC`.
2. **δ''.** `δ'' = min (min r₁ rL) (√ε/2)`, so `δ''² < ε`.
3. **Width.** The numeric phase gives K₁ with `K₁.δ' < δ''`, `K₁.δ' ≤ rC`, the 8-bound, the ε/16-bound and the G6
   bound.
4. **Families for K₁.** `mζ` for `⟨C, K₁⟩`, and the escape family `(ρ₁, T₂, harm₁)` for K₁ (since `K₁.δ' ≤ rC`).
5. **Shrink.** `exists_final_shrink` gives K with the same δ′/τ and `hζmin`, `hδq`, `harm`, `hδarm`.
6. **Assembly.** All fourteen fields, each from an actual producer:

| field | source |
|---|---|
| `δ''` | step 2 |
| `hδ'δ''` | step 3, with `K.δ' = K₁.δ'` |
| `hδ''ε` | step 2 |
| `hHσ` | DS192, restricted to `‖v‖ < δ'' ≤ r₁` |
| `hLσ` | DS195, restricted to `‖v‖ < δ'' ≤ rL` |
| `hδ'8` | step 3 |
| `hζmin` (unrestricted) | step 5 |
| `hδq` | step 5 |
| `ρ₁`, `T₂`, `hρ₁`, `hT₂` | step 4 (the escape family) |
| `harm` (whole carrier) | step 5 |
| `hδarm` | step 5 |

No sign, capture, compactness, ζmin, escape or Good certificate is a premise.

## Not claimed

All-points new-field escape, the modified Morse height, 0/1 or 2/3 cancellation, DET, the proper product, Freedman or the
original theorem.
