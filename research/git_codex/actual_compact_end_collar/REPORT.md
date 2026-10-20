# Actual original compact whole-end collars

Status: AUTHOR_COMPILED, FROZEN after official Lean 4.35.0 mathematics and all-owned audit. This is author verification, not independent semantic acceptance. No Git/index/Engine operations, prior source edits or dependency rebuilds were performed.

## Exact terminals

Namespace `Poincare4D.ActualCompactEndCollar`.

```
exists_original_bottom_compact_collar [CompactSpace K]
  (R : OriginalRealization U) (h : K → P) (hc : Continuous h) :
  Nonempty (BottomCompactCollar R h)

exists_original_top_compact_collar [CompactSpace K]
  (R : OriginalRealization U) (h : K → U) (hc : Continuous h) :
  Nonempty (TopCompactCollar R h)
```

These retain the original four-dimensional manifold instances for `P`, literal physical top `U`, and literal original `W := CappedCylinder (U : Set P)`. `K` is arbitrary compact topological parameter space; it needs no manifold, norm, T2, nonempty or injectivity instance. No height band, collar width, desired lift, smooth-lift or crossing certificate is input.

Each output stores a positive `width ≤ 1/2` and a jointly continuous map of the ENTIRE `K × unitInterval` into the SAME original W. The exact native base is the prescribed `h z` (top: its underlying point of P); native time is `width*s` at bottom and `1−width*s` at top. At `s=0` the whole prescribed boundary map is fixed exactly. Every point of the entire closed collar lies in the corresponding original `R.data.bottom_neighborhood` / `top_neighborhood`.

The ORIGINAL function obeys `R.function (map (z,s)) = R.bottom_function (h z) + width*s` or `R.top_function (h z) + width*s`. Both signs are PLUS: original `top_form` uses `f₁+(1-nativeTime)`. Native time divided by width (top: first take `1-nativeTime`) recovers `s`. The map meets its physical boundary exactly when `s=0` and never meets the opposite end. `map_unique` proves that the native coordinate equations determine the entire actual map.

Both records supply `closed_embedding : IsClosedEmbedding h → IsClosedEmbedding map`. Thus when the actual selected whole four-dimensional neat tube supplies its already proved embedding, the resulting entire closed five-dimensional parameter cylinder is a genuine closed embedding. This conditional conclusion is explicit; a noninjective arbitrary input h is not falsely made embedded. These terminals preserve any given h, rather than selecting a new boundary tube or normal labels.

## Construction and direct reuse

`LiteralCompactEndCollar.lean` imports and reuses the PUBLIC literal `bottomHalf` / `topHalf` maps and `isClosedEmbedding_bottomHalf` / `isClosedEmbedding_topHalf` from `CappedHalfHandles.lean`. That reference already has generic complete inward half-handle embeddings. Its public existence theorems additionally require an actual height band; they are not silently applied without this premise. Its compact-uniform-time lemma is private. The new module supplies precisely the required compact-time argument without a band premise, plus actual continuity, zero, time-recovery and physical-end statements for the same public maps.

The actual R producer applies this argument to the original open end neighborhood and original entire boundary inclusion, chooses one scale for ALL compact base points, and consumes the original height forms. The stored real width is half that scale, at most 1/2. Existing public embedding theorems are used only after a genuine input h embedding supplies injectivity. No flow, whole regular band, local IFT, desired neighborhood thickness or product recognition is assumed.

The actual object search order selects `OriginalCountableMorseDecomposition.olean` from the original Codex scope and `CappedHalfHandles.olean` from its existing project evidence bank. The Codex and project-reference `CappedHalfHandles.lean` files were directly hash-compared and are identical (`ed16f28cb78a2f7950a69dbe8cb39d1efca627c04ea203d567c79f220314feb1`). Exact selected source/object hashes are recorded in `direct-source-bindings.json`; this is a bounded direct binding, not a fresh audit/rebuild of the inherited library.

## Exact verification

| Module | Successful receipt | Result |
| --- | --- | --- |
| `LiteralCompactEndCollar` | `build/LiteralCompactEndCollar-002.json` | compiler exit0, empty log |
| `ActualCompactEndCollar` | `build/ActualCompactEndCollar-002.json` | compiler exit0, empty log |
| `Audit` | `build/Audit-001.json` | exit0, ALL75/std3/safety |

The automatic audit enumerates ALL owned declarations: Literal13 + Actual62 =75, including structure-generated, private/internal declarations. This is not a count of independent mathematical theorems. Transitive axiom sets are contained in `{propext, Classical.choice, Quot.sound}`; owned axioms, unsafe/partial declarations and `implementedBy` are rejected. Both original terminal axiom sets print exactly those standard three. There is no `sorry` or new axiom.

The failed first mathematical receipts are retained: Literal001 had four local elaboration errors in product/subtype equality and pair rewriting; Actual001 only lacked classical decidability at the actual dependent top-form rewrite. Successful versions were compiled after those specific source repairs. Early builder calls mistakenly passed numeric labels as extra module arguments. The failed Literal001 compiler run stopped at its mathematical errors; on the second call, Literal002 compiled successfully and its source-bound receipt was saved before the wrapper attempted nonexistent `002.lean`. This wrapper failure is not represented as a successful wrapper invocation; the primary Literal002 receipt records the actual compiler's exit0. No unchanged successful module was rebuilt merely to remove this history.

All primary receipt source-before/source-after, environment, raw log and object hashes were checked against CURRENT files after success. Actual process UTC start/finish times remain in the raw receipts. `successful-receipts.json` records the bounded verification. No old dependency compilation was repeated.

## Remaining obligation

These are genuine topological whole compact collars with exact original native coordinates and original height readouts. They do NOT assert an ambient open `PartialDiffeomorph` collar or `ContMDiffOn` of a lift on canonical normed parameters. Arbitrary K has no smooth structure. Existing `CappedBoundary.cappedChartedSpace` / `isManifold_capped` give the SAME inherited native atlas; they do not themselves establish smoothness of the time rescaling map. A future actual normed-parameter consumer must construct that smooth extension using the inherited product/open-subset and interval charts, without adding a desired smooth-lift certificate as input.

Nor is the current literal vertical collar a height-compensated five-dimensional endpoint calibration. The next actual correction must retain the exact whole boundary map at normal zero and solve the required scalar height adjustment, e.g. the original-axis inverse calibration, in the same native atlas. No full relative (5,4) 1-handle trace/attaching faces, exchange, physical-end component injection, Whitney disk/framing, DET, cancellation, global product or original theorem is claimed. No `W ≃ P × I` is assumed or proved.

Commit only the isolated list in `host-files.txt`; local objects and `.gitignore` are excluded. Prior contract `actual_relative_handle_trace_contract/CONTRACT.md` remains unchanged and is separately owned by root's checkpoint.
