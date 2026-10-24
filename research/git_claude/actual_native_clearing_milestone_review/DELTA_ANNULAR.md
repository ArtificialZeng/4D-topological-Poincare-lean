# DELTA — relative annular avoidance `1800e0943` + entire normal feet `4ff274fa4`

- Contract: integration `a4d8e0e5f`, `CL-ACTUAL-POSITIVE-RAY-OPEN/TASK.md`, first part (a bounded milestone check).
- Appended to `a958644c8` / `eb83419f8`; the prior findings are retained.

**Disclosure.** These root results consume:
- my `ec0811eef` (`nativeBand` embedding/disjointness), via `RelativeNativeAnnularMain`;
- my `0c2c12779` (`fullBand`), via `RelativeAnnularFullFeetMain`;
- my earlier chain, via multiband.

Independence covers root's ASSEMBLY only.

## Verdict

| root commit | scope | verdict |
|---|---|---|
| `1800e0943` / `a8f322671` | `actual_relative_native_annular_avoidance` | PASS_WITH_SCOPE |
| `4ff274fa4` / `fc75b90e9` | `actual_relative_annular_full_feet` | PASS_WITH_SCOPE |

No defect was found.

## Checklist (source lines at the proof commits)

| question | evidence | verdict |
|---|---|---|
| Inverse-isotopy direction; exact original `A`; `G` need NOT fix `A` | `RelativeNativeAnnularCore:42-46`: root's multiband `H` is computed for `U \ E` (`E` = both end circles), then `G t := (H t).symm`. `:79-86`: if `x ∈ A` and `x = G 1 (band)`, then `band = H 1 x ∈ H 1 '' A`, which contradicts multiband `hclear`. So `G 1(bands) ∩ A = ∅` against the ORIGINAL `A`. No clause says `G` fixes `A` (`Target:20-22` docstring). | PASS |
| Both ENTIRE end circles fixed at all times | `Core:47-50`: `K ⊆ U \ E`, so `K ∩ E = ∅`, and `G` fixes everything outside `K` (`hfix.2`). | PASS |
| Embedding and port disjointness of moved bands | `Core:68-78`: `G t ∘ nativeBand` is a closed embedding, and ports are disjoint, from my `ec0811eef` (`Main` supplies both `.1` and `.2`). | PASS |
| The SAME `G`/`K` for full feet; no new `G` | `FullFeetCore:26-28`: obtained from `relativeNativeAnnularTarget_holds`, and every output uses this `G`/`K` (`:84-101`). | PASS |
| `A` compact and the zero-section separations are DERIVED | `:24-25`: `A` is compact by `curveImage_compact`. `:37-46`: the zero-section end feet avoid `K`, via my `fullBand_zero` (`hfull.2.1`) and `K ∩ ends = ∅`. `:57-60`: `G 1(zero section) ∩ A = ∅`, via `fullBand_zero` and `hclear`. | PASS |
| Minimum positive radii; full closed disks | `CompactNormalRadius:10-34` is proved, via `generalized_tube_lemma` on `univ × {0}` and `δ = min (R/2) (ε/2) ∈ (0,R)`. It is applied three times (`:47-60`: foot at clock 0, foot at clock 1, `G 1(fullBand)` vs `A`). `δ = min a (min b d)` (`:61`), with closed `‖w‖ ≤ δ` disks, edges included (`Target:20-26`). | PASS |
| All-time full-foot fixing | `:69-87`: `normalFeet ∩ K = ∅`, so `G t` and `(G t)⁻¹` fix the feet for EVERY `t`. | PASS |
| Thickened annuli clear | `:98-101`: `G 1 '' normalBands ∩ A = ∅` from `hδclear`. | PASS |
| No hidden tube or clearance input | The premises (`Target:31-42`) are the arc data, open `U`, `A ∩ B ⊆ U`, and the EXPLICIT end separation `Disjoint A nativeEnds`. The latter is a stated premise inherited from `1800e0943`, not hidden. `δ` is an OUTPUT. | PASS (scope note) |
| Receipts | All 11 final receipts re-hashed: 5 + 6 sources equal the proof blob and the live file, oleans match, exit 0, 0 warnings, 0 `sorry`. Frozen Target/Raw are unchanged (`2c079bbc9`, `c0dc5050f`). ALL7 / ALL8 std3, safety and exactRaw. My `NativeBandEmbedding` and `NativeAnnularFullDisk` oleans in root's path equal my receipts. | PASS |

## Scope notes

- The end-circle separation `Disjoint A nativeEnds` is a genuine PREMISE. In Freedman p389 it corresponds to arcs
  meeting the annuli only away from their boundary circles. The consumer must supply it.
- The image is the closed thickening. Openness is NOT claimed; that is the `CL-ACTUAL-POSITIVE-RAY-OPEN` leaf.
- Not claimed: changed `C_j` arcs, Casson moves, 4.3, DET. The original theorem is OPEN.
