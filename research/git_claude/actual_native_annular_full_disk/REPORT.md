# REPORT — CL-ACTUAL-NATIVE-ANNULAR-FULL-DISK

- Contract: integration `579dd741d`.
- Author: Claude-Q (`agent/claude-q`), exclusive scope `research/git_claude/actual_native_annular_full_disk/`.
- Commits: ACK `b7e9161fa`, freeze `3008a3eb5` (committed BEFORE the proof), proof `0c2c12779`.
- Status: AUTHOR_VERIFIED.

## Object (frozen in the Target, the contract's literal map)

`ActualNativeAnnularFullDiskNext.fullBand sign k r s :
(loopCircle × I) × closedBall (0:Plane) (ExplicitFiniteGeneratorTubes.radius sign k) → FiniteKinkPlumbing.Space sign`,
with
`fullBand p = FiniteKinkRetraction.homotopyFun sign (symm (Icc.convexComb r s p.1.2), ExplicitFiniteGeneratorTubes.tube sign k (p.1.1, p.2))`.

It uses the original selected radius and the canonical tube with unchanged real/imaginary normal coordinates. No
existing exact map was found: root's bounded search found none, and I reuse only my `ec0811eef` clock lemmas and the
`positiveRay` identification.

## Theorems (`source/NativeAnnularFullDisk.lean`)

| theorem | line | statement |
|---|---|---|
| `nativeAnnularFullDiskTarget_holds : nativeAnnularFullDiskTarget` | `:99` | the whole target |
| `exact_consumer` | `:106` | the frozen raw consumer |
| `fullBand_continuous` | `:37` | continuity |
| `fullBand_closedEmbedding (hr : 0 < r) (hrs : r < s)` | `:60` | `IsClosedEmbedding (fullBand sign k r s)` |
| `fullBand_injective` | `:45` | injectivity |
| `fullBand_zero q w (hw : (w : Plane) = 0)` | `:67` | `fullBand (q,w) = nativeBand sign k r s q` at EVERY circle and clock point |
| `fullBand_ends z w` | `:74` | `fullBand ((z,0),w) = homotopyFun (symm r, tube (z,w))` and `fullBand ((z,1),w) = homotopyFun (symm s, tube (z,w))` for EVERY `w` in the closed disk, edge included |
| `fullBand_disjoint (hk : k ≠ k') …` | `:86` | the ENTIRE ranges are disjoint, for any positive clock windows |
| `fullBand_eq_positiveRay` | `:29` | `fullBand p = positiveRay sign (⟨tube (p.1.1,p.2), originalTube_mem_positive …⟩, ⟨convexComb r s p.1.2,_,_⟩)`, by `rfl` |

The only premises are `0 < r` and `r < s`. There is no injection, tubular-neighbourhood or recognition input, and
height 0 is excluded.

## Proof

This is my `ec0811eef` argument with the original terminal circle replaced by the ENTIRE original tube.
1. `fullBand` is literally root's block `positiveRay` at the positive clock (`rfl`). The tube point is positive by
   root's `originalTube_mem_positive`.
2. Injectivity: `positiveRay_injective` gives equal tube points and equal clocks. Canonical `isClosedEmbedding_tube`
   and `Prod.mk.inj` give the circle and disk components, and my `clock_injective` gives the clock.
3. Closed embedding: continuity, the compact `(loopCircle × I) × closedBall` (the `CompactSpace` of the closed ball via
   `isCompact_iff_compactSpace`) and the T2 original quotient.
4. Zero section: `w = center sign k = ⟨0,_⟩`, and `coreCircle = tube (·, center)`, by `rfl`. The clock ends follow
   from `convexComb_zero/one`.
5. Disjointness: `positiveRay_injective`, then canonical `disjoint_tubes`.

## Not claimed

- That the image is OPEN, or a locally flat open normal neighbourhood. Only a closed product embedding is proved.
- Any Kirby/Whitney zero framing. The product coordinates are the freely chosen canonical ones.
- Height 0.
- Changed `C_j` arcs, Casson moves, 4.3, DET.

The original theorem is OPEN.

## Evidence

- **Official 4.35 builds** (root `1800e0943` `actual_relative_native_annular_avoidance` LEAN_PATH verbatim, own objects
  prepended). All exit 0, zero warnings:

  | build | source sha256 | olean sha256 |
  |---|---|---|
  | Target-001 | `743b2cc4…` | `694ffdf7…` |
  | Raw-001 | `ef37607a…` | `6caa6acc…` |
  | Proof-001 | `3cb7b0b7…` | `5548cd05…` |
  | Gate-001 | `21575442…` | `f4efd353…` |

  Each receipt's source and olean hash equals the live file.
- **Gate-001**, derived from my `ec0811eef` gate:
  - ALL13 owned declarations (private 0, generated 0), every one std3;
  - no owned axiom, unsafe, partial or implementedBy declaration;
  - closure 42,735, no unsafe constant;
  - `@exactRaw`;
  - 10 direct USES.
- **Direct pins only.** Root `b8153fb6f`, `dbd9f7237` and `9c0060d97`, and my `ec0811eef`. Each olean matches its
  receipt, and each receipt's source matches both the commit blob and the live file.
- **Probes.** `PROBE_PROVENANCE.md`; runs 001–006. Runs 002–004 failed with distinct elaboration fixes and are retained.

**Consumer.** Root's next step (normal-radius shrinking, entire-foot fixing, thickened-annulus avoidance) can use this
`fullBand` closed embedding and its compactness.
