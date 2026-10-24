# REPORT — CL-ACTUAL-STAGE-BLOCK-ISOTOPY

- Contract: integration `68e9f1216`.
- Author: Claude-Q (`agent/claude-q`), exclusive scope `research/git_claude/actual_stage_block_isotopy/`.
- Commits: ACK `fca492e32`, freeze `63757c511` (committed BEFORE the proof), proof `7dd3b6a1a`.
- Status: AUTHOR_VERIFIED.

## Theorems (`source/StageBlockIsotopy.lean`)

| theorem | line | statement |
|---|---|---|
| `stageBlockIsotopyTarget_holds : stageBlockIsotopyTarget` | `:213` | the whole frozen target, for EVERY `T`, `N`, `d ≤ N` and `v` |
| `exact_consumer` | `:258` | the frozen raw consumer |
| `expanded_consumer` | `:263` | `exactRaw` at an arbitrary given `G`/`K`, destructured at its full arity (12) |
| `seam_mem_boundary` | `:45` | if `stageBlock d v p = stageBlock e w q` with `⟨e,w⟩ ≠ ⟨d,v⟩`, then `p ∈ FiniteKinkBoundary.boundarySet (T.sign d v)` |
| `extFun_block` / `extFun_not_mem` | `:82` / `:88` | `extFun f (stageBlock p) = stageBlock (f p)`; the identity off the block's range |
| `extFun_other` | `:100` | every OTHER original block fixed pointwise, given only that `f` fixes the physical `boundarySet` |
| `extFun_retained` | `:119` | the whole `retainedStageBoundary T N` fixed |
| `continuous_extFun` | `:167` | joint continuity of `(t,x) ↦ extFun (Φ t) x` for any jointly continuous boundary-fixing `Φ` |
| `extHomeo` | `:192` | the extended homeomorphism, whose inverse is the extension of `g.symm` |

**Inputs**, exactly as in the contract:
- `G : ℝ → B ≃ₜ B` with joint forward/inverse continuity, `G 0 = refl` and stationary for `t ≥ 1`;
- `G t p = p` on the ENTIRE `boundarySet`. Only the forward form is required; the inverse form is derived
  (`symm_fix`);
- a compact `K` outside which `G t` and `(G t).symm` are the identity.

No Stage extension, seam compatibility, quotient lift or Stage-isotopy field is an input.

## Proof

1. **Seam compatibility, derived from the original seams** (`seam_mem_boundary`). Cases on the levels `d` and `e`,
   using my `StageOffSeam` (`4f238add9`):
   - `e = d`: `same_level` forces `w = v`, which contradicts `⟨e,w⟩ ≠ ⟨d,v⟩`;
   - `|d - e| ≥ 2`: `far_levels` makes it impossible;
   - `e = d+1`: `adjacent_level` makes `(d,v)` the parent. The original `adjacent_block_equal_iff` gives
     `p = explicitAttachMap … a`, which is in `boundarySet` (`explicitAttachMap_mem_boundary`);
   - `d = e+1`: `(d,v)` is the child, `p = correctedMark a`, and root's `corrected_mem_boundary` applies.
2. **Extension** (`extFun`). `stageBlock p ↦ stageBlock (f p)` on `range stageBlock` (the preimage is read back by
   `Classical.choose` and root's `injective_stageBlock`), and the identity elsewhere.
3. **Joint continuity** (`continuous_extFun`). `ℝ × Stage` is covered by two closed sets:
   - `ℝ × range stageBlock`, closed by root `isClosedEmbedding_stageBlock`;
   - `ℝ × otherBlocks`, closed by `isClosed_otherBlocks`; the cover follows from `exists_block`.

   On the first set, the map restricted to the subtype is `stageBlock ∘ Φ ∘ (t, pre)`. The preimage map `pre` is
   continuous because `stageBlock ∘ pre = snd ∘ val` and `stageBlock` is an embedding. On the second set the map is
   `snd`, by `extFun_other`: the seam lemma plus boundary fixing. Pasting uses Mathlib
   `ContinuousOn.union_of_isClosed`.
4. **Assembly.** `H t := extHomeo (G t)`.
   - Clause 1: continuity is `continuous_extFun` with `Φ = G` and with `Φ = G⁻¹`. `H 0 = refl` and stationarity
     follow pointwise.
   - Clause 2 is `extFun_block`.
   - Clause 3 is `extFun_other` for `G t` and `(G t).symm`.
   - Clause 4: `IsCompact (stageBlock '' K)` is `hK.image`. Outside it a block point has `p ∉ K`, and a non-block point
     is untouched. The closures follow from `closure_minimal`, since a compact set in T2 `Stage` is closed.
   - Clause 5: write `x = stageBlock e w q`. If `⟨e,w⟩ = ⟨d,v⟩`, root `stageBlock_mem_iff` gives
     `q ∈ keptBlock ⊆ boundarySet`. Otherwise clause 3 applies.

## Consumer and scope

For root's `actual_stage_annular_clearing` (freeze `0f4c5e0b7`), at `d = N`:
- feed root's block isotopy from `4ff274fa4` as `G`, with its true compact `K ⊆ U`;
- take the Stage support `stageBlock '' K`. It is compact, it lies in `e '' U`, and outside it `H` and its inverse are
  the identity. Each moved-set closure lies in it;
- the other-block and retained-boundary clauses are already in root's shapes.

The full-feet disjointness and the `fullBand` clauses remain root's assembly. They transport through clause 2:
`H t (e y) = e (G t y)`.

Not claimed:
- that root's `G` exists: this is the explicit intermediate input;
- changed `C_j` and actual Casson moves (Freedman 1982 p389 asks for them; only the transport of a given local change
  is proved here);
- prescribed framing, 4.3, DET.

The original theorem is OPEN.

## Evidence

**Official 4.35 builds.** LEAN_PATH: root `3b361e753` `actual_native_annular_open_neighborhood`, committed path
VERBATIM (sha256 `22bc9e85…`), own objects prepended; environment sha256 `99fabef3…`. All exit 0, zero warnings, std3:

| build | source sha256 | olean sha256 |
|---|---|---|
| Target-001 | `946285cd…` | `ff242644…` |
| Raw-001 | `8c8b8d17…` | `8d20a5e7…` |
| Proof-001 | `8233478a…` | `adabd37f…` |
| Gate-001 | `81a68c0f…` | `f43f0c21…` |

Each receipt's source and olean hash equals the live file.

**Gate-001:**
- ALL26 owned declarations (private 0, generated 7), every one std3;
- no owned axiom, unsafe, partial or implementedBy declaration;
- closure 81,240;
- `@exactRaw`;
- target collaring 0; upstream collaring 168, all via canonical `nodeBlock`, with 0 owned direct references;
- 16 direct USES: `StageOffSeam` (eight names), `adjacent_block_equal_iff`, `explicitAttachMap_mem_boundary`,
  `corrected_mem_boundary`, `stageBlock_mem_iff`, `isClosedEmbedding_stageBlock`, `injective_stageBlock`, `stageBlock`,
  `ContinuousOn.union_of_isClosed`.

**Direct pins only** (`SUPPLIER_PINS.json`):

| commit | modules |
|---|---|
| my `4f238add9` | `StageOffSeam` |
| root `56725d018` | `StageRetainedBoundaryTarget` |
| root `d6dc3bf60` | `StageRetainedBoundaryLocal`, `StageRetainedBoundaryCore` |
| root `237efa535` | `CorrectedFiniteStagesTarget`, `CorrectedFiniteConsumers` |

Each olean matches its receipt, and each receipt's source matches both the commit blob and the live file. The
canonical `InfiniteCorrected`/`CoreFramedTubeBridge` lemmas and Mathlib are used directly from stable435 and are not
re-hashed.

**Probes.** `PROBE_PROVENANCE.md`, runs 001–017. Runs 002/003/007 were time kills and run 014 was exit 1; all are
retained.
