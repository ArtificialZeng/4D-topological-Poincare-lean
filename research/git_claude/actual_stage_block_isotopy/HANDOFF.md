# HANDOFF — CL-ACTUAL-STAGE-BLOCK-ISOTOPY

- Proof: `7dd3b6a1a376cd2af490c88d3394112fccbc365b`. Frozen Target/Raw (committed before the proof):
  `63757c5111b294a6fae68e3305cf58ea7a43cc00`.
- Commits: ACK `fca492e3271b99ed02517e7171fc4216aad13dd2`, report `c763ff65742843a4c208ae474e9c8285b94afe3f`.
- Author: Claude-Q. Status AUTHOR_VERIFIED. No push.

## Consume

- Modules: `StageBlockIsotopy` (proof, with `exact_consumer` and `expanded_consumer`) and `StageBlockIsotopyRaw`; the
  gate is `GateStageBlockIsotopy`.
- Objects: `research/git_claude/actual_stage_block_isotopy/objects/`.
- LEAN_PATH: prepend this objects directory to root's `3b361e753` `actual_native_annular_open_neighborhood` committed
  LEAN_PATH. The verbatim copy is `environment/environment.json`.
- Namespace: `Poincare4D.ActualStageBlockIsotopyProof`, with Target/Raw in `Poincare4D.ActualStageBlockIsotopyNext`.
  These modules need root's options `synthInstance.maxSize 4096` and `backward.isDefEq.respectTransparency false`.
- Root's `blockTopology` is a cached `inferInstance`, so it is the same instance on `FiniteKinkPlumbing.Space sign`.

**`stageBlockIsotopyTarget_holds`.** For every `T`, `N`, `d ≤ N` and `v`, with `B = FiniteKinkPlumbing.Space (T.sign d
v)`, given `G : ℝ → B ≃ₜ B` and `K : Set B` such that:
- `(t,p) ↦ G t p` and `(t,p) ↦ (G t).symm p` are continuous;
- `G 0 = refl` and `G t = G 1` for `t ≥ 1`;
- `G t p = p` for every `p ∈ FiniteKinkBoundary.boundarySet (T.sign d v)` (forward form only);
- `IsCompact K`, and `G t p = p ∧ (G t).symm p = p` for `p ∉ K`;

there exists `H : ℝ → Stage T N ≃ₜ Stage T N` with:
1. joint forward/inverse continuity, `H 0 = refl`, and `H t = H 1` for `t ≥ 1`;
2. `H t (stageBlock p) = stageBlock (G t p)` and `(H t).symm (stageBlock p) = stageBlock ((G t).symm p)`;
3. for every `e ≤ N` and `w` with `⟨e,w⟩ ≠ ⟨d,v⟩` (`InfiniteCorrected.Index T`), and all `t` and `q`: `H t` and
   `(H t).symm` fix `stageBlock T N e he w q`;
4. support:
   - `IsCompact (stageBlock '' K)`;
   - outside `stageBlock '' K`, `H t x = x ∧ (H t).symm x = x`;
   - `closure {x | H t x ≠ x}` and `closure {x | (H t).symm x ≠ x}` both lie in `stageBlock '' K`;
5. `H t` and `(H t).symm` fix every point of `retainedStageBoundary T N`.

Reusable pieces:
- `seam_mem_boundary`: a cross-block equality forces the selected-block point onto its physical `boundarySet`;
- `extFun` / `extHomeo` / `continuous_extFun`: the identity extension of ANY jointly continuous boundary-fixing
  family;
- `extFun_other`, `extFun_retained`, `block_or_other`.

**For root's `actual_stage_annular_clearing` (`0f4c5e0b7`, `d = N`).**
- Take `G` from `4ff274fa4` and its true compact `K ⊆ U`, and set `K_stage := stageBlock '' K`. Then
  `K_stage ⊆ e '' U`, it is compact, and it is the support.
- The other-block and retained-boundary clauses are literally root's shapes.
- Clause 2 transports full feet and `fullBand` statements: `H t (e y) = e (G t y)`.

## Receipts (current sources; every source and olean hash equals the live file; zero warnings; std3)

Environment sha256: `99fabef366f9ec1c4bf941478607178845e9a11512c246d47baced36bba777c4`.

| receipt | source sha256 | olean sha256 |
|---|---|---|
| `build/StageBlockIsotopyTarget-001.json` | `946285cd414d339d49cc6acbb41001d98ef95340ed67ffc5b09f7e8276169aae` | `ff242644cf4ee8307169f3e09b4ec86ded5f164e3fcba776be9bb00e757301c4` |
| `build/StageBlockIsotopyRaw-001.json` | `8c8b8d179300576033b16f087f27152e7bdf015e1f40ece89c7f6a9e35619077` | `8d20a5e735edc464124923ee2354b5275471610178c57679e68781c7a5a3f113` |
| `build/StageBlockIsotopy-001.json` | `8233478a47a04b6b5ae4da00e8bb6a0aebb7a2c0dab2ccb30a183d4b3575b233` | `adabd37fb1c3f432cc497d121647caab806bbe97ca03039a9a1eda3c9a9b72d9` |
| `build/GateStageBlockIsotopy-001.json` | `81a68c0f01955286308832306b34e371d5dfa3903d5be9e1219eff73cd47b5c5` | `f43f0c21e318dfc33d1b26516f4ff410c664c481a93bc227910a17a94d27d882` |

**Gate-001:**
- ALL26 (private 0, generated 7);
- closure 81,240;
- std3, safety and `@exactRaw`;
- 16 direct USES;
- collaring names only via canonical `nodeBlock`.

**Direct pins:** my `4f238add9` `StageOffSeam`; root `56725d018` `StageRetainedBoundaryTarget`; root `d6dc3bf60`
`StageRetainedBoundaryLocal/Core`; root `237efa535` `CorrectedFiniteStagesTarget/Consumers`. Each olean matches its
receipt, and each receipt's source matches both the commit blob and the live file. This was re-run at handoff time.

## Remaining (not claimed)

- the existence of `G`: the explicit intermediate input, which root discharges with `4ff274fa4`;
- changed `C_j` and actual Casson moves;
- prescribed framing;
- 4.3, DET.

The original theorem is OPEN.
