# CL-ACTUAL-OPEN-COLLARED-FOOTPRINT — report

- **Lane.** Claude-Q author.
  - Contract: integration `39a016bfcf978a47e12e82add8935259b025a0d4` (`coord/lead/tasks/CL-ACTUAL-OPEN-COLLARED-FOOTPRINT/TASK.md`).
  - Frozen spec: codex-desk `c845ae260780fb6ca3f5ba2031105e536dedc4e3` (`research/git_codex/actual_relative_face_footprint_next_spec`), read only.
  - Worktree `claude-q`, branch `agent/claude-q`, new exclusive scope `research/git_claude/actual_open_collared_footprint/`.
  - Every earlier scope was only imported. All 25 earlier freeze files re-check OK. Four of them list repository-root-relative paths and are checked from the worktree root.
- **Result: the frozen target is PROVED**, std3 only. `Poincare4D.ActualReferenceRelativeAdjunction.originalReferenceCollaredFootprintTarget`, by `Poincare4D.ActualOpenCollaredFootprint.originalReferenceCollaredFootprintTarget_holds`.
- **Commits and gate.**
  - Git ACK: `5a9da15c23f71f447e86982b514d7862c69adf28`.
  - Freeze: `1517cadd2ec6808b6781d3581e20fcc0aeaadb13`.
  - Proof: `3e4606bdd0621cf74ad09f1a825b23295e2f556b`.
  - **GateCollaredFootprint-001 passes: ALL1114, std3, zero warnings.**

## The decisive point: what the old closed data do and do not give

- **The accepted chain does not reach past the closed box.** It runs the generic annular producer with the OLD closed radii `κ₂ = √(3b/4)` and `κ₃ = handleRadius·s`, the radii of the `Θ₂`/`Θ₃` faces. This is the run behind FaceUnion `3728f4860` and ReferenceCaps `96d2cc560`.
  - Its comparison `annularLaws` is asserted only for `‖z‖ ≤ κ₃`, `‖N‖ ≤ κ₂`. So is the handle law of `Fh`.
  - At the double rim `‖N‖ = κ₂`, `‖z‖ = κ₃`, nothing in those outputs determines how the two open tubes meet just outside the box.
  - So the closed incidence used by FaceUnion does NOT by itself give an open collar. This is the deficiency CP2 had to resolve.
- **The ORIGINAL data do provide it; no premise is added.**
  - The proved generic annular producer is generic in any old radii `κ₂ < r₂`, `κ₃ < r₃`, the strict margins of the actual open normal products. Both margins are retained facts of the telescope (`kappa_two_lt_handleRadius`, `κ₃ < 9/8·handleRadius`).
  - `kappa_package` makes ONE call at `κ' = (κ + r)/2`, on the SAME tubes `T₂`/`Ts`, the SAME meeting and the SAME explicit N5. This gives the EXACT product comparison on the strictly larger closed box, hence on an open margin across the corner.
- **Every later meeting witness comes from that ONE package.**
  - The handle reparametrization `Fh`: `actualCorrectionHandleReparamTarget_holds` at `κ'`.
  - The measured sign, `ell`, `Kb`, `Eb`: `signedBeltDiskTarget_holds` at `e₃ κ₃/κ₃'`.
  - The caps `Kc₂/Kc₃/Ec₂/Ec₃`: `originalChartReferenceCapsTarget_holds` at `ell` and `e₂ κ₂/κ₂'`.
  - The isotopy `Hc`: the SAME-`B₃` collar extension of THIS package's `A`.
- **What is SAME, and what is new.**
  - `C₂/C₃/H₂/L/Θ₂/Θ₃/Os/Ts` and the `B₃` collar are the SAME: one verbatim replay of the accepted telescope.
  - The meeting witnesses `Fh`, `Hc`, `Kb`, the caps and the target radii `e₂ κ₂/κ₂'`, `e₃ κ₃/κ₃'` are those of the enlarged package. They are NOT the objects produced by the `3728f4860` run.
  - FaceUnion's producer theorem is NOT called. Its constructors are reused unchanged on these witnesses: `outFace`, `inFace`, `exists_union_homeomorph`, `refOut`, `refIn`, `seamOut`, `seamIn`, `seam_iff`, `ref_cross`, `referenceMarkedFaces_eq`.
  - No second existential supplier is called and no two witnesses are identified. The closed union `Q` and its open extension use ONE coherent set of witnesses.

## Source / object / receipt binding

- **Target.** `OriginalCollaredFootprintTarget.lean` `10ac7346…`, byte-identical to the spec. Its object equals the spec's object.
- **Builder.** The spec's bounded builder, byte-identical (240 s / 5 GiB).
- **Environment.** Own objects, then the EXACT spec `LEAN_PATH` minus the spec objects directory (773 entries). No supplier was rebuilt.
- **Pins.** `SUPPLIER_PINS.json` pins every directly consumed object and source, with each source's last commit.

| receipt | result | peak RSS |
|---|---|---|
| `OriginalCollaredFootprintTarget-001` (freeze) | exit 0, zero warnings | 4.16 GB |
| `CollarCore-001` | exit 0, zero warnings | 2.88 GB |
| `CollarPackage-001` | exit 0, zero warnings | 4.23 GB |
| `CollarAssembly-001` | exit 0, zero warnings | 4.15 GB |
| `CollaredFootprint-001` | exit 0, zero warnings | 4.50 GB |
| **`GateCollaredFootprint-001`** | **exit 0, ALL1114** (423 private or generated), std3, zero warnings | 4.62 GB |

GateCollaredFootprint-001 audits 35 modules:

| module | declarations | module | declarations |
|---|---|---|---|
| OriginalCollaredFootprintTarget | 39 | SignedBelt | 97 |
| CollarCore | 268 | AttachingHandleReparamTarget | 4 |
| CollarPackage | 15 | HandleReparamRawTarget | 12 |
| CollarAssembly | 4 | HandleReparam | 30 |
| CollaredFootprint | 1 | AnnularTarget | 14 |
| GateCollaredFootprint | 4 | Annular | 2 |
| FaceUnion | 39 | CorrectionTarget | 16 |
| OriginalReferenceAdjunctionTarget | 19 | Correction | 12 |
| ActualReferenceBaseAdjunction | 11 | GermTarget | 22 |
| ReferenceCaps | 101 | Germ | 25 |
| OriginalReferenceCapsTarget | 11 | Collar | 38 |
| OriginalReferenceRawTarget | 12 | CollarTarget | 17 |
| ReferenceWholeFace | 5 | CutTube | 45 |
| ReferenceCapConsumer | 4 | CutTubeTarget | 12 |
| SignedBeltDiskTarget | 7 | Composition | 2 |
| SignedBeltRawTarget | 12 | CompositionTarget | 9 |
| | | ReferencePairModel | 166 |
| | | ReferencePairModelTarget | 16 |
| | | StandardPairModelTarget | 23 |

The audit runs at the END of the gate, so it also covers the gate's own consumer.

## The construction

### CP1 — the literal model intermediate frontier (`CollarCore`)

- `modelFrontier` is literally the frozen `referenceIntermediateFrontier`, `frontier (slab Base ∪ H2) ∩ {t ≥ 0}`. `modelFaces` is literally `referenceMarkedFaces`.
  - `modelFaces_subset`: the fixed faces lie in the frontier, proved by explicit outward curves.
- With the bidisk gauge `max ‖a‖ ‖c‖ / 2`:
  - a frontier point with `gauge ≥ 1` is on the slab top `t = 0` (`frontier_t_zero`);
  - a frontier point with `gauge < 1` is a face point (`faces_of_frontier`);
  - conversely, `t = 0` with `gauge ≥ 1` is a frontier point (`mem_frontier_of_t_zero`).
- The rim is `{t = 0, gauge = 1}`, which equals faces ∩ {gauge ≥ 1}.
- The model collar is the radial scaling `scaleBase (1 + r)` of the rim, a homeomorphism `rim × [0, ε) ≃ₜ collar`. Then `modelNbhd ε = frontier ∩ {gauge < 1 + ε} = faces ∪ collar`.
  - This is an open set of the FOUR-dimensional frontier, not of `Pt`.
- **Which fixed-face points are rim points**, from `cylBall`/`coneBall` with fixed `φ2`/`φ3`:
  - `φ2 (N, y)` with `‖N‖ = 1` is a rim point whenever `y` is off the open bottom cap (`φ2_rim`; only this direction is proved and used);
  - `φ3 (m, w)` with `‖w‖ = 1` is a rim point whenever `m` is off the open sloped cap (`φ3_rim`);
  - open-face points have gauge `< 1`.

### CP2 — compatible outward collars of the SAME union, including the double rim

**Abstract part** (`CollarCore`, `TwoTubes`).
- The data: two open tubes `α₂ : B(λ) × S²` and `α₃ : S² × B(λ)`, with an EXACT product seam `α₂ N y = α₃ m w ↔ y = κ w ∧ m = ρ N` on the enlarged balls `λ > 1`.
- The rim of the closed union splits into four compact pieces: outgoing cap and far, incoming cap and far. Each carries a collar radius `r ∈ [0, ε]`, with `ε = (λ−1)/4` and `ell = (λ−1)/2`.
- At the corner the outgoing push is bent into the incoming one:
  - by `σ r s = s + r (1 − s/ell)₊`;
  - by the radial reparametrization `ω`;
  - so both collars parametrize the same points with the same fibres (`Φ_eq_iff`).
- The collar map `Φ` is continuous and surjects onto `Om ε \ Xo`. It stays in the closed union exactly when `r = 0`.

**Original part** (`CollarPackage`).
- `kappa_package`: the enlarged-radius package described above.
- `exists_tubes`, with `λ = min (κ₂'/κ₂) (κ₃'/κ₃)`:
  - `α₂ (N, y) = T₂(κ₂ N, Kb⁻¹ y)` and `α₃ (m, w) = A₁(Ts(κ₃ w, (Fh(m, κ₃ w)).1))` are open embeddings;
  - so are `κ w = Kb(ξ⁻¹(B₀(e₃ κ₃/κ₃' w)))` and `ρ N = R⁻¹(e₂ κ₂/κ₂' N)`, through the actual partial homeomorphisms;
  - `det B₀ ≠ 0` comes from `correctionLaws`;
  - `B₀(B̄ e₃) ⊆ ξ.target` and `B̄ e₂ ⊆ R.target` come from the SAME laws;
  - the seam holds EXACTLY on the enlarged balls, from the κ'-comparison and the κ' handle law of `Fh`.

### CP3 — glue, with every mark kept

**Abstract part.** `exists_glue` extends a rim-to-rim, core-to-core `Q : X ≃ₜ faces` to `Om ε ≃ₜ modelNbhd ε`.
- It is `Q` on the closed union.
- On the collar it is the actual collar matched to the radial model collar through `Q`. This uses `exists_range_homeomorph`: same fibres on a compact parameter space give homeomorphic ranges.
- Continuity is by pasting over two closed covers.

**On the original faces** (`CollarAssembly`, `exists_levelFaceNeighborhood`).
- Rim-to-rim and core-to-core are DERIVED from the SAME caps, not assumed.
  - An outgoing rim point whose cylinder coordinates were `(0, v)`, `‖v‖ < 1`, would by `Kc₂⁻¹(cylinderCap v) = ξ⁻¹(ell v)` lie on the open cap. The same holds for the cone, through `coneCap` and `R`.
- The record `LevelFaceNeighborhood` then has:
  - `actualOpen = Om ε`, open in the four-dimensional level;
  - `modelOpen = {gauge < 1 + ε}`, open in the literal frontier;
  - `equiv`, the glued homeomorphism, equal to `Q` pointwise on the WHOLE union.

**Producer** (`CollaredFootprint`).
- The SAME telescope, replayed verbatim.
- The package, then the SAME-`B₃` collar extension `Hc` with `Hc t = A t` on the level, `g` preserved, both ends fixed.
- The SAME face formulas:
  - `a₂ = α₂` on the closed face, by `hbeltΘ`;
  - `a₃ = α₃`, by `hread` and `Hc 1 = A 1` on the level.
- `Q` from FaceUnion's constructor, with actual cross fibres from the exact tube seam.
- The final conjunct, the original incidence equalling the fixed reference incidence, follows from the same seam and `ref_cross`.

### The gate's expanded original-data consumer (`originalCollaredFootprint_consumer`)

It USES the proved target. At EVERY transverse meeting, under the explicit N5 premise, it gives everything in the frozen target. In place of bare `Nonempty`, it gives a concrete neighborhood `Nb` with:
- compactness of the actual closed union;
- `Nb.equiv⁻¹` on the LITERAL fixed faces, read back into the original `W`: `φ2 (N, y) ↦ a₂ (N, Kc₂⁻¹ y)` and `φ3 (m, w) ↦ a₃ (Kc₃⁻¹ m, ±w)`;
- **strict extension**:
  - an explicit rim point `φ2 (N₀, cylBall (1, 0))` pushed radially gives a model point of `Nb.modelOpen` with gauge `> 1`, hence outside the fixed faces;
  - its `Nb.equiv⁻¹` is a point of `Nb.actualOpen` outside the actual closed union;
  - so the produced footprint is not a renamed closed-union map.

## Probe provenance

- Every development run was archived by the runner BEFORE running: 51 runs with sources and original logs, in `build/probes/`. 27 failed and 24 exited 0.
  - Run `007` exited 0 with a `sorry` placeholder and is marked as NOT a pass.
  - No run was killed by a watchdog.
- `PROBE_PROVENANCE.md` gives each run's cause from its own log. Nothing is reconstructed.
- No official `build.py` attempt failed.

## Boundaries kept explicit (NOT claimed)

- **N5.** The global zero-section singleton stays the explicit upstream premise. It is not produced.
- **What `Nb` is.** `Nb` is a homeomorphism between an OPEN neighborhood of the closed marked face union in the four-dimensional level and an OPEN neighborhood of the fixed faces in the literal intermediate frontier. It is topological; no smoothness is claimed. It is not:
  - the five-dimensional trace;
  - a relative adjunction;
  - an ambient extension;
  - a product.
- **Remaining squares.** The lower, vertical/collar and complete base-footprint relative squares remain separate, including the real `B ∘ L⁻¹ ∘ C₃.attaching` at attaching points outside the outgoing `Θ₂` face.
- **Remote cells.** Remote-cell protection is not claimed. The collar of `A` is supported in the compact `S ⊆ O₂ ∪ Os`, and only that conditional fixing is used.
- **Witnesses.** `Fh`/`Hc`/`Kb`/the caps here are the enlarged-package witnesses. Any downstream consumer of BOTH this target and the `3728f4860` face-union target must NOT identify their `Fh`/`Hc`; this target alone carries its own closed `Q`.

| remaining leaf | status |
|---|---|
| open collared footprint of the SAME closed union `Q`: open in the level, onto an open set of the literal intermediate frontier, pointwise `Q` | **PROVED here** |
| lower-face, vertical-side/collar and complete base-footprint relative squares | OPEN |
| remote-cell protection | OPEN |
| N5 Whitney/DET singleton producer | OPEN (owned elsewhere) |
| product transfer, M3/N6 cancellation, same-`W` product, original 4D theorem | OPEN |

## Discipline

- No push.
- No foreign file edited; the spec packet is read only, and its target and builder are copied, not modified.
- No model, agent or session started.
- No account, payment or security change.
- Earlier frozen bytes are unchanged.
- Every commit was made after an empty-index check.
