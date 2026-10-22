# CL-ACTUAL-SIGNED-REFERENCE-CAPS — report

- **Lane.** Claude-Q author.
  - Contract: `8ac8c342a486e85f3d1d29afc363880e28e5a6e4` (`coord/lead/tasks/CL-ACTUAL-SIGNED-REFERENCE-CAPS/TASK.md`).
  - Frozen spec: codex-desk `3e1ceea7f9c89685a16b0173396f110c151f9b0a` (`research/git_codex/actual_signed_reference_pair_next_spec`), read only.
  - Worktree `claude-q`, branch `agent/claude-q`, new exclusive scope `research/git_claude/actual_signed_reference_cap_transfer/`.
  - Every earlier scope was only imported. All 23 earlier freeze files re-check OK.
- **Result: all three frozen targets PROVED**, std3 only:
  - `Poincare4D.ActualSignedReferencePairNextSpec.originalChartReferenceCapsTarget`, by `Poincare4D.ActualSignedReferenceCapProof.originalChartReferenceCapsTarget_holds`;
  - `Poincare4D.ActualSignedReferencePairNextSpec.actualSignedReferenceCapsTarget`, by `…actualSignedReferenceCapsTarget_holds`;
  - `Poincare4D.ActualSignedReferencePairRaw.signedReferencePairRawTarget`, by `…signedReferencePairRawTarget_holds`.
- **Commits and gate.**
  - Freeze: `2b8c596920e25ef0ba816aa9ff7badf2643bb4e2`.
  - Proof: `96d2cc560de1caa49975b85a525e8f620625b098`.
  - **GateReferenceCaps-001 passes: ALL386, std3, zero warnings.**

## Source / object / receipt binding

- **Copied byte for byte from the spec**: the two targets and the spec's two proved helpers.
  - `OriginalReferenceCapsTarget.lean` `e743d047…` and `OriginalReferenceRawTarget.lean` `d0c0801d…`. These equal the spec's `TARGET_FREEZE.json`.
  - `ReferenceWholeFace.lean` `ab8d5e04…` and `ReferenceCapConsumer.lean` `0145ccf6…`.
  - All four objects compiled here equal the spec's own objects.
- **Builder.** The spec's bounded builder (240 s / 5 GiB watchdog) is used byte-identically.
- **Environment.** Own objects, then the EXACT spec `LEAN_PATH` minus the spec's own objects directory (771 entries).
  - No supplier object was rebuilt.
  - There is ONE new direct import: the already-built Mathlib object `Mathlib.Analysis.InnerProductSpace.Projection.Reflection` (for `Submodule.reflection_sub`). It resolves inside the same pinned Mathlib directory.
  - DG `CompactLocalIsotopy` resolves to the already pinned object `bd6fdc88…`.

| receipt | result | peak RSS |
|---|---|---|
| `OriginalReferenceCapsTarget-001` | exit 0, zero warnings | 4.10 GB |
| `ReferenceWholeFace-001` | exit 0, zero warnings | 4.11 GB |
| `ReferenceCapConsumer-001` | exit 0, zero warnings | 4.07 GB |
| `OriginalReferenceRawTarget-001` | exit 0, zero warnings | 4.28 GB |
| `ReferenceCaps-001` | exit 0, zero warnings | 4.83 GB |
| **`GateReferenceCaps-001`** | **exit 0, ALL386** (173 private or generated), std3, zero warnings | 4.64 GB |

GateReferenceCaps-001 audit counts:

| module | declarations |
|---|---|
| OriginalReferenceCapsTarget | 11 |
| OriginalReferenceRawTarget | 12 |
| ReferenceWholeFace | 5 |
| ReferenceCapConsumer | 4 |
| ReferenceCaps | 101 |
| SignedBeltDiskTarget | 7 |
| SignedBeltRawTarget | 12 |
| SignedBelt | 97 |
| AttachingHandleReparamTarget | 4 |
| HandleReparamRawTarget | 12 |
| HandleReparam | 30 |
| AnnularTarget | 14 |
| Annular | 2 |
| CorrectionTarget | 16 |
| Correction | 12 |
| GermTarget | 22 |
| Germ | 25 |

The audit runs at the END of the gate file, so it also covers declarations generated inside the gate itself (none were).

## The construction (`ReferenceCaps.lean`)

1. **The fixed caps, literally.**
   - Gnomonic chart: `gno v = (v, 1/2)/‖(v, 1/2)‖` on the open upper hemisphere, with inverse `gnoInv p = (p₀, p₁)/(2p₂)`.
   - From `cylBall`/`coneBall` on their faces: `cylinderCap w = gno w` and `coneCap N = hsm coneHomeo (gno N)`.
   - `coneHomeo (x, z) = (x, 3z/2 − ‖x‖)` is a positively homogeneous homeomorphism of `E3`, explicit inverse `(x, y) ↦ (x, 2(y + ‖x‖)/3)`. It is TOPOLOGICAL: not smooth on the axis.
   - `hsm F p = F p/‖F p‖` is the induced homeomorphism of `S²`.
   - `diag(B, 1)` acts as `B` in the gnomonic chart (`block_gno`).
2. **Contraction in the ORIGINAL chart** (`exists_chart_contraction`).
   - It is the SignedBelt family with `A = id`, through DG `exists_contDiff_compact_isotopy_eqOn_fibers_of_fixed`.
   - It moves the WHOLE closed `c`-disk onto an `ε`-disk, with `ε` below any prescribed bound.
   - The whole track lies in the original `c`-disk ⊆ target. The support is compact in the target.
3. **Germ comparison** (`exists_germ_gno`), for an ARBITRARY smooth chart `χ : U → T` with inverse `ι`. No Schoenflies-type statement is assumed.
   - Reflect `ι 0` to the pole (`Submodule.reflection_sub`). Then `τ = gnoInv ∘ O ∘ ι` is smooth near `0` with `τ 0 = 0`.
   - `χ ∘ O⁻¹ ∘ gno` is a smooth two-sided local inverse. This uses a proved transport of `ContMDiff.codRestrict_sphere` to the canonical `CellBoundary 3` atlas.
   - So `Dτ(0)` is invertible, with inverse `Lm`, and `det Lm ≠ 0`.
   - The nonlinear part `Lm ∘ τ − id` has zero derivative at `0`. It is cut off by `exists_small_cutoff_smul` (Lipschitz `1/2`) and integrated by `exists_correction_family` into a genuine diffeomorphism `D 1` with `D 1 = Lm ∘ τ` on `B(r/2)`.
   - `O`, then `diag(Lm, 1)`, then the gnomonic glue of `(D 1)⁻¹` gives `K (ι v) = gno v` for EVERY `‖v‖ < r/2`.
4. **Cap transfer** (`exists_cap_gno`): contraction, then the germ comparison, then the projective `diag(ε⁻¹, ε⁻¹, 1)`.
   - It gives `K (ι (c • w)) = gno w` on the WHOLE closed unit disk.
   - It is instantiated for `ξ` and for `R` on its open domain `D`.
   - For `R`: the forward chart is `x ↦ R ⟨x, _⟩`, and its smoothness comes from `contMDiffAt_subtype_iff`.
   - `K₂` is the `ξ` cap map. `K₃` is the `R` cap map followed by `hsm coneHomeo`.
   - Inverse cap laws follow from bijectivity.
5. **Both whole source handles.** `exists_cone_extension` (reused) gives `E₃` on the WHOLE `StandardHandle 3 2`; its factor-swapped form gives `E₂` on the WHOLE `StandardHandle 2 3`. They have:
   - the fibre laws, both directions;
   - the boundary laws `E (·, y) = (·, K y)`, both directions;
   - the fixed core and cocore centre;
   - the attaching region preserved as a SET (NOT pointwise).
6. **Adapter.**
   - The ALREADY PROVED `actualSignedBeltDiskTarget_holds` is called once and not redone. It supplies the measured sign, `ell`, `Kb`, `Eb` and `B̄(ell) ⊆ ξ.target`.
   - `overlap_R_target` derives `B̄(e₂) ⊆ R.target` from the SAME laws. It reuses the HandleReparam zero-fibre derivation `H⁻¹(N, 0) = (N, 0)`, from the core law `Γ(n, 0) = (n, 0)` and the `correctionLaws` bounds, applied to the overlap membership `(H⁻¹(N, 0)).1 ∈ R.target`.
7. **Raw.** ONE replay of `signedBeltRawTarget_holds` with its SAME witnesses.
   - Inside its N5 branch, the SAME `neg, ell, Kb, Eb` are destructured.
   - The new `B̄(e₂) ⊆ R.target` and the caps for the SAME `ξ, R, ell, e₂` are inserted.
   - Every old original-`W` equation and the `Kb⁻¹ y` reparametrization are retained verbatim. N5 stays an explicit upstream premise.

### The gate's expanded original-data consumer

The room is the whole level, and N5 is stated as a premise. At EVERY actual transverse meeting the consumer gives:
- the measured sign and `Kb`/`Eb`;
- `B̄(e₂) ⊆ R.target`;
- the caps `Kc₂`/`Kc₃` with all pointwise laws;
- the whole-handle maps `Ec₂`/`Ec₃` with all laws;
- `Hc` from the identity, preserving `g` and fixing both ends.

Its main law holds at EVERY standard attaching point `(m, w)` of the ORIGINAL index-three handle, for EVERY closed normalized `N` and every `y`. The ORIGINAL `W` incidence of `Hc 1` with the ORIGINAL `Θ₂` point `(κ₂ N, Kb⁻¹ y)` holds **iff** `φ2 (Ec₂ (N, y)) = φ3 (Ec₃ (m, signedClosedParameter negative w))` in the FIXED reference pair.

This comes from the raw incidence law together with the spec's proved `signed_whole_reference_incidence`. It is an incidence identification only, not a relative adjunction.

## Probe provenance

- Development used scratch probes with the same `lean`/`LEAN_PATH` and no receipts. They are NOT evidence.
- **The intermediate failing probe sources and logs were overwritten in place and are NOT preserved.** This departs from the standing copy-before-edit rule.
- `build/probes/PROBE_PROVENANCE.md` lists those runs and their failure causes from the session transcript only. It is labelled as a summary, not as logs.
- What survives is kept there:
  - the unchanged failing T1 source;
  - a clearly labelled after-the-fact RE-EXECUTION log of that source;
  - the final proof-probe and gate-probe sources with their original logs.
- No official `build.py` attempt failed: every receipt in `build/` exits 0.

## Boundaries kept explicit (NOT claimed)

- **N5.** The global zero-section singleton stays the explicit upstream premise; it is not produced.
- **What the maps are.** `K₂`/`K₃`/`E₂`/`E₃` are SOURCE homeomorphisms. They are:
  - not ambient isotopies of `W`;
  - not smooth at the cone centre or on the cone-map axis;
  - not pointwise fixed on the attaching regions.
- **Radii and sign.** The input `ell` is the signed normalization's output, and the WHOLE original `e₃`-disk was already used there. The cap step's internal `ε` is chosen small. The sign stays measured; no positivity is assumed.
- **Not claimed:** remote-cell avoidance, the relative adjunction (lower, vertical and base attaching squares), the actual product transfer, M3/N6 cancellation, DET, the full theorem.

| remaining leaf | status |
|---|---|
| original `ξ`/`R` caps → the FIXED reference caps, with full pointwise parameters and both whole source handles | **PROVED here** |
| literal marked relative adjunction: reference lower, vertical and base attaching squares, other-cell data, both original `Θ` marks | OPEN |
| remote-cell protection of the annular support | OPEN |
| N5 Whitney/DET singleton producer | OPEN (owned elsewhere) |
| actual product transfer, M3/N6 cancellation, same-`W` proper product, original 4D theorem | OPEN |

## Discipline

- No push.
- No foreign file edited; the spec packet is read only, and its four files and builder are copied, not modified.
- No model, agent or session started.
- No account, payment or permission change.
- Earlier frozen bytes are unchanged.
- The commits were made after an empty-index check.
