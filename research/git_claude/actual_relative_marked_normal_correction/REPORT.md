# CL-ACTUAL-RELATIVE-MARKED-NORMAL-CORRECTION — report (N4d.3)

- **Lane.** Claude proof engineer, contract `ad24908a4` (`coord/lead/tasks/CL-ACTUAL-RELATIVE-MARKED-NORMAL-CORRECTION/TASK.md` + `SPEC.md`). Worktree `claude-q`, branch `agent/claude-q`, exclusive scope `research/git_claude/actual_relative_marked_normal_correction/`. Earlier scopes and the Codex/lens suppliers were only imported. All 7 earlier freezes (N1–N4d.1) re-check OK.
- **Result.** Both frozen raw targets are **PROVED**, std3 only:
  - `normalCorrectionTarget_holds` (generic);
  - `normalCorrectionRawTarget_holds` (original-data consumer).

  The targets were frozen at `f67c85a4c` (`CorrectionTarget.lean`, sha256 `353f6b39…`). The proof commit is `e2a527ca4`. **GateCorr-001 passes: ALL203, std3, zero warnings.**

## Environment

The path is, in order:
1. own objects;
2. N4d.1 objects;
3. Codex compact-isolation objects (built on the EXACT N4c path);
4. this scope's DG namespace view `dg-objects`;
5. the EXACT N4c path.

The view `dg-objects` is the N4c view plus exactly 3 compiled lens-supplier objects (`LipschitzCutoff`, `VectorParameterizedInverse`, `SmallPerturbation`; supplier `1e4cddf21`). No bank was rebuilt.

**Consistency, checked:** the closure has 8410 modules and 0 missing.
- Every module outside the 3 additions resolves to a byte-identical object as on the old N4d.1/isolation path.
- All 5914 Mathlib/core/DG-Analysis modules that can also be resolved on the lens path are byte-identical there.

The details are in `build/environment-consistency.json`.

## What is proved

The SAME N4d.1 package is retained with ALL its laws (`straighteningLaws`, `germLaws`): `R, ξ, a, b, Ψ, Q, c, Γ, a₁, δ, ε` come from ONE generic N4d.1 call. Write:
- `B₀ = normalBlock Γ 0` (measured; either sign);
- `K(w) = (w.1, B₀ (Γ⁻¹ w).2)`;
- `α(m) = Ψ 1 (Ts(0, m))`.

For EVERY prescribed open room `W₀ ∋ x₀`, `correctionLaws` gives:
- **`B₀` retained.** `B₀ ∘ B₀' = id = B₀' ∘ B₀`, where `B₀' = normalBlock Γ⁻¹ 0` is the actual inverse block, and `det B₀ ≠ 0`. No sign is asserted.
- **The actual correction.** `HasFDerivAt K id 0`, from the measured inverse block, and `K(n, 0) = (n, 0)` on the core disk.
- **The room.** An open `V ⊆ W₀ ∩ c.source ∩ Os` containing `x₀`.
  - `α` meets it ONLY on its horizontal germ: `c(α m) = (n, 0)` with `m = m(n)`.
  - This is proved by removing the compact `α(S² ∖ m(B(a₁)))`, using the injectivity of `α`, compactness of `S²` and Hausdorffness of `X`. It is NOT a singleton assumption.
- **The isotopy `J`.** A genuine native C∞ isotopy, with C∞ inverse and `J 0 = id`, supported in a compact `P ⊆ V`. Its properties:
  - **the WHOLE straightened core `α` is fixed pointwise**, forward and inverse;
  - `O₂` and the literal first `T₂` normal coordinate are preserved, forward and inverse, so the belt zero sphere is kept only **as a set**;
  - in the chart, the first coordinate is preserved and the horizontal plane is fixed;
  - **near `0`, `J 1 = c⁻¹ ∘ K ∘ c`.**
- **The endpoint law.** For output radii `ρ < a₁, δ` and `‖n‖, ‖z‖ ≤ ρ`:

  `J 1 (Ψ 1 (Ts(z, m(n)))) = T₂(Γ(n, z).1, ξ⁻¹(B₀ z))`

  together with its reverse and all memberships: `‖z‖ < r₃, κ₃`; `‖Γ(n, z).1‖ < r₂, κ₂`; `n ∈ R.target`; `B₀ z ∈ ξ.target`; the point lies in `V`.
- **`H`.** An actual `PartialDiffeomorph`, `H = (Γ restricted to Γ⁻¹ B(r₁))`, then `D 1`, then `diag(id, B₀⁻¹)`.
  - On `H.source`: `H p = ((Γ p).1, B₀'(B₀ (Γ⁻¹ Γ p).2)) = ((Γ p).1, p.2)`, and the source lies in `Γ.source` and the `R` chart.
  - The closed ρ-product is in `H.source`, and the closed η-product is in `H.target`, with `H⁻¹` of it inside the ρ-region.
  - Both inverse laws hold, and `(H⁻¹ w).2 = w.2`: **the ORIGINAL normal parameter survives.**

**N5, visibly separate.** UNDER the explicit premise `∀ y m, β y = σ m → y = y₀ ∧ m = m₀`, `overlapLaws` gives output radii `e₂ < min(r₂, κ₂, η)` and `e₃ < min(r₃, κ₃, η)`. For EVERY `y, m` on the whole spheres and `‖N‖ ≤ e₂`, `‖z‖ ≤ e₃`:

`T₂(N, y) = J 1 (Ψ 1 (Ts(z, m)))  ↔  y = ξ⁻¹(B₀ z) ∧ m = m((H⁻¹(N, z)).1)`

All subtype and source/target memberships are explicit. The reverse direction holds at every such `(N, z)`, so the overlap is a genuine full small product.

**Raw consumer** (the SAME N3/N4a witnesses; ONE N4d.3 call, hence ONE N4d.1 package).
- Every N4d.1 mark equation is retained and re-derived from that SAME package:
  - the `B₃` law and `κ₃ < r₃`;
  - nonvacuous lower-set membership and the full nonzero-normal `Θ₃` readout;
  - the `Θ₂` belt reading;
  - `Os` avoids the ends, and `Ψ` fixes the ends;
  - both markings through `Γ`.
- `J` fixes both physical ends (its support lies in `V ⊆ Os`).
- **Local corrected marks** (no N5), for every small `(n, z)`:

  `J₁ Ψ₁ [H₂(L⁻¹⟨allCellMap(Θ₃⁻¹(m(n), z))⟩)] = H₂(cellCopy(Θ₂⁻¹(Γ(n, z).1, ξ⁻¹(B₀ z))))`

  Here `[·]` is the actual `FullLevel` lift with its level proof, and the equality is in `W`.
- **Under N5**, the whole overlap, together with the same equation at every small `(N, z)`, where `n = (H⁻¹(N, z)).1`, `m = m(n)` and the outgoing `κ₂` membership comes from `e₂`.

## Construction (`Correction.lean`)

- **`exists_small_cutoff_smul`.** This is the ACTUAL construction of DG `SmallGermCutoff.lean:14,60`, with `ψ` exported.
  - It uses a finite-dimensional C∞ bump (Mathlib `BumpFunction.FiniteDimension`). So it runs on `E2 × E2` with its GENUINE product norm; no inner product is assigned to the existing model.
  - It gives `g = ψ • f` with `ψ = 1` on `B(r/2)`, `ψ = 0` off `B̄(r) ⊆ U`, Lipschitz constant `1/2`, compact support, and C∞.
  - With `f = K − id` and `U ⊆ Γ.target ∩ B(a₁) ∩ c|_V.target`: `fst g = 0` everywhere, and `g(n, 0) = 0` for EVERY `n`, because the core is fixed on `B(a₁)` and `ψ = 0` elsewhere.
- **`exists_correction_family`.** DG `exists_diffeomorphs_of_small_lipschitz_displacement` with displacement `smoothTransition t • g` gives `D t w = w + smoothTransition(t) • g(w)`, jointly C∞ with jointly C∞ inverse, and `D 0 = id`.
- **`J`.** DG `exists_isotopy_extension_of_isCompact` with `c` restricted to `V` (DG `restrict`) and `K = tsupport g`.
- **`H`.** It is built as stated above, with `clePD` turning `diag` into a global partial diffeomorphism.
- **Overlap.** Codex `nativeTubeIsolationTarget_holds` is applied ONCE, with:
  - `T₂` and the transformed tube `J 1 ∘ Ψ 1 ∘ Ts`;
  - `V₂ = univ` and `V₃ = m(B(ρ))`.

  Zero-section uniqueness comes from N5, `J`'s pointwise fixing of `α`, and N4c's `Ψ` fixing the belt zero slice. The forward direction uses the endpoint law, injectivity of `T₂` and `H⁻¹ ∘ H = id`; the reverse uses the endpoint law at `H⁻¹(N, z)`.

## Receipts

| receipt | result |
|---|---|
| `CorrectionTarget-001` | exit 0 (freeze) |
| `Correction-001` | exit 0, zero warnings |
| **`GateCorr-001`** | **exit 0, ALL203** (107 private or generated), std3, zero warnings |

GateCorr-001 per-module counts:

| module | declarations |
|---|---|
| CorrectionTarget | 16 |
| Correction | 12 |
| GermTarget | 22 |
| Germ | 25 |
| StraighteningTarget | 15 |
| Straightening | 34 |
| MeridianTarget | 17 |
| Meridian | 5 |
| CutTubeTarget | 12 |
| CutTube | 45 |

The gate prints std3 for:
- the cutoff and family lemmas;
- Codex `nativeTubeIsolationTarget_holds`;
- DG `exists_diffeomorphs_of_small_lipschitz_displacement` and `lipschitzWith_cutoff_smul`.

`SUPPLIER_PINS.json` pins:
- the environment and the view;
- the 12 consumed objects, each matching its official receipt (own N3–N4d.1 and Codex isolation);
- the 3 lens objects, with their sources and receipts (exit 0, object match);
- the earlier freezes and the 4 worktree heads.

**Probes** (`build/probes/`). No official build failed.
- `000` (environment closure) and `001` (cutoff and family) passed.
- `001a`–`005` are the failing iterations. **Correction (N4d.4a):** `003`, `004` and `005` are copies of the ORIGINAL failing runs (source and log). `001a` and `002` are RECONSTRUCTIONS: their original logs were overwritten, so the sources were rebuilt by reverting the fix and re-run once afterwards, with the same errors:
  - `001a`: `LipschitzWith.const_smul` does not exist.
  - `002`: `convert` then `ext` hit a stuck `Module ?m` instance.
  - `003`: a `(0, 0)` rewrite pattern, an over-deep `ext` on `Diffeomorph`, and a dependent `-` that cleared `hxξ`.
  - `004`: `PartialEquiv.symm` versus `PartialDiffeomorph.symm` coercion.
  - `005`: `obtain` consumed `hcl`, and a 36-conjunct position offset.

## Not claimed

- **N5.** The global zero-section singleton is a PREMISE of the overlap clause only. Neither the local transversality nor `det B₀ ≠ 0` produces it.
- **The sign of `det B₀`.** It is retained. It is not asserted positive and `B₀` is not asserted to be the identity; no framing obstruction is shown to vanish and no prescribed frame is extended.
- **Old fixed radii.** `ρ, η, e₂, e₃` are OUTPUT radii. Remote overlaps at the old `κ₂, κ₃` are not excluded, and no old handle is resized or reparametrized.
- **Other cells.** `J` is supported in an arbitrarily small `V ⊆ W₀`. The composite `J ∘ Ψ` is supported in `Q ∪ P`, and nothing is said about `Ψ`'s support `Q` versus other original cells.
- **Points of the belt sphere.** The belt sphere is preserved only as a set; its points move, and their sphere coordinates are tracked by `Θ₂`. No pointwise fixing of the original free face is claimed.

| node | status |
|---|---|
| N4d.4 | Open. Old-handle resizing (annular/collar comparison with all old marks), whole-`W` collar reinsertion, protection of every other original cell. |
| N5 | Open. Global singleton (Whitney/DET). |
| N6 | Open. Marked 2/3 cancellation, the proper product, the original theorem. Human Freedman-semantic certification: NOT_REVIEWED. |

## Discipline

- No push.
- No foreign file edited.
- No model or session started.
- Earlier frozen bytes are unchanged.
