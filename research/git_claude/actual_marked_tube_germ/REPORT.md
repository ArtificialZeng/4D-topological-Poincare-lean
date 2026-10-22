# CL-ACTUAL-MARKED-TUBE-GERM — report (N4d.1)

- **Lane.** Claude proof engineer, contract `b699d15fe` (`coord/lead/tasks/CL-ACTUAL-MARKED-TUBE-GERM/TASK.md` + `SPEC.md`). Worktree `claude-q`, branch `agent/claude-q`, exclusive scope `research/git_claude/actual_marked_tube_germ/`. Every earlier scope was only imported. All six earlier freezes (N1, N2, N3, N4a, N4b, N4c) re-check OK.
- **Result.** Both frozen raw targets are **PROVED**, std3 only:
  - `markedTubeGermTarget_holds` (generic);
  - `markedTubeGermRawTarget_holds` (original-data consumer).

  The targets were frozen at `98363ff76` (`GermTarget.lean`, sha256 `fddb93e3…`). The proof commit is `3114e6a68`. **GateGerm-001 passes: ALL175, std3, zero warnings.**

## What is proved

Notation, as frozen:
- `T₂ : NormalSphereProduct r₂ ≃ₘ O₂` is the belt tube, and `Ts : NormalSphereProduct r₃ ≃ₘ Os` is the attaching tube.
- `m(n) = (R⁻¹ n).val` and `A(n, z) = Ts(z, m(n))`.
- `q(N) = ξ(meridianGraph … R N)`.
- `c` is the native belt patch `x ↦ ((T₂⁻¹ x).1, ξ (T₂⁻¹ x).2)`.

`R, ξ, a, b, Ψ, Q` come from ONE call of the generic N4c producer. All 31 of its laws are retained as `straighteningLaws`, and the gate checks by `Iff.rfl` that this is literally the frozen N4c body.

The germ laws, `germLaws`:
1. **Output radii.**
   - `a₁ < a`, `a₁ < κ₂`, `δ < κ₃` and `δ < r₃`.
   - `B̄(a₁) × B̄(δ) ⊆ Γ.source`, and `B̄(ε) ⊆ Γ.target`.
2. **The transition.** `Γ = c ∘ Ψ 1 ∘ A` is a genuine C∞ `PartialDiffeomorph` of `E2 × E2`. Its source is EXACTLY `{(n, z) | ‖z‖ < r₃, n ∈ R.target, Ψ 1 (A(n, z)) ∈ c.source}`, and `c`'s source, value, target and inverse are pinned exactly.
3. **The exact inverse.**
   - `Γ.target` is characterised exactly.
   - `Γ⁻¹ w = (R ⟨m, _⟩, z.val)`, where `(z, m) = Ts⁻¹((Ψ 1)⁻¹(c⁻¹ w))`.
   - `A(Γ⁻¹ w) = (Ψ 1)⁻¹(c⁻¹ w)`, `(Ψ 1)⁻¹(c⁻¹(Γ p)) = A p`, and both local inverse identities hold.
   - So the literal ORIGINAL normal coordinate `z` and `R(m)` are recovered.
4. **All-time shear readout.** Write `(N, Y)` for the belt coordinates of `A(n, z)`. On the closed product, `‖N‖ ≤ a` and `‖Y − q N‖ ≤ b` are PROVED by shrinking. Then:
   - `c(Ψ t A(n, z)) = (N, Y − t • q N)` for `t ∈ [0, 1]`;
   - `Γ(n, z) = (N, Y − q N)`.
5. **The core is fixed.** `Γ(n, 0) = (n, 0)`.
6. **The measured frame**, for `‖n‖ < a₁`:
   - `DΓ(n, 0)(u, v) = (u + A₁(n) v, B(n) v)`, and the same block form holds for `DΓ⁻¹`;
   - `DΓ ∘ DΓ⁻¹ = id = DΓ⁻¹ ∘ DΓ`, so `DΓ(n, 0)` is invertible;
   - `B(n)` is invertible with the EXPLICIT inverse `normalBlock Γ⁻¹ n` (both compositions are the identity);
   - `det B(n) ≠ 0` and `det B(n) · det B(0) > 0`;
   - `B` and `A₁` are C∞ on the open disk.
7. **The straightened tube point.** `Ψ 1 (Ts(z, m(n))) = T₂(Γ(n, z).1, ξ⁻¹ Γ(n, z).2)`, with its reverse.

**Raw consumer** (the SAME `C₂, C₃, H₂, R₃, B₃, L, Θ₂, Θ₃` and the SAME `Ts`). It gives:
- the `B₃` law of `Ts` and `κ₃ < r₃`;
- **the lower-set membership of EVERY `Θ₃⁻¹(m, z)`, proved** from MARKING 2's value `g = lowerCut = c₃ − δ₃`, so the readout below is not vacuous;
- **the FULL `Θ₃` readout at every closed `(m, z)`, nonzero `z` included**: `H₂(L⁻¹⟨allCellMap(Θ₃⁻¹(m, z))⟩) = Ts(z, m)`;
- **the `Θ₂` reading of the SAME belt tube** (MARKING 1 plus the literal belt-tube value): `H₂(cellCopy(Θ₂⁻¹(n, y))) = T₂(n, y)`;
- `Os` avoids both ends.

At every actual transverse meeting (explicit LOCAL premise), with `κ₂ = √(3b₂/4)` and `κ₃ = R·s`, it adds the two law sets above, both physical ends fixed, and **both markings through `Γ`**:

`Ψ 1 (H₂(L⁻¹⟨allCellMap(Θ₃⁻¹(m(n), z))⟩)) = H₂(cellCopy(Θ₂⁻¹(Γ(n, z).1, ξ⁻¹ Γ(n, z).2)))`.

The GateGerm expanded consumer restates this from ORIGINAL data. It also gives the frame (block form, explicit `B⁻¹`, sign constancy) and `Γ⁻¹ ∘ Γ = id` on the product.

## Construction (`Germ.lean`)

- **`tubeMap`.** The coordinate swap, then (normal-ball inclusion)⁻¹ × (`R⁻¹` then the `normalDomain` inclusion), then `Ts`, then the `Os` inclusion. It uses DG `subtypeVal`/`prod` and Mathlib `trans`. The swap `swapPD` bridges the Euclidean model and the product model with smooth identity maps. Exact laws: `tubeMap_apply`, `mem_tubeMap_source`, `mem_tubeMap_target`, `tubeMap_symm_apply`.
- **`transition`.** `tubeMap`, then `(Ψ 1).toPartialDiffeomorph`, then the N4c `patch` restricted to `⊤`. Its source, target, value and inverse are definitional compositions.
- **Radii.**
  - `Λ = c ∘ A` is continuous at `(0, 0)`, with `Λ(0, 0) = (0, 0)` from N4b's `m(0) = m₀` and the meeting.
  - `q` is continuous at `0`, from N4b's smooth graph.
  - Then `a₁ = min(ρ/2, a/2)`, `δ = min(ρ/2, κ₃/2, r₃/2)` and `ε = ε₀/2`, where `ε₀` comes from the openness of `Γ.target ∋ (0, 0)`.
- **Tracking.** The EXPORTED N4c straightening law at `(N, Y − q N)` gives `Ψ t A = T₂(N, ξ⁻¹(Y − t q N))`. No private N4c proof variable is used.
- **`measuredFrame`.** A generic theorem for ANY C∞ partial diffeomorphism of `E2 × E2` fixing `(n, 0)` on an open disk:
  - `DΓ ∘ inl = inl`, by uniqueness of derivatives on the open disk;
  - the chain rule on both inverse identities;
  - block algebra for `B B' = id = B' B`;
  - `det_comp` for `det B ≠ 0`;
  - the intermediate value theorem on the convex disk for sign constancy, using `ContinuousLinearMap.continuous_det` and the C∞ block.

## Receipts

| receipt | result |
|---|---|
| `GermTarget-001` | exit 0 (freeze) |
| `Germ-001` | exit 0, zero warnings |
| **`GateGerm-001`** | **exit 0, ALL175** (88 private or generated), std3, zero warnings |

GateGerm-001 per-module counts:

| module | declarations |
|---|---|
| GermTarget | 22 |
| Germ | 25 |
| StraighteningTarget | 15 |
| Straightening | 34 |
| MeridianTarget | 17 |
| Meridian | 5 |
| CutTubeTarget | 12 |
| CutTube | 45 |

`SUPPLIER_PINS.json` pins:
- the environment (own objects, then the EXACT N4c path, including its DG view);
- the 8 consumed oleans, each matching its official receipt;
- the earlier freeze files;
- the claude-q, codex, codex-desk and integration heads.

**Probes** (`build/probes/`). No official build failed.
- `001` (tube map) and `002` (frame) are exploratory and passed.
- `003`–`005` are the three failing iterations of the generic proof (14 → 4 → 2 errors). **Correction (N4d.4a):** these `.lean`/`.log` files are RECONSTRUCTIONS, not the original executions. The original scratch logs had been overwritten, so the earlier sources were rebuilt by reverting each fix and re-run once after the proof was done; those re-runs reproduced the same error counts:
  - `003`: `set` after `obtain` shadowed `R` and `hσ`.
  - `004`: dependent-pattern `-` and the `(n, z).2` versus `z` syntactic forms.
  - `005`: `PartialEquiv.symm` versus `PartialDiffeomorph.symm` coercions in `rw`, fixed by the helper `pd_symm_apply_apply`.

## Dependency notice

Codex proved N4d.2 (compact tube isolation, `a729c10f9`, imported at integration `9f68fcf8a`). It applies to the SAME `T₂, Ts`. This scope neither uses nor duplicates it, and rechooses no witness. Its explicit global zero-section singleton input remains Codex's premise.

## Not claimed

- **`B` is measured, not normalised.**
  - `B(n)` is the actual normal derivative of the actual transition.
  - Its sign is constant on the disk but NOT asserted positive.
  - `B` is not asserted to be the identity, and no prescribed framing is compared or extended.
- **Old fixed radii are not preserved.** `a₁, δ, ε` are output radii, so no old `κ₂, κ₃` handle is reparametrized.
- **Only the selected two tubes are handled.** Other original cells, collar reinsertion and the whole-`W` extension are untouched.

| node | status |
|---|---|
| N4d.2 | Proved by Codex (`a729c10f9`), under an explicit global zero-section singleton input. |
| N4d.3 | Open. Relative normal-framing comparison and selected-handle reparametrization: turn the measured `B` and the nonlinear `Γ` into permitted handle parameter changes carrying the old `Θ` marks. |
| N4d.4 | Open. Collar reinsertion through the original `W` band, matching N3 `Φ`, and protection of every other original cell. |
| N5 | Open. Global singleton (Whitney/DET); only the local transverse meeting is a premise here. |
| N6 | Open. Cancellation, the proper product and the original theorem. |

## Discipline

- No push.
- No foreign file edited.
- No model or session started.
- Earlier frozen bytes are unchanged.
