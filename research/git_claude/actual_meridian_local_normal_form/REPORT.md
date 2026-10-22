# CL-ACTUAL-MERIDIAN-LOCAL-NORMAL-FORM — report (N4a + N4b)

- **Lane.** Claude proof engineer, contract `470150ab5` (`coord/lead/tasks/CL-ACTUAL-MERIDIAN-LOCAL-NORMAL-FORM/TASK.md`), with the bounded supplier correction `79abb7b93` (`ACTUAL-CUT-LEVEL-SUPPLIERS.md`). Worktree `claude-q`, branch `agent/claude-q`, exclusive scope `research/git_claude/actual_meridian_local_normal_form/`. Every other scope was only imported; the N1/N2/N3 frozen bytes are unchanged and re-checked.
- **Result.** Two checkpoints, each frozen before its proof and each **PROVED**, std3 only:

| checkpoint | frozen target | freeze | proof | gate |
|---|---|---|---|---|
| **N4a** actual cut-level incoming tube | `cutLevelTubeTarget`, `cutTubeRawTarget` (`CutTubeTarget.lean`, `e36f1b78…`) | `ee6a2dd97` | `32fc69c92` | GateCT-001, ALL68 |
| **N4b** local meridian graph | `localMeridianGraphTarget`, `meridianRawTarget` (`MeridianTarget.lean`, `97828611…`) | `48af1ec50` | `686f421ae` | **GateMer-001, ALL90** |

## N4a — the SAME incoming tube at the actual N3 cut level (no N5)

**The mismatch the supplier note flagged is handled, not assumed away.**
- N3's incoming face sits at `c₃ − δ₃ = C₃.lowerCut` with `δ₃ = b₃/4`.
- The old Codex `bandAttachingTube` lives at `c₃ − handleHeight D₃`, which `B₃` need not reach.

So the tube is rebuilt (`CutTube.lean`) with the arbitrary-scale ORIGINAL suppliers:
- the model point `attachingModelPoint three_le_five λ` with `λ = √(2δ₃)`;
- the exact inverse `attachingModelCoordinates`;
- the C∞ formulas `contDiff_attachingAmbientModel` and `contDiff_attachingModelCoordinates`;
- level smoothness `actualFullLevel_contMDiff_iff`;
- the chart `D₃ = indexThreeChart F p₃ hk3`, literally `F.interior.D p₃` (proved: `toIndexThree_χ`).

**Radius and margin (proved).** The open radius is `r = (9/8)·handleRadius D₃`. With `m = min R smoothRadius`:
- `handleHeight = m²/16`, `handleRadius = m/4`, and the actual cut bound is `δ₃ < handleHeight/2` (`CutData.δ_small`, `E_eq`);
- `cut_inside` proves `λ² + 2r² < m²/16 + 162m²/1024 < m²/4`, so every tube point lies in the original chart's ball of radius `m/2`;
- every N3 closed incoming radius `κ₃ = R·s ≤ handleRadius < r` strictly, since `s ≤ 1`.

**Proved (`cutLevelTubeTarget_holds`, generic in any index-three chart and any cut `0 < δ < handleHeight/2`):**
- **The tube.** `Tτ : NormalSphereProduct r ≃ₘ Oτ` is a C∞ diffeomorphism onto the original inverse-chart region of the level `c − δ`, with the band's own level structure:
  - forward: `Tτ(n, m) = D.χ(attachingModelPoint λ n m)`;
  - inverse: `(posPart, (√(2δ + ‖pos‖²))⁻¹ • negPart) ∘ D.χ⁻¹`.
- **The SAME `B` transport.** `Ts = transportedTubeDiffeomorph (B.maps (c−δ) s) Tτ`:
  - `Ts z = B.maps (Tτ z)`, i.e. `B.flow (point) (c − δ − s)`;
  - `Ts⁻¹ = Tτ⁻¹ ∘ B.maps⁻¹` pointwise.
- **The zero slice** `m ↦ Ts(0, m)` is C∞ and a closed embedding of `S²`.
- **Interior and ends.** Every tube point is a native interior point, avoids both physical ends (`bottom/top_isBoundaryPoint`), and `Ts` preserves end membership exactly.

**Proved (`cutTubeRawTarget_holds`, on the actual N3 data).** The placements `C₃.lowerCut, s ∈ [lo₃, hi₃]` are derived from N3, and `κ₃ < r`. For EVERY closed original incoming parameter `w₃ = (m, n)` with `‖n‖ ≤ κ₃`:
- N3's transported lower representative `H₂(L⁻¹⟨allCellMap(Θ₃⁻¹ w₃)⟩)` IS the tube point `Ts(n, m)` in the level `s`;
- N3's iterated-adjunction gluing at `Θ₃⁻¹ w₃` is retained;
- `Θ₃`'s forward law is retained.

## N4b — the local meridian graph under the explicit LOCAL N5 premise

**Premise (explicit, not proved here).** One actual meeting `h₀ : β y₀ = σ m₀` of:
- the ORIGINAL belt sphere `β = normalSlice (beltTubeOpen D₂) T₂ 0`, where `T₂ = actualIndexTwoBeltTubeDiffeomorph` and `β(y) = beltTubeMap D₂ (0, y)` (proved);
- the SAME transported N3 attaching sphere `σ = Ts(0, ·)`, where `σ(m) = H₂(L⁻¹⟨allCellMap(Θ₃⁻¹(m, 0))⟩)` (proved);

together with `MeetTransverseAt β σ y₀ m₀ h₀`: Codex's native transversality, i.e. complementary tangent images in the same physical fibre, transported along `h₀`. The GLOBAL N5 singleton (exactly one meeting) is NOT assumed and not used.

**Proof route (`Meridian.lean`).**
1. **Complementarity.** The premise is carried by the chart Jacobian, rewritten with `representedSliceDerivative` and `represented_meeting_chain_rule`, and reflected through the coordinate tube Jacobian (`isCompl_reflect_equiv`), giving `IsCompl (range inr) (range rND)`. This is exactly the reverse of Codex `parallel_slice_transverse_of_regular_value`.
2. **Surjective projection.** DS-091 `surjective_fst_comp_iff_isCompl_inr_range` makes the normal projection surjective.
3. **Invertible `dν`.** `normalReading_derivative` gives `dν(v₀)` surjective. It is invertible because both fibres have dimension 2 (`isInvertible_of_surjective_E2`).
4. **Local inverse.** DG `isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv`, applied on the literal normal domain (a boundaryless 2-manifold), gives a C∞ `PartialDiffeomorph R` with `R = ν` on its source.

**Proved (`localMeridianGraphTarget_holds`, generic; `meridianRawTarget_holds`, on the actual data):**
- `R(m₀) = a = 0`, and `dν(m₀)` is invertible.
- For every `ε > 0`, the target of `R` contains a closed ball of radius `ρ < ε`. The raw consumer takes `ρ < κ₂ = √(3b₂/4)`, N1's marked belt radius, without asserting `ρ = κ₂`.
- `ν ∘ R⁻¹ = id` on the target and `R⁻¹ ∘ ν = id` on the source.
- **The meridian graph in the SAME belt coordinates.** With `m(n) = (R⁻¹ n).val` and `h(n) = (T₂⁻¹(σ(m n))).2`, we have `T₂(n, h(n)) = σ(m(n))`.
- `m(0) = m₀`, `h(0) = y₀`, and `m`, `h` are C∞ on the open target.
- **GateMer expanded consumer.** For every `n` in the disk, `H₂(L⁻¹⟨allCellMap(Θ₃⁻¹(m(n), 0))⟩) = T₂(n, h(n))`.

This is a LOCAL leaf. It does not flatten the attaching tube's normal variable, and it does not identify `A₃ ∩ T₂` at the fixed radii `κ₂, κ₃`.

## Receipts (official Lean 4.35)

| receipt | result |
|---|---|
| `CutTubeTarget-001` | exit 0 (freeze) |
| `CutTube-001` | exit 0, zero warnings |
| `GateCT-001` | exit 0, ALL68 (30 private or generated) |
| `MeridianTarget-001` | exit 0 (freeze) |
| `Meridian-001` | exit 0, zero warnings |
| **`GateMer-001`** | **exit 0, ALL90** (45 private or generated), std3, zero warnings |

GateMer-001 per-module counts:

| module | declarations |
|---|---|
| CutTubeTarget | 12 |
| CutTube | 45 |
| MeridianTarget | 17 |
| Meridian | 5 |
| CompositionTarget | 9 |
| Composition | 2 |

**Probe failures, all fixed before the official builds.** Logs are preserved in `build/probes/`; no official build failed.
- N4a target: a collar-width clause that N3 exports only existentially was removed before the freeze.
- N4a proof:
  - unused-hypothesis and `letI` lints;
  - `intro` of `letI`-inlined goals;
  - missing local level instances.
- Gate: an unqualified `beltNormalRadius_pos`.
- N4b proof:
  - coercion-form mismatches (fixed with explicit codomains);
  - a reversed `heq` rewrite;
  - a `Prod.ext` placeholder;
  - a dependent subtype-proof rewrite (fixed by generalizing).

**Pins.** `SUPPLIER_PINS.json` pins the hashes of all 18 consumed objects, and the codex, codex-desk and integration heads.

## Exact remaining DAG (NOT claimed)

**N4c — next bounded step, not started: a local compactly supported straightening.** In a sphere chart near `y₀`, the N4b graph is `(n, ĥ(n))` with `ĥ(0) = 0`. The shear `(n, z) ↦ (n, z − ĥ(n))`, inverse `(n, z) ↦ (n, z + ĥ(n))`, flattens it and fixes `n = 0`. The exact obligations:
- a cutoff isotopy of the shear, supported in a compact set strictly inside a native-interior neighbourhood inside `beltTubeOpen D₂`, away from both physical ends, with its ENTIRE moving track contained;
- conjugation to the level `s` by `PartialDiffeomorph.exists_isotopy_extension_of_isCompact` (or the compact vector-field machinery);
- `K 0 = id`, joint C∞ of `K` and `K⁻¹`, `K` fixed off the compact support, both ends fixed;
- exact endpoint equations on a smaller, output-selected disk, and a nearby tube law;
- the orientation sign retained, with no silent framing change.

The scalar `Diffeomorph.exists_isotopy_graphOn_endpoints_in_open` is one-dimensional and is NOT cited as vector-valued.

**N4d — missing: whole prescribed matching.** The attaching/belt tube matching required by the cancellation model at the fixed `κ₂, κ₃`:
- shrinking or reparametrization across the whole selected handles;
- normal/framing comparison;
- no other sheets entering;
- the exact `Θ₂/Θ₃` equations and collar reinsertion. `ConditionalCorrection` is only a pattern for this; it is not this theorem.

Local transversality does NOT supply N4d.

**N5 — global input, not proved.** Geometric singleton transverse incidence of `β` and `σ` in the level `s` (Whitney disks/DET, any handle slides). Algebraic ±1 is insufficient. N4b uses only its local part, as an explicit premise.

**N6 — not claimed.** Cancellation of the selected 2/3 pair relative to all other original cells and both physical ends: the full marked standard-pair identification after N4d + N5. N3 keeps ALL other cells. Then iteration, local finiteness and end control for the proper product, and the original theorem.

## Discipline

- No push.
- No foreign file edited.
- No model or session started.
- The N1/N2/N3 freezes are unchanged.
- No singleton, meridian, isotopy, cancellation or product conclusion is claimed.
