# CL-W11-ACTUAL-COMMON-LEVEL — report

- **Lane.** Claude proof engineer, contract `0158acbfb` (`coord/lead/tasks/CL-W11-ACTUAL-COMMON-LEVEL/TASK.md`).
  Worktree `claude-q`, branch `agent/claude-q`; only the exclusive new scope `research/git_claude/actual_common_level_pair/` was written.
- **Mathematical source.** Standard Morse normal charts and regular-level flow transport, as used in Freedman 1982 §10. This scope gives the actual geometric placement of the index-2 belt sphere and the index-3 attaching sphere of an ADJACENT pair in one actual regular level.

## Existing suppliers consumed (not reproved)

- `Poincare4D.FramedSphereTransport.exists_original_morse_framed_band_transport` (codex `actual_framed_sphere_transport`, ALL102). It provides one actual smooth band transport for all original charts of both indices, with:
  - smooth closed-embedded `S²` maps;
  - quotient normal frames;
  - whole normal-tube diffeomorphisms, with their apply, end, original-coordinate inverse and zero-section laws.
- `Poincare4D.RegularMorseSphereLevels.shrink` / `gapRadius` / `gapChart` with `gapChart_sphere_levels` and `gapChart_half_gap` (codex `actual_regular_morse_sphere_levels`). These form the existing chart restrict/shrink API.
- `Poincare4D.RegularLevelSmoothTransport.originalRegularBand`. It turns the original end formulas into three-stratum band regularity.

## Inputs (raw original data only)

The inputs are:
- `A : OriginalMorseData U g f₀ f₁`;
- `D₂ : MorseChart 5 2 … c₂ fiveModel g` and `D₃ : MorseChart 5 3 … c₃ fiveModel g`;
- `G : AdjacentGap U g f₀ f₁ c₂ c₃`.

`AdjacentGap` says:
- `c₂ < c₃`;
- no native critical point of `g` has a value in `Ioo c₂ c₃`;
- no critical point of `f₀` or `f₁` has a value in `Ioo c₂ c₃`.

These gap hypotheses are substantive normalization outputs that must still be supplied globally; they are named, not hidden. No shrunk chart, band, flow, sphere, rank, frame or tube is an input.

## Frozen target

`source/ActualCommonLevelPairTarget.lean`, frozen at `d2484107c` (`TARGET_FREEZE.sha256` `6abd11ed…`):
- Target001 exit 0, under the framed-transport environment;
- Target002 exit 0, the same source under the final union environment (see below).

## Proved (`source/ActualCommonLevelPair.lean`)

### CP1 — `cp1Target_holds`

The shrunk charts are `D₂' = gapChart D₂ (c₃−c₂)` and `D₃' = gapChart D₃ (c₃−c₂)`.

**Charts.**
- They have the SAME `χ` and centre `p` as the originals.
- Radii: `R = smoothRadius = gapRadius D (c₃−c₂) = min D.R (min D.smoothRadius (min 1 (c₃−c₂)))/2`, and `ε = R²/4`.
- The radii are positive and `≤` the old `R` and `smoothRadius`, so nothing is enlarged. They are also `≤ 1` and `≤ c₃−c₂`.
- The old whole cells are NOT claimed preserved; the handle is newly smaller.

**Normal form.** For every `y` with `morseNorm y ≤ D'.R`:
- `morseNorm y ≤ D.R`;
- `D'.χ y = D.χ y`;
- `y ∈ D.χ.source`;
- `g (D.χ y) = morseNormalForm c y`.

**Source energies and band.**
- `handleRadius D₂' = gapRadius D₂ (c₃−c₂)/4` and `handleHeight D₃' = gapRadius D₃ (c₃−c₂)²/16`.
- The actual source energies satisfy `c₂ < c₂+handleRadius(D₂')²/2 < m < c₃−handleHeight(D₃') < c₃`, where `m = (c₂+c₃)/2`.
- The band `[a, b]` has `a = c₂+handleRadius(D₂')²/2` and `b = c₃−handleHeight(D₃')`. So `Icc a b ⊆ Ioo c₂ c₃`, and `m ∈ Ioo a b`.

### CP2 — `cp2Target_holds` (with `[T2Space P]`, which the supplier's closed-embedding transport requires)

**Band regularity.** Three-stratum regularity on `Icc a b` is derived from `AdjacentGap` and the band inclusion:
- native: `∀ x, g x ∈ Icc a b → ¬crit`;
- bottom end: `fun x : P => g (bottom U x)`;
- top end: `fun x : U => g (top U x)`.

The end strata use the original end formulas through `originalRegularBand`.

**One transport.** The supplier produces ONE `B : SmoothTransportFamily U g A.smooth a b R`, which serves both literal shrunk charts at the SAME level `m`:
- `HasBandBeltFramedTransport B D₂' hs₂ m hm`;
- `HasBandAttachingFramedTransport B D₃' hs₃ m hm`.

These give:
- smooth closed-embedded `S²` maps into `FullLevel U g m`;
- actual quotient normal frames;
- whole product-tube diffeomorphisms;
- whole zero-section identities.

**Tube identities.** For each tube:
- `apply`: the value is `B.maps` of the SAME original tube point;
- both physical-end membership equivalences;
- the original-coordinate inverse.

The same `g`, `W` (`CappedCylinder U`), `f₀` and `f₁` are used throughout, with no `Boundaryless` on `W`.

### CP3 — `cp3Target_holds` (with `[T2Space P]`, `[SecondCountableTopology P]`)

The target is frozen separately at `4cd75e9f9` (`ActualCommonLevelComponentTarget`, hash `242f9a28…`). It applies to
the SAME kind of single `B` as CP2, and restates CP2's two `HasBand…FramedTransport` facts for that `B`. The proof
(`source/ActualCommonLevelComponent.lean`) gives:

- **Component environment.** `ComponentEnvironment U g m v₀` holds in the ORIGINAL literal level. The chosen resident
  is `v₀ = bandBeltSphere … spherePoint3` on the actual belt sphere. The proof uses codex-3
  `actualDETComponentTarget_holds` (`6985f7782`), whose regularity at `m` comes from the SAME band. The component map
  is `componentLift` into `LevelComponent U g m v₀ = connectedComponent v₀`; it is not an ambient copy.
- **Belt lift.** The actual belt sphere is a closed embedding into that component, with values literally
  `bandBeltSphere`.
- **Attaching lift.** The actual attaching sphere is a closed embedding into the SAME component, with values literally
  `bandAttachingSphere`, whenever the two actual spheres meet at a point `β₀ u = α₀ v`. Membership is DERIVED from
  connectedness of `S²` and that meeting point; it is not assumed.
- **Corner chart.** At an actual meeting with `MeetTransverseAt` stated on the ACTUAL maps, the existing
  `exists_actual_band_corner_chart` gives an `ActualCornerChart` for the SAME tubes `T₂`, `T₃` and zero slices. The
  belt zero slice equals `bandBeltSphere` by the supplier's zero-section law. The chart is re-centred at the meeting
  point. In it:
  - first coordinate `0` ⟺ the point is on the actual belt sphere;
  - second coordinate `0` ⟺ the point is on the actual attaching sphere;
  - inside the chart source, the two actual spheres meet ONLY at the meeting point, by chart injectivity.

  No corner chart is assumed.

CP3 does NOT prove that the actual spheres meet at all, or meet exactly once: global single incidence is the
Whitney/DET obligation. It also does not prove full M1 for all handle stages.

## Environment

`environment/environment.json` lists, in order:
1. own objects;
2. codex-3 `actual_det_level_component/objects` (the `LevelComponent` API, `6985f7782`; this is for CP3);
3. the exact LEAN_PATH of codex `actual_transverse_sphere_corner_chart`, which is a superset of the `actual_framed_sphere_transport` path.

Checked before switching: every non-audit module resolves to byte-identical oleans as under the framed, corner and DET environments. Only the stray `Audit`/`Check`/`TypePrint`/`AuditCP2` names differ, and none of them is imported.

## Receipts

| step | result |
|---|---|
| ActualCommonLevelPairTarget-001 | exit 0 (framed env), frozen `d2484107c` |
| ActualCommonLevelPairTarget-002 | exit 0 (union env), freeze hash unchanged |
| ActualCommonLevelPair-001 | exit 0, kept: one unused-instance linter warning on `cp1Target_holds` |
| ActualCommonLevelPair-002 | exit 0, clean log; std3 |
| GateACL-001 | exit 0: owned 5 + target 19 = COUNT 24, std3/safety; three expanded raw consumers |
| ActualCommonLevelComponentTarget-001 | exit 0, frozen `4cd75e9f9` |
| ActualCommonLevelComponent-001 | exit 0, clean log; std3 |
| GateACL-002 | exit 0: Pair 5 + PairTarget 19 + Component 9 + ComponentTarget 11 = COUNT 44, std3/safety; five expanded raw consumers |

## Honest scope

This closes the bounded geometric placement producer for the stated ADJACENT pair (CP1–CP2), and exposes it in the original level component with the existing corner chart at actual transverse meetings (CP3): actual `g`-level spheres from shrunk original charts, in one actual regular level, with full framed tubes from one transport. It does not cover:
- **Gap hypotheses.** The global gap hypotheses (`AdjacentGap`) are inputs.
- **Compatibility.** Compatibility with the original `CommonCrossing.homeo` cell copies is separate.
- **M3.** The M3 marked two-thick-handle realization is separate.
- **Incidence and cancellation.** One-intersection geometry (Whitney/DET) is not established, and neither is actual cancellation.
