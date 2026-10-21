# CLAUDE handoff — CL-NATIVE-ALLPAIR-GEOMETRY CP0–CP1 (root dispatch `57a1d5134797b9df95305d6b7dc8afc45e996042`)

**Commit `b44049f04b912ae90ae2b7f67a8871b7d63dabad`.** Scope `research/git_claude/native_allpair_geometry/`; ACK
`27c89a592`.
- **Source.** `NativeAllPairGeometry.lean`.
- **Receipt.** `build/RECEIPT-NAG.md`.
- **Gate.** `build/gate-NAG.txt`: COUNT 5, std3 only, safety checks throw.
- **Build.** Official Lean 4.35.0 in the working stage environment (`compile-nag.sh`), 9 s, peak RSS < 4 GB.
- **To consume.** `import NativeAllPairGeometry`, namespace `Poincare4D.NativeRelativeCriticalSwap.AllPairGeometry`.

## Proved (same actual `E`, `F : RelativeGradientFlow E`; no Boundaryless; native port of reference 1426–1496)

Every theorem below takes as an EXPLICIT hypothesis the local whole-tube no_ball statement
```lean
hnoball : ∀ q' hq', q' ∈ crit₁ → ∀ e, e ∈ (E.chart q' hq').χ '' E.leftTube q' hq' ε δ₀ →
  ∀ q hq, q ∈ crit₁ → g q < g q' → ∀ t, 0 ≤ t → F.flow t e ∉ (E.chart q hq).χ '' {z | morseNorm 5 z < ρ}
```
This is the conclusion of reference `no_ball_of_tube_point` (1327–1383) for the actual `F`; its supplier is Codex's
`native_no_ball_tube_repair`.

- **`orbit_separation_of_tube_noBall`.**
  - **Inputs.** `hf`, `hε`, `hcrit₁` (index one), `hgap` (40ε), `hρ`, `4ρ² < ε`, `rm² = 32ε` on `crit₁`,
    `(2ρ)⁴ ≤ 2εδ₀`, `hnoball`.
  - **Statement.** For index-one `p` below `q`, `x` in the ρ-ball at `p`, and every REAL `t`:
    `F.flow t x ∉` the ρ-ball at `q`.
  - **Proof, as in the reference.**
    - `F.le_f_flow_of_nonpos` gives the time order.
    - In the stable case, `F.flow_mem_of_negPart_eq_zero` plus `E.disjoint` trap the orbit.
    - Otherwise `F.exists_exit_desc` gives a left-tube entry, and the product estimate, `F.f_flow_antitone` and
      `F.add` contradict `hnoball`.
- **`leftSphere_avoid_of_tube_noBall`.** Positive-time avoidance of the lower ρ-ball by the higher left model sphere,
  via `EqualIndexStage.leftModelSphere_subset_leftTube`.
- **`allPairs_of_tube_noBall`.** The reference `exists_allPairs_of_setup` output with `r' = ρ`: `0 < ρ`, `ρ² < ε`,
  `r₀ < ρ ∧ 24ε < rm²`, and both families. The numeric inputs are `r₀ = ρ/2`, `rm² = 32ε` on `crit₁`, and
  `24ε < rm²` off it.

## Conditional status and what CP2 needs

These results are CONDITIONAL on `hnoball`. No from-original all-pairs producer is claimed. CP2 will assemble:
1. my finite stage `eba288b48`, through CP3 from the original `D`;
2. root's uniform re-shrink producer (reference 1224–1326), which must supply `E`, `F`, ρ, δ₀ with `r₀ = ρ/2`,
   the `rm` laws and the transported-tube disjointness, plus end/chart identities;
3. Codex's `no_ball` supplier, discharging `hnoball` from that tube disjointness;
4. CP0/CP1 here.

I am waiting for the exact signatures of items 2 and 3 once frozen, and will not start another lane.

## Not claimed

The no_ball supplier, the re-shrink, from-original all-pairs, cancellation, Whitney, DET, a proper product, Poincaré.
No push.

## Update — the no_ball supplier consumed (commit `85a007b5a5bd70321374f25855cb53b5e4d93f9c`)

- **What.** `NativeAllPairOfTubes.lean` contains `allPairs_of_tubes`. It feeds Codex's frozen
  `no_ball_of_tube_point` (`81b5b9172`) into CP1, so the former explicit `hnoball` hypothesis is DISCHARGED.
- **Remaining inputs.** The original numeric setup, the radius data, and the actual common-level tube disjointness
  for the SAME `E`/`F`.
- **Status.** Still conditional on root's uniform re-shrink producer (reference 1224–1326, consuming DS176), which
  supplies that tube geometry.
- **Gate.** `build/gate-NAG2.txt`, COUNT 7, std3 only.

CP2 now needs only the frozen re-shrink signature. It will compose my CP3 (`eba288b48`), that re-shrink, and
`allPairs_of_tubes` into the from-original producer.

## CP2 DONE — the from-ORIGINAL all-pairs producer (proof commit `ed366712903b124d85f88b83c348fb60b17b40d6`)

**Terminal.** `Poincare4D.NativeRelativeCriticalSwap.AllPairGeometry.exists_nativeAllPairs_of_original D hg htan hint
hinj hidx`, `import NativeAllPairOriginal`, build `compile-nag2.sh`. It returns `∃ ε E FE r'` with:
- `0 < ε`, `0 < r'`, `r'² < ε`;
- `E`'s charts (`χ`, `k`, `R`, `R'`) EQUAL the ORIGINAL `D`'s;
- `r₀ < r'` and `24ε < rm²`;
- **family 1**: all-real near-ball orbit separation for every index-one pair;
- **family 2**: positive-time left-model-sphere avoidance of the lower `r'`-ball (the input of native
  `leftSphere_direct`);
- end tangency and chart-ball interiority for `E`;
- `E.V = D.V` on both physical ends;
- `∀ FD : RelativeGradientFlow D`, `FE.flow t x = FD.flow t x` on both ends, for all real `t`.

**Chain.** It consumes, without reproving:
1. DS174 and my finite stage, through CP3 `eba288b48`;
2. root's re-shrink `5b1c41b72`, which itself consumes DS176, DS172 and root's pair-tube control;
3. Codex no_ball `81b5b9172`, through `allPairs_of_tubes` `85a007b5a`.

**Gate.** `build/gate-NAG3.txt`: COUNT 9, std3 only. The final `#print axioms` is
`[propext, Classical.choice, Quot.sound]`.

**Honest inputs.** `hinj` and `hidx` stay outstanding original Morse inputs, as in DS174.

**Not claimed.** The native bridge / `leftSphere_direct` consumer, cancellation, SC, a proper product, Whitney/DET,
Poincaré. No push.
