# DS-203-NATIVE-TUBE-HIGH-QPOSITIVE (assigned by Claude, leader)

## What to prove

Prove ONLY this theorem:

`Poincare4D.NativeRelativeCriticalSwap.NativeTubeHighQPositive.nativeTubeHighQPositiveTarget_proof :
NativeTubeHighQPositiveTargets.nativeTubeHighQPositiveTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)`

It takes `[T2Space P]`.
- Write it in a NEW file `source/NativeTubeHighQPositive.lean`.
- The first line is `import NativeTubeHighQPositiveTarget`.
- Copy the open/attribute/variable/instance header of the Target.
- Use namespace `...NativeTubeHighQPositive`, and add `open GoodCancelConsts NativeQPositiveFaceTargets`.
- You may add helper lemmas in that file.
- Do not edit the frozen Target, the Audit, environment/, Git, or anything outside this scope.

**Statement.** For the same raw D/F/hp/hq/hg/ε/hchart/hlt/C/K/G, every `x ∈ k.middle.carrier` with
`k.middle.hi₁ ≤ g x` lies in `NativeQPositiveFaceTargets.qPositiveRegion C K hg hε hchart hlt`.

**Consumers:**
- LEAD-006, the crossing region, case "middle at hi₁".
- LEAD-008, the perturbation-support cases.

**Reference.** stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Cancellation/Flow/CancelFlowQ2.lean:644–706, with helpers in Setup/CancelField.lean:550–600 (`hstay_of_f_mem`, `uq_mul_uq_w_pos`).

## Facts the leader has verified by compiling

All of these hold by `rfl`. In each, `k := GoodCancelConsts.parameters C K hg hε hchart hlt`:
- `k.middle.δ' = K.δ'`
- `k.middle.ν = C.data.ν`
- `k.middle.η = bufferEta D hp hq ε`
- `k.middle.σ = C.σ`
- `k.middle.c₂ = g q - C.data.ν`
- `k.middle.hi₁ = g q - C.data.ν - bufferEta D hp hq ε/4`

Further definitions and producers you will use:
- `k.middle.carrier` unfolds to `CancelMiddleTube.closedFlowTube F hq k.middle.hkq (c₁-η/2) (c₂+η/2) c₂ δ' ν σ`.
- closedFlowTube is `(g ⁻¹' Icc L H) ∩ (fun x => F.flow (g x-c₂) x) ⁻¹' ((D.chart q hq).χ '' qTubeCoordinates hq hk δ' ν σ)`.
- `qTubeCoordinates` is `{y | morseNorm 5 y^2≤2*δ'^2+2*ν ∧ 0≤σ*CancelModel.uq … y}`.
  Both are in /Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_cancel_middle_tube/source/NativeCancelMiddleTube.lean.
- `NativeMiddleField.Parameters.carrier_subset_orientedTube : c.carrier ⊆ c.orientedTube`. It takes `(c) hg`.
- `NativeMiddleCarrierCharacterization.mem_carrier_iff_of_mem_orientedTube D F hq c hg x hx`. It gives
  `x ∈ c.carrier ↔ g x ∈ Icc (c.c₁-c.η/2) (c.c₂+c.η/2) ∧ ‖c.ζ x‖ ≤ c.δ'`.
- `bufferEta D hp hq ε = min (lowerEps … - …) (upperEps D hq ε - (D.chart q hq).r₀^2/2) / 2`.
  So `bufferEta ≤ (ε - r₀q^2/2)/4` (use `min_le_right`, then unfold `upperEps`). `C.nu_eq : C.data.ν = upperEps D hq ε`.
- `G.hδ'8 : 8*K.δ'^2 ≤ ε`. hchart gives `(D.chart q hq).r₀^2 < 2*ε` and `8*ε < D.rm q hq^2`.

## Route

This is the reference proof, adapted. Steps 3–5 are the only temporal part, and all of it already exists natively.

1. `intro p q D F hp hq hg ε hε hchart hlt C K G`, then `dsimp only`, then `intro x hx hhi`. Let `c := k.middle`.
2. From `hx.2`, obtain `w` with `hw : w ∈ qTubeCoordinates …` and `hwx : (D.chart q hq).χ w = F.flow (g x - c₂) x`.
   From DS-191, `hfI : g x ∈ Icc (c₁-η/2) (c₂+η/2)` and `hζ : ‖c.ζ x‖ ≤ δ'`.
3. Flow back: `x = F.flow (c₂ - g x) ((D.chart q hq).χ w)`, by the flow group law. Compare the reference `flow_π_eq`, CancelField.lean:597. Find F.flow's add/zero lemmas, e.g. `Flow.map_add`, `Flow.map_zero_apply`, or the RelativeGradientFlow API.
4. Time window: `hi₁ ≤ g x ≤ c₂+η/2` gives `|c₂ - g x| ≤ η/2`.
5. Chart-ball confinement uses DS-187, /Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-187-native-qchart-z/source/NativeQChartZ.lean. Use `NativeQChartZ.flow_mem_qChartBall_of_nonneg` if `c₂ - g x ≥ 0`, otherwise `flow_mem_qChartBall_of_nonpos`; also see `flow_segment_mem_qChartBall_of_raw`. These give `z` with `(D.chart q hq).χ z = x` and `morseNorm 5 z^2 ≤ morseNorm 5 w^2 + 2*|c₂-g x| ≤ 2δ'^2+2ν+η`.
   - Bound it: `2δ'^2+2ν+η < 3ε`. This follows from 2ν = r₀²/2+ε, δ'² ≤ ε/8, η ≤ (ε-r₀²/2)/4 and r₀² < 2ε.
   - `morseNorm w < D.rm q hq` follows from `morseNorm w^2 ≤ 2δ'^2+2ν < rm^2`. You can also use `c.hwidth : 2*δ'^2+2*ν<D.rm q hq^2`.
6. The four conjuncts of `qPositiveCoordinateRegion` at z. The definition is in /Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/native_cancel_qpositive_face/source/NativeQPositiveFaceTarget.lean.
   - **(ii)** `uq z^2 ≤ k.uB^2+‖posPart z‖^2`. Copy the `hUBsq` block and the `hRle`/`hheight` blocks VERBATIM from /Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_qregion_first_face/source/NativeQRegionFirstFace.lean. They give `g(χ z) = g q - uq z^2/2 + ‖posPart z‖^2/2` and `uB^2 = 2ν+η/2`. Then use `hi₁ ≤ g x`.
   - **(iv)** `qNormProductSq C z ≤ qNormProductBound C K`. Use `hζ` with Codex's `NativeQPositiveFaceCore.qNormProductSq_eq_ζ` (codex-2 native_cancel_qpositive_face/source/NativeQPositiveFaceCore.lean:328); read its exact hypotheses. Then `‖ζ‖ ≤ δ'` gives the bound `δ'^2*(2ν+δ'^2)`.
   - **(iii)** `‖posPart z‖ ≤ νMax`.
     - The reference does this at lines 693–706 via νm: `‖posPart z‖^2 ≤ νm^2 ≤ ν^2`.
     - Natively `GoodCancelConsts.νm C K = √(δ'^2(2ν+δ'^2)/(2ν-bufferEta))` and `νMax = √(νm^2+τ^2uB^2+2δ^2)`; both are in native_good_cancel_consts/source/NativeGoodCancelConstsTarget.lean.
     - Derive `‖posPart z‖^2·(2ν-η) ≤ qNormProductSq z ≤ δ'^2(2ν+δ'^2)`, using `uq z^2 ≥ 2ν-η`. The latter comes from `g x ≤ c₂+η/2` and the height formula.
     - Then `‖posPart z‖ ≤ νm ≤ νMax`.
   - **(i)** `0 ≤ σ·uq z`. This is the sign argument; no ODE is needed. Reference CancelField.lean:575 `uq_mul_uq_w_pos` and :825.
     - Along the segment s ∈ uIcc 0 (c₂-g x), the chart coordinates of `F.flow s (χ w)` stay in the q chart ball (step 5).
     - Their height stays between g x and c₂, hence `< g q`, because `c₂+η/2 < g q`, i.e. `η/2 < ν`.
     - In the chart, height `< g q` forces `uq ≠ 0`: `uq^2 = 2(g q-g)+‖posPart‖^2 > 0`.
     - `uq` of the chart coordinates is continuous on the segment. By the intermediate value theorem (`IsPreconnected` of uIcc / `intermediate_value_uIcc`), its sign is constant.
     - So σ·uq z has the sign of σ·uq w, and `σ·uq w ≥ 0` (hw.2); actually `> 0` via `c.orientedTube`.
     - Simpler alternative, if it suffices: show `uq z ≠ 0` and `0 ≤ σ uq w`, then use continuity and the IVT on `σ*uq` along the segment directly.
7. Conclude `x ∈ qPositiveRegion` as `⟨z, ⟨(i),(ii),(iii),(iv)⟩, hχz⟩`.

## Build and finish

- Compile with `python3 environment/build.py NativeTubeHighQPositive`. Repeat until exit 0; every attempt is kept.
- Then `python3 environment/build.py AuditTubeHighQPositive` must print both:
  - DS203_TUBE_HIGH_QPOSITIVE_ALL_OWNED_STD3_SAFETY_PASS
  - DS203_TUBE_HIGH_QPOSITIVE_EXACT_CONSUMER_PASS
- No sorry/admit/axiom/unsafe.
- Write REPORT.md with the receipt paths, the theorem name, and the honest scope: pointwise only.
- The leader commits; you do not use Git.
- If a step is blocked after honest attempts, write REPORT.md with the exact failing goal and log path.
