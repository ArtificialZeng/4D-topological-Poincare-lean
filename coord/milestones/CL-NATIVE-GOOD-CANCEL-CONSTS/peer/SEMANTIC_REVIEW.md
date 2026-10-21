# NativeGood fourteen-field milestone — semantic peer review

**PASS within the stated local scope.** The two Claude proof modules prove the unchanged complete native Good target on the same supplied canonical cone, same original capped cylinder, same original gradient strip and flow, and internally chosen final full constants. I found no missing reference field, altered quantifier, successful-target premise, or circular Good dependency in this assembly.

The fixed proof candidate is `ebb4c70ef875bb84f76cd5f00d29768c45d14447` (coordinator-provided commit identity; no Git command was run). The full producer is `Poincare4D.NativeRelativeCriticalSwap.GoodCancelConsts.nativeGoodCancelConstsTarget_holds`. The target source hash is `87b1897eb3e5566cdae3e79b8be214671a4b22bb2142f804b883d64dcc8dd5e9`; the main and numeric source hashes are respectively `d052c0974f4458c555ad2b6cc5501fd129b87797b07ffb84b5d5cea1bbfca7ec` and `3ce8cc16a0b58c23abd8aaa49d637a664305fa1bcce8606a7563192b57df5207`. These selected source identities match the actual author receipts. I did not rebuild or scan the old proof bank.

## Exact scope and reviewer independence

I am not the author of `NativeGoodCancelConsts.lean`, `NativeGoodWidthNumeric.lean`, or the full Good target. This is a separate read-only semantic review of that new complete assembly, its numeric helper, the reference definition, and the precise direct supplier interfaces. I previously contributed upstream native axis/cone and canonical-constant producers, compact-slab and q-axis work, the middle-tube-basin recovery, and preparation of supplier targets/specifications including DS195. Thus I am independent of the reviewed Claude implementation, but not an independent author of every ancestor in its dependency closure. Those upstream contributions are not re-certified as independently reviewed by this report. Human expert review is **NOT_REVIEWED**.

The only new files written are this report and its companion JSON in the dedicated peer scope. No proof, dependency, state, Git, UI, model session or build artifact was modified; no compiler was run for this review.

## Literal target and original-data prerequisites

The target in [NativeGoodCancelConstsTarget.lean](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_good_cancel_consts/source/NativeGoodCancelConstsTarget.lean:109) quantifies over the actual `P`, its original open subset `U`, `W = CappedCylinder (U : Set P)`, `g`, endpoints `a,b`, the exact two-critical strip `D : GradientLikeStrip fiveModel g a b {p,q}` and `F : RelativeGradientFlow D`. The remaining mathematical inputs are smoothness of `g`, the literal membership proofs `hp,hq`, positive `ε`, `F.nativeGoodPairAt ε p q hp hq`, the raw bounds `r₀² < 2ε` and `8ε < rm²` for each critical chart, the raw height gap `g p + 2ε < g q`, and the same supplied `C : CanonicalBufferCone D F hp hq ε`. `T2Space P` and the original native manifold structures are explicit typeclass prerequisites.

The conclusion is exactly

```lean
∃ K : NativeFullCancelConsts C.data C.σ ε,
  Nonempty (NativeGood C K hg hε hchart hlt)
```

It accepts no successful full-constant record, Good record, sign radius, carrier-avoidance family, escape time, positive ζ minimum, or already successful hcone/hdB. This is the approved same-`C` local producer: it does not remove the explicit canonical-cone input. The alias `parameters C K ...` at target lines34–40 is literally `canonicalFieldParameters ... ⟨C,K⟩`, rather than an unrelated field or space.

## Field-by-field reference fidelity

The reference is [CancelGood.lean](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Cancellation/Flow/CancelGood.lean:49), lines49–96. Native `νm` (target43–46) is the literal square root of `δ′²(2ν+δ′²)/(2ν−η)` with native `ν = ε₂` and `η = bufferEta`. Native `νMax` (target49–55) is the reference's `ν`, namely `sqrt(νm²+τ²uB²+2δ²)`. Reference `b₀` is exactly `τ²/4` by `CancelFlow.lean:1361`.

| Reference field | Native record and producer check |
|---|---|
| `δ''` (77) | Same real datum. Main67 internally chooses `min (min r₁ rL) (sqrt ε/2)`. |
| `hδ'δ''` (78) | Same strict `K.δ' < δ''`; main90 transports the chosen width using the final literal δ′ equality. |
| `hδ''ε` (79) | Same strict square bound, proved at main72–75 from that positive minimum. |
| `hHσ` (80–81) | Same `‖v‖²<ε`, actual flowed sheet in the original p-chart image of `N²<3ε`, and positive actual p-axis component. Main92 restricts the actual DS192 family to `δ''≤r₁`. |
| `hLσ` (82–83) | Same strict axial-defect differential against the actual transverse field at the actual sheet coordinate, for every nonzero small `v`. Main93 restricts DS195 to `δ''≤rL`. |
| `hδ'8` (84) | Same `8δ′²≤ε`, transported to final K at main94. |
| `hζmin` (85–86) | Same full closed radial annulus, `τ²/4≤axialDefect`, actual oriented tube and `2δ≤‖ζ‖`. The final record has **no** `‖ζ‖≤δ′` premise. |
| `hδq` (87) | Same literal strict `4δ² < 3ε−(1+2τ²)uB²−2νm²`. |
| `ρ₁` (88) | Internally produced real radius, not a premise. |
| `T₂` (89) | Internally produced real time for the original F-flow, not a premise. |
| `hρ₁` (90) | Same strict positivity. |
| `hT₂` (91) | Same nonnegative time. |
| `harm` (92–95) | Same actual q normal-form level `gq−ε`, opposite sign `σ*uq<0`, literal `4(‖negPart‖²*‖posPart‖²)≤ρ₁⁴`, avoidance for **all** `s∈Icc 0 T₂`, and strict endpoint height `<a`. The avoided set is the entire actual carrier. |
| `hδarm` (96) | Exactly `16*K.δ²*(νMax C K ...)^2≤ρ₁⁴`; no coefficient or square was dropped. |

The native differential uses `transitionAxial` and `axialL`, which are the actual Euclidean L2 dot/axial formulas; [NativeCancelHdBTarget.lean](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_cancel_hdB_spec/source/NativeCancelHdBTarget.lean:30) is the literal reference `axialDefectDeriv`. The native `pChartZ` at [NativeLevelTransitionTarget.lean](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_cancel_level_transition/source/NativeLevelTransitionTarget.lean:73) is the actual chart-inverse manifold derivative applied to the actual transverse field, matching reference `CancelField.lean:1027–1028`. The latter field is the actual derivative of the explicit level deformation, not a field selected to satisfy hLσ.

The native sheet at `NativeLevelTransitionTarget.lean:31–47` is formed from the same `C.data.u₀`, its actual pure negative part, the level factor `sqrt(2ν+‖v‖²)/sqrt(2ν)`, the actual F-flow time `c₂−c₁`, and the actual p-chart inverse. This is the reference sheet/flowedSheet/pSheetCoordinates construction (`CancelField.lean:2020–2021,2135–2138`) expressed using the selected pure vector already stored in C. DS195 explicitly proves its orientation from `C.sigma_forward` and identifies `ζ(H v)=v`; it does not assume the desired sign family.

## Internally produced constants and geometric families

[Main55–102](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_good_cancel_consts/source/NativeGoodCancelConsts.lean:55) instantiates every supplier with the same `D,F,g,hp,hq,ε,C`.

1. DS192 returns `r₁>0` and the hHσ family. DS195 returns `rL>0` and the hLσ family. Neither interface depends on a full-constants record or Good.
2. The actual whole-carrier supplier returns `rC>0` such that **every** full record on this same C with `δ′≤rC` has its own uniform opposite-arm radius/time/family. This is an output before choosing K, rather than an assumed avoidant carrier.
3. The numeric module at86–112 calls the actual DS194 arbitrary-small full-constants producer at
   `R = min δ'' (min rC (min (sqrt ε/4) (sqrt G6)))`.
   All ceilings are positive from raw hypotheses. `G6` is positive because `r_q₀²<2ε`, `ν=upperEps` and the literal buffer bound imply `2ν−η>0`. DS194 constructs new full constants at the selected δ′ using genuine hdB and a newly selected normalized cone; it does not merely relabel an arbitrary older K's width.
4. The selected `K₁` therefore has `δ′<δ''`, `δ′≤rC`, `δ′²≤ε/16`, `8δ′²≤ε`, and the G6 bound. The main proof then obtains the actual `mζ>0` for `⟨C,K₁⟩` and the actual `(ρ₁,T₂,harm₁)` for K₁. It retains the supplied `hT₂`.
5. The final numeric shrink at320–409 uses
   `δ = min (min K₁.δ (m/2)) (min (sqrt R6/4) (ρ₁²/(4*νMax₁)))`, with `R6=21(2ε−r_q₀²)/64`.
   This is strictly positive and no greater than K₁.δ. The existing full-constant δ-shrink retains the same δ′ and τ, reuses hdB at the unchanged width, and proves the new normalized-cone implication by monotonicity of its antecedent. It never shrinks δ′ while retaining an obsolete ζ conclusion.

Three potential gaps are genuinely discharged in the new numeric source:

- **Unrestricted hζmin:** lines369–379 split on `‖ζ‖≤K₁.δ′`. In that case the actual positive minimum and `δ≤m/2` give `2δ≤‖ζ‖`. Otherwise `2δ≤2K₁.δ<K₁.δ′<‖ζ‖`. The oriented tube, ζ and τ are definitionally independent of the final δ shrink, so the hypotheses belong to the same geometric set.
- **Entire actual carrier:** lines216–257 identify p/q support sets and the middle closed tube by literal definitions, prove p/q support monotonicity in positive δ, keep the middle tube fixed through δ′, and conclude the complete carrier inclusion. The carrier is literally `(χp '' pK ∪ χq '' qK) ∪ middle.carrier` at `NativeCancelFieldAssembly.lean:73–77`, matching reference `perturbationSupportRegion` at `CancelField.lean:1354–1355`. Lines388–391 transfer whole-carrier harm along that inclusion.
- **The final numeric inequalities:** `g6_arith` at163–183 and `hδq_of_bounds` at301–314 use only the produced width bounds, raw chart/buffer identities and `K.hτ1`. Lines392–409 prove `νMax_final²≤νMax₁²` and combine it with `δ≤ρ₁²/(4νMax₁)` to obtain the exact reference `hδarm`.

## Direct supplier closure and absence of a Good cycle

The inspected public interfaces are DS192 `nativeSheetNeighborhoodTarget_proof` (commit `614953d10e6ca647daf4820cc9a2190302ca058f`), DS195 `nativeSheetDefectSignTarget_proof` (`4b4d75c81a2c85f4596d8c03d4e7c4c7d426978e`), Claude `nativeOtherArmSupportEscapeTarget_holds` (`ad95199395aca76214ecc8d6b1992b71705304d0`), Claude `nativeCancelZetaLowerBoundTarget_proof` (`e54dcbfbcb45f5c85b87882f12f29ba064cb2781`), and DS194 `nativeSmallFullCancelConstsTarget_proof` (`21b50022e3873ec2978211865128884150e56703`). I checked their exact raw-input statements and relevant terminal use; this review does not repeat every accepted ancestor's proof.

The support-escape supplier at `NativeOtherArmSupportEscape.lean:188–253` invokes the actual middle-tube basin family and original good-pair opposite-arm finite escape. It excludes the middle carrier by that basin, excludes p support by original p-ball avoidance, excludes q support by its strictly higher original g-level, then produces the uniform robust sheet family around the actual opposite arm. Hence its `harm₁` is for the entire actual carrier, on the original F-flow and same C arm, before Good is available.

The ζ supplier at `NativeCancelZetaLowerBound.lean:99–207` obtains a true positive minimum on the actual compact carrier-annulus, excludes zero using the actual zero-to-positive-axis geometry, and converts tube membership with `‖ζ‖≤δ′` to carrier membership. It takes no Good, ζ-nonzero or compactness certificate as a premise. Its restricted conclusion is then strengthened by the final shrink as described above.

The selected imports and calls are directed from raw canonical/transition/axis/basin geometry to sheet radii, small full constants, mζ and old-flow harm, then the final shrink and Good assembly. Neither the supplier targets nor the final full-constant δ-shrink take the desired `NativeGood` object as input. The two conditional family inputs of `exists_final_shrink` are real intermediate outputs discharged at main81–86; they are not extra inputs to the final producer.

## Compilation evidence and limits

I read the source-bound author receipts `NativeGoodWidthNumeric-005.json`, `NativeGoodCancelConsts-002.json`, `GateNGCC-001.json` and `RECEIPT-NGCC.md`, plus the gate source/output. They record actual official Lean4.35.0 exit0. The selected current source hashes match those receipts and the frozen original target snapshot. `GateNGCC-001.log` reports main2 + numeric27 + target37 = **ALL66**, including private/generated declarations, with only `propext`, `Classical.choice`, `Quot.sound`. The gate throws on owned axioms, unsafe, partial and implementedBy declarations; the original target is printed and a literal exact-target example compiles. No new compilation claim is made by this read-only peer review. The initial preparation READY file is historical; the current proof evidence is the fixed candidate and the actual source-bound main/gate receipts.

The result is the complete local reference-shaped Good record from the stated raw prerequisites and same C. This review does not assert new-field all-point escape, 0/1 cancellation, DET or a product, and makes no assessment of the global theorem. No semantic defect was found within the reviewed scope.
