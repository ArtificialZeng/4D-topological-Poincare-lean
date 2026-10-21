# CLAUDE handoff — CL-NATIVE-EQUAL-INDEX CP0–CP2 (root dispatch `0210928e3`)

- **Commits.** ACK `89ddaa63b`; source and receipts `b37b1d9cb` (branch `agent/claude`, scope
  `research/git_claude/native_equal_index/`).
- **Receipt.** `build/RECEIPT-NE.md`.
- **Gate.** `build/gate-NE.txt`: COUNT 26 (`NativeEqualIndexSard` 19, `NativeEqualIndexPosition` 2,
  `NativeEqualIndexEnds` 5), std3 only.
- **Build.** Official Lean 4.35.0 in Codex's frozen native runtime: own `objects/`, then the exact 375-entry
  `LEAN_PATH` of `native_relative_critical_swap/environment.json`. Every frozen source equals its blob at `ff37ddebe`.
- **To consume.** `import NativeEqualIndexEnds`, with `LEAN_PATH = <scope>/objects : <native environment.json
  LEAN_PATH>`. The namespace is `Poincare4D.NativeRelativeCriticalSwap.EqualIndex`, a new sub-namespace: inside it,
  native names win over their Boundaryless `GradientLikeStrip` namesakes, exactly as in the producer.

## Proved (actual `W = CappedCylinder (U:Set P)`, original physical ends, actual `F`; no Boundaryless)

### CP0: `NativeEqualIndexSard.lean`

- **Ports, with provenance.** From reference `EqualIndexPosition.lean` lines 23–93: `exists_avoid_finite`,
  `toE_smul`, `sphereParam_smul` and `sphereParam_index_one`. The reference module is not imported.
- **`sardMap_image_subset_index_one`.** Assume `hk : (D.chart q hq).k = 1`. Then
  `F.sardMap p hq ε c η hp '' F.sardDom p hq ε c η hp ⊆
  {F.sardMap p hq ε c η hp (fun _ => 1), F.sardMap p hq ε c η hp (-fun _ => 1)}`.
  The proof follows the true `sphereParam` equality through the actual `F.landing`.
- **`exists_sard_z_index_one`.** Assume `hkq : (D.chart q hq).k = 1` and `hkp : 1 ≤ (D.chart p hp).k`. Then every
  `ρ > 0` gives `z : EuclideanSpace ℝ (Fin (D.chart p hp).k)` with `‖z‖ < ρ` and
  `z ∉ F.sardMap p hq ε c η hp '' F.sardDom p hq ε c η hp`. The proof is finite avoidance; there is no `hsard`.

### CP1: `NativeEqualIndexPosition.lean`, `exists_native_gradient_generalPosition_index_one`

- **Statement.** The COMPLETE type of the frozen `exists_native_gradient_generalPosition`, with only
  `hidx : morseIndex fiveModel g q < morseIndex fiveModel g p` replaced by `hkq` and `hkp`. So `p` and `q` may both
  have index one.
- **What it keeps.** `p ≠ q`, the critical height order `g p + 8ε < c < g q - ε`, all the radius, corridor,
  smoothness and `hint` inputs, and the physical-end tangency `htan`.
- **Gate check.** The gate compares the two types MECHANICALLY: all 20 prefix binders, the 10 later binders, and
  the full output (`D'`, `F'`, end tangency, chart/`k`/`R`/`R'`, `r₀`, `rm`, both `V` laws, the unchanged higher
  left sphere, disjoint spheres, ALL-REAL-TIME small-ball avoidance, thick-tube disjointness). Each is structurally
  equal, or reducible-defeq where the only differing constants are the two modules' private `fiveIsManifold`
  proofs of the Prop-valued `IsManifold`.
- **Audit.** The proof is the producer's proof verbatim, except that its unique strict-index use (the `hlt` lines
  and the `F.exists_sard_z … hlt …` call) is replaced by CP0; `build/cp1-diff-vs-producer.txt` shows exactly 2
  hunks. No `hidx`, `hlt` or `morseIndex` remains, and no strict-index fact is in scope. Since the proof compiles,
  no downstream lemma hides a strict-index use.

### CP2: `NativeEqualIndexEnds.lean`

- **`end_not_mem_chartBall`.** A point of `range (bottom U) ∪ range (top U)` lies in no
  `(D.chart r hr).χ '' ball 0 R'`. Its inputs are `hint` and `CappedBoundary.boundary_eq_ends`.
- **`flow_eq_on_ends_of_V_eq`.** Given `hV : ∀ x ∈ range (bottom U) ∪ range (top U), D₂.V x = D₁.V x`, any
  `F₁ : RelativeGradientFlow D₁` and `F₂ : RelativeGradientFlow D₂` satisfy
  `F₂.flow t x = F₁.flow t x` for every end point `x` and EVERY real `t`.
  - `F₂.ends` keeps the trajectory on its end.
  - So it is an integral curve of the old field.
  - The native local uniqueness `NativeFlow.integralCurveAt_eventuallyEq`, plus continuity and the connectedness
    of `ℝ`, make the agreement set clopen and nonempty.
- **`exists_native_gradient_generalPosition_both_index_one`.** Inputs `hkq : (D.chart q hq).k = 1` and
  `hkp : (D.chart p hp).k = 1`. The output is the full CP1 output plus
  `∀ x ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)), ∀ t, F'.flow t x = F.flow t x`.
- **`exists_native_gradient_generalPosition_morseIndex_one`.** The same, with `morseIndex fiveModel g q = 1` and
  `morseIndex fiveModel g p = 1` (via `hkidx`).

**The dispatch's question.** Yes: existing local flow uniqueness gives `F' = F` on both physical ends DIRECTLY. The
input is the proved support law `V' = V` off the two chart balls, applied at end points via `hint`. That is a
pointwise equality; tangency is not used for it (control 3 shows that tangency does not typecheck as it).

**Controls (expected failures).**
1. The strict `hidx` at both indices one reduces to `1 < 1`.
2. Finite avoidance in receiving dimension 0 needs `1 ≤ 0`.
3. Tangency is not the end equality.

## Exact next inputs for the finite equal-index stage (reference `EqualIndexPosition.lean`, Boundaryless `D.flow`)

My CP2 one-pair theorem is the native analogue of reference `exists_gradientLike_generalPosition_index_one` (line
326), plus end tangency and end preservation. The reference finite stage does NOT consume line 326.
`stageInv.step` (line 814) calls exactly the following; none of them has a native counterpart in the frozen native
scope (checked by name).

1. **`exists_twist_stage` (line 473).** One twist at `p` separates `p` from ALL `q ∈ Q` at once:
   ```lean
   theorem exists_twist_stage (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (D : GradientLikeStrip I f a b crit)
       {p : M} (hp : p ∈ crit) (hkp : (D.chart p hp).k = 1) (Q : Finset M) (hQ : ∀ q ∈ Q, q ∈ crit)
       (hkQ : ∀ q (hq : q ∈ crit), q ∈ Q → (D.chart q hq).k = 1) {ε c : ℝ} (hε : 0 < ε)
       (hεR : ∀ q hq, 2 * ε ≤ (D.chart q hq).R ^ 2) (hr₀p : 4 * (D.chart p hp).r₀ ^ 2 < 32 * ε)
       (hrmp : 65 * ε < D.rm p hp ^ 2) (hc : f p + 32 * ε < c) (hcb : c ≤ b)
       (hcQ : ∀ q ∈ Q, c ≤ f q - ε)
       (hlev : ∀ y, f y ∈ Icc (f p + 32 * ε) c → ∀ p' hp', y ∉ D.smallBall p' hp') :
       ∃ D' : GradientLikeStrip I f a b crit,
         D'.chart = D.chart ∧
         D'.rm p hp ^ 2 = 32 * ε ∧ (∀ q hq, q ≠ p → D'.rm q hq = D.rm q hq) ∧
         (∀ x, f p + 32 * ε ≤ f x → D'.V x = D.V x) ∧
         (∀ x, x ∉ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' → D'.V x = D.V x) ∧
         ∀ q hq, q ∈ Q → Disjoint (D'.rightSphere p hp ε c) (D'.leftSphere q hq ε c)
   ```
   - The native form needs `htan`, `hint`, `F`, and outputs `F'` with tangency.
   - Its inputs appear to exist natively already: CP0 (`Set.finite_iUnion` of the two-point images), native
     `disjoint_spheres_twisted` per `q` with ONE `z`, native `leftSphere_twisted`, the twisted `V` laws, and
     `exists_relative_gradient_flow` with tangency (as in the producer). This is not yet proved.
2. **`exists_uniform_tube_disjoint` (line 587).** One `δ` for a whole finset of targets. Native ingredient:
   `RelativeGradientFlow.exists_tube_disjoint`.
3. **`flow_eq_of_agree_above`, `flow_eq_of_agree_above_neg`, `flow_eq_of_agree_above_of_le` (lines 453, 459, 465).**
   Native ingredients: `relative_flow_eq_of_agree` and `f_flow_antitone` (`NativeGradientFlowLaws.lean:93`), and
   `f_flow_le_sub_of_nonpos` (`NativeGradientRegularTransport.lean:56`).
4. **`leftSphere_eq_of_flow_eq` / `rightSphere_eq_of_flow_eq` (lines 553 / 562).**
5. **`arm_avoids_of_tube` (lines 673–812).** Positive-time arm avoidance of `(D'.chart q hq).χ '' {‖z‖ < r'/2}` from
   the thick-tube disjointness that CP1 outputs. This is the substantive port. I have not read its proof.
6. **Assembly.** `exists_stageInv_all` (1031), `exists_pair_tube` (1135),
   `exists_gradientLikeStrip_disjoint_tubes` (1224), `no_ball_of_tube_point` (1327), `exists_allPairs_of_setup`
   (1384) and `exists_gradientLike_allPairs` (1498, both avoidance families), plus `exists_shrinkAll` (403).
   - The native stage invariant must carry a `RelativeGradientFlow` for each `D`, since natively there is no
     built-in `D.flow`.
   - For a fixed `D` the flow is unique by the same clopen argument as `flow_eq_on_ends_of_V_eq`. That lemma is
     not stated yet.

Then native `leftSphere_direct` (line 1581) consumes family 2 of (6) at lines 1584–1586.

## Proposal (not started)

**CL-NATIVE-EQUAL-INDEX-STAGE.** Native ports 1–6 on the actual `W`, ending in a native all-pairs index-one theorem
(both families, actual `F`, end tangency). After that, the native arm input of `leftSphere_direct`. First the
native multi-target twist (1), which reuses CP0. Earlier proposal `1bd806442` also awaits root.

## Not claimed

The finite stage itself, arm avoidance, global `armsAgree`, the bridge, cancellation, working-level SC, a proper
product, and Poincaré. Codex's and DeepSeek's mathematics are untouched. No push.
