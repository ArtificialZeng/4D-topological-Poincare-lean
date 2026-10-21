Actual isolated task directory: /Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_cancel_outside_nonzero
Main proof source: /Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_cancel_outside_nonzero/source/NativeCancelOutside.lean
Official build command: python3 /Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_cancel_outside_nonzero/environment/build.py NativeCancelOutside

PREQUEUED ONLY. Do not start before current CL-NATIVE-PBALL-NONZERO formally hands off. The existing original author must not overlap itself. Target already precompiled and source-bound from Codex official435; no new proof is claimed.

# Native outside-ball nonzero successor

Implement in the next exclusive Claude scope, after CL-NATIVE-PBALL-NONZERO. Import the frozen `NativeCancelOutsideTarget`; prove
`Poincare4D.NativeRelativeCriticalSwap.NativeCancelOutsideTargets.nativeCancelOutsideTarget`.
Suggested theorem name: `Poincare4D.NativeRelativeCriticalSwap.CancelOutside.nativeCancelOutsideTarget_holds`.
Do not edit the frozen target or earlier suppliers. The proposition remains OPEN here; compilation verifies its type, not its truth.

The target is at `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_cancel_outside_spec/source/NativeCancelOutsideTarget.lean:59`; the full printed type is in `exact-types.txt`. It quantifies the actual Hausdorff native capped cylinder, the SAME `D : GradientLikeStrip fiveModel g a b {p,q}`, SAME `F : RelativeGradientFlow D`, hp/hq, original smooth g, ε>0, both actual chart bounds r0²<2ε and 8ε<rm², and gp+2ε<gq. Its only prepared datum is the existing actual `C : CanonicalFullCancelConsts D F hp hq ε`, produced by `CanonicalCancelConsts.exists_canonical_full_cancel_consts` from those original inputs plus nativeGoodPair. C contains actual full constants, never an assertion that the field is nonzero. No new axis/orbit, successful coefficient estimate, Boundaryless, replacement flow or chosen field is an input.

`canonicalFieldParameters` at line31 is only the indispensable explicit raw record constructor. It sets middle to C.middleParameters, ε to the same ε, τ to C.consts.τ, e1 to C.cone.e1. Thus the target's field is literally the already frozen S = D.V + p-chart canonical push + q-chart canonical push + actual localizedMiddle. The two balls in the exclusions are literally the actual p/q chart images of {y | morseNorm 5 y² < 3ε}. The height hypothesis is gx∈Icc a b for this actual D; it does not exclude physical boundary points by assumption. No compact-slab hypothesis is needed for nonzero.

Reference (absolute actual source path): `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Cancellation/Setup/CancelField.lean:1961–2003` is exactly the outside theorem. Lines2005–2013 combine the three regions. Do not port Boundaryless/reference D.flow; use actual F throughout.

## Reusable actual geometry; no desired premise

The crucial reverse implication is already derivable from actual proven suppliers, not from `AxisData.zeta_axis` (which is only the forward direction):

- `Poincare4D.NativeRelativeCriticalSwap.CancelHdB.w_eq_sheet_ζ`, `NativeCancelHdB.lean:321`, identifies w(x) with transitionSheet at ζ(x) on the actual oriented tube, given actual kq=1, ν>0, whole-band regular domain, c2∈(a,b), pure u0/norm²2ν and the two same orientation inequalities. C supplies these raw facts, with σ-forward from C.cone.sigma_forward.
- `CancelHdB.flowedSheet_ζ`, same source:377, identifies that actual sheet with F.flow(gx−c1)x. Together with `LevelTransition.sheet_zero` (`NativeLevelTransition.lean:133`), C.cone.data.entry, and F.add/flow_zero, ζ=0 yields **x = F.flow(c2−gx)(qχ u0)**, equivalently x = F.flow(c1−gx)(pχ y0). This derived identity must be proved, not assumed. The definitions `negativeCoordinate`, CancelModel.uq and AxisData.qUq use the same one negative coordinate; unfold them if Lean needs conversion.
- `TransverseField.df_Z` and `Z_eq_zero_iff` (`NativeTransverseField.lean`, exact names verified in source) provide df(Z)=0 and Z=0 iff ζ=0, on the SAME actual tube. DS184 whole-band avoidance supplies D.unit = −1 there. C.middleParameters_lam_pos supplies lambda>0.

The canonical middle record has exactly ν=ε2, γ=ε1, η=bufferEta, c1=gp+γ, c2=gq−ν, sign/δ/δ′ from C. `C.middleParameters_values` and C.cone's exported equalities make the existing annuli agree with this same record.

## Coefficients and support already proved

Use `NativeMiddleField.Parameters.β'_eq_one_of_β_ne_zero` and `ψ'_eq_one_of_ψ_ne_zero`, with `β_nonneg`, `β_le_one`, `ψ_nonneg`, `ψ_le_one`, `g_mem_of_ψ_ne_zero`, and `localizedMiddle_of_mem/of_notMem` (NativeMiddleField.lean:81–140). Their product consequence βψ≠0 ⇒ β′ψ′=1 is small new algebra, not an input. At ζ=0, β=1 follows from literal cut_eq_one, δ>0. The plateau equals1 on [lo2,hi1] by CancelModel.plateau_eq_one. These control exactly the same coefficients as S.

Actual support of p/q pushes is supplied by `NativeCancelPushTargets.nativeCancelPushTarget_proof` (NativeCancelPush recovery). DS185 `NativeCancelSupportTargets.nativeCancelSupportTarget_proof` bounds every actual model Kp/Kq point by norm²<3ε. Consequently both pushes vanish outside the target balls; do not add that conclusion as a premise or repeat support geometry.

## Expected proof checkpoints (all inside this task)

1. Derive the literal coefficient identities and actual ζ=0 orbit identity above; reuse any identically scoped helper already published by the preceding p-ball author. No duplicate p-ball proof.
2. Prove buffered axis capture: on the actual oriented tube with ζ=0, gx<lo2 implies x belongs to the actual p norm²<3ε ball, and hi1<gx implies x belongs to the actual q norm²<3ε ball. These are **remaining proof obligations**, not yet named exported theorems in the checked bounded source set. For p, use `AxisData.axis_eq_flow_entry` at the canonical rhoB endpoint (height lo2), then the actual index-zero positive ray; DS185 supplies rhoB²<3ε. For q, use actual pure-negative model flow/arm transport and DS185 uB²<3ε; the native confinement lemma is `F.flow_mem_of_posPart_eq_zero` for NONPOSITIVE time. Do not apply it forward. The reference uses the larger original ε arm to cover the high fade; canonical arm_eq and actual arm-scale transport can recover that route. A bounded direct model/level argument is also valid. Do not assume either capture conclusion.
3. Outside both balls, both p/q pushes are zero. In the oriented tube, S=0 forces βψ=1/2 by applying df(g); then β′ψ′=1, lambda>0 forces Z=0, hence ζ=0, β=1 and ψ=1/2. Plateau equality forces a fade region, contradicting checkpoint2. Off the oriented tube the middle term is zero and D.neg excludes zeros on the closed actual strip outside p,q.

No missing **input** was found: the actual reverse-sheet producer and canonical fields permit this statement without a desired conclusion hypothesis. The two capture lemmas and the final nonzero argument are genuinely OPEN work assigned to Claude. If a checkpoint needs a stronger premise, report the exact failed goal and source signature before changing this contract.

## Next consumers

The first direct consumer combines this outside result with the p-ball and q-ball local nonzero theorems, using the assembly's actual inverse-chart pullbacks, to obtain S(x)≠0 for every gx∈Icc a b. The second consumer combines that statement with the already proved global C∞/compact support and physical-end equality to build the subsequent actual cancellation-flow argument. Neither consumer nor this target asserts a new Morse function, 0/1 cancellation, a product or the original theorem.

## Source identities and execution

Canonical full constants/middle parameters and S assembly are root-supplied fixed commit `cebbcf0c6b8b966c4d7d50a04f639b2bd56c3724`, status AUTHOR_COMPILED, not independently accepted. Actual source hashes of the bounded suppliers are in DEPENDENCY_SOURCES.json. Other supplied fixed identities: Z dabc46d6fc01398fd659eb20076096d415ec119f, level transition df7899d29933ee3a5bd75547a6b4481cd23870ef, full constants d7710c64a6eaa5feb0ea56398e128eb1892b4fe6 (recorded in root's canonical report), DS184 6f8246f34a64ec12eca5f6b72e4c61ea07151ec6, DS185 91a34d54405f058cd0af327a24d957fcdc29b767. NativeCancelHdB is source-bound by its actual NativeCancelHdB-005/GateNHDB-001 receipts; no unverified commit identity is invented.

Run the existing official435 environment with this scope's objects added first; import frozen modules only, do not rebuild their bank. This scope's exact commands and successful receipts are in build/*.json. Final main005 and sole new-owned gate002 both passed cleanly (the earlier001 pair also passed before the final explicit T2 binder policy amendment). The gate audits all13 declarations in NativeCancelOutsideTarget, including private/generated declarations, for std3 and no unsafe/partial/implementedBy/axiom; its rfl examples verify the literal SAME S. These checks certify a typed contract and constructor, not the OPEN outside theorem.

Absolute actual supplier source map (read these files, not a guessed stable435 path under worktrees):

- SAME S and its Definitions: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_cancel_field_assembly/source/NativeCancelFieldAssembly.lean:31–84` (Parameters, pModel/qModel, pPush/qPush, baseField/field, pK/qK).
- Canonical C and its original producer: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_canonical_cancel_consts/source/NativeCanonicalCancelConsts.lean:32–70`.
- Canonical middle constructor/values/lambda: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_canonical_cancel_consts/source/NativeCanonicalMiddleParameters.lean:36–98`.
- Existing actual coefficients and middle definitions: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_cancel_middle_field/source/NativeMiddleField.lean:58–140`.
- Actual reverse-sheet geometry: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_cancel_hdB/source/NativeCancelHdB.lean:321–393`.
- Literal transitionSheet and flowedTransitionSheet definitions: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_cancel_level_transition/source/NativeLevelTransitionTarget.lean:33–46`; sheet_zero proof: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_cancel_level_transition/source/NativeLevelTransition.lean:133`.
- Actual transverse tube/coordinates/Z definitions: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_transverse_field/source/NativeTransverseFieldTarget.lean`; actual df_Z and Z_eq_zero_iff: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_transverse_field/source/NativeTransverseField.lean`.
- p-axis at the upper buffer radius: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_cancel_axis_tube/source/NativeCancelAxisTube.lean:143–166`.
- Actual native arm-scale flow: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_goodpair_scale/NativeGoodPairScale.lean:74`.
- Actual q pure-negative backward confinement: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_relative_critical_swap/NativeModelFlowConfinement.lean:101`; actual p positive ray: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_indexzero_flow_ray/source/NativeIndexZeroFlowRay.lean:65`.
- DS184 actual buffer record: `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-184-native-cancellation-buffers/source/NativeCancellationBuffers.lean`.
- DS185 model support definitions/type: `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-185-native-cancel-support/source/NativeCancelSupportTarget.lean:31–94`; proved producer: adjacent `NativeCancelSupport.lean`.
- Actual pushed support theorem: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_cancel_push_recovery/source/NativeCancelPush.lean`, fullname `Poincare4D.NativeRelativeCriticalSwap.NativeCancelPushTargets.nativeCancelPushTarget_proof`.


## Actual continuation and acceptance

Use the original Claude author after its real p-ball handoff, commit exact proof/receipts/std3 exact-target gate, then formal SHA handoff. Reuse any preceding p-ball axis helper at its real frozen candidate SHA, not by copying it. Never assume outside nonzero, axis capture or a completed cancellation. Before waiting again, check the shared designated READY successor BEFORE baselining and on timeout; protocol at /Users/zeng/Lean4D-worktrees/codex/research/git_codex/claude_successor_watch_repair/PROTOCOL.md. The helper there is READ-ONLY, not a claim/activation tool.
