# Canonical full native cancellation constants

**AUTHOR_COMPILED_ALL47_STD3_SAFETY_PASS.** The original quantitative native good pair now internally produces canonical actual data and complete cancellation constants. The same output also supplies the existing actual middle-field parameters. Independent semantic review: **PENDING**. Human expert: **NOT_REVIEWED**. Original theorem: **NOT_COMPLETE**. No proof commit or Git operation is claimed.

## Exact input and output

The principal theorem is [exists_canonical_full_cancel_consts](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_canonical_cancel_consts/source/NativeCanonicalCancelConsts.lean:39), in namespace `Poincare4D.NativeRelativeCriticalSwap.CanonicalCancelConsts`. Its compiler-printed full type is in [exact-types.txt](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_canonical_cancel_consts/exact-types.txt).

It takes the existing native capped-cylinder manifold context, the same `D : GradientLikeStrip fiveModel g a b {p,q}`, `F : RelativeGradientFlow D`, hp/hq, smooth original g, ε>0, `F.nativeGoodPairAt ε p q hp hq`, `∀ r hr, r₀(r)²<2ε ∧ 8ε<rm(r)²`, and `g p+2ε<g q`. The actual Hausdorff context is retained. It returns `Nonempty (CanonicalFullCancelConsts D F hp hq ε)`.

The [record](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_canonical_cancel_consts/source/NativeCanonicalCancelConsts.lean:32) contains `cone : CanonicalBufferCone D F hp hq ε` and `consts : NativeFullCancelConsts cone.data cone.σ ε`. The latter is Claude's actual full record, including δ, δ′, τ positivity, 2δ<δ′, δ′²<ε, τ²≤1/4, 4δ²<ε, the whole actual oriented p-ball hdB estimate, and the strict normalized hcone implication. These estimates concern exactly the same original D/F, p/q charts, internally selected entry/arm/axis/sign and fixed DS185 annuli. No new replacement flow, chart or successful geometry is introduced.

There is no external AxisData, flow-entry, arm/orientation, derivative, hdB, hcone, regular-domain or additional successful-data premise. The original nontrivial good-pair and quantitative chart/gap hypotheses remain explicit. No necessary raw condition is left unproved in this specialization.

## Closing the actual full-constants interface

The new proof first calls the frozen `CancelBufferCone.exists_canonical_buffer_cone` internally. Thus C is an output, rather than an input supplied by a caller. This retains ν=ε₂, γ=ε₁, `ρA=sqrt(2ε₁−η/2)`, `ρB=sqrt(2ε₁+η/2)`, lo=c₁−η and hi=c₂+η, where ε₁=(rp²/2+ε)/2, ε₂=(rq²/2+ε)/2 and η=min(ε₁−rp²/2,ε₂−rq²/2)/2.

The proof then calls the real DS184 `nativeCancellationBuffers` theorem on the same original inputs. Its `eps_left` gives γ<ε and hence 2γ<3ε; the original 8ε<rmp² gives 3ε<rmp². Its literal `level_left` becomes `gp+rp²/2<C.data.lo`. Rewriting C's exported fixed equalities identifies its whole lo/hi window with DS184's actual window. Open-window membership is weakened to closed-window membership and passed directly to `buf.tube_flow_domain`, proving the requested regular-flow-domain containment. DS184's actual strip bounds, c₁<c₂ and η>0 give c₂∈(a,b) and c₂<hi. These are raw numeric/domain deductions, with no successful hdB or hcone assumed.

[The final call](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_canonical_cancel_consts/source/NativeCanonicalCancelConsts.lean:67) is to Claude's proved `FullCancelConsts.nativeFullCancelConstsTarget_holds` with exactly those deductions and C's internally proved sign/forward-arm facts. Its hdB and constants proof is reused, not duplicated. The reference interface is `Cancellation/Setup/CancelField.lean:1073–1089` and its existence constructor at 2726–2759; the new sources do not import or rebuild that reference bank.

## Actual middle-field parameters

[CanonicalFullCancelConsts.middleParameters](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_canonical_cancel_consts/source/NativeCanonicalMiddleParameters.lean:36) constructs the existing `NativeMiddleField.Parameters D F hq` with literal values ν=C.cone.data.ν, η=bufferEta, c₁=gp+C.cone.data.γ, c₂=gq−C.cone.data.ν, δ=C.consts.δ, δ′=C.consts.δ′, σ=C.cone.σ and lam=1/(ν−η)+1. The [values theorem](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_canonical_cancel_consts/source/NativeCanonicalMiddleParameters.lean:71) proves all eight equalities by reflexivity.

All record obligations are discharged: δ and its width relation are the actual full constants, index/sign/level data are C's actual fields, and DS184 supplies η positivity, strip membership and the same whole-window regular domain. For hwidth, δ′²<ε and ν<ε give `2δ′²+2ν<4ε<8ε<rmq²`, using the original q-chart inequality. DS184's `eta_right` proves ν−η>0. The companion lemmas prove 1/(ν−η)<lam and lam>0.

[exists_canonical_full_cancel_parameters](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_canonical_cancel_consts/source/NativeCanonicalMiddleParameters.lean:102) takes only the same original inputs and internally returns both canonical full constants C and actual middle parameters M, together with all eight value equalities. The helper taking C is accompanied by this original-input producer; C is not an external certificate in the terminal existence statement.

## Actual verification and provenance

Official Lean 4.35.0 executable, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. `NativeCanonicalCancelConsts-001` actually exits0 (7.967s). `NativeCanonicalMiddleParameters-002` actually exits0 (9.020s). Both successful mathematical logs are empty. The earlier middle-parameters attempt001 had a binder-parenthesis syntax error; its receipt, full log and exact attempted source are preserved.

`AuditCanonicalCancelConsts-001` actually exits0 (145.060s). It audits only the two new mathematical modules: 19 and 28 declarations, **all 47 including private/generated declarations**. Every transitive axiom dependency lies in `propext`, `Classical.choice`, `Quot.sound`; every owned declaration passes the no axiom/unsafe/partial/implementedBy checks. Both terminal existence statements and the middle-parameters definition have compiler-printed standard-three axiom lists. No old mathematical module, foundation or reference bank was rebuilt.

[DEPENDENCY_SOURCES.json](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_canonical_cancel_consts/DEPENDENCY_SOURCES.json) binds the five targeted supplier source hashes and object hashes. The four selected supplier compiler receipts checked here are actual exit0 and match their current sources. Parent-supplied Claude proof identity `d7710c64a6eaa5feb0ea56398e128eb1892b4fe6` and handoff prefix `7ca952974` are recorded as supplied identities; no independent Git commit-to-blob claim is made. The prior frozen canonical-buffer-cone READY is hash-bound. All old frozen and foreign sources remain unchanged.

## Scope left open

This completes the requested original-good-pair to full-constants specialization and actual middle-parameters assembly. It does not construct or prove the complete cancellation field, its required nonzero/flow conclusions, 0/1 cancellation, Whitney/DET, a global product, Casson standardness or the original Freedman theorem. Independent semantic review and human expert review remain pending as marked above.
