# Claude successor: actual full native cancellation constants

OPEN SPECIFICATION ONLY. Human expert NOT_REVIEWED. Original theorem NOT_COMPLETE.

Prove `Poincare4D.NativeRelativeCriticalSwap.NativeFullCancelConstsTargets.nativeFullCancelConstsTarget` in a NEW Claude-owned scope. The exact target source imports the just-finished `NativeCancelHdB` and actual `NativeCancelNormalizedCone`. It accepts SAME actual D/F/g/hp/hq and a raw `CancelAxisTube.AxisData B`, raw selected sign and original radius/regular-band conditions; it outputs `Nonempty (NativeFullCancelConsts B σ ε)`. Neither hdB nor hcone is an input.

The definition explicitly binds `[_instT2 : T2Space P]`. The compiled #check retains this argument, so Hausdorffness is not silently discarded by section-variable elaboration. Do not modify the frozen earlier hdB specification or change any original space assumption.

## Exact mathematical output

The new structure carries δ, δ', τ, each strictly positive; 2δ<δ'; δ'^2<ε; τ²≤1/4; 4δ²<ε; the actual whole oriented p-ball `axialDefectDifferential B.axis y (pChartZ F hp hq (g q-B.ν) B.ν y)<0` under norm²<3ε and 0<‖actual ζ‖<δ'; and the LITERAL normalized STRICT hcone:

`ρA≤norm y≤ρB`, `B.perpSq y<(τ²+2δ²/ρA²)*norm y²`, `0<B.axial y` imply actual χp y in `B.orientedTube σ` and actual ζ norm<δ'.

Do not replace the strict normalized cone by the old closed unnormalized support cone. Do not take either desired inequality as a certificate input. The structure deliberately carries both outputs because the next actual middle/full field needs the same widths in both places.

## Direct proof route, no new geometric producer

1. From B.raw fields derive `c₁=g p+B.γ` in the p-annulus height interval: B.rhoA_pos, B.base_bounds and sqrt²=2γ imply `ρA²≤2γ≤ρB²`. Thus `B.heights` gives c₁∈Ioo a b. B.lo_bound then gives B.lo<c₁.
2. Set c₂=g q-B.ν. B.levels gives c₁<c₂. The target explicitly retains c₂<B.hi and c₂∈Ioo a b; see the limitation below. This provides precisely the remaining raw arguments to `CancelHdB.native_cancel_hdB` (`NativeCancelHdB.lean:396ff`), using B.hkp/hkq, B.hν/hγ, B.u_mem/u_pure/u_sq/y_mem/y_sq/entry. The target already retains the needed ε, 2γ<3ε<rm_p², core<lo and whole-band regular inclusion. `B.qUq` and the existing `negativeCoordinate` are literally the same first negative coordinate; `B.axis` and `transitionAxis B.y₀` are definitionally equal. Unfold only these definitions as needed.
3. Receive δ₀>0 and actual whole p-ball hdB. Choose `δ'=min(δ₀/2)(Real.sqrt ε/2)`. Prove δ'>0, δ'<δ₀ and δ'^2<ε by positivity and `Real.sq_sqrt`.
4. Call `CancelNormalizedCone.exists_nativeCancelConeConsts B hg hσ hσu hδ' hε` (`NativeCancelNormalizedCone.lean:64ff`). This actual producer supplies δ,τ, 2δ<δ', 4δ²<ε, τ²≤1/4 and the exact strict normalized cone on the same B, σ and δ'. Reuse its fields directly.
5. Construct the full structure; the hdB field specializes the already proved actual hdB to δ' using δ'<δ₀, with orientedTube unfolded into actual tube membership and the actual selected sign.

The primary reference is `stable435/.../Cancellation/Setup/CancelField.lean:1073–1089` (CancelConsts) and `2726–2759` (`exists_cancelConsts`). The new producer is its actual native counterpart using the already completed native suppliers. Do not re-prove actual hdB, axis-cone geometry, or build generic geometry infrastructure.

## Two explicit raw level bounds and canonical boundary

Existing AxisData.heights only controls `Icc (g p+ρA²/2) (g p+ρB²/2)`. Its `hi_bound` only bounds the upper p-annulus height by B.hi. Since `g q-B.ν` may lie above that interval, B alone does not directly state c₂∈Ioo a b or c₂<B.hi. The exact target therefore retains these two elementary RAW level inequalities. They are not side-geometry or successful-control assumptions. Do not silently erase them; a canonical-buffer B producer can supply them from its actual c₂/η formulas.

This task is NOT canonical production from nativeGoodPairAt. That separate actual canonical B constructor is being developed in `C/research/git_codex/native_cancel_buffer_cone/`. This target accepts only its raw AxisData result and raw bounds, without modifying or duplicating that constructor. It also makes no assertion that the full cancellation field, nonzero theorem, flow, or cancellation theorem is complete.

## Provenance and build

Parent-supplied actual hdB proof commit: `2c67983bd41bb5eb4f16bf853a9b8241602ea931`; handoff `e011a0393`. The actual namespace is `CancelHdB`, module `NativeCancelHdB`. The normalized cone source and object are tracked by exact SHA256 in SOURCE_MANIFEST.json; its current READY reports ALL27 std3/safety and independent review PENDING, proof_commit null. No full commit identity is invented for it.

`environment/environment.json` merges the two already prepared dependency paths, prepends only the new specification objects, and uses official Lean 4.35.0. `python3 environment/build.py NativeFullCancelConstsTarget` builds only this exact specification; no ancestor bank is rebuilt. This is a typed target, not a proof. A normal author proof and one owned check belong to the new Claude scope.
