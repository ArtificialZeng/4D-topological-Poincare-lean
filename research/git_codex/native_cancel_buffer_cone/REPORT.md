# Canonical actual buffer cone producer

**AUTHOR_COMPILED_ALL43_STD3_SAFETY_PASS.** The actual canonical instantiation is proved from the requested original inputs. No raw AxisData premise remains external. Independent semantic review: **PENDING**. Human expert: **NOT_REVIEWED**. Original theorem: **NOT_COMPLETE**. No proof commit is claimed and no Git operation was performed.

The source is [NativeCancelBufferCone.lean](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_cancel_buffer_cone/source/NativeCancelBufferCone.lean), SHA256 `3d78cb5dd1949d2291196d1c7ab9802bbff912f1a4b5e4089cff56789b6938d8`. The main theorem is `Poincare4D.NativeRelativeCriticalSwap.CancelBufferCone.exists_canonical_buffer_cone`.

## Exact input boundary

The actual compiler output confirms that the main theorem takes only the existing native capped-cylinder context, the same

`D : GradientLikeStrip fiveModel g a b {p,q}`, `F : RelativeGradientFlow D`, hp/hq, smooth original g,

and `ε>0`, `F.nativeGoodPairAt ε p q hp hq`, `∀ r hr, r₀(r)²<2ε ∧ 8ε<rm(r)²`, `g p+2ε<g q`.

It returns `Nonempty (CanonicalBufferCone D F hp hq ε)`. There is **no** flow-entry, AxisData, same-arm, sign/orientation, successful cone, regular-domain, chart-interiority or derivative certificate argument. Both index facts and all the required intermediate geometric witnesses are produced internally. The original nontrivial good-pair/quantitative hypotheses remain explicit; this is not a cancellation theorem from `OriginalMorseData` alone.

## Fixed actual scales and witnesses

For the original p/q charts put

`ε₁=(rp²/2+ε)/2`, `ε₂=(rq²/2+ε)/2`, `η=min(ε₁−rp²/2, ε₂−rq²/2)/2`.

The constructed AxisData has ν=ε₂, γ=ε₁, and the **DS185 straddling annuli**

`ρA=sqrt(2ε₁−η/2)`, `ρB=sqrt(2ε₁+η/2)`,

with lo=`g p+ε₁−η`, hi=`g q−ε₂+η`. The result exports literal equalities for all six fields. These are not DS184's smaller intermediate third-radius buffers.

`CanonicalBufferCone` also exports the selected actual `arm_index : Fin2`, exact `data.u₀=armPt (D.chart q hq) data.hkq ε₂ arm_index`, actual `e₁=data.axis`, `morseNorm5 e₁=1`, and `σ=(if arm_index=0 then1 else−1)` with σ=±1 and `0<σ*data.qUq data.u₀`. Selection is internal existence, not a uniqueness assertion.

Finally it exports, for the **same fixed data/arm/axis/sign**, `∀ δPrime>0, Nonempty (NativeCancelConeConsts data σ δPrime ε)`. Thus every positive prescribed ζ radius gets actual positive δ,τ with `2δ<δPrime`, `4δ²<ε`, `τ²≤1/4` and the genuine normalized strict hcone-domain implication

`ρA≤N≤ρB`, `perpSq<(τ²+2δ²/ρA²)N²`, `0<axial`

⇒ same actual original p-chart point in `data.orientedTube σ` and actual ζ norm `<δPrime`. The record has **no hdB field**.

## How every raw AxisData field is discharged

- [CancellationBufferEntry.exists_native_buffer_level_entry](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_cancellation_buffer_entry/source/NativeCancellationBufferEntry.lean:31), root-supplied candidate prefix `f679f72`, gives the actual unequal-buffer-level arm and p-entry coordinates, indices0/1, pure q-negative part, both squared-norm identities, actual rm membership, and literal `F.flow(c₂−c₁)(χq u₀)=χp y₀`. That proof is called, not reproved.
- [DS185 nativeCancelSupportTarget_proof](/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-185-native-cancel-support/source/NativeCancelSupport.lean:185), root-supplied candidate prefix `91a34`, supplies the actual ρA/B inequalities and squared-height identities for those exact formulas. η>0 gives `ρA≤sqrt(2ε₁)≤ρB`.
- The actual axis-height interval is proved to be `[c₁−η/4,c₁+η/4]` using DS185's two squared-height identities. The new code proves its inclusion in the existing DS184 whole window `[c₁−η,c₂+η]` using η>0 and c₁<c₂. Restricting the **returned real DS184** strip bounds, all-chart closed-small-ball avoidance and `tube_flow_domain` then proves every AxisData height/avoidance/regular-domain field. The original `D.closedSmallBall` is definitionally the same closed chart-ball image; no replacement obstacle set is introduced.
- The actual `armPt` formula has first negative coordinate `(if i=0 then1 else−1)*sqrt(2ε₂)`. The internally chosen σ therefore gives positive σ*uq by ε₂>0. No desired orientation assumption is supplied.
- The already proved axis normalization supplies the actual unit e₁. The already proved `exists_nativeCancelConeConsts` supplies all normalized cone constants and domain conclusions, for arbitrary δPrime>0. The old axis, cone and entry proofs are not duplicated.

There is **no missing additional raw AxisData condition** in this instantiation. The new reasoning is the genuine matching of the original entry, DS185 annuli and original DS184 whole-window facts, plus internal arm direction selection. The four earlier axis sources, normalized cone source, entry and DS185 files were not edited or recompiled here.

## Actual compilation and audit

Official executable: Lean4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.

`NativeCancelBufferCone-005` actually exits0 (11.514s). Its only output is an unused-`unfold` linter warning. `AuditBufferCone-001` actually exits0 (62.990s) and checks **only the new mathematical module**, all43 declarations including private/generated constructor helpers. All43 have only standard `propext`, `Classical.choice`, `Quot.sound` dependencies and pass rejection checks for owned axiom/unsafe/partial/implementedBy declarations. The main producer's full transitive axiom list is standard3. No foundation or reference bank was rebuilt.

All failed attempts, receipts, logs and exact source snapshots are preserved. Both final `source/*.lean` files have successful actual selected receipts. `SOURCE_HASHES.json`, `exact-types.txt`, `RESULT.json` and the READY manifests bind the final scope. Existing dependency source hashes match their frozen author records; Git ancestry/commit-to-blob binding was not independently inspected.

## Remaining scope

This closes the requested original-D/F canonical **numeric+normalized hcone** producer. It does not prove hdB or the whole negative axial-defect estimate, choose δPrime under that estimate, assemble full `CancelConsts`, construct the complete compact cancellation field or prove 0/1 cancellation, DET, Whitney, global product, Casson standardness or the original Freedman theorem. Claude's hdB work and DS185 support geometry retain their scopes. The independent milestone review remains pending.
