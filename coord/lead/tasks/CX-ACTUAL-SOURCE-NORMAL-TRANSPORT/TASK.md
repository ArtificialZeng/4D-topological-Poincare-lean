# Actual root dispatch

Proceed in existing Codex CLI1 session/worktree `/Users/zeng/Lean4D-worktrees/codex`, NEW exclusive scope `research/git_codex/actual_source_normal_transport/`. Previous task732ebd2f9 completed. Specification exact commit2233f16922a98e93737a7c5cf8a02e07807e94a6 at `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_source_normal_transport_next_spec`. Read named suppliers only. No Git from this sandbox author: root host seals your exact manifest after process completion. No models, foreign worktree writes, dependency rebuild, account change or push.

# Actual source-normal transport — C1 proof contract

Task ID: CX-ACTUAL-SOURCE-NORMAL-TRANSPORT.
Owner: existing Codex CLI #1. Exclusive implementation scope: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_source_normal_transport/`.
Status: precise frozen specification ready for dispatch; neither theorem is proved in this specification packet.

## Exact unmodified targets

Import `SourceNormalTransportTarget` from this packet's objects. Prove both:

```lean
Poincare4D.ActualSourceNormalTransportSpec.sourceNormalTransportTarget
Poincare4D.ActualSourceNormalTransportSpec.selectedSameJNormalTransportTarget
```

Authoritative full types are `source/SourceNormalTransportTarget.lean`, frozen SHA-256 `9053f7001e247fc12f80941460efd8b358c5aa32fc5699524deb8626af45e443`. Target003 is official Lean 4.35.0 exit 0; one unused-`hS` warning remains intentionally recorded. Preserve these bytes and all raw premises. The first target accepts an actual FreeImmersion F and global smooth K with compact support Q inside the original F domain and source interior, fixing the entire zero-axis. It produces F′ with the exact same Ω and ρ, H′=F.H∘K, actual derivative columns and an open whole-frontier germ where both old columns are unchanged. The second target must produce the actual finite K internally from the SAME original selected J and retain all previous finite-normalization witnesses and parameter formulas.

No global orientation is an input or needed. Do not assume the old interior prescribed section u is preserved. Do not substitute an arbitrary free frame: the new columns must be the actual vertical derivatives of H′.

## Minimal reading set, in order

1. This frozen target (100 lines), then `SelectedPrescribedSignsCore.lean:24–44` for `prescribedFullFreeImmersion` and the original full-source clipping. Do not read the unrelated sign proof as a required hypothesis.
2. C1 `actual_global_plumbing_compatibility/source/GlobalPlumbingTarget.lean:36–60`: exact FreeImmersion fields.
3. CD `actual_relative_germ_finite_next_spec/source/FiniteGermAssemblyTarget.lean`: FiniteAssembly support/axis/frontier fields and original selectedSameJGermGlobalTarget. Read only its `SelectedGermGlobalMain.lean` final theorem and `FiniteGermConsumer.lean` native smooth/rank adapters when needed.
4. Existing C1 `actual_frame_from_thickening/source/FrameThickeningColumns.lean`: `nativeColumn`, `nativeColumn_of_mem`, `nativeColumn_smooth`; `FrameThickeningHorizontal.lean:16`: `horizontal_derivative`; `FrameThickeningQuotient.lean:16`: `quotient_basis_of_actual_jet`.
5. `FrameThickeningMain.lean` only as the existing assembly pattern. Its public wrapper asks for global `hd`, but the proof body and the three reusable geometric leaves do not use it. The generic frozen target intentionally does not have global hd: use those existing leaves locally on F.Omega; do not add global smoothness as a new premise or manufacture an extension of d.
6. C1 `actual_same_h_nonlinear_plumbing/source/SameHAdapter.lean:36–89`: actual Tn columns and radius; CD `actual_selected_prescribed_signs/source/SelectedPrescribedSignsCore.lean:24–44`: full-source adapter. This suffices to identify its Ω, radius, H and columns.

Absolute scope roots and source/receipt hashes are in SOURCE_PINS.json. Reuse existing object directories and environments; do not rebuild the reference library or rescan all proof files.

## Three concrete checkpoints

### CP1 — genuine source change on the exact F domain

Let D = F.Omega × ball 0 F.rho and H′ = F.H ∘ K. Derive both-direction preservation of D from Q⊆D and K/K.symm=Id outside Q. Do not infer it from preservation of a different Tn domain. Derive H′ zero-section equality, smoothness and full native derivative injectivity using K's genuine diffeomorphism derivative and the existing model adapter (`NativeSourceAdapter`). At every (z,0), differentiate K(y,0)=(y,0) to obtain the horizontal identity. This and K's invertible derivative prove normal quotient invertibility; equivalently compose its derivative with the existing F.jets full continuous linear equivalence, then apply `quotient_basis_of_actual_jet`. No success normal basis is an input.

### CP2 — actual new columns, FreeImmersion and boundary germ

Define the two columns from H′'s literal derivative at (z,0), with the genuine tangent transport justified by H′(z,0)=d z. Outside F.Omega they may use the same harmless zero convention as `nativeColumn`. Reuse `nativeColumn_smooth` for smoothness of the total native tangent bundle map, and `horizontal_derivative` plus `quotient_basis_of_actual_jet` for all FreeImmersion.jets fields. The output's actual displayed columns are (0,1) and (0,I), so retain the original complex real basis, not an arbitrary basis identification.

Take V = F.Omega \ (Prod.fst '' Q). The projection is compact and hence closed; V is open. Q's source projection lies in interior S, so `frontier S ∩ F.Omega ⊆ V`. Both K and K.symm equal identity on V×ℂ, not just at zero. Hence H′=F.H on this open cylinder; equality of actual native derivatives there, together with F.jets' vertical-column identity, gives F′.v=F.v on V. This is the original full frontier germ (for the actual compact S, frontier S⊆S⊆F.Omega), not merely a pointwise boundary equality.

Close `sourceNormalTransportTarget_holds` with no additional input. The local quotient-basis argument may be factored, but do not reprove the existing quotient linear algebra or introduce orientation.

### CP3 — consume actual SAME-J finite K, including the clipped FΩ

Call `selectedSameJGermGlobalTarget_holds` once on the exact original Tn/P/J. Retain the returned a,b,ε,N,Z, disjoint rooms and all branch/core formulas. Set F = prescribedFullFreeImmersion hd hi hu Tn and Q = ⋃k, shift(branchCenter k) '' (N k).Q. Use Z.compact_support, Z.outside and Z.axis. The necessary support inside F.Omega×ball F.rho is derived, not assumed: Z.support_sub gives the normal bound and source membership in interior S; F.source_sub maps S into the clipped F.Omega; F.rho is definitionally Tn.radius. Thus the smaller native-interior source clipping creates no missing domain premise.

Apply CP2, then identify F.H=Tn.H and F.v=![u,Tn.second]. Return all exact existing normalization outputs plus the genuinely new FreeImmersion and full boundary germ. Finish the unchanged `selectedSameJNormalTransportTarget` and an expanded raw consumer. Do not reconstruct J or choose a new normalization instead of retaining this witness.

## Verification and completion

Freeze/copy the target before Core. Use official 4.35, the scope-local bounded build wrapper and the referenced existing environment. Preserve ordinary failed attempts. Produce exact expanded consumers and an all-owned generated/private declaration gate: only propext, Classical.choice, Quot.sound; no sorry/admit/sorryAx/new unproved axiom, unsafe, partial or implementedBy replacement. Bind accepted source/object/log/receipt hashes and first module resolution. Return a scoped commit manifest, complete receipts, actual unresolved gaps if any, and immutable author SHA through the existing guarded host seal workflow. Do not push or edit any other author scope.

Actual completion means both frozen targets and their raw consumers compile. Finishing CP1 alone, transporting only free basis names, or merely observing H′ is an immersion is not completion. Standard signed plumbing/Casson/DET remain downstream; this task supplies the genuinely transported normal data and unchanged original boundary germ.
