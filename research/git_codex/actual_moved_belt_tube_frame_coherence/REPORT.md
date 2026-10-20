# SAME moved-belt tube/frame coherence — author verified

The actual full outgoing normal tube from frozen51 now induces exactly the concrete normal frame used by frozen26. Both Fin2 normal directions agree as actual whole-target tangent vectors, and the intrinsic tube normal quotient basis equals the concrete transported frame basis after the proved whole zero-section equality. There is no nontrivial basis transition. Three math modules compile under official Lean4.35; all-owned Audit-002 covers34 declarations, including generated/private, with only propext/Classical.choice/Quot.sound and no owned axioms, unsafe, partial or implementedBy. Independent semantic acceptance is not claimed. The original topological Poincaré theorem remains incomplete.

Exclusive scope: research/git_codex/actual_moved_belt_tube_frame_coherence/. No old mathematical source, synced source, Git/index/state, or unchanged reference build was touched. Frozen26 is pinned at be03179ea1448e8ed6732e4d740f1adcfadf77cc; frozen51 exact source/evidence is identified by its READY_FOR_COMMIT SHA256 7d4d3d32ffdc92d8aed0939b8ad952e6c0de44e99b69fa8ee31530ee790b0640 and direct source hashes in verification.json. Root owns any commit registration.

## Exact frame being compared

Frozen26 and frozen51 expose `Nonempty (ContinuousNormalFrame e)`. An arbitrary witness extracted from that proposition need not have the prescribed vectors, so no theorem here says all frames on e agree. Instead, pin the EXACT concrete frame used by frozen26's `framed_sphere_image_between_opens` proof:

    u₀ = ⟨EuclideanSpace.single 0 1, norm=1⟩
    o = ⟨movedBeltAtNext ... a′ u₀, hsource u₀⟩ : Olo
    Ccan = transportFrameBetweenOpens Olo Oup o (E o) E
      (movedBeltAtNext ... a′) (movedBeltAtNext_smooth ...)
      hsource (movedBeltAtNext_frame ... a′)

This is the actual original source frame pushed through the SAME prior band B, SAME time-one ambient A, actual source-open inverse inclusion, SAME canonical E and actual target-open inclusion. It is not an alternative convenient target basis. Original existence evidence is retained as well; no equality with `Classical.choice` of an arbitrary Nonempty witness is claimed or needed.

## Exact resolved identity

Let T be the SAME `movedBeltWholeTube` from frozen51 and let delta, hprotect, Oout, Tout and hzero be ANY fixed witnesses satisfying its actual full formula. Write

    νᵢ = ((EuclideanSpace.basisFun (Fin 2) ℝ) i,0)
    zδ(u) = zeroNormal hδ u.

`canonical_tube_frame_coherence` proves for every u and i:Fin2,

    Ccan.vector u i =
      mfderiv NormalProductModel (𝓡∂4)
        (fun w : NormalSphereProduct delta => (Tout w).val) zδ(u) νᵢ.

These are actual tangent vectors in the WHOLE canonical upper level. The tuple is the first-factor Euclidean normal direction and zero genuine sphere tangent velocity; it is not an ambient guessed vector. The zero section is the SAME e, and the theorem's all-point hformula is exactly the already proved SAME E formula, not a derivative or desired framing premise.

`coherent_tube_basis_eq` then proves the explicit intrinsic quotient-basis equality:

    equalSphereNormalBasis (funext hzero) u
      (tubeNormalBasis hδ Oout Tout u) = Ccan.basis u.

Reindexing uses only the already proved equality of the entire sphere maps, preserving the true derivative quotient. The derivative comparison itself is established by calculus, not by reusing equal vector carriers.

## Actual calculus and original-data chain

`normalBall_val_derivative` identifies the canonical normal-ball inclusion with its actual extChartAt and invokes the true mfderiv identity. `smallNormalInclusion_derivative` applies the genuine inclusion chain rule and product derivative to prove the entire E2×E2 derivative is identity, at every source point. Both components are retained; there is no rescaling or hidden atlas change.

`diffeomorph_frame_coherence` and `partial_frame_coherence` prove actual chain rules for concrete transported vector representatives. `restrict_radius_coherence` applies the proven normal-subdisk derivative to retain both old normal vectors. `restrict_open_frame_coherence` uses the actual smooth partial inverse of open inclusion; it agrees with the honest lifted whole map on the true source and is differentiated there. `include_open_frame_coherence` uses the actual derivative of open inclusion. Their composition `between_opens_frame_coherence` proves the exact root frame formula through Olo, E and Oup.

`movedBeltWholeTube_frame_coherence` begins with `actualBeltNormalVector_eq_derivative` for the original D₂ product. It composes the actual B derivative, using `bandBeltFrame`'s precise definition, and SAME ambient A derivative, using `movedBeltAtNext_frame`. `bandBeltTube_apply_val` identifies the whole source parametrization, and `movedBeltWholeTube_zero` supplies its true whole zero section. Thus the source frame already agrees exactly with the original full tube before shrinking.

`canonical_tube_frame_coherence` shrinks only the normal domain by the literal inclusion, applies actual source-open restriction/E/target-open inclusion, and rewrites using frozen51's globally proved full map formula. No field, flow, regular band through q, normal derivative certificate or target framing is invented.

## Preserved full geometric output

`CanonicalMovedBeltCoherentTube` retains every full51 witness: original hsource/e and its smooth closed embedding/frame-existence/flow evidence; SAME delta>0 and delta<rD₂; SAME whole CLOSED normal-subdisk protection; SAME actual Oout and Tout; whole zero equality; all-point E and actual Phi(+T) formulas; bottom/top end-set iff. It appends the explicit concrete Ccan, both normal-vector derivative equalities, quotient representative formula and equality of the intrinsic tube basis with Ccan.basis.

`canonicalMovedBeltCoherentTube_of_full` unpacks full51 ONCE and reuses its exact witnesses, not an invocation that chooses another radius or tube. It accepts neither a target frame nor a desired coherence certificate.

`exists_actual_moved_belt_coherent_tube` calls the actual full51 producer ONCE, retaining SAME a′,rho,F,Phi,endpoint regularity and the original Dq chart/asymmetric energies. The true D0/JointFamily, smooth P, genuine earlier D₂/prior band, singleton isolation hOnly and bottom/top whole-window regularity hB/hT remain explicit at this intermediate API.

`exists_original_moved_belt_coherent_tube (h:M≃h Sphere4) (p:M)` calls the strongest original full51 producer ONCE. It retains SAME puncture smooth atlas, U, boundary-separated Rsep, refined Rgood, distinct values, physical separation, original stage frames/buffer transports. For each valid earlier D₂/prior-band configuration quantified AFTER its Rgood and selected original q, all a′,rho,up,F,Phi,delta,Tout and coherent canonical frame are outputs. No singleton/window/endpoint/clearance/field/flow/tube/frame/coherence desired input is added. The genuine earlier belt and regular band configuration is still quantified, not manufactured.

## Final source-bound evidence

All paths are relative to this scope. Every final success receipt records exact command/cwd, actual UTC start/completion, source SHA before/after, environment SHA and log SHA.

| Module | Final receipt | exit | source SHA256 |
|---|---|---|---|
| NormalDirectionChainRule | build/NormalDirectionChainRule-004.json | 0 | a73d01f32f0ce100cb1bda0f295891b583a4290f4f21247a07f1adc35531120f |
| ActualMovedBeltTubeCoherence | build/ActualMovedBeltTubeCoherence-004.json | 0 | d604c482c6b47265b534606133de7988588f871b7682fe218a0e0d0cf59c1f71 |
| OriginalMovedBeltTubeCoherence | build/OriginalMovedBeltTubeCoherence-002.json | 0 | 8db60ef1881e13a7f17fb8f782d16aa9c421142a079bcbf50ab0d1d7daae3819 |
| Audit | build/Audit-002.json | 0 | 8e98d2f3c7020f192e73029196f6fc9968129c211f7809a29e8ffc61d25c1f69 |

Owned counts: NormalDirectionChainRule13, ActualMovedBeltTubeCoherence20, OriginalMovedBeltTubeCoherence1, total34. Audit counts by declaring module, not namespace, so generated constants such as the owned equalSphereNormalVector equation helper are included. Earlier local failures and the superseded audit remain honestly preserved. Necessary final rebuilds followed the added intrinsic basis equality and changed dependency; no unchanged reference bank was recompiled.

## Remaining geometry

The full product tube and its precise retained framing now agree. This does not extend a framing across a Whitney disk, construct a global Whitney disk/move or prove handle cancellation. Actual common-level working-group/ordering and earlier-band suppliers must still be supplied wherever their consumers require them; the current original wrapper deliberately quantifies genuine available configurations. Local two-tube transverse charts/immersed prescribed patches can consume this actual full tube directly once their actual meeting/transversality/curve conditions are established. Disk framing extension, full Whitney/DET/cancellation/product and the original theorem remain open. No literal closed-tube-complement identification or false regular band across q is claimed.
