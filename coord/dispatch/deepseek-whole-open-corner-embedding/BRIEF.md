# DS106 — embedding of the SAME corner patch on the WHOLE open square

Task DS-106-WHOLE-OPEN-CORNER-EMBEDDING. DeepSeek existing isolated /Users/zeng/Lean4D-worktrees/deepseek-4, agent/deepseek-4. Exclusive NEW research/git_deepseek/DS-106-whole-open-corner-embedding/. Previous DS105 host3e28724d4e345a25b35dae98701c265aeb51ce3c finished correctly (math+allowned51 std3). Do not redo normal full-frame/derivative/normalquotient proofs. Codex root ACTUALLY compiled normed normal thickening IFT; its next actual H/C pullback is in disjoint actual_corner_thickening_chart/. It needs actual whole-W embedding to compare patch germs with the whole embedded image. This task supplies precisely that topological input, not a new chart/normalframe/disk.

Pinned actual prerequisites:
- Codex actual prescribed corner immersion10:080549c97ace23625879f52ad00efe59aedae23e; /Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_prescribed_corner_immersion/{PrescribedCornerImmersion,ActualTwoTubeCornerImmersion}.lean and objects/. Both math+allowned10/std3 passed official435.
- DS102 a98630c680cedf4c74a9319d71eaecb57d4a2f1d: SAME actual PrescribedPatchData, original H/eps/C and closed INNER square embedding. No ordinaryreviewwait.

Reuse EXACT generic ambient setup/open namespaces from Codex PrescribedCornerImmersion.lean and import ActualTwoTubeCornerImmersion. Namespace Poincare4D.WholeOpenCornerEmbedding. Variables actual X with T2Space, fixed actual halfspace4 atlas/IsManifold; actual O,T,Q,S,a,b as prior.

REQUIRED GENERIC precise type:
```lean
theorem prescribed_patch_isEmbedding {p:X}
    (C:ActualCornerChart O T Q S a b p) (A B:ℝ→X)
    (hA:ContMDiff 𝓘(ℝ,ℝ) (𝓡∂4) ∞ A)
    (hB:ContMDiff 𝓘(ℝ,ℝ) (𝓡∂4) ∞ B)
    (hAinj:Injective A) (hBinj:Injective B)
    (hAfirst:∀t:ℝ,A t∈range(normalSlice O T a))
    (hBsecond:∀t:ℝ,B t∈range(normalSlice Q S b))
    {ε:ℝ} (hε:0<ε) (H:(ℝ×ℝ)→X)
    (hH:PrescribedPatchData O T Q S a b C A B ε H) :
    Topology.IsEmbedding(fun z:{z:ℝ×ℝ // z∈openSquare ε}=>H z.val)
```

Exact spaces/definitions are prior source, not 𝓡∂4 text if notation requires 𝓡∂ 4. No shrink, new C/eps/H, added desired embedding, or stronger original curve hypothesis. Do not infer this from injective derivative or from INNER closedSquare hH.closed_embedding alone: both inferences are insufficient.

MANDATORY ACTUAL TWO-TUBE consumer: name exists_actual_two_tube_embedded_immersed_corner_patch, copy EXACT full telescope of Codex exists_actual_two_tube_immersed_prescribed_corner_patch (normal tubes, u/v/h/MeetTransverseAt, A/B global smooth/injective, actual0/memberships, actual nonzero velocities). Invoke THAT producer ONCE; retain SAME C,eps,H,hH and its whole-W derivative injectivity; append the generic whole-openSquare IsEmbedding above. Return all old conjuncts plus this new one. Do not reselect chart/patch/curves, silently strengthen a generic normal frame into a second tube, or take target embedding as premise. The generic producer alone is not full task completion.

Actual mathematical route (no new unproved topology theorem):
1. J=Ioo(-2eps)(2eps), K=Icc(-2eps)(2eps). Original A/B are globally continuous and injective. Their restrictions to COMPACT K are closed embeddings into T2 X. The literal J→K inclusion is an embedding, hence original restrictions A|J, B|J are embeddings. Do not assert globally injective ℝ→X is an embedding: that general statement is false. The bounded compact interval is essential.
2. hH.curves_source puts every actual J point inside C.chart.source. The actual open partial chart is a genuine homeomorphism between its source and target. Thus t↦C.chart(A t) and t↦C.chart(B t) are embeddings on J via source lift. Their first/second components vanish respectively on J by original plane-iff laws and original memberships. From the actual embeddings of (0,alpha(t)) and (beta(t),0), derive embeddings of alpha(t)=snd(C(A t)), beta(t)=fst(C(B t)); the coordinate-inclusion map has an explicit continuous left inverse, so no projection-injectivity guess is needed.
3. The product of these two curve embeddings, with coordinate swap, makes z↦(beta(z.2),alpha(z.1)) an embedding on W=J×J. Use the literal subtype/product homeomorphism if convenient; no new framework. hH.coordinates_target puts its entire image in C.chart.target.
4. The TRUE partial inverse C.chart.symm on target is an embedding into X. hH.formula identifies the SAME H with its composition with that mixed map. Therefore H restricted to WHOLE W is an embedding. This is a real topology proof, not a repackaging of hH.closed_embedding on the smaller closed square.

Source provenance: elementary compact-to-T2 embedding, product embeddings and actual open partial homeomorphism; directly consumed by local prescribed Whitney-corner geometry. No claim of a global Whitney disk/filling, boundary framing extension, Whitney move, DET, cancellation, product or Poincare completion.

FIRST tool writes OWN actual mathematical proof source/build setup. You may read the TWO direct source files in that same first writing call to copy exact setup/telescope; no plan-only/probe-only/API census. Compile actual source next; at most TWO narrow lookups AFTER concrete compiler errors. Preserve actual draft/diagnostic if blocked by step28, then truthful handoff. At most2mathmodules (generic +actualconsumer), plus Audit. No oldmath/Git/index/state/reference/toolchain edits or other workers.

Use official435 and exact Codex0805 environment (/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_prescribed_corner_immersion/environment.json); prefix OWN objects then actual Codex0805 objects, retain all inherited paths including DS102 andDS104. No reference recompile or whole-libraryhashscan. Own .gitignore objects/cache + !build/, !build/*.log,!build/*.json, excluded frommanifest.

Final8steps: all-owned module-ID Audit of EVERY new math declaration inclgenerated/private; standard3 only, reject ownedaxiom/unsafe/partial/implementedBy. Print actual collected allowed axioms, never descriptive literal sorryAx in successful log. Primary READY.build should be actual successful math compile, Audit separately source-bound. REPORT/verification/READY with all ownLeanhashes and successful actual math+Audit receipts/logs; actual argv/cwd/sourcebeforeafter/stability/time/loghash, fixed prerequisiteSHAs, exactfiles inclfinal logs/receipts; noobjects/cache/.gitignore/unrelated. Compact truthful evidence only, do not burn10steps rewriting metadata. Roothost commits after deadwriter, no fabricatedacceptance.
