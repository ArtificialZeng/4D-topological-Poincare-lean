# PLAN4 — small-scale A2, before Lean

Claude leads; previous universal-preparation assembly conditional is superseded. Existing accepted/frozen Lean modules remain read-only. Work only in this scope. Original Poincare theorem incomplete.

Chosen initial cap: etaCap = 1/128 = 0.0078125 < 0.0092. Preparation will request this cap from junctionSmallTarget, keep that SAME eta in both cone maps, choose epsilon <= eta/16 and kappa/eta < 1/16. Numerical checks also sample the extremal kappa/eta = 1/16. They are diagnostics, not proofs. Profile sampling: delta=0.03, rho=0.06; lambda(s)=kappa*transition((s-delta)/(16*kappa)), Lipschitz <=1/8 using the review's numerical sup transition derivative <=2. No claim that this numeric profile is the formal supplier.

Reference roots: A = this scope/source; J = /Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_three_stage_smooth_atlas/source; S = /Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_parent_collar/source. Accepted supplier lines below are real declarations; explicitly named new steps are not supplied lemmas.

## 1. Cone membership
Project the cone to its base/normal radial coordinates. Both are convex combinations of the local and outside rows, with weight in [0,1]. Bound the negative-sign base sigma away from zero using 2*R*etaCap < gap/2, |Re zeta|<1/16 and regularized depth <=epsilon+kappa. Show local/outside base radii lie strictly between normalRadius and 1/2. The true-depth normal radius lies in [0,normalRadius] on the parent side. Apply disk_mem_of_polar. Restrict to the non-core branch only if a used inequality fails on an unused core point.
Constants: eta<=1/128, epsilon<=eta/16, kappa/eta<1/16, delta+epsilon<rho<1/16; 2*R(true)=2*pi+1/2. Need new explicit near-junction outside radial bounds and negative local base margin.
Suppliers: A/PCA2Coords2.lean:71 negative_base_bound, :138 parent_local_mem, :157 disk_mem_of_polar; A/PCA2Formula.lean:19 regDepth_le_add; J/HalfCollarAlgebra.lean:264 collarRadius_bounds; S/PCollStatementsR2.lean:45 jLocalR2 and :50 jPolarR2 definitions. Reviewer REVIEW_R2.md:66-71 gives the eta restriction, not a formal bound.

## 2. Boundary
Handle the trace branch by the actual attaching torus boundary law. On local/outside/cone branches identify boundary with the normal radius attaining normalRadius. For D>0 the used normal radius is strictly smaller; at D=0 it equals normalRadius provided the positive base-sign margin holds. Transfer the law through the local/outside inclusions and cdisk. Do not assume all polar zero-depth points are on the correct branch without the base margin.
Constants: same cap and depth constraints as membership; epsilon<delta and positive normal radius.
Suppliers: A/PCA2Separation.lean:85 pieceMap_trace, :100 local formula, :119 cone formula, :175 outside formula; J/JunctionDisk.lean:309 cdisk_interior_iff and :297 patchCoord_norms_reg; J/HalfCollarAlgebra.lean:191 collarRadialInv_radius. New work: exact block boundary-complement law and attaching-torus boundary producer.

## 3. Off outer mark
Locate each branch inside tube-k's translated corridor or its local patch. A cone lies in cReg(k,j) with base distance<1/2 and normal radius<=normalRadius; its whole base norm is below the block outer radius. Compare with the corrected outer mark's base radius/outer boundary locus. Trace points inherit the original marked-tube separation. Prove this in the same block quotient; do not infer it from polar Euclidean inequality alone.
Constants: etaCap and rho<1/16; the actual outerRadius n versus the k-th translated corridor.
Suppliers: J/JunctionDisk.lean:288 cReg_norm_lt and :105 cdisk_in_ne_lower; A/PCA2Coords2.lean:169 outside_mem. New lookup/producer: correctedMark image separation next to FiniteCorrectedOuterMark and FiniteKinkPlumbing, not yet assumed available.

## 4. Off tubes
First use boundary to force depth zero for a collision with an attaching torus. Core trace points can meet only their own original tube, by disjointness of explicit finite generator tubes. For the extended annulus, compare the actual inverse normal coordinate or the tube's normal-disk bound to force norm(zeta)<=delta, excluding annular collisions. For other labels use translated corridor/local patch disjointness.
Constants: delta is the actual tube radius, epsilon chosen within its protected/outside gap, rho<1/16 and etaCap. Need separation in the block quotient, including local self-plumbing.
Suppliers: A/PCA2Coords2.lean:25 coreTorus; A/PCA2Separation.lean:85 trace; J/JunctionDisk.lean:323 cdisk_not_core. New lookup/producer: explicitAttachMap tube-label disjointness; cdisk_not_core alone does not prove off_tubes.

## 5. Injectivity
Within one cone combine the small junction InjOn with jDisk angular-window injectivity and cdisk injectivity. In the local piece recover true depth/sigma/phases, then apply pcollInj_holds; in the outside piece use parentCoord injection on a phase window. Locate distinct pieces in ordered phase/corridor regions; prove adjacent images overlap only where their boundary formulas agree. Then recover the integer phase difference from phase reduction. The region-ordering lemma is NEW and cannot be replaced by local derivative invertibility.
Constants: etaCap, epsilon<=eta/16, kappa/eta<1/16, small actual transverse radius and angular windows. Need profile Lipschitz <=min(1/4,c).
Suppliers: S/PCollInj.lean:139 pcollInj_holds; J/JunctionDisk.lean:114 cdisk_injective and :385 jDisk_injOn; A/PCA2Separation.lean:31 phaseReduce and :33 periodicity. New work: cross-piece region separation and angular-window bounds.

## 6. Open embedding
Use continuity of each actual piece and agreement at all cuts, including the zero-depth closed core. Restrict global integer-shift injectivity to a phase window. Prove relative openness into the block from the actual local models: corner homeomorphism, negative cone IFT and its boundary-side extension, outside chart. Use IsOpenEmbedding.of_continuous_injective_isOpenMap. Ambient polar openness does not establish relative block openness at the closed core.
Constants: same cap, angular windows, and epsilon constraints. A3 excludes zero-depth closed-core points, which need the original trace model.
Suppliers: S/PCollHomeo.lean:307 pcollCornerHomeo_holds; A/PCA2Embedding.lean:24 uniform_neg_chart and :52 ambient_local (adapt the small data by projection); J/JunctionDisk.lean:133 continuous_cdisk and :198 isOpen_cdisk_image. New work: block-relative openness and closed-core gluing.

## 7. Negative smooth compatibility
At a negative-depth point choose its actual canonical block chart and actual branch formula. Compose the accepted smooth polar/corner/outside coordinates with that chart. For the inverse use the same chart expression's invertible derivative and Mathlib's smooth inverse-function theorem; prove equality with the canonical inverse on the actual overlap. Verify both compatOn directions separately. An inverse for a different local chart is not enough.
Constants: D>0, etaCap, angular domains and the same profile bounds. No zero-depth smoothness is claimed.
Suppliers: A/PCA2Smooth.lean:34 local_polar_contDiffAt_neg and :48 local_polar_contDiffOn_negWindow; A/PCA2Embedding.lean:24 smooth inverse; /Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_parent_collar_smooth/source/PCSOutside.lean:22 contDiff_outsideF and :87 pcollA3OutsideTarget_holds; J/JunctionCompat.lean:200 compat_par as a model, not a rev-2 producer. New work: actual canonical transition equalities and inverse derivative in the same chart.

## Numerical truth check
PENDING: run dev/num/check4.py before any new Lean probe/build. It samples both signs and junctions, all three polar inequalities on used cone points, radial monotonicity across the cone/local interface, and constrained cross-interface Newton collision searches. Any failure lowers etaCap and triggers a rerun. Results will be appended here with actual values.

### Completed numeric check (before new Lean)
`dev/num/check4.py` exited 0. Selected etaCap=1/128; no lowering required. 12 cases (both signs, both junctions, ratios 1/64,1/32,1/16), 2816 used-cone samples per case =33792 samples. Minimum base lower margin: 0.0715200581144; minimum base upper margin: 0.25; maximum normal excess: 0. Maximum radial slope across interface: -0.301240570796 (strictly negative). Newton collision search: 1200/1200 starts converged, zero accepted cone/local cross-domain collisions. Full numbers: dev/num/check4_results.json; model source: dev/num/model4.py (reviewer's float transcription). This does not prove global injectivity.

Formal refinement of item 1: before selecting eta, obtain an additional positive geometry threshold by compactness/continuity of the profile-independent local radial model and outside base norm on the closed zeta disk of radius 1/16. Their exact junction-slice base radius is portRadius. Request eta from junctionSmallTarget below the minimum of this threshold and 1/128. Bound the redesign correction by kappa, then use convexity of the radial inequalities. This avoids assuming an explicit global derivative/trigonometric bound; all selected scales still satisfy etaCap. SmallData will permit a caller-specified positive upper request <=etaCap.

### Formal item-3 result
ConeControl is compiled: a compact tube around parameter zero and the closed disk ||zeta||<=1/16 supplies one positive radial threshold for each sign/junction. ConeMem (269 lines) compiles and proves all three scalar inequalities when the requested eta<=controlRadius/2; it also proves the true-depth normal boundary law. Both core and non-core parent points satisfy membership, so accepted PieceParameters and pieceMap can be reused unchanged. SmallChoice selects precisely these bounded preparations; remaining named predicates will refer only to chosenTube outputs.

## Formal field checkpoint and remaining consistency argument
Boundary and off_outer are fully proved. Off_tubes is reduced to annular exclusion; inj is reduced to injectivity of the actual normalized map, with single-cone quotient injection proved under the stated angular bounds. Emb and smooth_neg have actual local polar producers but the global block-relative/canonical statements remain open. All four open predicates quantify only over chosenTube(hJ,sign,k,epsilon0,hpositive), which formally satisfies eta<=1/128, epsilon<=eta/16, kappa/eta<1/16, both actual analytic certificates, strict outside-strip room and all cone memberships. Thus the review's bad eta=1/32 regime is formally excluded.

Mathematical satisfiability route (NOT a completed verification): lift each raw piece to the own-label component of FiniteKinkGeneratorTubes.actualMap; actualMap is injective and oldMap records the label. This should exclude other labels. For the own label, the exact trace covers the original attaching tube; full injectivity relative to that fixed trace should exclude annular collisions. For injection, the local/cone models and their endpoint equalities still require the cross-piece region-ordering proof and angular bounds; for emb, phase windows have length 1/2 (not 1), so local embeddings alone do NOT give global injection. For smooth_neg, the inverse must be identified with each actual canonical block chart inverse. These missing steps prevent a proof of joint satisfiability of the four predicates. Numerical checks and the inhabited coordinate preparation are evidence only and do not certify these predicates. The final conditional, if compiled, must retain this limitation and must not count as an audited nonvacuous A2 resolution.

## Terminal item status
Items 0-3 complete, with actual cone membership and the correctly restricted small preparation. In item 4, boundary/off_outer complete; four remaining actual-output geometric predicates open with partial reductions. Item 5 compiles a conditional with exactly those predicates. Their joint satisfiability remains unverified, so the conditional is not claimed as an audited nonvacuous A2 resolution. Item 6 Audit4 official 001 exit 0, standard axioms only, old UniformAssemblyAvailable excluded from proof closure.
