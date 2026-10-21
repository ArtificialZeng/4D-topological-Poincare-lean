# DS175 — maximal visited critical point eliminates the dynamic middle input

Owner DeepSeek, existing worktree /Users/zeng/Lean4D-worktrees/deepseek-4, agent/deepseek-4. Exclusive NEW research/git_deepseek/DS-175-native-noball-tube/. Module NativeNoBallOfTubePoint. The actual previous DS174 is frozen f53094fe6cbe6b0c8c23319cf7f2abc63f7238ff; do not redo epsilon/minimum/shrink. Claude owns finite StageInv.step and descending induction. Root owns native_pair_tube_control open thickening+whole compact-time halfBalls avoidance. You own ONLY the independent finite maximal-visited-point argument below (reference EqualIndexPosition.lean1327–1383).

Import NativeArmAvoidsOfTube, fixed DS1735f40832d3d00fe458446ee1c649039b22353a6a6, supplied objects already in environment. Reuse its same P/U/g/a/b/crit/fiveModel native context and private Prop manifold instance. Do NOT import/rebuild reference EqualIndexPosition or a new reference bank; the two tiny omitted-Boundaryless height facts may be inlined from formulas if unavailable. Direct reading only reference1327–1383 plus tiny height facts at392 and1212, DS173 theorem header43–81 and its immediate proof if a compiler diagnostic requires. No full-library search before an actual compiler error.

Exact desired theorem no_ball_of_tube_point on the original W=CappedCylinder (U:Set P):

{E : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow E)
(hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {S : Finset W} {eps : ℝ} (heps : 0<eps)
(hgap : forall p in crit, forall q in crit, g p<g q ->g p+40*eps<g q)
(hab : forall p in crit,a+40*eps<g p and g p+40*eps<b)
(hinj : forall p in crit,forall q in crit,g p=g q ->p=q)
(hmid : forall m in crit,forall q in S,forall q' in S,g q<g m ->g m<g q' ->m in S)
{rho : ℝ} (hrho : 0<rho) (hrhoeps : 4*rho^2<eps)
(hE2 : forall q hq,(E.chart q hq).r0=rho/2)
(hE3 : forall q hq,q in S ->E.rm q hq^2=32*eps)
{delta0 : ℝ} (hdeltaeps : delta0<=eps) (hrhodelta : (2*rho)^4<=2*eps*delta0)
(htube : forall q hq q' hq',q in S ->q' in S ->g q<g q' ->
 Disjoint (F.flow (g q+eps-(g q+33*eps)) '' ((E.chart q hq).chi '' E.rightTube q hq eps delta0))
 (F.flow (g q'-eps-(g q+33*eps)) '' ((E.chart q' hq').chi '' E.leftTube q' hq' eps delta0)))
{q':W} (hq':q' in crit) (hq'S:q' in S) {e:W}
(he:e in (E.chart q' hq').chi '' E.leftTube q' hq' eps delta0) :
 forall q hq,q in S ->g q<g q' ->forall t,0<=t ->
 F.flow t e notin (E.chart q hq).chi '' {z | morseNorm 5 z<rho}.

Use real Lean symbols χ, r₀, ∈, ∧, ∀, →, ε, ρ as appropriate. All hq membership proofs in g-only statements must have explicit binder type (hq:q∈crit), not an uninferable unused binder. S⊆crit/k=1 characterization is NOT used by this local proof, so do not add a redundant or false assumption. Actual hq/hq' retain original crit membership. hmid is STATIC value-interval closure of S, NOT any trajectory avoidance.

Faithful proof: hgap+hinj yield hfar; E.hrm andhE3 yieldselected4eps<=R². Compute g(e)=g(q')-eps from leftTube norm bound/hδeps, hR4, E.chart.hnorm and morseNormalForm_split (reference1212; inline if unavailable). Compute all-critical smallBall height interval±eps/4 from r0=rho/2 and4rho²<eps (reference392; direct negPart/posPart norm-square identity proof 10lines, no new general side lane). For a supposed visited lower q define finite A of actually visited S points with g q<=g m<g q', using ∃nonnegative actual F time entering original rho-ball. Finset.exists_max_image chooses highest visited m0. Call DS173 Poincare4D.NativeRelativeCriticalSwap.arm_avoids_of_tube with F'=Ft=F, r'=2rho, c=g m0+33eps; charts,k,V identical by rfl. Discharge its local DYNAMIC middle-avoidance premise from maximality: static hmid puts intermediate p' in S, E.smallBall radiusrho/2 subsetrho-ball puts p' in A, contradiction to highest height. Do not leave that premise as input. Return the actual all nonnegative-time rho-ball avoidance.

Consumer: actual finite-stage tube geometry (Claude+root) will supply same E/F, rho, delta0, rm32eps. The theorem then removes the local induction hypothesis and gives global lower selected smallBall avoidance (rho/2<rho); the common-epsilon bridge400413076 consumes it at selected index-one points. No proof of tubes/StageInv exists just from this lemma, and no no_ball negative-time companion/cancellation/product/Poincare claim.

Compile python3 environment/build.py NativeNoBallOfTubePoint. After actual mainPASS run ONE strict all-owned Audit.lean (example previous DS174 source/Audit.lean; update module and actual terminal) rejecting customaxiom/unsafe/partial/implementedBy and allowing only standard3; print final type/axioms, no optional negative controls. python3 environment/build.py Audit. REPORT.md then supplied environment/finalize.py. Exact READY_FOR_COMMIT.json, host owns Git. All changed .lean must be in source manifest; temporary probes .lean.txt not straybuild Lean. Preserve failed attempt evidence. Aim first actual source before step8, main by25, audit/report/finalizer before bounded40. No account/model/payment/API/globalpermissions change, no public push or direct Git.
