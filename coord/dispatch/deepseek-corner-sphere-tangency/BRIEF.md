# DS107 — actual corner-chart derivative kernels and original sphere tangency

Task DS-107-CORNER-SPHERE-TANGENCY. DeepSeek existing isolated /Users/zeng/Lean4D-worktrees/deepseek-4, agent/deepseek-4. Exclusive NEW research/git_deepseek/DS-107-corner-sphere-tangency/. Prior DS106 draft preserved at3aa9e8c5c9826a28e4bea861002bba7b618c9c67; its single concrete subtype conversion was fixed and whole-open-embedding compiled in DISJOINT Codex actual_whole_open_corner_embedding. Do NOT redo DS106, IFT, whole-image charts, normal frames, or review tasks. No active old DeepSeek writer.

Pinned direct APIs only:
- actual corner chart53:16dd8b499e245292e566fe0eae4eaba8bf8c869a, /Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_transverse_sphere_corner_chart/{ActualPairedNormalProjection,ActualTransverseCornerChart}.lean.
- actual chart derivative10:080549c97ace23625879f52ad00efe59aedae23e, /Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_prescribed_corner_immersion/PrescribedCornerImmersion.lean. Import PrescribedCornerImmersion; inherited environment there, prefix own objects AND that actual scope objects; preserve inherited banks. Official Lean4.35.0, no dependency rebuild.

Namespace Poincare4D.CornerSphereTangency. Copy exact generic X/O/T/Q/S/a/b telescope/open namespaces from PrescribedCornerImmersion (real half-space4 ambient, genuine normal tubes). Use ActualCornerChart O T Q S a b p, NOT a replacement chart or assumed derivative equivalence.

REQUIRED precise producer signatures (qualify imported types/names as actual code requires):
```lean
theorem chart_derivative_eq_normal_pair {p:X}
 (C:ActualCornerChart O T Q S a b p) {x:X} (hx:x∈C.chart.source) :
 (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2×E2) C.chart x :
   TangentSpace (𝓡∂ 4) x →L[ℝ] E2×E2) =
 (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal O T) x).prod
 (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) x) := by ...

theorem chart_first_ker_eq_slice_range {p:X}
 (C:ActualCornerChart O T Q S a b p) (u:CellBoundary 3)
 (hx:normalSlice O T a u∈C.chart.source) :
 ((ContinuousLinearMap.fst ℝ E2 E2).comp
   (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2×E2) C.chart (normalSlice O T a u))).ker =
 (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T a) u).range := by ...
```
Second kernel same exact shape for v, original normalSlice Q S b v and ContinuousLinearMap.snd; no strengthened normal/tangent hypotheses.

Finally TWO genuine inverse-chart-vector corollaries: internally let D := (actual_chart_mdifferentiable O T Q S a b C).mfderiv hx, the actual chart continuous linear equivalence. At x=normalSlice O T a u, D.symm of genuine coordinate vector (0,ξ) lies in range mfderiv original FIRST normalSlice. At x=normalSlice Q S b v, D.symm(ξ,0) lies in original SECOND range. Convert coordinate vector through canonical NormedSpace.fromTangentSpace if tangent-fiber definitional coercion requires; do NOT insert arbitrary desired derivative/frame/ker certificate. State actual D in let or a definition constructed from C/hx; no extra D hypothesis. Quantify EVERY ξ:E2, not merely zero.

Real proof route: C.coordinate_eq is EqOn C.chart pairedNormal on OPEN C.chart.source. It gives eventual equality at hx. mfderiv congruence (genuine codomain tangent basepoint checked) + already proved pairedNormal_derivative yields first helper. Existing ambientNormal_ker_eq_slice_range ALREADY proves normal kernel=sphere tangent range; REUSE, do not reprove tube derivative/rank/transversality. Project actual paired differential, reduce fst/snd. For inverse vector use true D.apply_symm_apply and projection zero, then kernel equality. All helpers are valid at every actual source point, no chart shrink or new inputs.

Consumer already actual compiled: Codex same-patch normal frame099bbc555aac7ccc148081bc5997326eaa5080ec. On first original edge H(s,0)=A s, its normalvector1 is actual D^-1(0,J alpha-prime), hence tangent to original FIRST sphere. On second edge H(0,t)=B t, vector0=D^-1(J beta-prime,0), tangent to SECOND. Root owns that edge consumer disjointly; YOU provide the actual general kernel+inverse-vector producer ONLY. This is a real relative-edge condition, not global Whitney-framing extension/disk/DET/move/cancellation/product/Poincare. No claim original theorem complete.

FIRST tool writes actual OWN Lean mathematical source and build setup after ONLY direct reads above; compile actual source next. No plan-only/probe-only/broad API census. At most TWO narrow lookups AFTER compiler diagnostics. Prefer ONE mathmodule CornerSphereTangency.lean plus Audit, maximum3mathmodules. Preserve actual draft/error by step28 if blocked; no unchanged endless retry. No old sources/Git/index/state/otherworktree/toolchain/package edits, no worker launch. Own .gitignore objects/cache with !build/,!build/*.log,!build/*.json (exclude .gitignore frommanifest).

Final8steps: ALL-owned module-ID Audit including private/generated, only standard propext/Classical.choice/Quot.sound, reject ownaxiom/unsafe/partial/implementedBy. Never print descriptive forbidden-axiom word in successful log; list actual allowed collected axioms. Primary READY.build actual successful MATH compilation; Audit separately source-bound. REPORT/verification/READY_FOR_COMMIT.json exact repository-relative file manifest, all ownLean SHA, actual argv/cwd/start/end/sourcebeforeafter/stability/loghash, fixeddepSHAs; include actual final math+Audit logs/receipts; excludeobjects/cache/.gitignore/unrelated. Compact truthful evidence. Guardedhost commits only after writerexit; AUTHOR_COMPILED is not semanticacceptance. No auth/account/model/payment fallback.
