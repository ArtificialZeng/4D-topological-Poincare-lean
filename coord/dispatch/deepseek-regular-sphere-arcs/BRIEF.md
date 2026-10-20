# DS096 — regular smooth arcs on the original sphere

Owner DeepSeek, existing isolated deepseek-4 worktree/branch agent/deepseek-4. Write exclusively research/git_deepseek/DS-096-regular-sphere-arcs/. Original theorem remains incomplete. This task discharges a real missing regularity input of the Whitney-boundary construction: DS093 and DS095 currently provide continuous injective source arcs, not smooth regular arcs. No other author owns this source-arc regularity task.

## Exact final theorem

```lean
open DifferentialGeometry.Topology
-- E3 := EuclideanSpace ℝ (Fin 3)
theorem exists_regular_smooth_sphere_arc_avoiding_finset
  (F : Finset (CellBoundary 3)) (x y : CellBoundary 3)
  (hxy : x ≠ y) (hx : x ∉ F) (hy : y ∉ F) :
  ∃ Γ : ℝ → CellBoundary 3,
    Γ 0 = x ∧ Γ 1 = y ∧ Function.Injective Γ ∧
    ContDiff ℝ ∞ (fun t => (Γ t : EuclideanSpace ℝ (Fin 3))) ∧
    (∀ t : ℝ, deriv (fun t => (Γ t : EuclideanSpace ℝ (Fin 3))) t ≠ 0) ∧
    ∀ t ∈ Set.Icc (0:ℝ) 1, Γ t ∉ F
```

CP1 prove the corresponding smooth regular planar arc with Γ:ℝ→ℂ, arbitrary finite B, endpoints p≠q outsideB. REUSE the exact polynomial `WhitneyArcHints.arc p q c t` and the finite badParameter selection from /Users/zeng/Lean4D-worktrees/codex/research/git_codex/whitney_arc_api_hints/ComplexFiniteArc.lean (f3659bb4af398413e2f8069a374fea04ccf7b2a2). It is globally injective; its real coefficient coordinate equals t, so derivative cannot vanish. Explicit derivative is `(1 + (c*(1-2*t):ℝ)*Complex.I)*(q-p)`. ContDiff polynomial is direct; no polygonal smoothing or search for a new arc model.

CP2 reuse the actual pole selection/stereographic construction from /Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-093-whitney-boundary-arcs/WhitneyBoundaryArcs.lean (ad1971b05f0b531097135f49f9d43a1b72a9210d), with the new CP1 Γ rather than opaque merely continuous Path. Preserve actual CellBoundary3, endpoint and finite-set data. Keep source credit for this old construction; novelty is the proved global ambient smoothness/nonzero derivative, not repetition of its topology.

## Exact smooth stereographic APIs

Only named source /Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib/Mathlib/Geometry/Manifold/Instances/Sphere.lean is needed:
* `stereoInvFunAux v` explicit `(norm(w)^2+4)^(-1) • (4•w+(norm(w)^2-4)•v)`; `contDiff_stereoInvFunAux` proves global smoothness.
* `stereographic'` is stereo composed with OrthonormalBasis.fromOrthogonalSpanSingleton repr. Unfold only the named map to see the ambient inverse equals stereoInvFunAux composed with continuous linear isometries.
* `stereoToFun v` is an ambient function E3→(ℝ∙v)ᗮ; `contDiffOn_stereoToFun` on `{x|innerSL ℝ v x ≠1}`. `stereo_right_inv` gives forward∘inverse=id and `stereoInvFun_ne_north_pole` proves the inverse avoids the pole.
* Derivative nonzero can be proved by differentiating this actual left-inverse identity: a zero ambient derivative of pulled-back Γ would force planar Γ'=0. Need justify denominator nonzero at the sphere image from actual pole avoidance, no new smooth-inverse input.

Use DS095 environment /Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-095-actual-whitney-circle/environment.json plus this new objects bank. Write source and compile CP1 early, then CP2 using concrete compiler errors. Do not scan unrelated coordination/history, clone repositories, rebuild references or reprove quotient circles.

## Handoff

Official Lean4.35 main+all-owned std3/safety Audit must actually compile. Create .gitignore with objects/, __pycache__/, !build/, !build/*.log and !build/*.json, so exact host commit can include successful log evidence. Before optional polish create READY_FOR_COMMIT.json listing ALL changed Lean files/source hashes, exact successful main/audit receipts+logs, environment.json/build.py/RESULT.md and manifest itself. `build` MUST include command list, cwd absolute, exit_code0, finished_at from actual receipt file timestamp, log_path absolute and exact log_sha256. No missing timestamp. Do not perform Git mutations; guarded host commits after author exits. No sorry/admit/custom axiom/unsafe/partial escape, hidden smooth arc or desired regularity assumption.

This result gives regular C-infinity source arcs. It does NOT round the two surface-switching corners of the Whitney circle, produce a Whitney disk, framing, actual working-level pi1, embedding, move, cancellation, DET or Poincare.
