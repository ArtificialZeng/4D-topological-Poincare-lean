# Regular smooth source arcs on the actual sphere

Status: CP1_AND_CP2_AUTHOR_COMPILED_AND_ALL_OWNED_AUDITED. Independent milestone semantic acceptance remains separate.

## Exact results

`Poincare4D.RegularSphereArcsTakeover.exists_regular_smooth_planar_arc_avoiding_finite` returns γ:ℝ→ℂ with prescribed distinct endpoints outside an arbitrary finite set, global injectivity, global ContDiff∞, derivative nonzero at EVERY real parameter, and avoidance on the entire closed interval Icc0 1.

`Poincare4D.RegularSphereArcsTakeover.exists_regular_smooth_sphere_arc_avoiding_finset` is the unchanged DS096 final statement. For finite F on the actual `DifferentialGeometry.Topology.CellBoundary 3`, and distinct x,y outside F, it returns Γ:ℝ→CellBoundary3 with Γ0=x, Γ1=y, Injective Γ, ContDiff∞ of the ambient E3 coercion, everywhere nonzero ambient derivative, and avoidance of F on Icc0 1.

The polynomial is the existing exact parabolic family. Its coefficient has real part t, so its derivative coefficient has real part one. The finite bad-parameter selection is the existing one. The sphere proof uses the genuine stereographic inverse composed with continuous linear isometries; its ambient formula is `stereoInvFunAux`. The actual ambient forward `stereoToFun` is smooth off its denominator hyperplane. Sphere membership and actual pole avoidance exclude that hyperplane at every point of the curve. Differentiating the actual left-inverse identity forces a nonzero sphere derivative from the proved nonzero planar derivative.

## Attribution and provenance

- External DeepSeek DS096 supplied the two successful anonymous polynomial ContDiff and HasDerivAt proofs in `DS-096-regular-sphere-arcs/Probe.lean`, SHA256 `9cd7774f6cd7cf087b57a6d6cb79cadb37d64e341dbc9d34421ceb77d63352e7`, successful receipt `Probe-006.json`. Those proofs are reused with credit and only redundant tactics removed. Its worktree and historical failed attempts remain unchanged.
- External DeepSeek DS093 `WhitneyBoundaryArcs.lean`, proof `ad1971b05f0b531097135f49f9d43a1b72a9210d`, supplied the actual CellBoundary3/sphere identification, pole selection, stereographic endpoint/finite-set bookkeeping. This source is reused with credit; the old merely continuous topology is not counted again as a new theorem.
- Codex `ComplexFiniteArc.lean`, proof `f3659bb4af398413e2f8069a374fea04ccf7b2a2`, supplies the exact polynomial, its global injection and the finite bad-parameter producer. Its prior attribution is retained.
- Codex takeover adds named CP1 consumers, derivative nonvanishing, the exact CP2 theorem, ambient smoothness and the stereographic derivative argument, plus all-owned validation.
- `environment.json` copies the pinned DS095 environment and prepends only this new objects bank. The inherited environment path/hash are recorded. No dependency was rebuilt.

## Actual validation

Official Lean4.35.0: RegularPlanarArcs-003 and RegularSphereArcs-004 both exit0 with EMPTY logs. Audit-001 exits0 and examines all 8 declarations owned by the two mathematical modules, including compiler-generated/internal declarations. It rejects owned axioms, unsafe/partial declarations, implementedBy escape and any transitive axiom outside propext/Classical.choice/Quot.sound. Both headline #print axioms results are precisely the standard three. The successful source hashes, exact commands, absolute cwd/log paths, timestamps and log hashes are recorded in build receipts and READY_FOR_COMMIT.json.

## Remaining scope

This gives regular C∞ source arcs. It does not round the two surface-switching corners of a Whitney circle, give a Whitney disk, framing, actual working-level π1, embedding, Whitney move, cancellation, DET, Casson standardness, a proper product or the original Poincaré theorem. No global completion claim or percentage is made. Root will integrate the candidate at the next substantive milestone.
