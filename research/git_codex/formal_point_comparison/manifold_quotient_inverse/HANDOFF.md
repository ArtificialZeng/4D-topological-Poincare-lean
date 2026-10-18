# Actual quotient point inverse with general manifold target

Source: `ManifoldPointInverse.lean` (251 lines), SHA-256
`e8e180dde4214f6b05e3d90c70b4b0e5ef6e6e848f25f34482464d159e5d7a69`.
Namespace: `LashofFormalManifoldPointInverse`.

The main canonical map is

```lean
pointInverse (F : FormalGerm (E := E) A E Q ({0} : Set E)) :
  LashofRegularGerms.Germ A E Q ({0} : Set E)
```

Here `E` is a finite-dimensional real inner-product space, `A` is compact
Hausdorff, and `Q` has only `TopologicalSpace Q` and `ChartedSpace E Q`.
There is no supplied local inverse, target chart, global base extension,
or inverse/naturality certificate. The spatial germ is still at the
original zero of `E`, with the original ambient tangent microbundles.

Public interfaces:

- `PointInverse`: one actual uniform zero-fibre neighborhood, both source
  memberships, and literal equality of `Q × Q` values.
- `exists_uniform_origin_agreement`, `point_inverse_unique`: extract a
  true source tube from original formal agreement, then take second
  coordinates of paired values on the intersection of the three actual
  neighborhoods to prove regular-germ uniqueness.
- `exists_point_inverse`: directly consumes the now-compiled general-`Q`
  local producer; no producer hypothesis survives.
- `pointInverse`, `pointInverse_germ`, `pointInverse_eq_of_point_inverse`:
  quotient descent and the formula for any actual local inverse.
- `pointInverse_regularDifferential g`: the literal retraction
  `pointInverse (regularDifferential g) = g` for every original regular germ.
- `pointInverse_relation_reparam`, `pointInverse_reparam`: actual
  pullback along arbitrary continuous `q : C(B,A)` between compact Hausdorff
  parameter spaces. A fresh source tube is produced for the selected new
  ambient differential; strict equality of independently chosen sources
  is not assumed.

The proof extends the frozen Euclidean-target
`PointInverseUniqueness.lean` and `CanonicalPointInverse.lean` arguments.
Only the target values change to `Q × Q`; no common target chart is needed.
The actual local producer remains credited to `supported_avoidance`:
`ManifoldLocalPointInverse.lean`, source SHA
`c408f7733a49a7510dba9ec085cd81346ed45ac8d91b81a80a5debf50f9270a3`,
author FINAL hash
`2e6af630afabf9788bb8b4cf10dc1ae648d788f60139767a06dfc2016c0b3039`.

Validation: `build/ManifoldPointInverse-002.json` / `.log` record official
Lean 4.35.0 exit 0 in 2.98 seconds, with no diagnostics. The six printed
terminals use only `propext`, `Classical.choice`, `Quot.sound`.
Run 001 already compiled the full proof; its one unused chart-instance
warning is retained, and run 002 omits that unused assumption from the
paired-value helper. `SOURCE_FREEZE.json` binds the successful source,
receipt, and own object. This is author compilation, not independent review.

Import `ManifoldPointInverse` using `environment.json` or prepend
`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/formal_point_comparison/manifold_quotient_inverse/objects`
to the recorded producer environment. No old source/object, Git state, or
other scope was modified. General simplicial inverse and final equivalence
assembly remain root's work; this module does not itself claim those or a
comparison on an entire spatial cell.
