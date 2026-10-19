# Original handle-model chart instances

This scope provides verified concrete applications of existing Mathlib APIs.
It does not reprove finite-dimensional classification or new handle geometry.

`import OriginalModelChartInstances`, namespace
`LashofOriginalModelChartInstances`:

- `twoToEuclidean4 : Two.Space ≃L[Real] Poincare4D.Euclidean4`
- `threeToEuclidean4 : Three.Space ≃L[Real] Poincare4D.Euclidean4`
- use their `.toHomeomorph` for actual target transport;
- `twoChartedSpace M` / `threeChartedSpace M`, given the existing
  `[TopologicalSpace M] [ChartedSpace Euclidean4 M]`;
- `euclideanChartedSpaceOnTwo` / `euclideanChartedSpaceOnThree` install
  Euclidean4 charts on the original model source itself.

Install these explicitly with local `letI`; no global instance is registered.
The original TopologicalSpace M is a parameter and is never replaced. The
linear maps use the original product max norm; no WithLp norm substitution.
Mathlib already proves the required facts: ContinuousLinearEquiv.ofFinrankEq,
Homeomorph.chartedSpace, and ChartedSpace.comp. The original finrank_space
lemmas supply dimension; the project standard Euclidean4 is literally
EuclideanSpace Real (Fin 4), and the one-handle already uses this type.

`ConsumerSmoke.lean` checks seven actual uses: the standard type identity;
the two general-M/Q model isos; both original differential squares; and both
model-source self-atlas/model-isomorphism combinations. All original carrier
sets are arbitrary and unchanged. This smoke is not a new milestone theorem.

Official Lean 4.35.0 final receipts: OriginalModelChartInstances-002,
ConsumerSmoke-002; zero warnings. Seven public definitions audited with only
propext, Classical.choice, Quot.sound. Earlier warning-only runs are preserved
as history and excluded from acceptance. Exact hashes: author-verification.json.

Consumer: root's chart_handle_comparison. Global relative adjoining and
Freedman Poincare remain separate; no full theorem claim.
