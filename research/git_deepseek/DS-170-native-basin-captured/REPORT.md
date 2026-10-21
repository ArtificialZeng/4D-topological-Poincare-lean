# DS170 native basin/captured separation for the relative 0/1 bridge

Mathematical author DeepSeek, under the DS170 contract. The real consumer is the
native replacement of `DG/Morse/Cancellation/Setup/Bridge.lean:180`
`disjoint_basin_captured`. That reference theorem requires
`[I.Boundaryless]` and uses the reference `D.basin`/`D.captured` accessors via
`D.flow`; the actual five-dimensional `W = CappedCylinder (U : Set P)` has a
physical boundary, so the reference theorem cannot be instantiated. This scope
proves the corresponding genuine disjointness on the SAME original `W`, the
SAME actual `D`, and the SAME actual relative flow `F`, using the actual
index-zero model basin and the complete actual stable-slice saturation.

Module: `NativeBasinCaptured` (`source/NativeBasinCaptured.lean`).
Namespace: `Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow`.
Imported fixed module, unmodified: `NativeIndexZeroBasinTube`.

This scope does NOT duplicate Codex's bottom/basin separation, its next
classifier, or any arm/partner construction. It does not prove the bridge,
cancelling-pair, classification, cancellation, or the Poincaré theorem.

## Exact statements formalized

The context is exactly the imported package: `{P : Type} [TopologicalSpace P]
[ChartedSpace Euclidean4 P] [IsManifold (I(R,Euclidean4)) infinity P]
[T2Space P]`, `U : Opens P`, `W = CappedCylinder (U : Set P)`,
`g : W → ℝ`, `a b : ℝ`, `crit : Finset W`,
`D : GradientLikeStrip fiveModel g a b crit`, and
`F : RelativeGradientFlow D`. The necessary local `CappedBoundary` instances
and `fiveIsManifold` proof are copied from the imported header. No
`Boundaryless fiveModel` instance is created or imported.

1. The complete stable-slice saturation:

   ```lean
   def nativeCaptured (r : CappedCylinder (U:Set P)) (hr : r ∈ crit) :
       Set (CappedCylinder (U:Set P)) :=
     {x | ∃ T : ℝ, F.flow T x ∈ (D.chart r hr).χ ''
       {y | morseNorm 5 y < D.rm r hr ∧ negPart (D.chart r hr).hk y = 0}}
   ```

   The time `T` is any real number. This is a full orbit saturation of the
   actual open negative-half model ball, not a successful-pair certificate,
   a terminal classifier, or an assumed entry.

2. Exact flow invariance for every real time:

   ```lean
   theorem flow_mem_nativeCaptured_iff {r : CappedCylinder (U:Set P)}
       {hr : r ∈ crit} (x : CappedCylinder (U:Set P)) (t : ℝ) :
       F.flow t x ∈ F.nativeCaptured r hr ↔ x ∈ F.nativeCaptured r hr
   ```

   No openness of `nativeCaptured` is asserted; it is generally not open.

3. The genuine disjointness replacing `Bridge.lean:180`:

   ```lean
   theorem disjoint_indexZeroBasin_nativeCaptured
       {p r : CappedCylinder (U:Set P)} {hp : p ∈ crit} {hr : r ∈ crit}
       (hk : (D.chart p hp).k = 0) (hpr : p ≠ r) :
       Disjoint (F.indexZeroBasin p hp) (F.nativeCaptured r hr)
   ```

   Both set memberships in a hypothetical intersection supply their own
   actual entries. There is no entry-existence, desired-disjointness,
   cancellingPair, compact-strip-SC/connectedness, Boundaryless, or additional
   whole-flow-control hypothesis.

## Proof method

`flow_mem_nativeCaptured_iff` is read directly off `F.add`
(`F.flow t (F.flow s x) = F.flow (s+t) x`). For the forward direction, a
witness `T` for `F.flow t x` becomes the witness `T + t` for `x`; for the
reverse direction, a witness `T` for `x` becomes `T - t` for `F.flow t x`.
Both use only `F.add` and real ring arithmetic.

For the disjointness, suppose `x` lies in both sets. Let `T` be the actual
stable-slice entry time for `r`, with
`F.flow T x = χ_r y` and
`morseNorm 5 y < D.rm r hr`, `negPart hk_r y = 0`. Put `S = max T 0`. Since
the basin is invariant under the actual flow,
`F.flow S x ∈ F.indexZeroBasin p hp` by the public
`F.flow_mem_indexZeroBasin_iff hk S`. Choose its actual basin entry `s ≥ 0`,
so `F.flow s (F.flow S x)` lies in `p`'s small model ball. Then `s + S ≥ T`,
and the inherited real model confinement
`F.flow_mem_of_negPart_eq_zero` at time `s + S - T` puts the SAME actual orbit
in `r`'s model slice. Rewriting with `F.add` and `ring` identifies that orbit
with `F.flow (s + S) x`. Both resulting points lie in the original full chart
balls: each `morseNorm < D.rm` ball is contained in the corresponding
`Metric.ball 0 R'` by `mem_ball_of_morseNorm_lt` and `D.rm_lt_R'`. The existing
field `D.disjoint p hp r hr hpr` then gives the contradiction.

This route uses the public basin flow invariance and the inherited real model
confinement. It does not duplicate or invoke the private
`index_zero_negPart` lemma and does not assume any desired basin certificate.

## Build and gate

The prepared environment uses the official Lean 4.35.0 toolchain, Mathlib pin
`56a005855ea17e0b0958f73ec801ae140b0a1679`, and the fixed Codex objects in
`environment/environment.json`. The build script is the prepared
`environment/build.py`; it was not modified.

- `python3 environment/build.py NativeBasinCaptured` first produced two
  diagnostic failures (`NativeBasinCaptured-001`, `NativeBasinCaptured-002`:
  one invalid field projection and one docstring/`omit` ordering error), both
  preserved with their logs. The successful main is
  `build/NativeBasinCaptured-003.json`, exit code `0`, with an empty log
  (`build/NativeBasinCaptured-003.log`, the 0-byte SHA-256).
- `python3 environment/build.py Audit` produced exactly one successful strict
  audit, `build/Audit-001.json`, exit code `0`, log
  `build/Audit-001.log`.
- The audit scans EVERY declaration owned by module `NativeBasinCaptured`
  (including the private local instance and compiler-generated internal
  declarations), rejects owned axioms, unsafe, partial, and `implementedBy`
  declarations, and requires every dependency to lie in
  `{propext, Classical.choice, Quot.sound}`. It found 6 owned declarations,
  0 owned axioms, 0 unsafe/partial/implementedBy declarations, and only the
  standard triple.
- The audit log prints the terminal type and `#print axioms` result for each of
  the three public declarations: `nativeCaptured`,
  `flow_mem_nativeCaptured_iff`, and
  `disjoint_indexZeroBasin_nativeCaptured`. All three depend only on
  `[propext, Classical.choice, Quot.sound]`.

## Exact source dependencies and commits

- Imported `NativeIndexZeroBasinTube`, used unmodified from
  `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_relative_low_handle_elimination/source/NativeIndexZeroBasinTube.lean`,
  Codex commit `48c3b96468e27f69cbe67cf44f53d1a40f7f71fe`. Its source SHA-256
  recorded by the imported package is
  `e263c839bd9b75c48fcc2d686e19452653f65078c66ab284858d4f1257dff272`.
- Inherited `NativeModelFlowConfinement` (in particular
  `flow_mem_of_negPart_eq_zero`), used unmodified from the frozen
  `native_relative_critical_swap` supplier commit
  `ff37ddebe2440f0f11897ca7529f34c79ab7acb8`, as recorded in the imported
  package's `source-manifest.json`.
- The earlier original native dynamics commit
  `bb3bbbfac392f32aabcfef9e6622dc47235b5e3f` is upstream of that inherited
  package but is not directly imported or rebuilt here.
- No dependency was rebuilt; no reference module or boundaryless accessor was
  loaded for a new proof.

## Residual premises

The theorem is conditional only on the exact fixed context above, on
`p r ∈ crit`, on the index-zero hypothesis `(D.chart p hp).k = 0`, on
`p ≠ r`, and on the two set memberships being intersected. In particular:

- `F.indexZeroBasin p hp` is Codex's already-proved actual open basin with its
  actual finite-time entry definition;
- `F.nativeCaptured r hr` is the literal complete stable-slice saturation
  defined here, and its membership supplies the actual entry time `T`;
- the chart disjointness and the real confinement are inherited facts of the
  SAME `D` and `F`;
- no new geometric existence, connectedness, compact-strip, or boundary
  hypothesis is introduced.

## Scope limits / non-claims

This scope does not assert or construct an actual index-one arm or partner, a
`goodPair`, a bridge, a component classifier, `exists_isClassFun_base`, a
cancelling pair, bottom/basin separation, a working-level simple-connectivity
result, the relative 0/1 elimination, or any part of the Poincaré theorem. It
does not claim that `nativeCaptured` is open, and it does not instantiate or
fabricate a `Boundaryless` five-dimensional model. Root owns Git and
integration; no Git command was run and no other scope or shared file was
edited.

## Files

`READY_FOR_COMMIT.json` lists only repo-relative files and excludes
`objects/`, caches, and `.gitignore`. It includes the two source files (main
module and strict audit), both prepared environment files, all actual main and
audit receipts/logs, this report, `READY.md`, and itself. The successful
receipts (`NativeBasinCaptured-003.json`, `Audit-001.json`) are copied
unchanged, so their absolute `cwd`, `command`, `log_path`, `olean_path`, and
hash fields are preserved exactly.
