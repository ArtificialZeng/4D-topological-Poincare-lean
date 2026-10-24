# Relative immersion with open control along the same homotopy

Task `CX-RESUME-RELATIVE-IMMERSION-OPEN-HOMOTOPY`, integration contract `08f0037bc`. Author: Codex proof engineer. Exclusive worktree `codex-3`, branch `agent/codex-3`. Exact target frozen and compiled before proof at `9dcd4d6ed`.

## Proved result and actual next consumer

The exact frozen `relativeImmersionOpenHomotopyTarget` is now proved, with no added success hypotheses. There are two independent compact sets: `S` contains the permitted smoothing region and its interior-valued image; `K ⊆ S` is where the final map must have injective differential. **There is no `U ⊆ K` requirement.** This allows an original closed disk to lie inside a larger modification region even when a plane extension is constant outside a larger disk.

For every finite family of compact source sets `A i` and open target sets `O i` with `MapsTo δ (A i) (O i)`, the same constructed continuous homotopy `H` from the original `δ` to the final globally smooth map `d` stays in `O i` on every `A i` at every time. No `A i ⊆ S` or `A i ⊆ U` assumption is made. The endpoint is immersed on `K`, remains interior-valued on `S`, and agrees with the old germs outside one compact `C ⊆ U`. The homotopy is pointwise fixed outside `U`.

This is the requested analytic supplier for the proposed actual original-C3 replacement. It does **not** construct the original closed-disk plane extension, the protected original C3 germ, or the actual marked torus-complement constraint. It does not assert a full original attaching collar, regular homotopy of the initially nonsmooth C3, Casson standardness, Whitney/DET, or full Poincare.

## Exports

Import `OpenHomotopyMain` from this scope's `objects` directory (place it before the preceding environment).

Namespace `Poincare4D.ActualRelativeImmersionOpenHomotopy`:

- `relativeImmersionOpenHomotopyTarget_holds : relativeImmersionOpenHomotopyTarget` — exact frozen target.
- `relativeImmersionOpenHomotopy_raw` — all raw quantifiers and conclusions expanded literally, including the **same H** all-time controls.
- `original_raw_consumer : Poincare4D.ManifoldRelativeImmersion.manifoldRelativeImmersionTarget` — actual application with `K=S` and the empty external index family, recovering the old raw contract. The proof does not assume a nonempty constraint family or a preselected successful chain.

The full literal type is in `source/OpenHomotopyTarget.lean`; `OpenHomotopyMain.lean` contains the expanded consumer. No old target or supplier was overwritten.

## Proof construction and reuse

1. `OpenHomotopyComposition` records a `ControlledReplacement` with one actual path. Its concatenation is `ContinuousMap.Homotopy.trans`; the two interval branches are checked explicitly for all-time open membership. Support unions and endpoint germ equality are retained.
2. `OpenHomotopyLocal` adapts the preceding `FiniteConstraintReplacements` construction to retain the `hfuturePath` output of the actual `chartPath_preserves_finite_constraints`. It exposes the same literal `chartPath`, using existing continuity and endpoint proofs. Smooth approximation is still `Continuous.exists_contDiff_approx`; local immersion repair is still `euclidean_repair_preserving_compact`. No Sard proof or approximation theorem is duplicated.
3. `OpenHomotopySmoothing` executes the actual finite smoothing induction. Its constraint index is the disjoint sum of all future chart-source conditions and the caller's arbitrary external conditions. Each step is composed with the preceding same-path witness.
4. `OpenHomotopyImmersion` executes the analogous rank-repair induction, protecting previously immersed compact cores. Bad-rank compactness and actual native chart patches are imported. The final rank set is `K`; only its inclusion in `S` is used for image interiority. The old unused `U ⊆ S` rank-stage condition is not replaced by an erroneous `U ⊆ K` condition.
5. `OpenHomotopyCore` smooths first, transports old rank on `K \ U` by exact germ equality, performs rank repair and concatenates the two controlled homotopies. `OpenHomotopyMain` exposes both literal new raw and old empty-family consumers.

`SOURCE_PROVENANCE.json` records exact source hashes and path commits for the preceding constructions adapted here. Those source files and their build objects were not edited or rebuilt.

## Validation

All eight selected modules compiled with the pinned official Lean 4.35.0 compiler, exit 0 and zero warnings:

| Module | Selected receipt |
|---|---|
| Target | `build/OpenHomotopyTarget-001.json` |
| Composition | `build/OpenHomotopyComposition-003.json` |
| Local constructions | `build/OpenHomotopyLocal-001.json` |
| Finite smoothing | `build/OpenHomotopySmoothing-001.json` |
| Finite immersion | `build/OpenHomotopyImmersion-001.json` |
| Exact producer | `build/OpenHomotopyCore-002.json` |
| Raw / empty-family consumers | `build/OpenHomotopyMain-001.json` |
| Final owned/safety gate | `build/AuditOpenHomotopy-001.json` |

The final gate covered **23 owned declarations**, including 4 generated and 0 private declarations; all use only `propext`, `Classical.choice`, `Quot.sound`. It checked the producer's exact frozen type, 15 real supplier dependencies, and a transitive closure of **50,070 constants with zero unsafe constants**. Owned axioms, `partial`, and `implementedBy` are rejected. The upstream closure contains 5 existing compiler implementation annotations; no owned implementation replacement was added. Kernel proof dependencies are std3.

`VALIDATION.json` records source/log/receipt hashes and confirms the target is byte-identical to its freeze commit. Selected build source and environment were unchanged during execution. Earlier parser/elaboration failures are retained as failed receipts; none is used as accepted proof evidence. No full dependency rebuild, other-author edit, new model dispatch, public push, or complete-theorem claim occurred.

## Honest remaining original-data work

Root's distinct scope must construct the actual continuous plane extension of the original disk and choose the original retained smooth immersed neighborhood, `S/K/N/U`, actual compact remainder and whole marked-torus complement. Those hypotheses must be proved and then passed into this result. The resulting disk's boundary may move unless an additional whole-collar or attaching-equivalence producer is proved. New opposing-map cap genericity/ledgers must be rebuilt for the changed map; old literal-map incidence equalities do not transfer automatically.
