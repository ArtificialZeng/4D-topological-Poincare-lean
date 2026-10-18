# General Hurewicz injectivity and the benchmark puncture

This research directory reuses the **general**, not just degree-two/three,
Hurewicz injectivity proof from the exact repository requested by the user:

- repository: <https://github.com/frenzymath/PoincareConjecture>
- snapshot: `62db01af9388dc1d9b56b66d6674f4c09b2318a2`
- endpoint: `PoincareLib/Topology/Homotopy/Hurewicz/HurewiczInjectivity.lean`,
  `Poincare.Topology.homotopyGroupSingularHomologyMap_injective`.

The imported theorem works in degree `n+2` for an arbitrary path-connected
space, assuming the based homotopy groups in degrees `1..n+1` are trivial.
It requires no manifold, CW, triangulation or smoothness hypothesis.

Only its recursive **34-source local import closure** was copied. The original
clone is unchanged. No complete three-dimensional project build was attempted.
`minimal-import-closure.json` records the original closure, its 5,484 source
lines, and the external imports. `topological-module-order.json` records the
actual 35-module official-4.35 build order, including one new compatibility
module. Existing Mathlib dependency targets were built as needed; the
main formalization and original reference sources were not edited.

## Genuine compatibility transport

Lean 4.35 uses the finite-support `Convexity.StdSimplex` as the domain of an
actual singular simplex. The source snapshot used the function-coordinate
simplex. `LegacySingularInterface.lean` uses the already compiled reference
`DifferentialGeometry.Topology.Simplex.Coordinates` homeomorphism
`coordinateHomeomorph`, whose maps commute with the ordered face and degeneracy
maps by `coordinateEquiv_map`. It conjugates the singular-simplex equivalence
along this homeomorphism. The actual `TopCat.toSSet`, singular chain complex,
coefficient object and homology definitions remain unchanged.

Research copies use `coordinateSet` for the old finite-coordinate geometry and
`legacyToSSetObjEquiv` for that conjugated equivalence. The only further proof
transport is the simplex homotopy on the lifted actual simplex, using the same
homeomorphism before the original prism argument. Other changes are current
Lean names (`ULift.ext`, `ite`/`dite`, `Sigma.ι_comp_desc`), explicit coercions,
and removal of an unused reflexivity alternative. `official435-port.patch`
is the exact source diff; `source-manifest.json` retains original and final
hashes. No theorem hypothesis was strengthened, and no axiom or `sorry` was
introduced.

## New result on the exact original input

`GeneralPunctureHomotopy.lean` proves:

1. The old integer coefficient object and the general Hurewicz coefficient
   object are **definitionally equal** (`rfl`).
2. The old positive singular homology object and the actual simplicial-set
   homology object are **definitionally equal** (`rfl`).
3. A simply connected acyclic space has trivial based homotopy groups in
   **every positive degree**, by strong induction using general Hurewicz
   injectivity and the actual vanishing homology object.
4. If `M` has precisely the benchmark Hausdorff topological `R⁴` atlas and an
   equivalence `M ≃ₕ S⁴`, then **every** puncture and every basepoint have
   trivial `π_n`, for all `n ≥ 1`.
5. Every map of every positive-dimensional standard sphere into every such
   puncture is null-homotopic, using the existing free-sphere bridge.

The principal name is
`Poincare4D.GeneralPunctureHomotopy.homotopyGroup_subsingleton_compl_singleton_of_homotopyEquiv_sphere4`.
The actual statement accepts `h`, `p`, `q`, `n`, `1 ≤ n`; it has no extra
contractibility, CW-type or geometric reconstruction input.

**This does not prove that a puncture is contractible, that it is `R⁴`, or the
four-dimensional Poincare theorem.** Obtaining an actual CW domination or
appropriate ANR/CW homotopy-type theorem and a general Whitehead argument is a
separate missing bridge. The new repository's dimension-three CW endpoint
cannot supply it directly for a four-manifold.

## Build and audit

The official toolchain is Lean **4.35.0**
(`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), using the stable project's pinned
Mathlib. All commands use `stable435/formal` as Lake project; no global
`PoincareLib` library registration is necessary for this isolated check.

From the workspace root:

```sh
PATH="$PWD/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" python3 research/general_hurewicz_puncture/verify_port.py
```

The script recompiles all 35 closure sources in dependency order, then compiles
the actual consumer and checks **all 138 named public declarations**, including
instances and the two definitional equalities, with `#print axioms`. It tracks
36 new proof sources plus seven exact pre-existing inputs before and after.
The final result is `evidence/verification.json`; raw outputs and requested
names are adjacent. `source-freeze.json` contains the exact 36-source freeze
and combined source hash. No full-repository success is inferred from this
minimal build.

For a direct consumer check from `stable435/formal`, set `LEAN_PATH` to both
absolute paths `research/general_hurewicz_puncture` and its `port` child, then
run `lake env lean <absolute path>/GeneralPunctureHomotopy.lean`. The same path
setting works for `evidence/AxiomAudit.lean`.

## Provenance and licensing boundary

Original `NOTICE`, `MODIFICATIONS.md`, the retained Apache-2.0 text and package
pins are copied verbatim under `provenance/`. That modification record says
`PoincareLib` itself was copied from
`frenzymath/Poincare-Conjecture@432c38f2aa5a30efb13871292d17b4a3309a496a`.
The exact requested snapshot and all original file bytes remain available in
the read-only clone and manifests.

The original notice expressly says its Apache terms apply to contributions
which specify that license and **do not assign a license to other material**.
This directory preserves that qualification; it does not invent an overall
license grant or erase attribution. The new compatibility module and consumer
are local formalization work. No external publication or submission was made.
