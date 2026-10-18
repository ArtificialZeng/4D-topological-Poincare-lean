# Claude handoff: finite actual tubes and their generator homotopies

No new research is running. The Lean sources below are frozen and must not be silently replaced by assumptions about a tube, a generator, or a framing. These are research increments above the already verified canonical project; the root handoff states which increments have subsequently been integrated.

## Source batches

1. `research/finite_kink_generator_tubes/` (7 sources, 90 public declarations):
   - `FiniteGeneratorCorridor.lean`
   - `FiniteCorridorEmbeddings.lean`
   - `FiniteCommonGeneratorBlocks.lean`
   - `FiniteGeneratorTubes.lean`
   - `FiniteTubeBoundary.lean`
   - `FiniteTubeBoundaryInterior.lean`
   - `FiniteTubeCoreCoordinates.lean`
2. `research/finite_kink_tube_generators/` (4 sources, 42 public declarations):
   - `FiniteKinkCoreCircles.lean`
   - `FiniteCoreGraphCollapse.lean`
   - `FiniteOutsideArcProjection.lean`
   - `FiniteTubeGeneratorHomotopy.lean`

Each directory's `source-freeze.json` contains the exact SHA-256 manifest. All imports of canonical `Poincare4D` modules use the official stable project. The second batch imports the frozen first batch by its short research module name; keep both source directories and do not additionally load a canonical copy with the same declarations.

## Verified mathematical scope

For every natural number `n` and independent signs `sign : Fin n → Bool`, the first batch constructs actual mutually disjoint closed product tubes in the literal physical boundary of `FiniteKinkPlumbing.Space sign`. Circle times the open transverse disk is an open embedding into that same literal boundary. The entire-domain boundary predicate is proved on all local/outside representatives. Translation by `4*k` preserves complete port parameters; no squeezing or port permutation is used. The compact-core tube restriction genuinely produces positive radii, which may depend on `k`. The `n=0` families are empty without a nonemptiness hypothesis.

The second batch constructs the actual canonical core circles from the increasing source segment `4*k−1+2*t`: start label `true`, end label `false`. Exact finite core fibers prove each is a closed embedding and their entire images are disjoint. It proves

```lean
Poincare4D.FiniteKinkTubeGenerators.centerCircle_homotopic_canonicalCircle
  (sign : Fin n → Bool) (k : Fin n) :
  (Poincare4D.FiniteKinkGeneratorTubes.coreCircle sign k).Homotopic
    (Poincare4D.FiniteKinkCoreCircles.circleMap sign k)
```

This is the actual positive-direction free homotopy in the whole actual space. The local part is collapsed using the proved actual local and real-axis deformations, including the full negative phase and joins. The actual outside Bezier return gives the computed source parameter `1−smoothstep(1−t)`, with endpoints exactly `0` and `1`. Endpoint-preserving path reparametrization removes the stationary first half and this reparametrization. No degree or homotopy is supplied as a hypothesis.

## Verification and reproduction

Official toolchain: `toolchains/lean-4.35.0-darwin_aarch64`, Lean 4.35.0 commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`; project `stable435/formal`.

- First batch: `research/finite_kink_generator_tubes/evidence/verification.json`: author PASS, seven whole-source fresh-object checks with empty diagnostics, all 90 public axiom queries standard `{propext, Classical.choice, Quot.sound}`, 5080 actual import-header source hashes unchanged, no forbidden proof tokens and no unresolved imports.
- Second batch: `research/finite_kink_tube_generators/evidence/verification.json`: author PASS, four whole-source fresh-object checks with empty diagnostics, all 42 public axiom queries standard `{propext, Classical.choice, Quot.sound}`, 5087 actual import-header source hashes unchanged, no forbidden proof tokens or unresolved imports; the first batch's seven frozen dependency hashes also match.
- The root agent is independently reviewing the first batch. Its independent gate is distinct from these author checks. No independent peer PASS is claimed for the second batch here.

From the workspace root, rebuild the first batch's research objects, then run both full author gates:

```sh
python3 research/finite_kink_generator_tubes/check.py \
  FiniteGeneratorCorridor FiniteCorridorEmbeddings FiniteCommonGeneratorBlocks \
  FiniteGeneratorTubes FiniteTubeBoundary FiniteTubeBoundaryInterior FiniteTubeCoreCoordinates
python3 research/finite_kink_generator_tubes/verify.py
python3 research/finite_kink_tube_generators/verify.py
```

`check.py` produces the first batch's short-name `.olean` dependencies used by the second gate. Each `verify.py` independently compiles its own entire source batch into `evidence/objects`, queries every public declaration via `evidence/AxiomAudit.lean`, and hashes the complete actual import-header source closure before and after. The second gate also checks the first batch against its frozen expected hashes. Scripts do not invoke a full build of the external three-dimensional project.

## Remaining work

- A free homotopy is proved. No specified based connector, equality of based fundamental-group generators, or free-basis theorem for these tube centers is supplied in these batches. The independent finite fundamental-group computation is a separate agent's batch; a precise comparison can consume `FiniteKinkCoreCircles.circleMap_interval`.
- No preferred zero framing is proved. An actual product tube alone is insufficient to establish that claim.
- General Casson-handle/tree attachment, its relative standardness, and the final four-dimensional recognition are not completed by these increments. Do not present these local geometric results as a completed Poincaré theorem or submit them as such.
- Preserve canonical/source manifests and the distinction between initial checks, author gate, and independent peer gate when integrating. Import-only canonical promotion is allowed only with byte-identical mathematical proof bodies and a new integration gate.
