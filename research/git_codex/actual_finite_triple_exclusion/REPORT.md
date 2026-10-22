# Actual finite relative triple exclusion — author checkpoint

Status: **raw target and original continuous-map consumer proved; ALL167 owned declarations PASS**.
Official Lean 4.35.0. No Git was run by this author. Root owns commits and milestone review.

## Exact result and limits

`Poincare4D.ActualFiniteTripleExclusion.finiteTripleExclusionTarget_holds` consumes the original globally smooth
`d : ℂ → X`, compact `S`, open permitted region `U`, actual native rank/interiority on `S`,
`NativeSelfTransverse d S`, and `InjOn d (S \ U)`.
The target is the real four-dimensional manifold with its original `JFour` half-space model.

It produces a globally smooth map `β : ℂ → X` with native rank/interiority/self-transversality on `S`,
full `RelativeReplacement d β U`, **no three distinct ORIGINAL points of `S` having one image**,
finite actual ordered self-pairs, their actual swap involution, and finite double-point images.
Neither a finite chart/bump cover, a successful parameter, a triple-free replacement, nor a whole-image
chart is an input. `Boundaryless X` is never added.

`original_three_distinct_preimages_absent` independently elaborates the literal three-point conclusion:

```lean
∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z →
  ¬ (β x = β y ∧ β x = β z)
```

`original_continuous_map_finite_general_position` starts with the original continuous `δ`, compact
relative approximation data, native rank outside `U`, original interior image, and protected injectivity.
It composes the already proved actual relative approximation/immersion/self-transversality producer
with this no-triple result. Protected injectivity transfers by actual unchanged germs; actual relative
homotopies and compact supports compose. No smoothing theorem for four-manifolds is assumed here.

This result is **on the specified compact source `S`**. It is not a global no-triple claim on all of `ℂ`,
a prescribed Whitney-corner identification, a normal framing, a framed immersed Whitney disk,
embedded disks, DET, or the final Poincaré theorem. Those project obligations remain separate.

## Actual proof path

1. Existing finite-transverse-self-pair geometry yields a finite set of actual original ordered pairs.
   An actual triple is an image of two such pairs with a shared first source; hence the actual ordered
   triple set is finite. No finite triple set is supplied as a success certificate.
2. Protected injectivity forces at least two of each triple's three distinct sources into `U`.
   Genuine source-coordinate permutation homeomorphisms orient those two first. The third may remain
   protected. Actual same-image and no-triple equivalences are proved for each permutation.
3. The existing actual local geometric producer constructs two disjoint smooth compact bumps in the
   original source and one actual native interior chart. We construct a compact original triple core,
   an open oriented triple buffer, and a compact source buffer containing BOTH bump supports and ALL
   THREE buffer projections. All buffer image/plateau conditions are proved from the raw original map.
4. Enumerate the actual finite set only after these packets exist. Build ONE ordered master family
   with two CONSECUTIVE coordinates per packet. It is fixed before the uniform near-diagonal scale.
   The exact two-coordinate-update equation is proved for this literal finite fold. Disjoint bump
   supports make the nested same-chart patches exactly the SUM patch even outside the chart; this
   equality has no target-containment premise.
5. Root's actual `tripleMasterBallTarget_holds` supplies one small master ball preserving native rank,
   interior image, ALL self-transversality, uniform near-diagonal injectivity, and every intermediate
   prefix's future chart conditions. It consumes original transverse geometry, not a desired-family
   certificate.
6. Only NOW define the compact pairwise-separated triple region and its residual outside all original
   core interiors. This residual has no old triple, proved using the actual original cover.
7. The finite selector updates two coordinates at each stage and uses an actual arbitrary open master
   parameter gate. Pball's proved fixed two-bump step uses Sard for a real-dimension `6 → 8` double
   difference map, clears the new open buffer, and preserves the entire old COMPACT residual plus prior
   compact cores. Earlier perturbations need not leave the current centre a triple. Original coordinate
   permutations transport both prior regions and the new no-triple conclusion.
8. Uniform near-diagonal injectivity excludes triples outside the separated region. Inside it, the
   compact residual/core partition is actually triple-free. Radial master parameters supply full
   compact-support germs and a relative homotopy on the original target.

The mathematical source is finite relative general position via Sard, with the actual source/target
dimensions checked in the local supplier. Pinned original manifold patch/Sard APIs and actual supplier
declarations are recorded in `SUPPLIER_PINS.json`; no imported theorem is replaced by a new axiom.

## Files and exact actual builds

| Module | Result | Successful current receipt |
|---|---|---|
| `FiniteTripleExclusionTarget` | raw target, frozen before proof | `build/FiniteTripleExclusionTarget-002.json` |
| `OriginalTripleGeometry` | actual finite triple set and two-movable permutation | `build/OriginalTripleGeometry-002.json` |
| `OriginalTriplePacket` | genuine packet, compact buffers, original finite cover | `build/OriginalTriplePacket-002.json` |
| `TripleMasterAlgebra` | actual 2n master, prefix/update/SUM equality | `build/TripleMasterAlgebra-005.json` |
| `TripleResidualStability` | actual separated compact residual, closed-diagonal tube | `build/TripleResidualStability-004.json` |
| `FiniteTripleChoice` | genuine finite double-coordinate Sard selector | `build/FiniteTripleChoice-002.json` |
| `FiniteTripleNoCoincidences` | literal absence of all original triples | `build/FiniteTripleNoCoincidences-001.json` |
| `TripleMasterRelative` | actual compact germs and radial relative homotopy | `build/TripleMasterRelative-003.json` |
| `FiniteTripleExclusionFinal` | full frozen raw target | `build/FiniteTripleExclusionFinal-001.json` |
| `FiniteTripleConsumer` | independently elaborated raw and literal semantic consumers | `build/FiniteTripleConsumer-001.json` |
| `ContinuousTripleExclusion` | original continuous-map general-position consumer | `build/ContinuousTripleExclusion-001.json` |
| `AuditActualFiniteTriple` | ALL167/std3/safety/origins | `build/AuditActualFiniteTriple-001.json` |

Every current successful receipt has exit 0, zero warnings, source/log/object hashes checked.
All 167 current declarations from the 11 mathematical modules, including private/generated declarations,
have only `propext`, `Classical.choice`, `Quot.sound`; no owned axiom, unsafe, partial, or implementedBy.
Origin checks bind actual upstream chart/patch/Sard/local-step/common-ball/continuous-map producers.
The scope contains preserved failed compiler attempts and failed `ProbePatch` API exploration;
none belongs to the accepted import graph. No whole-library rebuild or repeated upstream audit was done.

## Handoff

Use the scope's `objects/` with the recorded read-only supplier environment. `VERIFICATION.json` binds
all successful current sources, logs and objects; `TARGET_FREEZE.json` pins the unchanged raw target;
`OWNED_DECLARATIONS.json` lists the actual module census. `READY_FOR_COMMIT.json` is an exact hash manifest
for root's guarded host commit, excluding generated object files. The author claims kernel-checked bounded
results above; independent milestone semantics and the full Freedman assembly remain root's separate work.
