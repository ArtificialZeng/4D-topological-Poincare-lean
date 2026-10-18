# Actual marked dumbbell ambient straightening

The two frozen sources construct a same-S3 ambient homeomorphism that preserves **every parameter of the original actual dumbbell ball**. The complementary three-cell is derived by Brown's height-collar Schoenflies theorem; no complementary disk or desired ambient homeomorphism is an input.

- `WholeChartStraightening.lean`: 6 public declarations, including the exact full frontier, actual complementary Disk3, and parameter-preserving ambient straightening for a genuine whole Euclidean chart.
- `DumbbellAmbientStraightening.lean`: 10 public declarations, applying that construction to the actual proved `DumbbellWholeChart`. The chosen `ambientHomeomorph negative` satisfies `ambientHomeomorph_ball negative d` for every `d : Disk 3`.

The exact terminal formula is:

```lean
ambientHomeomorph negative (CutDumbbell.sphereBall negative d)
  = DifferentialGeometry.Topology.lowerHemisphere 2 d
```

The same selected homeomorphism has the pointwise inverse formula, the complete S2 marking, exact whole-cell/boundary images, and full original tube/feet parameter formulas. `exists_complementary_ball` identifies the complementary disk's full range as the complement of the actual dumbbell interior and its full boundary image as the original `sphereBoundary` range.

The target feet/tube retain the original `ballHomeomorph` parameters inside the standard hemisphere. These results do not separately identify them with a prescribed independent Kirby configuration, prove an orientation sign or preferred zero framing, or finish the original four-dimensional theorem.

All final imports use canonical 513 plus the first own source; there are no raw research dependencies. The proof body of the second source is unchanged from its successful raw development check: `import-only-migration.json` records the sole import migration.

`HANDOFF.md` and `DRAFT_STATUS.json` are historical checkpoint records, retained unchanged. `RESUMED.md` records the resumed author work. Current proof freeze and current verification are `source-freeze.json` and `evidence/verification.json`; the earlier completed generic-only gate is `evidence_generic/verification.json`.

The complete author gate is reproducible from the project root with `python3 research/dumbbell_ambient_straightening/verify.py`. It creates independent fresh own objects, checks all 16 public declarations (including abbreviations), and records actual recursive import-header sources plus configuration/checker hashes before and after. Independent peer certification remains a separate step.
