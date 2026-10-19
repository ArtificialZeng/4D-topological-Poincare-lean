# One actual annular representative stage

Task `CX-ANNULAR-REPRESENTATIVE-STAGE-STEP`. Import
`AnnularRepresentativeStageStep`; namespace
`LashofAnnularRepresentativeStageStep`. The main terminal is
`exists_annular_representative_stage_step`.

This is the original annular single-stage consumer for the Lashof open-manifold
construction (the existing pp.306–309 route), built from the already formalized
finite original-cell extension. No smooth/PL structure on M is added.

## Inputs and output

The inputs are the finite actual old charts, their positive radii below 1/2,
unit closed-ball source inclusion, pairwise disjoint doubled closed holes,
full original shells in the closed old carrier D, and exhaustion-core coverage
outside the original open holes. The new compact coordinate piece lies inside
the specified original chart and `interior (K (n+3))`. The formal input is the
original global formal representative on `univ`. Both original endpoint germ
equalities and the complete original interval representative hOld are retained.

Exactly one actual batch g/d is produced, using DS059 checkpoint 2. It carries
actual new regular and formal interval representatives f/H. The output includes
their endpoint `UniformlyAgree` facts, endpoint germ equalities (ready for the
next step), and `WholeOldRepresentativeAgreement fOld hOld f H`. The last means
pointwise equality on a legitimate common open spatial neighborhood of D and
an open source around its entire original interval zero section. It does not
claim equality on all of the old representative's initially chosen domain.

The new hole index is literally `Sum ι (TopFaces g.S g.L)`:

* `extendedCharts old g = Sum.elim old (originalCharts g)`;
* `extendedRadii ρ g = Sum.elim ρ (fun _ => 1/4)`;
* `extendedOpenHoles old ρ g` equals old open holes union original new open holes.

No chart/hole is changed by passing the normalized radius-one charts back into
the recurrence. The new ledger uses the unnormalized original charts. Its new
radius-one-half doubled carriers equal the producer's normalized doubled holes.

## Projections for the next finite step

`StageGeometry K n old ρ C₀ g` exposes:
`finite`, `closed`, `old_subset`, `source_one`, `radii`, `shells`, `separated`,
`open_union`, `old_open_subset`, `core_coverage`, `piece_coverage`, and
`new_doubled_placement`.

The coverage fields delete **open** holes, so points on the original hole
boundaries are included. `previous_coverage_retained old ρ g hD T hT` additionally
preserves coverage of any previously processed set T outside the appended holes.
`StageGeometry.finite` can be installed as a local `Finite` instance.

## Why the open-hole statement is obtained from the same batch

DS059 returns closed-hole coverage only. The new proof retrieves DS058's pure
discarded-collar inclusion for the exact same deterministic remainder

```
C = C₀ \ χ ⁻¹' (interior (K (n+1)) ∪ oldBuffer)
```

and combines it with `original_open_hole_coverage g d`. DS058's auxiliary
existential U/B in this second call are discarded. No second g or d is chosen.
The retained g/d is precisely the single output of DS059.

## Validation, provenance, and boundaries

Official Lean 4.35.0: both mathematical modules compile with exit 0 and zero
warnings. `Audit.lean` checks 25 public definitions/theorems/projections, all
depending only on `propext`, `Classical.choice`, and `Quot.sound`. Exact commands,
source hashes, final logs, and dependency commits are in `verification.json`
and the three referenced build receipts. No predecessor was rebuilt.

```sh
python3 research/git_codex/annular_representative_stage_step/compile.py ExtendedHoleLedger AnnularRepresentativeStageStep Audit
```

DS058/DS059 buffer construction and cross-batch separation remain DeepSeek's
contributions; original recurrence-chart recovery and this actual representative
consumer are Codex contributions. DS059 checkpoint 2 originated at `1f0e91ad`;
the loaded author object/source also contains the subsequently completed
checkpoint 3 at `6c0dd97b`, which this proof does not use.

The inputs do not assert D is disjoint from old holes, so the output makes no
such additional assertion. No finite chart-cover iteration, infinite sequence,
eventual stationarity, global immersion, smoothing, Casson/DET, or original
Freedman theorem is claimed. This is author compilation/axiom evidence, with
independent semantic review reserved for the assembled milestone.
