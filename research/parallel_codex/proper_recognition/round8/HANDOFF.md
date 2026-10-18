# Round 8 — actual compact regular frontier manifold

Original objective remains the exact original topological four-dimensional
Poincare theorem. `full_original_theorem_proved=false`, `submitted=false`.
This batch constructs the global smooth compact FRONTIER, conditional on the
explicit compatible smooth atlas on the unchanged puncture topology.

AUTHOR whole-source verification **PASS**, official Lean4.35.0, terminal exit 0.
Four complete new sources, all 17 public declarations, zero Lean diagnostics
or warnings in the four full-source compilations. Kernel-owned declaration
enumeration agrees with the source inventory; there are no extra generated
public declarations. All axiom queries use only `propext`, `Classical.choice`,
and `Quot.sound`. Round-eight independent review remains for the coordinator.

## Exact geometric result

For literal `W = CappedCylinder U`, smooth `f : P × ℝ → ℝ`, level `r` regular
for the ambient f AND both full face restrictions f(-,0), f(-,1), the code
constructs `cappedFrontierChartedSpace` on the literal type

```
{w : W // w ∈ frontier {w : W | r ≤ f (ambientInclusion U w)}}
```

with its EXISTING subtype topology. It proves `IsManifold (𝓡∂ 4) ∞`.
The native boundary is exactly the union of its height-zero and height-one
slices. The actual inclusion into P × ℝ is smooth and has injective mfderiv
at every point, including its native boundary points. If the superlevel is
compact, the frontier is compact and its OWN inclusion is a closed embedding
and a proper map. No closedness/properness of the inclusion of all W is used.

`CompactFrontierManifold U D` merely abbreviates these OUTPUT conclusions for
frontier D, including the constructed existential atlas. It is never an
assumed input to any theorem in this batch.

## Four complete new sources

- `FrontierSliceCharts.lean`: actual ambient predicate `FrontierImage U f r`
  and `exists_frontier_slice_chart`. At every point it constructs the precise
  chart/height witness required by the reference slice atlas.
- `CappedFrontierManifold.lean`: literal `CappedFrontier`, its ambient inclusion,
  homeomorphism onto the exact actual image, constructed global atlas,
  `cappedFrontier_isManifold`, exact pointwise boundary equivalence, smooth
  inclusion, injective differential, compactness/closed embedding/properness.
- `CompactFrontierNeighborhoods.lean`:
  `exists_capped_compact_frontier_neighborhood` starts with arbitrary compact
  K inside open O of this SAME W. It consumes B7's actual constructed f,r,D,
  retaining that exact f,r,D, its compactness, containment, interior/closure/
  frontier formulas, all three regularity conclusions and all smooth compact
  face restrictions, and attaches the global compact frontier geometry.
  No regular value, chart witness or frontier atlas is assumed as input.
- `StrongRegularFrontierEnds.lean`:
  `exists_capped_regular_frontier_exhaustion` applies B7's GENERIC refinement
  to the SUPPLIED U,E,H,J, then attaches actual compact frontier manifolds at
  every D_n. `exists_actual_strong_regular_frontier_ends` calls the reviewed
  `exists_actual_strong_controlled_ends h p` ONCE and keeps its exact U,W,
  retractions a,b, end-fixed HomotopyRel witnesses R,S and exhaustion E.
  It adds only the chosen smooth atlas c and its smoothness on the same P
  topology. Exact retraction equations, proper bottom/top/a/b, proper whole
  closed-time cylinders R,S, contractibility/SC/SCI and all five controls
  remain conclusions. No second actual existential cap is selected.

## Local construction and topology

In the boundaryless ambient P × ℝ put Ψ=f-r. Its model dimension is
finrank(Euclidean4 × ℝ)=4+1=5=3+1+finrank(ℝ), explicitly checked in the source.
The half-space slice has dimension 4 and codimension 1.

- For 0<t<1, ambient regularity makes dΨ onto ℝ. The reference positive slice
  producer gives a chart with threshold c=0 and strictly positive first
  coordinate. Restrict its source to 0<t<1; native boundary is absent there.
- At t=0, tangential regularity makes d(f,t) onto ℝ². Subtracting the constant
  (r,0) gives d(Ψ,t) onto. The zero slice producer gives threshold c=1.
  Restrict the source to t<1. In this source actual membership in W is
  exactly t≥0, and the native frontier boundary test is exactly t=0.
- At t=1, use B=1-t. The affine derivative (a,b)↦(a,-b) preserves joint
  surjectivity. Restrict the chart source to spatial point in U and t>0,
  excluding the deleted cap and opposite face. Membership in W is exactly
  t≤1. The threshold-one boundary test is exactly t=1.

These are actual smooth partial diffeomorphisms with exact local predicate
EQUIVALENCES, covering ALL actual frontier points. They supply the genuine
inputs to `sliceChartedSpace`, `slice_isManifold`, `slice_isBoundaryPoint_iff`,
`slice_contMDiff_val`, `slice_mfderiv_val_injective`. The reference
`chartedSpaceOfHomeomorph` transports this constructed image atlas through
`ambientInclusion_embedding.homeomorphImage` to the literal frontier topology.
The transport homeomorphism is a diffeomorphism in the transported atlas.
Its invertible differential and the reference slice immersion give injectivity
of the literal inclusion differential. Its preimage-boundary equation gives
the exact native union-of-faces boundary equality.

Compactness uses `frontier D ⊆ closure D = D` for compact D in Hausdorff W.
The actual frontier inclusion is an embedding by composition with the ambient
embedding. Compact-to-Hausdorff then makes THIS inclusion closed and proper.

For the exhaustion, the original control at index 2n+1 is retained:
D_n ⊆ E_(2n+1), E_(2n+2) ⊆ D_(n+1). Thus all five StepControl clauses pass
to the SAME R,S outside D_(n+1) with outputs outside D_n. Cofinality and nested
interiors remain the actual native CompactExhaustion fields.

## Reuse and reproducibility

Official Lean4.35.0, pinned Mathlib/reference sources. No shared source, object,
configuration or earlier worker output is edited. B6 author objects are excluded:
use independent `../smooth_barriers_peer_review/evidence/objects/`. B7 has now
independent fresh15/all73 PASS AND root REPORT.md, so use only its independent
objects in `../regular_ends_round7_peer_review/evidence/objects/`. The strong
producer is from `../proper_strong_end_control_peer_review/evidence/objects/`,
independent fresh2/all2 PASS with REPORT.md. Other selected research objects
also have accepted independent verification records.

The reference slice and atlas-transport APIs already have selected objects;
NO missing library dependency required a fresh compile or compatibility port
in this batch. `build_deps.py` remains available to build any missing dependency
into this round's prefix from read-only source. Its recorded current plans had
zero missing modules. Local namespace-overlay symlinks have read-only shared
targets; targets are hashed before and after. They are needed because Lean
selects the first prefix containing a namespace directory. All selected cached
main objects, loader sidecars, IR/signatures and metadata are recorded. This is
not a fresh rebuild of the entire transitive library.

Reproduce the four complete new sources and full public audit:

```
python3 round8/verify.py
```

`evidence/source-object-provenance.json` and `evidence/cache-reuse.json` give
exact selected sources, object paths, SHA256 and commands. Every selected
research cache is matched against an independent accepted source/whole-source
compile output path. Historic object hashes are matched where present; the
strong producer's peer record does not store its newly built object's historical
hash, so its current SHA256 and exact independently compiled path are recorded
without inventing an older hash anchor. No provisional author cache is used.
`source-freeze.json` freezes every new proof source.

The prior snapshot included the coordinator-owned `run-state-round7.json` while
that run was still active. It changed on terminal completion BEFORE this batch
(the supplied task explicitly says exit 0). Its old/current hashes are recorded
in `evidence/preexisting-launcher-artifact-drift.json`; it is excluded from the
immutable earlier-proof manifest and its current value is separately frozen
before/after this verification. All other earlier frozen artifacts match their
recorded prior hashes. No old file was edited by this worker.

## Exact next missing consumer

These are separate compact regular-level neighborhoods and native compact
frontier manifolds, not a global proper Morse function. Next work must construct
compatible boundary-sensitive slabs/collars and proper Morse/handle data on this
SAME W, with the controlled end-fixed deformations. In particular, no global
corner atlas on D or the compact intervening five-dimensional slabs is claimed
here, and the Morse function/slab handle decompositions, handle exchanges and
cancellations have not been constructed. The reference compact smooth
h-cobordism theorem still has dimension ≥6 and diffeomorphism output; this batch
does not instantiate it at5 or convert topological Whitney data into smooth
Whitney data. Smoothing existence, Casson standardness/DET, the deep proper
product theorem, and original Poincare conclusion remain unproved.

## Final verification and freeze

`evidence/verification.json` records author PASS. The gate compiles each of the
four COMPLETE new files, reads compiled module ownership, enumerates all public
declarations, and runs every public `#print axioms` query. Six private helpers
are included in whole-source checking. There are zero forbidden proof tokens.

The actual header closure contains 6,262 distinct source files, including
implicit Init. The gate tracks 49,782 selected old cache artifacts and sidecars,
38,498 local read-only-target namespace-overlay links, and all source/config/
review controls before and after. All match. It reuses 47 objects from accepted
independent review output prefixes (including the reviewed Sard/slice library
objects), with zero provisional author objects. All 283 immutable earlier
worker artifacts match their recorded hashes; the separate launcher-state
completion update described above is also unchanged throughout the final gate.
No old source was recompiled or changed. No source port or patch was required.

The preliminary gate's axiom and proof checks succeeded; its hash check caught
an in-flight correction of the build helper's B6 provenance LABEL. That gate
was not accepted. After the helper was fixed, the entire final gate was rerun
and passed with every control unchanged; see `pre-final-check-summary.json`.
The final run overwrites per-stage logs with the successful reproducible run.

Frozen new proof source SHA256:

- `FrontierSliceCharts.lean`: `e1eb39454e8c2c9a72f6566b02e2a8c02d8d8fd6c13a29ef1c549294d738079e`
- `CappedFrontierManifold.lean`: `c12b45f34724c0395d78da0bae3134543bd3cf7fac9d6889fba69963bad549ac`
- `CompactFrontierNeighborhoods.lean`: `ce393e79c5dc5b0e935238075f26cb8bdf5ce96f254504d44581ddd51d68ca16`
- `StrongRegularFrontierEnds.lean`: `a05d82a6051e4d30281cfe84011bd123fe6bb3fc4918f80f2897f7b9f0157d9e`

All compilers have finished. Sources and verification outputs are frozen for
root integration and independent review. `full_original_theorem_proved=false`;
`submitted=false`.
