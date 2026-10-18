# DS-005-CONTRACTIBLE-CELL-ENGULFING

Owner: DeepSeek (assembly and concrete edge); Codex supplies separately reviewed compact core.
Status: scoped L2 accepted after independent Codex semantic/kernel review and actual
fresh integration4/all40. Exact proof804ecf4f, concrete9e60041b, peer11aa9a15;
full provenance in coord/milestones/DS-005-CONTRACTIBLE-CELL-ENGULFING/L2_ACCEPTED.json.
Native two-owner scheduler seal is separate; original theorem remains incomplete.

## Exact new result (source-equivalent Lean target)

```lean
-- E4 := EuclideanSpace ℝ (Fin 4)
theorem exists_contractible_cell_engulfing_retaining_compact
    {M : Type*} [MetricSpace M] [ChartedSpace E4 M] [ContractibleSpace M]
    {u j : E4 → M} (hu : IsOpenEmbedding u) (hj : IsOpenEmbedding j)
    {B : Set M} (hB : IsCompact B) (hBU : B ⊆ Set.range u)
    (K : SimplicialComplex ℝ E4) (hK : K.faces.Finite)
    (hdim : ∀ s ∈ K.faces, s.card ≤ 2) :
    ∃ H : M ≃ₜ M,
      (∀ x ∈ B, H x = x) ∧
      j '' K.space ⊆ H '' Set.range u ∧
      IsCompact (closure {x : M | H x ≠ x})
```

Produce the actual ambient H from the original compact protected core B and
new charted 1-spine. No supplied H, NewmanConnectivity or relativeNewmanAt
certificate in this public statement. n=4,p=1 gives 1+3≤4, with an actual
nonempty finite-edge fixture outside the original small cell. This is not
the rejectedp2/n4 statement and does not claim engulfing arbitrary compact
four-dimensional sets.

## Concrete existing source route checked by Codex

Reference root stable435/differential-geometry/DifferentialGeometry/Topology/:

1. Engulfing/CellEngulfing.lean:12 `exists_enclosing_core_with_connectivity`
   constructs an actual C=half chart disk containing B inside range u. Its
   hM:homotopySphere assumption is used in one ambient connectivity call.
2. Manifold/GeneralPosition/PuncturedCellConnectivity.lean:65
   `isChartDisk.nullhomotopic_sdiff_halfDisk_of_contractible` ALREADY PROVES
   nullhomotopy in Bset\halfDisk when [ContractibleSpace Bset], range e⊆Bset
   and k+2≤n. Apply with Bset=univ for ambient C-complement, using the actual
   subtype homeomorphism univ\C ≃ₜ Cᶜ. For the inside clause use Bset=range u,
   exactly as CellEngulfing already does. k≤1,n4 satisfies the inequality.
   Thus no new general-position/Whitney disk theorem is requested here.
3. Engulfing/ProtectedPolyhedron.lean:94
   `exists_protected_chart_polyhedron_engulfing` returns the actual H with
   wholeC fixed, exact original j''K.space containment and compactmovedclosure.
4. Engulfing/NewmanTheorem.lean:31 `relative_newman_at` supplies the hnewman
   argument, with ACTUAL codimension input satisfied at p1,n4.

First prove the contractible version of the actual enclosing-core lemma,
then apply the already-proved protected producer. Preserve the existing
source's chart/atlas choices and actual half-disk geometry; no new global PL
or smooth structure. Credit source reuse; prove the changed ambient case.

## Why this matters and remaining boundary

The actual puncture's contractibility is already proved on the original
Poincare route. This finite theorem can enlarge an existing open-cell image
to include a NEW original 1-spine while fixing the original compact core.
Unlike model-side recharting it can move the image beyond its old range.
It is not yet the chosen-ray zero-section, corridor-relative end control,
compatible infinite assembly or full RayTubeChart. Those must stay explicit.
No support-inside-arbitrary-O conclusion is invented from compact support.
Codex owns local corridor bend production; this finite engulfing theorem is
a separate potentially stronger compatible-core producer and is not duplicated.

## Required handoff

Finish/record the currently active five-module missing Mathlib build before
starting duplicated build work; never replace shared pinned caches. Exact
source blobs/hashes, fresh actual target/reference objects, official4.35,
native all-owned standardthree/no unsafe, nonvacuous original-edge fixture,
independent source/semantic/kernel review, proof commit and handoff commit.
If blocked, hand off the exact failed changed ambient/nullhomotopy sublemma
within three guided attempts rather than add more models/wrappers. No GUI
or session control and no automatic claim of nativeaccepted prerequisites.
