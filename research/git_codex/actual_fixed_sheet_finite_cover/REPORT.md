# Fixed original-sheet finite chart/bump cover

**PROVED:** `Poincare4D.ActualFixedSheetFiniteCover.fixedSheetFiniteCoverTarget_holds`, with an exact literal raw consumer. The target was compiled and frozen before the local/finite proofs. Neither the original disk map nor the original sphere map is changed by this theorem.

## Original raw contract

Inputs: the actual native smooth four-manifold `X` with `T2Space` and explicit `IsManifold JFour ∞ X`; smooth `d : ℂ → X`; smooth fixed `g : CellBoundary 3 → X`; a compact source set `C`; an open permitted modification set `U`; and, for every actual original coincidence `q ∈ C × sphere`, the facts `q.1 ∈ U` and `JFour.IsInteriorPoint (d q.1)`.

There is no rank, finite-hit-list, successful chart/bump cover, global mixed transversality, parameter ball, or successful perturbation input. In particular the compact coincidence set itself may be infinite.

The result selects `n : ℕ`, actual original coincidence centers indexed by `Fin n`, and `FixedSheetCoverData d g U (center i)` such that the interiors of the compact cores cover **all** original coincidences. The zero-index case is allowed. `cover_size_pos_of_coincidence` proves that if an original coincidence exists, then the selected cover necessarily has `0 < n`; an empty family cannot vacuously pass a nonempty case.

Each datum contains:

- an actual native target chart `chart` and an actual smooth mixed-source chart `pairChart`;
- a globally smooth, compactly supported bump in `[0,1]`, with support in `U`;
- an open `pairBuffer V` with compact closure, and a compact `pairCore K ⊆ V` whose interior contains the original center;
- `closure V ⊆ pairChart.source`;
- a compact `sourceBuffer B` containing both bump support and `Prod.fst '' closure V`;
- `d(B) ⊆ chart.source`, `g(Prod.snd '' closure V) ⊆ chart.source`, and bump value exactly `1` on every left parameter of `closure V`.

Consequently the support is genuinely contained in `U ∩ d⁻¹'chart.source`, and `K ⊆ V ∩ pairChart.source`. These are proved geometric conditions for the original maps, not success certificates for a future perturbation.

## Proof and actual supplier use

`FixedSheetCoverLocal.lean` internally consumes the already proved `localFixedSheetTarget_holds` from `actual_fixed_sheet_transverse_step`, author commit `c2c54e4d6e3143ad5d7ddaac73b3513a1f25795c`. It uses the same native interior chart at the original image. It independently supplies the actual mixed `PartialDiffeomorph.extChartAt`, intersects the local open set with that chart source, and performs two genuine locally compact open-neighborhood shrinkings. The inner closure is the compact core; the outer closure is the buffered set.

One useful exact simplification is **`sourceBuffer = tsupport bump`**. On the outer closure the bump is `1`, so every projected disk parameter belongs to its actual support, hence to its topological support. This proves the required first-projection buffer inclusion while preserving compactness and chart safety; no larger guessed source buffer is introduced.

`FixedSheetFiniteCoverCore.lean` derives compactness of the original coincidence set from compact `C`, the actual compact sphere, continuity, and the closed equality relation in `X`. A genuine finite subcover of core interiors is selected and reindexed by `Fin n`. The current maps and center values remain the original ones.

The actual residual is

```
(C ×ˢ Set.univ) \ ⋃ i, interior (data i).pairCore.
```

It is compact, and it has no original coincidence because all such coincidences were covered. Its initial `NativeMixedSurjectiveOn d g` condition follows by contradiction from that exact absence. This is the intended initial vacuous condition for the finite chooser, not an assumed genericity input.

The topology follows the existing buffered finite-cover method from `actual_relative_pair_cover/RelativePairCover.lean`, but the new statement has the actual mixed source `ℂ × CellBoundary 3`, fixes `g`, and requires no self-pair swap or false right-side bump-zero law. The original self-pair cover theorem is not substituted for the mixed geometry.

## Direct chooser consumer

`import FixedSheetFiniteCoverConsumer`

Namespace: `Poincare4D.ActualFixedSheetFiniteCover`.

- `fixedSheetFiniteCoverTarget_holds`: exact frozen raw target.
- `original_fixed_sheet_finite_cover`: fully expanded original telescope.
- `FixedSheetCoverData.current_buffer_hypotheses D current hcurrent`: for any current disk map with `MapsTo current D.sourceBuffer D.chart.source`, produces the exact stage facts: current/fixed image chart membership on `V`, bump `1` on `V`, `K ⊆ V ∩ pairChart.source`, and support in `U ∩ current⁻¹'chart.source`.

Thus the real finite chooser can keep the fixed original `g`, preserve future chart buffers, and apply the existing single mixed Sard step. This packet does not duplicate that chooser.

## Actual verification and provenance

Official Lean 4.35.0. All five compilations passed on their first Lean attempt: Target001, Local001, Core001, Consumer001, Audit001. Target001 was frozen before any proof source was written. Source hashes, final object hashes, immutable environment snapshots, logs, and receipts are bound in `VERIFICATION.json` and `SOURCE_PINS.json`.

**ALL51 / 4 owned logical modules / 0 private / 4 internal-detail declarations**, including all structure constructors, projections, generated declarations and helpers. Target's 42 declarations include the complete `FixedSheetCoverData` structure footprint. Only `propext`, `Classical.choice`, `Quot.sound`; owned axioms, unsafe, partial and implementedBy declarations are rejected. The Core and expanded raw consumer are both checked definitionally against the exact frozen target. There are **2 accepted unused-section-variable warnings**, both in Core001; other accepted logs have zero warnings. No style-only recompilation was performed. There are no failed Lean attempts to omit.

The only foreign direct import is `LocalFixedSheetCore`; its current exact source/object/log/receipt and immutable supplier commit are pinned. The selected local supplier target and its ALL28 gate are also bound. No supplier source was edited or dependency bank rebuilt or scanned. The existing environment is reused with only this scope and the selected supplier objects prepended.

## Genuine remaining obligations

The finite mixed chooser, common parameter ball, and original collar-to-compact-residual assembly are separate active work. This scope does not claim that all of the original lens × sphere is transverse: the original lower boundary has a continuous intersection with the selected first sphere. The actual full-frontier isolation theorem `75071813e0e51053588895b8cfd49828f4717616` lets a later original consumer choose an eligible compact residual away from a protected frontier germ. That substitution is not added here as an unproved success assumption or a second raw theorem.

Mixed-triple exclusion (two disk preimages at a single sphere hit), the complete new `ProtectedGenericDisk`, actual clearing data, an embedded Whitney disk, DET, infinite Casson standardness, and the full Freedman theorem remain outside this result. This packet is an author's compiled local/finite proof, not an independent review or human certification of the original theorem.

The parent granted an exclusive scope-only Git window for the exact 32-file nonobject manifest. Commit identity is supplied by the Git record; no foreign files are included.
