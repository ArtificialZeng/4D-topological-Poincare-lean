# Proper recognition: proved partial checkpoint

The target remains **open**: under the original Hausdorff charted four-manifold assumptions and `h : M ≃ₕ Sphere4`, construct a proper homotopy equivalence of the actual `M \ {p}` with `Euclidean4`, including properness of both full time-cylinder homotopies. No Euclidean recognition, smoothing, R-factor cancellation, or proper h-cobordism theorem is proved here.

## Concrete new results

`ProperCoreExtension.lean` works with the actual chart-disk exterior `C = (d '' diskInterior 4)ᶜ` and the actual puncture `P = {d (diskCenter 4)}ᶜ` with its original subtype topology.

- `compact_contractible_core` derives compactness and contractibility of C from the original h. `isCompact_core_in_puncture` proves that C is compact **in P**, not just in M.
- `exists_extension_family` pastes any continuous family `I × C → C` fixed on the exact chart sphere to the identity on the whole punctured chart disk. It proves the exact core and collar formulas by a finite closed cover of **I × P**. The overlap is identified with the actual image of S3; no abstract boundary is substituted.
- `uniform_avoidance_extension` gives a single compact `L = K ∪ C` for all `t ∈ I`.
- `isProperMap_extension` proves `IsProperMap F` for the **whole** `F : I × P → P`. For each compact K the closed set `F⁻¹ K` lies in the compact `I × L`. Local compactness of P is derived from its actual open-subspace charted structure.
- `exists_proper_extension_homotopy` consumes a genuine boundary-relative core homotopy and constructs a homotopy on the actual puncture with exact endpoint restrictions and full-cylinder properness. It leaves existence of the relative core homotopy as an explicit antecedent.

`CoreBoundaryMaps.lean` constructs the two actual core maps without assuming a proper equivalence or a homeomorphism:

- `exists_core_to_disk`: Tietze extends the boundary coordinate map `S3 → Euclidean4` over the compact Hausdorff core; the reference's proved closed-ball retraction gives `f : C → D4` with the exact prescribed boundary values. The Euclidean Tietze instance is transported through the genuine `PiLp.homeomorph`.
- `exists_core_boundary_maps`: this f and the existing exact chart-sphere disk filling give `g : D4 → C`, both with the prescribed common S3 boundary.
- `disk_inverse_homotopicRel`: `f ∘ g ~ id_D4` **relative to S3**, by affine homotopy in Euclidean4 followed by the disk retraction.
- `core_inverse_homotopic`: `g ∘ f ~ id_C` as an **ordinary** homotopy only, using the derived contraction of C. This is not substituted for a proper or relative homotopy.
- `actual_core_checkpoint` assembles the actual compact contractible C, f, g, the disk-side relative inverse homotopy and the core-side ordinary inverse homotopy for **any specified p**, under exactly the original M hypotheses.

## Exact remaining obligation

For the constructed boundary-compatible f and g, the next missing statement is

```lean
(g.comp f).HomotopicRel (ContinuousMap.id (Core d))
  (Set.range (PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding))
```

`core_inverse_homotopic` does not establish this. A valid route is to construct the actual boundary collar/cofibration and the required relative homotopy extension, including compatibility at both time endpoints. The inspected reference theorem `exists_continuous_ball_homotopy_extension` is for a **ball domain**; its signature does not directly supply the exterior-domain result. This is a precise outstanding formal construction, **not a mathematical no-go theorem** and not a claim that every useful library API is absent.

After that relative homotopy, attach the common infinite collar to the two core maps, identify the disk-plus-collar model with Euclidean4, and prove the cross-space maps' properness and composition formulas. The new self-homotopy extension theorem settles the uniform properness step once the core-side composition and collar formulas are supplied; it does not itself construct the cross-space equivalence.

No proper-equivalence/recognition field was added. The naive W projection is unused. No ordinary homotopy equivalence is labeled proper.

## Source/API audit

Read the requested `research/recognition_reduction/{RecognitionReduction.lean,REPORT.md}`, `research/core_casson_target/ORIGINAL_SPACE_BRIDGE.md`, canonical `PunctureContractibility.lean`, `EndNeighborhoods.lean`, `ChartDiskCore.lean`, `PunctureCoreRetraction.lean`, `DiskEmbeddingRetraction.lean`, and the actual chart-disk construction/retraction interfaces. Read Freedman's supplied text at printed p.366 Corollary 1.2 and p.435 Theorem 10.3. His corollary's proper-homotopy hypothesis is not weakened here.

Inspected genuine reference ball homotopy-extension, relative homotopy-under, closed-cover gluing, closed-ball retraction, compact-support proper-map, and Mathlib Tietze/proper-map APIs. In particular the new forward core map uses Tietze; no inference from module filenames is used. The proof/counterexample/referee checks were performed serially, without subagents.

## Verification

Author fresh verification **PASS**: both new files compile with zero diagnostics; all **18** public declarations were queried; only `propext`, `Classical.choice`, and `Quot.sound` occur. The import closure contains 5395 source files and reuses 5393 old imported objects. Dependency-source/configuration hashes and reused cache hashes are unchanged across the run. Full results are in `evidence/verification.json`. Reproduce from this directory with:

```sh
python3 verify.py
```

The script deletes this directory's `objects/`, compiles both complete new sources with the official Lean 4.35.0 executable, and queries every public declaration in `AxiomAudit.lean`. It rejects warnings, compiler errors, forbidden proof tokens, unresolved imports, missing selected caches, non-whitelisted axioms, or changed dependency-source/configuration hashes.

This is an author check, not root's independent review. Imported libraries are reused as old objects; they are **not** claimed to have been freshly rebuilt. `evidence/old-cache-reuse.json` records the selected old object path and SHA256 and corresponding source path/SHA256 for each imported module in the discovered closure. `evidence/environment.json` records every search path. The paths are copied conceptually from the verified RecognitionReduction environment, with **all research object paths removed**; only package, reference, canonical and official toolchain caches remain.

All new sources, objects, logs and evidence are confined to `research/parallel_codex/proper_recognition/`. No reference/canonical/configuration changes, agents, extra terminals, automations, background workers, commits, pushes or publication were performed. The original topological Poincare theorem and this worker's full proper-equivalence target remain incomplete.
