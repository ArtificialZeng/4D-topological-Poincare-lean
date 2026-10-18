# Independent review: whole-interior captured ordinary position

Reviewer: `cell_stretching`, 2026-10-17. **Official 4.35 FINAL PASS**.

Reviewed frozen complete `research/whitney_filling_position/CompactCapturedOrdinaryPosition.lean` (108 lines), SHA `6dd9b6b9df2c582a898ad24308f9d1f71ffb1c4e6125fe7761ecd45613249a84`. Its one public theorem is `Poincare4D.CoreReembedding.CompactCapturedOrdinaryPosition.exists_captured_ordinary_position`; no private helpers or other public declarations occur. The complete proof and its three direct input interfaces were read. No mathematical defect or missing hypothesis was found within the stated contract.

## Independent kernel evidence

Actual session 22543 completed with exit 0. A new peer object prefix was used; all author objects for this new module were excluded and no fallback existed. The entire source compiled with empty diagnostics and no warnings. The public axiom query reports only `propext`, `Classical.choice`, `Quot.sound`. All 13 explicit source/object/config/checker hashes remained unchanged. Forbidden proof tokens: none.

Evidence and exact commands: `evidence/verification.json`, `AxiomAudit.lean`, full source/query logs and hash maps. Reproduce using `python3 research/compact_captured_ordinary_position_peer_review/verify.py`. The already completed ten-source filling bundle is reused as an explicitly verified cache, and its source SHAs are rechecked. Historical objects are not claimed to have been cleanly rebuilt. The reviewer authored earlier `CompactWhitneySelfPosition` / `CompactSimultaneousPosition`; these are prerequisites only, not counted as new independent reviewed results. The reviewed new source is root-owned and was not edited.

## Mathematical combination checked

### Noncircular selection and closed target (lines 50–60)

The target A is actually constructed as the finite union of the full external ranges. Each range is closed by the existing proper-map closed-map theorem, so no desired closed-target hypothesis is inserted. The input capture concerns the **original** d and the entire original U. StableInteriorCapture is applied before either perturbation, producing compact K and open W with K₀⊆interior K⊆K⊆W⊆U and a positive η. Neither K nor W is chosen from the unknown final map.

### Both real perturbations use the same smaller W (lines 63–81)

CompactSimultaneousPosition is called with allowed modification region W and compact core K, not the larger U. Immersion on all S is available from the explicit input. Its protected-pair condition follows by restricting the stated self-transversality of the original d on all S; it is not assumed to follow from curve coverage. The first actual result d₁ has immersion/self-position and external transversality on K, with compact support C₁⊆W.

For w∈S\W and d₁(w)=fᵢ(u), fixed germs imply d₁(w)=d(w). If w were in U, original capture would put it in K₀⊆W, a contradiction. Therefore w∈S\U and the given protected-boundary curve coverage applies to its actual original value. The exact value equality transports that coverage to d₁. This supplies the smaller-W curve condition without any input asserting final avoidance or global boundary fibre uniqueness. The ordinary-position theorem then uses the **same** W and K, with compact support C₂⊆W.

### Quantitative capture of every final interior hit (lines 61–62, 82–95)

The budget is b=min(ε,η)>0. Each stage has strict error <b/2, hence the final global error is strictly <b, simultaneously <ε and <η. Fixed germs outside C₁∪C₂ compose to the original d, and C₁∪C₂⊆W. Thus the final g equals d at every point outside W, which is exactly the real hypothesis of StableInteriorCapture. Applying it yields every final hit in the entire U lies in the same constructed K. No separate capture of d₁ is needed, and no limiting argument or uncontrolled perturbation of the transition annulus is used.

### Whole-U conclusions (lines 96–106)

Every final external hit on U is first placed in K. The previously constructed core-K exceptional-set avoidance, finite pair set, transverse derivative and external whole-source fibre uniqueness then apply to that actual same g. Finiteness on U is proved as a subset of the core pair set, rather than inferred from compactness of U. The exceptional E remains the final actual self-pair projection supplied by ordinary position, with whole-S fibre uniqueness off E. The final compact support lies in U and fixes complete map germs. There is no assertion of global C1 closeness to original d; the preceding filling stage provides global C0 error, which is precisely what this capture argument needs.

## Genuine remaining inputs and scope

This theorem closes the previously identified *support/capture coordination* gap between the compact-core ordinary producer and the stable-interior capture tool. It genuinely produces ordinary external position on all U, not just on a prescribed compact K.

It still starts with a global smooth d immersed and self-transverse on S, smooth proper immersed self-transverse external surfaces, actual initial compact capture K₀⊂U, and actual coverage of protected external-hit values on S\U by a countable family of whole differentiable curves. Those are explicit properties of the initial maps, not assertions about the desired final g. Existing boundary-band capture is intended to supply the initial capture; it is not silently assumed to exist for every arbitrary filling. The theorem does not itself construct an initial Whitney boundary/filling, choose an ordinary exit arc, perform an ambient Whitney move, or prove the original four-dimensional endpoint. Corner reparameterization remains a later consumer of this smooth pre-corner source.

No author Lean source, canonical module, reference source, or author environment was modified.
