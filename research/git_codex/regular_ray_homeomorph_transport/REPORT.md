# Exact regular-ray homeomorphism transport — AUTHOR FINAL

Status: official complete-source fresh1 PASS, all26 native declarations strict-safe/std3, zero diagnostics; independent review/root acceptance remain separate. One140-line source; original literal RegularRayChart is imported, not redefined. No DS012/DS015 theorem or object is imported or accepted by this scope.

## Exact API

Namespace `LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart`:

- `r.mapHomeomorph (H : M ≃ₜ N) : RegularRayChart N k` actually sets F=H∘r.F and ray=H∘r.ray; openEmbedding, wholehalfproper and axis are proved from the actual H. Same-space `mapHomeomorph_eq_ambientExtend` proves exact equality to the pre-existing accepted ambientExtend construction. Basic same-space composition was already proved; this scope does not misattribute it as new geometry.
- `mapHomeomorph_F`, `_ray`, `_center`, `_range`, `_chartDomain`, `_tube` give literal formulas, including the WHOLE original domain image.
- `_refl` and `_trans` identify identity/iterated maps.
- `mapHomeomorph_symm_center_of_eq r H q (hr : r.center=H q)` restores the SAME original q by H.symm.
- `locallyFinite_mapHomeomorph_chartDomain R H hLF` and `disjoint_mapHomeomorph_chartDomain R H hd` transfer arbitrary-index full-domain LF/disjointness. This does not weaken the goal to closed tubes. The existing accepted nested `LocallyFinite.image_homeomorph` is reused directly. Tube LF and exact tube image are also supplied.

Namespace `RegularRayHomeomorphTransport`:

- Original `E4 := EuclideanSpace ℝ (Fin4)` and `P0 := ({0}ᶜ : Set E4)`.
- `norm_symm_le_of_fixed_exterior H hRS hfix x hx`: for R≤S and actual H fixed when norm≥R, norm(x)≤S implies norm(H.symm x)≤S. Proof classifies the ACTUAL inverse point; if outsideR, its fixation and H(H.symm x)=x force it equalx; if insideR, use R≤S. No radial form/desired bounded inverse/proper open-chart premise is supplied. No positivity assumption beyond the stated inequalities is needed.
- `mapHomeomorph_symm_full_bound r H hRS hfix hbound` retains a common bound on every point of every fullF image after inverse restoration.
- `mapHomeomorph_symm_unit_margin r H hfix hbound` is the literal R=5/16,S=1 consumer.

## Actual calibrations and downstream boundary

Identity transport is actual structure equality for every chart. A translating ambient homeomorphism `Homeomorph.addRight (2,0)` on the genuine model shifts its center from(1,0) to(3,0), with the resulting center proved different from the original. This works for every k including0 and inherits actual whole-half properness/openEmbedding through the structure construction.

The formal reader compiles a literal simultaneous consumer: for ORIGINAL q and given actual charts r centered at H(q_i), the actual r_i.mapHomeomorph H.symm restore q_i while preserving full-domain LF and disjointness; the original punctured-E4 unit-margin theorem is also used literally. No DS012 H or DS015 chart family is produced here; root separately constructs those via the actual named producers. Whole-original-hole compression/conjugation and S2 remain separate.

## Same accepted bank / real source-object provenance

All discovery inputs use the same frozen PureEnd peer prefixes as DS015 peer: pure_end_corridor_peer/formal_02/objects and formal_01/old_objects. This target imports only AnchoredTubeGeometry, so no new reference or pending DS015 target object is needed. Actual selected old source/main/native-family pairs are taken only from the PureEnd peer ledger and checked byte-exactly. There is no blind mixing with a centered namespace.

The private formal namespace is ONLY evidence/objects: freshly built own1 plus exact symlinks to accepted old native families. Actual5583 headers =1fresh+5582old; 33470 old native-family files and39111 controls before/after unchanged. Actual overlap with the historical rebuilt277 set is0. The old library was neither freshly compiled nor re-reviewed; only this one target is freshly audited.

Minor inherited runner metadata wording: environment.json `old_bank` names the PRIMARY PureEnd fresh prefix (formal_02/objects); it is not a claim that all old files live there. The actual discovery uses BOTH prefixes, and selected old modules in inherited-source-object-pairs.json come from formal_01/old_objects, with their exact physical source/main/family hashes. Formal LEAN_PATH is exclusively evidence/objects. This descriptive field does not override those actual manifests.

Official Lean4.35.0 executable SHA d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf. Fresh complete source EXIT0/zero diagnostics. Native stored/indexed sets equal26:22public,0private,4generated. All26 have only propext/Classical.choice/Quot.sound transitively; no customaxiom/unsafe/partial/implemented_by. Identity, actual translation, original-center family restoration and inverse unit-margin consumer all actually compile.

SOURCE SHA 282b2fabb5dc278f6e1ebc8e88f0d5b6609f87596fe68dbd229703713229be63. Raw gate evidence/verification.json SHA c6e6ddeb0ec8a04de4a8b62f72808b080b5382341f223ca85053f18749195083. Full loader/source-object/family/before-after/reader logs retained.

## Preserved failures / authorship

Initial development source needed explicit range_comp unfolding and a translation-calibration linter cleanup; development/attempt01 retained. Its corrected whole source is attempt02 EXIT0. Initial API-name probe also showed Set.disjoint_image is not an existing name; final proof uses the actual injectivity argument instead. No sorry, axiom or theorem weakening was used. Formal run passed first time, with source unchanged after SOURCE_FREEZE.

This is Codex author evidence, not a nonauthor/Claude reciprocal review or root acceptance. Underlying RegularRayChart/ambientExtend, LF-image and homeomorphism/properness proofs retain their original authorship. No Git, shared-state, other-worktree, model/session or frozen-source change was made. This scope stops writing after FINAL_FREEZE.
