# Actual finite relative coincidence cover

This packet proves the finite local cover needed by the subsequent relative self-transverse perturbation assembler. It does not prove generic self-transversality, a Whitney disk, DET, handle cancellation, or the full Poincaré theorem.

## Exact original data and theorem

Namespace `Poincare4D.ActualRelativePairCover`; target `X` has its actual half-space-four smooth model `JFour` and T2 topology. No `Boundaryless X` instance is introduced.

`relativeFinitePairCoverTarget` in `source/RelativePairCoverTarget.lean` was compiled as Target001 and frozen before producer proofs (`provenance/TARGET_FREEZE.json`).

Actual theorem `finite_relative_pair_cover` in `source/RelativePairCover.lean` takes:

- the SAME original globally smooth `d : ℂ → X`;
- a permitted open source set U and original set S, with actual image `d(S)` interior;
- honest `InjOn d (S \ U)`;
- actual compact `K : Set (ℂ × ℂ)`, `K ⊆ S ×ˢ S`, with distinct endpoints on all K.

It constructs a finite set of ACTUAL coincidences `Z={p∈K | d p.1=d p.2}` indexing compact cores whose interiors cover ALL Z. It actually constructs geometry for each i:Z, including those outside the selected finite subset, so finite choice has no missing local precondition. `relativeFinitePairCoverTarget_holds` supplies the exact frozen raw target; its compact-S input is unnecessary for the stronger core once compact K is already given.

`PairCoverData d U p` contains:

- Bool orientation, actual smooth compactly supported bump, values in [0,1], and `tsupport bump ⊆ U`;
- actual open pair buffer V containing p with compact closure;
- actual compact pair core A, p in its interior and A contained in V;
- actual compact source buffer B containing bump support AND both original projections of closure V;
- B contained in `d⁻¹' (nativeInteriorChart (d p.1)).source`;
- bump=1 on the oriented left projection and bump=0 on the oriented right projection throughout closure V.

The chart is fixed canonically from the original first image. A collision guarantees the same chart contains the other image. A protected/movable mixed pair is retained: protected injectivity proves at least one endpoint is in U, then the Bool orientation selects it. The source buffer B need not lie in U; only the bump support must do so. This distinction is necessary for mixed pairs.

The finite selected set is genuinely nonempty whenever the actual coincidence set is nonempty (`selected_indices_nonempty`); an empty coincidence set is correctly allowed. No false dimension inequality or impossible structure is used as an antecedent.

## Actual raw consumers

`source/RelativePairCoverConsumer.lean` proves:

1. `smooth_immersion_cover_consumer`: consumes original smooth rank-two d on compact S with image interior and protected injectivity. Reuses the existing actual uniform-separation producer to choose ε>0, constructs `separatedPairRegion S ε`, proves it compact and off-diagonal, and proves the exact identity `selfPairs d S = coincidences d (separatedPairRegion S ε)`. It then constructs the finite relative cover.
2. `original_raw_cover_consumer`: consumes preceding C2 `originalRawConsumerTarget_holds` raw continuous δ/S/N/U assumptions plus EXPLICIT `InjOn δ (S \ U)`. It obtains the same actual smooth rank-two d, proves protected injectivity is preserved by its genuine `RelativeReplacement` germs, and returns that same d and cover. This does not silently assume the original replacement is self-transverse.

The supplied finite chart/bump data are intended to remain fixed during the global assembler. Use the genuine general local Sard theorem with `l=pairLeft swapped`, `r=pairRight swapped`; convert the reversed orientation by a sign/swap argument. A local API that rechooses unrelated bumps/charts cannot automatically preserve this fixed cover's future chart controls.

## Reuse and proof construction

This ports the finite geometric cover pattern of pinned DG `Topology/Manifold/TransversePerturbation.lean:337–435`; it does not reprove Sard. The actual source bumps use the existing `SmoothBumpFunction.nhds_basis_tsupport`, chosen inside U, the actual chart preimage and the complement of the other endpoint. Both source projections stay in that chart on a shrunk open pair neighbourhood. Two compact-neighbourhood shrinkings produce V and the interior-covering compact core A. Compactness of Z and its actual open-core cover give the finite subcover.

Existing original native charts, rank-two replacement and uniform-separation producers are imported read-only. No dependency source was rebuilt in this packet.

## Actual gates and honest remainder

Latest successful source-bound receipts:

- `build/RelativePairCoverTarget-001.json`: frozen raw target.
- `build/RelativePairCover-003.json`: actual finite-cover producer; explicit print is exactly the standard three axioms.
- `build/RelativePairCoverConsumer-003.json`: same-map smooth and original continuous-map consumers; both explicit prints are exactly the standard three.
- `build/AuditRelativePairCover-001.json`: actual PASS of all 55 owned declarations (Target42 + Main10 + Consumer3), including private/generated declarations and transitive-axiom/safety checks. `FINAL_VERIFICATION.json` binds every accepted source and receipt.

Earlier failed compiler logs are retained (`RelativePairCover-001`, `RelativePairCoverConsumer-001`); no failure or stale source receipt was overwritten. Final evidence is bound to current source bytes, official Lean 4.35.0, environment snapshot and successful receipts.

Remaining genuine consumer: global finite perturbation preserving compact rank, common whole-family near-diagonal exclusion, future fixed chart domains, old transverse compact pair regions, protected germs/homotopy, and exclusion of new pairs outside the original finite covering neighbourhood. The separate local Sard and parameter-family suppliers are other authors' work. This packet does not replace or count those as completed.
