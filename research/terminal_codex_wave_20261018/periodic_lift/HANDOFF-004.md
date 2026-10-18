# Actual k=0 original cube embedding deformation

`OriginalCubeDeformation.lean` constructs the actual k=0 deformation on an open neighbourhood of `alphaEmbeddingInclusion` in the original compact-open embedding space `Emb4`. It consumes exactly the accepted `originalLocalExtensionAlexander`, preserving the original embedding parameter and every point of the full source `alphaCube 4`.


Fresh official whole-source compilation completed with zero diagnostics. All **64** compiled declarations passed the complete native axiom census. Preservation checks passed for **27,981** shared source/configuration/cache files and **36** earlier worker files.

The main result is `EdwardsKirbyPeriodization.exists_original_cube_deformation`. Given any `Q : TopologicalSpace.Opens Emb4` containing the original inclusion, it constructs:

```lean
∃ (P : TopologicalSpace.Opens Emb4) (hi : alphaEmbeddingInclusion ∈ P)
  (hsub : (P : Set Emb4) ⊆ originalExtensionNeighborhood)
  (Psi : C(P × unitInterval, Emb4)), ...
```

The output has the literal formula

```lean
(Psi (h,t)).1 x =
  (originalLocalExtensionAlexander ⟨h.1, hsub h.property⟩ (t : ℝ)).symm (h.1.1 x)
```

and proves all of the following:

- `Psi (h,0) = h.1` as an equality in the original `Emb4`.
- At time one, `Psi` equals the original inclusion on the entire closed `alphaCube 1`.
- The actual original inclusion parameter stays fixed for every time.
- Every ambient source-boundary point of the closed four-cube retains exactly its original value under `h` throughout time.
- The entire `Psi(P × unitInterval)` lies in the supplied `Q`.
- Every input embedding in the constructed `P` satisfies the actual uniform original-map bound `‖h x - x‖ < 1/2` for every source point of the closed four-cube.

The family is a native continuous map into the compact-open subtype `Emb4`, not just a theorem about pointwise-continuous evaluations. `continuous_cubeDeformationMap` proves uncurried joint evaluation continuity from the actual Alexander inverse family and the actual original embedding evaluation. Native `ContinuousMap.continuous_of_continuous_uncurry` supplies compact-open continuity, and the subtype map retains injection. `injective_cubeDeformationMap` is homeomorphism injection composed with the original embedding's injection.

## Actual source boundary and uniform margin

`cubeFourSourceBoundary` is defined as `{x : alphaCube 4 | x.1 ∈ frontier (alphaCube 4)}`, using the ambient frontier in `AlphaFourSpace`. It is not the frontier of the cube in its own subtype topology.

`alphaCube_four_eq_closedBall` identifies the original sup-norm cube with `Metric.closedBall 0 4`. The exact equivalent boundary descriptions are proved in:

```lean
mem_cubeFourSourceBoundary_iff_norm
mem_cubeFourSourceBoundary_iff_coordinate
```

They give, respectively, `‖x.1‖ = 4` and `∃ i : Fin 4, |x.1 i| = 4`.

`cubeHalfCloseNeighborhood` is a real open compact-open neighbourhood in the original `Emb4`, constructed from the jointly continuous original error map `(h,x) ↦ h x - x` and the compactness of the whole source. Its inclusion witness is proved directly from zero error. Intersecting with `originalExtensionNeighborhood` gives the actual open `cubeDeformationNeighborhood` and its actual inclusion witness.

`cubeDeformation_boundary_image_norm` derives `3 < ‖h x‖` on the source boundary using `‖x‖ = 4`, the uniform error strictly below `1/2`, and the triangle inequality. Boundary support avoidance is therefore an output of actual original-map smallness, not an input certificate. `originalCubeDeformation_boundary` then applies the proved inverse-support clause of the exact Alexander family for unit time.

## Ordinary neighbourhood control is constructed

The deformation is first defined independently of `Q`, on the actual base neighbourhood, as `originalCubeDeformation`. For any open `Q`, `cubeControlledParameters Q` is the set of base parameters whose already constructed entire time path lies in `Q`. This set is proved open using the native compact-open subbasic `MapsTo` theorem and compactness of `unitInterval`. The fixed inclusion path proves the inclusion belongs to this open set whenever inclusion belongs to `Q`.

The open subtype embedding into the original `Emb4` makes its image `cubeControlledNeighborhood Q` an actual open neighbourhood in the original parameter space. The restriction `originalCubeDeformationWithin Q` preserves each original embedding exactly and supplies the main theorem. No input hypothesis asserting trajectory containment, boundary avoidance, a deformation, or a desired conclusion occurs.

The constructed neighbourhood is nonempty with the actual inclusion witness. Its entire time trajectory lies in `Q`; in particular, the time-zero identity also implies this smaller input neighbourhood is contained in `Q`.

## Verification and preservation

New source and audit commands, from this assigned worker directory:

```sh
python3 resume-004/compile.py OriginalCubeDeformation.lean
python3 resume-004/compile.py Audit004.lean
python3 resume-004/preserve.py check
```

The runner uses official Lean 4.35.0 and explicit output files only in `resume-004/objects`. The path consists of the new objects, the frozen accepted Alexander objects from `resume-003`, the exact frozen `original-local-evidence/objects` research prerequisites, and the fixed native paths. It neither rebuilds nor edits those prerequisites. The previous Alexander gates are not rerun.

The audit enumerates every declaration by ownership in the newly imported compiled `OriginalCubeDeformation` module, including private and generated declarations, and uses native `Lean.collectAxioms` on each. It rejects own axioms, unsafe declarations, and dependencies outside `propext`, `Classical.choice`, and `Quot.sound`. The final counts and outcomes are in `verification-004.json` and `resume-004/axiom-census.json`.

`resume-004/preservation-before.json` and `preservation-after.json` track 27,981 selected exact reference source, fixed configuration/toolchain, imported native/frozen object, and companion-cache files around the final fresh compilation and census. `resume-004/frozen-before.json` separately tracks earlier worker sources and evidence. The final preservation outcomes, source/object hashes, clean compilation log, and task progress are recorded in the verification file and `resume-004/progress.json`.

This is an author-verified k=0 closed-cube consumer for root acceptance and integration. It does not supply the attaching-side spatial relativity for k>0, finite/global fragmentation, S2, or the complete topological four-dimensional Poincaré formalization. Those remain separate obligations; the k=1 construction belongs to root/geometry.
