# Actual puncture proper homotopy equivalence

The round-two endpoint is

```lean
Poincare4D.ProperRecognition.exists_proper_homotopy_equivalence_puncture
```

in `ActualProperEquivalence.lean`. Under **only** `[TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]`, `h : M ≃ₕ Sphere4`, and a specified `p : M`, it constructs

```lean
∃ (F : C(({p}ᶜ : Set M), Euclidean4))
  (G : C(Euclidean4, ({p}ᶜ : Set M))),
  IsProperMap F ∧ IsProperMap G ∧
  ∃ (H : (G.comp F).Homotopy (ContinuousMap.id ({p}ᶜ : Set M)))
    (K : (F.comp G).Homotopy (ContinuousMap.id Euclidean4)),
    IsProperMap H ∧ IsProperMap K
```

Thus each homotopy is proper **as the whole map from the closed time cylinder**. No time-slice interpretation is used. No proper-equivalence/recognition/collar/relative-homotopy premise occurs in this final theorem. It does not conclude a homeomorphism or the original Poincare theorem.

## Exact construction

The actual disk chosen by the independently supplied `exists_actual_core_equivUnder h p` has compact exterior C, a literal chart spherical end, and actual boundary-compatible maps `f : C → D4`, `g : D4 → C`.

`TailInversion.lean` constructs a genuine homeomorphism **only of the already known chart tail**:

```lean
tailEquiv d hd : Tail d ≃ₜ Exterior
Tail d = {x : M \ {d 0} | x.val ∈ range d}
Exterior = {x : Euclidean4 | 1 ≤ ‖x‖}
```

It uses Mathlib's `EuclideanGeometry.inversion 0 1`. The exact formula is `inv4 x = (‖x‖⁻¹)^2 • x`, its norm is `1 / ‖x‖`, and its square is the identity. Nonzero inverse-chart coordinates are proved from actual chart injectivity and puncture membership. `chartTailPoint`, `tailCoord_chartTailPoint`, and `tailEquiv_chartTailPoint` fix the precise nested subtype coordinates.

`CrossSpaceMaps.lean` pastes along finite closed covers:

- Forward F equals f on C, and `inv4 v` on the literal chart point `d v` for every nonzero disk coordinate v, including the boundary.
- Reverse G equals g in the closed Euclidean unit ball, and `d (inv4 x)` on the entire closed exterior. The inverted coordinate is proved to belong to the disk and be nonzero.
- On the overlap, both maps agree on the **whole** actual S3, using the exact boundary values of f and g.
- Properness of F follows by containing `F⁻¹ K` in the union of the actual compact core in P and the compact tail preimage under `tailEquiv`.
- Properness of G follows by containing `G⁻¹ K` in the union of the compact unit ball and the compact exterior preimage under `tailEquiv.symm`. Tail and exterior inclusions are closed embeddings; no map from P to its compactification is treated as proper.

`CrossCompositions.lean` proves all four exact formulas:

```text
G(F(core x)) = core(g(f x))
G(F(tail x)) = tail x
F(G(ball x)) = f(g x)
F(G(exterior x)) = exterior x
```

`EuclideanHomotopyExtension.lean` extends the existing proved disk-side relative inverse homotopy by the identity over the closed exterior. The compact preimage of K is closed and contained in `I × (K ∪ closedBall 0 1)`, proving uniform properness over the **entire** I.

`ProperEquivalence.lean` contains the honest conditional assembly with the core-side `HomotopyRel` as a visible input. It extends that relative homotopy by the round-one proved actual puncture theorem, then proves the endpoints equal the exact G∘F and id using the composition formulas and the actual closed cover.

`ActualProperEquivalence.lean` discharges that conditional input by consuming the **proved** root integration `CoreRelativeHomotopy.exists_actual_core_equivUnder`. Its maps' pointwise boundary equalities are `e.map_toBase_apply` and `e.map_fromBase_apply`, and its core-side inverse homotopy is `e.leftInv`. The centered disk equality is substituted to recover precisely the requested original puncture at p.

## Complementary geometric work consumed

No complementary geometry was duplicated. Before integration, read the root's five-source PASS in `../core_relative_homotopy/bundle-evidence/verification.json` and the frozen author handoff for `../core_collar_absorption/`. Then recompile the actual sources into this directory's own `objects/`:

1. `../core_collar_absorption/CoreCollarAbsorption.lean`: actual smaller concentric chart disk and exact free-end absorption, without a recognition assumption.
2. `../core_relative_homotopy/MappingCylinderRelative.lean`: native HEP correction and relative homotopy out of the genuine mapping cylinder.
3. `../core_relative_homotopy/ActualCoreRelative.lean`: actual core equivalence under its complete sphere, from the original h,p.

No research author's object was copied as the proof evidence for any of these inputs.

## Verification and preservation

Run from this worker directory:

```sh
python3 round2/verify.py
```

The gate empties **round2/objects/**, compiles all eleven sources (the frozen round-one two, the three complementary inputs, and all six new round-two files), then queries every public declaration in `round2/AxiomAudit.lean`. It checks zero diagnostics in all source compiles, zero warnings, only `propext`/`Classical.choice`/`Quot.sound`, no forbidden proof tokens, stable source/config hashes, and stable selected old cache hashes. The selected old package/reference/canonical/toolchain objects are recorded precisely in `round2/evidence/old-cache-reuse.json`; no research object prefix is reused. This is a fresh new-source/integration check, not a fresh rebuild of those libraries.

All round-one sources and verification artifacts remain untouched. `frozen-round1-artifacts.json` records the 15 preserved files and the gate checks every hash. New proof files, objects, audit files, logs, source-freeze record, progress and handoff are confined to this round-two subdirectory. No spawning, extra terminals, automations, background workers, global settings changes, commits, pushes or publication.

**Author fresh gate PASS**: all 11 complete source compiles have zero diagnostics; all 62 public declarations (39 new in round two) were queried; only `propext`, `Classical.choice`, and `Quot.sound` occur. The 5427-source import closure and 5463 total dependency/configuration/script records checked by the gate are unchanged, all 5416 reused old object hashes are stable, and all 15 frozen round-one artifact hashes match. Full records are in `round2/evidence/verification.json` and `round2/PROGRESS.json`. Independent root review is separate.

## Remaining scope

For this worker's proper-homotopy target, the theorem is assembled with the complementary actual geometry; no relative extension input remains assumed. Root review and any desired integration into a common proper-homotopy vocabulary remain.

The original topological Poincare theorem is **not** concluded. Casson/DET relative geometry, smoothing and the proper h-cobordism/recognition consumer remain separate obligations owned by the coordinator and other workers. The naive W projection and R-factor cancellation are unused throughout.
