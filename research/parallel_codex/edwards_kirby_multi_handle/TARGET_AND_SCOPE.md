# Index-two standard relative handle: exact target and implemented producer

The primary source is Edwards–Kirby, *Deformations of spaces of imbeddings*, printed p65 (definition Bⁿ=[−1,1]ⁿ), p67 Lemma4.1, and pp84ff §8 alternative periodization. The local Powell PDF/text are retained in `open_smoothing_source/sources`; neither source is edited. The construction follows this published theorem; no research/disproof skill was used.

## Exact nonvacuous Emb2 target

Use native sup-norm `Spatial2 = Fin 2 → ℝ`, `SidePair = Icc(-1)1 × Icc(-1)1`,

```
M2 = SidePair × Spatial2
K2 = SidePair × closedBall (0 : Spatial2) 4
H2 = SidePair × closedBall (0 : Spatial2) 1
sideBoundary(b0,b1) := |b0|=1 ∨ |b1|=1
sourceBoundary(p) := sideBoundary p.side ∨ ‖p.spatial‖=4
Emb2 = {e : C(K2,M2) //
  Injective e ∧
  (∀p, sideBoundary (e p).side ↔ sideBoundary p.side) ∧
  (∀p, sideBoundary p.side → e p=inclusion p)}
```

The source/target retain the original product topology and compact-open map topology. Since K2 is compact and M2 Hausdorff, continuous injections are actual embeddings. The target boundary membership condition is the paper's proper-boundary convention, not an additional compact-preimage condition. No individual side coordinate is assumed to be preserved in the interior, and no side coordinate is treated as an external parameter.

The eventual output is an actual open inclusion neighborhood P and `Ψ : C(P×I,Emb2)` with t0 equal to the original e, t1 equal to inclusion on all H2, unchanged original values on the **entire** sourceBoundary for all t, and inclusion parameter fixed for all t. For a prescribed open Q containing inclusion, the whole deformation can be required to stay in Q by an actual compact-time parameter restriction. This target is **not** claimed proved in these two files.

This is a genuine geometric space rather than an identity-only specification. For example, for c≠0 the map `(b,z) ↦ (b,z+c(1−b0²)(1−b1²)e0)` is a continuous embedding of K2 into M2, fixes every attaching-side point, and preserves exactly side-boundary membership; its inverse on its image subtracts the same b-dependent vector. It changes central values and converges jointly to inclusion as c→0. This example is a specification consistency observation, not a separately compiled witness theorem in the present batch.

## Completed actual two-side producer

`TwoSideDoubling.lean` is a direct identity extension across the entire square, not a treatment of the second side as a parameter. For general X and actual

```
h : C(Segment × (SidePair × X), ℝ × (SidePair × X))
Injective h
∀p, sideBoundary p.side → h p=(p.height,p.base)
```

it constructs the continuous map on `Segment×((ℝ×ℝ)×X)` which evaluates h after genuine coordinatewise clamp when `max |b0| |b1|≤1`, and is the original cylinder inclusion outside that square. At the seam max=1, one real side has absolute value1, so the whole input is fixed by h. This proves actual continuity on all edges and corners. Cross-region injectivity follows because every original h output lies in the closed side square while the exterior identity output does not. The original-cylinder formula and exterior identity formula are explicit theorems.

For X carrying ordinary charts in an arbitrary finite-dimensional real normed E, the existing boundaryless manifold IoD theorem applies to that **constructed double**, whose side coordinates are both real. Taking the exact preimage under the real-coordinate inclusion gives `isOpen_image_sourceInterior_twoSides` on the original cornered space. No boundaryless structure on SidePair is imposed. `isOpen_range_twoSide_selfMap` and `surjective_twoSide_selfMap` then give genuine openness and onto for continuous injective self-maps of SidePair×X fixing its full boundary, when X is Hausdorff, compact and connected.

`RelativeTwoSideTorus.lean` actually consumes this openness in the existing cylinder stretch/paste/period-eight quotient. Its input is one original continuous cylinder family h, fibrewise injectivity, fixation of the full square-boundary cylinder, **whole union-boundary** membership equivalence, and `0<δ≤1/72` with actual height error≤δ. All coordinates may be mixed by h.

It constructs `relativeTwoSideCylinderTorusHomeomorph` of

```
TwoSideFullTorus m = PeriodCircle × (SidePair × (Fin m → PeriodCircle))
```

with actual onto proof, jointly continuous forward/inverse evaluation, complete boundary-square times torus fixed, exact whole closed-cylinder quotient formula, and identity normalization. Native AddCircle/pi/product charts are constructed in the proof; no openness, surjectivity, homeomorphism, inverse, extension, or quotient-injectivity certificate is an input. For m=1 the actual space is SidePair×T², of total dimension4. The genuine parameter space P is arbitrary Hausdorff; it is not assumed compact.

## Exact remaining raw-Emb2 producer and later steps

The cylinder h remains an explicit geometric input of the completed torus theorem. It is not yet produced from the original Emb2 neighborhood. The next step is the two-dimensional actual alphaPlane product with **both** side coordinates unchanged, then compact-open range/height/central-image restrictions, with conjugation by the actual image inverse. This should supply the exact input h above from an original coordinate-mixing Emb2, as the index-one batch did with alphaThree. It still needs to be implemented; it is not an unnamed premise in a final Emb2 theorem.

After that, a two-coordinate native small-chart lift must produce the same actual SidePair×ℝ² bounded homeomorphism, jointly continuous both ways, full-side fixed and literal on the central handle. Its coordinate bridge to the terminal-owned general side-block operator should use the actual isometry `(b0,b1,z0,z1)`. The terminal owns identity extension / full-E4 radial / Alexander preservation, so these two files do not duplicate those operations or pretend that transverse-only compactification works for a mixed-coordinate map. The final `A⁻¹ ∘ e` deformation, whole outer source-boundary values and arbitrary-Q localization remain consumers to prove.

Index3 likewise remains separate. No all-index theorem or global Edwards–Kirby/Lees/S2 theorem is asserted by this batch.

## Verification and roles

All new source hashes are frozen in `SOURCE_FREEZE.json`. Exact actual loader/cache provenance, zero-diagnostic whole-source runs, and native complete declaration axioms are recorded by `evidence/verify.py`. The gate freshly rebuilds only these two new sources; all earlier research objects come from accepted peer prefixes and native package/reference objects are read-only reused. These targets are authored by geometry_replacement. Their nonauthor review is assigned to root and is not conflated with the author gate.

Author FINAL PASS: session47786 DONE0. Fresh2 whole sources zero diagnostics, all78 native declarations (including private/generated) only standard3 axioms,30 public. Module census33/45 total and12/18 public. Actual header count5557,5555 older objects reused,57610 tracked hashes unchanged; new target objects were selected only from the empty evidence overlay. All13 older research modules additionally match their accepted peer actual-loader objects and frozen source hashes. See `evidence/prior-peer-provenance-match.json`. Root's nonauthor independent review is a distinct next gate.
