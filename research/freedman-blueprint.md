# A source-grounded four-dimensional route

Research date: 2026-10-16. This is a proof blueprint and source audit, not a Lean proof certificate.

## Verified source facts

[Freedman 1982](https://www.maths.gla.ac.uk/~mpowell/1982_The%20topology%20of%20four-dimensional%20manifolds.pdf), *J. Differential Geom.* 17, 357–453:

| Result | Printed page | Relevant content |
|---|---:|---|
| Theorem 1.1 | 361 | A Casson handle is standard **as an attaching-region pair**. Addendum A gives a homeomorphism smooth on an attaching collar. |
| Corollary 1.2 | 366 | A topological 4-manifold properly homotopy equivalent to R⁴ is homeomorphic to R⁴. The characterization includes simple connectivity at infinity. |
| Theorem 1.6 | 371 | Topological Poincaré; its smoothing argument uses contractibility of the puncture. |
| Theorem 5.1 | 393 | A six-stage tower contains a geometrically controlled Shapiro–Bing handle, retaining the first four spines. |
| Theorem 9.1 | 432 | A sphere surjection whose singular values are tame zero-dimensional and nowhere dense is approximable by homeomorphisms. |
| Theorem 10.3 | 435 | Simply connected smooth proper 5-dimensional h-cobordisms, simply connected at infinity, are topological products; existing side product data are respected. |

The applications sometimes say “10.4”; the relevant displayed product theorem is labelled **10.3** on page 435. Section 9 assumes continuous surjections before its theorem: omitting surjectivity in a literal translation is wrong (consider a constant map).

Downloaded scan: `research/sources/freedman1982.pdf`, SHA-256 `e1f8fa0954129889038b709a41e5583488e8527831351558af176b8326a713c7`. The accompanying text is OCR and should not determine disk-boundary notation; the scan distinguishes closed disks from their interiors.

## Recommended deep interface

Target the recognition theorem of Corollary 1.2, rather than the full intersection-form classification:

```text
V is a Hausdorff, second-countable topological 4-manifold without boundary;
V is contractible;
for every compact K ⊆ V there is a compact L ⊆ V containing K such that
every loop in V \ L is null-homotopic in V \ K.
-----------------------------------------------------------------------
There exists a homeomorphism V ≃ₜ R⁴.
```

The proposed loop formulation is a representation choice for formalization. It must use a null-homotopy in the larger complement, not merely a zero map on first homology. To avoid basepoint transport bookkeeping one can quantify over continuous maps from `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`, with each extension taking values in the indicated complement. Loop-based `Path.Homotopic` is another implementation.

This interface is a theorem to prove, not a permissible extra axiom or a typeclass field from which to claim the benchmark. It deliberately separates the puncture's accessible algebraic topology from the genuinely four-dimensional recognition step. A complete implementation of it would need finite handle calculus, Casson embedding/standardness, relative smoothing, and the proper product argument; this audit does not assert those dependencies exist in Lean.

## A smaller concrete core to attack first

Theorem 9.1 is a sharply bounded next theorem, closer to the reference library's existing topology than the whole Casson-handle construction. For the standard metric four-sphere `S4`, define

```text
Sing(f) = {y | there are x ≠ x' with f(x) = y = f(x')};
TameZero(A) = every point of A has arbitrarily small embedded closed
             4-cell neighborhoods whose boundaries avoid A;
NearHomeo(f) = for every ε > 0 there is h : S4 ≃ₜ S4 with
              ∀ x, dist (f x) (h x) < ε.
```

The exact proof obligation is

```text
Continuous f ∧ Surjective f ∧ TameZero(Sing(f)) ∧ NowhereDense(Sing(f))
    → NearHomeo(f).
```

Start with finite singular-value sets, then countable null decompositions, while keeping the eventual target above unchanged. A finite result alone will not standardize arbitrary Casson handles. The closed-relation limit construction should keep *both* forward and inverse fiber diameters tending to zero; a uniform limit of homeomorphisms alone can collapse fibers.

Reusable source-level candidates in the pinned reference repository are:

- `Topology/Cellular/CellularShrinking.lean`: `exists_shrinking_limit` and `exists_shrinking_quotient`; their limits are surjections with explicitly collapsed fibers, not automatically homeomorphisms.
- `Topology/Schoenflies/BrownTwoFiber.lean`: a sphere surjection with precisely two nondegenerate fibers gives cellularity of both fibers.
- `Topology/Schoenflies/BrownSchoenflies.lean`: relative cellular collapse and disk reconstruction.
- `Topology/Cellular/CellularLocalization.lean`: supported cellular collapse and transport.

These are candidates, not certified imports: the root task is separately checking the reference dependency closure with its Lean 4.35.0-rc3 toolchain. Their signatures do not already supply tame-zero shrinking for an arbitrary countable family.

## Four traps and their correct obligations

1. **Contractible open 4-manifold.** Contractibility alone is insufficient. Mazur explicitly constructs contractible smooth compact 4-manifolds with non-simply-connected boundary ([original 1961 article, DOI](https://doi.org/10.2307/1970288); [author bibliography with original abstract](https://celebratio.org/Mazur_BC/article/318/)). Taking the interior preserves contractibility. A boundary collar gives a cofinal sequence of end neighborhoods with the same nontrivial fundamental group and identity bonding maps. Such an interior fails the quantified condition above, whereas R⁴ satisfies it. This is a direct obstruction, not a smoothing distinction.

2. **Casson handle standardness.** The reusable conclusion must retain the attaching region, and a chosen attachment needs compatibility on a collar. An unmarked abstract homeomorphism of interiors does not justify replacement inside another manifold. To replace an already parameterized attachment one must compose the marking or prove an appropriate relative extension; “homeomorphic as a pair” should not silently be strengthened to “pointwise identity on every preassigned marking.”

3. **Homology sphere.** `H₀ = Z, H₄ = Z, Hᵢ = 0 otherwise` is an algebraic assertion, not a homotopy equivalence. The route from an acyclic puncture to `ContractibleSpace` additionally needs simple connectivity and a CW-type/Whitehead argument. Likewise the boundary of a compact contractible four-manifold is a homology three-sphere and may have nontrivial π₁, as Mazur's examples demonstrate. Replacing “homotopy sphere” by “homology sphere” in a theorem signature changes the mathematics.

4. **Smoothing.** The special contractible-puncture route can avoid the full general Quinn theorem, but it still needs a proved smoothing theorem and a proved vector-bundle reduction. The foundations survey explicitly distinguishes these two situations: prior smoothing theory suffices when the unstable tangent microbundle classifying map lifts, and contractibility supplies that special lift; arbitrary connected open four-manifolds required later Quinn input. This is explained in [Friedl–Nagel–Orson–Powell, §9.1, pp.71–72](https://www.maths.gla.ac.uk/~mpowell/GuideTopMfd.pdf). Thus no independent computation of the closed manifold's Kirby–Siebenmann invariant is necessary for the *special* recognition route, but “puncture is open” is not by itself a Lean proof of smoothability.

## Exact outer chain proposed for the benchmark

The arrows below are work packages, not completed lemmas:

```text
benchmark homotopy equivalence M ≃ₕ S4
  → compactness, second countability and nonempty M
  → choose p : M
  → V := M \ {p} is a topological 4-manifold
  → V is simply connected and acyclic
  → V has CW homotopy type and is contractible
  → V is simply connected at infinity
  → [recognition core above, still to prove] V ≃ₜ R4
  → [existing independently checked compactification lemma] M ≃ₜ S4.
```

The infinity step does not require Freedman: for compact M, choose successively smaller coordinate balls around p disjoint from a prescribed compact subset of V. Their punctures have simply-connected S³ cross-section; the complement of a smaller chart ball is a compact larger obstacle L. The argument must be implemented with the actual chart and its compact closed subballs. The contractibility step requires global homotopy/homology work; a chart only controls the end, not the whole puncture.

## External Lean search, current evidence

Web searches for Casson/Freedman/Lean and exact theorem names found no completed four-dimensional core that can be imported as established code. This is a scoped search result, not a nonexistence theorem.

- [Prove2Me punctured contractibility](https://prove2.me/theorems/d7bb3a1a-9b87-436d-a511-fd7808ff9079), [punctured Euclidean recognition](https://prove2.me/theorems/caec5b7d-3d9a-4c23-ab69-6f6218b63945), and [Quinn smoothing](https://prove2.me/theorems/e18d319c-82d8-4133-95ec-c1498a4debef) are displayed as **Open**. They supply problem statements and sources, not available proofs.
- [FrenzyMath/Poincare-Conjecture](https://github.com/frenzymath/Poincare-Conjecture) describes an active incomplete **three-dimensional** formalization. Its existence does not establish four-dimensional Casson-handle theory.
- [LeanCollisionRank](https://github.com/logical-intelligence/LeanCollisionRank) explicitly excludes the topological application from its coverage. Its concrete Sturmian applications use named external axioms. The abstract group-theoretic bound cannot replace a disc-embedding theorem.

No publication, upload, submission, or contact was made during this research.
