# Actual fixed-fibre local immersion — AUTHOR FINAL PASS

`ActualLocalImmersion.lean` is frozen at SHA256 `06ee5a0689d66f23ffcd747ba930bfd02a7473e1387aa278b69039645ee4e6de` (110 lines). Whole official Lean4.35 compile55988 completed exit0 with zero diagnostics. No earlier frozen source or canonical/reference file was edited. Author gate15832 completed exit0: `actual-local-immersion-evidence/verification.json` is PASS. Fresh whole-source compile has zero diagnostics/warnings; native all4 compiled constants (2 public, 2 generated) use only the standard three axioms. All 6206 actual headers including Init and 61635 source/cache/config/sidecar hashes remain fixed. This report does not claim independent review.

## Exact producer

Namespace `PunctureSmoothing.Microbundle`:

- `tangentFibrePoint (p:P) (a:A) (x:P)` is literally the actual pullback point `⟨((a,p),(p,x)),rfl⟩`.
- `exists_uniform_local_immersion` takes a finite-dimensional real inner-product model E, an original topological charted space P modeled on E, any compact parameter space A, a fixed p:P, an actual continuous base map `f:A×P→E`, and the **original genuine** BMR F from the tangent-source pullback by the spatial projection to the actual tangent microbundle of E.

It constructs U open with p∈U and a jointly continuous `g:C(A×U,E)` such that, for every parameter a:

1. `x↦g(a,x)` is an actual `IsOpenEmbedding` into E;
2. `g(a,p)=f(a,p)`;
3. every original point `tangentFibrePoint p a x` lies in F.source;
4. its original total-space value is exactly `(f(a,p),g(a,x))`.

Thus the last formula is also `(g(a,p),g(a,x))`: it is the actual differential germ on the fixed tangent fibre, not merely a local embedding chosen independently of F. A native compact simplex is an immediate allowed parameter space. The real four-dimensional puncture is a specialization; no smoothness, global triviality, separation, countability or compactness of P is an input. Compactness is required only of the parameter space A. General finite dimension, including dimension0, is already supported by the existing IoD theorem without a new argument.

## What is actually constructed

Lines42–57 construct the original fixed-fibre evaluation map I and its actual open preimage of F.source. Since F is defined at the entire section, this open set contains A×{p}. The native generalized tube lemma produces a **single** U valid for all a, not independently selected parameter neighbourhoods. There is no common-domain certificate among the inputs.

Lines58–71 define g as the second coordinate of **the original** F.toFun on these source points and prove joint continuity by restricting F to its true domain. F.projection_eq produces the first-coordinate formula. Lines72–79 use F.fibre_injective at the actual base (a,p) to prove injectivity of each g(a,−). Lines83–103 call the accepted `DifferentialGeometry.Topology.isOpen_image_of_continuousOn_injOn` for every actual open subset of U; no IoD proof is copied, no openness is assumed. The center equation comes directly from F.map_section.

## Exact role in Lees

This implements the point-germ step of the original Aarhus pp299–300: formal tangent-fibre data at a fixed point evaluate to a local immersion, with uniform domain for compact family parameters. It supplies the local starting ingredient for the disc/0-handle argument described on pp298–300.

It **does not** claim that the original continuous f is a local homeomorphism, that its full formal map F is realized on all base fibres, that the family is globally defined on P, or that handle/open-manifold realization has been proved. It outputs the requested joint continuity and per-parameter open embeddings; no additional unproved identification with an existing simplicial regular-homotopy type is claimed. TheoremB, lower-index handle extension and the global open realization consumer remain separate actual obligations.

## Verification boundary

The source imports only normal canonical `FormalImmersionReverse` and the accepted reference `InvarianceOfDomainManifold`. Its author gate freshly recompiles this one source from an empty object overlay, inventories all its compiled public/private/generated constants and checks standard axioms, verifies actual recursive headers including implicit Init and actual loader paths, and freezes every selected source/cache/config/sidecar hash before and after. It reuses accepted canonical/native/reference dependency caches read-only and does not claim to rebuild the whole dependency library.
