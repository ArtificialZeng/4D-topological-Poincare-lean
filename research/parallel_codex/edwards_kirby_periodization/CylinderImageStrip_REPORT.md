# CylinderImageStrip — actual strip coverage producer

Author source frozen: `CylinderImageStrip.lean`, SHA256 `a1b0cd43ef738c2f740d95c81a9bbf1070a58b084e918e6ba6fbce87bc1a2ab8`. This file uses only Mathlib imports. The older CompactEmbeddingFamily and ParametricConjugation sources are unchanged.

## Exact API and hypotheses

`Segment` is the actual closed interval [-4,5]. `sourceInterior X` is the subset of Segment×X with first coordinate strictly between -4 and5. `strip X δ` is (-4+δ,5-δ)×X.

For X Hausdorff, compact and connected, `strip_subset_range` takes an actual continuous map `h : C(Segment × X, ℝ × X)`, 0<δ≤1/12, an open ambient image `h '' sourceInterior X`, and the pointwise bound `|(h p).1-p.1.val|≤δ` at **all** source points, including both end faces. It proves the whole actual strip lies in range h. It does not take that inclusion, an inverse map, or an ambient surjectivity certificate as an input. ConnectedSpace includes nonemptiness of X.

Injectivity of h is unnecessary for this exact conclusion and is deliberately not a premise. The open interior-image premise remains real and explicit: a later application to the paper's embedding h₁ must produce it by actual invariance of domain. This file has not made that application or constructed the paper's cylinder embedding α.

`parameter_strip_subset_total_image` applies the same δ uniformly to an arbitrary topological parameter P and a jointly continuous family f. It proves P×strip is contained in the literal range `(p,q) ↦ (p,f(p,q))`. It imposes no compactness, local compactness, separation or manifold assumption on P. It does not turn that image inclusion into a joint inverse outside the actual image.

`strip_subset_range_inclusion` actually proves the premises for the literal inclusion Segment×X→ℝ×X and consumes the main theorem. This is a nonvacuous application for every such X, including X=Unit; no inclusion certificate is presumed.

## Actual proof

The whole range is closed because the actual source is compact and the target Hausdorff. Within the strip, the range equals the interior-source image: the complete height bound excludes a preimage on either source end face. Hence its preimage in the strip subtype is both closed and open. The strip is preconnected because its real interval and X are preconnected. Choosing x₀∈X, the actual image h(0,x₀) lies in the strip by δ≤1/12. The nonempty clopen subset is therefore the entire strip. No fibrewise frontier is identified with a total frontier, and no inverse or extension is chosen.

## Compilation and evidence

The complete final source compiled under official Lean4.35 with zero diagnostics (development session23308 DONE0). The earlier real-topology import omissions and the one letI style warning are retained in development logs; they required no new mathematical premise.

The separate empty-object author gate is in `cylinder-strip-evidence/`. It compiles the entire frozen source, enumerates every compiled declaration including private/generated, checks all transitive axioms against propext/Classical.choice/Quot.sound, verifies the actual target loader is the fresh object, excludes development/old author target fallback, and freezes all selected old native object/sidecar hashes. Its machine terminal is `cylinder-strip-evidence/verification.json`; this is author verification, not nonauthor peer review. Prior native Mathlib/package/toolchain dependencies are reused read-only, not rebuilt or reaudited as a whole library.

Final author gate session34317 DONE0: fresh1 whole source zero diagnostics, **8 compiled declarations /6 public**, all only the standard three axioms. **3193 actual loaded modules** (3192 prior native modules +fresh target), **9583 tracked hashes** unchanged, including both older frozen sources. Every generated declaration was included.

The subsequent relative-image/frontier geometry, explicit PL maps, circle descent/injectivity and E–K deformation remain outside this file's result. No original open-immersion or Poincare endpoint is claimed.
