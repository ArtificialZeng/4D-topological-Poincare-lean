# CylinderOrbitFibers — exact literal seam fibres

Author source frozen: `CylinderOrbitFibers.lean`, SHA256 `006c7b7b4442c5ce8c6988c0914718ea5ada1c0c6a5372967393395a36777670`. Only `Mathlib.Basic.Real.Basic` and `Mathlib.Tactic.Linarith` are imported. X is an arbitrary type: no topological, compactness, separation, connectedness or nonemptiness hypotheses are imposed.

## Actual contracts

`Long`=[-4,5], `Short`=[-4,4]. `toLong` is the literal inclusion. `raisePoint p hp` is the actual point `(p.height+8,p.X)` in Long×X, with its membership proved from the lower collar inequality `p.height≤-23/6`. `top x` and `bottom x` are the whole source end faces `(4,x)` and `(-4,x)`.

For actual functions h₁:Long×X→ℝ×X and h₂:Short×X→ℝ×X, the hypotheses are:

- h₁ and h₂ are injective as the stated original functions;
- the height error of h₂ at **every** original source point is ≤1/24;
- on the entire closed top collar t≥23/6, h₂(p)=h₁(toLong p);
- on the entire closed bottom collar t≤-23/6, h₂(p) is h₁(raisePoint p) translated by -8 in the real coordinate, preserving the whole X output coordinate.

No periodic quotient or desired fibre classification is a premise. No global h₁ inverse is selected. The eventual construction of these particular input functions and collar/bound estimates is outside this algebraic producer.

`eq_or_endpoints_of_orbit` proves: if h₂(p) and h₂(q) have equal X output and real-coordinate difference exactly 8k for k∈ℤ, then p=q, or there is one x with p=top x and q=bottom x, or there is one x with the reversed two endpoints. The same X parameter is proved, not merely equality of endpoint heights.

`orbit_iff_eq_or_endpoints` supplies both directions for the **existence** of an integer k. The reverse direction proves that both complete endpoint faces really have the claimed normal equality and ±8 difference through the same actual h₁(4,x), using an explicit equality of the two Long source points. It is not a definition of the kernel of h₂ or of its later quotient.

## Exact proof of the difficult direction

The height bounds and the actual Short bounds force -2<k<2. Integer arithmetic leaves k=-1,0,1. For k=0, equal height and equal X output give equal h₂ values, and only here is h₂ injectivity used.

For k=1, the two ≤1/24 errors force p into the actual top collar and q into the actual bottom collar: their distance from the corresponding endpoint is at most 2/24, strictly smaller than the collar width1/6. Applying the full collar formulas, the height difference8 cancels the actual bottom translation, and normal equality gives

    h₁(toLong p) = h₁(raisePoint q).

Original h₁ injectivity therefore gives p.height=q.height+8 and the same original X parameter. The original Short bounds then force p.height=4 and q.height=-4. The k=-1 case applies this exact argument with p and q reversed. The private helper proves this step directly; the final classification is not assumed in it.

## Mechanical evidence and scope

The final minimal-import whole-source direct compile (session31565) exited0 with zero diagnostics. The earlier attempt used a deprecated uncached Real import path; changing it to the real fixed-library Basic.Real.Basic module required no source assumption change. The first valid broad-tactic import compile also passed; then the import was reduced to Linarith without proof changes.

The separate empty-object author verifier is `cylinder-orbit-evidence/verify.py`: full frozen source, native all-constant census including private/generated, transitive standard-three-axiom check, actual loader path guard, prior dependency object/sidecar snapshots, and before/after hashes including the three older frozen sources. This is author verification, not an independent mathematical peer review. Only native existing Mathlib/package/toolchain caches are reused read-only; no previous proof library rebuild is asserted.

Final author gate session4174 DONE0: fresh1 complete source zero diagnostics, **23 compiled declarations /8 public**, all transitive axioms in the standard three. The actual loader has **2462 modules** (2461 native old +fresh target), and **7391** selected source/control/object/sidecar hashes are unchanged. The native census includes the private positive-orbit helper and every generated declaration. The final source is124 lines.

This does not yet construct h₁/h₂, derive the actual input collars/height bound/injectivity, descend the map to a circle/torus, produce torus surjectivity, or close E–K/Lees/open immersion. It establishes precisely the previously missing reverse orbit-fibre producer on the genuine original cylinder seam.
