# Bounded Newman/relative-column reuse audit for DS001

READ-ONLY API/definition review, not a new kernel or all-owned gate. No source,
cache, Git, registry, or other worker was modified. Exact full-file hashes and
paths are in SOURCE_SNAPSHOT.json. Paths below are relative to its source_root.
No complete finite relative ray-tube extension is asserted.

## Verdict

The codimension objection does NOT apply to p=1,n=4: 1+3≤4 is true.
`Topology/Engulfing/NewmanTheorem.lean:31` actually proves
`relative_newman_at (M : Type*) [MetricSpace M] (n p q : ℕ) :
 relativeNewmanAt M n p q` for all q. It is not merely an unfilled Newman
certificate. Its induction genuinely constructs the local attachment via
geometric preparations and lower-complexity steps. This lookup does not
rebuild or independently accept that old proof closure.

However, dimension alone supplies none of the actual geometric inputs. In
`Newman/Induction/NewmanProblem.lean:82`, source is a FINITE simplicial complex
with face-card≤p+2, fixed/target are subcomplexes, target face-card≤p+1, map is
continuous, fixed map injective, obstacle X is CLOSED and X⊂open U, plus
adapted PL charts, connectivity, and an engulfing decomposition.
At p=1 these are source dim≤2 and target dim≤1; a whole 4D incoming product
collar cannot simply be encoded as its fixed subcomplex or as a 1D obstacle.

`Newman/Data/NewmanLocalData.lean:94` specifies adapted charts honestly: each
is a buffered TOP OpenPartialHomeomorph into E^n, with fixed map affine on
EVERY fixed source simplex in its core and injective there; the chart image
of X in the core lies in an actual finite simplicial obstacle of dimension≤p.
`NewmanGlobalData.lean:14` asks for such a chart at EVERY ambient point, not
only at one convenient vertex. Ordinary TOP charts do not automatically
linearize a previously drawn arbitrary tame arc or make transitions PL.
`hasAdaptedPiecewiseLinearCharts_of_chart` at :193 is a real supplier when a
SINGLE chart already gives literal source coordinates and the closed obstacle
lies in that chart and in a supplied finite low-dimensional complex. The
open-embedding version at :111 honestly has EMPTY obstacle.

`NewmanProblem.lean:12` defines p=1 connectivity as nonempty U, all maps
S^0→ambient and S^1→ambient nullhomotopic, and all maps S^0→U nullhomotopic.
Thus ambient path/simply-connectedness and U path-connectedness are real
extra inputs, not consequences of arbitrary connected noncompact M.

`Newman/Induction/NewmanInduction.lean:59` concludes only a nearby map g,
SAME on fixed subcomplex, and ambient homeomorphism h with compact moved
closure and X∪g(target)⊂h''U. It neither says h fixes X nor fixes an ambient
collar, nor that g is an embedding, nor that g equals the ORIGINAL whole ray.
No product chart/zero-section/ray parametrization is an output. Because the
future construction may choose NEW rays, g may be useful later, but its
injectivity/local flatness/properness/escape and controlled support still
require real proofs. This is a proposal, not completed DS001 production.

## Closest actual protected-chart producer

At `Topology/Engulfing/ProtectedPolyhedron.lean:94`, under MetricSpace M and
ChartedSpace E^n M, the EXACT source signature is:

```lean
theorem exists_protected_chart_polyhedron_engulfing
    {C U : Set M} (hC : IsClosed C) (hU : IsOpen U) (hCU : C ⊆ U)
    (hcodim : p + 3 ≤ n)
    (hconn : NewmanConnectivity (Cᶜ : Set M) (Subtype.val ⁻¹' U) p)
    (hnewman : relativeNewmanAt (Cᶜ : Set M) n p (p + 1))
    (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))) (hK : K.faces.Finite)
    (hdim : ∀ s ∈ K.faces, s.card ≤ p + 1)
    {j : EuclideanSpace ℝ (Fin n) → M} (hj : IsOpenEmbedding j) :
    ∃ H : M ≃ₜ M, (∀ x ∈ C, H x = x) ∧ j '' K.space ⊆ H '' U ∧
      IsCompact (closure {x | H x ≠ x})
```

Here hnewman is available from the proved `relative_newman_at` above.
Importantly this fixes an arbitrary CLOSED ambient C pointwise, so C may
include an entire compact buffered incoming collar; the dimension restriction
is on the NEW literal finite chart complex K, not on C. It returns the exact
original j''K.space, without perturbing that target. If oldchart:E4→M is an
open embedding and C⊂range oldchart, then H∘oldchart is an actual extended
open chart with (H∘oldchart)x=oldchart x whenever oldchart x∈C. This implication
is elementary from the output, but no new named Lean corollary is compiled here.

Missing consumer inputs: an actual finite1-spine in a SINGLE topological chart
j, the physical old closed collar C⊂U, and the stated complement connectivity
of (M\C,U\C). The result only provides COMPACT support, not support inside
an arbitrarily prescribed shell/corridor, and only chart-image CONTAINMENT of
the spine, not that it is the chart's zero-section with the original parameter.
For an infinite construction one must additionally supply stage compatibility,
locally finite supported modifications, shell escape and both inverse controls.
None follows from p=1,n=4 alone.

`Topology/Engulfing/CellEngulfing.lean:12,95` can really supply complement
connectivity/enlarged open-cell containment in a SPECIAL ambient homotopy
n-sphere, given eM:M≃hS^n and an old whole Euclidean open chart containing
the compact protected B. It produces an enclosing C in that chart and then
an open embedding v retaining B and containing j''K. The homotopy-sphere
premise is not available for an arbitrary connected noncompact M; it must
not silently be added to the DS001 ray contract. This is only conditional
reuse in an actual application where that premise is already proved.

## More local: real relative-column and chart-extension primitives

`Topology/Engulfing/Prism/PrismColumns.lean:25` is a genuine homeomorphism
producer in ALREADY GIVEN physical product coordinates:

```lean
theorem exists_prism_engulfing_relative_columns {Y Z : Type*}
    [MetricSpace Y] [MetricSpace Z] (o : Y) {F : Set Z} (hF : IsClosed F)
    {f g : F → ℝ} (hf : Continuous f) (hg : Continuous g) (hfg : ∀ z, f z ≤ g z)
    (hboundary : ∀ z : F, z.1 ∈ frontier F → f z = g z)
    {J : Set F} (hJ : IsClosed J) {U W A : Set ((Y × Z) × ℝ)}
    (hU : IsOpen U) (hW : IsOpen W) (hA : IsClosed A) (hAU : A ⊆ U)
    (hgraph : ∀ z : F, ((o, z.1), f z) ∈ U)
    (hcolumns : ∀ z ∈ J, ∀ t ∈ Icc (f z) (g z), ((o, z.1), t) ∈ U)
    (hmoving : ∀ z ∉ J, ∀ t ∈ Ioc (f z) (g z), ((o, z.1), t) ∈ W)
    (havoid : ∀ z ∉ J, ∀ t ∈ Ioc (f z) (g z), ((o, z.1), t) ∉ A) :
    ∃ H : ((Y × Z) × ℝ) ≃ₜ ((Y × Z) × ℝ),
      (∀ p, (H p).1 = p.1) ∧ (∀ p ∉ W, H p = p) ∧
      (∀ p ∈ A, H p = p) ∧ (∀ p, p.1.2 ∉ interior F → H p = p) ∧
      A ⊆ H '' U ∧
      ∀ (z : F) t, t ∈ Icc (f z) (g z) → ((o, z.1), t) ∈ H '' U
```

It retains the entire closed A pointwise and all coordinates transverse to
the last factor, with identity outside chosen W and beyond interior F.
The closed-J full-column condition, base graph in U, original physical moving
column containment in W, and whole moving column avoidance of A are real
geometric inputs. The theorem does not construct the product coordinates or
make an arbitrary TOP transition linear. It may be directly useful AFTER the
current explicit corner supplies physical product coordinates and these
containment/avoidance conditions are proved.

`Topology/Engulfing/Simplex/SimplexEngulfingChart.lean:12` then globalizes a
bounded-support Euclidean homeomorphism through an actual open chart:

```lean
theorem exists_chart_extension_fixed_outside {j : E → M} (hj : IsOpenEmbedding j)
    (e : E ≃ₜ E) {W : Set E} (hW : Bornology.IsBounded W)
    (hfix : ∀ x ∉ W, e x = x) :
    ∃ H : M ≃ₜ M, (∀ x, H (j x) = j (e x)) ∧
      (∀ x ∉ j '' W, H x = x) ∧ IsCompact (closure {x | H x ≠ x})
```

This is real TOP ambient gluing without a smooth-atlas assumption, but it
assumes the local e and its full outside-W identity. It does not manufacture
the desired local extension or support control. The explicit simplex version
in that same file at :98 is:

```lean
theorem exists_simplex_engulfing_in_chart_of_roof (s : SimplexSplit ι) (v : ι → E)
    (hv : AffineIndependent ℝ v) {j : E → M} (hj : IsOpenEmbedding j)
    {U A : Set M} {W : Set E}
    (hU : IsOpen U) (hW : IsOpen W) (hA : IsClosed A) (hAU : A ⊆ U)
    (hWbounded : Bornology.IsBounded W) (hroof : j '' s.lowerRoof v ⊆ U)
    (hmoving : convexHull ℝ (range v) \ s.lowerRoof v ⊆ W)
    (hattach : j ⁻¹' A ∩ convexHull ℝ (range v) ⊆ s.lowerRoof v) :
    ∃ H : M ≃ₜ M, (∀ x ∉ j '' W, H x = x) ∧ (∀ x ∈ A, H x = x) ∧
      A ∪ j '' convexHull ℝ (range v) ⊆ H '' U ∧ IsCompact (closure {x | H x ≠ x})
```

So if the actual corner/spine gives affine-independent simplex vertices, the
whole lower roof already in U, a bounded open W covering EVERY moving point,
and its intersection with a closed physical protected A only on the roof,
this supplies actual compactly supported ambient H fixing A and outside j''W.
It engulfs the simplex. It still does not identify a chosen ray with a tube
zero-section, and its roof/avoidance conditions are not automatic tube data.

## Other apparent machinery checked

* `Topology/PiecewiseLinear/RegularNeighborhood.lean:15–107` is generic in E,
  but produces a simplicial closed-star/derived neighborhood relative to an
  ALREADY supplied complex. It proves neighborhood/containment, not a
  relative product-tube homeomorphism for an arbitrary TOP ray.
* `RelativeSimplexRefinement.lean:132` really shrinks such a neighborhood into
  a chosen open U after supplying finite K,A and subcomplex inclusion. It
  still supplies no TOP triangulation or normal product identification.
* `LocallyFinitePieceTowerExistence.lean:26–31` has the explicit extra
  `[HasGroupoid X (plGroupoid (m+1))]` premise. Its generic dimension does not
  make an arbitrary topological4-manifold PL. Nearby Section34 graph regular
  neighborhood results inspected are explicitly dimension3.
* `Topology/Manifold/RegularNeighborhood.lean:97` and ProductRetraction are
  smooth IsManifold∞ results. ManifoldIsotopyExtension:45 requires genuine
  smooth PartialDiffeomorphs plus actual tube containment and orientation
  comparison. They cannot be substituted for missing arbitrary TOP data.
* A bounded name/source search for proper rays/local-flat arcs in this
  topology tree found no ready generic producer discharging the present
  finite incoming-collar tube extension. This is a bounded lookup result,
  not a theorem that no relevant API exists anywhere.

Recommended reuse is the relative-column / bounded chart-extension primitives,
or the protected finite-spine chart containment when its complement hypotheses
are actually supplied. Do NOT open a speculative new global p1 engulfing
branch or count this note as a completed full-tube/ray/recognition result.
