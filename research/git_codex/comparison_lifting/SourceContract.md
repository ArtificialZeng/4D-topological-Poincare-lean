# Lashof p306 comparison lifting: source-checked contract

Implementation update, 2026-10-19: `GeneralComparison.lean` now proves the §2
conclusion for arbitrary original parameter simplicial sets, using internal hom
and the exact point comparison. Its actual official Lean 4.35 build is
`build-general/run-06.json` (exit 0; terminal transitive axioms only the standard
three). The source-check and proposed mapping-path route below are retained as
historical provenance; the implemented proof uses the groupoid route followed by
internal hom instead. The concrete regular/formal germ application in §5 remains
unproved by this abstract theorem.

2026-10-19. Read-only primary-source check; no Lean build or new mathematical axiom. Only this Markdown file is written. The lemma below remains a proof target, not an accepted implementation.

## 1. Primary page, context, and the actual printing error

I rendered the original local PDF directly in memory, not its OCR:

`research/parallel_codex/open_smoothing_source/sources/lashof_aarhus1970_pp282_355.pdf`

SHA256 `fd98b17803f5e09149896cff345784e0946cdc2efb4034f64964a71f3d21bf08`.

- PDF page 25 (one-based) is printed p306, internal header **21.24**. The comparison lemma is unnumbered.
- PDF pages 13,14,15 are printed pp294,295,296. These were also visually inspected. On p294 the paper explicitly uses face **and degeneracy** operators and calls the objects semi-simplicial complexes; in current terminology this supports working with simplicial sets. It is not a license to replace them by arbitrary topological mapping spaces.
- Printed p295 Theorem A is a **Kan fibration** of formal restriction complexes. Printed p296 Theorem B is a **Kan fibration** of regular-family restriction complexes. B has actual restrictions on the closed spatial subset and noncompact closures of complementary components. These hypotheses must be discharged for the relevant local handle pair; an arbitrary old open domain is not automatically such a pair.

The p306 diagram and the input line are legible. The last output sentences themselves contain inconsistent letters: after producing f₁ the scan prints d₁g₁ and then p g₂=g₁. Thus this is not solely an OCR arrow error. The typed correction is determined by the diagram and the already specified input f₂; do not reproduce the stray g labels.

## 2. Correctly typed data

Distinguish the two restriction maps:

```text
             d₁
       A₁ ----------> B₁
       |               |
    pA |               | pB
       v               v
       A₂ ----------> B₂
             d₂
```

Assumptions: the four objects are Kan complexes; pA and pB are Kan fibrations; d₁ and d₂ are homotopy equivalences in that setting; and `d₂ ∘ pA = pB ∘ d₁` as maps. A proof using weak equivalences between Kan complexes would suffice, but that is a precise foundational lemma to prove/use, not a replacement assumption that the desired lifting exists.

For a fixed parameter complex K (the source writes S^p), write Iₛ=Δ[1], endpoint inclusions e₀,e₁:K→K×Iₛ. Input:

```text
f₂ : K → A₂
φ₁ : K → B₁
h₂ : K × Iₛ → B₂
h₂ ∘ e₀ = d₂ ∘ f₂
h₂ ∘ e₁ = pB ∘ φ₁
```

Output:

```text
f₁ : K → A₁
h₁ : K × Iₛ → B₁
pA ∘ f₁ = f₂
h₁ ∘ e₀ = d₁ ∘ f₁
h₁ ∘ e₁ = φ₁
pB ∘ h₁ = h₂
```

Every composite is now well typed. In category notation the square is `pA ≫ d₂ = d₁ ≫ pB`; the final equation is `h₁ ≫ pB = h₂`.

**The last equation is exact on the chosen homotopy in this complex, not merely equality of its relative homotopy class.** Endpoints alone, or an unspecified homotopy between pB h₁ and h₂, are weaker. Conversely this exact equation is not an equality of arbitrarily preselected raw spatial representatives on their entire original domains: see §3.

The smallest useful first implementation takes K=Δ[0], corresponding to a fixed Unit parameter and one old spatial stage. Unit is not the two-point topological sphere S⁰; it is the point/π₀ version needed for the absolute-existence application. This first case still needs an edge h₂ and an exactly projecting edge h₁. It does not follow from the mere existence of some local immersion.

## 3. What “exact” means for Lashof germs

The regular/formal complexes in pp292–296 identify representatives after restriction to a smaller **one open spatial neighborhood**. The simplex parameter is retained. Therefore `pB ∘ h₁ = h₂` means equality of these parameterized germ simplices, including the whole time parameter. It is not just equality in π₁, in the fundamental groupoid, or up to a homotopy of homotopies.

To consume it as a raw RegularFamily/BundleMapRepresentative statement, extract an actual common open spatial neighborhood on which the chosen restricted representatives agree at every time and every original spatial/tangent point. Shrinking a representative source is permitted by that germ definition. Replacing the original physical point, changing the base germ, changing time without tracking it, or asserting equality on all of the old unshrunk N is not justified by the abstract lemma.

If a homotopy is represented by a triangulated prism, all sides must use the same physical parameter maps. A subdivision is an explicitly compatible re-expression of the supplied homotopy, not permission to replace it silently by any homotopic path. A topology on these germ complexes, a geometric-realization fibration theorem, or an identification with Hurewicz fibrations is **not supplied** by Theorems A/B. Do not invoke a topological HLP API without proving that additional bridge.

## 4. Minimal proof route preserving the selected h₂

A concrete mapping-path construction exposes the exact missing proof and avoids a new black box. In simplicial sets define levelwise:

```text
E = {(a₁,b₁,γ) | γ:Δ[1]→B₁,
                    γ(0)=d₁(a₁), γ(1)=b₁}
Z = {(a₂,b₁,η) | η:Δ[1]→B₂,
                    η(0)=d₂(a₂), η(1)=pB(b₁)}
q:E→Z,  q(a₁,b₁,γ)=(pA(a₁),b₁,pB∘γ).
```

These are exponential/pullback simplicial objects, not just sets of vertices. The equation defining q is well typed because the square commutes.

1. **Prove q is a Kan fibration from pA and pB.** Given a horn in E and its target simplex in Z, first fill the A₁ coordinate using pA. Then fill γ using pB while keeping both path endpoints and the already specified horn×interval fixed. The required domain inclusion is the pushout-product of the parameter horn inclusion with the interval-boundary inclusion. Its anodyne/prism filling property must actually be proved or invoked from an established simplicial theorem.
2. **Prove q is a weak equivalence.** E→A₁ is the free-endpoint path contraction. Z→B₁ is a homotopy-pullback equivalence because d₂ is a homotopy equivalence. The map E→B₁ is homotopic to d₁ after E→A₁, so is also a weak equivalence. Apply two-out-of-three to q. These are homotopy facts to implement, not hypotheses about a desired regular extension.
3. **Use the lifting property of an acyclic Kan fibration.** The input triple (f₂,φ₁,h₂) is a map K→Z. Lift it to K→E, and read off f₁,h₁. Since q of this lift is the original triple, `pB h₁=h₂` holds exactly, with its selected parameterization.
4. For the Unit/vertex case one only needs surjectivity of q on vertices. π₀-surjectivity plus the genuine Kan path-lifting property provides this; it must still correct to the actual specified vertex of Z, not merely its component. General finite K can follow later from the relative acyclic-fibration lifting theorem. No S2/global RegularFamily hypothesis is needed for this abstract proof.

An alternative fundamental-groupoid proof may first obtain only `[pB h₁]=[h₂]` relative endpoints. That is an intermediate result, **not** the required conclusion. It needs an actual 2-parameter relative prism/horn lift to adjust h₁ to project to the selected h₂, fixing the required endpoints. In a raw germ formulation the resulting 2-parameter representative must have one common actual source. The mapping-path q formulation packages precisely this adjustment without assuming it away.

This route is a mathematical implementation plan; no claim is made here that its needed anodyne/exponential/weak-equivalence APIs are already present and connected in the project.

## 5. Concrete role in the next spatial stage

For a genuine local handle pair, A₁ is the complex of actual regular germs over the larger region, A₂ its restriction to the old/attaching region. B₁,B₂ are the corresponding formal microbundle-map germ complexes. The d maps are actual differentials; p maps are restrictions. Then:

- f₂ is the **already produced** old actual stage.
- φ₁ is the prescribed original formal datum on the new region.
- h₂ is the **already produced** comparison over the old region.
- f₁ is the new actual stage, extending the old germ.
- h₁ continues its formal comparison and restricts to the same h₂, which is necessary for the next spatial step.

This requires the local derivative equivalences and the genuine Kan restriction producers for those pairs. Point-fibre d/s identities, local CX109 realizations, or pure differential naturality do not alone prove those whole-pair equivalences. The existing `HornRepresentativeExtension` is a concrete formal horn representative producer, not a supplied abstract h.e. of the complete complexes. Thus the comparison lemma is a meaningful small missing tool, while its application does not magically discharge A/B or local formal/actual comparison hypotheses.

## 6. Phillips source boundary (not silently claimed verified)

Lashof p305 refers to Phillips [6], Appendix. Its reference list on printed p322 identifies A. Phillips, *Submersions of open manifolds*, Topology 6 (1967),171–206. The author's [publication list](https://www.math.stonybrook.edu/~tony/vita/vitalonga.html) confirms this bibliography. The [publisher DOI](https://doi.org/10.1016/0040-9383(67)90034-1) and [publisher PDF endpoint](https://www.sciencedirect.com/science/article/pii/0040938367900341/pdf) were located, but this run could not retrieve the original Phillips Appendix (direct PDF request returned HTTP403). I have therefore **not** independently certified a Phillips lemma number, its precise formulation, or a proof transcribed from that Appendix.

In particular “Lemma21.2” is not the identifier of this Lashof comparison lemma: it is unnumbered at p306/header21.24. Header21.2 in the supplied PDF is printed p284, containing tangent-microbundle examples. A Phillips-specific Lemma21.2 needs its own original-page evidence before citing it; this note does not assert that such a label does or does not exist there.

The typed equations, exact-versus-homotopy distinction, and Kan context above are grounded in the visually checked Lashof primary pages. The mapping-path proof is separately identified as a proposed derivation, not an unread Phillips quotation or a Lean proof.
