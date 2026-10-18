# Next actual global consumer: the missing spatial seam control

This is a bounded semantic/specification review, not a new Lean theorem, an independent rerun of `OriginalLocalExtension`, or a proof of Lees/S2. Only this review directory was written. Source hashes and the primary pages actually inspected are in `INPUT_SCOPE.json`.

**Conclusion.** The actual puncture smoothing consumer does not require coordinate flags, a prescribed smooth atlas, or the full finite-closed-set version of Edwards–Kirby 5.1(2). However, the existing cube extension and its forthcoming joint Alexander isotopy do **not yet justify finite fragmentation**: a new correction can move an already corrected spatial region. A genuine support-avoidance or attaching-side-relative construction is still needed. The smallest source-faithful next geometric producer is the standard four-dimensional handle-side deformation of E–K Lemma 4.1, initially its `k=1,n=3` case. Parameter identity normalization alone does not discharge it. This identifies the first unproved gluing invariant in the published proof being followed, not a claim that every conceivable proof must state the full arbitrary-closed-set theorem.

## 1. What the current Lean consumer actually asks for

In `stable435/formal/Poincare4D/Freedman/Smoothing/OpenImmersion/OpenImmersionConsumer.lean:24–32`, with only the original topological manifold structure on `M`, the exact proposition is:

```lean
def ActualPunctureOpenImmersionInput (p : M) : Prop :=
  ConnectedSpace ({p}ᶜ : Set M) →
  NoncompactSpace ({p}ᶜ : Set M) →
  SecondCountableTopology ({p}ᶜ : Set M) →
  MetrizableSpace ({p}ᶜ : Set M) →
  ∀ f : C(({p}ᶜ : Set M), Euclidean4),
    Nonempty (Microbundle.GermEquiv (actualPunctureTangent p)
      (Microbundle.pullback
        (tangentMicrobundle (E := Euclidean4) (M := Euclidean4)) f)) →
    ∃ g : ({p}ᶜ : Set M) → Euclidean4, IsLocalHomeomorph g
```

The surrounding assumptions are `[TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]`. There is no `IsManifold∞` assumption on the puncture. `noncompact_smoothing_of_open_immersion`, lines 36–50, actually chooses the constant-zero `f`, constructs the formal representative/pullback germ, calls `realize`, and pulls back the Euclidean smooth atlas along the resulting local homeomorphism. `LocalHomeomorphSmoothing.exists_euclidean_smooth_structure` needs only the existing source topology and `IsLocalHomeomorph g`; it does not require global injection, properness, surjectivity, or compatibility with a pre-existing smooth atlas. Requiring `g=f` would be false for this constant seed.

`ActualMilnorConsumer.actualPunctureTangent_isTrivial` already supplies the same actual tangent germ, and `FormalImmersionPullback.nonempty_actual_puncture_formal_pullback` supplies it over every actual continuous `f`. Neither statement realizes that base map by an immersion.

The accepted `ActualLocalImmersion.exists_uniform_local_immersion` already constructs an actual open embedding near one fixed source point, uniformly for compact parameters, by evaluating the original formal representative on its actual fixed tangent fibre. It is the point-germ step of Aarhus pp.299–300. It is not compatible gluing of those pointwise realizations over the whole puncture.

## 2. Exact current extension, and which relative property it does not have

`OriginalLocalExtension.lean:259–272`, namespace `EdwardsKirbyPeriodization`, proves `exists_original_local_extension`. Its parameter is the actual compact-open subtype

```text
Emb4 = {h : C(alphaCube 4, AlphaFourSpace) // Injective h}
```

with `AlphaFourSpace = Fin 4 → ℝ` and the original sup-norm cubes. Compact source and Hausdorff target make these actual embeddings. Its output is an actual open neighbourhood `U` of the original inclusion and `G : U → (E4 ≃ₜ E4)`, with jointly continuous forward and inverse evaluation, `G(inclusion)=id`, both directions fixed outside the strict cube 3, and `G(h)=h` on the entire closed cube 1. All these are constructed from `h`, not supplied as certificates.

The planned same-family Alexander contraction is sufficient to turn this **single-cube** extension into a normalized isotopy. To form a source deformation `Ψ(h,t)=A(h,t)⁻¹ ∘ h` modulo the source cube boundary, one must additionally shrink the actual input neighbourhood so that `h(∂cube4)` avoids the support cube3 throughout the isotopy. This follows from compactness of that boundary and its positive margin at inclusion; it is not currently a clause of the displayed terminal. The local operator's continuity and normalization can likewise shrink an input neighbourhood so a compact-time deformation stays in a prescribed compact-open neighbourhood. These are ordinary actual neighbourhood constructions, not new output assumptions.

The following spatial law is **not** a proved clause:

```text
h=id on an open neighbourhood of D
    ⇒ G(h)=id on D, and the entire chosen isotopy is id on D.
```

`G(inclusion)=id` concerns one **parameter value**. It says nothing of that form about a different embedding that is identity only near `D`. Exact central agreement gives `G(h)=h` on cube1, but no locality on the annulus between cubes1 and3. Even endpoint agreement on a set does not automatically imply its Alexander path fixes that set: rescaling evaluates the endpoint map at other spatial points.

Consequently, if a later chart's support cube3 meets `C_old` outside its central cube1, its correction can disturb `C_old`. A finite cover and a locally finite cover supply no equality on this overlap. Choosing all centres away from `C_old` also needs a genuine finite support-avoidance construction: the uncorrected set accumulating on `C_old` is not automatically compact and positively separated from it. No counterexample to the actual operator is claimed; its advertised clauses simply do not prove the required invariant.

## 3. Primary E–K statement versus the relative ingredient in its proof

The saved Powell PDF is the primary source; printed pp.66–67,69–73 were visually inspected for this review. Source URL: [Edwards–Kirby, *Deformations of spaces of imbeddings*](https://www.maths.gla.ac.uk/~mpowell/Edwards%20Kirby.pdf). The searchable text alone was not used to reconstruct inverse formulas.

**Theorem 5.1(1), printed p.70:** for a metric topological manifold `M`, compact `C`, and a neighbourhood `U` of `C`, every compact-open neighbourhood `Q` of inclusion in `I(U;M)` contains a deformation of a smaller actual neighbourhood `P` of inclusion, starting at each original `h`, ending at inclusion on `C`, fixed outside one compact neighbourhood of `C` in `U`, and fixing the inclusion parameter throughout. There is **no extra spatial `D` input in this statement**. In the boundaryless specialization, paper “proper embedding” imposes no additional condition. Printed p.64 defines it by boundary preimages, not by `IsProperMap`.

**The proof, printed pp.71–73, keeps a stronger spatial invariant.** It first handles compact `C`, closed `D`, and neighbourhoods `U⊃C`, `V⊃D`; embeddings start fixed on `U∩V`, every stage stays fixed on `U∩D`, and the endpoint becomes fixed on `U∩(C∪D)`. Taking `D=V=∅` yields part (1). During chart induction `D_i` includes previously corrected compact pieces. A finite cell/handle pair is constructed relative to a neighbourhood of `D_i`; its handles meet the protected set only through their attaching sides. Lemma 4.1 then supplies precisely the fixed-side deformation needed to paste a handle correction with the old map. Printed p.73 displays this actual two-piece formula and the new fixed neighbourhood.

This is why it would be wrong either to add arbitrary `D` to the *statement* of the current S2 input, or to declare it irrelevant to the *proof* of finite globalization. An alternative direct fragmentation proof is allowed, but it must prove equivalent support-avoidance and preservation rather than assuming them.

The optional finite list `(V_i,D_i)` in 5.1(2), and the submanifold/coordinate-pair refinements of §7, are not cited by the Lees consumer below. Full coordinate flags are unnecessary for this boundaryless, no-relative-submanifold existence target. The minimal handle attaching-side condition should not be confused with that much stronger package.

## 4. What Lees actually consumes next

The local primary source is R. Lashof, *The immersion approach to triangulation*, Aarhus 1970 volume II, printed pp.282–355, [original scan](https://www.maths.gla.ac.uk/~mpowell/aarhus-algebraic%20topology-volume%20ii-ocr.djvu). This review read the relevant original text and actually rendered/viewed printed pp.310,318–321. The source is retained with hashes, not treated as an imported axiom.

* **pp.291–292:** topological immersion means local homeomorphism. A regular parameter family is a projection-preserving **local homeomorphism of total parameter products**; an isotopy is additionally an embedding. A joint continuous family of pointwise immersions must not silently be identified with this stronger regular-family assertion without proving the total-space property. Actual ambient homeomorphisms with jointly continuous inverses do supply it.
* **p.318:** the main E–K theorem quoted for Theorem C is exactly the no-extra-closed-set statement 5.1(1): arbitrary compact `C` in a neighbourhood `U` in a boundaryless manifold, compact-open neighbourhood control, compact support, inclusion normalization. No coordinate flags or part (2) appear.
* **pp.319–321:** first construct a continuous local section `S → Homeo(M)` near the inclusion of `U`, extending each embedding on a neighbourhood of compact `C`, with one compact support and inclusion normalization. The `k`-parameter extension is then built by actual normalization at a parameter slice, subdivision in time, and finite composition. There is a real argument ensuring the support and the already prescribed parameter slice survive; it is not arbitrary averaging or gluing of homeomorphisms.
* **Theorem C, p.312 and pp.318–319:** for a compact `C` in an open neighbourhood `U⊂M`, and a genuine `k`-isotopy `h : I^k×U → I^k×M` initially inclusion, construct a genuine ambient `k`-isotopy `G : I^k×M → I^k×M`, fixed outside a common compact set, with `G|I^k×C=h|I^k×C`. Replacing `C` by a compact neighbourhood gives equality on a neighbourhood of the original `C`. The paper also localizes support inside a specified open ambient set containing the moving compact trace (p.312). None of these statements inputs the desired ambient extension.
* **Theorem B, pp.296,312–317:** the restriction from regular-immersion families on `M` to **germs on an actual neighbourhood of** closed `X` is a Kan fibration. Here `M,Q` are equal-dimensional boundaryless topological manifolds, `M` is open, `X` is compact or a closed locally flat submanifold, and every component of `M\X` has noncompact closure. In concrete filling form: an actual regular family on a parameter front face over all `M`, and a compatible full-parameter regular family near `X`, extend over all parameter×`M`, retaining the front face and the latter family on a smaller neighbourhood of `X`. The latter is neighbourhood-germ data, not merely a map on `X`. In its handle reduction `X=∂D^k×D^(4−k)`, `k<4`; an actual collar of this handle source is used, not a smooth structure on the original puncture.
* **Factorization, p.310 and corollary p.311:** for an actual immersion `f:M→Q`, there is a positive pointwise tolerance `ε:M→ℝ_{>0}` such that every actual immersion `g` within that tolerance factors `g=f∘h_g`, with `h_g:M→M` a local homeomorphism, jointly continuous in `g,x` after selecting the near-identity local inverse branch. The p.311 refinement supplies a source tolerance making that branch unique and gives `h_f=id`. Over compact `K` and parameter near `t₀`, it yields a common neighbourhood `L⊃K` and an actual isotopy `h_t:L→M`, `h_{t₀}=inclusion`, with `f_t=f_{t₀}∘h_t`. It does **not** assume `f` globally injective or proper. Its local inverse domains and compact uniformity remain an actual geometric producer; no such theorem was located in the scoped current `OpenImmersion/*.lean` sources.

Thus parameter-relative normalization plus proved spatially controlled compact extension can supply Theorem C without full flags. They are not, by themselves, the entire open-immersion theorem. Theorem B still needs the above actual factorization and its good-position/low-index-handle argument (pp.310–317). The final general-source argument uses relative extension across coordinate-chart handle pairs, local finiteness of preserved germs, and the actual removal of top-handle discs by disjoint proper rays/tubes (pp.304–309). Merely pasting unrelated local immersions along a locally finite cover is not valid: they need not agree on overlaps or remain locally injective after an invented combination. For the actual puncture `X=∅` is allowed; no new global relative-submanifold requirement follows from this proof machinery.

## 5. One concrete next producer, rather than a new global certificate

Recommend the first nonzero-index standard handle case of **E–K Lemma 4.1**, printed pp.67–70. Fix, without any unknown manifold structure,

```text
M₁ = [-1,1] × ℝ³,
K₁ = [-1,1] × [-4,4]³,
A₁ = {-1,1} × [-4,4]³,
H₁ = [-1,1] × [-1,1]³.
Emb₁ = { e : C(K₁,M₁) |
          IsEmbedding e ∧ e⁻¹(∂M₁)=A₁ ∧ EqOn e inclusion A₁ }.
```

Use the native compact-open subtype topology. Produce an actual open neighbourhood `P⊂Emb₁` of inclusion and

```text
Ψ : C(P × unitInterval, Emb₁)
∀e, Ψ(e,0)=e;
∀e, EqOn Ψ(e,1) inclusion H₁;
∀e,t, EqOn Ψ(e,t) e (∂K₁);
∀t, Ψ(inclusion,t)=inclusion.
```

Here `∂K₁ = A₁ ∪ ([-1,1] × {z∈[-4,4]³ | maxᵢ |zᵢ|=4})` is the boundary in the full four-dimensional coordinate space, not the relative frontier in `M₁`. The boundary compatibility in `Emb₁` is the paper's “proper”, not compact-preimage properness. The maps need not preserve the first coordinate away from the fixed sides; adding fibrewise preservation would exclude the actual handle application. The output space itself keeps the attaching side fixed at all times. No deformation, desired extension, final immersion, smooth model, or target certificate is an input. This signature is a proposed theorem, not an already declared Lean constant.

It has explicit nontrivial input geometry. For `τ(s)=max(0,1−|s|)`, the ambient shear

```text
(b,z₁,z₂,z₃) ↦ (b,z₁+c·τ(b)·τ(z₂)·τ(z₃),z₂,z₃)
```

has the explicit inverse obtained by subtracting the same term, fixes both attaching sides, and preserves exactly the target boundary. Its restriction lies in `Emb₁`, moves the centre for `c≠0`, and tends jointly to inclusion as `c→0`. Thus an actual neighbourhood theorem here has nontrivial instances; it is not a width-zero or identity-only test.

The existing `k=0` cube operator and joint Alexander contraction are genuine prerequisites. They are **not** this result by reinterpreting a spatial handle coordinate as an external parameter: a general input `e` mixes those coordinates. The paper first uses the explicit collar-straightening of Proposition 3.2 (pp.66–67), then constructs a bounded extension fixing the entire attaching-side cylinder before compactification/Alexander. One must actually implement a relative version or a different valid support-avoidance construction; feeding the existing unrestricted `G` into the same formula supplies no such proof.

This single standard seam producer directly targets the first positive-index step used in compact handle fragmentation and Lees' handle argument. The analogous indices 2 and3, the actual finite cell-pair construction, parameter subdivision, the immersion factorization, and open-source ray/tube argument would still be separate obligations. There is no claim that proving this one case closes Theorem C, B, Lees, S2, or Edwards–Kirby 5.1.

## Verification scope

No Lean source, old evidence, or canonical file was changed. No new proof was compiled, so this report has no new kernel/PASS claim. Complete displayed Lean signatures and relevant proof bodies were read; source-page renders were checked against their printed page labels. `INPUT_SCOPE.json` records the exact bytes of the decisive inputs and the local page images. This is a decision aid identifying a real missing consumer, not a replacement for proving it.
