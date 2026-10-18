# Actual formal germ carrier: one proposed faithful representation

Read-only interface diagnosis, 2026-10-19. No compiled module was audited or rebuilt. This note supplies a representation/relation shape and the exact adapters still needed; it does **not** prove a formal Kan fibration, horizontal homotopy equivalence, B or S2.

In the inspected canonical APIs, no usable quotient of arbitrary formal representatives is defined. `PunctureSmoothing.Microbundle.BundleMapRepresentative` is explicitly a *chosen representative*, not a quotient (`stable435/formal/Poincare4D/Freedman/Smoothing/Microbundle/BundleMapRepresentatives.lean:20–31`). Its input base map f is a type index; its fields include an open source containing the entire section, total `toFun` continuous only on that source, section/projection laws and fibrewise injectivity. `Microbundle.GermEquiv` is an actual isomorphism of microbundle germs over the identity, not equality of arbitrary formal maps with varying base maps. Neither can simply be renamed `FormalGerm`.

Let τM and τQ mean the EXISTING `tangentMicrobundle` of the original charted M,Q. Its total space is literally M×M or Q×Q (`TangentMicrobundle.lean:109`). Use the following single representation shape, keeping the ambient physical fibre M unchanged when the spatial domain shrinks:

```lean
-- Schematic new definition, under the existing tangent-microbundle hypotheses.
structure FormalRepresentative (P M Q : Type*) ... (X : Set M) where
  domain : TopologicalSpace.Opens M
  contains : X ⊆ domain
  base : C(P × domain, Q)
  map : BundleMapRepresentative
    (pullback τM (HornSpatial.neighbourhoodProjection P (domain : Set M)))
    τQ base
```

This is actual data, not a certificate for an extension/realization. It also matches `HornRepresentativeExtension`'s existing spatial input, rather than presupposing a regular family or an ambient extension of `base` outside `domain`.

For W≤U write `T(P,W) = PullbackTotal τM (neighbourhoodProjection P W)`. The actual continuous inclusion `J_WU : T(P,W) → T(P,U)` only replaces the base-point subtype, retaining P and the entire original tangent pair. In coordinates, `((p,x:W),(m,y):M×M)` is sent to `((p,⟨x.val,hWU x.property⟩),(m,y))`. The existing pullback equality x.val=m is unchanged. It commutes with the actual section.

Define equivalence of representatives F over U and G over V by exactly:

```text
∃ W:Opens M, X⊆W, hWU:W≤U, hWV:W≤V,
∃ S:Set(T(P,W)), IsOpen S ∧
  (∀ b:P×W, section_W b ∈ S) ∧
  ∀ z∈S,
    J_WU z∈F.map.source ∧ J_WV z∈G.map.source ∧
    F.map.toFun(J_WU z)=G.map.toFun(J_WV z).
```

There is ONE W for the WHOLE parameter P and ONE open S containing the WHOLE section over P×W. This is stronger than separate parameterwise germs and weaker than requiring the total maps/sources globally equal. Values outside the actual sources are deliberately irrelevant. Reflexivity uses the original source; symmetry swaps inclusions; transitivity pulls the two witnesses back to W₁∩W₂ and intersects their open S witnesses. The true formal germ is the quotient by this Setoid. Spatial restriction X⊆K can retain the same U/base/map and weaken only `contains`, exactly as on the regular side.

No base-map cast is needed in this relation: both values lie in the fixed Q×Q even when F.base and G.base have different domains. At every section point the equality, the two `map_section` laws and τQ.projection_section derive the literal equality of the two base maps on P×W. The canonical proof already uses precisely this argument inside `HornRepresentativeExtension.lean:284–291`. Requiring f=g globally would be unjustified and would destroy the intended spatial quotient.

Existing API and the remaining small adapters:

| Purpose | Actual API / exact difference |
|---|---|
| Actual pullback topology | `MicrobundlePullback.lean:20,154`: `PullbackTotal`, `pullback`; these are the original induced subtype topology, not a transported replacement topology. |
| Shrink a formal source | `BundleMapRepresentative.restrict` (`BundleMapRepresentatives.lean:48`) shrinks the open set in the SAME total source, while retaining the same base domain/map. It does not by itself change the spatial domain U. |
| Same-spatial forgetful source maps | `HornSpatial.neighbourhoodProjection`22, `spatialPoint`32 and `overlapToSpatial`52 in `HornRepresentativeExtension.lean` already retain the actual ambient fibre. The general `rebasePoint/rebaseRepresentative` at110/116 implement the needed pullback along commuting base maps, but are PRIVATE and should not be claimed as a public imported API. A small public helper of that actual type is still needed. |
| Public route without a private call | `BundleMapRepresentative.pullback` in `PullbackBundleMaps.lean:34` changes both source and target to pullbacks. Compose with `pullbackProjectionRepresentative` (`FormalImmersionReverse.lean:21`) to return to τQ; align nested source pullbacks with `pullbackCompositionHomeomorph/GermEquiv` (`MicrobundlePullback.lean:223/241`). This is honest but more type-heavy than the public commuting-base helper. |
| Parameter pullback | `LashofDifferentialNaturality.parameterPoint/reparamFormal` (`actual_differential_naturality/ActualDifferentialNaturality.lean:24/34`) proves the correct pattern: source is a genuine inverse image, map is composition, no injectivity of P′→P needed. Its PRESENT signature uses τM over P×M. For the proposed ambient τM over P×U carrier, adapt that signature through the commuting-base helper; do not silently instantiate M=U and claim τU=τM restricted over U. Relation compatibility is the inverse image of S, preserving its whole section. Identity/composition follow at germ level even if selected representative sources are not definitionally equal. |
| Actual derivative formula | `LashofActualDifferential.differential` (`relative_formal_front/ActualRegularDifferential.lean:103`) and `differential_apply:122` give `(g(a,x),g(a,y))` with a genuinely produced fibre-injective source. No global slice injectivity is required. It needs T2/paracompactness of the source parameter product; these must be discharged, e.g. for finite coordinate-simplex parameters and metric U. |
| Genuine derivative domain mismatch | Applying that theorem to `g:RegularFamily P U Q` returns a representative of τU, whose physical tangent pair is U×U. The proposed carrier uses τM restricted over U, whose second physical point can lie anywhere in M. Need a real open-subtype adapter: use the open subset y∈U, map its two original points into U×U, pull back the selected derivative source, retain the exact pair formula there and use the target section as total-function default outside the actual source. Contains-section, continuityOn and fibre injectivity follow from the original derivative and the open-subtype inclusion. This is a type/domain adapter, not an immersion or global-extension assumption. |
| Descend d on the regular quotient | From `AgreeNear X g.eval h.eval`, choose the given common W. Intersect the pulled-back two derivative sources with y∈W; x∈W already holds. The differential pair formula gives equality because BOTH x and y lie in W, uniformly in P. Existing `differential_eq_on_paired_open:131` and `exists_common_differential_agreement:143` prove exactly this reasoning for a common source; varying U/V adds only the explicit inclusions above. Thus no equality of independently chosen classical source sets is needed. |
| Natural d on parameter faces/degeneracies | `differential_reparam_apply:65` is literal at every physical tangent point; `exists_common_parameter_differential_source:74` intersects the two real open sources containing the whole section. After the open-subtype adapter this proves equality in the proposed quotient, and hence a simplicial natural transformation. It does not require a parameter map to be injective. |

The canonical formal horn theorem `HornSpatial.exists_horn_representative_extension` (`HornRepresentativeExtension.lean:441`) uses `[NormalSpace M]`, closed C⊂open U, a whole-horn representative and a simplex representative over U, with an actual open overlap set containing the whole section and literal value equality. It constructs the extension and its common smaller spatial neighborhood; it does not take a desired extension. It is compatible with the representation shape above. Extracting such whole-horn representatives from compatible formal face classes and proving the resulting quotient restriction is a Mathlib `Fibration` remain separate work. This note claims neither is already packaged.

A necessary distinction: the selected carrier is **formal maps on neighborhoods of X modulo uniform spatial agreement**. It must not be identified with the different fixed-base restriction `R(τM|X,τQ)`. `ActualPointGermInverse.exists_fixed_point_derivative_inverse` compares the fixed-p fibre on a common neighborhood; that is not equality of the moving-base formal germs just defined. `FormalDiskContraction` provides real source/value-controlled formal homotopy data, but does not by itself supply a whole-complex inverse or commute with every face. Likewise `GermEquiv.fromPullbackRepresentative` / `nonempty_bundleMap_iff_pullbackGermEquiv` convert actual inputs, not quotient equivalences or homotopy equivalences of simplicial carriers.

Lashof printed293–295 makes these distinctions: differential is a simplicial map, maps on a neighborhood of M′ are quotiented by smaller spatial agreement, and restriction to the actual restricted tangent microbundle is treated by a separate homotopy-equivalence lemma. Printed295–296 concerns Kan restriction fibrations; printed298–300 compares disk and point; printed305–306 consumes all these inputs. Therefore the immediate safe construction is the true quotient, its parameter/spatial maps and descended differential. No full B/S2, formal fibration or horizontal h.e. is hidden in the representation fields or relation above.

Only this Markdown file was written; no source implementation, audit, compile, Git/state change or other worker file modification occurred.
