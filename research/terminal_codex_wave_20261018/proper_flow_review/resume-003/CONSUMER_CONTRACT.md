# Lashof handle consumer contract

Status: source-to-Lean specification, with two explicitly unproved deep inputs. This is the first nontrivial attaching handle, **p = 1, n = 4**, in every finite parameter dimension. It is not Theorem B, Theorem C, the open immersion theorem, or the smoothing theorem proved. Root selects the route and owns review and promotion.

This contract was recorded before implementing the Lean operations. The final validation and exact compiled signatures appear below.

## Primary source and interpretation

Primary file: `research/parallel_codex/open_smoothing_source/sources/lashof_aarhus1970_pp282_355.pdf`, R. Lashof, *The immersion approach to triangulation and smoothing*, Aarhus 1970, volume II, printed pp.282–355. PDF page number = printed page minus 281. Anchors below refer to the accompanying `.txt`'s actual numbered lines; the scan controls where OCR loses formulas. I viewed printed pp.291–292, 296–297, 311–321, including the formulas on pp.312–317. New renders of pp.291, 292, 296, 297 and 311–317 are under `evidence/pages`; pp.318–321 were viewed from the existing `edwards_kirby_periodization/next-global-consumer-review` renders. The volume DJVU/text are the larger-source provenance, not a second mathematical authority.

| Anchor | Exact content needed |
|---|---|
| p.291, PDF 10; txt 271–291; p.292, PDF 11; txt 294–321 | Immersion means local homeomorphism. Regularity is local homeomorphism of the **total** projection-preserving map `P × M → P × Q`. An isotopy is additionally injective. Neighborhood germs agree on one smaller open spatial neighborhood, for every parameter. |
| pp.295–296, PDF 14–15; txt 394–442 | Equal-dimensional boundaryless manifolds; M open. Closed X is compact or locally flat, and each component of M minus X has noncompact closure. Theorem B is the restriction **Kan fibration**, not merely existence of an immersion. |
| pp.297–301, PDF 16–20; txt 445–485, 571–607 | Lees' differential comparison uses Theorems A and B in the handle/fibre induction. The disc step precedes attached handles. |
| p.311, PDF 30; txt 914–944 | Near a compact source, a genuine regular family factors through a genuine local isotopy, normalized at the reference parameter. The compact-neighborhood factorization is already present canonically. |
| p.312, PDF 31; txt 948–973 | Theorem C extends a genuine k-isotopy to an ambient total homeomorphism, common compact support, and **neighborhood** agreement after precomposition by the initial embedding. Its support can be localized in an open set containing the moving compact trace. The handle boundary here is the **attaching part** `(∂D^p) × D^(n-p)`, with p < n. |
| p.313, PDF 32; txt 976–1009 | The actual open source is `Mtilde = 2 int D^p × 2 int D^(n-p)`. `Xtilde = (2 int D^p minus D^p) × 2 int D^(n-p)`. A collar may be `U = (2 int D^p minus (1/2)D^p) × 2 int D^(n-p)`. Input is a regular family on the parameter horn over Mtilde and a compatible full-parameter regular family on U. Output is defined on an open neighborhood of the **closed handle**, agreeing near the attaching part. |
| pp.313–314, PDF 32–33; txt 1003–1040 | The paper replaces the simplex/horn pair by a cube/front-face pair and subdivides into small cubes. An implementation of that pair comparison and the resulting Kan machinery is still required. This contract uses the cubical front face, not the entire parameter boundary. |
| pp.315–317, PDF 34–36; txt 1043–1139 | Good position and extension formulas preserve the already prescribed front face. Theorem C supplies ambient extensions. The squeeze in the `D^(n-p)` direction on p.317 is the explicit use of p < n. These constructions are not proved here. |
| pp.318–319, PDF 37–38; txt 1142–1208 | C consumes the full compact-set E–K deformation theorem, then a local section into ambient homeomorphisms, normalized at inclusion and with common compact support. At p.318 the cube family starts at inclusion; p.319 upgrades compact-set equality to neighborhood equality. |
| pp.320–321, PDF 39–40; txt 1210–1287 | Induction on the parameter dimension, normalization of whole parameter slices by the previous ambient extension, finite subdivision, and composition. A single repeated interval in a continuous-map space does not establish this induction or regularity. |

## Proposed exact public interface

`LashofHandleContract.lean` uses the actual type `Poincare4D.Euclidean4`. Write a point as `(x₀, x⊥)`, where `x⊥ : EuclideanSpace ℝ (Fin 3)` consists of coordinates 1,2,3. The coordinate norm is the Euclidean three-norm. No chart on a closed handle is declared to have open image.

- `RegularFamily P M Q` consists of `eval : C(P × M, Q)` and `regular : IsLocalHomeomorph (fun z => (z.1, eval z))`. Its `total` map preserves the actual parameter. Restriction to an **open** spatial subset retains this property. Parameter precomposition initially returns a continuous map; it does not assert regularity without proof.
- `AgreeNear X f g` means there exists one actual open `W`, containing X and contained in both spatial domains, on which `f (p,x) = g (p,x)` for **all** p. This is representative-level germ equality, not equality only on X and not equality up to homotopy.
- `Cube k = Fin k → unitInterval`. The prescribed parameter map is `front k : Cube k → Cube k × unitInterval`, `q ↦ (q,0)`. All of this face is preserved. The cubical full boundary is not substituted for a horn.
- `handleCore = {x | |x₀| ≤ 1 ∧ ‖x⊥‖ ≤ 1}`; `attaching = {x | |x₀| = 1 ∧ ‖x⊥‖ ≤ 1}`; `expanded = {x | |x₀| < 2 ∧ ‖x⊥‖ < 2}`; `outerAttaching = {x | 1 < |x₀| ∧ |x₀| < 2 ∧ ‖x⊥‖ < 2}`. The sample `collar` has `(1/2) < |x₀| < 2` and `‖x⊥‖ < 2`.
- **Unproved `CubicalIndexOneHandleInput : Prop`.** For every k, actual open `U ⊆ expanded` containing `outerAttaching`, `f : RegularFamily (Cube k) expanded Euclidean4`, and `g : RegularFamily (Cube k × unitInterval) U Euclidean4`, assume `AgreeNear attaching f.eval (g.along (front k))`. Produce an actual open `N ⊆ expanded` containing `handleCore` and `F : RegularFamily (Cube k × unitInterval) N Euclidean4`, preserving f on the entire front face and satisfying `AgreeNear attaching F.eval g.eval`. The premise already forces an actual open neighborhood of attaching into U. There is no extension/regularity/conclusion certificate among the data.
- **Unproved `TheoremCOpenEuclideanInput : Prop`.** For each k, an actual open ambient `Ω ⊆ Euclidean4`, compact `C ⊆ Ω`, actual open `U ⊆ Ω` containing C, and a genuine regular **injective total** family `h : RegularFamily (Cube k × unitInterval) U Ω` with the zero vertex `(0,0)` equal to inclusion: produce an actual homeomorphism `G : ((Cube k × unitInterval) × Ω) ≃ₜ ((Cube k × unitInterval) × Ω)` preserving the parameter, normalized at that zero vertex, fixed outside **one** compact subset of Ω for every parameter, and equal to h on **one** open neighborhood of C for every parameter. This uses the same literal full parameter product as the handle contract, with k+1 parameters. It is the normalized form on pp.318–321 needed when the p.311 factorization is used in the p.313 reduction. Ambient Ω is open and therefore boundaryless; no `Boundaryless` instance is assumed on a compact source or parameter cube. This C input does not by itself assert B's entire front-face preservation; the missing B construction must establish it.

There is no theorem asserting either deep input. There is also no theorem asserting that C alone supplies B. Good position, the squeeze, finite parameter subdivision, the other handle indices, geometric globalization, and the differential comparison remain work. **GAP-KAN:** the precise simplex/horn versus cube/front-face comparison and its use to establish the restriction Kan fibration remain unproved; neither the paper's sentence nor a name containing `Kan` counts as Lean evidence.

In applying C to the p.313 factorization, the compact collar V is the compact control set, not a boundaryless spatial domain. The isotopy is taken on an actual open neighborhood of it, as required by the germ definition and explicitly enlarged on p.316 (txt :1100–1117). This contract never asserts that a map from a compact closed collar into an open ambient manifold is a local homeomorphism at its spatial boundary. C's Ω may be the disconnected open attaching collar itself, so common compact support is inside the actual collar used for B's construction.

## Canonical location and conditional smoothing chain

Targeted search was restricted to `stable435/formal/Poincare4D`, `PoincareLib`, the canonical smoothing subdirectories, and `research/parallel_codex/open_smoothing_source`.

1. `Poincare4D/Freedman/Smoothing/Microbundle/BundleMapRepresentatives.lean:22–31`: actual `BundleMapRepresentative ξ η f`, with an open source containing the entire section, actual values, section/projection equations and fibrewise injectivity. Its actual shrinking operation is :48–58. This is formal data, not a base immersion.
2. `.../MicrobundleGerms.lean:23–27`: `Microbundle.GermEquiv`, an actual partial homeomorphism near the whole section. Formal maps and these isomorphisms are not the new immersion-family neighborhood-germ relation.
3. `.../OpenImmersion/FormalImmersionSeed.lean:23–61,71–77`: tangent triviality constructs genuine formal representatives for every continuous base map. `FormalImmersionPullback.lean:21–25,36–42` converts them to actual target-pullback germ equivalences. `FormalImmersionReverse.lean:37–65,79–87` gives the reverse representative bridge and the exact existence equivalence.
4. `.../OpenImmersion/ActualLocalImmersion.lean:32–41` evaluates the actual fixed tangent fibre on a common open neighborhood for compact parameters. The statement supplies fibrewise open embeddings and joint continuity; it is not a global realization. `NearbyRegularImmersion.lean:95–104` already supplies the source-backed p.311 compact-neighborhood factorization **when total regularity is supplied**. Consultation-013's root erratum correctly says that this step is no longer missing.
5. `.../OpenImmersion/OpenImmersionConsumer.lean:24–32` defines **unproved** `ActualPunctureOpenImmersionInput p`: for the literal puncture, connected/noncompact/second-countable/metrizable hypotheses and an actual formal pullback germ over any continuous f imply existence of a new local homeomorphism g into Euclidean4. `noncompact_smoothing_of_open_immersion` :36–50 calls that input at :48, using the constant-zero f from :46. `exists_actual_puncture_smoothing_of_open_immersion` :54–61 supplies the original tangent and soft hypotheses. `LocalHomeomorphSmoothing.lean:33–39` pulls back the Euclidean smooth atlas on the same topology.

**Where B is consumed:** there is currently no canonical Lean call to a proved Theorem B. The missing realization input at `OpenImmersionConsumer.lean:48` is the downstream conditional boundary. On the published route, B is consumed in Lees' differential-comparison handle/fibration induction, pp.297–303 (explicitly p.301, txt :588 and :591), then the open-manifold reduction pp.304–309. C is consumed inside B's good-position construction, pp.315–317. Relative **parameter** lifting is indispensable on that route even for an existence-only puncture endpoint; one isotopy or one endpoint result does not replace the higher parameter fibre comparison. The p < n handle condition is used concretely by the transverse squeeze, p.317. This one-index contract does not cover p=0,2,3 or the open-manifold reduction.

The p.296 line calls the germ simplices “regular k-isotopies,” while the definitions on pp.293–294 and the actual p.313 handle problem use regular homotopies without global injectivity into Q. The B contract follows that explicit handle problem. Injectivity of the **total** family is required separately in C, where it is genuinely an isotopy.

## What current E–K outputs supply and what remains

The actual accepted one-handle entry is `research/parallel_codex/edwards_kirby_finite_gluing/HandleRawEntry.lean:523–536`, root receipt `research/terminal_codex_wave_20261018/parametric_compactification/resume-010/root-acceptance.json`. It supplies an actual compact-open neighborhood P and `Ψ : C(P × unitInterval, C(U,X))`, actual initial maps, injection at each parameter, carrier and arbitrary D agreement, central equality at time 1, inclusion normalization for every time, and arbitrary Q control. Expanded chart, whole attaching collar, and D/carrier-boundary containment are explicit inputs (:39–42,60,161–162,524–525). This is one actual index-two step, not the full compact-set theorem on p.318. All-five-index and open derived-cell chart work are owned elsewhere and are neither imported nor duplicated here.

Native invariance of domain is not applied to a cube as a boundaryless manifold. `DifferentialGeometry/Topology/InvarianceOfDomainManifold.lean:19–24` requires equal finite dimensional real normed vector spaces and an open source; :78–84 requires boundaryless Euclidean charted models. There is, however, a real existing parametric result: `Microbundle/ParametricOpenEmbedding.lean:16–97` proves stable image coverage by compact-ball boundary separation, fibre invariance of domain, and connectedness; its :101–150 establishes openness/open embedding for arbitrary topological parameters and **open Euclidean spatial domains**. The new small operation will use this source-backed lemma explicitly to turn continuous fibrewise-injective Euclidean families into genuine total regular families. Generic manifold patching still requires charts and their actual domain restrictions. The interval notation alone supplies neither this proof nor C.

Missing after the current E–K step: finite spatial globalization to the full compact-set deformation theorem; the p.319 ambient local section with common support and continuous inverse evaluation; the pp.320–321 parameter induction and normalization; the C-to-handle-B construction; GAP-KAN; all required low-index handles and the published open-manifold/formal-to-actual differential comparison. Nothing here discharges `ActualPunctureOpenImmersionInput` or changes the old compatible smoothing c/hc input.

## Consultation-015 corrections

The section-2 prioritization is a proposal, not proof. Its :155 abbreviation `X = ∂` must mean **attaching** boundary `(∂D^p) × D^(n-p)`, not the whole boundary of the product, and it omits the open thickening on p.313. A closed handle cannot be used as a boundaryless source. Its :166 alternatives are not interchangeable: a Kan horn is not the whole cubical boundary `(I^k, ∂I^k)`; full-boundary lifting is a stronger and potentially obstructed problem. The source actually uses a cube and **one front face**, with a pair comparison/subdivision argument still to formalize. Its :172 description of C as the direct producer of B is incomplete: pp.313–317 also use the compact-neighborhood factorization, small-cube induction, good position and transverse squeezing. Its :149 claim of a unique published consumer is not established by the cited pages and is not relied upon. Its :158 continuous-map-space signature does not itself establish total regularity, though the existing parametric openness lemma provides a genuine Euclidean route. The claimed absence of declarations at :159 is only a search observation, not a mathematical premise.

## Validation and limitations

The final fresh native gate passed on Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release). It compiled two complete sources (268 mathematical/source lines and 21 command-audit lines) into an initially empty, independent `objects` prefix, with zero diagnostics. No reference library source was rebuilt.

The actual native census is **79 declarations** owned by `LashofHandleContract`, including **31 internal/generated** declarations and 0 private declarations. `LashofContractAudit` owns zero declarations, checked by an independent post-import reader. Every owned declaration passed native recursive `collectAxioms` and the axiom/unsafe/partial/implemented-by checks. The observed axioms are exactly propext, Classical.choice and Quot.sound. This checks the definitions of the two deep-input propositions; it does **not** prove those propositions.

The 5898 actual native loader modules exactly equal the recursive real source-header inventory. 5896 source/physical-object pairs and their cache families are reused read-only from the exact original native objects matched against ROOT_ACCEPTED resume-010 and/or the accepted proper-flow resume-002 receipts. These are not fresh reference rebuilds. No research object prefix or author development target is on LEAN_PATH. All 65141 recorded source/object/tool/config/accepted-artifact hashes agree before, after, and at finalization.

Selected family verification: 51921 source-cache-family artifact paths match the frozen accepted hash snapshots, including every selected `.olean`, private/server object and IR-family artifact. There are no unmatched runtime-critical files or differing hashes. Another 7034 auxiliary trace/ilean-hash metadata files are locked by this gate before/after/final; they are not asserted to have appeared in the older family inventories. See `evidence/native/accepted-cache-family-comparison.json`.

The header parser and ownership/axiom-gate pattern mechanically reuse the accepted prior review; the primary-source interpretation and the new mathematical operations were done here. Six development elaborations emitted no objects. Two provenance setup attempts stopped before compilation. One earlier two-source native attempt passed both source builds and the all-owned audit, then failed only on an unsupported display option in the auxiliary signature reader. It is retained in `evidence/gate-attempt-001`; the mathematical source hashes are identical to the final fresh run. There are four whole-source object compilations across both native attempts, two in the final successful gate. The final reader omits that display option.

The public signatures printed by official Lean are in `evidence/native/public-signatures.log`; all private/generated ownership rows are in `ALL_OWNED_DECLARATIONS.tsv` and `evidence/native/all-owned-declarations.json`. Exact source imports and loaded physical objects are in `source-resolution.json` and `actual-loader-provenance.json` under that same native evidence directory. `SOURCE_FREEZE.json` fixes the Lean sources; `FINAL_FREEZE.json` fixes the deliverable artifacts.

The bounded deliverable is a source-faithful conditional handle/C interface, actual restriction and regularity operations, and nonvacuous identity/product data. The two deep inputs, C-to-B construction, GAP-KAN, other handle indices, compact-set E–K globalization, open-manifold realization and smoothing remain unproved here. No root acceptance or canonical integration is performed, and the original topological Poincare theorem remains incomplete.

## Exact compiled deep-input definitions

```lean
def CubicalIndexOneHandleInput : Prop :=
  ∀ (k : ℕ) (U : TopologicalSpace.Opens Euclidean4),
    (U : Set Euclidean4) ⊆ expanded → outerAttaching ⊆ U →
    ∀ (f : RegularFamily (Cube k) expanded Euclidean4)
      (g : RegularFamily (Cube k × unitInterval) U Euclidean4),
      AgreeNear attaching f.eval (g.along (front k)) →
      ∃ (N : TopologicalSpace.Opens Euclidean4) (_hMN : handleCore ⊆ N)
        (hNE : (N : Set Euclidean4) ⊆ expanded)
        (F : RegularFamily (Cube k × unitInterval) N Euclidean4),
        (∀ (p : Cube k) (x : N), F.eval ((p, 0), x) =
          f.eval (p, ⟨x.val, hNE x.property⟩)) ∧ AgreeNear attaching F.eval g.eval

/-- Unproved normalized Theorem C input for open Euclidean ambient manifolds.
This includes an actual total homeomorphism (hence a continuous inverse), one
common compact support, and one common open agreement neighborhood. It is the
normalized case on pp.318--321; p.312's unnormalized case uses `G_t ∘ h_0`.
There is no proof here of C or of C implying the handle input above. -/
def TheoremCOpenEuclideanInput : Prop :=
  ∀ (k : ℕ) (Ω : TopologicalSpace.Opens Euclidean4) (C : Set Ω), IsCompact C →
    ∀ (U : TopologicalSpace.Opens Ω), C ⊆ U →
    ∀ (h : RegularFamily (Cube k × unitInterval) U Ω), Injective h.total →
      (∀ x : U, h.eval ((0, 0), x) = x.val) →
      ∃ G : ((Cube k × unitInterval) × Ω) ≃ₜ ((Cube k × unitInterval) × Ω),
        (∀ z, (G z).1 = z.1) ∧ (∀ x : Ω, (G ((0, 0), x)).2 = x) ∧
        (∃ K : Set Ω, IsCompact K ∧ ∀ p x, x ∉ K → (G (p, x)).2 = x) ∧
        ∃ (V : TopologicalSpace.Opens Ω) (_hCV : C ⊆ V) (hVU : V ≤ U),
          ∀ (p : Cube k × unitInterval) (x : V), (G (p, x.val)).2 =
            h.eval (p, ⟨x.val, hVU x.property⟩)
```

