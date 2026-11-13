# LEAD-CL-BETA-CUTS plan: capped layers for actual D(β)

Status at plan time: OPEN. Original `poincare_4d_topological` INCOMPLETE.

## 1. The exact open hypothesis

`Poincare4D.BetaLocalization.actualBetaRecognition_of_layers`
(codex-2 `lead_beta_general_localization/source/BetaGeneralAdapter.lean`) concludes
`ActualBetaDesign.actualBetaRecognitionTarget B r` from

* `m : X ≃ₜ D.Retained`, `q : C(X,Y)`, `model_eq : ∀ x, q x = realizedBetaMap B r (m x)`;
* `hc : InteriorConditions q (m ⁻¹' B.Interior)` (fields `proper`, `surjective`,
  `open_source`, `open_target`, `saturated`, `regular_complement`);
* **`layers : InteriorLayers q (m ⁻¹' B.Interior) (m ⁻¹' range B.collar)`** — the open input.
  Fields: `cover : LayerCover ↥(q '' U)` (`band`, `wall`, `closed`, `compact`, `cover`,
  `locallyFinite`, `overlap`) and
  `caps : ∀ n, CappedLayer (interiorMap q U) (cover.band n) (cover.wall n) (Subtype.val ⁻¹' A)`
  with `CappedLayer` fields `F L source target f surjective saturated commute C closed regular
  caps protects finite_large nowhere_dense`.

`betaLocalization_holds` itself consumes `LayerCover Y` and `∀ n, CappedLayer q (band n) (wall n) A`;
the adapter feeds it through `interior_layer_localization` on the saturated interior.
The producer to be built is therefore exactly a term of
`Nonempty (InteriorLayers q (m ⁻¹' B.Interior) (m ⁻¹' range B.collar))`.

## 2. Which cuts — deliberate change from "cut at stage boundaries"

Freedman's source-side cuts (stage boundaries; `ArbitraryTree.actualRegions`, `region_nested`,
`region_layer_cover`) are NOT used, for three concrete reasons:
1. A `CappedLayer` band must be a *target* set whose preimage is the source layer
   (`saturated : f ⁻¹' L = F`). Tree regions are subsets of the root handle, not of the
   β quotient; β gaps⁺ are components of a union that need not respect region frontiers
   (augmenting disks and bare-gap closures can cross a stage boundary), so a region is not
   known to be β-saturated. No existing theorem states it.
2. The walls must be REGULAR values of the capped sphere map (`regular`, `protects`). Nothing
   proves stage-boundary frontiers avoid the singular image.
3. The tree-region objects are not identified with the `BetaPresentation` design
   (no actual producer of Φ(S(T)) exists; see design SPEC); a statement on them would not
   be "in the form the adapter consumes".

Instead the cuts are made in the TARGET, after the sphere identification of B8:
* B8 = frozen `ActualBetaDesign.betaSphereControlTarget B` gives
  `s : OnePoint B.Interior ≃ₜ S⁴`, `t : B.SphereQuotient ≃ₜ S⁴`, F := `betaSphereMap B s t`,
  finite-large-fiber control, nowhere density, and closed regular `C` containing `F (s ∞)`
  and the collar images.
* Put p := F (s ∞). Stereographic projection `stereographic' 4 p` identifies S⁴∖{p} with ℝ⁴.
  Cut with ROUND spheres ‖v‖ = ρₙ, ρₙ ∈ (n+1,n+2), chosen off the countable set
  {‖φ y‖ : y singular} (countable by `beta_countable_of_finite_large`; complement of a
  countable set in ℝ is dense, `Set.Countable.dense_compl`). Bands
  Bₙ = {lo n ≤ ‖v‖ ≤ ρₙ} (lo 0 = −1, lo (n+1) = ρₙ). They are compact, cover ℝ⁴,
  are locally finite (ρₙ > n), overlap only on round walls. **Cofinal**: every compact set of
  the open target lies in finitely many bands; infinity of the end is p.
* Saturation is automatic: a band is a target set; its source layer is its preimage.

## 3. Why caps and seams are regular / exact

For each band, apply the accepted relative sphere theorem (`BetaSphereBridge.sphereUniform_holds`,
via `beta_flat_of_countable`) to F with the closed regular set C ∪ K, where K is the
complement of the three open pieces U₁ = {‖v‖<lo}, U₂ = {lo<‖v‖<ρ}, U₃ = {ρ<‖v‖} (K = two
round walls ∪ {p}), with ε smaller than the inradius of each nonempty piece. Result: a sphere
homeomorphism H with H = F over C ∪ K. Then:
* H x ∈ K ⇔ F x ∈ K (surjectivity of F + injectivity of H).
* Each piece is preconnected (ball convex; annulus / exterior = image of S³ × interval);
  H⁻¹(Uᵢ) is preconnected, covered by the disjoint open F⁻¹(Uᵢ), F⁻¹(other pieces), and
  meets F⁻¹(Uᵢ) at a preimage of the piece's centre (ε-ball). Hence H⁻¹(Uᵢ) ⊆ F⁻¹(Uᵢ)
  (`IsPreconnected.subset_left_of_subset_union`), so F⁻¹(L) = H⁻¹(L).
* `BandMarking F L`: `preserves` from the above; `seam` because
  frontier(F⁻¹L) ⊆ F⁻¹(frontier L) ⊆ F⁻¹K where H = F; `regular_boundary` since L∖int L ⊆ K.
* `cappedLayer_of_marking` (existing) builds the capped map (F on F⁻¹L, H outside), proving
  surjectivity, saturation, inherited finite-large-fiber control and nowhere density, regular
  caps. Protected set: F⁻¹(C ∪ K) (collar images ⊆ C, wall images ⊆ K).

No field is assumed: caps and seams come from H, regularity from the choice of radii.

## 4. Decompactification (the whole-pair step B8 left unstated)

g := `interiorMap q U` is a quotient map (q proper ⇒ closed ⇒ quotient; restriction to the
open saturated q''U, `IsQuotientMap.restrictPreimage_isOpen`). F restricted to
F⁻¹(S⁴∖{p}) = S⁴∖{s ∞} is a quotient map (compact → T2 closed map). U ≃ₜ S⁴∖{s ∞} via
m, the open embedding `OnePoint` coe, and s. Both quotient maps have the same fibres
(`sphereBetaSetoid` is the kernel of `sphereBetaLabel`, which on finite points is `B.q`),
so the two lifts (`IsQuotientMap.lift`) give q''U ≃ₜ S⁴∖{p} commuting with F.
Transport of `CappedLayer` along these embeddings is a formal lemma.

## 5. Frozen producer statement and modules

`CappedLayersTarget.lean` (frozen): `cappedLayersTarget` — for every actual
`BetaPresentation D`, metric realization r, metric model m, q with `model_eq`,
`InteriorConditions q (m⁻¹' B.Interior)` and `betaSphereControlTarget B`:
`Nonempty (InteriorLayers q (m ⁻¹' B.Interior) (m ⁻¹' range B.collar))`; and
`actualBetaRecognitionFromControlTarget` (same inputs ⇒ `actualBetaRecognitionTarget B r`).

Modules (each officially compiled before the next):
1. `CappedLayersTarget` (freeze).
2. `RoundBands` — ℝ⁴ round layer cover with regular radii; pullback along homeomorphisms;
   preconnected pieces.
3. `BandPreservation` — piece lemma, sphere `BandMarking` and `CappedLayer` per band.
4. `CapTransport` — embeddings/transport of `CappedLayer`; quotient-map homeomorphism.
5. `CappedLayersProof` — decompactification for actual β, proof of both frozen targets.
6. `AuditCappedLayers` — throwing closure audit.

## 6. What stays conditional

B8 (`betaSphereControlTarget B`: actual sphere identifications s, t and nullity/nowhere-density
control), `InteriorConditions` (properness, saturation, openness, singleton complement) and the
metric model remain named hypotheses. No actual `BetaPresentation` instance (Φ(S(T))) exists.
The result REMOVES the capped-layer hypothesis; it does not prove B8.
