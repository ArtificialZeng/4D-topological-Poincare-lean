# Continuous filling to the same generic immersed disk: source audit

This is a read-only mathematical/interface audit. No existing source, canonical module, reference, or configuration was changed, and no duplicate theorem implementation or new build was started. The exact inspected source hashes are in `read-source-hashes.json`. The four main sources were read in full, together with their finite-patch, compact-separation, regular-fibre and clearing consumers.

**Conclusion:** one final disk can have all three properties (immersion, finite-patch transverse intersections, finite self-fibre exceptions), but the four named sources do not yet contain that combined terminal. The new `CompactRegularStability` supplies the precise preservation lemma needed for a short same-map consumer. Its valid conclusion is compact-patch transverse finiteness, not automatic finiteness against arbitrary noncompact entire parametrizations. Neither that combined analytic terminal nor a finite self-exception set alone discharges the ordinary-intersection and boundary-normal-data hypotheses of actual clearing.

## 1. What the four sources really prove

`ContinuousWhitneyFilling.exists_smooth_relative_filling` starts with a globally continuous `δ : ℂ → ℂ²`, a compact nonsmooth core `N`, an open allowed modification set `U` with `N ⊆ U`, and actual `C∞` regularity on `Nᶜ`. It uses native relative smooth approximation to construct a genuinely global smooth `d`, uniformly C0-close to `δ`, with `d =ᶠ[𝓝 z] δ` for every `z` outside a constructed compact `C₀ ⊆ U`. A bare nullhomotopy of the boundary loop does not provide the smooth protected collar hypothesis.

`RelativeWhitneyFilling.exists_immersed_filling` removes all critical points on the compact working set `S`. Its input requires immersion only on `S \ U`. It constructs a cutoff around the actual critical set, removes the core critical points by affine general position, and uses compact derivative stability in the transition region. Immersion on all of `ℂ` is not an output. For the later unit-disk consumer, choosing `S = closedBall 0 1` is sufficient.

`ContinuousWhitneyFilling.exists_relative_patch_filling` then combines that actual smoothing and immersion with `WhitneyFinitePatchPosition.exists_relative_regular_patch_position`. Its endpoint disk `d` is smooth, immersed on `S`, arbitrarily C0-close to the original continuous `δ`, and fixed as a germ outside a constructed compact subset of `U`. For each external parametrization `f i` it gives:

- transverse coincidence derivative at every pair with first coordinate in the selected compact `K`, with **no restriction on the second coordinate**;
- finiteness only for pairs in **`K × L i`**, where each `L i` is explicitly compact.

This asymmetry is literal in the code: the translation is selected as a regular value of each entire difference map, but compactness of the zero set is only invoked on `K × L i`. No properness of the arbitrary global extension `f i` is supplied or inferred.

`WhitneySelfPosition.exists_relative_self_position_on_compact_pairs` makes the same disk self-transverse on a chosen compact set of distinct source pairs. It constructs real separating source cutoffs, swaps the two evaluations when needed, and performs a finite induction preserving earlier pair regions. Its protected-pair assumption is exactly that **both** source points lie outside the allowed set. It is not a one-point condition and not merely an assumption about the diagonal.

`ReusableFiniteWhitneySelfPosition.exists_relative_finite_self_position` consumes the new compact C1 immersion-separation theorem. Uniform derivative closeness excludes coincident distinct points near the diagonal. The remaining distinct pairs lie in a truly compact separated pair set; full self-transversality and the reusable finite-fibre theorem make that pair set finite. The output `E` controls every nonunique fibre **within the closed disk**. It does not say that every other point of the entire noncompact plane has a different image. This disk-relative form is precisely the form used by finite disk clearing.

## 2. The same-map composition and the new stability consumer

Taking one existential endpoint from the external-position theorem and an unrelated endpoint from the self-position theorem would not prove a joint result. In particular, applying self-position last can change both the values and derivatives at the old external intersections and can create new zeros elsewhere in the compact product. Preservation therefore needs simultaneous value and derivative control, not derivative control alone.

The newly written Mathlib-only `CompactRegularStability.lean` has the exact useful API:

`IsCompact.exists_pos_forall_injective_at_zero_of_norm_sub_lt`

for continuous data `(D, A)` on a compact parameter set. It returns one positive bound such that any pointwise perturbations `(D', A')` within that bound satisfy `D'=0 → Injective A'`. The second API specializes `A=fderiv D`. The perturbed fields need not be continuous for the stability statement itself. I read both proofs; the owning geometry branch reports whole-source and two-public-axiom success in 4.35, with its separate current-upstream check in progress at the time of this audit. This audit does not relabel that as my independent build.

Here is the concrete joint-map proof route, with no desired final-transversality input:

1. Apply `ContinuousWhitneyFilling.exists_relative_patch_filling` with value budget `ε/2` to get the smooth immersed external-generic disk `d`.
2. For every `i`, apply the new compact regular-zero stability theorem to
   `Dᵢ(z,u)=d z-f i u` on the actual compact product `K × L i`. Existing external transversality gives its initial zero regularity. Since the family is finite, take one positive bound valid for every `i` (the empty family is harmless).
3. Apply `ReusableFiniteWhitneySelfPosition` to this same `d`, using an error smaller than both that bound and `ε/2`. It gives the final disk `g` with global C0 and first-derivative closeness to `d`.
4. The difference of coincidence values is `g z-d z`. The difference of their actual derivative operators is `(Dg z-Dd z).comp ContinuousLinearMap.fst`. The first projection has operator norm at most one, so the self-position error estimates genuinely satisfy both stability inputs on every `K × L i`.
5. The stability theorem gives injective difference derivative at **new** external zeros of `g`; equal real source/target dimensions four convert this to bijectivity. Apply `FiniteRegularFiber` to the same final difference map on each compact `K × L i` to get finite pairs. Do not reuse the old finite set of pairs for `d`.
6. The compact support sets of all stages have a finite union contained in `U`, and the germ equalities compose. The final straight interpolation from the original continuous `δ` to this final `g` is continuous, arbitrarily C0-small, and fixed near every point outside that compact union. It is not claimed smooth or a regular homotopy at time zero.

The source of the fully protected pair condition is the original `δ`, because every constructed intermediate disk agrees as a germ with `δ` at every point outside `U`. Both values and all derivatives at both protected points therefore remain unchanged. If two protected sheets originally coincide tangentially, no relative theorem fixing their germs can make that protected pair transverse. The condition cannot be dropped by invoking genericity elsewhere.

## 3. Strongest direct combined terminal signature

The following is a **proposed consumer signature**, not an already compiled declaration and not a new assumption/structure to hide the missing construction. All its geometric/analytic inputs occur in the four existing interfaces; the newly available stability lemma supplies the proof step in section 2. Here `Ambient := ℂ × ℂ`, `S := closedBall (0:ℂ) R`, and `difference`/`fillingHomotopy` are the existing literal maps.

```lean
-- Intended one-map consumer, not declared or compiled in this audit.
{ι : Type*} [Finite ι]
(δ : ℂ → Ambient) (f : ι → ℂ → Ambient)
(hδ : Continuous δ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
(R : ℝ) {N U K : Set ℂ}
(hU : IsOpen U) (hUS : U ⊆ S)
(hN : IsCompact N) (hNU : N ⊆ U)
(hsmooth : ContDiffOn ℝ ∞ δ Nᶜ)
(himm : ∀ z ∈ S, z ∉ U → Function.Injective (fderiv ℝ δ z))
(hK : IsCompact K) (hKU : K ⊆ U)
(L : ι → Set ℂ) (hL : ∀ i, IsCompact (L i))
(hprotected : ∀ p : Ambient,
  p.1 ∈ S → p.2 ∈ S → p.1 ≠ p.2 →
  p.1 ∉ U → p.2 ∉ U → δ p.1 = δ p.2 →
  Function.Bijective (fderiv ℝ (difference δ δ) p))
{ε : ℝ} (hε : 0 < ε) :
∃ g : ℂ → Ambient,
  ContDiff ℝ ∞ g ∧
  (∀ z ∈ S, Function.Injective (fderiv ℝ g z)) ∧
  (∀ z, ‖g z - δ z‖ < ε) ∧
  (∀ i, {p : Ambient |
    p.1 ∈ K ∧ p.2 ∈ L i ∧ g p.1 = f i p.2}.Finite) ∧
  (∀ i p, p.1 ∈ K → p.2 ∈ L i → g p.1 = f i p.2 →
    Function.Bijective (fderiv ℝ (difference g (f i)) p)) ∧
  (∀ p : Ambient, p.1 ∈ S → p.2 ∈ S → p.1 ≠ p.2 →
    g p.1 = g p.2 →
    Function.Bijective (fderiv ℝ (difference g g) p)) ∧
  (∃ E : Set ℂ, E.Finite ∧ E ⊆ S ∧
    ∀ z ∈ S \ E, ∀ w ∈ S, g w = g z → w = z) ∧
  ∃ C : Set ℂ, IsCompact C ∧ C ⊆ U ∧
    (∀ z ∉ C, g =ᶠ[𝓝 z] δ) ∧
    Continuous (fun p : ℝ × ℂ => fillingHomotopy δ g p.1 p.2) ∧
    (∀ t ≤ 0, ∀ z, fillingHomotopy δ g t z = δ z) ∧
    (∀ t ≥ 1, ∀ z, fillingHomotopy δ g t z = g z) ∧
    (∀ t z, ‖fillingHomotopy δ g t z - δ z‖ < ε) ∧
    (∀ t z, z ∉ C → fillingHomotopy δ g t =ᶠ[𝓝 z] δ)
```

The bounded-domain notation `S` is only a definitional abbreviation; the actual Lean consumer should use a `let S` or spell out the closed ball. No derivative-closeness conclusion to the initial merely continuous `δ` should be added. The self-position estimate is with respect to the smooth intermediate `d`. No global properness or global immersion of the filling map is an output. No arbitrary-manifold statement follows merely by renaming the ambient Euclidean space.

## 4. Compact localization needed for actual whole-surface intersections

`L i` being compact is not optional bookkeeping. To deduce that all actual intersections of the disk with an original surface `F : M → Ambient` are recorded, one must prove a uniform coverage statement from that actual surface, not assume it for the final unknown disk. A viable route is:

- choose a compact ambient thickening `Q` of the initial compact disk region under consideration, large enough to contain every final image allowed by the C0 budget;
- use properness of the actual `F` (or compactness of its whole source) to make `F ⁻¹' Q` compact;
- choose finitely many genuine source charts with compact parameter sets `L i` covering that actual preimage, and construct the global smooth extensions `f i` agreeing on those chart pieces;
- apply the same-map theorem above to these actual pieces.

A global extension of one local parametrization need not be proper and its arbitrary values outside `L i` are not actual surface data. The finite-patch theorem deliberately avoids requiring such an extension to be proper. Compactness of the disk image alone does not make its preimage under an arbitrary nonproper surface parametrization compact.

The limitation is real, not just a proof inconvenience. In real coordinates write `z=x+iy` and `u+iv` for the two complex sources. The smooth immersions
`g(z)=(x, i*y)` and `F(u+iv)=(exp(-u)+i*sin(u), v)` have transverse intersections at `z=exp(-n*pi)` and `u=n*pi,v=0` for all positive integers `n`. These disk parameters lie in the compact unit disk and accumulate at zero; zero itself is not an intersection because the real part of the first coordinate of `F` is always positive. Every intersection is transverse since `cos(n*pi)` is nonzero. Thus even finiteness of the actual disk intersection parameters can fail against a nonproper entire immersed surface. This explicit elementary comparison is not a newly compiled Lean declaration in this audit.

There is a separate **first-source** localization: the analytic theorem needs a compact `K ⊆ U`, so one cannot set `K=closedDisk` while also taking `U` to be its protected-boundary-preserving interior. To prove all open-disk intersections lie in `K`, use a genuine boundary collar where the interior already avoids the surface, put the modification set strictly inside that collar, and use a positive separation bound on the compact transition annulus. Outside the allowed modification set the original collar is fixed exactly. Merely choosing a compact `K` and forgetting the transition region does not control intersections that could be created there.

## 5. What actual clearing still requires

I read `ActualEndpointClearing.exists_finite_clearing_of_actual_geometry`, `FiniteActualDiskClearing.Position`/`exists_finite_clearing`, and the protected finite-family consumers. Their additional inputs are substantive:

| Needed by clearing | What the proposed same-map terminal gives | Remaining source |
|---|---|---|
| Smooth immersed auxiliary disk on the whole closed unit disk | Yes, take `R=1` | Already constructed after protected input is supplied |
| Finite disk-relative self-exception set, with complete closed-disk unique fibres off it | Yes | Directly matches `hδunique`; no global-plane uniqueness is needed |
| Finite **all** open-disk intersections with the actual whole original surface | Only finite `K×L i` pair sets | The two compact localization arguments above |
| Every interior hit avoids the disk self-exception set `E` | No | Must avoid triples `g(z)=g(w)=F(x)`, `z≠w`; pairwise transversality alone allows triple coincidences |
| Every interior hit has one original-surface source preimage | No | Avoid the original normal immersion's finite double-point image (or otherwise prove literal full-fibre uniqueness) |
| Actual transverse tangent planes at each interior hit | Yes on recorded pieces, after translating genuine chart derivatives to intrinsic tangent planes | Actual source-chart/whole-preimage coverage, not arbitrary global extension outside `L i` |
| A boundary exit with actual regular lift, unique whole original fibre, and a noncoincident disk tangent plane | Not supplied by mere disk immersion/self-transversality | Original boundary geometry and a genuine chosen ordinary exit; choose away from finite bad sets only after the required boundary family is known |
| Boundary shared-curve germ | Preserved if initially supplied and the exit lies outside `U` | Continuous nullhomotopy alone does not construct the original germ |
| Original surface smooth/proper/normal, with finite actual double differential data | No; this pipeline only changes the auxiliary filling | Original surface input/normal-position theorem |

In particular, a self-transverse disk can have a double point on the original surface even if both local disk sheets are separately transverse to that surface. The three complex-linear planes `z↦(z,0)`, `z↦(0,z)` and `z↦(z,z)` already have all pairwise difference derivatives invertible while sharing the same point. This is a three-sheet problem. The four audited modules contain no triple-avoidance theorem, and their two-factor regular-value arguments must not be silently treated as one.

## 6. Original circle and weak Whitney boundary interfaces

The source files explicitly start from a **global Euclidean-coordinate continuous filling with an already smooth protected collar**. A loop nullhomotopy gives a continuous disk, but not automatically this global source extension, a common ambient chart containing its image, the precise moving/stationary sheet parameters, or transverse/clean collar data. A piecewise Whitney loop also has corner germs; `ContinuousWhitneyFilling` requires every nonsmooth point to lie in the compact `N ⊆ U`. Therefore it cannot both preserve an unsmoothed protected boundary corner and make the output globally smooth. One must construct the correct source boundary normalization/rounding, or use an explicitly finite-singular alternative; that is not discharged by the smooth approximation theorem.

On the later weak Whitney side, `BoundaryWhitneyMove.exists_move_from_boundary_data` still asks for the actual whole boundary collar map, its complete stationary-surface inverse-image condition, and the actual open moving-source patch with full parameter matching. Finite-family clearing preserves `BoundaryAgreement` (whole boundary fibres plus original source germs), which is useful input for constructing that collar. It does not itself construct the collar. The recently compiled `ActualBoundaryBands.exists_actual_boundary_band_map` is genuine progress toward the two-band map, but complete uniform product-domain extraction and moving-patch assembly into `BoundaryData` remain unfinished. This audit does not conflate those stages or impose a frame extension through the disk interior.

The next short, directly reusable implementation is the same-final-map analytic consumer in section 3 using `CompactRegularStability`. For actual finite clearing, the immediate geometric obligations after it are uniform actual patch coverage/annular exclusion and triple/ordinary-point control, with the original boundary lift and corner data retained literally.

## Later implementation update — original audit retained

After the read-only audit above, root implemented `core_reembedding/SimultaneousWhitneyPosition.lean` (three public declarations, frozen SHA `f628e799c7827f1a04369b8a2b08a3a2a99f9aec4e1e49ca83b3cbbe1c802ea9`). Its independent fresh-source/all-three-axiom review has now passed; see `research/simultaneous_whitney_position_peer_review/REPORT.md` and `evidence/verification.json`.

The compact same-map preservation consumer described above is now encoded. The additional highest theorem explicitly assumes each entire external parametrization proper, chooses its compact second-source set as the full preimage of the closed unit thickening of the intermediate image of K, and restricts the final self-position budget to be less than one. This genuinely captures every possible new second-source parameter and removes the final `u∈L i` restriction. It retains the first-source restriction `z∈K`. The original nonproper counterexample and the need for actual compact chart coverage remain relevant when that stronger proper-parametrization hypothesis is not available. The source localization, triple/ordinary-point and boundary-realization obligations in sections 4–6 are unchanged. The highest encoded theorem does not yet expose the additional continuous interpolation clause of the proposed signature, although that remains a direct separate construction from its final same-map value bound and germ equality.
