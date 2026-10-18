# DS-017 semantic review — exact regular-ray homeomorphism transport

Reviewer: DeepSeek proof engineer `<deepseek@local.invalid>` (nonauthor).
Reviewed bytes: Codex `RegularRayHomeomorphTransport.lean`, 140 lines,
SHA-256 `282b2fabb5dc278f6e1ebc8e88f0d5b6609f87596fe68dbd229703713229be63`,
byte-identical copy at `sources/RegularRayHomeomorphTransport.lean`. This is a
review of the frozen author file, not a new proof or a root acceptance.

All line numbers below are the frozen file's. The file's only import is
`AnchoredTubeGeometry` (line 1); the literal `RegularRayChart` structure is the
accepted old one, not redefined here.

## 1. Arbitrary ambient homeomorphism — lines 9–19

`mapHomeomorph (r : RegularRayChart M k) (H : M ≃ₜ N) : RegularRayChart N k`
has **both** ambient spaces free (`M`, `N`); it is not restricted to
`H : M ≃ₜ M`. Its fields are genuine data/proofs of the new chart:

- `F := H ∘ r.F` and `ray := H ∘ r.ray` (actual composites);
- `openEmbedding := H.isOpenEmbedding.comp r.openEmbedding`;
- `properHalf := H.isProperMap.comp r.properHalf`;
- `axis := fun t ht => congrArg H (r.axis t ht)`.

A homeomorphism is an open embedding and a proper map, so the two composition
steps are valid with no compactness, properness-of-chart, radial-form, or
same-space extra premise. The `axis` equation is the literal transported
identity. This is a real extension of the pre-existing same-space
`ambientExtend` construction, not a re-export of it.

## 2. Exact F / ray / center / WHOLE chart-domain / tube images — lines 21–46

- `_F`, `_ray`, `_center` are `rfl`: the new chart literally applies `H` to
  `r.F x`, `r.ray t`, and `r.center`.
- `_range` and `_chartDomain` are `Set.range_comp H r.F`: the image of the
  **whole** chart map is `H '' range r.F`, with no restriction to the tube.
- `_tube` is `Set.range_comp` for the half-space restriction: the new closed
  tube is `H '' r.tube`.

The formulas are exact equalities of sets, not inclusions. In particular the
whole chart domain (not merely the tube) is transported (line 32), which is the
requirement that could otherwise be silently weakened.

## 3. Identity, composition, and credited reuse — lines 48–57

`_refl` and `_trans` are structural identities. `mapHomeomorph_eq_ambientExtend`
proves `r.mapHomeomorph H = r.ambientExtend H` for `H : M ≃ₜ M` by `rfl`.
`ambientExtend` already exists in the accepted `AnchoredTubeGeometry`
(around line 2265 of that source, with its own open-embedding/properness/axis
proofs and its own tube theorem). The reviewed file therefore **credits**
same-space transport as reuse; it does not claim new geometry for it. The
equality is legitimate at the structure level (proof-irrelevant proof fields),
and the genuinely new content is the arbitrary-codomain map and the exact
inverse/whole-domain APIs.

## 4. `H.symm` restores the original `q` — lines 60–63

Given `r : RegularRayChart N k`, `H : M ≃ₜ N`, `q : M` and
`hr : r.center = H q`, the proof rewrites the new center to `H.symm r.center`,
then rewrites `hr`, then cancels `H.symm (H q)`. The conclusion is exactly the
original prescribed point `q`, not merely some point whose image is the center.
This is the API root needs after DS012 has moved the original `q`.

## 5. Full-domain local finiteness and disjointness — lines 66–90

- `locallyFinite_mapHomeomorph_chartDomain` takes an arbitrary index type and
  a hypothesis `LocallyFinite (fun i => (R i).chartDomain)`, and concludes the
  same for `((R i).mapHomeomorph H).chartDomain`. It calls the pre-existing
  `LocallyFinite.image_homeomorph` (credited reuse) and rewrites both sides with
  the exact whole-domain formula. No tube-only weakening occurs.
- `disjoint_mapHomeomorph_chartDomain` proves disjointness of the **whole chart
  domains** from the old disjointness: two points of the intersection would be
  `H x = H y`, hence `x = y` by injectivity, contradicting disjointness.
- `locallyFinite_mapHomeomorph_tube` is a separate tube statement; it is a
  supplement, not a substitute for the domain theorem.

The statements are for arbitrary families/index types and arbitrary
`H : M ≃ₜ N`, which is what the downstream family assembly consumes.

## 6. Inverse norm bound from `R ≤ S` and exterior fixation — lines 114–139

`norm_symm_le_of_fixed_exterior H hRS hfix x hx` assumes only
`R ≤ S`, `∀ y, R ≤ ‖y‖ → H y = y`, and `‖x‖ ≤ S`, and concludes
`‖H.symm x‖ ≤ S`. There is no radial-form assumption, no properness of a chart,
no positivity assumption, and no assumption about `H.symm` itself.

The case split is mathematically complete:

- if `R ≤ ‖H.symm x‖`, `hfix` fixes `H.symm x`, and
  `H (H.symm x) = x` forces `x = H.symm x`, so the bound is `hx`;
- otherwise `‖H.symm x‖ < R ≤ S`.

The equality case `R = S` is handled by the first branch: if the inverse point
has norm exactly `R`, it is fixed and equals `x`, whose norm is `≤ S = R`. A
consumer below instantiates `R = S = 1`.

`mapHomeomorph_symm_full_bound` applies this to every point of every **full**
`F`-image `(r i).F x`, and `mapHomeomorph_symm_unit_margin` is the literal
`R = 5/16`, `S = 1` consumer. The bound is on the whole chart image, not just
the tube.

## 7. Actual calibration and independent consumers — lines 92–106 and `evidence/consumer.lean`

`translated_model_center` computes the centre of the genuine
`modelRegularRayChart k` after the actual translation
`Homeomorph.addRight ((2,0) : ℝ × EuclideanSpace ℝ (Fin k))` as `(3,0)`;
the proof reduces to `(1,0) + (2,0) = (3,0)`. `translated_model_center_ne_original`
proves the transported centre differs from the original centre by applying
`Prod.fst` and `norm_num`. So the calibration is a genuine nonidentity
translation, not `refl` in disguise, and it works for every `k`.

`evidence/consumer.lean` is this reviewer's independently written reader (it is
not the author's `AllOwned.input`). It compiles, in one Lean process, literal
consumers for:

- `F`, `ray`, `center`, `chartDomain`, `tube`, and `range` image formulas;
- a generic arbitrary-index family with `H : M ≃ₜ M`, prescribed
  `q : ι → M`, `hr : ∀ i, (r i).center = H (q i)`, full-domain LF and
  disjointness, concluding restoration of **every** `q i` together with
  full-domain LF/disjointness after `H.symm`;
- full-domain LF for tubes as a supplement;
- `ambientExtend` equality (explicitly treated as reused old geometry);
- the translating model centre `(3,0)` and its difference from `(1,0)`;
- a concrete round trip `((r.map T).map T.symm).center = r.center`;
- the inverse norm lemma at `R = S = 1` with `H = refl`, exercising the equality
  case and the exterior-fixation-only hypothesis;
- the generic full-range bound and the literal `5/16 → 1` unit-margin theorem.

## 8. Hidden-premise and provenance checks

The source has no `sorry`, `admit`, `axiom`, `unsafe`, `partial`, or
`implemented_by`; the kernel audit rejects all four safety flags for every
stored/indexed declaration and confirms that the only transitive axioms are
`propext`, `Classical.choice`, `Quot.sound`. The only import is the accepted
old `AnchoredTubeGeometry`; the file does not import or reference any author
target object, DS015 object, or the author's `evidence/objects` prefix.

## 9. Findings and scope

No mathematical or API defect was found in the reviewed 140 lines. The
requirements are met literally: arbitrary ambient homeomorphism, exact whole
chart-domain/tube/range formulas, original-`q` restoration, full-domain
LF/disjointness, and the inverse norm bound under only `R ≤ S` plus exterior
fixation, including `R = S`. `ambientExtend` equivalence is correctly presented
as reuse of accepted existing geometry.

Scope limits: this review covers transport only. It does **not** produce the
DS012 homeomorphism `H` or DS015 centered radial charts, does not assemble the
global/root family, does not prove the original-hole or Freedman topological
four-dimensional Poincaré statement, and does not claim root integration or
author acceptance.
