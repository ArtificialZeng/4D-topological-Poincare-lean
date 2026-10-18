# Original-center end tubes: bounded construction plan

Status: an explicit mathematical route with separately identified implementation obligations. No new Lean source, compiled result or global family acceptance is claimed here. The immutable first implementation target is `LOCAL_CUSP_SPEC.md`; DeepSeek owns its DS-009 proof. Codex's subsequent radialization/pasting work must be disjoint from that source.

## Exact intended family output and nonvacuity

Write E4=EuclideanSpace ℝ (Fin 4), E3=EuclideanSpace ℝ (Fin 3), and P={x:E4 | x≠0}. A clean first countable statement takes an injective sequence of original centers q:ℕ→P with

```text
∀ n, ‖q n‖ < 1/4;
∀ ε>0, {n | ε ≤ ‖q n‖} is finite.
```

It should actually produce R:ℕ→RegularRayChart P 3 with

```text
∀ n, (R n).center = q n;
pairwise disjoint whole chart domains range (R n).F;
LocallyFinite (fun n => range (R n).F);
∀ n, range (R n).F ⊆ {x:P | ‖x.val‖ < 15/16}.
```

This is stronger than the tube-only disjointness/local finiteness consumed by `exists_rayTubeChartFamily_of_regular`, and is sufficient for the chart-domain condition in the inspected flat-family consumer. It is a proposed conclusion, never a supplied family certificate. The finite-index variant uses finite induction; an arbitrary countable family must first be genuinely enumerated, without inventing extra original centers.

The hypotheses have an actual nonvacuous test: fix a unit coordinate vector e₀ and take qₙ=2^{-(n+3)}e₀. These are distinct nonzero centers converging to 0, all on the **same** positive radial direction. The construction must handle this family; assuming that the original directions are already distinct would miss this input. The local cusp also has a rapidly narrowing concrete test, E=E3, c=λ=1 and w(t)=exp(-t²), for which both longitudinal and transverse escape still force height to infinity. Neither test is compiled here.

The finite-threshold hypothesis is essential to this route's local-finiteness argument: local finiteness in P alone does not imply it. It must come from the original compact-manifold puncture/end argument, or be explicitly stated for this Euclidean tail. No claim is made for arbitrary locally finite families escaping toward an outer end as well.

## 1. Move the original centers a controlled distance

The original singleton family {qₙ} is pairwise disjoint, closed and locally finite in P. To verify local finiteness at x≠0, take a neighborhood on which the norm is greater than ‖x‖/2 and use the finite-threshold hypothesis.

Apply the frozen DS003 theorem `DisjointCorridors.exists_locallyFinite_disjoint_open_thickenings` to these singletons, with prescribed open neighborhoods B(qₙ,‖qₙ‖/4), interpreted in P. It produces locally finite open Uₙ with disjoint closures and closure(Uₙ) inside the prescribed balls. This is a genuine accepted corridor producer; it does not itself give the point moves or tube charts.

Choose a smaller Euclidean open ball Wₙ about qₙ with compact closure contained in Uₙ. Since P is open in E4, this is an ordinary ball in E4 avoiding 0. Use the actual source theorem `DifferentialGeometry.Topology.PiecewiseLinear.exists_isPLHomeomorphOn_small_point_move` from AmbientPointMove.lean:17. It gives δₙ>0 such that every point sufficiently close to qₙ can be reached by an ambient E4 homeomorphism hₙ fixed outside Wₙ. Its extra PL conclusion can be discarded; this applies in Euclidean coordinates and does not assume a global PL structure on the original manifold.

At stage n choose q'ₙ in that δₙ-ball and in Wₙ, avoiding the finitely many real lines span(q'ⱼ), j<n. A finite union of proper lines cannot fill this open neighborhood in E4. Precise existing building blocks are: finite-dimensional submodules are closed; a submodule with nonempty interior is the whole space; and finite intersections of open dense complements are dense. Establish that each span(q'ⱼ) is proper using its dimension ≤1 versus dim(E4)=4. Then meet the resulting dense set with the specified nonempty open ball. This is a finite avoidance argument at each stage, followed by ordinary recursion and choice; no countable union avoidance theorem is being assumed.

Record hₙ(qₙ)=q'ₙ and its outside-Wₙ fixing equation. Since q'ₙ∈B(qₙ,‖qₙ‖/4),

```text
0 < ‖q'ₙ‖ < (5/4)‖qₙ‖ < 5/16,
q'ₙ and q'ⱼ are not collinear when n≠j.
```

The same finite-threshold property follows for q'ₙ. The lower bound also follows from Wₙ avoiding 0. All choices remain tied to the original qₙ.

## 2. Paste the actual moves on P

Each hₙ fixes 0, so it restricts to a homeomorphism of P. A homeomorphism fixed outside Wₙ preserves Wₙ setwise: otherwise injectivity conflicts with its fixing the alleged outside image. Consequently it preserves closure(Wₙ) and fixes its boundary.

Use the closed cover indexed by ℕ plus one extra index:

```text
Tₙ = closure_P(Wₙ),
T* = P \ ⋃ₙ Wₙ.
```

It is a locally finite closed cover: closure local finiteness follows from that of Uₙ, and adding one piece preserves it. The Tₙ are mutually disjoint. Use hₙ restricted to Tₙ and identity on T*. Intersections with T* are boundary points fixed by hₙ; the overlaps are therefore mapped **exactly onto themselves**, not merely with agreement of forward values.

The frozen `AnchoredTubeGeometry.homeomorph_of_locallyFinite_cover_glue` (line160) then produces an actual H:P≃ₜP with H(qₙ)=q'ₙ, fixing the complement of ⋃Wₙ. Its required exact-overlap condition is explicitly supplied above. Pasting takes place on P; no locally finite cover at the deleted 0 is asserted. No infinite composition or convergence theorem is required.

All Wₙ lie in B(0,5/16), so H is identity outside that ball and preserves every larger centered ball setwise. This will retain the uniform outer-end margin after pulling charts back.

## 3. Select disjoint radial corridors

For each moved center take the extended stem

```text
Lₙ = {t • q'ₙ | 0<t≤2} ⊂ P.
```

It is closed in P: it is a compact segment with its endpoint 0 removed, viewed in P. The distinct lines make the stems pairwise disjoint. The bound ‖x‖≤2‖q'ₙ‖ on Lₙ and the finite-threshold property prove local finiteness in P. The factor 2 matters: the RegularRayChart center occurs at source (1,0), inside the closed halfspace, so the chart needs some stem beyond the center toward the outer end.

Apply DS003 a second time, now to Lₙ and the prescribed open sets

```text
Vₙ = {x:P | ‖x.val‖ < 3‖q'ₙ‖}.
```

It produces open Oₙ containing Lₙ, with disjoint closures and a locally finite family, all inside Vₙ. Because 3‖q'ₙ‖<15/16, every resulting full chart can be confined to a common smaller end. DS003 applies to the literal closed stem sets; no tubular-neighborhood theorem is an input.

## 4. Build the whole proper cusp in each corridor

Let I be unit-radius inversion on P. Choose a continuous linear equivalence L:ℝ×E3≃L[ℝ]E4 with L(1,0)=I(q'ₙ), using finite-dimensional basis extension. No isometry or product-norm identification is needed. Since I(q'ₙ)≠0, the basis-extension problem is nondegenerate. The coordinate map J=L⁻¹∘I sends the extended stem to the uniform half-axis {(t,0):t≥1/2}.

The inverse-coordinate corridor V=J(Oₙ) is open in the full product, avoids 0, and contains that half-axis. As in `LOCAL_CUSP_SPEC.md`, choose

```text
c = 3/4,
λ = 1/(4 exp(1)),
w(t) = min(1, (1/2) infDist((max(c,t),0), Vᶜ)).
```

The given open corridor actually produces positive continuous w. The DS009 cusp G has full image in V, proper closed-halfspace restriction and G(1,0)=(1,0). Then

```text
Fₙ = I ∘ L ∘ G : ℝ×E3 → P
```

is an actual full open embedding, has genuine whole-halfspace properness, takes (1,0) to q'ₙ, and has full range inside Oₙ. Define ray(t)=Fₙ(1+t,0); this proves the required axis field by construction. Subtype transports and preservation of properness must be formally checked, rather than assumed from properness of just this ray.

## 5. Return to every original center and the original puncture

Use `RegularRayChart.ambientExtend` with H⁻¹. This postcomposes Fₙ and the ray by H⁻¹, preserves open embedding and properHalf, and produces center H⁻¹(q'ₙ)=qₙ. Whole tubes and full chart domains are inverse images under one common homeomorphism; disjointness and local finiteness follow from the Oₙ family. Because H preserves B(0,15/16), all full chart domains stay inside it. This step retains the original centers; it does not silently replace them by q'ₙ.

To use the charts inside an actual puncture of a compact manifold, identify a punctured unit coordinate ball with the chosen end. An arbitrary open embedding of that end into the original puncture does **not** automatically preserve properness. Here the common radius 15/16 supplies the needed margin: the punctured closed ball of that radius maps to a closed subset of the original puncture, since its unpunctured image is compact and contains the deleted point. Factor through this closed subset, use its homeomorphism with the coordinate subset, then its closed-embedding inclusion. This proves properness in the original puncture and prevents escape toward an artificial outer chart boundary. This transport is a remaining exact formal bridge, not a field to assume.

## Existing source versus new obligations

| Step | Exact existing source/API | New work still required |
|---|---|---|
| Singleton and stem corridors | Frozen DS003, theorem at line34 | Establish the literal families' closedness, local finiteness and prescribed-neighborhood containment |
| Nearby point moves | Reference AmbientPointMove.lean:17, Euclidean hypotheses | Pair its actual dependencies/gate before formal reuse; extract homeomorphism and retain fixing |
| Finite direction avoidance | `Submodule.closed_of_finiteDimensional`, `Submodule.eq_top_of_nonempty_interior'`, `Dense.inter_of_isOpen_right` | Finite-line lemma and recursive choices tied to δₙ and original qₙ |
| Global H | Frozen AnchoredTubeGeometry.lean:160 closed-cover glue | Restrict maps to P/pieces; verify exact overlaps, cover and local finiteness |
| Coordinate basis and inversion | Standard finite-dimensional basis extension; source inversion identities/continuity | Literal L(1,0)=I(q'ₙ), punctured subtype homeomorphisms |
| Proper cusp | **DS-009 is a new assigned proof**, not accepted by this plan | Exact formula, open embedding and whole-halfspace properness |
| Width production | Exact infDist continuity/positivity APIs | Given-open-corridor construction and range inclusion |
| Regular chart / original centers | Frozen RegularRayChart definition and ambientExtend | Package all actual fields and prove family conclusions |
| Original-manifold transport | Compact inner chart ball and closed inclusion | Prove properness in the original puncture, not merely the end |

The existing Euclidean point-move source is reference material, not newly audited by this plan. An eventual formal gate must bind its actual source/object closure and credit it. This table does not promote references or outlined arguments to accepted theorems.

## Finite exceptional holes and the exact source boundary

Lashof pp307–309 starts from the original omitted centers, chooses new proper paths, then new disjoint normal tubes containing small disks about those centers; the simultaneous omission uses local finiteness in the original working manifold. The construction above addresses original **centers** in a clean Euclidean tail. It does not claim to thicken arbitrary prescribed paths, nor to contain every already fixed omitted ball.

For a fixed finite union A of compact exceptional holes in the puncture, a sufficiently small chart neighborhood of the deleted point misses A: its image in the compact Hausdorff original manifold is a compact set avoiding that point. Only finitely many tail centers/whole holes lie outside that smaller neighborhood. However, declaring all of these new exceptions protected enlarges A; the enlarged finite family can meet the selected end. The compactness lemma by itself has not proved a stable partition with a round end disjoint from all newly exceptional whole holes. Do not promote this iterative suggestion to a relative tube construction.

The explicit radial corridor procedure works relative to A when the selected extended stems and their neighborhoods already lie in the complement of A. Original-center local finiteness alone does not establish that geometric condition for a prescribed finite obstacle. A clean-end partition with the requisite relative control, or a separate actual finite-obstacle construction, is still needed for the frozen `END_TAIL_TARGET` application. This is a missing producer, not an impossibility assertion.

Each produced regular chart gives a derived omitted disk with the original center in its interior. If the chart-handle stage permits choosing holes after these charts, select sufficiently small holes inside those interiors. The formal stage must establish that its actual punctured extensions and formal comparisons work for that choice—for example, a theorem allowing any prescribed neighborhood of each original center. If the omitted holes are already fixed, shrinking them enlarges the domain of the partial realization by annuli; the existing map has not thereby been extended over those annuli. No inspected statement licenses that change merely by set inclusion.

Even after this family is supplied, exposing the actual outside-tube fixing equation, the original-hole containment or choice theorem, finite exceptional omission/relative control, and the actual S2 realization/differential comparison remain separate. This plan does not close the original smoothing or Freedman target.
