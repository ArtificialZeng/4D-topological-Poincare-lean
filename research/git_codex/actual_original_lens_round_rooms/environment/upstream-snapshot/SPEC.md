# Original lens to the standard marked outside: exact next producer

**SPEC_READY, not a proved theorem.** This bounded source audit found an explicit route that avoids the missing general orientation-coherence theorem for arbitrary planar homeomorphisms. The proposed next C4 proof is a finite-room adaptation of the actual polynomial lens, retaining its original lower/upper boundary parameter. No Lean source was written or compiled here. No active author source was changed. The full original theorem remains incomplete.

The raw producer should accept only a finite injective configuration of actual interior lens points and a positive radius ceiling. It must construct the disk homeomorphism and the common round-room radius internally. In particular, do not assume a successful room map, an arbitrary lens diffeomorphism, or a desired orientation equation.

## What the original source really supplies

`WholeCollarTarget.lean:19` defines

```
lens = {(x,y) | 0 ≤ x ≤ 1, 0 ≤ y ≤ x(1-x)}.
lensDiam(t) = (t,0), lensUpper(t) = (t,t(1-t)).
```

`SourceCoordinates.lean:11` fixes `planeCoordinates = Complex.equivRealProdCLM`; thus the SAME complex source is `S₀ := planeCoordinates ⁻¹' lens`, with the literal real/imaginary coordinates above. This is a concrete disk with two corners, not an arbitrary compact contractible set. `BoundaryComparison e` (`WholeCollarTarget.lean:95`) sends the lower edge to the upper semicircle and the upper edge to the lower semicircle, retaining `circleTime` at every parameter, including 0 and 1.

C3 `WholeBoundarySectionConsumers.lean:58,72` already constructs `sourceLensHomeo : S₀ ≃ₜ Lens` and `sameSourceDiskHomeo e`. The original A/D consumer `PlumbingPastingOriginalConsumer.lean:34` retains the same selected `e`, filling, beta, packet and source. It does not assert that this selected `e` is differentiable. No such assertion is needed for the route below.

There is a stronger **actual existing supplier** than an arbitrary homeomorphism: `CollarFillingInsertion.comparison_with_square` (`LensBoundaryFacts.lean:12`) internally produces `e₀ : Lens ≃ₜ ClosedDisk` with `BoundaryComparison e₀` and

```
e₀ (squareLens(t,v)) = squareDisk(t,v),
squareLens(t,v) = (t,v*t*(1-t)),
squareDisk(t,v) = (2*t-1) + i*(1-2*v)*sqrt(1-(2*t-1)^2).
```

Its producer is `WholeWhitneyCollar.exists_lens_disk_comparison` (`LensSourceComparison.lean:173`), a genuine compact quotient descent; it takes no successful disk map as input. This source is pinned, not reconstructed from the report.

## The small new analytic leaf

On the open strip `0 < x < 1`, put `q=x*(1-x)>0`. The square equation gives the explicit function

```
F(x+iy) = (2*x-1) + i*(2*sqrt(q) - 4*y/sqrt(q)).
```

The required new lemma is an actual `PartialDiffeomorph` from the strip `0<Re z<1` to `-1<Re w<1`, whose forward map is F. Its inverse has

```
x=(Re w+1)/2,
y=(q/2)*(1-Im w/(2*sqrt(q))).
```

Prove the formulas, inverse laws, C∞ smoothness on the two open strips, and the exact derivative matrix. In real/imaginary coordinates it has first row `(2,0)` and lower-right entry `-4/sqrt(q)`, hence

```
det D F(z) = -8/sqrt(q) < 0.
det D(R*F)(z) = -8*R^2/sqrt(q) < 0  (R>0).
```

These are derived algebraic formulas proposed for formalization, not declarations already proved by this audit. Smoothness follows locally from `q>0` and the ordinary sqrt/division rules. On the actual lens interior this F equals `e₀` by the retained square equation; it maps the lens interior to the open unit disk. No smoothness is needed or claimed at the two vertices. `LensBoundaryFacts.lens_frontier_iff` at line37 supplies the actual strict interior inequalities after excluding the frontier.

The sign is useful: a boundary-retaining map must use one common **conjugation** in the local reflected coordinates. Do not demand positive translation germs while fixing the original boundary map. The required local formula below is `center + scale * star u`; it has the actual negative sign dictated by F.

## Full proposed raw signature for C4

Suggested NEW proof scope: `actual_original_lens_round_rooms`. Freeze the following contract before proof. The displayed Lean is a signature template, not a checked declaration. Use the existing names from `WholeWhitneyCollar`, `ActualWhitneyCircle`, `ActualCollarImmersionBridge`, `ActualWholeWhitneyBoundarySection`; `S₀` is definitionally `complexLens`. Let `A₀ := GlobalSelfPlumbing.portRadius = 1/4`, `R := FiniteKinkPorts.outerRadius n`.

```lean
∀ (n : ℕ) (p : FiniteKinkPorts.Label n → ℂ),
  Function.Injective p →
  (∀ l, p l ∈ interior complexLens) →
  ∀ (amax : ℝ), 0 < amax →
  ∃ (a : ℝ), 0 < a ∧ a < min amax GlobalSelfPlumbing.portRadius ∧
  ∃ (hroom : ∀ l, Metric.closedBall (p l) a ⊆ interior complexLens),
  ∃ h : complexLens ≃ₜ ↥(Metric.closedBall (0 : ℂ)
      (FiniteKinkPorts.outerRadius n)),
    Pairwise (fun l k => Disjoint (Metric.closedBall (p l) a)
      (Metric.closedBall (p k) a)) ∧
    (∀ t : unitInterval,
      (h (sourceLensHomeo.symm (lensDiam t))).val =
        (FiniteKinkPorts.outerRadius n) • (semicirclePoint t true).val) ∧
    (∀ t : unitInterval,
      (h (sourceLensHomeo.symm (lensUpper t))).val =
        (FiniteKinkPorts.outerRadius n) • (semicirclePoint t false).val) ∧
    (∀ (l : FiniteKinkPorts.Label n) (u : ℂ) (hu : ‖u‖ ≤ a),
      (h ⟨p l + u, interior_subset (hroom l (by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hu))⟩).val =
        FiniteKinkPorts.center l +
          (GlobalSelfPlumbing.portRadius / a) • star u)
```

This raw target contains **no input homeomorphism at all**. Its final corollary for ANY already-selected `e` satisfying `BoundaryComparison e` must prove

```
(h z).val = R • (sameSourceDiskHomeo e z).val
```

for every `z : complexLens` on its whole frontier. Two boundary comparisons agree there because each original branch and time specifies a unique circle point. `ActualWhitneyCircle.circle_eq_of_time_and_side` (`WhitneyCircleGeometry.lean:50`) is the existing uniqueness API; handle nonpositive imaginary parts including the endpoints with the circle coordinate equation. `LensBoundaryFacts.frontier_lens_edges` at line83 covers every frontier point. Consequently the new map retains the SAME selected e's boundary parameter without claiming interior equality to e. The raw lower/upper equations include both vertices. For `n=0`, use the scaled e₀ directly and any positive a below the ceiling; no finite minimum or nonempty-family assumption is permitted.

## Construction from existing producers, without an orientation theorem for arbitrary e

1. Obtain e₀ and its square equation internally. Let `h₀=R*e₀` in complex coordinates. Let `q_l=h₀(p_l)`. Derive distinctness and membership in `ball 0 R` from the actual formulas/homeomorphism and interior hypotheses.
2. Choose pairwise disjoint small open round neighborhoods V_l of q_l, all within `ball 0 R`. The new strip partial diffeomorphism gives actual charts `φ₀,l(u)=R*F(p_l+u)`. Compare with `φ₁,l(u)=q_l+star u`. Both have negative determinant, so their determinant product is positive by the computed formula. Choose sufficiently small source closed balls whose images under BOTH charts lie in V_l. Their centers coincide, so the segment condition is constant.
3. Apply existing DG `DifferentialGeometry.Topology.Manifold.exists_isotopy_eqOn_closedBall_of_partialDiffeomorphs_of_subset_of_radius` (`ManifoldIsotopyExtension.lean:45–62`) separately on those disjoint V_l. It outputs a smooth endpoint and compact support inside V_l, and proves the actual entire-ball equation `J 1 (φ₀ u)=φ₁ u`. Compose the finitely many endpoints. Disjoint supports protect all other local formulas and the outer boundary. This corrects h₀ to an exact reflected translation on a neighborhood of every ORIGINAL p_l. It does not require h₀ globally smooth.
4. Reuse the already proved `ActualFiniteRoundRoomTransport.finiteRoundRoomTransportTarget_holds` (`RoundTransportRadius.lean:58`, author `c2bb11a54`) on `q_l → FiniteKinkPorts.center l`, reindexing `Label n` by `Fin (2*n)`. Its endpoint is exactly a translation on smaller round rooms and fixes a neighborhood of the entire outer circle (`actual_round_room_trace_consumer`, `RoundTransportTrace.lean:29`). Compose AFTER step3 and shrink the source radius to retain both exact germs. This avoids needing to prove the finite transport's derivative sign: its actual translation equation is sufficient.
5. Pick one positive a below all those germ radii, all original source-room separations, amax, and 1/4. In disjoint standard neighborhoods `ball (center l) (1/2)`, apply the same existing isotopy theorem to `u ↦ center l+u` and `u ↦ center l+(A₀/a)•u`, on `closedBall 0 a`. Both determinants are positive, their images have radii a and 1/4, and their centers coincide. Their compact supports stay in the standard neighborhoods. Their finite composition expands the reflected source rooms to the literal standard port radius. The standard separation `2≤dist(center l,center k)` and `norm_center_le` are already proved at `FiniteKinkPorts.lean:23,30`.

DG's isotopy theorem uses `EuclideanSpace ℝ (Fin 2)`, not the sup-norm product `ℝ×ℝ`. Use the actual linear isometry `Complex.orthonormalBasisOneI.repr` (Mathlib `Analysis/InnerProductSpace/PiL2.lean:853–866`) and transport both charts. This preserves the round balls and the determinant sign under conjugacy. Do not silently identify the sup-norm product with the Euclidean norm.

The missing proof is therefore the explicit strip calculation plus finite disjoint-support assembly and boundary uniqueness. No missing Schoenflies classification theorem was found necessary for this route. Existing generic `PlanarGermIsotopy.exists_isotopy_linearizing_germ_in_ball` returns identity OR reflection separately, and `FiniteDiskReplacement` smooths a supplied homeomorphism; neither alone establishes the desired finite common boundary-compatible choice. The explicit F above avoids those input gaps.

## Exact downstream same-G consumer and radial seam

For SAME original normalized G on S₀, choose an enumeration `ι : P.representatives ≃ Fin n`; set `p(k,b)=ActualPlumbingCutPresentation.center (ι.symm k,b)`. Original `source_interior_radius` and `actual_source_disjoint` (`OriginalCutDefinitions.lean:64,72`) supply the interior and injectivity hypotheses from actual G. For the interior proof before choosing the final a, use the auxiliary genuine radius G.delta/2 (or the original G.source_interior field); this does not select the final cut radius. Invoke the new producer with `amax=G.delta`, obtaining an actual cut radius a. Then `ActualCutRadiusStrictBridge.strictCutAtRadiusTarget_holds` chooses r AFTER a, with `0<r/2<a`, actual confinement and the SAME-H `RealizedCut`. Its empty-packet case is already proved; no radius is inferred from vacuous confinement.

Root's actual two-radius map ψ sends `b=r/2 → B₀=1/8` and `a → A₀=1/4`. The inspected public `TwoRadiusTarget` exports the two closed-ball images, conjugation commutation, and linearity on the inner ball. To match the outer seam using the simple closed-pasting route, one additional **producer corollary** is required from its actual radial formula:

```
∀ u, ‖u‖=a → ψ u=(A₀/a) • u.
```

This is not implied by the two set-image identities and conjugation commutation alone. Root was notified; no source was edited here. The radial source pins record a read-only observation of the active candidate, not a fresh gate or sealing claim. Preserve the existing frozen radial target and add the derived corollary/stronger consumer. The present C4 raw lens-room target can be proved independently of that corollary.

With this actual corollary, let `k(v)=ψ((a/A₀)•v)`. It is a plane homeomorphism, maps the closed A₀-ball to itself, and equals identity on its frontier. DG `Homeomorph.exists_pasting_of_image_eq` (`ClosedPasting.lean:14`) pastes it inside that ball and identity outside. Translate this same patch to every standard center and compose the disjoint patches. Applied to h, the resulting hψ satisfies

```
hψ(p_l+u)=center l+ψ(star u),   ‖u‖≤a,
hψ(z)=R*sameSourceDiskHomeo(e)(z)   on the WHOLE original frontier.
```

Use `χ := ψ ∘ star` in BOTH base and normal variables. This χ fixes zero, has the two required closed-ball images, and commutes with conjugation; `(χ,χ)` commutes with both literal signed swaps. Thus instantiate CLI1's local signed-quotient theorem with χ, not unmodified ψ. No new plumbing-sign change is asserted.

The outside map is now the literal `(z,w) ↦ (hψ(z),χ(w))`, restricting to

```
OriginalCutDefinitions.Outside G a r ≃ₜ FiniteKinkPorts.Outside n.
```

The closed-room equations and homeomorphism's interior transport give the exact open-hole complement equivalence. Its full trace parameter is `(i,side,u,w) ↦ (ι i,side,χ(u),χ(w))`. Combine this outside map with CLI1's local equivalences by the existing adjunction-homeomorphism API, after proving both complete trace squares. Every normal-disk parameter, including its rim, remains present.

For the SAME originally selected e and `xθ=((sameSourceDiskHomeo e).symm θ).val`, the final full outer-mark law is

```
Jstd (FiniteKinkPlumbing.outerMark sign (R*θ, χ(w))) = G.H(xθ,w).
```

The conjugation in χ is an explicit normal parameter change. It must not be erased in a later attaching-framing comparison. The known corrected Casson mark still contains its full `markingTwist`; neither this source relocation nor a center-loop equality proves raw and corrected solid-torus maps equal. No filled finite pair, global shrinking, zero framing obstruction, DET or cancellation follows from this specification.

## Deliverable boundary

C4 can start with the raw lens-room signature above, no new global source-success premise. First compile/freeze it, prove the explicit strip CP1 and full finite-room producer, then a SAME-e/SAME-G exact consumer. This audit did not add a wrapper module or a theorem count. The actual outstanding obligations are identified by formulas and existing APIs; the original model comparison remains open until these proofs and both trace squares compile.
