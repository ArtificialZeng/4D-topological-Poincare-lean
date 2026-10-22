# DS task: SAME original outside to the standard finite outside

**SPEC_READY, no new theorem compiled.** Suggested exclusive proof scope: `actual_original_outside_comparison`. This supersedes dispatch of the finite interior radial-patch spec: **do not build that patch**. The actual outside and trace need only root's already-proved pointwise outer-sphere law. C4 owns the lens-room producer; C1 owns the later whole adjunction comparison. This task supplies their missing outside component and the exact common trace homeomorphism.

The current C1 `LocalSignedFinite.lean:14`, `finiteLocalSignedTarget_holds`, produces only `LocalPieces G a r ≃ₜ FiniteKinkPlumbing.LocalPatches sign` and the localPort equation. It does not produce an outside homeomorphism. Its existing `setTransport` and `sphereTransport` are directly reusable here; do not redo the local quotient.

## Literal types and minimal data

Open the namespaces already used by `OriginalCutDefinitions.lean` and add `ActualWholeWhitneyBoundarySection`, `WholeWhitneyCollar`, `ActualWhitneyCircle`, `ActualCollarImmersionBridge`, `ActualLocalSignedQuotient`. Fix

```
S₀ := complexLens = planeCoordinates ⁻¹' lens,
A₀ := GlobalSelfPlumbing.portRadius = 1/4,
B₀ := GlobalSelfPlumbing.normalRadius = 1/8,
R := FiniteKinkPorts.outerRadius n = 4*(n+1).
```

The exact raw transport telescope is:

```lean
∀ (X : Type) [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  (d : ℂ → X) (P : IsolatedDoublePointPacket d complexLens)
  (G : CompatiblePlumbingData d complexLens P)
  (n : ℕ) (κ : P.representatives ≃ Fin n)
  (a r : ℝ) (ha : CutRadius G a) (hr : 0 < r) (hra : r/2 < a)
  (h : complexLens ≃ₜ ↥(Metric.closedBall (0 : ℂ)
    (FiniteKinkPorts.outerRadius n)))
  (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
  (ψ : ℂ ≃ₜ ℂ),
  -- the actual h/ψ equations listed below imply the output below
  ...
```

This is an interface template; the author must elaborate and freeze the fully expanded target before proof. Here h is a genuine **intermediate supplier**, not the final result being assumed: C4's current literal `originalLensRoundRoomsTarget` constructs it without any homeomorphism input. The final original A/D composition will consume that producer internally. There is no outside-success, hole-membership equivalence, or trace-success assumption.

Required h equations are EXACTLY C4's actual target outputs, reindexed by κ:

1. For every t:unitInterval,
   `(h (sourceLensHomeo.symm (lensDiam t))).val = R • (semicirclePoint t true).val`.
2. For every t:unitInterval,
   `(h (sourceLensHomeo.symm (lensUpper t))).val = R • (semicirclePoint t false).val`.
3. For every i, side, u with ‖u‖≤a,
   `(h ⟨center (i,side)+u, ...⟩).val = FiniteKinkPorts.center (κ i,side) + (A₀/a) • star u`.

The source membership proof in (3) comes from `interior_subset (source_interior_radius G ha (i,side) ...)`, at `OriginalCutDefinitions.lean:63`; no extra room-membership certificate is necessary. To match C4, its input family is `p(k,side)=center(κ.symm k,side)`. The subtype proof choice is immaterial.

Required ψ equations come from the SAME witness of `TwoRadiusRadial.exists_original_plumbing_radial_with_boundary` (`TwoRadiusBoundary.lean:96`): zero fixed; closed a-ball image equals closed A₀-ball; closed r/2-ball image equals closed B₀-ball; ψ commutes with conjugation; pointwise `‖u‖=a → ψ u=(A₀/a)•u`. The supplier also exports inner-ball linearity; retain it in the root raw consumer but it is unnecessary for this transport proof.

No canonical transition, sign function, compactness/contractibility theorem for a generic S, or ambient orientation is required by the outside lemma. Those inputs belong to other components. Keep the explicit original manifold instances to avoid accidental target-telescope capture changes.

## Exact existing definitions

`ActualPlumbingCutPresentation` (`OriginalCutDefinitions.lean:26–56,104,125`):

```
Label P = P.representatives × Bool
center = ActualGlobalPlumbingPasting.branchCenter
OutsideBase G a = {z : S₀ | ∀ l : Label P, a ≤ dist z.val (center l)}
Outside G a r = OutsideBase G a × closedBall (0:ℂ) (r/2)
Trace P a r = Σ l : Label P, sphere (0:ℂ) a × closedBall (0:ℂ) (r/2)
outsidePort G ha ⟨l,(u,w)⟩ = ((center l+u.val, membership), w)
originalBoundaryOutside G ha p hp : Outside G a r
```

`FiniteKinkPorts` (`FiniteKinkPorts.lean:55–59,101,160`):

```
outsideBase n = closedBall 0 R \ ⋃ l : Label n, ball (center l) A₀
Base n = ↥(outsideBase n)
Outside n = Base n × closedBall (0:ℂ) B₀
Trace n = Σ l : Label n, GlobalSelfPlumbing.Torus
OuterTorus n = sphere (0:ℂ) R × closedBall (0:ℂ) B₀
outsidePort ⟨l,(v,z)⟩ = ((center l+v.val, membership), z)
outerMark (v,z) = ((v.val, membership), z)
```

The standard `FiniteKinkPlumbing.outerMark sign` is a DIFFERENT map into the glued quotient: it is `outsideInclusion sign ∘ FiniteKinkPorts.outerMark` (`FiniteKinkQuotient.lean:92`). DS should prove the outside-level marking law below. C1 will carry it through the actual adjunction comparison; do not claim that quotient map already exists.

## Required outputs and full trace equations

Define the actual homeomorphism `χ := Complex.conjCLE.toHomeomorph.trans ψ`, so its value is literally `χ z = ψ (star z)`. Prove its zero, two closed-ball images, and conjugation commutation from the actual ψ facts. Use this SAME χ in both coordinates and in C1's later local theorem.

Construct

```
O : Outside G a r ≃ₜ FiniteKinkPorts.Outside n,
T : Trace P a r ≃ₜ FiniteKinkPorts.Trace n.
```

Export literal whole-domain formulas, not merely existence:

```
(O p).1.val = (h p.1.val).val,
(O p).2.val = χ p.2.val,
T ⟨(i,side),(u,w)⟩ =
  ⟨(κ i,side),
    (sphereTransport χ a A₀ hχA u,
     setTransport χ (closedBall 0 (r/2)) (closedBall 0 B₀) hχB w)⟩.
```

`hχA` and `hχB` must be proved, not inputs. C1 `LocalSignedRadial.lean:21,33` gives exactly those transport APIs. The trace homeomorphism can use `IsHomeomorph.sigmaMap` with the label bijection `(i,side)↦(κ i,side)` and the product of the two fiber homeomorphisms. C1 already uses that API in `LocalSignedFinite.lean:24`.

Prove the unified full-port equation

```lean
∀ (i : P.representatives) (side : Bool)
  (u : Metric.sphere (0 : ℂ) a)
  (w : Metric.closedBall (0 : ℂ) (r/2)),
  O (outsidePort G ha (⟨(i,side),(u,w)⟩ : Trace P a r)) =
    FiniteKinkPorts.outsidePort (T ⟨(i,side),(u,w)⟩)
```

Also expose its `side=false` and `side=true` corollaries as the TWO original branch equations. These include every normal parameter with norm ≤r/2, including the normal rim; no open-disk restriction. Their proof uses C4's room equation at ‖u‖=a and root's literal `ψ(star u)=(A₀/a)•star u`. No finite interior patch is needed.

C1's already-proved local square, instantiated with χ and the same κ, is

```
L (localPort G ha t) = FiniteKinkPlumbing.localPorts sign (T t).
```

DS supplies T with that literal coordinate formula so the two squares match. DS should not re-prove the local square or construct the full adjunction homeomorphism.

## Proof of the genuine outside equivalence

The one meaningful new membership lemma is, for z:S₀ and every original label l=(i,side),

```
dist (h z).val (FiniteKinkPorts.center (κ i,side)) < A₀
  ↔ dist z.val (center l) < a.
```

For a source point in the open room, set u=z−center l and apply the actual closed-room equation; its output distance is `(A₀/a)*‖u‖`. Conversely, if v=(h z).val−standardCenter has norm <A₀, set `u=(a/A₀)•star v`. Then ‖u‖<a, so the genuine source room gives z'=center l+u∈S₀. The room equation implies h z'=h z, and h.injective gives z'=z. This uses no assumed interior-image law or successful outside certificate.

Negate the equivalence and quantify over the actual label equivalence κ×Bool to get the outside predicate equivalence. Restrict h accordingly, then combine with the actual normal-disk restriction of χ. The original OutsideBase is a nested subtype of S₀ whereas standard Base is a single subtype of ℂ: either construct the forward/inverse maps explicitly with continuous subtype maps, or add the elementary subtype-flattening equivalence. Do not claim these nested types are definitionally equal. Export the literal O formula above after flattening.

No nonempty representative assumption is permitted. At n=0 the predicate is vacuous and O is the actual h×normal restriction; T is the empty trace equivalence.

## SAME selected e and entire outer solid-torus law

For θ:Circle and w:closedBall 0 (r/2), let

```
xθ := (sameSourceDiskHomeo e).symm ⟨θ.val, sphere_subset_closedBall θ.property⟩ : S₀,
pθw := ((xθ.val,w.val), membership) : CompactParameters S₀ r,
Ω(θ,w) := (⟨R•θ.val, norm proof⟩,
           setTransport χ _ _ hχB w) : FiniteKinkPorts.OuterTorus n.
```

Derive `hpθ : xθ.val∈frontier S₀` from the existing `comparison_inverse_frontier e he θ` (`WholeBoundarySectionConsumers.lean:34`) and the actual `planeCoordinates` homeomorphism. Derive `(h xθ).val=R•θ.val` from h's two complete edge equations and `BoundaryComparison e`, using `frontier_lens_edges`/`circle_eq_of_time_and_side`. This must be a theorem output, not a supplied outer-trace hypothesis. The endpoints are covered by the same actual boundary equations.

The precise full marking law is

```
O (originalBoundaryOutside G ha pθw hpθ) =
  FiniteKinkPorts.outerMark (Ω(θ,w)).
```

Include an expanded exact consumer for ALL θ and ALL closed normal-disk w. It retains the SAME selected e, not a newly chosen disk parameterization. Normal conjugation remains visible in χ(w).

For the later root realization, this equality and the existing SAME `Rcut : RealizedCut G a r ha` give, without a finite-quotient comparison yet,

```
Rcut.realization (Rcut.cut
  (adjunctionLower (i:=localPort G ha) (outsidePort G ha)
    (O.symm (FiniteKinkPorts.outerMark (Ω(θ,w))))))
  = G.H (xθ.val,w.val).
```

That is an optional immediate consumer of `RealizedCut.frontier`, not a new adjunction-comparison task. C1 subsequently constructs the glued finite-standard model map and transports this already-exact marking law. No raw/corrected Casson twist is erased, and no corrected attaching-framing equality is claimed.

## Acceptance and pins

Freeze the explicit raw telescope and output coordinate laws before proof. Run the normal official435 exact-consumer/all-owned standard3/private/generated safety gate in the new proof scope, preserving failed attempts. Reuse existing sources/objects; no whole-bank rebuild. This document performed no compilation because its task is a bounded source-interface specification. C4's target pin is a read-only observation of an active proof scope, not acceptance of its unfinished theorem. Root/C1 supplier pins are exact source observations; no repeated milestone review is claimed.
