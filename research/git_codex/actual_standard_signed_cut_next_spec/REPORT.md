# Next producer: marked finite round-room transport and signed cut comparison

Status: **SPEC_READY; the proposed new producers are NOT PROVED or compiled by this audit.** This is a bounded source-interface audit, not a new completion claim. No active author source, proof object, compiler environment, or receipt was changed. Exact selected source hashes and declaration locations are recorded in `SPEC.json`.

The smallest immediately assignable proof is **finite point transport with exact translation on smaller output round rooms, compactly supported inside a round disk**. An existing genuine smooth local-translation theorem supplies the difficult local map. There is no need to first build a circular-to-PL library, demand transport of arbitrary prescribed old radii, or assume the desired finite room maps. The subsequent SAME original lens-to-standard-disk adapter and full marked signed quotient comparison remain distinct obligations.

## 1. What is already available, and the exact remaining comparison

Root commit `3e2a1d50e3ae9ad38d8df491de16931bdf849dd9` proves `ActualRealizedPlumbingCut.actualRealizedCutTarget_holds`. It chooses one radius small enough for both the original cut and the SAME `G.H` collision classification. Its output `RealizedCut G a r ha` contains:

* `cut : ActualCutAdjunction G r ha ≃ₜ PrescribedPlumbingQuotient G r`;
* `realization : PrescribedPlumbingQuotient G r → X`, an actual closed embedding;
* `realization (Quotient.mk _ p) = G.H p.val` for **every** `p : CompactParameters S r`;
* exact outside/local generator equations and the entire original frontier equation;
* the SAME zero section `G.H (z,0)=d z`.

Here `CompactParameters S r = S ×ˢ closedBall 0 (r/2)`. The factor `1/2` must survive all transports. The root result already resolves the earlier independent-radius concern in `actual_normalized_packet_spec/REPORT.md`; do not list that concern as an unproved milestone again.

The new intended comparison is an actual homeomorphism

```text
Qstd : ActualCutAdjunction G' r ha ≃ₜ FiniteKinkPlumbing.Space sign
```

with exact formulas on every local generator, every inner trace parameter, and the whole original outer solid torus. `G'` is the SAME normalized packet produced by the separate global-K/frame/compatible-packet work, not a newly selected existential packet. Its canonical transition must already be the literal `KinkyPlumbing.signedSwap (sign i)`. That is a legitimate intermediate supplier output; the final original A/D consumer must internally obtain it, not take a desired-normalization premise.

Then the standard-model realization in the original ambient manifold is

```text
Jstd = R.realization ∘ R.cut ∘ Qstd.symm,
```

where `R : RealizedCut G' a r ha` uses the SAME packet and radii. This gives a closed embedding of the standard finite plumbing into `X`. It does not yet give an open regular neighborhood, an ambient isotopy, or a filled Casson pair.

## 2. The raw source is not automatically a disk

`actualRealizedCutTarget` only asks that `S : Set ℂ` be compact. Even its raw immersion wrapper has a compact contractible source, which does not imply that source is a 2-disk. No generic theorem may silently identify such an `S` with `ClosedDisk`.

The original A/D theorem has additional actual geometry. `RealizedCutADTarget.lean:27` retains `e : Lens ≃ₜ ClosedDisk`, `BoundaryComparison e`, the original `E/W/F/N/B`, and sets the source to the literal `planeCoordinates ⁻¹' lens`. Existing adapters are:

* C3 `WholeBoundarySectionConsumers.lean:58,72`: `sourceLensHomeo` and `sameSourceDiskHomeo e`, from that exact complex source to the SAME lens and disk;
* line 34: `comparison_inverse_frontier e he u`, including both circle endpoints;
* CD `actual_whole_boundary_integer/source/WholeBoundaryParameter.lean:20`: `circleFrontier_surjective e he`, covering the whole actual lens frontier, not just open arcs.

Use these SAME maps. For a reusable topological disk lemma it is acceptable to state an actual disk homeomorphism plus explicit boundary/interior transport facts, provided the original consumer derives them from this lens geometry. Such inputs are geometric source data, not consequences of compactness or contractibility. The `ℂ`/`EuclideanSpace ℝ (Fin 2)` coordinate conversion must remain explicit.

## 3. Immediately runnable leaf: finite round translation germs

The following is a proposed target shape; it has not been elaborated here. It is deliberately independent of plumbing and of any unproved room relocation.

```lean
-- Suggested namespace: Poincare4D.ActualFiniteRoundRoomTransport
-- Standard normed-space manifold instances; all quantifiers explicit in the frozen Prop.
∀ (m : ℕ) (R amax : ℝ), 0 < R → 0 < amax →
  ∀ (p q : Fin m → ℂ), Function.Injective p → Function.Injective q →
  (∀ i, p i ∈ Metric.ball 0 R) → (∀ i, q i ∈ Metric.ball 0 R) →
  ∃ (a : ℝ) (f : ℂ ≃ₘ[ℝ] ℂ) (J : Set ℂ),
    0 < a ∧ a < amax ∧ IsCompact J ∧ J ⊆ Metric.ball 0 R ∧
    Set.EqOn f id Jᶜ ∧ Set.EqOn f.symm id Jᶜ ∧
    (∀ i u, ‖u‖ ≤ a → f (p i + u) = q i + u) ∧
    (∀ i, Metric.closedBall (p i) a ⊆ Metric.ball 0 R) ∧
    (∀ i, Metric.closedBall (q i) a ⊆ Metric.ball 0 R) ∧
    Pairwise (fun i j => Disjoint (Metric.closedBall (p i) a)
      (Metric.closedBall (p j) a)) ∧
    Pairwise (fun i j => Disjoint (Metric.closedBall (q i) a)
      (Metric.closedBall (q j) a))
```

Only the finite configurations and a positive upper bound are raw inputs. The actual output radius is chosen **after** all maps and protected neighborhoods are fixed. The empty configuration is an identity-map case, not a nonempty configuration assumption. No input that a path, isotopy, or transport already succeeds is allowed in this final target.

The exact existing local API is `Diffeomorph.exists_isotopy_translation_in_open`, DG `Topology/Diffeomorph/Translation.lean:75`:

```text
(hK : IsCompact K) (hU : IsOpen U) (v : E)
(htrace : ∀ t ∈ Icc 0 1, ∀ x ∈ K, x + t • v ∈ U)
  ⇒ ∃ H : ℝ → (E ≃ₘ[ℝ] E),
     joint C∞ H and joint C∞ inverse,
     H 0 = id,
     ∀ t ∈ Icc 0 1, ∀ x ∈ K, H t x = x + t • v,
     ...,
     ∃ J, IsCompact J ∧ J ⊆ U ∧
       ∀ t, EqOn (H t) id Jᶜ ∧ EqOn (H t).symm id Jᶜ.
```

Take `K` to be a sufficiently small genuine closed round ball. This is an exact map on the entire ball, not merely its center or derivative. `htrace` is an internal short-segment estimate in an open ball and must be proved. The theorem itself uses the existing compact local-flow extension; no new flow construction is needed.

Two bounded implementation routes are available. Prefer the first if its instance plumbing is easier:

1. Adapt the open-and-closed reachability argument in DG `PiecewiseLinear/AmbientPointMove.lean:41–101` to the stronger predicate “compactly supported smooth diffeomorphism with an eventual exact translation at the starting point.” A small closed ball and the local translation API give local reachability. Inverses and finite compositions preserve exact translation germs. The analogous `ManifoldPointTransport.lean:57` already tracks compact support explicitly, but its conclusion is PL point transport only; it must not be cited as supplying the new smooth round germ.
2. Use finitely many short straight segments along an actual path, with a uniform positive tube radius. Each segment uses the same existing local API. Do not assume a continuous path is already a finite polygonal path with positive clearance; prove the finite subdivision/clearance step.

For finite protected centers, the relevant topology already has a narrow starting API: Mathlib `Analysis/Normed/Module/Connected.lean:45`, `Set.Countable.isPathConnected_compl_of_one_lt_rank`, for complements of countable subsets in real rank greater than one. `Analysis/Normed/Module/Ball/Homeomorph.lean:98,125` gives `Homeomorph.unitBall` and `OpenPartialHomeomorph.univBall`; transporting a finite subset through plane-to-ball coordinates proves finite-punctured-ball connectedness. This adapter needs a proof, but no new planar classification theorem.

Use a finite parking configuration disjoint from both original configurations, then move `p → parking → q`, fixing neighborhoods of all other currently occupied points at every step. This handles cases such as `q i = p j` with `i ≠ j`; a naive move straight to each target while protecting every other source can fail in this case. Compact support inside the complement of protected points implies identity on some neighborhood of each protected point. After the finite composition, intersect the finitely many actual germ neighborhoods and separation bounds to choose `a`. Joint time dependence is optional for this first leaf; the endpoint diffeomorphism with its exact round germs is the required producer.

An immediate exact consumer must prove, for all `i`,

```text
f '' closedBall (p i) a = closedBall (q i) a,
f (p i + u) = q i + u  for u ∈ sphere 0 a,
(f.prodCongr id) (p i + u,w) = (q i + u,w)
```

for every closed normal-disk parameter `w`, and that `f` fixes the entire outer circle (indeed a neighborhood of it). This is the reusable round-room relocation component. It does **not** yet straighten an arbitrary nonlinear source-disk comparison germ.

## 4. Exact remaining original-source adapter and radial compatibility

For the source disk, retain an enumeration `ι : P.representatives ≃ Fin n`. Labels must be `(i,false)` = original left and `(i,true)` = original right. The standard centers are

```text
c(k,b) = 4*k + (if b then -1 else 1),
outerRadius n = 4*(n+1), portRadius = 1/4, normalRadius = 1/8.
```

These are the literal `FiniteKinkPorts` and `GlobalSelfPlumbing` definitions. A same-disk finite translation theorem may first move the images of the original centers under the disk comparison to these standard centers. It still needs an actual adapter that rectifies the comparison on smaller neighborhoods of the original centers, while keeping its prescribed whole boundary map.

DG `OpenPartialHomeomorph.exists_isotopy_linearizing_germ_in_ball` (`Homeomorph/PlanarGermIsotopy.lean:40`) produces compactly supported source corrections and an eventual germ equal to **identity OR planar reflection**. It is applicable after restricting the disk homeomorphism to true interior charts. It does not license choosing identity at every point. A single disk homeomorphism has coherent local orientation, but the relevant uniform identity/reflection conclusion must be proved or supplied by an actual orientation lemma; it is not a raw successful-transport assumption. Alternatively, prove a direct topological disk-with-round-holes extension preserving the given outer boundary map. The newly assigned small round-room leaf should not be burdened with this separate boundary/germ adapter.

For a precise downstream sufficient interface, let `b=r/2`, require internally chosen `0<b<a`, and produce a common plane homeomorphism `ψ` and a base homeomorphism `h : S ≃ₜ closedBall 0 (outerRadius n)` such that:

```text
ψ(0)=0;
ψ '' closedBall 0 b = closedBall 0 (1/8);
ψ '' closedBall 0 a = closedBall 0 (1/4);
ψ (planeTwist σ z) = planeTwist σ (ψ z) for both Boolean σ;
h(center(i,side)+u) = c(ι i,side)+ψ(u) for ‖u‖≤a;
h(xθ) = outerRadius n • θ for every original boundary parameter θ.
```

A common radial map, possibly composed with the same conjugation on both base and normal coordinates, has the required swap commutation. The reflection, if used, must be exposed in the normal boundary parameter map. Requiring all local germs to be positive translations while fixing an arbitrarily oriented outer boundary comparison is an unjustified stronger target.

Do not independently scale the base and normal variables without checking conjugacy. The naive map `(u,w) ↦ ((1/4)/a • u, (1/8)/b • w)` commutes with `signedSwap` only when the two scale factors agree. With arbitrary `a,b`, use the SAME odd radial plane map in both coordinates, mapping both radii in the correct order, or give another proved conjugacy. This is an explicit finite radial leaf, not a desired local-plumbing homeomorphism input.

Cut radii are free output choices. Existing `OriginalCutHomeomorphism.lean:65` exposes `actualCutHomeomorph G hS r ha hc` for any actual `CutRadius` and proved `Confined` bound. `OriginalCutConfinement.lean:85` constructs radii from a finite operator bound. Therefore choose smaller `a` after source germs, then `b` after `a` and collision bounds, and prove the corresponding confinement and realization on that chosen compact domain. Do not silently strengthen a previously returned existential radius or identify a different realization with the old fixed-radius image.

## 5. The quotient and marks the final consumer must retain

From the actual maps in section 4, define the actual trace equivalence

```text
T(i,side,u,w) = ((ι i,side), ψ(u), ψ(w)).
```

Produce an outside homeomorphism `Ostd : Outside G' a r ≃ₜ FiniteKinkPorts.Outside n`, with literal formula `(z,w) ↦ (h(z),ψ(w))`, and a local-pieces homeomorphism `Lstd : LocalPieces G' a r ≃ₜ FiniteKinkPlumbing.LocalPatches sign`. The latter must descend the **actual** `stepAt` / `EqvGen` relation to the standard closed-port relation in both directions. `KinkyPlumbing.closedPlumbingHomeomorph` (`KinkyPlumbing.lean:406`) already identifies each standard closed local quotient with its actual crossing; re-use it.

Prove both full trace squares, for every `t : Trace P a r`:

```text
Lstd (localPort G' ha t) = FiniteKinkPlumbing.localPorts sign (T t),
Ostd (outsidePort G' ha t) = FiniteKinkPorts.outsidePort (T t).
```

Then DG `Topology/Attachment/Homeomorph.lean:38`, `adjunctionHomeomorph`, constructs `Qstd` directly from the trace equivalence and these two homeomorphisms. Its `adjunctionHomeomorph_lower` and `_cell` are literal pointwise formulas. No new abstract gluing classifier is needed, and compatibility must be proved before this API is called.

For an original boundary parameter `θ : Circle`, put

```text
xθ = ((sameSourceDiskHomeo e).symm θ).val,
ω(θ,w) = (outerRadius n • θ, ψ(w)).
```

Subtype proofs use the already proved whole-frontier parameterization. The final mark law must read

```text
Jstd (FiniteKinkPlumbing.outerMark sign (ω(θ,w))) = G'.H (xθ,w)
```

for **all** `w ∈ closedBall 0 b`, including its rim. This follows through the SAME realized-cut frontier equation, once the new component maps have been proved. If the claim is retention of the pre-normalization `G.H`, additionally consume the global-K supplier's actual support/identity equation on `(xθ,w)` to prove `G'.H(xθ,w)=G.H(xθ,w)`. The current realized-cut theorem alone only gives the mark for its own `G'`. No active global-K theorem was reviewed or assumed completed here.

For any further supplied parent attaching map `f` on this full original boundary torus, transport it by the actual parameter homeomorphism `ω.symm` and use `FiniteKinkMarkedAttachment.coherence`. An arbitrary homeomorphism of the underlying plumbing spaces, equality of center loops, equality of marking ranges, or an unrecorded change of normal coordinates is insufficient.

## 6. Raw and corrected Casson marks are separate

`FiniteKinkPlumbing.Space sign` is an unfilled finite plumbing. It is not the same type as `CassonDesignRealization.ArbitraryFinite.Filled sign`, which attaches actual zero-kink children via `CoreFramedTubeBridge.CorrectedNext`. Never apply a filling/marked-pair theorem to the unfilled parent alone.

The existing arbitrary-finite marked-pair theorem is `CassonDesignRealization.ArbitraryFinite.exists_actual_finite_marked_pair`, `Freedman/Casson/FiniteCancellation/FiniteMarkedPair.lean:321`:

```text
∃ H : Filled sign ≃ₜ CompactHandle n,
  ∀ p : FiniteKinkPorts.OuterTorus n,
    H (outerIn sign p) = (p.base,p.normal).
```

Here `outerIn sign p = parentIn sign (FiniteCorrectedOuterMark.correctedMark sign p)`. The literal corrected mark is

```text
correction sign = (-2 : ℤ) * Σ k, (if sign k then -1 else 1),
markingTwist sign = outerTwist n (correction sign),
correctedMark sign = outerMark sign ∘ markingTwist sign,
markingTwist(z,w).normal = phase(circleCoordinate z)^(correction sign) * w.
```

`correctedMark_center` and `range_correctedMark` do not prove equality of parameterized whole solid tori. Under the proposed raw marked comparison, the corrected mark is realized by the **explicit** parameter change `ω.symm ∘ markingTwist sign`, not automatically by the original physical framing. A geometric comparison of the original prescribed attaching framing with this exact correction remains a real leaf. No zero-framing or integer-zero result follows from the present source relocation.

Existing `ExplicitCorrectedAttachment.lean` already proves the precise bookkeeping: corrected child marking with the literal parent `explicitAttachMap` is equivalent to raw child marking with `inverseTwistedAttachMap = explicitAttachMap ∘ markingTwist.symm`, fixing the whole parent and children pointwise. This is usable reparameterization, not evidence that the unmodified raw and corrected attaching maps coincide. The new original-source consumer must prove equality with the selected whole map, including that inverse twist where appropriate.

## 7. Reuse and acceptance boundary

The finite PL disk-family theorems remain useful references or a fallback: `PlanarDiskFamilyMove.exists_isPLHomeomorphOn_map_disk_family_eqOn_compl` and `exists_isPLHomeomorphOn_holed_disk_eqOn_outer_boundary`; `HoledDiskBoundaryExtension` additionally extends inner boundary maps with explicit positive correction hypotheses. Their literal inputs are `IsPLBall` and, for prescribed boundary maps, PL/positivity data. Round balls and the lens were not proved to satisfy those hypotheses by this audit. The preferred next task is the smaller smooth round-translation producer in section 3.

`LocalizedKinkBlocks.blockBase/blockOutside` already embeds separated **standard** single-kink blocks and retains their standard corridor/port coordinates. It is not arbitrary original-point or original-room relocation. `FiniteKinkMarkedAttachment` and the existing adjunction homeomorphism API already handle the final assembly after actual component equations; do not rebuild them.

Acceptance for the next proof packet: freeze the raw finite-configuration target before proof; prove actual exact translations on output round rooms and compact support inside the ball; include an exact expanded room/trace consumer and empty-configuration case; preserve failed attempts; run the normal official scoped exact-type/std3/private/generated safety gate. This document itself ran **no Lean compilation** and claims no new accepted theorem.

Still open after even that leaf: SAME lens boundary/germ adapter; simultaneous radial/local quotient comparison; full marked original cut-to-standard finite model; the original corrected attaching-framing comparison; actual child attachments needed for the filled finite pair; prescribed Whitney zero obstruction, embedded/disjoint disks, DET and the full Freedman/Poincare theorem. No architecture or percentage claim is made.
