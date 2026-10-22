# CLI1 task: the actual original local quotient is the signed standard plumbing

**Ready to dispatch; specification only, no new theorem compiled here.** Author in a new exclusive proof scope, suggested `research/git_codex/actual_local_signed_quotient/`. Do not edit the original cut, global normalization, finite round-room relocation, or root radial supplier. Freeze the explicit raw target before proof.

The task is local to ONE original packet representative `i`. It consumes the SAME `G` with a proved literal signed transition and a genuine plane radial homeomorphism supplied separately by root. It must produce a homeomorphism of the actual original `LocalPiece` to `GlobalSelfPlumbing.LocalPatch σ`, with equations on EVERY point of both source tubes and EVERY full outer-port parameter. No successful quotient equivalence, source disk map, finite model pair, or framing certificate is an input.

## 1. Exact source types and assumptions

Import the existing `OriginalCutLocalPorts` and `Poincare4D.KinkyPlumbing` / `Poincare4D.GlobalSelfPlumbing` (the first import already reaches the standard finite model). Use the same namespace opens and explicit native manifold instances as `OriginalCutDefinitions.lean`.

```lean
∀ (X : Type) [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  (d : ℂ → X) (S : Set ℂ) (P : IsolatedDoublePointPacket d S)
  (G : CompatiblePlumbingData d S P) (i : P.representatives)
  (a r : ℝ) (ha : CutRadius G a),
  0 < r → r / 2 < a →
  ∀ (σ : Bool),
  plumbingTransition (G.jets.left i).change (G.jets.right i).change =
    KinkyPlumbing.signedSwap σ →
  ∀ (ψ : ℂ ≃ₜ ℂ),
  ψ 0 = 0 →
  ψ '' Metric.closedBall 0 a =
    Metric.closedBall 0 GlobalSelfPlumbing.portRadius →
  ψ '' Metric.closedBall 0 (r / 2) =
    Metric.closedBall 0 GlobalSelfPlumbing.normalRadius →
  (∀ z : ℂ, ψ (Complex.conj z) = Complex.conj (ψ z)) →
  -- actual output comparison below
  Nonempty (LocalSignedComparison G i a r ha σ ψ)
```

This is an uncompiled signature template, not an existing declaration. `LocalSignedComparison` is OUTPUT-only data defined by the actual maps and generator equations in section 2. The author should compile its helper definitions and then freeze the literal explicit `∀ X [...]` Prop. Avoid Lean silently dropping unused section instances.

`plumbingTransition` really has type `(ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ)` (`GlobalPlumbingTarget.lean:27`), so the displayed assumption is equality of actual continuous linear equivalences. Its order is right `Lambda` inverse AFTER swap AFTER left `Lambda`. It is a genuine intermediate fact provided by canonical packet normalization, not an input that the desired quotient comparison succeeds.

The radius `b := r/2` is the actual compact normal radius. `ha` means `0<a` and `a<G.delta`. Require `0<b<a`; do not silently substitute `r` for `b`. Root's future explicit radial producer will supply the SAME `ψ` in both coordinates, with the two closed-ball image identities and conjugation commutation. An equivalent pointwise pair of norm-bound iff lemmas is sufficient. This local author is not to prove root's radial construction.

No disk hypothesis on `S` is needed. Even `IsCompact S` need not be added: the local domain is the union of two actual compact translated tubes, by the room facts below. If an implementation initially reuses `compact_local_domain G hS`, label that as a checkpoint requiring the already available original compactness; the suggested minimal target proves local compactness directly.

## 2. Actual output definitions and full formulas

Let `xL := i.val.val.1`, `xR := i.val.val.2`, and let

```text
Tube(a,b) = KinkyPlumbing.closedTube b a
          = {z : ℂ×ℂ | ‖z.1‖≤a ∧ ‖z.2‖≤b}.
```

Define actual source parameter maps, with all membership proofs derived from `G`:

```text
leftParameter  z : LocalDomain G i a r := ((xL+z.1,z.2), ...),
rightParameter z : LocalDomain G i a r := ((xR+z.1,z.2), ...).
```

These are not arbitrary chart maps. `source_interior_radius G ha (i,false/true)` proves their base points lie in `interior S`. The original local domain is precisely the union of their ranges. `actual_source_disjoint G` proves the two ranges disjoint; instantiate the distinct Boolean labels `(i,false)` and `(i,true)`. Thus both original centers are distinct and the branches are genuinely separated without a new assumed separation certificate.

Restrict the actual product homeomorphism `ψ.prodCongr ψ` to obtain

```text
tubeψ : Tube(a,b) ≃ₜ KinkyPlumbing.closedTube (1/8) (1/4),
portψ : KinkyPlumbing.closedPort b ≃ₜ KinkyPlumbing.closedPort (1/8),
sphereψ : sphere 0 a ≃ₜ sphere 0 (1/4),
diskψ : closedBall 0 b ≃ₜ closedBall 0 (1/8).
```

`sphereψ` is derived using the homeomorphism's preservation of frontier and `frontier_closedBall` at positive radii; it is not an extra successful sphere-map assumption. The maps on values are literally `ψ` or `(ψ,ψ)`, so no new choice of radial coordinates is allowed. `ψ 0=0` retains the two core axes.

The output record contains

```lean
equiv : LocalPiece G i a r ≃ₜ GlobalSelfPlumbing.LocalPatch σ
```

and the following two equations for EVERY `z : Tube(a,b)`:

```text
equiv (Quotient.mk _ (leftParameter z)) =
  adjunctionLower (i := KinkyPlumbing.closedPortInclusion (by norm_num))
    (KinkyPlumbing.closedPortTransition σ (by norm_num)) (tubeψ z),

equiv (Quotient.mk _ (rightParameter z)) =
  adjunctionCell (KinkyPlumbing.closedPortInclusion (by norm_num))
    (KinkyPlumbing.closedPortTransition σ (by norm_num)) (tubeψ z).
```

The left original branch maps to **lower**, the right original branch to **cell**. `GlobalSelfPlumbing.LocalPatch σ` is literally `KinkyPlumbing.ClosedPlumbing σ (normalRadius≤portRadius)`, where `normalRadius=1/8`, `portRadius=1/4`. Do not reverse these dimensions or legs.

Provide these exact expanded original-port corollaries, for ALL `u : sphere (0:ℂ) a` and ALL `w : closedBall (0:ℂ) b`, including the normal rim:

```text
equiv (Quotient.mk _
  (localPortParameter G ha (⟨(i,false),(u,w)⟩ : Trace P a r)))
  = GlobalSelfPlumbing.leftOuter σ (sphereψ u, diskψ w),

equiv (Quotient.mk _
  (localPortParameter G ha (⟨(i,true),(u,w)⟩ : Trace P a r)))
  = GlobalSelfPlumbing.rightOuter σ (sphereψ u, diskψ w).
```

Equivalently, one Boolean formula uses `GlobalSelfPlumbing.localPorts σ`, which is `if side then rightOuter else leftOuter`. Preserve literal full solid-torus parameters, not only their ranges, centers, zero normal section, or boundary circles.

## 3. Small proof checkpoints and the precise relation argument

**CP1, before using root's radial map:** prove

```text
originalLocalSignedHomeomorph :
  LocalPiece G i a r ≃ₜ KinkyPlumbing.ClosedPlumbing σ (le_of_lt hba)
```

with the two unscaled tube generator laws. Raw inputs are just SAME `G/i`, `ha`, positive `r`, `b<a`, and the exact signed transition. No `ψ`, successful local quotient, or whole-disk comparison is needed in CP1.

A concrete proof through the physical crossing avoids inventing a new topology:

1. The continuous map from `Tube(a,b) ⊕ Tube(a,b)` to `LocalDomain G i a r`, by the two translated parameter maps, is bijective. The source is compact by `KinkyPlumbing.isCompact_closedTube`; the target is a subtype of the actual Hausdorff parameter space. Obtain the actual homeomorphism. This also proves local compactness independently of global `S`.
2. On the left summand define `F(u,w)=(u,w)`; on the right define `F(u,w)=signedSwap σ (u,w)`. Its image is `closedCrossSet b a`. Transfer this continuous map to the original local domain using the preceding homeomorphism.
3. Prove the kernel is EXACTLY `localSetoid G i a r`, not merely that each generating step is respected. In the same-branch cases physical equality implies the identical parameter. In a cross-branch case physical equality reads `(v,t)=signedSwap σ (u,w)` (or its inverse). The bounds `‖u‖,‖v‖≤a<G.delta` supply the two literal open source-room clauses of `stepAt`. This gives one actual generating step, or its symmetric EqvGen step.
4. Conversely, any original generating step has its first parameter in the left branch and second in the right branch: its open `G.delta` clauses plus `actual_source_disjoint G` exclude the wrong branch of the local-domain union. The exact transition then gives equal `F` values. Induct through `Relation.EqvGen` for the equivalence closure. This prevents extra identifications being hidden in a new relation definition.
5. Descend `F` to the original quotient. Its exact kernel and coverage make it a continuous bijection from a compact space to the actual Hausdorff crossing. Compose that homeomorphism with `(KinkyPlumbing.closedPlumbingHomeomorph σ hba.le).symm`. Use the existing `closedRealization_left/right` equations to obtain both generator laws.

Here `hba.le` denotes the same proof of `b≤a`; the author can name it explicitly. `Confined G a r` is **not** a needed raw premise. Under the canonical swap, related branch base norms are at most `b<a`, so the actual ports are untouched. The older generic `Confined` requires the stronger numerical `<a/2`; do not import that extra condition just to prove the local comparison.

**CP2, actual radial transport:** derive from conjugation commutation

```text
(ψ×ψ) ∘ signedSwap σ = signedSwap σ ∘ (ψ×ψ).
```

Apply the already proved DG `adjunctionHomeomorph` with trace equivalence `portψ.toEquiv` and both tube homeomorphisms equal to `tubeψ`. Its lower/cell equations are literal. Compose with CP1 to obtain the final output and both original full-port formulas. Do not use different independent linear scalings for base and normal variables: those generally fail swap commutation.

## 4. Exact existing suppliers and downstream consumer

All absolute paths and source hashes are in `SPEC.json`. Key source APIs:

* C1 `actual_global_plumbing_compatibility/source/GlobalPlumbingTarget.lean:27`: actual CLE transition and its order.
* C1 `actual_original_plumbing_cut_presentation/source/OriginalCutDefinitions.lean`: `stepAt`, `localDomainSet`, `localSetoid`, `LocalPiece`, `source_interior_radius`, `actual_source_disjoint`, and the original parameter/port definitions.
* Same scope `OriginalCutLocalPorts.lean`: untouched-port results for generic confinement and `continuous_local_port`; use as reference, without changing the raw relation or importing unnecessary confinement success.
* Integration `Poincare4D/KinkyPlumbing.lean:363–437`: literal closed tubes/ports, compactness, `closedPlumbingHomeomorph`, `closedRealization_left/right`.
* Integration `GlobalSelfPlumbing.lean:115–164`: standard `LocalPatch`, `leftOuter`, `rightOuter`, and Boolean port convention.
* DG `Topology/Attachment/Homeomorph.lean:38,79,87`: `adjunctionHomeomorph`, `_lower`, `_cell`.

The exact finite-family consumer is ONLY the local half of the future global comparison. Given an enumeration `κ : P.representatives ≃ Fin n`, a sign family, and these actual local outputs, assemble

```text
Lstd : LocalPieces G a r ≃ₜ FiniteKinkPlumbing.LocalPatches sign
```

and prove for every original trace parameter `t=⟨(i,side),(u,w)⟩`,

```text
Lstd (localPort G ha t) =
  FiniteKinkPlumbing.localPorts sign
    ⟨(κ i,side),(sphereψ u,diskψ w)⟩.
```

Reindex signs by `sign (κ i)=σ i` explicitly (or define `sign := σ ∘ κ.symm`). This consumer does not need an outside-source disk homeomorphism. If the dependent Sigma wrapper is time-consuming, CP1+CP2 plus both exact single-piece full ports is already a substantive completed local leaf; report the Sigma wrapper separately, not as solved.

## 5. Acceptance and limits

Freeze the target before proof. Compile the two checkpoint theorems, final exact target, literal original-port consumer, and optionally the finite Sigma consumer. Use the official 4.35 environment and scoped all-owned standard-axiom/private/generated safety gate, with source/object/receipt binding. Preserve failed attempts. No author/source scope overlap, no unrelated library rebuild, no new models or account changes.

This proves an actual topological local plumbing comparison, not an ambient isotopy or smooth boundary-corner equivalence. It proves neither a whole finite cut homeomorphism nor its retained outer attaching mark. Generic `S` is not asserted to be a disk. The global source normalization, full outside comparison, corrected outer solid-torus twist, prescribed Whitney framing, DET, Casson standardness/shrinking, and actual cancellation remain separate consumers. Root owns construction of `ψ`; CLI1 owns the actual original local quotient proof.
