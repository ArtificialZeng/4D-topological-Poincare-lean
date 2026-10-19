# Proposed DS015: original Countable-index adapter

Specification only. No Lean declaration, proof, compile or acceptance is supplied by this audit. The task should preserve the frozen source files and use a new scope. Do not change the definition of RegularRayChart or the original centers. Existing source prerequisites still require their own accepted receipts.

Let E4 := EuclideanSpace ℝ (Fin 4), P0 := ({0}ᶜ : Set E4), and use the literal nested `LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart` type.

## Public producer

```lean
-- Proposed signature; not an axiom or supplied certificate.
{ι : Type*} [Countable ι]
(q : ι → P0)
(hfinite : ∀ ε : ℝ, 0 < ε → {i : ι | ε ≤ ‖(q i : E4)‖}.Finite)
(hsep : ∀ i j : ι, i ≠ j → ∀ a : ℝ, 0 < a →
  (q i : E4) ≠ a • (q j : E4))
:
∃ R : ι → RegularRayChart P0 3,
  (∀ i, (R i).center = q i) ∧
  (∀ i, Set.range (R i).F ⊆ {x : P0 | ‖(x : E4)‖ < 3 * ‖(q i : E4)‖}) ∧
  (∀ i j, i ≠ j → Disjoint (Set.range (R i).F) (Set.range (R j).F)) ∧
  LocallyFinite (fun i => Set.range (R i).F)
```

Also construct the SAME literal `LashofTubeAssembly.AnchoredFlatChartFamily P0 3 ι` with A.pᵢ=qᵢ, the same norm bounds, pairwise disjoint Uᵢ and LocallyFinite U. The structure already contains genuine open chart embeddings and the closed-halfspace geometry through its existing construction; do not replace it by a weakened wrapper.

No Infinite, Nonempty, desired O/R/H, desired-family existence or stem-local-finiteness premise. Positive-ray separation already implies injectivity (take a=1). Keep empty, finite and infinite indices. No separate small-radius premise is needed: the stated factor3 bound plus a later uniform bound on the original q is the precise closed-margin consumer input.

## Preferred image-subtype implementation boundary

Choose an actual injection e:ι↪ℕ using Countable. Let J:Set ℕ := Set.range e and obtain the canonical equivalence η:ι≃J. Transport q to qJ:=q∘η.symm, and transport finite superlevels and separation along η. First prove the displayed producer for **any J:Set ℕ and qJ:J→P0**, then pull the actual charts back by η, preserving exact centers and bounds. Local finiteness under this injective reindexing is an ordinary existing LocallyFinite API obligation. Do not use a noninjective enumeration. Do not fill ℕ\J with repeated or invented dummy centers; the total-ℕ theorem does not directly accept partial data.

The J-index producer is a real but bounded extension of the existing source, not a supplied geometry premise. Source inspection gives its exact implementation route:

1. Reuse `PuncturedRadialStemFamily.stem`, `center_mem_stem`, `isClosed_stem`, and `disjoint_stems` literally; those lemmas have no family-index dependency.
2. Generalize the existing `locallyFinite_stems` argument to J. For x≠0 use the neighborhood norm(y)>norm(x)/2; every meeting stem has norm(qj)≥norm(x)/4, so the supplied finite threshold bounds the meeting indices. The existing proof uses no arithmetic or recursion on its ℕ index.
3. Apply the existing `DisjointCorridors.exists_locallyFinite_disjoint_open_thickenings`, whose actual signature has `{ι : Type*}` and explicitly handles empty indices. Use Wj={x | norm(x)<3 norm(qj)} and the actual stem estimates. This constructs O rather than assuming it.
4. Apply `PureEndCorridor.exists_regular_in_radial_corridor` pointwise and choose the charts. The current regular-family assembly proof is index-agnostic except its written ℕ binder. Derive disjoint full ranges and local finiteness from those actual O.
5. Use the literal `toRayTubeChart` and `toAnchoredFlatChartFamily` constructor, retaining original q and full-domain local finiteness.

An equally honest smaller implementation may directly prove the generic-index lemmas and producer for arbitrary ι, then expose the Countable specialization. This would use the same exact hfinite/hsep and not strengthen assumptions; the current source proofs do not inherently need Countable. The image-subtype route makes the relation to the existing ℕ producer explicit and avoids any dummy-extension geometric obligation.

## Nonvacuity and review scope

Require real empty, finite and infinite coverage. Empty is a genuine boundary case but not the only test. Finite example: ι=Fin 2 with q₀=e₀ and q₁=e₁ in P0; thresholds are finite and distinct coordinate directions are positively separated. Infinite example: reuse the already implemented `calibrationPoint n=(n+1)⁻¹e₀+(n+1)⁻²e₁` configuration or restrict the existing infinite actual family to a nontrivial injective reindexing. Clearly separate a restriction sanity check from proof that the new public producer executes for all indices. The original calibration's finite/separation helpers are private; do not fabricate a public API name or quietly treat its preexisting output family as the main producer premise.

Formal review should compile the actual new source and all its owned declarations, bind the frozen prerequisite sources/objects, and preserve their separate proof credit. No new smoothing/PL assumptions, radialization claim, original-puncture transport, whole-hole compatibility or complete S2 claim belongs to this adapter task.
