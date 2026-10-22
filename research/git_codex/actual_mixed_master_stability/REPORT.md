# Actual mixed master stability with the original fixed sphere

**Status: PROVED**, including both unchanged raw targets, literal consumers, and the actual finite-master application. This is a stability producer, not a new Sard or generic-position argument.

## Ready API

Import `MixedMasterStability`, namespace `Poincare4D.ActualMixedMasterStability`:

- `mixedMasterStabilityTarget_holds`: arbitrary finite-dimensional real normed parameter P, actual native four-manifold X with its original JFour halfspace model, genuine family `f : P → ℂ → X`, unchanged smooth sphere `g : CellBoundary 3 → X`, and compact C. Joint C1 at every original `(0,z)` for z∈C, together with old `NativeMixedSurjectiveOn (f 0) g (C×univ)`, imply the same mixed transversality for **every parameter in an actual neighborhood of zero**.
- `mixed_stability_ball`: the same inputs produce `∃ η>0, ∀ v, ‖v‖<η → NativeMixedSurjectiveOn (f v) g (C×univ)`.
- `mixedMasterOpenGateTarget_holds`: the same original hypotheses produce a genuinely open V containing zero, all of whose parameters retain the entire compact mixed condition.

There is no successful later parameter, successful common ball, transversality-preserving family, local inverse, new sheet or framing certificate among the raw inputs. Finite-dimensional P includes all original `Parameters m`, including the empty coordinate case.

Import `MixedMasterStabilityConsumer` for `finite_master_mixed_stability_ball`:

```
(n X d g e ρ C hC hg r hr hjoint hreg) ↦
  ∃ η>0, η≤r ∧ ∀ v:Parameters n, ‖v‖<η →
    NativeMixedSurjectiveOn (masterFamily e ρ d v) g (C×univ)
```

Here `hjoint` is the actual joint C∞ condition on the SAME literal finite master map over `ball 0 r ×ˢ univ`, and `hreg` concerns the original d/g. The proof internally uses `ordered_zero` to identify the actual zero master with d; it does not require the caller to supply that equality or a successful future parameter. It explicitly converts the original `JointModel n` into the product native model required by the compact stability theorem and returns a radius no larger than r.

## Real proof

The genuine compact source is `C ×ˢ (univ : Set (CellBoundary 3))`. For each q in it, the left joint map is exactly

`(v,q) ↦ f v q.1`,

obtained by composing the supplied joint f with the real smooth projection `(v,q)↦(v,q.1)`. The right joint map is exactly

`(v,q) ↦ g q.2`,

independent of v and obtained from the unchanged original smooth g. The actual mixed source model has real dimension 2+2=4, equal to the actual JFour tangent dimension. The existing DG theorem `DifferentialGeometry.Topology.eventually_surjective_mfderiv_sub_at_coincidences_on_isCompact` then applies directly to these **two actual joint maps**. Its output is definitionally the full original `NativeMixedSurjectiveOn` predicate, including coincidences appearing at new parameters.

The real eventual statement is converted to a positive metric radius, and its open ball gives V. No compact intersection of arbitrary open sets and no uniformity premise is substituted for this proof. The physical target is never assumed boundaryless.

## Duplicate-API check

The narrowly inspected original `FixedSheetRankStep.lean` already contains a *local have* proving mixed stability for its specific one-bump Ambient-parameter patch. It does not export the arbitrary-P, arbitrary-genuine-family compact-C supplier needed by the new two-bump finite master construction. `TripleMasterBall` applies analogous DG stability to self-pairs, not to the fixed original sphere. This packet reuses the DG theorem and exports only the needed mixed actual-family bridge; it re-proves neither Sard nor the general coincidence-stability theorem.

The existing first-resolved Coincidences object is the unchanged, verified C2 local-pair supplier overlay. Its exact original source/receipt/object binding was reused. Only that directly named library module, the fixed native mixed predicate, and the finite-family algebra were pinned; no supplier or whole bank was rebuilt.

## Official validation and provenance

- Official Lean **4.35.0**; live 240-second / 5-GiB watchdog retained.
- `MixedMasterStabilityTarget-002` compiled both raw targets before proof; their source is unchanged after TARGET_FREEZE.
- `MixedMasterStability-001`: actual eventual, positive-ball and open-gate producers, exit 0 and zero warnings. Main and open-gate `#print axioms` are exactly `propext`, `Classical.choice`, `Quot.sound`.
- `MixedMasterStabilityConsumer-001`: both full literal raw bodies and the actual same finite-family consumer, exit 0 / zero warnings / standard three axioms.
- `AuditMixedMasterStability-001`: **ALL11 / 3 mathematical modules**, including **3 generated / 0 private**. Every owned module-origin declaration is included, standard-three dependencies checked, and owned axioms, unsafe, partial and `implementedBy` rejected.
- **5 compiler attempts, 4 successes, 1 preserved failure, 0 watchdog kills, 0 accepted warnings**. The failed initial target attempt only lacked the `CellBoundary` namespace opening; no mathematical hypothesis changed after successful freeze.

`environment/finalize.py` checks current own source/object/snapshot/log/receipt/environment-archive hashes, the actual first object resolution, immutable target and both literal raw bodies. SOURCE_PINS binds only the three directly used supplier modules. Objects and caches are excluded from the exact Git manifest, and all failed snapshots/logs/receipts remain preserved.

## Exact next consumer and limits

The root can now intersect this actual mixed-transversality gate with the rank/interiority/no-self-triples/boundary-clean gates for the SAME preselected two-bump finite master family. Subsequent parameter selection then stays inside this mixed gate while eliminating mixed triples. The original sphere g must remain literally unchanged, as it does in this theorem.

This packet does **not** produce old mixed transversality, exclude mixed triples, prove new boundary cleanliness, or finish the entire original protected generic disk/relative mixed-position target. It proves no geometric dual, Whitney framing, DET, Casson standardness or final Poincaré theorem.
