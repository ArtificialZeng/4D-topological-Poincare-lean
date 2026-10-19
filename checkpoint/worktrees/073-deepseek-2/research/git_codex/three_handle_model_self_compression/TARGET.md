# Actual p3 model-window self-compression

Exclusive one new directory, exactly two mathematical sources: ThreeHandleModelWindow and ThreeHandleModelSelfCompression. No Regions/stages or old proof edits.

Literal source: LashofThreeHandleGeometry.Side=EuclideanSpace ℝ(Fin3), Free=EuclideanSpace ℝ(Fin1), Space=Side×Free. Expanded/core/attaching/collar are the actual geometry3 objects. M₁/D₂ are imported from the real ThreeHandleCollarRegions, namespace LashofThreeHandleInitialPatch, authored separately; no p2 or duplicate definitions.

W₀:9/16<‖side‖<15/8, ‖free‖<7/4. Prove closureD₂⊆W₀≤collar, compact closureW₀⊆collar.

Exact terminal:

```lean
theorem LashofThreeHandleModelSelfCompression.exists_model_window_self_compression
    (D B : TopologicalSpace.Opens Space) (hMD : core ⊆ D) (hXB : attaching ⊆ B) :
    ∃ d : Space ≃ₜ Space,
      d '' core = core ∧
      (∀ x ∈ attaching,d x=x) ∧
      d '' (expanded : Set Space) = expanded ∧
      d '' (collar : Set Space) = collar ∧
      MapsTo d (closure (M₁ : Set Space)) D ∧
      MapsTo d (closure (W₀ : Set Space)) B
```

Use the actual supported scalar radius coordinate and lift to Side3 with the positive max(1/2,norm) denominator, actual inverse and identity near0, plus a supported radial compressor of the genuine Free1. Distinct types must be maintained in every closed-ball product and free-map proof. No d/onto/desired family certificate input. The p2 proof mechanism is adapted and all source bodies recompiled at these actual types; old private declarations are not imported.

Actual inputs are nonempty: D=expanded with core_subset_expanded; B=collar with attaching_subset_collar, and attaching_nonempty. Direct consumer is p3 fixed-chart model extension and finite assembly. Source basis: Lashof printedpp313–317 attaching-neighborhood reduction, physical p<n geometry and accepted p2 construction; no fullp3/B/S2/Poincare claim.

Development may reuse frozen geometry author83 and the separately produced real Regions object with status disclosed. Formal final gate waits source/prerequisite freezes, uses empty own prefix for both new sources, official4.35/native all-owned/std3/safety, actual loader and source/main-object before/after locks. Pending root/Claude acceptance is never upgraded. No Git/other directory writes.
