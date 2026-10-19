# Prioritize the actual S2 consumer

The actual final smoothing consumer is `PunctureSmoothing.ActualPunctureOpenImmersionInput` in `stable435/formal/Poincare4D/Freedman/Smoothing/OpenImmersion/OpenImmersionConsumer.lean:24`. Its consequent is only an actual local homeomorphism from the SAME original puncture P to Euclidean4. The consumer at line36 chooses the constant base map 0, obtains the already proved formal pullback germ, applies realization and pulls back the Euclidean smooth atlas. There is no prescribed nonempty spatial X, noncompact locally flat X, parameter family or relative germ in that output.

Thus the application needs the absolute existence / π₀-surjectivity instance of Lees with X=∅. That is inside the compact-X branch. This is a scope reduction, not an already compiled theorem that compact-B alone implies S2. Actual chartwise formal/actual assembly, local differential comparison and avoidance still require proof. There is no reason to add a coorientation/normal-line-triviality condition to the original Poincaré hypotheses or to undertake the entire noncompact locally-flat-X branch first.

The exact future S2 endpoint is:

```lean
-- TARGET ONLY, not proved or assumed in this package.
theorem exists_actual_puncture_local_homeomorph
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Poincare4D.Euclidean4 M]
    (h : M ≃ₕ Poincare4D.Sphere4) (p : M) :
    ∃ g : ({p}ᶜ : Set M) → Poincare4D.Euclidean4,
      IsLocalHomeomorph g
```

For the NEXT geometric assignment use the compact-X ball-omission contract in TARGET.md, initially its X=∅ case on the actual connected noncompact P. Its only global geometric source premises are the existing topological atlas, Hausdorff/second-countable topology and actual noncompact complementary-component closures. It does not require a smooth structure, global triangulation, a wanted B filler or given proper tubes. The locally finite collared chart balls must come from a real chartwise relative handle construction; they are not already available for arbitrary P merely because finite Euclidean selected cells exist.

Before claiming a full spatial horn consumer, preserve these explicit outputs in the chart stage: domains shrink only inside the current locally finite coordinate carrier; maps retain their values outside that carrier; earlier compact core neighborhoods and the original ENTIRE horn family are retained; all germ witnesses use one physical neighborhood. `exists_uniform_spatial_neighborhood` now proves the common-neighborhood conclusion FROM the actual outside-preservation premise. It does not produce that premise.

The finite R4 ingredients can be reused: choose a finite PL ball around a compact chart core; choose the relative subcomplex lying in the old domain; enumerate faces by increasing cardinality; use genuine expanded derived-cell charts, then root's local compression/transport and four HornExtensionOn terminals. The remaining highest-index cells must be handled by genuine punctured collars and proper omission, with neighborhoods and coordinate exteriors controlled. A closed derived pair alone is insufficient. The exact finite-chart construction and its subsequent parameter-relative recovery are not proved here.

The omission output Ψ is into M, not onto. If F is defined on an omitted-ball complement, blindly setting F'(z,x)=F(z,Ψ₁x) changes its horn values to the old f(z,Ψ₁x). Therefore either the relative space/parameter construction must directly retain the whole original horn, or an actual restoration theorem must be proved. This is an explicit remaining consumer, now assigned to the separate spatial_horn_recovery_review; it is not hidden in TARGET's omission predicate.

Lashof p308's product-neighborhood wording for codimension-one X is a source-interpretation issue for a broader branch. This audit has not constructed a formal counterexample or shown the paper wrong. No global product collar or coorientation should be silently introduced. That issue is outside the prioritized compact/empty-X application.
