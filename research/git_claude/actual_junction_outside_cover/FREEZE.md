# Freeze: CL-RESUME-JUNCTION-OUTSIDE-COVER

- **Build.** `source/JunctionOutsideTarget.lean` is built as `build/JunctionOutsideTarget-001.json`:
  - exit 0, zero warnings, std3, peak 4.02 GB;
  - source `237adba4eb2c…`, olean `e9ad5883b568…`, environment `af227191415e…`;
  - byte-identical to probe run `002`.
- It is committed BEFORE any proof.
- **Diagnostics.** Run `001` printed the defining modules of the junction lemmas: `JunctionChart`, `JunctionOpen`, `JunctionFormula`, `JunctionDisk`, `SeamFormula`. Run `003` (`Shape.lean`) checked by `rfl` that the junction `fSrc` is `jSW T w j` and that `fVal ∘ fMap` is `jChart T w j`.
- **Environment.** My objects directory, then my committed `actual_compact_chart_piece_cover` LEAN_PATH verbatim (1109 entries). The module names `JunctionOutside*` were checked unused.
- **Names (literal).**
  - `junctionIndex T w j = Sum.inl (Sum.inr (⟨w, rfl⟩, j))`, the atlas junction chart in the parent's `ieFamily`;
  - `junctionQ t τ = (⟨τ, -t/8⟩, 0)`;
  - `outsideLift j τ = if j then τ else τ + 1`.
- **Target `junctionOutsideCoverTarget`.**
  - `junctionQ t τ = (τ - I t/8, 0)`, the contract's displayed form.
  - `((τ + 1 : ℝ) : loopCircle) = (τ : loopCircle)`, for the left junction.
  - For all `T`, `hT`, `w`, `j`, under the native `lChartedSpace`, there is `δ` with `0 < δ`, `δ < t₁`, `δ < 1/8` such that:
    1. the outside half (`|τ - jTau j| ≤ δ`, `jSide j (τ - jTau j) ≤ 0`) maps by `outsideLift` into `Icc (1/2) 1`;
    2. for `t ≤ δ` on that half: `∃ o`, `fVal (truncC3Map (Sum.inr ⟨(t, circleCoordinate.symm τ), ht⟩)) = blockIn T 1 v (outsideInclusion o)`, where `(o.1, o.2) = ((parentCoord (lift, 0)).1, (1 - t) • (parentCoord (lift, 0)).2)`;
    3. `∃ hm : junctionQ t τ ∈ fSrc … (junctionIndex T w j)` with `fMap … ⟨junctionQ t τ, hm⟩ = truncC3Map …`;
    4. `∃ n (e : Fin n → ℂ → ieSet) (K : Fin n → Set ℂ)`, the `e i` `ContMDiff IPlane JFour ∞`, the `K i` compact, with every such literal value in `⋃ i, e i '' K i`.
- `t = 0` and the endpoint `τ = jTau j` are included. There is no readout, equality or cover premise.
