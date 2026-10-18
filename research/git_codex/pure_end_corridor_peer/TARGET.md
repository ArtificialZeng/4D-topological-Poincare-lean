# Exact next consumer targets — specification, not Lean acceptance

The single-corridor theorem and the concrete small-ball calibration are now implemented in sources/PureEndCorridor.lean. Their formal status is recorded separately in verification.json. The conditional countable family and original-puncture transport below remain mathematical specifications, not compiled results. All old sources and evidence remain read-only.

Use the literal existing definitions:

```lean
abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev P := ({0}ᶜ : Set E4)
abbrev Model := ℝ × EuclideanSpace ℝ (Fin 3)

def radialStem (q : P) : Set P :=
  {x | ∃ t : ℝ, 0 < t ∧ t ≤ 2 ∧ (x : E4) = t • (q : E4)}
```

The new implementation constructs a SINGLE actual chart from an original point and an original open corridor:

```lean
theorem PureEndCorridor.exists_regular_in_radial_corridor
    (q : P) (O : Set P) (hO : IsOpen O)
    (hstem : radialStem q ⊆ O) :
    ∃ r : LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart P 3,
      r.center = q ∧ Set.range r.F ⊆ O
```

There is no supplied width, coordinate frame, tube, homeomorphism, map properness, or desired-chart certificate. The nonzero point is the original q. The actual construction additionally gives the exact axis equation

```text
for every t ≥ 0,
  val (r.ray ⟨t,ht⟩) = (4 / (3 + exp t)) • val q.
```

Thus the newly constructed ray has exactly the original inward radial stem `(0,1] q` as its range. Its parameterization is constructed; no prescribed original parameterized path is claimed to be fixed.

The next conditional family target is concrete radial data, not arbitrary distinct centers:

```lean
theorem exists_regular_radial_family
    (q : ℕ → P)
    (hsmall : ∀ n, ‖(q n : E4)‖ < 5 / 16)
    (hfinite : ∀ ε : ℝ, 0 < ε →
      {n : ℕ | ε ≤ ‖(q n : E4)‖}.Finite)
    (hradial : ∀ i j : ℕ, i ≠ j → ∀ a : ℝ, 0 < a →
      (q i : E4) ≠ a • (q j : E4)) :
    ∃ r : ℕ → LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart P 3,
      (∀ n, (r n).center = q n) ∧
      (∀ i j, i ≠ j →
        Disjoint (Set.range (r i).F) (Set.range (r j).F)) ∧
      LocallyFinite (fun n => Set.range (r n).F) ∧
      (∀ n, Set.range (r n).F ⊆ {x : P | ‖(x : E4)‖ < 15 / 16})
```

The COUNTABLE Lean-shaped specification uses actual inspected namespaces and definitions; it has not been elaborated. The preceding single-chart theorem has been elaborated and compiled. `hradial` implies injectivity, so a redundant separate injectivity premise is unnecessary. Positive collinearity is the exact obstruction; exclusion of entire common unoriented lines would be unnecessarily strong. The threshold condition is the explicit convergence-to-the-puncture condition. Local finiteness of centers in all of P alone, without control near an artificial outer boundary, is not silently substituted for it.

The produced full chart ranges give the tube disjointness and local finiteness required by `LashofTubeAssembly.AnchoredFlatChartFamily.exists_rayTubeChartFamily_of_regular`. They also give the EXTRA chart-domain local finiteness required by `RayTubeChartFamily.toAnchoredFlatChartFamily`. The constructor retains center q because `RegularRayChart.toRayTubeChart` sets its point field to `r.center`.

The original-puncture transport target uses an actual centered open chart `ψ : E4 → M`, `IsOpenEmbedding ψ`, `ψ 0 = p`, with M Hausdorff. Define `ψP : P → ({p}ᶜ : Set M)` by subtype restriction. From the family above construct charts with centers `ψP (q n)`, full ranges exactly `ψP '' range (r n).F`, pairwise disjointness, and local finiteness in the WHOLE original puncture. Prove the whole halfspace map proper there, using the fixed closed radius `15/16` factorization in PROOF_ANALYSIS.md. No properness premise on the open end embedding is licensed.

The original arbitrary-center problem still needs an actual controlled radialization homeomorphism. This conditional family target does not supply that input. It also does not handle prescribed whole omitted holes or complete S2.
