# Root handoff — native bridge consumer

Root alone owns Git. Official same-W/fiveModel/D/F proof and axiom gates completed with real fixed supplied objects. Full elaborated types and axioms are in TerminalTypes.txt. Exact source declaration for the final consumer:

```lean
theorem exists_bridge (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {ρ : ℝ} (hρ : 0<ρ)
    (hidx : ∀ p hp q hq,(D.chart p hp).k<(D.chart q hq).k → g p<g q)
    (harm : ∀ p hp q hq,(D.chart p hp).k=1 → (D.chart q hq).k=1 → g p<g q →
      ∀ x∈(D.chart q hq).χ '' (D.chart q hq).leftModelSphere (terminalEpsilon D q),
      ∀ t,0≤t → F.flow t x∉(D.chart p hp).χ '' {y | morseNorm 5 y<ρ})
    (hinj : InjOn g (crit:Set (CappedCylinder (U:Set P))))
    (hconn : ConnectedSpace (g ⁻¹' Icc a b)) (ha : (g ⁻¹' {a}).Nonempty)
    {p₀ : CappedCylinder (U:Set P)} (hp₀ : p₀∈crit) (hk₀ : (D.chart p₀ hp₀).k=0) :
    ∃ p q hp hq,F.nativeGoodPair p q hp hq
```

`nativeGoodPair` is exactly the actual original index0 basin membership of one real index1 arm and nonmembership of its other arm (i+1:Fin2), at the chart's own proved terminalEpsilon. This is the real reference Bridge.goodPair consumer, not the desired cancellation itself.

Next real obligations are:

1. CL-NATIVE-EQUAL-INDEX must produce true physical-end-preserving equal-index perturbations. Reference EqualIndexPosition78/87 proves the source sphere image is at most two points and chooses a small parameter avoiding the finite image. The actual existing strict-index constructor cannot supply 1=1. Claude owns this work. Then finite all-pairs avoidance must produce one true D'/F' satisfying the exact harm needed here, with pointwise epsilon consistent or faithfully stated numerical conditions. No property of current F is inferred from D'/F'.
2. Supply the actual compactstrip connectedness, original lower-level resident, actual zero-index seed, and index-height order for the chosen same D'/F'. These hypotheses are not assumed solved by actual original sorted realization.
3. This real nativeGoodPair feeds original cancellation chain Bridge→exists_isolated_pair→exists_cancel_pair_strip, but controlled isolation, real unique trajectory/replacement trace, relative end preservation, cancellation and eventual working 4D SC remain open. No Boundaryless flow theorem can silently replace F.

The frozen core supplier has 4 modules/521 lines/ALL46/std3; terminal, UniformExit and DS171 are inherited accepted boundaries. This module actually consumes core's classifier (itself using UniformExit+DS171) and directly DS171 for the index1 terminal-arm dichotomy. No library rebuild or all-source audit is claimed.

Fixed root classifier supplier: 3c48b9bc1864362f4467712ba168121ae313efa7. Mathematical main001/Audit001 sources unchanged after this metadata pin.
