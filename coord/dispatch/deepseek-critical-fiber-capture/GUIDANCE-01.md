# DS076 concrete draft corrections, no theorem change

Root read only the active draft after ACK4a7c559d; no source was overwritten.

1. `I_native` is literally `((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))`. Its vector space is `Euclidean4 × EuclideanSpace ℝ (Fin 1)`, NOT `MorseModel 5`; let Lean infer the abbrev type, or use that actual product type. `fiveModel` is the separate reindexed model.
2. Building the literal critical index p from gx=c requires rewriting the band membership: the first proof is `by simpa only [hgx] using hc`, rather than inserting hc at the type `g x∈Icc u v` unchanged.
3. `morseNorm 5 0=0` should be `by simp [morseNorm]`, not an asserted rfl equality between the entire Pi-L2 norm and the Pi sup norm.
4. The LAST CP3 contradiction is wrong: at s=1/2, `|(b/4)*(1-2*s)|≤2*(b/200)` is perfectly possible. Do not force nlinarith to derive a false inequality. After you get hcritg and hval=gx=c, finish directly by CP1:

```lean
have hc : c ∈ Icc u v := hband ⟨by linarith, by linarith⟩
exact hx (critical_fibre_subset_allKernels A hc ⟨hval,hcritg⟩)
```

This uses the REAL reason: every baseline critical point at c was proved to lie in K, whereas x is outside K. It does not assert the strip avoids c at every s.

The task statement is unchanged; only repair the draft, compile and commit. Do not redo DS074/075 or add an assumption of regularity. No ordinary review wait.
