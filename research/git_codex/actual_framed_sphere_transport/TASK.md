# CX-ACTUAL-FRAMED-SPHERE-TRANSPORT

Owner Codex /root/native_spatial_field_peer. Exclusive new scope.

Consumer: actual smooth original belt/attaching S2 and its full normal tube
transported inside ONE genuine original regular closed band; Whitney and
2/3-cancellation preparation, not the Whitney theorem itself.

Dependencies: 2223bed1 actual same-flow regular level C∞ diffeomorphisms;
ddca62de actual native normal quotient bases/continuous TB representatives;
266ea225 ContinuousNormalFrame e with LITERAL mfderiv e range quotient.

CP1: for genuine actual-level Diffeomorph F and original smooth e, construct
transported ContinuousNormalFrame(F∘e). Vector = actual mfderiv F (C.vector).
Prove chainrule identifies mapped derivative range with ACTUAL target range;
quotient equivalence from dF then maps old basis; show exact representatives
and true target tangent-bundle continuity via actual tangentMap. No target
rank/frame/quotient equivalence as assumption.
CP2: internally produce regular-band F from original smooth g / compact
sublevels / original three-stratum regularity, consume old belt/attaching
normal data and original full normal tube. Preserve exact original normal
coordinate/inverse/zero-section formulas under composition.

Root separately supplies original M/h/p regular buffer/R consumers; no
repeated original-realization work here. Do not infer mutual disjointness
for differently transported tubes; no critical crossing, Whitney circle
framing extension, DET/cancellation/global product/Poincare claim.

Official435 owned-standard-three-axiom audit, immutable proof/handoff,
C index short window required. Do not change frozen mathematics.

## Final exact original-data terminal

```lean
theorem exists_original_morse_framed_band_transport {f₀ : P→ℝ} {f₁ : U→ℝ}
    (A : OriginalMorseData U g f₀ f₁)
    (hreg : ∀x,g x∈Icc a b→¬IsCriticalPointAt nativeModel g x)
    (hBreg : ∀x,f₀ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hTreg : ∀x,f₁ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    let R := originalRegularBand A hreg hBreg hTreg
    ∃B : SmoothTransportFamily U g A.smooth a b R,
      (∀c (D : MorseChart 5 2 two_le_five c fiveModel g)
        (hs : c+(handleRadius D)^2/2∈Icc a b) t (ht : t∈Icc a b),
          HasBandBeltFramedTransport B D hs t ht) ∧
      (∀c (D : MorseChart 5 3 three_le_five c fiveModel g)
        (hs : c-handleHeight D∈Icc a b) t (ht : t∈Icc a b),
          HasBandAttachingFramedTransport B D hs t ht)
```

Sources: actual mfderiv_comp chain rule and Mathlib Submodule.Quotient.equiv;
proved local/native tube and frame declarations in frozen ddca62de and
266ea225; original-data actual flow supplier frozen 2223bed1.
Acceptance: actual official435 compile, zero warnings, all-owned std3,
immutable proof and SHA-linked handoff. See verification.json/HANDOFF.md.
