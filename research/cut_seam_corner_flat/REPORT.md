# Round-disk seam corner coordinates

Author FINAL PASS. Source CutSeamCornerFlat.lean SHA3f7d9f1971077858ff4d8c5de91c133fede5923a254422d8b06a1c9bedc1d2ad,20public declarations. Official Lean4.35.0 fresh whole source zero diagnostics, all20 queries only standard3axioms,4955 actual headers/4991 tracked hashes unchanged. Evidence in evidence/verification.json. Independent review is separate.

The existing whole-plane cornerHomeomorph inverse, followed by nonzero multiplication of its second coordinate by -1/2, gives a genuine global homeomorphism flatten(tau,kappa)=(tau+kappa,max(-tau,kappa)). The explicit formula is proved by the two signs of tau+kappa. Its second coordinate is nonnegative precisely when tau<=0 or kappa>=0.

The deficit-radius homeomorphism sends kappa<delta to the strictly positive radius delta-kappa. Combining it with the entire short phase window and the native polar homeomorphism gives a genuine open embedding into the complex transverse plane. An independent affine longitudinal homeomorphism s=1/2-2tau and the real/complex coordinate reassociation give the actual three-dimensional parameterMap. flatMap is another open embedding from the same source, obtained from the whole-plane flatten map and open subtype inclusions. Both maps are proved open, not assumed.

The transverse norm is exactly delta-kappa, for all phase parameters. Consequently flatMap height>=0 is equivalent to original s>=1/2 or complete norm(u+i*v)<=delta. This includes the whole closed-disk edge and both sides of it, with no frozen angle. At tau=kappa=theta=0, flat coordinates are0. For every point of the radius-delta parameter circle, existing circle exponential surjectivity yields an angle making parameterMap center exactly that point at s=1/2. Positivity delta>0 is required for the center and circle coverage, not silently assumed for arbitrary delta in the general identities.

This batch proves the parameter model only. It does not identify the sphereBall union with this model or supply ambient local flatness, a global bicollar or framing. Those need the actual whole-union chart consumer.
