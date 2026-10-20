# DS-129-FINITE-NEGATIVE-EXCURSIONS

Owner DeepSeek; only research/git_deepseek/DS-129-finite-negative-excursions/ in deepseek-4. PriorDS128 completed855f030f73e74330b239e2e28a1c354d547477f5, import its FiniteTransverseLevelCrossings module from existing object bank. No repeat finiteness/enumeration producer, no root/other Lean edits, no whole-project search or rebuild.

Consumer: split the actual fixed-level transverse physical-end arc into finitely many pieces outside the next tail, retaining exact original endpoints at the SAME level. Freedman1982 p441 physical-end arc tracing. Scalar real calculus itself uses Mathlib IVT and local nonzero-derivative sign change.

CP1 genuine helper: for continuous phi and l<r, if forall t in Ioo l r, phi t != a, prove either forall t in Ioo l r, phi t<a or forall t in Ioo l r, a<phi t. Reuse existing Mathlib theorem if exact.

Mandatory final theorem finite_negative_excursions: phi:R->R, ContDiff R 1 phi, a:R, htrans:forall t in Icc 0 1, phi t=a -> deriv phi t !=0, h0:a<phi0, h1:a<phi1. Produce N:Nat and l r:Fin N->R such that (forall i, 0<l i and l i<r i and r i<1 and phi(l i)=a and phi(r i)=a and deriv phi(l i)<0 and 0<deriv phi(r i)) and (forall i j, i<j -> r i<l j) and {t:R | t in Icc 0 1 and phi t<a}=UNION i, Ioo(l i)(r i). N=0 handles an empty negative set.

No finiteness, enumeration, component pairing, negative-interval decomposition or derivative-sign certificate may be a final input. Internally consume DS128 output. Sign constancy follows IVT on crossing-free gaps; nonzero derivative gives actual opposite sides of a at each crossing, hence ordered alternating negative excursion pairs.

Commit handoff protocol: actual primary and ALL-owned std3/safety build first, then IMMEDIATELY write READY_FOR_COMMIT.json with exact repo-relative files/source_files/full primary successful build/next_step. Do not spend all steps on optional probes after success. Existing environment/build.py ready. If final proof not closed, preserve compile-passing CP1 and actual exact residual statement; never sorry or change hypotheses. Do not claim original theorem/handle/Whitney/DET complete.
