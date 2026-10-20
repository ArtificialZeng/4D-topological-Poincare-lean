# DS128 FINITE ORDERED TRANSVERSE LEVEL CROSSINGS

Exclusive DeepSeek scope research/git_deepseek/DS-128-finite-transverse-level-crossings/, isolated deepseek-4 branch. Real consumer: Codex regular_level_arc_transversality is constructing actual compact-supported perturbations of original physical-end arcs so the FIXED original height level is crossed transversely. The present independent real-analysis module proves those crossings are finite and ordered, for actual finite handle tracing on printed441 Freedman1982. It does not itself prove a transverse perturbation or handle exchange.

Exact first theorem, no desired finite-set input:
```lean
theorem finite_transverse_level_crossings (phi : Real -> Real)
  (hphi : ContDiff Real 1 phi) (a : Real)
  (htrans : forall t in Set.Icc (0:Real) 1, phi t=a -> deriv phi t != 0) :
  {t:Real | t in Set.Icc (0:Real) 1 /\ phi t=a}.Finite
```

Second mandatory theorem: from same data produce N:Nat and tau:Fin N -> Real with StrictMono tau and Set.range tau exactly that LITERAL crossing set. Empty crossing set must work N=0. With endpoint noncrossing assumptions phi0!=a/phi1!=a also record all enumerated values in Ioo01. No assumed Finite/DiscreteTopology/crossing enumeration as final input. Optional only after metadata: insert endpoints0,1 into ordered breaks and prove nolevel/single-sign on consecutive open gaps from continuity; do not delay the two mandatory exact targets for this.

Minimum read: Mathlib.Analysis.Calculus.Deriv.Inverse (lines106–122, HasDerivAt.eventually_ne), Topology.Compactness.Compact (1054 IsCompact.finite,1057 exists_nhds_ne_inf_principal_neBot), Topology.DiscreteSubset:53–74, finite order enumeration APIs if needed. Root actually checked HasDerivAt.eventually_ne: nonzero derivative gives forall-frequently z in punctured nhds x, phi z!=c for arbitrary fixedc. hphi gives continuous phi and differentiable everywhere. Crossing set is closed inside compactIcc; if it were infinite, compactness gives an accumulation point z IN set and NeBot(puncturednhds z inf principal crossings), contradict actual derivative isolation. This avoids inventing local globalinjectivity assumptions.

Prepared environment/build.py from existing official435 bank; source imports only relevant Mathlib, no whole repository read, no DG rebuild. Actual source + officialcompile + one all-owned std3/safety Audit. Write REPORT and READY_FOR_COMMIT immediately on mandatory targets success, before optional probes/gaps. Keep all prior DS127 WIP and do not edit that or any other scope, Git/index, accounts or budgets. Leave original theorem incomplete. This is an independent precise successor; it can run only after current slot lease really releases.
