# Root handoff — author complete, released for hosting

Import `CurvedGlobalMain`; open `Poincare4D.ActualCurvedPhaseGlobalRoot`.

- `actual_curved_phase_global_for_local beta hnorm hre L` returns one positive
  delta strictly below the SAME supplied L.delta, with globalBranchControl for
  the SAME unchanged L.branch.
- `actual_curved_phase_global_root beta hnorm hre` is the primitive entry:
  it actually supplies `actual_curved_phase_local_implicit`, returns that L,
  and returns one positive common delta with the same global output. There is
  no local-root, compact-success or exponential-inverse input.
- `globalBranchControl L delta` includes strict angle/vertical boxes, actual
  C1, actual invertibility of the real phaseLift Frechet derivative, and the
  exact global zero iff on all `Circle × [0,2]` for every signed epsilon with
  `abs epsilon<delta`. Epsilon zero and both vertical endpoints are covered.

The neighborhood is the genuine open image of L's actual ball under
`phaseMap(t,v)=(Circle.exp t,v)`. Compact control supplies eta; the actual
delta is `min(eta/2,L.delta/2)`. Image membership gives a real lift inside the
same L ball; `phaseLift_exp` and L.unique identify it with the SAME branch.
The reverse implication uses L.root. No global exp inverse or global exp
injectivity is used. No integer frequency occurs in delta.

Raw `fa21210617ef4cc98e21af1ff56759c9ad234c57`: all ten frozen files unchanged.
Dependencies are fixed source-byte packets: local IFT
`cb4fc3fa403ebe1f0909fc2ec4a4463d998b7d02`, compact control
`1e4000f665bfebb1feed9f6b6e49a613f322d7c1`, phase
`74aa4378f4e5ffcfc6879c141156315758f7376e`, physical
`eee687281336fe3d1984558d341c01e5cc171404`.

Final Target001/Neighborhood001/Core001/Main001/Audit001 all actual first-call
ZERO/std3, no warnings. Five official435 compiler calls, zero ordinary
failures, zero guard hits. Full owned gate ALL19/private0/generated4; complete
actual used value-and-type closure33474; all26 required suppliers; 2exactraw
and 1expanded primitive literal. No unknown closure constant was skipped.

Final local binder PASS: all five owned source/object/success-receipt/
snapshot/log/environment/wrapper bindings and twenty-two selected foreign
module bindings, exact four proof-source packets and raw Git bytes. Parent
provider/alias/guard order is unchanged; the compact packet's unique paths
are explicitly appended after the complete inherited order. Shared official
library and inherited alias/cache limits are documented; no fresh full-library
source rebuild is claimed. `HOST_COMMIT_FILES.json` gives exact paths/hashes.

The author releases this exclusive scope. No owned Lean compiler remains.
No commit, spawn, foreign write, provider replacement or account/guard change
was performed. Independent semantic acceptance is pending and must be carried
out by another reviewer.

This packet does not count actual integer-frequency/source roots, prove
whole-cap curved-torus clearance, independent Whitney framing, integer zero,
DET/Casson or the original theorem. It does not relabel old flat counts.
