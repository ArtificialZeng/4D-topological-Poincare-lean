# Bounded finite point move — AUTHOR VERIFIED

The new actual producer `BoundedFinitePointMove.exists_finite_point_move` constructs a homeomorphism of E4 mapping an original finite injective configuration a to prescribed fresh injective targets b, fixing an original finite protected set F. Both configurations lie in the same original open ball. The closure of the moved set is proved compact and contained strictly inside that original open ball. Cross-freshness is the explicit condition `forall i j, a i != b j`; no desired homeomorphism, local-move certificate or fitted ball is supplied.

The one-point theorem has the same support conclusion for arbitrary original p,q in ball(o,R) minus F. The finite theorem permits n=0; no unnecessary positive-radius premise is needed in that case. For nonempty configurations, the given membership forces the required positive radius, and freshness forces a genuine move. The actual compiled n=1 calibration moves 0 to the unit coordinate vector e, fixes -e, proves the homeomorphism is not the identity, and places the compact moved closure inside ball(0,2).

## Actual proof

A local explicit map is built from phi(x)=max(0,r-dist(x,p)) and v=r^(-1)*(q-p). The bump phi is 1-Lipschitz, and dist(q,p)<r gives norm(v)<1. The previously accepted smallPerturbationHomeomorph constructs x->x+phi(x)*v with its genuine inverse. It sends p to q and fixes the entire complement of ball(p,r). This uses ordinary Euclidean completeness and normed-space structure, without a global manifold PL instance.

An open-orbit argument, adapted and credited to the reference AmbientPointMove, extends these actual local moves throughout a preconnected open set. The actual whole-space-to-ball open embedding transports the complement of a finite preimage to ball(o,r) minus F. Rank(E4)=4>1 supplies path connectedness of the finite complement. Selecting max(dist(p,o),dist(q,o))<r<R gives a smaller closed ball controlling the moved closure, so compact support lies strictly inside the original open ball rather than merely inside its closure.

The finite induction first moves the tail while protecting a0, then moves a0 to b0 while fixing the already reached targets. Source injectivity and cross-freshness justify the first protection; target injectivity justifies the second. The composite moves every ORIGINAL source to its ORIGINAL prescribed destination and fixes F. Its moved closure is contained in the union of two compact moved closures already inside the original ball.

`PROOF_NOTES.md` gives the source-backed construction and attribution. The proof does not assume a point-move or homeomorphism certificate. CompactSupportExtension was read as the later chart consumer; it is neither imported nor made a premise in this Euclidean producer. The enclosing-cell producer DS010 remains separately owned work.

## Dependency route and bounded stop

The initial plan to import original AmbientPointMove reached 100 new unpaired source files (23,209 lines) with 16 unvisited frontier modules. No such reference was compiled. `REFERENCE_CLOSURE_PREFLIGHT.json` preserves this bounded read-only stop. It exposed a different flat PL dependency route from the accepted bank's approximation modules.

The final proof instead imports the already independently compiled DifferentialGeometry SmallPerturbation reference and existing Mathlib connectedness/ball APIs. The orbit argument is adapted locally with explicit credit, rather than claiming that the heavy original AmbientPointMove source was accepted. No new reference rebuild was required. This was a dependency change, not a weakening of the mathematical target.

## Official formal gate

The successful gate is `formal_02/`: official Lean 4.35.0, complete 224-line source, initially empty target slot, fresh1 with zero diagnostics. Source SHA is `043141dedccc6fffe6dec5ecf12279cad6603a2a3685e654290f983c0f952962`. The target object SHA is `1ae6a911b2acd384e2fd728886011698ca47bf6d3a06f724d0d2ad25b0a2520c`.

All 10 stored owned declarations were audited: 5 public and 5 internal, including 2 private declarations. An independent module-indexed enumeration gives exactly the same set. No owned axiom, unsafe, partial or implemented_by declaration is allowed. All transitive axioms are among propext, Classical.choice and Quot.sound. The native reader prints the exact one-point, finite-configuration and actual nonidentity calibration types and their axioms. Reader output has no warning/error headers.

Actual loader: 4,870 modules = 1 new target + 4,869 inherited exact source/object pairs. All 29,209 selected old native-family files are bound, including available ir.sig companions; all 34,102 controlled hashes and selected physical paths are fixed before/after. The actual old closure has EMPTY intersection with the rebuilt277 batch. All its rows are `READ_ONLY_UNAFFECTED_OLD_CENTERED_BANK`. Thus the separate ten-companion reference disposition is not used by this target's actual dependency closure. No live cache discovery prefix, development output, DS006 mixed bank or target fallback is eligible. The only old prefix is the frozen `centered_fresh_reference_gate/fresh_gate_02/objects`; the old acceptance boundary is inherited, not represented as a new whole-library rebuild.

The first formal harness attempt stopped before any Lean command because it expected the inherited FINAL file table to be a dictionary rather than a list. It is preserved under `evidence/` and `FORMAL_ATTEMPT_01_FREEZE.json`. The corrected parser uses a new empty `formal_02` directory. This is an instrumentation issue, not a mathematical failure. Six development snapshots preserve API/type-inference corrections, the successful one-point and finite stages, and the calibration's initial inference/linter diagnostics. The final source removes the last unnecessarySimpa warning without disabling a linter. No further compilation followed the successful formal gate.

## Attribution and remaining boundaries

This is an AUTHOR result only. Independent semantic/kernel review and root integration remain separate. DifferentialGeometry contributors retain credit for SmallPerturbation and the adapted AmbientPointMove orbit argument; Mathlib supplies its normed-space, inverse-function, connectedness and ball-homeomorphism APIs. The older contractible-core peer produced the exact imported SmallPerturbation object, as retained in the source/main ledger.

The finite center-compression consumer may later transport this compactly supported map through an actual Euclidean chart using the already proved extension theorem. This result does not supply the finite enclosing cell, choose fresh destinations in an arbitrary manifold overlap, move or engulf whole prescribed holes, build an infinite locally finite family, establish S2, or prove the original Poincare theorem. All other sources, caches and frozen evidence remained read-only; no Git operation was performed.
