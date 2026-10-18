# Canonical actual point inverse / retraction / parameter naturality

Actual new module: `CanonicalPointInverse`, namespace `LashofFormalCanonicalPointInverse`.

```lean
pointInverse : FormalGerm (E:=E) A E E {0} → RegularGerms.Germ A E E {0}
pointInverse_regularDifferential (g : RegularGerms.Germ A E E {0}) :
  pointInverse (regularDifferential (E:=E) g) = g
pointInverse_reparam (F : FormalGerm (E:=E) A E E {0}) (q : C(B,A)) :
  pointInverse (reparam F q) = RegularGerms.reparam (pointInverse F) q
```

Here E is finite-dimensional real inner-product, A and B arbitrary compact Hausdorff parameter spaces. The original existing formal/regular spatial quotients and actual differential are used. The construction chooses only an actual already-produced `PointInverse` representative and takes its regular germ. The previously proved `point_inverse_unique` supplies the exact UniformlyAgree-setoid relation, so `Quotient.lift` defines a genuine function on the original FormalGerm. `pointInverse_eq_of_point_inverse F g hg` identifies the canonical result with ANY actual point inverse, not just the selected representative.

The retraction is genuine: for any original-domain regular representative g, `exists_uniform_differential_origin_source` pulls back the FINAL `ambientDifferential g.domain g.family` source to its fixed-zero fibre and applies the compact-parameter tube lemma. That actual neighborhood supplies both identical source memberships and literal equality, giving `PointInverse (regularDifferentialRepresentative g) g`. Quotient induction proves the terminal for every original regular germ. No global-domain g or desired inverse equation is an input.

Naturality is proved without choice-naturality or source-identification assumptions. `pointInverse_relation_reparam hg q` first produces a NEW uniform neighborhood for the actual selected differential of `g.reparam q`; it intersects that neighborhood with the old point-inverse neighborhood. The original formal source pulls back literally, and both differentials' actual paired-evaluation formulas give equality of values. Independence then identifies that real pulled-back inverse with the canonical inverse in parameter B. Thus arbitrary continuous q, including degeneracies and constants, is covered.

Official Lean4.35: `build/canonical-02.json` / `.log`, exit0, no elaboration diagnostics; three terminal transitive-axiom queries contain only propext/Classical.choice/Quot.sound. Only the new source was compiled. The earlier doc-comment/omit parser failure is retained and not used as a gate. No old library, source/main closure or private/generated census was re-audited. This is author compile/terminal evidence, not independent acceptance.

Usable new prefix: this scope's `build/objects`, then `build/environment.json`. INPUTS.json binds the assigned previous uniqueness source/object/freeze. SOURCE_FREEZE binds current source, exact successful record and new main object; all previous scopes remain untouched.

This provides the actual quotient point inverse, strict REGULAR-side retraction, and all-parameter naturality needed to build its simplicial action. It does not yet provide a FORMAL-side inverse homotopy or full differential homotopy equivalence. Two-sided comparison/realization, S2, global smoothing, DET, actual W product and Poincaré are not claimed. No Git/state mutation or other-scope edit occurred.
