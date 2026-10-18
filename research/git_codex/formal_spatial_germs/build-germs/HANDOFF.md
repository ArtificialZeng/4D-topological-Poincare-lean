# Actual formal spatial quotient — author compile PASS

`FormalSpatialGerms.lean` is stable. Namespace `LashofFormalSpatialGerms`.

`FormalRepresentative (E := E) P M Q X` stores original open `domain⊃X`, actual `base:C(P×domain,Q)` and actual `map:BundleMapRepresentative (FamilyBundle P M domain) τQ base`. `FamilyBundle/FamilyTotal` are the canonical AMBIENT tangent microbundle τM pulled back over P×domain; their physical tangent point remains M×M, not domain×domain. The elementary `spatialProjection` only forgets the domain subtype and uses its inherited topology.

`UniformlyAgree` uses ONE common open W containing X and ONE open set S in its actual pullback total space, containing the WHOLE section over P×W, with memberships in both original map sources and equal Q×Q values. Refl/symm/trans are proved. The transitive witness is the intersection of the two spatial domains and the pullbacks of the two S witnesses, using the compiled public RebaseRepresentative API. `formalSetoid`, `FormalGerm`, `germ`, `germ_eq_iff`, `exists_representative` expose the genuine quotient.

`exists_common_base_agreement` and `_of_eq` derive literal equality of the two original base maps on common W by evaluating agreement at the section; global base-map equality is not an input. `restrictRepresentative`, `restrict_agrees`, quotient `restrict`, and `restrict_germ` implement well-defined X⊆K spatial restriction with the same original representative data.

Only the original tangentMicrobundle model hypotheses are present: topological additive commutative group E, original topologies on P/M/Q, and ChartedSpace E M/Q. No metric, compactness, separation, expected regular family, extension/filler, formal fibration or horizontal equivalence premise is added. The point-fibre versus moving-base distinction remains as in FORMAL-NEXT.md; no differential descent is claimed here.

Official Lean4.35 first whole-source run-01 EXIT0/empty diagnostics (1.821s). PublicAxioms EXIT0: all24 explicitly named public API constants/types queried have only standard3 or fewer axioms. This is a normal authored source build and target query, not an independent all-owned or old-library audit. No old source was rebuilt; no Git/shared-cache/state file changed. Exact execution/environment and hashes are in adjacent JSON records.

Ready object prefix: `build-germs/objects`; also include read-only `build-rebase/objects` and its existing union, official toolchain lib/lean first, exactly as in environment.json. Root owns the next actual regular differential descent and parameter operations; this file is stopped for consumption.
