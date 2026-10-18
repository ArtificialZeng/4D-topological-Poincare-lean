# CX-FORMAL-SPATIAL-GERMS — actual carrier and simplicial functor

Owner: Codex. Original source: Lashof printed pp293–296; exact definition
correspondence and previous API gap in ../germ_simplicial/FORMAL-NEXT.md.
This task constructs the actual natural differential and an actual formal spatial representative using ambient
tangent microbundles, a uniform-neighborhood Setoid/Quotient, spatial
restriction and arbitrary continuous parameter pullback, then the literal
coordinate-simplex functor and restriction natural transformation.

Terminal names: LashofFormalSpatialGerms.FormalGerm, germ_eq_iff,
exists_common_base_agreement, restrict, reparam_id, reparam_comp,
restrict_reparam; LashofFormalGermSSet.formal, formal_face, restriction.
The new exact statements and hypotheses are in the five source files
listed in SOURCE_FREEZE.json. No Kan/filler/realization/HE field is supplied.
Actual differential endpoints: LashofFormalGermSSet.differential and
differential_restriction, under original M MetrizableSpace. The ambient
source adapter and uniform germ descent are proved. Consumer: subsequent
formal horn/comparison application. Formal Kan/fibration and horizontal
homotopy equivalences remain separate open obligations.

All five sources have matching official435 successful source builds and
standard-three terminal axiom checks. Dependencies were reused read-only;
no new whole-library audit or unconditional S2/Poincare claim. Source and
record hashes are frozen; milestone semantic review is separate.
