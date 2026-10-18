# Official Lean 4.35 fundamental-group compatibility port

Result: all four assigned files compile and all 18 public declarations pass axiom inspection in the isolated official stable environment. Only these four files under `stable435/differential-geometry/DifferentialGeometry/Topology/FundamentalGroup/` were changed. The original reference and rc3 sources were not edited.

The official environment reports Lean `4.35.0`, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The package context is `stable435/formal`, with its resolved official dependencies. This is an actual stable-toolchain check, not an rc3 result relabelled as stable.

## API change and repairs

Mathlib now defines the fundamental group as `CategoryTheory.End` of a fundamental-groupoid object. `End` is a structure with field `asHom`; it is no longer definitionally the raw hom type. The raw hom in this groupoid is still the quotient of based paths. All repairs explicitly cross this wrapper with `.asHom`, `CategoryTheory.End.of`, and `CategoryTheory.End.ext`. No new coercion, axiom, mathematical assumption, or weakened conclusion was introduced.

- `Nullhomotopy.lean`: unpack the actual endomorphism before choosing its path representative. Lift raw quotient equalities through `End.ext`; extract the raw path equality from a mapped-group equality with `congrArg End.asHom`. Both nullhomotopy/kernel conclusions are unchanged.
- `BasepointChange.lean`: wrap the same conjugated raw path class and prove inverse/multiplication identities after `End.ext`. The connector and its conjugation direction are unchanged. The explicit application formula now displays `End.of` and `g.asHom`, as required by the new type.
- `HomotopyEquiv.lean`: use the same fully faithful induced functor's bijection on raw morphisms. Transport injectivity and surjectivity to the endomorphism structures explicitly. The induced group map and prescribed basepoint equality remain exactly the original ones.
- `Product.lean`: apply the same raw path-product/projection identities to the underlying homs and wrap their results. The forward equivalence remains the product of the two actual induced projection homomorphisms. The simply connected-factor argument still uses the genuine subsingleton raw loop quotient; the inverse remains the product of the constant first loop and the supplied second loop.

The public declaration names, domains, geometric hypotheses, and mathematical claims are retained. Explicit raw-path expressions in application lemmas acquire the necessary wrapper syntax; no incompatible global simp or coercion instance was added for downstream code.

## Actual checks

Each target first built individually: Nullhomotopy 1918 jobs, BasepointChange 1669 jobs, HomotopyEquiv 1719 jobs, Product 1722 jobs, all exit 0. A subsequent recorded combined build also exited 0 with no errors. Its 13 replayed/import warnings concern Mathlib's new module-system import recommendation. No module-header/export changes were made merely to hide those warnings.

Independent direct elaboration of each of the four final source files exited 0 with an empty diagnostic log. The complete 18-declaration axiom inspection exited 0 and reported only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` occurred. The four modified sources and four original reference sources retained their pre/post verification hashes. A source scan found no proof placeholder.

Evidence is in `research/stable_fundamental_group_port/`: `verification.json`, `build.log`, the four direct-source logs, all-public `AxiomAudit.lean` and `axioms.log`, declaration list, exact pre/post hashes, and `changes.patch` against the untouched reference files. The files are frozen after this check.

This is a compatibility repair of the four existing mathematical modules. It neither changes Van Kampen nor establishes completion of the overall topological Poincaré formalization.
