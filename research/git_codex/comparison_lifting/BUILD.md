# Exact Kan comparison: build and scope

Terminal source: `GeneralComparison.lean`.
Terminal declaration: `LashofComparison.exists_comparison_of_homotopy_equivalences`.

It preserves the original arbitrary simplicial set K, supplies f1 with literal
f1 ≫ p = f2, and supplies a genuine homotopy h1 with literal h1.h ≫ q = h2.h.
The assumptions are the commuting square, actual horizontal inverse homotopies,
vertical Kan fibrations, and the two target Kan complexes. It assumes no desired
lift, representative, comparison triangle, or extension certificate.

The successful terminal build is `build-general/run-06.json` and `.log`: official
Lean 4.35.0, exit 0, no warnings/errors, terminal axioms exactly propext,
Classical.choice, Quot.sound. The earlier point build has two harmless style
warnings. Failed development attempts are retained locally and are not acceptance
evidence. The independent semantic review is separate from this author record.

## Reproduce in this workspace

From this directory run `python3 build-general/run.py`. The script constructs a
private union of the existing build objects, including their .ir.sig companions,
and compiles the actual terminal source. It never changes a shared cache.

The receipt records the actual executable, environment, source hash, command,
elapsed time and exit status. Mathlib is pinned at
56a005855ea17e0b0958f73ec801ae140b0a1679; Lean's official commit is
eb6cafb7290e8bd5f2937522d8d804f58f02bafc. The private object banks themselves are
not Git artifacts. A new machine must build the declared imports using those
pins; the symlink-union helper is a local incremental build, not a portable cache.

Owned module order after the earlier committed comparison/path/groupoid sources:

1. KanSingleEdge and SimplicialHomotopyGroupoid.
2. KanExactEdge (uses KanSingleEdge and the earlier KanPathLifting).
3. KanPointComparison.
4. InternalHomHomotopy and MappingParameters.
5. GeneralComparison.

Only actually missing unchanged reference imports were compiled: three
quasicategory files, five closed-functor support files, and 56 files required by
Mathlib's internal-hom Kan fibration instances. These are existing Mathlib
results, not new team mathematical results; the scoped build records identify
them. No whole-library audit was used for this milestone.

## What remains

This is the abstract comparison tool. It does not construct the actual regular
and formal germ simplicial complexes, their derivative equivalences and Kan
restriction maps, or extract raw representative equality on a common spatial
neighborhood. Those are the next genuine application inputs. S2, DET, Casson
standardness, and the original Poincare formalization are not closed by this
result.
