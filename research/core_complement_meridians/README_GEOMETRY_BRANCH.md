# Geometry branch: actual complement fundamental groups

These frozen sources are authored by `geometry_replacement`; the other
sources in this shared directory are maintained by the root agent.
Canonical/reference sources and project configuration were not edited.

* `VanKampenKernel.lean` derives left-map surjectivity and the exact kernel
  normal closure for an actual group pushout whose right overlap map is
  surjective. `openCover_surjective_and_kernel` consumes the proved qinz
  van Kampen square. No kernel or normal-generation output is stored as a
  presentation assumption.
* `TubularDiskComplement.lean` proves the embedded proper-disk base case:
  an actual open global tube, its literal zero-section equation, and a
  geometric dual sphere whose full disk patch has the same normal
  parameters imply that the actual complement inclusion induces a
  bijection on fundamental groups at the specified meridian basepoint.
  Complement density, path connectedness, overlap coordinates and its
  cyclic group nullity are all derived. This is not the general immersed
  normal-crossing theorem.
* `LocalNormalComplementSurjectivity.lean` proves that the actual small
  normal-chart basis passes to every open subspace, derives complement
  density and path connectedness, covers only the compact image of a loop
  by finitely many small charts, and lifts that loop class through the
  actual finite region. The surface itself need not be compact. The
  connected-open-subspace corollary is the overlap-surjectivity input to
  the root agent's finite kernel argument.
* `LocalNormalMeridianNullity.lean` proves `good_of_geometric_dual` directly
  from an actual sphere patch, and `good_crossing_chart` from Good points
  on the two noncrossing axes. Both use the actual once-around normal
  circles and the proved local π1 generators. The entire chart complement
  is identified through the same actual chart before all its based loops
  are transported; the result is not restricted to a displayed family.
  The seed has no loop-nullity or arbitrary-long-normal-tube input.

The root agent's normal-chart, finite-region, geometric-dual, connectedness
and propagation modules are explicit raw research dependencies. These
results are direct official Lean 4.35.0 source checks and all-public axiom
queries (standard `propext`, `Classical.choice`, `Quot.sound` only), not an
independent peer or full recursive dependency-hash audit:

* own first two sources: `verification.json`, `source-freeze.json`, 14 public;
* loop compact-factor source: `source-freeze-local.json`, 9 public;
* actual local seed/crossing source: `source-freeze-meridian.json`, 4 public.

The old tube-conditional development is preserved as
`TubeNormalMeridianNullity.lean.wip`; it is not compiled or imported by the
final branch and is excluded from the frozen source scope.

The geometry that turns an algebraic dual into a geometric dual by
Casson's moves, proper-boundary transport, and the deeper reembedding and
shrinking theorems are separate obligations. None is claimed here.
