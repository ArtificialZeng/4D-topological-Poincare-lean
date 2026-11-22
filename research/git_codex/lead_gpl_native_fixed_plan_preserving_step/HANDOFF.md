# Fixed-plan native Sard step preserving prepared tiles

Author packet at base `734eb3db12641ab46864865f81497912da0f6c70`. It uses
the pinned original fixed capture `eb7836a38f55fd33df9a35d4e03557183ef3a31f`
and the prior fixed-support Sard chain `b65428f9e9`. Source, object and
author receipt bindings are in `environment/ORIGINAL-BINDINGS.json`.

- `plannedSardSeed` selects one classical all-vector family from the given
  original chart plan and current unchanged window geometry. Its support
  is the literal original `L.outer`. The ambient cutoff and its pasting
  are fixed across vectors. The bounded smooth continuation on the vector
  space is the identity on the open parameter ball. The real marked native
  family fixes all points off that support and is the original current map
  at zero.
- `plannedSardStep_holds` consumes the actual cumulative marking and a
  budget `b < L.δ`. It uses `fixedWindowRefresh_holds` on the original
  immutable indices and the actual current first extensions. It calls
  `finite_prepared_tiles_c1` on the planned family before selecting the
  shared vector. At every real actual terminal incidence in the fixed
  inner neighborhood, `active_after_lift` supplies exact coordinate
  germs and rank, which transfer to native `TransverseAt`. The step
  does not require a current hit at the original centre.
- The selected lift supplies the actual Problem refresh and the new
  prepared tiles. Each tile retains its compact parameter pairs, fixed
  second piece, first chart centre and slot. The first piece is refreshed
  on the exact first compact parameter projection; its rank follows from
  the actual native post-move certificate and the genuine chart
  derivatives. The refreshed Problem retains the original geometric
  markings and its prepared neighborhood from the supported refresh.
- The cumulative state is the exact composition of both ambient and
  native maps. Its compact support is the previous compact support
  union the given `L.outer`. Off this union both directions fix all
  points. Both directions of the cumulative displacement are strictly
  below `b + stepBudget ≤ L.δ`. The chosen budget spends at most half
  the remaining plan margin and respects the requested tolerance and
  current chart and separation margins. `plannedSardStep_from_strict`
  obtains a numerical starting budget from a pointwise strict bound
  using the given earlier compact support. `CumulativeWindowState.initial`
  is the literal original state with empty support.
- `originalIncidenceCover_holds` chooses finitely many plans at original
  incidences outside the original prepared open set. A positive gap on
  the compact window pairs outside this cover yields one near-incidence
  radius bounded by all of its plan budgets.
  `OriginalIncidenceCover.localizes_marked_hit` consumes this gap for
  an actual small marked composite and its true final hits.

Remaining inputs for a step are an immutable original plan, an actual
cumulative marked state with compact allowed support, a sufficiently
small cumulative displacement and finitely many actual current prepared
tiles. The finite iteration, the creation of prepared tiles on the
compact parts of newly processed neighborhoods, preservation in the
original prepared region through the whole iteration, and full joint
isotopy and finite-intersection assembly remain further consumers.

## Verified source-bound exit

Official Lean 4.35.0 accepted the six final `build/*-001.json` receipts
under 240 s wall, 8 GiB memory and 8,000,000 heartbeat limits. The
joint audit checked the exact frozen family and step target types,
the actual supplier uses and the safety closure of 162 owned
declarations (50,573 reached). Its only axioms are `propext`,
`Classical.choice` and `Quot.sound`.
