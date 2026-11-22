# Fixed native common-chart capture after earlier moves

Author packet at base `584ffe9e6ebec6903294c0dca52630066162ae63`.
The original Global GPL statements, common capture `75603e1dbe`, refresh
`58fbfdccd5), and fixed-support Sard step `b65428f9e9` are pinned with author
receipts in `environment/ORIGINAL-BINDINGS.json`.

- `fixedChartPlan_holds` chooses one fixed open inner ball, compact closed
  cutoff-one ball and compact closed support ball in the original common
  chart. The outer support is inside the original movable region and the
  stored metric ball of radius `η / 2`. Compactness provides a chart margin
  on the original closed `2η) ball and a forward coordinate modulus on
  the closed `η) ball. The positive displacement bound also respects the
  original separation buffer. A point within that displacement of an
  inner hit is in the fixed cutoff-one ball.
- `MarkedWindowRefresh.trans` composes actual marked ambient and native
  maps and the same source/window/piece data, leaving each refreshed
  separation buffer to its own Problem. `fixedWindowRefresh_holds` uses the
  resulting cumulative displacement from the original map. It only calls
  the original WindowCapture coverage after returning to the original
  larger ball. The current first extensions come from the actual refreshed
  pieces, with unchanged compact subsets, source centres and original
  finite indices, and literal open-domain reads in the same common chart.
  The second captured pieces are the original ones. The theorem applies
  even when the current map has no incidence over the old centre.
- `FixedWindowCapture.covers_near` handles all true inner hits, including
  new ones after a further bounded move. The two displacement estimates
  and the original separation force both source points into their original
  windows. `exists_shared_sard` then uses the immutable indices and the
  actual current extensions. `active_after_lift` consumes the actual
  pasted cutoff formula and marked lift on the same fixed support and
  returns rank and both literal coordinate germs at every such new hit.
- `PreparedTile.refresh_one_common` takes the established stability
  certificate for the actual prior marked move. It reselects the first
  extension on the exact first compact projection of the old parameter
  pairs, while preserving those pairs, both source charts, the assigned
  common slot and the second piece. The prepared field follows from the
  native post-move determinant and genuine chart transition derivatives.
  `fixedWindowRefresh_afterOneCommonMove` is the direct consumer for a
  bounded actual earlier move and its original Problem refresh.

Remaining inputs are the original CommonCapture and the current Problem
with its actual cumulative marking and the stated strict displacement
bound. The tile consumer uses the earlier step's actual C¹ preservation
and terminal lift identity. Finite preplanned cover selection, simultaneous
budgeting of the steps and the global induction remain to be supplied.

## Verified source-bound exit

Official Lean 4.35.0 accepted all six module receipts under `build/` with
the 240 s wall, 8 GiB memory and 8,000,000 heartbeat bounds. The joint
audit checked the two frozen target types, actual supplier uses and the
safety closure of 121 owned declarations (49,282 reached). Its only
axioms are `propext`, `Classical.choice` and `Quot.sound`.

The sandbox denied creation of the linked worktree's Git `index.lock`.
The sources, objects, acknowledgement and receipts are available in the
assigned scope as an uncommitted handoff.
