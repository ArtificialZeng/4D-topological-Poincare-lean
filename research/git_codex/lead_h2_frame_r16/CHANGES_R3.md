# H2 frame R3 changes

The R1 and R2 freezes and environments are preserved. R3 builds under `r3/`
against the R2 environment. [CONSUMERS_B3.md](CONSUMERS_B3.md) records the
dependency check before changing B3.

| R2 declaration → R3 declaration | Exact change |
|---|---|
| Hunt modules → `H2FHuntB3R3`, `H2FHuntLabelsR3` | Recompiled local reproductions of the accepted proof terms. The labels reproduction imports the existing H3/COMPARE path for `SlabLevelsR2` in place of the heavier H345 import. All reproduced theorem statements are retained. |
| `B3aTargetR2` → `B3aTargetR3` | The native product-extended one-layer adjunction is the same statement. |
| `B3bTargetR2` → `B3bTargetR3` | `B3CellMatchingR3` replaces equality of each final and native cut range with inclusion of the native cut into the same canonical trace. Exact ambient critical-centre equalities remain. `B3OpeningR3` retains the exact smooth time-one opening and the exact transported native height. |
| Implicit whole-chunk orientation → `ZFaceSideOrientationR3` and `ZOrientationR3` | The lower and upper physical traces are exactly the intersections with the prescribed physical ends, bottom/top in the even case. The two side marks are exactly their side-chart endpoint sets. Physical endpoint order records the same direction inside the collar. This allows endpoints of an opened side to lie inside the collar. |
| Optional `H6ConsecutiveWindows` → `FrameChecksR3.consecutive` | Each finished raw shell ends at the first cut of its successor. Both checks are on the same window family. |
| `Diagram106Labels` → same parameter with `LabelsAdmissible` | Both inherited bars are nonempty at each slot that requires inheritance. This is exactly the missing list condition violated in the hunt. The printed label data remain an input. |
| `LegacySlabsR2` / `E2IncidenceR2` → `LegacySlabsR3` / `E2IncidenceR3` | Footprint, away and applicable inheritance checks read index zero. A nonempty footprint bar has a resident. The S³ predecessor-difference clause applies at positive indices. Inheritance applies only when the slot is neither S³ nor one of the three away slots. |
| `FrameDataR2` / `FrameChecksR2` → `FrameDataR3` / `FrameChecksR3` | The caller passes the windows, layout, slabs and push explicitly, and the remaining witnesses are indexed by those choices. The lead's intended caller is `H2J.jointLayout` and its slabs and push, with A3 still open there. |
| `blueprintR2`, tail and export readouts, `H2LeavesAtR2`, `H2LeavesR2` → corresponding R3 declarations | Same frozen `BlueprintR21`, `H2TargetR21`, canonical exports, and enlarged `classToTailTargetR21`. The H3, selected-index and H6 raw-cut readouts use the same R3 blueprint. |
| A1, A2, A3, B1, B2 output, C1, C2, D1, D2, A4, B4 | The h2-side predicate signatures are reused. B2’s producer uses R3b. `a2_from_jointCorrection` gives the A2 rebase once the actual joint correction is supplied. |

The owner must fill the figure facts recorded in [LABELS_NEEDED.md](LABELS_NEEDED.md).
