# H2 designed layout

Import `H2KJointLayout` from `fit/objects`. The one downstream layout is
`Poincare4D.H2K.jointLayout O B X` with `jointSlabs`, `jointPush`,
`yTriad`, `qTriad` and `zTriad`. These are closed on the anchored H1
output and the fixed E1 windows. B and X are the downstream triad slots.

`a2_on_joint` proves frozen A2 for this layout. The smooth squeeze, certified
short slabs and one composition of the ridge profiles are fixed by name.
Y⁺ and Q⁺ carry fresh cut and cap marks separated by transverse bevel strips.
Z uses its raw physical cap marks and the four slab product marks.

**B1.** Import `H2KJointLayout`. Use `jointPush` for the literal Y face ranges and prove the corner retractions and `Pi1Data` on these `yTriad` and `qTriad`.
**B2.** Import `H2KJointLayout` and `H2KRoundedAdapter`. `jointQInputFrom` and `a3_from_jointMarkSupply` use the exact Q⁺ marks and reviewed R3b boundary data. Their actual `JointMarkSupply` is open.
**B3/D1.** Import `H2KJointLayout`. Use its `zTriad`, B, X and the state on its Q⁺. E1Between is a B/X carrier obligation.

`joint_frontier_marked` supplies actual frontier coverage. From `marks/objects`,
`H2KMarkChamberCharts` supplies pointwise smooth charts on both corrected chambers,
including the index-zero Q⁺ bevel. `H2KMarkAtlasResidual` reduces assembly
of both pieces to the short-slab wall and rim charts.

The index-zero Y-away fit omits a certificate on `bottomExtra`.
`zero_fit_allows_singular_away_slab` in `H2KMarkSlabObstruction` proves
that the choice type admits an exposed singular contact. `zero_fit_admits_no_extra`
inhabits the proposed certified choice. See [marks/HANDOFF.md](marks/HANDOFF.md)
for the exact A3 status and the proposed design change.
