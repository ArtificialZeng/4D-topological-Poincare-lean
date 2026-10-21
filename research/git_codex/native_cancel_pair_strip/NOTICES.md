# Reference attribution

`source/NativeCancelPairSubstrip.lean` specializes the boundary-independent
substrip transfer proof from qinz1yang/differential-geometry,
`DifferentialGeometry/Topology/Morse/Strip/Substrip.lean:35–99`, pinned commit
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`, under Apache License 2.0
(`LICENSE.reference`). Changes: owned namespace/private helpers, literal native
fiveModel and capped cylinder, explicit conditional modification producer,
and internally produced cone/Good/Flow in the separate native Core. The
reference substrip compiled module was absent; no dependency was rebuilt.

The consumer construction follows `CancelIndexZero.lean:23–26` and
`CancelPair.lean:33–52`, using the actual native producers in place of the
reference boundaryless cancellation pipeline. No reference source was edited.
