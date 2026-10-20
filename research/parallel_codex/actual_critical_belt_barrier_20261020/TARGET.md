# SAME-Dq incoming chart-ball barrier

Owner: internal Codex arc_api_hint. Exclusive new scope only.
Pinned suppliers: local complement `90dd70f66`, actual tube clearance `e109a6dae`.

The intended primary theorem, for the SAME original Dq, is:

```lean
theorem incoming_closedChartBall_in_closed_attachingTube
    (D : MorseChart 5 2 two_le_five c I f) {rho s : ℝ}
    (hrho : 0 < rho) (hrhor : rho < handleRadius D)
    (hs : s ≤ D.R) (hcut : s^2 ≤ 2 * handleHeight D + 2 * rho^2)
    (x : AttachingLevel D) (hx : x.val ∈ closedChartBall D s) :
    ∃ w : AttachingTubeDomain D,
      ‖w.1.val‖ ≤ rho ∧ attachingTubeMap D w = x
```

Here `closedChartBall D s` will be the IMAGE under the actual original D.chi
of the compact model set `{y | morseNorm 5 y ≤ s}`, not an assumed tube
factorization. Its equivalent target/inverse-chart characterization,
compactness and closedness will be proved. Radius below the original smooth
chart source will be produced internally by
`barrierRadius D rho = sqrt (2*handleHeight D + rho^2)`.

For 0<rho<handleRadius D, the chosen squared radius lies strictly between
2h and 2h+2rho^2 and below the existing chart complement radius squared.
The final geometric avoidance conclusion will consume the actual closed
attaching-tube clearance and prove disjointness of the WHOLE original old
compact belt from this chart-ball carrier. Original JointFamily chart-target
interior geometry will supply native interior and physical-end disjointness.

No field/flow/calculus construction, replacement chart, equal-energy model,
hidden tube-factorization premise, or Whitney/cancellation assertion belongs
to this task. Target signatures may be generalized only without strengthening
the inputs or weakening the SAME-D original-geometry conclusion.
