# LEAD-R16-CX-H1-I5, continuation 3 (time box: 100 minutes) — the planar leaf: weakest sufficient form, provider, proof

`COMMON_R16.md` stays binding (non-vacuity rule at its end). Same scope, prefix `I5X`. Run 2 is accepted (gate pending):
`i5GeometryW R` follows from `I5C.TransverseDiskApproximationLeaf U` and `I5X.smoothPlaneSchoenfliesLeaf`. The first is the global
disk-approximation leaf shared with I3 (general position; another worker). You take the second.
Direction of the lead: a full smooth Schoenflies theorem (the closure of the bounded side of a smooth Jordan curve is
diffeomorphic to a disk) is a large library; your innermost-contour argument very likely needs much less.
Targets, in this order; stop one only at its strike limit:
T1 (first 20 minutes). `PLANAR.md`: exactly which consequences of `smoothPlaneSchoenfliesLeaf` the proof of
    `rankCostAtLeastTwo_of_smoothPlaneSchoenflies` uses (e.g. the contour separates the plane into two components; the inner
    side is relatively compact, connected, simply connected; a collar of the contour inside; a subdisk carrier for the surgery
    with a smooth parametrisation only near its boundary). Restate the leaf in its WEAKEST sufficient form
    (`I5X.innermostContourLeaf`, frozen) and re-prove the reduction on it.
T2. Providers in the tree — search before proving: Jordan-curve and planar packets of the Casson lanes ("actual translated
    Jordan curves", the lifted cylinder nesting in `lead_casson_actual_whitehead_*`), the stopped Moise port
    (`/Users/zeng/Lean4D-worktrees/codex-casson-loop-theorem`: is a planar Schoenflies or Jordan theorem among its 514 modules, and
    does it compile on its own?), the I5 paired run (`codex-desk/research/git_codex/lead_h1_i5_chain_r16`: `InnermostSubdiskLeaf`
    drafts), Mathlib (winding numbers, `Complex` simple connectivity, the Riemann mapping material if any). List each with
    file, statement, and whether it applies.
T3. Prove `innermostContourLeaf` (for transverse smooth contours in the open unit disk, which is your situation: a regular level
    set of a smooth function on a disk — use that structure: a compact regular sublevel region is a smooth compact surface with
    boundary; an innermost boundary circle bounds a region on which the function has no other boundary component; argue with
    the function, not with an abstract Jordan curve). Or the compiled reduction with the residual frozen.
T4. `i5GeometryW` from `TransverseDiskApproximationLeaf U` alone, if T3 closes. Audit `I5XAudit3`.
