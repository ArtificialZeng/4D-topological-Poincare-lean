# Actual global inward height and exact core/collar identification

Frozen source `formal435/Poincare4D/GlobalPlumbingInwardHeight.lean` SHA-256:
`054c7b88dcd102cced86340f86fe7f3a0b2dc72dc6ae85b43104253f2283188f`.
Official Lean 4.35.0-rc3 build passes (3422 jobs, zero warnings). All 39 public
declarations use only propext, Classical.choice, and Quot.sound. Seven tracked
source hashes were unchanged during final build and full-public audit. No
frozen prior source or aggregate was edited.

`height` is an actual quotient-descended real function on the actual compact
Space: min of the two physical local norms divided by r, or outside normal
norm divided by r. `localHeight_port` proves exact agreement on both actual
signed solid ports, and `continuous_height` proves continuity in the actual
quotient topology. On all Space, 0<=height<=1. `height_eq_zero_iff` identifies
its zero level with the image of the actual global singular disk.

`outside_mem_collar_iff` characterizes the entire retained compact collar by
outside base radius >=2, including its inner radius-2 face; localInclusion
is disjoint from it. `sideBoundary` is the actual boundary minus this collar,
and `offCoreAndCollar` is the actual Space minus the core and collar. The
latter is open. `height_sideBoundary` proves height=1 on the former, and
`height_mem_offCoreAndCollar` proves 0<height<=1 on the latter.
`inverseTime=1-height` is an actual continuous function taking its values
in Ico 0 1 on that open target.

The actual original local homotopy's two norm formulas show that the smaller
physical norm contracts by exactly 1-t, even when the other coordinate has
a different contraction factor. This gives `height_homotopy` for the actual
original descended global homotopy on all Space. Retained-collar membership
is preserved in both directions (`homotopy_mem_collar_iff`), not merely
forward. Consequently the open target remains invariant for t<1, and on
the side boundary `inverseTime(H_t(p))=t` exactly.

These are actual height, level-set, and homotopy statements. A deformation
retraction has not been asserted to be a collar: recovering a continuous
boundary coordinate and proving both global inverse identities are separate
obligations. No manifold, framing, or Casson-handle conclusion is assumed.
