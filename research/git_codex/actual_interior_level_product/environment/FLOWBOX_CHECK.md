Bounded local supplier check (no dependency rebuild):
- Mathlib Geometry/Manifold and Analysis/ODE filenames: no FlowBox theorem.
- DG Topology/Morse/Handle/Partners/PartnerBirth.lean:180 exists_flowBox
  requires MorseStrip, GradientLikeStrip and protected trajectory clearance;
  these are not raw inputs and its source is a chosen model chart.
- DG Analysis/ODE/Flow/Planar/PlanarFlowBox.lean:13
  exists_smooth_planar_flowBox is for a complex planar flow, not the actual W.
Use the task-prescribed compact closed-time room and the proved actual unit flow.
