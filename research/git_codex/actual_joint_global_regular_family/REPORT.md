# Actual global moving regularity on the same native W

Codex root, official Lean4.35.0. Import `NormalizedRegularFamily`, namespace `Poincare4D.ActualJointGlobalRegularFamily`.

`jointFunction_noncritical_of_isolated_band` covers the whole actual W: on the finite original kernels it consumes Codex `JointKernelRegularity`3c7f8a52; off those kernels it consumes DeepSeek DS076 `CriticalFiberCapture`ba70f91b. It does not assume uniqueness of a critical point at the isolated value.

`exists_actual_global_regular_joint_family` takes original JointFamily F, original regular endpoints, actual all-strata critical value c, η>0, original smooth g with compact sublevels. It internally isolates the finite critical value, chooses ρ=min(η,a/2), and consumes DS072 actual roundings. It produces actual globally smooth G, G₁=g, compactly supported spatial correction, joint compact sublevels and actual moving-strip regularity on W. No desired regularity or smallness conclusion is an external hypothesis.

`normalizedFamily A (x,s)=G(x,s)−c+(b/4)(1−2s)` is the same actual moving-level normalization. Joint compactness of {|H|≤2(b/200),s∈[0,1]} is proved from a closed subset of joint compact sublevels. Spatial derivatives agree with those of G and are nonzero in that strip. Its s=1 value is g−c−b/4.

All three final sources compile with zero warnings; all 11 owned/generated constants have only propext/Classical.choice/Quot.sound, and unsafe/partial/implementedBy/custom owned axioms are rejected. Audit-001 failed only because its expected count omitted three generated constants; Audit-002 counts and audits all eleven. Historical failed build logs are preserved.

Downstream Codex full-family5c931b63e additionally closes original bottom/top noncritical restrictions from DS0777fc76e2a5 plus on-support Codex proofs. Codex actual native pair743061b5 consumes this normalization. This scope does not construct a boundary-preserving nonautonomous flow, the finite global pair pasting, the full handle cancellation, or Freedman DET/product. The original theorem remains incomplete.
