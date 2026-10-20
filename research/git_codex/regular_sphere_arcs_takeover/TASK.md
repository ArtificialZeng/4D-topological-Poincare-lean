# DS096 regular sphere arcs — isolated Codex takeover

Owner: Codex subagent, namespace Poincare4D.RegularSphereArcsTakeover. Scope: this directory only. No Git/index changes and no edits to the preserved external DeepSeek worktree.

Target is the unchanged DS096 packet at integration/coord/dispatch/deepseek-regular-sphere-arcs/BRIEF.md. First produce an actual polynomial γ:ℝ→ℂ with endpoints, global injectivity, global ContDiff∞, everywhere nonzero derivative and finite avoidance on Icc 0 1. Then pull it back to the actual CellBoundary 3 using the actual stereographic coordinates. The ambient sphere-valued curve has the same global regularity and its finite avoidance includes both endpoints.

The final theorem is `Poincare4D.RegularSphereArcsTakeover.exists_regular_smooth_sphere_arc_avoiding_finset (F : Finset (CellBoundary 3)) (x y : CellBoundary 3) (hxy : x ≠ y) (hx : x ∉ F) (hy : y ∉ F)`. It returns Γ:ℝ→CellBoundary3, Γ0=x, Γ1=y, Injective Γ, ambient ContDiff∞, ambient deriv≠0 for every real parameter, and ∀t∈Icc0 1, Γt∉F. No desired curve/regularity is an input.

Preserve and credit DS096 Probe-006 and DS093 actual pole construction; use the existing polynomial and finite bad-parameter selection. No quotient-circle proof, corner rounding or Whitney disk is included.
