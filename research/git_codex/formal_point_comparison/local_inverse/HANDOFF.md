# Uniform original zero-fibre inverse — actual author result

Terminal: `LashofFormalPointLocalInverse.exists_regular_point_inverse F` in `LocalPointInverse.lean`. Stable point constructor: `originFibrePoint U h0 a y = ((a,0_U),(0,y))` in the actual ambient family total space.

For E a finite-dimensional real inner-product space and A an arbitrary compact Hausdorff space, the input is ONLY `F : FormalRepresentative (E:=E) A E E {0}` on its actual domain U. The result produces an actual `LashofRegularGerms.Representative A E E {0}` g, ONE open W⊃0 with W≤F.domain and W≤g.domain, the original central base equality g(a,0)=F.base(a,0), and for every original a and y∈W:

1. the original F zero-fibre point belongs to F.map.source;
2. the g zero-fibre point belongs to the FINAL `ambientDifferential g.domain g.family` source;
3. that actual differential value equals the original F value.

The proof first constructs the exact intrinsic τU adapter by inserting original subtype coordinates into ambient E×E; its source is the inverse image of the actual F source. It calls the accepted `ActualPointGermInverse.exists_fixed_point_derivative_inverse`, which itself uses the actual local regular realization, with no globally extended f on E. A genuine homeomorphism between the returned open-subdomain image in E and the original open subtype restores the existing regular-germ carrier and its actual total regularity. Since the selected source of the final ambient differential need not equal the old intrinsic differential source, the proof separately applies the compact-parameter tube lemma to that FINAL source and intersects this neighborhood with the original value-agreement neighborhood. Neither source is silently identified.

This W is directly suitable for the later common convex-ball shrink and the common t=1 endpoint of contracting BOTH F and Dg: `Dg(a,0;0,y)=F(a,0;0,y)`. It is not moving-base UniformlyAgree and not a formal homotopy by itself. No simplicial inverse, d-equivalence, global realization, S2 or Poincaré conclusion is claimed.

Official4.35 actual records: `build/inverse-04.json` and `build/terminal-01.json`, both exit0, no elaboration diagnostics, standard-three terminal transitive axioms. The reader compiles the exact general type plus a genuine original-ℝ/Unit example starting with actual identity differential data and recovers a produced regular family equal to identity on a nonempty neighborhood of zero. Earlier elaboration failures remain preserved; no proof hypothesis was strengthened to resolve them.

Usable prefix: this scope's `build/objects`, followed by `build/environment.json`. It inherits the existing formal_closed_pasting environment and adds the actual_point_germ_inverse_peer prefix only for its missing flat module. Direct old source/main bindings and exact peer control hashes are recorded in INPUTS.json; the old library was neither rebuilt nor re-audited. This is author compile + terminal evidence, not independent acceptance. Source/receipt/object bindings are in SOURCE_FREEZE.json. No Git/state or other-scope mutation was made.
