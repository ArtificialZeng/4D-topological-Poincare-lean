# Actual point inverse uniqueness / independence

New source: `PointInverseUniqueness.lean`, namespace `LashofFormalPointInverseUniqueness`.

Stable public API:

```lean
PointInverse F g : Prop
exists_uniform_origin_agreement (hF : UniformlyAgree F1 F2)
point_inverse_unique (hF : UniformlyAgree F1 F2)
    (h1 : PointInverse F1 g1) (h2 : PointInverse F2 g2) :
  LashofRegularGerms.germ g1 = LashofRegularGerms.germ g2
exists_point_inverse (F : FormalRepresentative (E:=E) A E E {0}) :
  ∃ g : LashofRegularGerms.Representative A E E {0}, PointInverse F g
```

PointInverse contains ONLY an actual original open W⊃0 included in the original F/g domains, and for every original parameter and y∈W both original zero-fibre source memberships and the actual ambientDifferential(g) zero-fibre value equal to F. It contains no equality of germs, moving-base formal equality, chosen inverse, compatibility certificate or desired result. The earlier actual local producer supplies it directly, with its additional center equality unnecessary for this uniqueness proof.

The new substantive step starts with the ORIGINAL UniformlyAgree whole-section open source S. Pull S back along (a,y)↦(a,0;0,y). Compact A and the original section membership produce ONE open y-neighborhood by generalized_tube_lemma. On it both original formal representatives have real source membership and identical zero-fibre values. Intersect this neighborhood with the two original inverse neighborhoods. The actual paired-evaluation differential formula then gives equal pairs (g1(a,0),g1(a,y))=(g2(a,0),g2(a,y)); taking the second component constructs the original AgreeNear witness, and germ_eq_iff yields equality in the existing regular quotient.

This is independent of BOTH the formal representative and its actual local realization/shrinking. It does not construct another local inverse algorithm. The helper regular_germ_eq_of_paired_values and uniform-origin-agreement theorem are proved with weaker assumptions where possible; the actual existence corollary retains finite-dimensional real inner-product E and compact Hausdorff A from the previous local producer.

Official435: `build/uniqueness-03.json` / `.log`, exit0, no elaboration diagnostics, the three named terminal transitive-axiom queries list only propext/Classical.choice/Quot.sound. Only this NEW source was compiled; no old bank, library or private/generated census was rerun. The first attempt's doc-comment/omit syntax error and the second attempt's harmless unused-instance warning remain preserved; the final current source is bound to uniqueness-03 and its saved snapshot.

Usable prefix: this scope's `build/objects`, then the exact LEAN_PATH in `build/environment.json`, which reuses local_inverse/build/objects and its already assigned old environment. INPUTS.json binds the actual local producer source/object and existing author freeze; no independent acceptance of that prior source is invented here.

Next consumer: choose an actual PointInverse for each formal representative; point_inverse_unique respects the original UniformlyAgree setoid and supplies quotient descent. Parameter pullback must still verify the appropriate actual final differential source on one uniform neighborhood; no automatic PointInverse.reparam lemma or simplicial inverse/naturality is claimed in this scope. No d-h.e., relative realization, S2 or Poincaré result is claimed. No Git/state or other-scope mutation occurred.
