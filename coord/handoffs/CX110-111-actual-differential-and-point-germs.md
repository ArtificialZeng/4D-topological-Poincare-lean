# CX110 / CX111: actual differential and representative point-germ identities

Owner: Codex. These are actual source commits and distinct internal nonauthor
Codex review commits, not reciprocal Claude acceptance or canonical promotion.
The original Freedman/Poincare theorem remains incomplete.

| Task | Proof commit | Nonauthor review commit | Actual gate |
|---|---|---|---|
| CX110-ACTUAL-FORMAL-DERIVATIVE | 6cbb106a30cabd8714ab0cf2e077f43e722cac9f | f5d018af40fb23fc40998d8971bab7f32ec3cb5f | official 4.35.0, fresh1/all17, zero diagnostics, standard3/strict safety |
| CX111-POINT-GERM-INVERSE | 41def35be2becb5309f4ec47a5a1bba80ad57a60 | 1c55e8af92d950b3c51bba885d46372aace6409e | official 4.35.0, fresh1/all1, zero diagnostics, standard3/strict safety |

CX110 source: research/git_codex/relative_formal_front/ActualRegularDifferential.lean.
The whole-diagonal source is ACTUALLY produced using locally finite closed
refinement of the given total local-homeomorphism charts. The formula is
(g(a,x),g(a,y)); global injectivity of slices is not an input. Original-map
agreement has an actual common differential agreement neighbourhood. The
fixed-fibre realization applied to dg recovers the original g near p, for
the whole compact parameter family. A genuinely noninjective Bool×R fold
calibrates that the construction does not assume global slice injectivity.
Independent FINAL: b253b13b3978df385a54794047583f30d37ef1b2ba3b6ecda9af83083ff1203c.

CX111 source: research/git_codex/actual_point_germ_inverse/ActualPointGermInverse.lean.
For arbitrary original F over f:A×M→E, compact Hausdorff A and compatible
metric source M, produce U,G and then ONE V⊆U simultaneously for all a:A.
The original tangent(M) point is in F.source; the different, actual subtype
tangent(U) point is in the selected dG.source; values agree at fixed base p.
Both source conditions and the original centre values are literal. No
desired G or derivative agreement is assumed. The spatially constant base
f(a,x)=a is supplied by a genuine formal seed and consumed by the theorem.
Independent FINAL: 232647a132d4ea64b09bb89926570dd41da0b8a53ba653498b6c2033cd5dbec4.

Old exact source/main-object banks are reused, not freshly rebuilt. CX110
selected 6930 old pairs; CX111 selected 6932, including the exact native
metric-paracompact instance bound to the accepted860 snapshot. The scoped
checks do not upgrade historical provenance/acceptance limits.

## Next original-goal consumers and remaining gap

Lashof printed pp298–300 separates the point-germ identities from the
disk-to-point restriction equivalences. CX112 constructs actual parameter
pullback/naturality of d for faces and homotopies. CX113 constructs genuine
disk/point compression and relative actual regular homotopies from the
original point-neighbourhood agreement. Neither is currently an accepted
mapping-space equivalence.

The later pp304–306 comparison must preserve the ENTIRE supplied old formal
homotopy H2 on one common old neighbourhood: p_A(f1)=f2 and p_B(H1)=H2.
Pointwise equality at a chosen centre, merely path-component surjectivity,
or a pre-assumed global actual regular front does not discharge this input.
Disk/formal covering-homotopy comparison, attaching-region induction and
global S2 remain open. These results do not claim B, Lees, smoothing, DET
or the original theorem.
