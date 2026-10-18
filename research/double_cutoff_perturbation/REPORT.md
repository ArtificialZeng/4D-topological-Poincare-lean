# Actual double-cutoff perturbation estimates

Author FINAL PASS, one full source / eight public declarations. Source: `research/core_reembedding/DoubleCutoffPerturbation.lean`, SHA-256 `ad6a77813d074b3810be813e3b4d465286d89a0a7b18e8a60f9fc61ec1fe3715`. The proof source is frozen; no canonical, reference or other frozen file was edited.

The namespace is `Poincare4D.CoreReembedding.DoubleCutoffPerturbation`. The literal map is

`doublePerturb δ ρ₀ ρ₁ v₀ v₁ z = δ z - ρ₀ z • v₀ - ρ₁ z • v₁`.

The public results are the definition; smoothness at fixed parameter; joint `(v₀,v₁,z)` smoothness; the actual derivative formula; whole-germ fixing away from the two support sets; the C0 estimate; one uniform C0/C1 threshold; and the strengthened uniform immersion-preservation threshold.

The first estimate is `‖doublePerturb … v.1 v.2 z - δ z‖ ≤ 2*‖v‖` in the actual product maximum norm. Smooth compact support of each cutoff supplies genuine global bounds `R₀,R₁>0` on its derivative operator norm. The actual derivative difference is the negative sum of the two `smulRight` operators, so its norm is at most `(R₀+R₁)*‖v‖`. The proof chooses a positive single threshold `min (ε/4) (ε/(R₀+R₁+1))`. No desired bound or property of a later selected parameter is used as an input.

The highest consumer is `exists_small_immersed_doublePerturbation`. Inputs are actual global smoothness of δ and the two cutoffs, their compact support and values in `[0,1]`, inclusion of both supports in S, injectivity of the actual derivative of δ at every point of S, and ε>0. Its output is `∃ η>0, ∀ v : Ambient×Ambient, ‖v‖<η →` the following properties of that same literal map, in order:

1. global smoothness;
2. derivative injectivity at every point of S;
3. C0 difference < ε at every source point;
4. actual derivative difference < ε at every source point;
5. original whole map germ fixed at every point outside `tsupport ρ₀ ∪ tsupport ρ₁`.

S itself need not be compact or closed. The union of the two supports is compact and lies inside S, so the proved compact-family derivative stability produces an actual threshold there. Outside that union the functions agree as germs, so the original derivative and immersion are exactly retained. This includes both cutoff transition regions, even when the supports overlap. The sole restriction on the translation parameters is their actual joint norm being less than the constructed threshold.

This source supplies estimates and regularity only. It does not select parameters to remove triples, assert preservation of unrelated transverse coincidence sets, or infer any whole-disk intersection conclusion. Root's joint-parameter selection and compact-pair stability consumers remain separate.

The only direct import is `SimultaneousWhitneyPosition`, already checked. `evidence/verification.json` records a fresh full-source compilation (exit 0, empty diagnostics), fresh-object queries for all eight public declarations (only `propext`, `Classical.choice`, `Quot.sound`), and unchanged explicit source/configuration/direct-prerequisite artifact hashes. This is an author gate, not independent peer review and not a complete historical recursive-dependency rebuild. The development object is also present alongside the source for immediate downstream research use. Reproduce with `python3 research/double_cutoff_perturbation/verify.py`.
