# DS109 actual punctured three-ball inclusion times a circle preserves pi1

DeepSeek authored one mathematical module, `PuncturedThreeBallPi1.lean`, and one all-owned
`Audit.lean`, compiled with official Lean 4.35.0 against the pinned official435 object bank and
the inherited DS108 environment. No dependency, reference module, toolchain, or package was
rebuilt. `PuncturedThreeBallPi1-004` and `Audit-001` both exit 0 with stable source hashes.
The Audit covers all 15 declarations owned by `PuncturedThreeBallPi1`, including private and
compiler-generated declarations; every owned axiom set is a subset of the standard three
`propext`, `Classical.choice`, `Quot.sound`, with no owned axiom, unsafe, partial, or
`implementedBy` declaration.

The actual model objects are literal:
- `E3 := EuclideanSpace ℝ (Fin 3)`;
- `B r := {x : E3 // ‖x‖ < r}`;
- `PB r := {x : E3 // 0 < ‖x‖ ∧ ‖x‖ < r}`;
- `inc r : C(PB r, B r)` is the literal subtype inclusion `x ↦ ⟨x.1, x.2.2⟩`;
- `tubeInclusion r : C(PB r × Circle, B r × Circle)` is literally
  `x ↦ (inc r x.1, x.2)`, keeping the actual `Circle` factor.

For every `r > 0`, `simplyConnectedSpace_puncturedBall` proves `SimplyConnectedSpace (PB r)`
by the actual positive scaling `x ↦ r⁻¹ • x` from `PB r` to `PB 1` and the already compiled
`simplyConnectedSpace_annulus` reference, which uses the compiled two-sphere instance; no
sphere simple-connectivity theorem is reproved. `simplyConnectedSpace_ball` derives
`SimplyConnectedSpace (B r)` from convexity and contractibility of the open ball.

`tubeInclusion_fundamentalGroup_map_bijective` proves, at every actual basepoint
`x : PB r × Circle`, `Function.Bijective (FundamentalGroup.map (tubeInclusion r) x)`. The two
product projection equivalences `eB` and `eP` are exactly
`fundamentalGroupProdRightEquivOfSimplyConnected`; their underlying monoid homs are the literal
`FundamentalGroup.map ContinuousMap.snd`. The comparison `hcomp` rewrites these with the proved
`fundamentalGroup_map_comp`, changes the dependent basepoint to the definitionally equal
`tubeInclusion r x`, and closes `snd.comp (tubeInclusion r) = snd` by `rfl`. The pointwise
statement is extracted by `DFunLike.congr_fun hcomp`, and bijectivity follows from injectivity
of `eP` and injectivity of `eB` via `eP.symm`. No desired bijectivity, nullhomotopy, group
equivalence, or `SimplyConnectedSpace (PB r)` is taken as a hypothesis.

Guided corrections applied in this attempt: `Continuous.prod_mk` became `Continuous.prodMk`;
`open scoped Pointwise` was retained for the actual set scalar action in the scaling argument;
`set_option backward.isDefEq.respectTransparency false` was added for the category/Fundamental
Group proof-index transparency; the dependent `hcomp` basepoint was made explicit with
`change`, its final map equality closed by `rfl`, and `hpoint` by `DFunLike.congr_fun`. The
scaling membership proof beta-reduces the set-smul application with `change` before `smul_smul`.
Previous failed receipts and logs (`001`–`003`) are kept unchanged.

Scope limits: this module proves the literal local model statement and the literal
`PB r × Circle → B r × Circle` induced-map bijectivity. It does not assert
`SC(W) ⇒ SC(level)`, does not construct the root open-cover VanKampen replacement or attaching
map, and does not prove global DET, a Poincare theorem, or any desired downstream equivalence.
The root consumes the literal map and theorem above. Status: AUTHOR_COMPILED; independent
formal semantic milestone acceptance remains separate.
