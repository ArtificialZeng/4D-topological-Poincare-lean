# Freeze — CL-ACTUAL-CLOSED-PORT-TRANSITIONS

Built by `environment/build.py`: Target-001 and Raw-001, exit 0, zero warnings, std3 axioms. Hashes are in
`TARGET_FREEZE.json`; the generator is `spec/gen_target.py`. Probe run 001 compiled the same Target with no receipt.

Definitions:
- `portTransition sign k b x = localChange (sign k) b x + (FiniteKinkPorts.center (k,b), 0)`, the contract's
  `T(sign,k,b)`, using the canonical involutive switch `PlumbingOrientationTransitions.localChange`;
- `portTransitionInv sign k b y = localChange (sign k) b (y - (center (k,b), 0))`;
- `portPair r = ((r.1 : ℂ), (r.2 : ℂ))`.

`closedPortTransitionsTarget` holds for every `n`, `sign`, `k`. Its clauses:
- **(0)** For every `b`: `T` and `T⁻¹` are `ContDiff ℝ ∞`, two-sided inverse to each other; `fderiv T x =
  localChange`, with det 1; the derivative is injective.
- **(1a)** For every `b` and EVERY port parameter `p : Torus` (full closed normal disk): `localInclusion (localPorts
  (b,p)) = outsideInclusion (outsidePort ⟨(k,b),p⟩)`, and the pair of that outside point is
  `T b (closedRealization (localPorts (b,p)))`.
- **(1b)** EVERY actual `localInclusion sign k q = outsideInclusion sign r` gives some `b` with
  `portPair r = T b (closedRealization q)` and `dist r.1 (center (k,b)) = portRadius`.
- **(2a)** Every `w` in the closed disk has a local piece containing `(1/2,w)`. For every such `j` and every `b`:
  `T b (physicalMap (.inl j) (1/2,w)) = outsideF (1/2,w) ↔ b = true`.
- **(2b)** The same at `t = 0/1`: `T b (physicalMap (.inl j) (0,w)) = outsideF (1,w) ↔ b = false`.

**Side convention, checked before freezing.**
- `GlobalSelfPlumbing.localPorts (b,p) = if b then rightOuter else leftOuter`, with `realization_rightOuter =
  signedSwap` and `closedRealization_outerSolidTorus = id`.
- `localChange b = if b then signedSwap else id`, and `center (k,b) = 4k + (if b then -1 else 1)`.
- The outside leg at `t = 1/2` is `translation k (gamma 1 u) = 4k - 1 + …`, side `true`. At `t = 1` it is
  `4k + 1 + …`, side `false`.

So the contract's `true` at `t = 1/2` is correct. The `↔` clauses make the side forced instead of assumed.
No success premise. NOT claimed: full Stage PS, generator-disk GP, K4, DET, the theorem.
