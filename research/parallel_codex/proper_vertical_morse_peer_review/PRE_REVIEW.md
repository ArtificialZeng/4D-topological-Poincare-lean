# Semantic review notes (pre-freeze, not a kernel verdict)

Reviewed the entire current `VerticalMorse.lean`, including all six private helpers. Final source changes and the frozen hash must be rechecked before recording PASS.

- `affine_vertical_deriv` uses the native interval tangent `1` and the actual theorem `mfderiv_subtypeVal_Icc_one`. It does not identify that tangent with the same coordinate vector in both endpoint charts.
- `noncritical_of_vertical_germ` uses smoothness of the actual whole function and curve, the chain rule, and an actual nonzero tested derivative. No asserted noncriticality is an input.
- The product theorem is valid at every interval point. The base variable is held fixed; its derivative is not needed.
- For a literal capped point `(p,t)`, the test curve is `(p,(t+u)/2)`. If `t<1`, all its heights are strictly below one. If `p∈U`, every height is allowed. It passes through the original point at `u=t`. This establishes a genuine global map into the same cap, including both complete ends.
- The actual bottom formula has tested slope `1/2`; the actual top formula, on the genuinely required base-in-U region, has tested slope `-1/2`. The bare end functions need no smoothness because this path keeps the base fixed and the whole function is assumed smooth.
- The public statements prove native noncriticality only. They do not produce a global Morse approximation, a proper function, a smoothing, a handle decomposition, or a product cobordism.

The root integration draft `proper_capped_global_morse/CappedGlobalMorse.lean` was separately read but is not in this independent kernel gate. Its intended use intersects the seed normal-form region with the actual agreement region from relative Morse approximation; it removes this open boundary neighborhood before applying interior-only compact critical-point finiteness.
