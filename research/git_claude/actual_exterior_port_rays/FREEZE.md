# Freeze — CL-ACTUAL-EXTERIOR-PORT-RAYS

Built by `environment/build.py`: Target-001 and Raw-001, exit 0, zero warnings, std3 axioms. Hashes are in
`TARGET_FREEZE.json`; the generator is `spec/gen_target.py`.

`exteriorPortRaysTarget` holds for all `n`, `sign`, `W`, `R` with `r_k < R k < W k` and `hscope`. The four contract
obligations, stated together:
1. `b ∈ exterior → blockRay sign (b, toUnit t) ∉ allPortSpine sign`;
2. `x ∉ allPortSpine sign →` (`∃ b ∈ exterior, ∃ t, blockRay sign (b, toUnit t) = x`) `∨`
   (`∃ k p, positivePortRay sign k (W k) (R k) (hscope k) (radius_pos.trans (hr k)) (hRW k) (hr k) p = x`);
3. `b ∈ exterior → blockRay sign (b, toUnit s) = positivePortRay … (z,(θ,(u,t))) →
   u = 1 ∧ s = t ∧ b = widePositiveChart sign k (W k) (hscope k) (z, normalPoint (W k) (R k) _ (hRW k) θ 1)`;
4. `b.val ∈ negativeFace sign → b ∈ exterior`.

All names are the literal originals: root's `blockRay`, `allPortSpine`, `positivePortRay`, `normalPoint` and
`widePositiveChart`, my `toUnit`/`PosTime` (retiming) and `exterior` (annular cover). No new premise. The raw consumer
is `exactRaw`.
