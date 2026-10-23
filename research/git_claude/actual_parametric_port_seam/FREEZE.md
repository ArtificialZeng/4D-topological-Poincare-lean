# Freeze — CL-ACTUAL-PARAMETRIC-PORT-SEAM

Built by `environment/build.py`: Target-001 and Raw-001, exit 0, zero warnings, std3 axioms. Hashes are in
`TARGET_FREEZE.json`; the generator is `spec/gen_target.py`.

`radialMark t a := (a.1, GlobalPlumbingRetraction.normalContraction (unitInterval.symm t) a.2)`. This is literally the
contract's definition.

`parametricPortSeamTarget` is ONE conjunction of the contract's three exact conclusions, every quantifier kept:
1. Parent. For all `n`, `sign`, `count`, `W`, `R`, root's `hscope`/`hr`/`hRW`, `k`, and `a ∈ torusBoundary (count k)`:
   `∃ b : ActualGlobalPortRay.Cut sign` with `b.val.val = explicitAttachMap sign count k a` and, for all `t`,
   `globalRay sign W R hscope hr hRW (b,t) = explicitAttachMap sign count k (radialMark t a)`.
2. Child, block ray. For all `c`, `sign`, and `a ∈ torusBoundary c`: `∃ b : PositiveBoundary sign` with
   `b.val = correctedMark sign a` and, for all `t`, `blockRay sign (b,t) = correctedMark sign (radialMark t a)`.
3. Child, global ray. For all `c`, `sign`, `W`, `R`, `hscope`/`hr`/`hRW`, and `a ∈ torusBoundary c`:
   `∃ b : Cut sign` with `b.val.val = correctedMark sign a` and, for all `t`,
   `globalRay … (b,t) = correctedMark sign (radialMark t a)`.

`n = 0` is included (vacuous in `k`). No new premise and no success input. The raw consumer is `exactRaw`.
