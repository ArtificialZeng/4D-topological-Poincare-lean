# Freeze — CL-ACTUAL-CLOSED-READOUT-TRANSITIONS

Built by `environment/build.py`: Target-001 and Raw-001, exit 0, zero warnings, std3 axioms. Hashes are in
`TARGET_FREEZE.json`; the generator is `spec/gen_target.py`. Probe run 001 compiled the same Target without receipts.

Objects:
- `PhysicalReadout` is root's frozen `ActualFiniteRegularBoundaryAtlas.PhysicalReadout` (`b121dbdd4`, source
  `7c2e24d8`, matching receipt).
- `Index n = Option (Label n × Bool)`.
- `change sign none = id`; `change sign (some ((k,b),false)) = portTransition sign k b`;
  `change sign (some ((k,b),true)) = portTransitionInv sign k b`. These are my frozen `5c0cb5b04` objects.
- `flip none = none` and `flip (some (l,d)) = some (l, !d)`.

`closedReadoutTransitionsTarget` (universe-polymorphic in the parameter space):
- **(1)** `Finite (Index n)`. Every change is `ContDiff ℝ ∞` and injective, with injective `fderiv` everywhere.
  `flip` is an involution, and `change (flip i)` is a two-sided inverse of `change i`.
- **(2)** For every `n`, `sign`, `x`, `v`, `w`: `PhysicalReadout x v → PhysicalReadout x w → ∃ i, w = change i v`.
- **(3)** For any topological `S`, any `x : S → Space sign`, and continuous `f`, `g` with readouts at every
  parameter: each `{s | g s = change i (f s)}` is closed, and their union is `univ`.

No success premise and no strict-interior premise. NOT claimed: global smoothness across seams, chart-overlap
regularity (root), Stage PS, K4, DET.
