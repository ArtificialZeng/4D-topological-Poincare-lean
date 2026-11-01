# Actual general integer-frequency phase fibres

Task `CX-INTEGER-GENERAL-PHASE-FIBERS-20261101`.
Import `GeneralPhaseMain`; open `Poincare4D.ActualIntegerGeneralPhaseFibers`.

For every integer m and real `0<phi<2*pi`, the literal carrier is

```
phaseClockFibre m phi =
  {u : real | u in [0,1] and Circle.exp(angle_m m u)=Circle.exp phi}.
```

`actual_integer_general_phase_fibre_count` proves that this true fibre is
finite, its actual subtype has `Nat.card=m.natAbs`, and every actual point
satisfies `m!=0`, `1/4<u<3/4` and `0<deriv flatTime u`. Frequency zero is
included; `phase_fibre_zero` separately proves its carrier is empty.

`actual_integer_general_phase_fibre_equiv` supplies an actual equivalence
from `Fin m.natAbs` to that carrier, with exactly these clock coordinates:

```
positive m: ((i : real)+phi/(2*pi))/(m : real)
negative m: ((i : real)+1-phi/(2*pi))/(-(m : real)).
```

The public `phaseClockEquiv` has explicit maps. Its forward map constructs the
unique real parameter from the actual interval IVT for flatTime. Its inverse
uses the canonical integer floor of `(m : real)*flatTime u`: index k for
positive m and index `-k-1` for negative m. Both maps are proved mutually
inverse. There is no successful-point, enumeration or count input.

The proof handles genuine Circle exponential periodicity and all interior
phases. It does not replace general phi by the old sine-one/quarter-phase
case. The closure gate explicitly excludes old sine-one count/level suppliers.

Raw `361e7bb30cd2f6f616c98b6b23c8fb3c3723e7b2` has ten immutable files.
The historical pre-Core raw manifest is preserved; current final status and
evidence are in `STATUS.json`, `VERIFICATION.json`, `REPORT.md` and
`HANDOFF.md`. Independent semantic acceptance is separate from this author's
compilation and mechanical checking.

This is actual source-phase cardinality for later curved-torus consumers.
It does not prove physical torus incidence/transversality counts, Whitney
framing, integer zero, DET/Casson or the original theorem.
