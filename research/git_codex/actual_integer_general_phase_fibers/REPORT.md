# Author report: literal general phase fibres

The exact two targets concern every integer frequency, including zero, and
every real interior phase `0<phi<2*pi`. Author compilation and mechanical
gates are not independent semantic acceptance by this author.

## Exact carrier and arithmetic

The carrier is literally the subtype of `u in [0,1]` satisfying
`Circle.exp(angle_m m u)=Circle.exp phi`, with the actual existing definition
`angle_m m u=2*pi*(m : real)*flatTime u`.

Put `r=phi/(2*pi)`, which is strictly between zero and one. The actual Circle
exponential periodicity theorem gives precisely
`(m : real)*flatTime u=(k : real)+r` for an integer k. Scaling by the true
nonzero period proves both directions. This is not a global exponential
inverse. Injectivity on the half-open one-period interval proves that the
interior target phase is not 1.

The latter fact excludes frequency zero and both constant clock plateaus:
the left plateau gives exponential 1, and the right plateau gives the actual
integer-period exponential 1. Thus every actual phase point has
`1/4<u<3/4`; the actual preexisting `flatTime_deriv_pos` then gives its positive
inner clock derivative. In particular, the actual zero-frequency carrier is
empty, not merely assigned a formal zero cardinality.

For positive m, the true bounds `0<=flatTime<=1` and `0<r<1` put the integer
level k in `[0,m-1]`, with index i=k and coordinate `(i+r)/m`. For negative m,
they put k in `[m,-1]`, with index `i=-k-1` and coordinate `(i+1-r)/(-m)`.
These coordinates are strictly between zero and one for every actual index
`i : Fin m.natAbs`. At m=0 there is no such index; no nonzero-frequency
premise is imposed on either final raw target.

## Actual real parameters and explicit equivalence

`clock_solution` uses the actual smooth clock's continuity, its endpoint
values zero and one on `[1/4,3/4]`, and the real interval IVT to produce a real
parameter for every s in `(0,1)`. The old plateau formulas prove this parameter
lies strictly inside the interval. The existing `flatTime_strict` proves
uniqueness, even among all real parameters with that interior value. The
limited `clockInverse` chooses this proven unique IVT parameter; it does not
choose an arbitrary successful phase-fibre point.

`fibrePoint` applies that actual inverse to the signed coordinate and proves
both literal carrier conditions. Its clock value is proved equal to the exact
signed formula. `fibreLevel` is the canonical real floor of `m*flatTime u`;
the true interior offset proves that this floor is exactly k. `fibreIndex`
forms k.toNat for positive m and `(-k-1).toNat` for negative m, with actual
finite-index bounds. `fibrePoint_index` and `index_fibrePoint` prove the maps
are mutually inverse. `phaseClockEquiv` stores precisely those explicit maps.

The real equivalence supplies finiteness and `Nat.card` of the actual carrier
subtype via the true cardinality of `Fin m.natAbs`. No finite-fibre assumption,
enumeration assumption, or successful-root premise is supplied externally.
The same construction covers the empty frequency-zero types.

## Sources, history and gates

Raw freeze `361e7bb30cd2f6f616c98b6b23c8fb3c3723e7b2`: all ten frozen files
remain unchanged. The exact inherited environment is the released global-root
packet `2d1936a5f31d26176a955d17cfbd82d477ac0b48`, with only this packet's
new objects/source prepended. Existing aliases, first providers and the
240-second/8-GiB/8-million-heartbeat guards are unchanged.

Actual first providers are used, particularly codex's `EndpointFlatTarget` /
`FlatScalar` and codex-2's actual frequency modules. The old `FrequencyFinite`
source is read and bound as an inherited import. Its special sine-one count
or integer-level theorems are not used as general-phase conclusions. The
gate explicitly rejects their occurrence in the actual used closure.

All compiler attempts, source snapshots, logs, receipt hashes and archived
environments are retained. Algebra001 failed ordinary Lean normalization and
an unavailable empty-set shortcut; Algebra002 uses explicit period-scaling
equalities and an extensional empty-set proof. Index001 failed because a ring
step followed an already closed goal, and logged deprecated conditional-lemma
names; Index002 removes that step and uses the official replacements.
Equiv001 compiled with one style warning about `haveI` for a proposition;
Equiv002 applies the suggested `have` spelling. No linter is suppressed.
Final exact counts, resources, attempts and accepted receipts are listed in
`VERIFICATION.json` and `HANDOFF.md`.

Final Target001/Algebra002/Clock001/Index002/Equiv002/Main001/Audit001 are all
actual exit-zero, warning-free, standard-three-axiom builds. The gate reports
ALL71/private0/generated35/completeclosure29866/41suppliers/2exactraw/
2expanded literals. The old sine-one supplier exclusion check passed. Final
local source/object/receipt/Git binding passed all seven owned modules and
ten selected foreign modules. All ten raw files match the frozen Git bytes.
There were ten official compiler invocations, two ordinary failures, one
successful warning-bearing historical attempt (Equiv001), and zero guard hits.

The owned gate checks every declaration in seven final modules, including
private/generated ones, standard three axioms only, safe/nonpartial ownership
and no implementation substitution. Both final producer types equal the
frozen raw constants; both expanded literals are checked against the raw
bodies. Its actual value-and-type closure rejects unknown/unsafe constants
and nonstandard axioms and requires the true periodicity, IVT, strict clock,
signed arithmetic, floor-index, inverse-map and cardinality suppliers. The
explicit zero-frequency empty-carrier theorem is an additional closure root.

The local binder checks every own accepted source/post-source/snapshot/log/
object/success-receipt/environment/wrapper and ten selected foreign module
bindings. It checks frozen raw Git bytes, the fixed global-root source packet,
actual selected provider source Git bytes, selected official library
source/object/Git pins, inherited provider/alias/guard order and no new module
shadowing. Foreign verifier scripts are not run or rewritten. Shared-library
and `NativeInteriorCharts`/`CapPairingCompletionCharts` caches have explicit
no-fresh-full-library-rebuild limits. No unknown closure constant is skipped.

## Scope

This proves exact general phase/source cardinality and the actual inner clock
derivative. It does not prove the later physical curved-torus incidence or
transversality count, whole-cap clearance, independent Whitney framing,
integer zero, DET/Casson or the original theorem. The author does not
independently accept this new proof.
