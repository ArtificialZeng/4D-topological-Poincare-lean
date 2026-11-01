# Author report: compact control of actual phase zeros

This packet supplies the exact arbitrary-open-neighborhood target and true
joint continuity. Its author compilation and mechanical gates do not constitute
independent semantic acceptance by this author.

## Exact theorem and proof

The final compact-control theorem quantifies over each complex `beta` with
`norm beta=1` and `beta.re=0`, then over every open set `N` containing the true
epsilon-zero phase root `(Circle.exp(pi/2),1/2)`. It constructs a positive
`delta` before quantifying over epsilon, the independent circle phase and
`v in [0,2]`. All actual phase zeros for `abs epsilon < delta` belong to `N`.
There is no frequency `m` or successful perturbed-root premise.

Joint continuity is proved from the actual cutoff smoothness and the actual
circle inclusion and complex real/imaginary coordinate functions, together
with continuous arithmetic. The full phase expression, including its epsilon
term, is used without replacing it by a nominal phase tag.

The reusable `compact_small_parameter_exclusion` lemma applies to a continuous
map `F : real × A -> Y`, any compact subset `K` of a topological space `A`,
and a forbidden value in a T1 space `Y`. Given exclusion only at parameter
zero, the open inverse image of the forbidden value's complement contains
`{0} × K`. The generalized tube lemma gives open sets `u,w` with `0 in u`,
`K subset w`, and `u × w` in that nonzero locus. A positive-radius real ball
about zero contained in `u` gives the claimed uniform delta. No nonempty-set
assumption is made, so an empty `K` is covered by the same proof.

For the actual phase, set
`K = (univ : Set Circle) × [0,2] intersect complement N`.
The circle is compact, the real interval is compact, and `complement N` is
closed, so `K` is compact. Any parameter-zero phase zero in `K` is the true
root by the actual previous unique-zero theorem; this contradicts membership
in `complement N`. The generic compact exclusion lemma therefore applies.
An alleged small-parameter zero outside `N` belongs to `K`, giving the final
contradiction. This includes both vertical endpoints and empty complements.

## Frozen sources and verification

Compiled raw freeze: `64e98ec4242381bac423718c215f16709eefe027`.
All ten frozen files, including `RAW_MANIFEST.json`, remain unchanged. The
historical raw manifest's pre-Core status is preserved; current release
status is in `STATUS.json`.

The fixed actual phase dependency is
`74aa4378f4e5ffcfc6879c141156315758f7376e`; the underlying physical packet is
`eee687281336fe3d1984558d341c01e5cc171404`. These are source-byte pins rather
than assumed successful mathematical inputs in the final theorem.

Five owned modules are compiled with the inherited official Lean 4.35 wrapper,
unchanged 240-second/8-GiB/8-million-heartbeat guards and unchanged aliases and
first-provider order. Every compiler attempt has a retained receipt, source
snapshot, log and environment archive. Final actual counts and receipt hashes
are recorded in `VERIFICATION.json` and summarized in `HANDOFF.md`.

Final Target001/Continuity001/Core001/Main001/Audit002 are all actual
exit-zero, warning-free, standard-three-axiom builds. The final gate reports
ALL11/private0/generated2/closure29347/19suppliers/2exactraw/1literal/std3.
The complete local binder passed for the five owned modules and fourteen
selected providers, including the exact frozen ten raw files and both fixed
dependency packets. There are six official compiler calls, one ordinary
checker failure, zero successful warning-bearing attempts and zero guard hits.

Target001, Continuity001, Core001 and Main001 all compiled on their first
attempt with no warnings. Audit001 was an ordinary checker failure: it required
the exported spelling `isCompact_Icc`, while the actual proof closure contains
the underlying class projection `CompactIccSpace.isCompact_Icc`. Official
`Mathlib/Topology/Order/Compact.lean` defines that field and exports the short
name. The gate was corrected to require the actual projection; no mathematical
proof or final producer was changed. The failed checker receipt, snapshot and
complete log are retained.

The Lean gate enumerates every owned declaration, including private/generated
declarations, and permits only `propext`, `Classical.choice` and `Quot.sound`.
It rejects owned axioms, unsafe/partial declarations and implementation
substitution. It compares both final producer types with the exact frozen
raw constants and the expanded compact-control literal with the raw body.
The actual closure traverses both values and types, rejects unknown and unsafe
constants, checks axioms, and requires the actual continuity, compactness,
tube-lemma and existing unique-zero suppliers.

The separate local binder checks source/post-source/snapshot/log/current
object/success-receipt/environment archive/wrapper bindings for all five owned
modules and fourteen selected dependency modules. It verifies exact raw Git
bytes, fixed phase/physical source Git bytes, the inherited provider/alias/guard
order and absence of new module shadowing. Foreign verifier scripts are not
executed or rewritten. Selected official library source/object/Git pins and
the inherited `NativeInteriorCharts`/`CapPairingCompletionCharts` first objects
have explicit no-fresh-library-rebuild limits. No unknown closure constant is
silently skipped.

## Scope and handoff

The result controls all true small-parameter zeros globally on the compact
phase domain, for an arbitrary chosen open root neighborhood. It proves no
local parameter-IFT root existence or uniqueness; that is a separate task.
It does not prove physical curved-torus intersection counts, integer zero,
an independent Whitney framing, DET/Casson, or the original theorem. It uses
neither a global exponential inverse nor a relabeling of old flat added-point
counts. The author does not independently accept this new proof.
