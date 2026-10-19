# CX109-ORDERED-STAGES

Owner: root Codex. Status: implementation, no proof acceptance yet.
Only this directory is writable for this task; no previous frozen files change.

Construct, rather than assume, a countable sequence of actual partial regular
families by repeatedly applying `ProtectedAdjoiningOn` to an ordered family of
cores K_n and their attaching traces X_n. The original front f is explicit.
The initial protected set D_0 and all finite prefixes are closed, the actual
attaching traces lie in the previous protected core, K_n meets the previous
protected core only along X_n, and carriers T_n contain K_n and are locally
finite. The protected prefixes cover the original space. No already selected
sequence, local stationarity certificate or global limit is an input.

Consume PartialStageGlobalization to produce an actual GLOBAL RegularFamily,
retaining the whole original front. Record exactly which protection conclusion
is obtained; pointwise equality on D_0 must not be inflated into agreement on
one uniform neighborhood without proof. The concrete local chart producer is
being connected to actual derived cells separately in CX109-DERIVED-CELL.

Mathematical source: the compact-by-compact spatial assembly in Lashof 1970,
printed pp307-309, with the local relative handle theorem on pp315-317.
This is the explicit countable assembly of already proved local lifting, not
a new assertion of the full published theorem. It does not supply missing
geometric cells, global actual front/formal compatibility, tubes, or S2.

Required gate: full-source official Lean4.35.0 build; all owned/private/generated
declarations audited for only propext/Classical.choice/Quot.sound; separate
nonauthor review and an actual nonvacuous consumer/example.
