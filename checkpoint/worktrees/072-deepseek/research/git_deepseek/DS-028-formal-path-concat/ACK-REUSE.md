# DS-028 ACK — API-selection correction (integration `71b92d94`)

Read `coord/dispatch/deepseek-formal-concat/REUSE-NOTE.md`.  Accepted:

* the parameter-type adapter I claimed missing is **already proved** as
  `LashofFormalHornAssembly.closedParameterRepresentative`
  (`formal_horn_assembly/ClosedParameterRepresentatives.lean:97`), with
  `closedParameterBase` (the base map), `closedParameterTotal` (the total map) and
  `closedParameterTotal_section` alongside it;
* the exact instantiation is `H = P × unitInterval`, `C = leftHalf` (resp. `rightHalf`),
  `a = the identity parameter map on the half`, `R = the original H0` (resp. `H1`) representative,
  `V = the actual common spatial W`.  Its output is a
  `BundleMapRepresentative` on
  `pullback (FamilyBundle (P × I) M V) (Subtype.val : C(parameterClosedBase C V, (P × I) × V))`
  with base `R.base.comp (closedParameterBase C a hVU)` — **exactly** the pasting's piece shape;
* `exists_ambient_parameter_source` (same file) supplies the common middle-slice source used for the
  overlap;
* the intermediate `leftPiece`/`rightPiece` types are bypassed, and no `transportBMR`/`reindexBMR`
  is needed — my earlier `Transport.lean`/`Reindex.lean` therefore become unused helpers (kept as
  WIP history, not part of the intended route);
* the handoff's parenthetical that the closed half inclusion is an open embedding in the full
  parameter space is **withdrawn** — it is false and unnecessary; the induced topology and the
  closed-parameter adapter suffice.

Next: import these named producers, instantiate the two pieces and the ambient overlap source, run
`glue_finite_closed_representatives`, and prove the endpoint laws and the germ-level terminal.  No
broad search, no duplicate helper construction, no old audit.
