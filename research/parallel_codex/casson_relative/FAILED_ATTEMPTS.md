# Preserved failures

## Mathematical attempt: rescale the existing cancellation

Attempt: use the already constructed actual cancellation to a bidisk, then
rescale each factor to the exact compact-handle target radii. The candidate
is retained as `rescaledCancellation`, and its failure is proved by
`rescaledCancellation_not_marked`. Even replacing the base scaling by an
arbitrary real-linear map cannot work (`no_realLinear_base_normalization`).
This does not refute the existential relative standardness target. No other
whole-pair homeomorphism has been constructed, and no framing obstruction to
all such homeomorphisms is claimed.

## Repaired Lean elaboration attempts

The early source failed to compile; these failures were implementation issues,
not mathematical counterexamples:

- `Homeomorph.prodCongr_apply` and `Homeomorph.prodAssoc_symm_apply` were not
  available under those names. Explicit definitional `change` statements
  exposed the existing whole-foot homeomorphism and its inverse instead.
- Simplifying the zero imaginary part produced `True`; its proof was changed
  from `rfl` to `trivial`.
- The imaginary parts of the endpoint bases did not reduce definitionally to
  `±8`. The proof now invokes `imaginaryPoint_im` explicitly.
- The imaginary part of a real scalar action did not reduce definitionally to
  a product. The final proof uses `simpa` after `map_smul`.
- The first axiom-audit run printed the permitted axioms for every public
  declaration but failed at an unqualified `liftIO` in its cache-inventory
  command. The command now uses the available IO monad lift and compiles.

The first draft's complete log was overwritten during iteration before log
archiving was added; it is not claimed to have been retained. The diagnostic
summaries above record those failures honestly. Final successful logs are
`ActualOuterCalibration.log` and `AxiomAudit.log`; the build helper now archives
previous logs before replacing them.
