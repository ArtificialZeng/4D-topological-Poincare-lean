# DS-025 note: the contract is a `Prop`, so its data is Prop-eliminated

`LashofTopCellShellContract.TopCellShellContract E : Prop` is an existential over data
(`c`, `H`, `O`) and propositions.  Consequences for downstream use, verified while attempting a
Type-valued `TopCellShellData` bundle:

* a downstream **definition** cannot `obtain` the witness out of `topCellShell` — `Exists.casesOn`
  only eliminates into `Prop` (`nested.lean.propRecLargeElim`), so extracting `c`, `H`, `O` into a
  structure or a data-returning function requires `Classical.choice` on the existential;
* a downstream **proposition** (e.g. "there is a regular family over `H ⁻¹' V` ...") eliminates
  freely, which is exactly how the two consumer lemmas are stated
  (`regularFam_precomp_homeomorph`, `regularFam_precomp_trace`): they take the abstract homeomorphism
  `H` and the openness data as parameters and produce a Prop, so they compose with the contract
  without any choice;
* therefore the right downstream shape is **Prop-level consumers** parametrised by the contract's
  data, not a Type-valued bundle.  This is a property of the contract's design, not a defect: the
  task itself specified `TopCellShellContract E` as a `Prop`.

If a later task needs the chart/homeomorphism as *data* (for example to build a specific family
term rather than prove an existential), the caller should use `Classical.choice` on `topCellShell`
(or the contract should be restated in `Type`); that decision belongs to the root, so this note only
records the observation.  No new claim is made.
