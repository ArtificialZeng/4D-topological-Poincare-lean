# Immutable author handoff

Source: DerivedCellProtectedAdjoining.lean
SHA256: 394917e68fc2ce7c235cfdbeae3133b023ae4b4c7b2a775d0577faa1962ba370
Verification: evidence/verification.json
SHA256: ab017bc85b7b72ea801f78b292b6eb4e9b65634ad8dc88227a208c9c4adbfbbf

Entrypoints: `LashofDerivedCellAdjoining.exists_chart_and_lifts`,
`protected_adjoining`, `protected_horn_adjoining`,
`exists_original_horn_extension`, and actual index_zero/one/two/three.
Original whole front f is explicit; do not reinterpret this as its formal
production or absolute S2. D₀ and Dₚ have different geometric roles.

Reproduce: python3 verify.py from this scope only in a fresh copy/output
location; current evidence is immutable and the runner rejects an existing
evidence directory. Official tool/environment and exact prior source/main
bindings are in evidence/environment.json and inherited-source-object-pairs.json.
The formal target object is evidence/objects/DerivedCellProtectedAdjoining.olean.
Fresh1/all13/0diag/std3/safe; 6933 loader/6932 old pairs/13918 hash controls.
Full proofs/consumer boundaries are in PROOF_NOTES.md and REPORT.md.
Next acceptance is a distinct nonauthor proof/fresh audit, not this author gate.
