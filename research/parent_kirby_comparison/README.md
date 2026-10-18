# Independent standard reference for a parent Kirby framing

`StandardKirbyReference.lean` is frozen and has passed an author fresh-source
gate on official Lean 4.35.0. It constructs an actual unit-three-sphere,
standard coordinate circles, an explicit solid-torus neighborhood, a genuine
nullhomotopy of every constant nonzero normal parallel in the complement of
its center circle, and the native positive winding of integer fiber twists.

It does **not** identify the actual plumbing generator with this reference.
`REPORT.md` isolates that remaining marked-pair comparison and distinguishes
it from the child's corrected normal-section index calculation.

- Proof source: `StandardKirbyReference.lean`, 45 public declarations.
- Frozen SHA-256: `5d7aa9471bf2ac53d9ed0aaeb15c7d123181ccac191402d3d5e41173f71993fc`.
- Fresh source: zero diagnostics; every public declaration queried.
- Axioms: only `propext`, `Classical.choice`, `Quot.sound`.
- Actual import-header closure: 4,977 source files; 5,015 tracked hashes unchanged.
- No forbidden tokens or unresolved imports.
- Reproduce: `python3 research/parent_kirby_comparison/verify.py`.
- Results: `evidence/verification.json`, `evidence/AxiomAudit.lean`, empty
  full-source log, all-public axiom log, before/after hashes and commands.

Only this new research directory was written. Canonical modules, reference
sources, configuration, and delivered archives were not changed.

Independent peer review is still required before integration.
