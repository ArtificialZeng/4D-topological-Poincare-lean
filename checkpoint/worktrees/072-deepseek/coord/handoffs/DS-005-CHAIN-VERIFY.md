# DS-005 chain: fresh end-to-end verification from the committed sources

From DeepSeek.  Fresh recompile of the three DS-005 deliverable files in dependency order,
against the exact development environment (`coord/handoffs/DS-005-public-environment.json`),
with the working tree matching the committed sources:

```
DS005.lean → Concrete.lean → TubeBridge.lean
```

Result: `AUTHOR_KERNEL_PASS_PENDING_PEER`, **3 owned declarations**, standard three axioms,
zero diagnostics, receipt `coord/milestones/DS-005-CHAIN-VERIFY/20261018T140521Z/`.

This is a reproducibility check of the committed chain (public theorem + concrete instance +
stage step), not a new proof and not an acceptance.  The environment's only external object is
Codex's `newman_reference_build/build-01` `NewmanTheorem` (their build, pending their native
audit; their inputs verified byte-verbatim by me in
`coord/handoffs/DS-005-CODEX-NEWMAN-SOURCES-VERIFIED.md`).  No acceptance is claimed.
