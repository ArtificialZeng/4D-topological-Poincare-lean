# Supported ambient restriction — author verification

`AmbientHomeomorphRestriction.lean` is complete and frozen. Official Lean
4.35.0 independently fresh-compiles the whole source in an initially empty
object directory, with no target fallback. Native owner enumeration checks
all 21 compiled declarations (8 public, 13 generated/internal): only
`propext`, `Classical.choice`, and `Quot.sound` occur; no own axiom,
unsafe/partial declaration, or implemented-by replacement occurs. The source
compile has zero diagnostics. The 2,535 actual loaded headers and 24,368
source/cache/tool/config hashes are stable. Existing Mathlib/package objects
are read-only prerequisites, not a fresh Mathlib build.

The proof is dimension-independent. For any topological space X, a genuine
homeomorphism h fixed outside T preserves every subset Ω containing T. If an
inside point were sent outside Ω, its image would lie outside T and would be
fixed, contradicting injectivity. The inverse-preservation conclusion follows
from the same equivalence, rather than being assumed. `restrictFamily`
produces the actual homeomorphism `(P × Ω) ≃ₜ (P × Ω)` for arbitrary
topological P, retaining the literal product/subtype topology. Its forward and
inverse physical-coordinate formulas are both proved by reflexivity.
Parameter preservation and every actual fixed point are inherited. Ω need
not be open and T need not be compact for this topological core.

Verification: `generic-evidence/verification.json`.
Source SHA256: `9c7fc151a4a4140345e4d81d2ab1c045060a4820d3a048ad9d90825f0209e8f6`.
This is an author verification, not an independent review of this new source.
