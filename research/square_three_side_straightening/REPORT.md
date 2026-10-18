# Explicit ambient straightening of the three square sides

Author gate PASS: official Lean4.35.0; one fresh full source, 15 public declarations, zero source diagnostics, only standard three axioms. Evidence: `evidence/verification.json`. Actual recursive import headers4956; tracked sources/configuration4993; all hashes fixed. Frozen source SHA256 d7d513714ddbb886afb3ed097ba3949f734a59d44dbe0d12cde53a54edabd86e. Independent review is pending; not canonical yet.

The ambient planar map is a composition of actual homeomorphisms: translate the second coordinate by −1, apply the existing corner flattening, apply a linear and continuous vertical shear, and translate the first coordinate by1. Both inverses and continuity are proved. On the three marked sides it gives

- `(0,s) ↦ (s,0)`;
- `(t,1) ↦ (1+t,0)`;
- `(1,s) ↦ (3−s,0)`.

These are whole interval formulas, not just endpoints. The entire square maps exactly onto the closed triangle `{(u,v) | v≤0, 0≤u+3v, 2u−3v≤6}`; the fourth side becomes the other two triangle edges. The ambient product with the identity on C fixes every complex normal parameter. Exact membership and image of the entire square×closedDisk hold for every real radius, including the empty degenerate case.

This is the missing explicit planar preparation for simultaneous normalization of the two complete cut feet and the joining tube after the cap's marked cylinder coordinates are constructed. It is not itself a ball-to-ball comparison or a Kirby-framing theorem. No desired geometric conclusion is assumed.
