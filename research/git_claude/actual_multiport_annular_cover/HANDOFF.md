# HANDOFF — CL-ACTUAL-MULTIPORT-ANNULAR-COVER

Status: **DONE (author-compiled).**
- ACK `3372101fc`, freeze `7e4aed6f4`, proof `f8e988d4f`; this handoff commit follows.
- Gate-001: ALL49, std3, `@exactRaw`, zero warnings. Target-001 (namespace) failure kept.

## Consumer API (annular SOURCE domain for root's global ray patching)

Import `MultiportAnnular` from this scope's `objects/`. `LEAN_PATH` = this scope's `objects`, then root's MC
environment; see `environment/environment.json`.

- Frozen sets in `Poincare4D.ActualMultiportAnnularNext`: `inner`, `wideOpen`, `annulus`, `rim`, `exterior`, `cut`.
- In `Poincare4D.ActualMultiportAnnularProof`, with `sign W R hscope hr hRW`:
  - `isOpen_inner`, `isOpen_wideOpen`, `isCompact_annulus`, `isClosed_cut`, `isClosed_exterior`;
  - `cut_eq`, `annulus_inter_exterior`, `annulus_disjoint`;
  - `annulusHomeomorph k` with `annulusHomeomorph_apply` (literal `e_k (z, (r_k + (R_k − r_k)u) • θ)`, by `rfl`);
  - `annParam k : loopCircle × (sphere 1 × I) ≃ₜ annSource k`, in chart coordinates;
  - `inner_eq`, `originalTube_eq_chart`;
  - `admissible_radii sign`.

## Pitfall

- In a section, a theorem whose STATEMENT does not mention `hscope`/`hr`/`hRW` but whose proof uses them needs
  `include … in`; otherwise the argument order shifts at use sites.

## Open

Rays and global gluing (root), the full Stage MC, smooth/Kirby, 4.3–5.1, infinite Casson, DET, the product. No push.
No agents or other models.
