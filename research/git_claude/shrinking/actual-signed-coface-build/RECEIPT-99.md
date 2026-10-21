# Compile and axiom receipt 99 — CP2.6: tools for the global gluing

- Same task, CL-ACTUAL-BOUNDARY-PSI, CP2 (`CP2-GLUING-DESIGN.md`). Builds on receipts 96 (`radiusBoundary_cases`,
  `lowerS`) and 98 (target cover). Read-only consumers: CP1 (`sourceOuter_ne_sourceCoface`, injectivity), the
  Codex transport (`actualSmallBoundaryHomeomorph`, `smallSourceOuter`, `smallSourceCoface`) and the library cut
  ball (`ballFold_eq_iff`, `ballFold_ballTube`, `ballCocore_mem_sphere`, `cutBall_boundary_iff`,
  `lower_mem_filledBoundary_iff`).
- Source: `research/git_claude/shrinking/ActualBoundaryPsiGlueTools.lean`, 148 lines, sha256
  `8cae4131d1d964e61f0d131932508031ad8adcd2e0a0f3f31c7def0ba2958d9a`.
- Official Lean 4.35.0 via `compile-small3.sh`: exit 0, empty log (`compile-psi-e3o-GlueTools.txt`).
- Owned audit (`AuditGlueTools.lean.txt`): `AUDIT-GLUETOOLS owned declarations=9 nonstandard=0`
  (`audit-psi-e3o.txt`). `#print axioms`:
  - `exists_glue`, `lowerS_mem_radiusBoundary` and `smallSourceOuter_ne_smallSourceCoface`:
    `[propext, Classical.choice, Quot.sound]`;
  - `glue_injective`: no axioms.
- Controls (`ControlPsi-e3o.lean.txt`, `control-psi-e3o.txt`; exit 1). All three fail semantically:
  1. A map that is not constant on the fibres (`Bool → Unit`, identity upstairs) is claimed to glue. The fibre
     condition needs `Bool` to be a subsingleton.
  2. The lower point of the small tube core is claimed on the small boundary. Its own tube parameter `w = 0` violates
     the open-tube hypothesis.
  3. The forced parent and coface pieces are claimed to meet. They are disjoint.

## Proved

- **`exists_glue`**: let `E : K → Y` be a continuous surjection from a compact space onto a Hausdorff space. Then
  `E` is a quotient map. So every continuous `G : K → Z` that is constant on the fibres of `E` descends to a
  continuous `χ` with `χ ∘ E = G`.
- **`glue_injective`**: if `G p = G p' → E p = E p'` holds as well, `χ` is injective.
- `t2Space_filled`: the small filling is Hausdorff, via the existing cancellation homeomorphism onto a bidisk.
- **`lowerS_mem_radiusBoundary`**: let `P` be a plumbing-boundary point that is not an open small-tube point
  `tubeAt z w` with `‖w‖ < ρ`. Then `lower P` is on the small filled boundary. This is the converse of the
  lower-point half of `radiusBoundary_cases`. It checks the three CP2 conditions on a ball-fold representative:
  - the sphere condition: `ballCocore_mem_sphere` on the feet, `cutBall_boundary_iff` off them;
  - the co-core condition: `cocore_mem_boundary_iff`;
  - the open sub-tube condition: `ballFold_ballTube`.
- `smallSourceOuter_injective`, `smallSourceCoface_injective`, `smallSourceOuter_ne_smallSourceCoface`: proved by
  transport from CP1. `parentOuter_injective` and `continuous_parentOuter` are proved directly.

## Not claimed

None of the following is proved here:
- the gluing map `χ` of ψ, its seams and the separation of its pieces;
- ψ;
- Codex's window product `Φ` (`FullProductExists`, still OPEN);
- CP3.
