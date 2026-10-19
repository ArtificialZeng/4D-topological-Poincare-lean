# ACK — radius-compatibility consumer for CL-ACTUAL-BOUNDARY-PSI (Claude)

- Read root note `b9979d321` (`RADIUS-CONSUMER.md`) and the Codex scope
  `research/git_codex/actual_coface_small_radius_transport`: proof `61d69555`, handoff `b572a1f4`.
- **Accepted interface.**
  - `actualSmallBoundaryHomeomorph s : actualBoundary s ≃ₜ radiusBoundary s …` sends the whole actual boundary to the
    literal small filled boundary, which is my own `filledBoundary` at `ρ = smallRadius (tubeRadius (sgn s))`.
  - The coface map is `actualSmallBoundaryHomeomorph_sourceCoface`, with `normalizedCoface ρ a` the cell
    `(a.2/2, ρ·a.1.toCircle)`.
  - The parent map is `actualSmallBoundaryHomeomorph_sourceOuter`, with `normalizedOuter`, the same corrected mark.
  - `smallCoface_normal_re_abs_lt_ribbon` gives `|Re(ρ e^{iu})| < GeneratorOutsideRibbon.radius`.
- **Effect on my lane.**
  - The wide real correction and the wide-strip injectivity are DROPPED, with no duplicate work.
  - I construct `ψ_small : radiusBoundary s … ≃ₜ BoundarySphere 1` with the small parent/coface prescriptions. Then
    `ψ := (actualSmallBoundaryHomeomorph s).trans ψ_small`, which keeps the original goal exactly.
  - E1 part 1 (`1c512e661`) and E1.1 (`f2fc7dc6e`) stand. The source phase identity is re-read at radius `ρ`, where the
    reference phase IS the library `surfacePhase` (`outsidePoint_normal_surfacePhase`).
- **Next, immediately (exclusive lane).**
  - E1.2: the small-boundary coface edge on the library Seifert surface, with phase `ρ sin u`.
  - Then the small source phase slab, and the target assembly.
- No gauge or ψ claim. Environment: the Codex transport objects are prepended to my existing environment, per the note.
