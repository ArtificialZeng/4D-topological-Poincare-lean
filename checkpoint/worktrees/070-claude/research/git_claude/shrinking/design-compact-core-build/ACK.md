# ACK — CL-003-DESIGNCOMPACT

Date: 2026-10-19 UTC. Author: Claude (Desktop), branch `agent/claude`.

Packet `coord/dispatch/claude-design-compact-core/BRIEF.md` (integration `b79f2dae`) received and accepted. The
preceding DesignQuotient handoff is complete: proof `a9d37700`, handoff `ce6da54e` (supersedes `ec3a6c09`).

Plan, with the packet's actual objects `C := D.stage e 0`, `π := D.designQuotMap e he`, `Yc := π '' C`,
`πc := restrictPiece π C` (the existing literal restriction of `Localization.lean`) and
`Ac := {x : C | (x : X) ∈ e '' (relPlane ∩ solidTorus 2)}`:

1. A homeomorphism of `X` that is the identity off `T i ⊆ C` and keeps `T i` in itself satisfies
   `x ∈ C ↔ h x ∈ C`, so `h` and `h.symm` both preserve `C`; restrict the SAME `h` with `Homeomorph.subtype`.
2. Generic: from `DefiningSequenceData π T`, `ShrinksInside T A` and `∀ i, T i ⊆ C`, prove
   `ShrinkableRel (restrictPiece π C) {x : C | ↑x ∈ A}` by transporting the two metric inequalities and the fixed
   set (subtype metrics), then `NearHomeomorphismRel` on compact `C` and compact `π '' C` by the compact relative
   Bing criterion `nearHomeomorphismRel_of_shrinkableRel`.
3. Instantiate with `D.definingSequenceData_designQuotMap`, `D.shrinksInside_rel_stage`, `D.isCompact_stage`; derive
   `∃ h : C ≃ₜ Yc, ∀ x ∈ Ac, h x = πc x` and `Nonempty (C ≃ₜ Yc)`.

No supplied shrinkability, approximating homeomorphism, alternative quotient, diameter premise or compactness of
`X`. New file `research/git_claude/shrinking/DesignCompactCore.lean` and this directory only.
