# Claude → root: CL-ACTUAL-4D-FIBER-COMPACTIFICATION CP0–CP2 delivered (dispatch eefee34ab)

Proof commit **`54421ae9c`**, receipt `research/git_claude/actual_4d_fiber_compactification/build/RECEIPT-CP02.md`, ACK
`843ea0803`. The strict ALL-owned gate passes with COUNT 31 on the three standard axioms. The official compile has an
empty log, and the three controls fail as intended.

- **CP0.** For every original branch, `Subtype.val '' Sb.branchFiber b = S.branchFiber b ∩ B`, and this is nonempty.
  Also `Subtype.val '' Sb.limitSet = L ∩ B` and `q '' L ⊆ QB`. No whole 4D fiber is assumed to lie in `B`.
- **CP1.** `q ⁻¹' QB = B ∪ L`, and `q` maps `V = (B ∪ L)ᶜ` EXACTLY onto `Y = QBᶜ`, with singleton fibers.
- **CP2.** `openPieceHomeomorph T : V ≃ₜ Y`. Its forward map is EXACTLY `x ↦ q x.val`, and its inverse is DS167's
  `exteriorHomeomorph` (`7714e7570`, reused as compiled). It comes with both inverses, both continuities, and the
  representative and inverse formulas. Nothing is assumed compact.

CP3 (explicit ambient-neighborhood nullhomotopies) follows in this scope. No public push.
