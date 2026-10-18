# CL-003-DESIGNCOMPACT — build record and handoff

Date: 2026-10-19 UTC. Author: Claude (Desktop), branch `agent/claude`. ACK `a1707767`. Proof commit `71ba8030`.

## Source and commands

- Source: `research/git_claude/shrinking/DesignCompactCore.lean` (168 lines), sha256
  `92c62ad7daa73b0c3e582c58c4dc1cd6bb553c432d54772a2b1e9f7ac90faabb`. Imports `DesignQuotient` (`a9d37700`) and
  `Localization` (existing `restrictPiece`); neither changed.
- Author compile: `leancheck.sh <abs path>` (official Lean 4.35.0, pinned read-only LEAN_PATH, `-DautoImplicit=false
  -DmaxHeartbeats=8000000`): exit 0, zero errors, zero warnings. Log `compile-run-01.txt`. (An earlier run of the
  same file failed only in the nonvacuity statement, where an inline proof term blocked instance synthesis, plus two
  linter warnings; fixed by naming `solidTorus_subset_refl_source`, `omit` and `have`.)
- Independent audit: separate file importing the compiled object, `#check` of the four main statements,
  `#print axioms` of six terminals: exit 0, no `sorryAx`. Log `axcheck-run-01.txt`.
- Axioms of every terminal: `propext`, `Classical.choice`, `Quot.sound` only.

## Terminals

Objects exactly as in the packet, for every `D : DesignTree`, metric `X`, `e : OpenPartialHomeomorph Ambient X`,
`he : solidTorus 2 ⊆ e.source`: `C = D.stage e 0`, `π = D.designQuotMap e he`, `Yc = π '' C`,
`πc = restrictPiece π C`, `Ac = {x : C | (x : X) ∈ e '' (relPlane ∩ solidTorus 2)}`.

- `DesignTree.nearHomeomorphismRel_core : NearHomeomorphismRel πc Ac`.
- `DesignTree.exists_homeomorph_core (hε : 0 < ε) : ∃ h : C ≃ₜ Yc, (∀ x, dist (πc x) (h x) < ε) ∧ ∀ x : C,
  (x : X) ∈ e '' (relPlane ∩ solidTorus 2) → h x = πc x` (the relative agreement equation is kept).
- `DesignTree.nonempty_homeomorph_core : Nonempty (C ≃ₜ Yc)`.
- Generic, any metric `X`, `Y`: `shrinkableRel_restrictPiece` and `nearHomeomorphismRel_restrictPiece (hπ :
  Continuous π) (hT : DefiningSequenceData π T) (hsh : ShrinksInside T A) (hCc : IsCompact C) (hTC : ∀ i, T i ⊆ C) :
  NearHomeomorphismRel (restrictPiece π C) {x : C | ↑x ∈ A}`; `mem_iff_mem_of_support`,
  `continuous_restrictPiece`, `surjective_restrictPiece`, `DesignTree.stage_subset_stage_zero`.
- Nonvacuity: `nearHomeomorphismRel_core_uniformTree_model r s` (identity chart, `uniformTree r s`).

## Producer (as the packet asks)

The SAME homeomorphisms `h : X ≃ₜ X` of `D.shrinksInside_rel_stage` are used. Each is the identity off `T i ⊆ C`
and maps `T i` into itself (components), so `x ∈ C ↔ h x ∈ C` for all `x`, which covers `h.symm` as well;
`Homeomorph.subtype` restricts `h` to `C`. The fixed-set condition and both metric inequalities transport to the
subtype metrics of `C` and `Yc`. `CompactSpace C` comes from `D.isCompact_stage`, `CompactSpace Yc` from the
continuous image; then the compact relative Bing criterion `nearHomeomorphismRel_of_shrinkableRel` concludes. No
supplied shrinkability, approximating homeomorphism, alternative quotient, diameter premise or compactness of `X`.

## Not claimed

Identification with an arbitrary Casson handle; Theorem 8.1 for the actual α; any extension to all of noncompact `X`;
any main-theorem status. Nondegeneracy of the branches (more than one point) is neither proved nor used.

## Exact residuals for the ambient extension (`nearHomeomorphism_of_nearHomeomorphismRel_subtype`, K = C)

1. `SupportedIn π C`: compact, saturated, singleton fibres outside `C`. Follows from the depth-0 case of the fibre
   law (`N 0` is unique). Not yet written, but no obstacle.
2. Agreement on `frontier C` instead of `Ac`: use stages from depth 1 on, whose homeomorphisms are the identity off
   `T 1`, together with `D.stage e 1 ⊆ interior C` (children lie in `‖p.2‖ < 2`, and `e` is open on its source).
   Not yet written.
3. `IsClosedMap π`: not derivable from the current statement of `exists_finiteCollapse`. The chosen witness is known
   only to be 1-Lipschitz, surjective and to have the right fibres, and such a map need not be closed. The same
   induction also proves the lower bound `min (dist x y) (infDist x (⋃ l)) ≤ dist (π x) (π y)`, which gives
   closedness, but adding it to the statement changes the chosen `depthMap`. That is a revision of `a9d37700`, so it
   waits for root's decision ("do not redo quotient").
