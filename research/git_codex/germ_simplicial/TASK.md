# CX-REGULAR-GERM-KAN

Owner: Codex. State: AUTHOR_COMPILED; scoped milestone semantic review pending.
Write scope: research/git_codex/germ_simplicial/; existing upstream sources read-only.
Source: Lashof Aarhus 1970 printed pp292–296: actual uniform spatial regular
germs, simplicial operations, Kan property and local restriction fibrations.

Exact objects: `LashofRegularGermSSet.regular M Q X` has n-simplices the EXISTING
`LashofRegularGerms.Germ (coordinateSet ℝ (Fin(n+1))) M Q X`. Its arbitrary
simplex maps are existing continuous parameter pullback. `restriction hXK`
is the EXISTING spatial germ restriction, not a type storing a filler.

Actual proved endpoints:
- `regular_kan M Q X : KanComplex (regular M Q X)` for arbitrary topological M,Q,X.
- `index_zero_restriction_fibration Q` on the original zero-handle core/attaching.
- `index_one_restriction_fibration Q` on the original E4 handleCore/attaching.
- `index_two_restriction_fibration Q` and `index_three_restriction_fibration Q`
  on the original two/three-handle geometries.
Index1–3 require only the existing target T2Space hypothesis, not a desired filler.
The full exact signatures are in RestrictionFibration.lean/RegularGermKan.lean.

Prerequisites reused: original actual LocalStandardFaceLifting index0–3,
existing regular parameter family quotient/reparam, finite common-neighborhood
horn pasting, whole-front/whole-horn pair homeomorphism; pinned Mathlib horn
colimit/Yoneda/Quillen APIs. No old-library rebuild was needed.

Author checks: official Lean4.35, all seven source modules compiled. Final
combined Milestone-01 import/terminal audit also consumes GeneralComparison,
EXIT0, zero error/warning, all queried endpoints standard3 only. Existing
inherited object provenance is retained; no fresh whole-library claim.

Boundary: this discharges actual REGULAR vertical inputs locally and the
regular complexes' Kan property. The actual FORMAL quotient/fibration,
differential natural transformation, horizontal homotopy equivalences and
spatial/global B/S2 still remain. No original Poincare or DET completion claim.
Commit SHA is recorded in the separate handoff after the proof commit exists.
