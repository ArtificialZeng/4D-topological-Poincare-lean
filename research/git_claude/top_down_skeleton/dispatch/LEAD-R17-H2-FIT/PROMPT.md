# LEAD-R17-H2-FIT — H2 layout: certify the index-zero fit (revision R2), re-prove A2 on it, then A3

Read first, completely, and obey: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R17.md`.

- Scope (the only place you write): `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_r17_h2_fit`
- Module prefix `H2N`; namespace `Poincare4D.H2N`. HARD TIME BOX: 120 minutes; final message by minute 115.
- The scope's environment is the accepted `marks` environment of the H2 layout lane plus your own `objects/` (the lead's
  import probe passed: `dev/probe/LeadImport.lean`, run 001).

## Direction — a decision of the lead

The H2 frame needs ONE closed slab layout on the anchored H1 output. The last round fixed it as closed definitions and
proved A2 on it (all in `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h2_e1_a1_r16`):

```lean
-- fit/source/H2KFootprints.lean, line 20
def Poincare4D.H2K.designedFit (O : AnchoredOutput seed) (i : ℕ) : SharpFittedPatches (canonicalWindows O) i :=
  Classical.choice (sharpFittedPatches_at O i)
-- fit/source/H2KJointLayout.lean
def jointLayout …   def jointSlabs …   def jointPush …
theorem Poincare4D.H2K.a2_on_joint (O) (B X) : A2TargetR2 (jointLayout O B X) (jointSlabs O B X) (jointPush O B X)
```

A3 on this layout is BLOCKED at the index-zero Y-away slab wall (`marks/HANDOFF.md`, read it first, then `CANONICAL.md` and
`fit/FIT_DESIGN.md`): `designedFit O 0` is an opaque choice from a type that omits the certificate `bottomExtra = none`, and
that type admits a witness with two touching away balls whose slab has an exposed singular contact
(`zero_fit_allows_touching_away`, `zero_fit_allows_singular_away_slab`, compiled). By rule 3.4 of the common rules nothing
about the smoothness of that wall can ever be proved for the opaque choice. THE LEAD DECIDES (checkpoint decision 7.3):
**the supplier is strengthened; the certified fit becomes the canonical one, as layout revision R2.** The certified type is
inhabited: `Poincare4D.H2K.zero_fit_admits_no_extra` (`marks/source/H2KMarkRepairWitness.lean`).

## Targets, in order

**T1 — the R2 supplier.** `Poincare4D.H2N.designedFitR2 (O : AnchoredOutput seed) (i : ℕ) : SharpFittedPatches
(canonicalWindows O) i`, chosen from an existence statement that carries the certificate, with the compiled facts
`designedFitR2_zero_no_extra : (designedFitR2 O 0).bottomExtra = none` and whatever the consumers below use of the old fit
(for instance the squeeze scale `b`: `zero_fit_admits_no_extra` keeps `D.b = (designedFit O 0).b`). Check FIRST whether a
certificate is also missing at positive indices or for the other three roles (the handoff says the base read is
non-vacuous there; verify it on the type, not on the prose) — if so, put ALL needed certificates into the R2 existence
statement now, in one revision, and say which.

**T2 — the R2 layout and A2 on it (this makes R2 adoptable).** Closed definitions `jointLayoutR2`, `jointSlabsR2`,
`jointPushR2` (the same formulas over `designedFitR2`) and

`Poincare4D.H2N.a2_on_jointR2 (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    A2TargetR2 (jointLayoutR2 O B X) (jointSlabsR2 O B X) (jointPushR2 O B X)`   (gate root).

Thirteen accepted modules mention `designedFit` (`fit/source`: `H2KFootprints`, `H2KSlabGeometry`, `H2KTrack`,
`H2KJointSeeds`, `H2KA2`; `marks/source`: `H2KMarkFootprintObstruction`, `H2KMarkSlabObstruction`, `H2KMarkAwayClearance`,
`H2KMarkFitZero`, `H2KMarkRepairWitness`, `H2KMarkSlabBaseGerms`, `H2KMarkWallResidents`, `H2KMarkSlabProductRead`), twelve
mention the layout names. Preferred design: make the construction PARAMETRIC in the fit family — definitions
`jointLayoutOf (D : ∀ i, SharpFittedPatches (canonicalWindows O) i)` etc. and `a2_on_jointOf D`, then
`jointLayoutR2 := jointLayoutOf designedFitR2` — so that a later change of the supplier costs nothing and the old layout is
the instance `D = designedFit` (state that as a `rfl`-lemma if it holds). If the accepted proofs use more than the fields of
the fit, port the cone module by module under `H2N` names instead. Either way the accepted modules are NOT touched.
Until `a2_on_jointR2` has an official exit 0, R2 is only PROPOSED.

**T3 — what A3 needs, on R2.** Port (or obtain from the parametric form) the marks results A3 uses: the chamber charts
(`joint_y_chamber_chart`, `joint_q_chamber_chart`, `joint_chambers_nonempty`), the index-zero Q⁺ bevel charts, the slab
charts over base interiors, the wall residents and the product read (`joint_slab_wall_product_read`) — now NON-VACUOUS at
index zero for the `yAway` role because of the certificate; prove that non-vacuity explicitly.

**T4 — A3 itself, as far as the time allows, in this order:** (a) native smooth charts on the walls and rims of the short
slabs, all four roles, every index including zero (the reductions `joint_y_piece_of_slab_wall_charts`,
`joint_q_piece_of_slab_wall_charts` say exactly what is missing); (b) a smooth collar on each marked face, one compatible
height and field, the protected product bands; (c) the actual `JointMarkSupply (jointLayoutR2 O B X)` and, through
`a3_from_jointMarkSupply`, `A3Target` on the R2 layout. Report each of (a)–(c) in its honest class.

## Boundary conditions of this lane

- ONE canonical witness from now on: `jointLayoutR2 O B X` with `jointSlabsR2`, `jointPushR2`. Nothing in T3–T4 is proved on
  the old layout, on the `joint/` correction layout, or on a private variant.
- Frozen, never edited: `A2TargetR2`, `A3Target`, `JointMarkSupply`, `SharpFittedPatches`, `Layout`, `canonicalWindows`,
  `AnchoredOutput`, the H2 frame statements (`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h2_frame_r16/leaves2`),
  and every accepted module of `lead_h2_e1_a1_r16` (`source`, `joint`, `fit`, `marks`, `a3_marked`). Never build inside them.
- Do not strengthen `SharpFittedPatches` itself and do not change `canonicalWindows`; the revision is in the SUPPLIER
  (which witness is chosen, from which existence statement).
- Out of scope, list as follow-ups if you meet them: B1, B2 (statements R3b/R3c), B3, C1 and the reconciliation of
  `c1WindowsR31` with the layout's windows; the Diagram 10.6 labels.
- Final message, first line: `CLOSED` only if `A3Target` on the R2 layout is PROVED; otherwise `REDUCED` with
  "R2 adoptable: yes/no (a2_on_jointR2 exit 0 or not)" and the exact remaining A3 statements; "open rows of the H2 frame
  touched: A2 (re-proved on R2 or not), A3 (open/closed)".
