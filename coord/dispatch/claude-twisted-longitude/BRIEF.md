# CL — the actual longitude of the proposed source twist, bounded geometry only

Owner Claude, same existing worktree/branch, NEW sibling `research/git_claude/shrinking/WhiteheadLongitudeIntersectionTwisted.lean`. This formalizes the resumed proposal `f0e020be`/`9763771d`, after the completed boundary packet `98d2e02e`/`d7f474b2`. Root acknowledges those real producers. Keep the frozen coface contract and original stage definitions unchanged.

Exact curve: `twistedLongitude (u : Real.Angle) := tubeChart (u, (u.toCircle : ℂ)^2)`. This is the already proposed `sourceDehnTwist2` at the literal transverse parameter 1, not a new definition of the actual Casson attaching pair.

First checkpoint: decide by proof on the ORIGINAL coordinates the proposed exhaustive source law:

```lean
∀ u : Real.Angle,
  (∃ p ∈ spanDomain, twistedLongitude u = spanMap p) ↔
    u = (cA : Real.Angle) ∨ u = (cB : Real.Angle) ∨
    u = ((3*Real.pi/2 : ℝ) : Real.Angle) ∨
    u = ((5*Real.pi/2 : ℝ) : Real.Angle)
```

This is a PAPER PREDICTION, not a certified lemma. If a literal counterconfiguration exists, preserve it and report the exact corrected finite intersection specification; do not force a false four-case law or modify the curve. Root does not approve strengthening hypotheses to make this prediction true.

If it holds, prove the four source points distinct and expose the actual spanDomain witnesses (their numerical/trigonometric coordinates, not a `choose` hiding intersection geometry). Then strengthen to the exhaustive `(u,p)` law using original collision/edge laws. The old untwisted two-tip theorem must be reused wherever relevant, not reproved.

Second checkpoint: actual local derivatives and transverse signs of all intersections for the same parameterized sheets; compare to the already proved `coreBoundaryParam`/global clockwise lift. The proposed local pattern +,+,-,- is likewise to be proved from the actual coordinate derivatives. No linking integer or corrected CP2 follows for free. The classical linking/intersection theorem and the positive signed framed comparison remain separate consumers.

Minimum imports: existing WhiteheadTube, WhiteheadSpanningDisk, WhiteheadLongitudeIntersection, WhiteheadBoundaryParametrization; compiler-required APIs only. No broad route reading, twist-library rewrite, new Casson geometry definition or new independent repository. Preserve the explicit cut-ball proposal for its later positive comparison consumer.

Official435 actual new-source compile, standard3 targets, proof SHA and handoff; continue checkpoints on own actual success without review wait. Root may supply API help on a specific compiler failure. No model/account/permission/publication changes. This bounded task is actual geometry, not a claim that the final theorem is open or that the old target is kernel-refuted.
