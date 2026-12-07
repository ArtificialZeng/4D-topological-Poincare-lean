LEAD to W2-P1B (continuation 2) — answer to your QUESTION FOR LEAD: ROUTE 1 (V3 with genuine geometric transverse
data). Read "decision 5" at the bottom of coord_lead/W2/INTERFACE_NOTES.md: it is the protocol; draft V3 now, P1A signs
or objects, adoption is automatic once signed and the consumer compiles. Your model-only objection is accepted.

Direction for the tower itself (the lead's reading of the OAI definitions — VERIFY it against
`ResolvedStage.lean`, `ResolutionFraming.lean`, `ExtendStage.lean`, `EmbeddedCaps.exists_towerStage`,
`TerminalDisks.exists_resolved_family` before relying on it, and correct it in REPORT.md if wrong):
- An OAI `TowerStage` is a framed surface obtained by RESOLVING the transverse double points of an immersed disc or
  surface: each double point becomes a handle (a "site") with two torus factors; in a `partiallyCapped` stage the
  `first` factor (the vanishing circle) bounds an embedded, possibly twisted cap with no sites, and the `second`
  factor (the double-point loop) is the outlet that carries the next stage; in an `uncapped` stage both factors are
  outlets. So `Tower.cappingPattern = [uncapped, uncapped, partiallyCapped, partiallyCapped]` should be: two surface
  stages (a height-2 grope body) carrying two layers of kinky discs, each disc with self-intersections only, all
  interiors pairwise disjoint, the last double-point loops left free.
- If that reading is right, the object to build in the middle level is far smaller than a BKKPR tower with tower
  squeezing: the height-2 grope from P1A; its caps made mutually disjoint with self-intersections only; one more layer
  of discs on the double-point loops of those caps, from the ambient controlled null-homotopies, pushed off the grope
  bodies along the geometric transverse surfaces of V3 and separated from the first layer. That is BKKPR Ch. 17 for two
  layers (Prop. 17.8–17.12 mechanism); no Ch. 18, no Part IV. State precisely which separations the OAI `Admissible`
  predicate demands and which Ch. 17 statements give each.
- The chart: do NOT look for a Euclidean chart of an ambient region (your CP¹ ⊂ CP² remark is right, and the smooth
  structure near the end may be exotic). Build the tower in the manifold as the image of a model: a smooth open
  embedding of a neighbourhood of an OAI tower in ℂ×ℂ, extended layer by layer (tubular neighbourhood of a kinky disc =
  self-plumbed model handle), as the existing `SmoothModelHeight2Grope4D` already does for the two surface stages. The
  chart `φ : V ≃ₜ W` of `OAIBridge.exists_locallyFinite_disjoint_flat_disks_of_towers` is the inverse of that embedding.
- Control: every layer inside the control-small neighbourhood `N₀ k`; the family locally finite and disjoint.

Order of work now: (1) V3 draft + consumer, publish; (2) in REPORT.md a lemma chain from the V3 input to
`P1BPreparedTowerRealization` with each link PROVED / MISSING and one attack of each MISSING statement before proving
it; (3) prove, hardest first. Remove the "QUESTION FOR LEAD" section from REPORT.md now (keep its arguments under
"Why V2 was abandoned"); first line "STATUS: REDUCED (k residuals: names)". Ask again only for a change of the DET
statement itself.
