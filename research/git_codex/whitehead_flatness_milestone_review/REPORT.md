# Semantic milestone review: original lifted longitude disk flatness

**Verdict: PASS for the committed terminal theorems and their stated model-level scope.**

Reviewed proof: `0cc63da3f7fbdaaeeb4abf46019d425b5676dc74` on `agent/claude`; handoff `86ddcb43`. Source: `research/git_claude/shrinking/WhiteheadSpanningDiskFlat.lean`, SHA-256 `03cbe5614dbcc1c6596b7f11b6d2e3bc0686b80b45a8bc659d231117daa0aa30`. The working source matched that committed snapshot at review. This report does not accept the entire Freedman construction or presume that future Cantor descendants meet the hypotheses.

## Exact accepted assertion

For `0 ≤ R ≤ 2`, a continuous **globally defined** real height `H : ℝ × ℝ → ℝ` satisfying

```lean
∀ r ∈ Set.Icc (-(1 / 8) : ℝ) (1 / 8),
  H (r, 0) ≠ H (r + 2 * Real.pi, 0)
```

produces `IsFlatTwoCell (heightLift H '' truncDisk R)`. The corollary for `boxLift W L` proves this when `W > 0`, with no residual height-separation premise.

Expanding the actual definitions, this is an open embedding of **all** `EuclideanSpace ℝ (Fin 4)` into `Real.Angle × (ℝ × ℂ)` whose image of the standard coordinate-plane closed unit disk is exactly the specified lifted truncated disk. It is not just a disk embedding, an assumed tubular chart, or an embedding of the two-dimensional parameter domain. The new `TerminalAudit.lean` type-checks this fully expanded contract against the actual theorem.

## Checks made

1. **The correct disk is retained.** `truncDisk R` is the original `spanDomain` minus the four explicitly defined open boundary collars from `WhiteheadSpanningDiskCollarTrunc.lean`. `heightLift H (s,t) = ((s : Real.Angle), H(s,t), (t : ℂ) * WI s)` is the original longitude spanning map lifted in the radial level. The theorem does not substitute an old meridian disk or choose a new model disk as its conclusion.
2. **The plane-to-disk correspondence is setwise equality.** `mem_truncDisk_iff_scale` uses the proved original truncation profile. The continuous, positive `truncScale` makes a genuine global planar coordinate change; its cap formulas agree at the two junctions. `compress_image_planeDisk` proves that the all-space compression preserves the standard disk as a set. `flatChart_image_planeDisk` proves both directions of the final image equality.
3. **The thickened map is genuine ambient geometry.** `flatGHomeo` and `flatShearHomeo` have explicit inverses and continuity proofs. `coordHomeo` maps coordinates `(x₀,x₁)` to the disk and `(x₂,x₃)` to the normal directions; the expanded `flatShear_flatG_coord` matches that convention. The angle covering is globally continuous and open. Composition with the open all-space compression gives a continuous open map on the whole four-dimensional Euclidean space.
4. **Global injectivity is proved, not assumed.** Compactness supplies a positive clasp-height margin on a slightly enlarged interval and perturbed sheet coordinates. The compressed range fits in the required angle-width bound. Equal angle values split into zero or one full turn in either direction. The zero-turn case uses the actual homeomorphism inverses. In the other two cases the original constant values `WI s = i/4`, `WI(s+2π) = 1/4` force small sheet coordinates, and the height margin contradicts the allowed normal thickening. The positive choices `M = 4/ε` and `η = min (ε/2) (g/4)` meet the required inequalities.
5. **No desired-result premise or cyclic reference.** The terminal takes only the explicit radius bounds, continuity, and clasp separation. The proof constructs `IsOpenEmbedding` and image equality. The import `ChartPlaneFlat` provides general compression and coordinate tools; the new proof does not invoke its old meridian-disk flatness theorem to justify this longitude disk. The specific `boxLift` corollary discharges the separation premise with `boxHeight_clasp_lt`.
6. **Downstream meaning is limited but real.** `Theorem81Assembly.theorem81_assembly` requires flatness of the actual nontrivial fibers of `α₂`, in its quotient source `X₁`. This result supplies flatness of the original modeled lifted disk in `Ambient`. Actual chart transport, Step-1 transport to the quotient, fiber identification, family nullity and protected-set disjointness remain separate obligations. They must not be marked discharged by this theorem alone.

## Important consumption qualification: extension of a future height

The handoff's suggestion that a height known only on the truncated disk can simply be extended by Tietze is incomplete **as a recipe for supplying this terminal's full premise**. Tietze supplies continuity and preservation on that closed disk; it does not on its own preserve inequalities between points outside it.

In fact the definitions give

```text
truncLeft R  = -1/8 + R/8192
truncRight R = 2π + 1/8 - R/8192.
```

For `R > 0`, part of the terminal's full clasp interval `[-1/8,1/8]` lies outside the truncated disk's left/right parameter extent. Embeddedness on the truncated disk only controls pairs whose **both** preimages remain in that disk. Therefore a later limiting height needs either a globally defined continuous extension with the full displayed separation property explicitly proved, or an appropriately localized variant of this flat-chart argument. Neither follows merely from “apply Tietze”.

This is a future-consumer qualification, **not an error in either current theorem**. The actual `boxLift W L` height is already globally continuous and has the full clasp separation, so it is unaffected. No interruption or replacement of the currently running Cantor task is required; its terminal must simply retain or establish the needed separation before consuming this theorem.

## Verification evidence

* Read the new 620-line module, receipt 09, handoff 08, and only the directly used definitions/constructors from `FlatCellStar`, `ChartPlaneFlat`, `WhiteheadSpanningDiskHeight`, `WhiteheadSpanningDiskCollarTrunc`, `WhiteheadSpanningDiskCollarRetained`, `WhiteheadSpanningDiskBoxHeight`, `WhiteheadTube` and the assembly's terminal signature.
* Recompiled the **single exact new source snapshot** using official Lean 4.35.0 and the author's existing stable435/development objects. Result: exit 0, empty output, 10.39 seconds. No dependency rebuild. See `compile.json` and `compile.log`.
* A fresh expanded-contract terminal audit compiled successfully and queried the two terminal theorems, `flatChart_image_planeDisk`, and `exists_clasp_margin`. All four depend only on `propext`, `Classical.choice`, `Quot.sound`. See `TerminalAudit.lean`, `terminal-audit.json` and `terminal-audit.log`.
* The author's receipt and axiom output cover all 39 new theorems and the three named construction definitions, reporting the same standard three axioms. Those existing queries were read, not repeated wholesale.

## Independence and scope

The reviewer did not author this flatness proof and made no edits to Claude's source or task. The reviewer has prior project context and participated in earlier consumer planning, so this is an independent implementation/semantic check within the same project, not a context-blind external referee report. The older dependency library was not re-audited or rebuilt. The cited Freedman p.409 graph-disk motivation does not itself certify the unfinished route-1 design, Cantor sub-induction, Casson standardness, DET, or the original Poincaré theorem. Those remain open formalization obligations.
