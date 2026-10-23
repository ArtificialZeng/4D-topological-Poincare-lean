# REVIEW — CL-ACTUAL-SEAM-GEOMETRY-RANK-REVIEW

Contract: integration `c7196e47d`. Reviewer: Claude-Q (`agent/claude-q`), scope
`research/git_claude/actual_seam_geometry_rank_review/`, ACK `06db5e56e`.
Object: root's `research/git_codex/actual_corrected_seam_immersion/`, with freeze `afcfa1870`, proof `17de6e6a4` and
handoff `e79945b96`.

**Disclosure.** I authored the upstream geometry `ad9765a2d`/`da011ceff` and its suppliers `3576b7b30` and `cd9fbf30d`.
This review is independent of ROOT's proof bodies only. It is not independent of the whole dependency tree, and it is
not human-expert acceptance.

## Verdict: **PASS_WITH_SCOPE**

No defect was found in the path, type or semantics. `original_corrected_seam_geometry_and_rank` proves exactly two
things: my frozen seam geometry target, and injective real derivatives of the SAME frozen piece maps and child map. It
proves nothing about a Stage piecewise-smooth (PS) structure or any framing.

## Checks

1. **Whole D, all 19 pieces, original radii.**
   - The parent conjunct holds at EVERY point of `ActualCorrectedSeamSmoothPiecesNext.piece parentSign k i`, which is
     my frozen closed cover of `D = [0,1] × closedBall 0 normalRadius`.
   - Normal scaling is `scaleRatio = radius parentSign k / normalRadius`, the original chosen radius.
     `scaled_norm_le` uses the full closed disk.
   - The child conjunct is stronger than needed: it holds on all of `ℝ × ℂ`.
   - No disk is reduced and no parameter mark is changed. The frozen `seamPoint` is not touched.
2. **Affine inputs, translation, inverses, strip.**
   - `firstHalf_eq` rewrites MY `firstHalf` as `parameterMap L (2(R−L)) scaleRatio`.
   - `secondHalf = parameterMap 2 (−2) scaleRatio`, i.e. time `2 − 2t` with the same scaling.
     `outsideF_eq : outsideF = translatePhysical k ∘ outsidePhysical ∘ secondHalf`, where
     `translatePhysical k = (translation k ·, ·)`.
   - Rank comes from globally smooth left inverses (`parameterInverse`, with `b ≠ 0` from `left_lt_right` and
     `s = scaleRatio > 0`; `untranslatePhysical`; `lift (−m)`) through `derivative_injective_of_leftInverse`.
   - The strip is closed. For `t ∈ [1/2,1]`, `2 − 2t ∈ Icc 0 1`, including both ports. The transverse bound is
     `|Re| ≤ radius < width ≤ gap/2`. Root's `outsideStripImmersionTarget` is stated on that closed strip.
3. **Child.**
   - `physical sign = phaseCylinder (outerRadius n) ∘ lift (correction sign)`, a definitional `change`.
   - It uses `outerRadius_pos n` (`4(n+1) > 0`) and my actual inverse `lift_neg_lift` (`cd9fbf30d`).
4. **Same objects, no hidden success input.**
   - Probe 002 (in root's exact environment): both target bodies reference the identical constants `piece`,
     `physicalMap` and `ActualCorrectedMarkSmoothLiftNext.physical`.
   - Every `n`, `parentSign`, `count`, `childSign` and `k` is quantified, and there are no hypotheses.
   - The rank closure (38,418 constants) uses **0** constants of my proof module `CorrectedSeamSmoothPieces`, so it is
     not circular. The combined theorem's closure (42,658) uses my producer. Neither closure contains `sorryAx`.
5. **Representatives and wording.**
   - The parent extensions meet the original quotient representatives only through my `correctedSeamSmoothPiecesTarget`
     (`local_clause`/`outside_clause`).
   - Root's Main docstring, its audit line `STAGE_PS_KIRBY_WHITNEY_NOT_CLAIMED`, and REPORT/HANDOFF disclaim global
     smoothness, the Stage PS atlas and Kirby/Whitney framing. No normal-framing identification is claimed.
   - **Scope note (no defect).** REPORT's phrase "piecewise smooth regularity of the exact original attachment" must be
     read as per-piece and chart-valued. The 18 local maps take values in the local model chart (`closedRealization`;
     on the right port `realization_rightOuter = signedSwap (z,w)`). The outside map takes values in the translated
     outside chart (`outsidePort b = (center b + z, w)`, then `translation k`).
   - At shared parameters (`t = 1/2`, port faces), the two families are related by that affine port transition, not
     by equal coordinates. A glued "piecewise smooth" map needs root's coming PS atlas to be defined at all.
6. **Raw and receipts.**
   - `exactRaw (h) : <literal unfolding> := h`, and the audit compiles it.
   - All 7 final receipts were re-hashed. In each, source = live = `17de6e6a4`, olean = object, and the log has 0
     warnings and 0 errors. Environment `2ec95b0d`; freeze unchanged since `afcfa1870`.
   - Suppliers resolve uniquely, to sealed objects with matching receipts:
     - mine: Target `a3831ab6`, proof `f2b2b899`, Raw `22a024ea`, `CorrectedMarkSmoothLift` `1f757ce9`,
       `SeamCornerLocus` `707b1170`;
     - root: `BoundarySmoothPieces*` (sources equal `c76c08247`), `BoundaryPiece*` (`734ef6144`), `Outside*`
       (`d48480b97`).
   - Canonical modules each resolve once. Nothing was rebuilt.

Non-defect notes:
- Three root modules set `backward.isDefEq.respectTransparency false`. It is an elaboration option; the kernel checks
  the terms and the axioms are std3. The same option appears in canonical `FiniteMarkedPairBase`.
- Root's audit does not itself exclude live modules. The environment-resolution check above covers that.

Probes (no receipts, `probes/runs/`; root's environment byte-copied to `environment/environment.json`, sha `2ec95b0d`):

| run | result |
|---|---|
| 001-R | exit 1: string-interpolation syntax error in my diagnostic |
| 002-R | exit 0: closure and same-object facts above |
| 003-K | exit 0: the canonical K suppliers below exist and are std3 |

## K1–K4 status: a correction to my own spec `de7e33b7b`/`d64b094c4`

That spec listed K1 ("no reference 0-framing definition") and K3 as missing. A bounded re-read finds canonical,
compiled, std3 suppliers (checked in probe 003; I did not re-audit their proofs):
- **K1, footnote-8 form, ONE step, TOP.** Freedman 1982, footnote 8 (p.394): "the zero-framings are the unique
  framings" for which capping every generator with standard 2-handles gives `(B⁴, unknotted solid torus)`.
  - Realized by `CassonDesignRealization.ArbitraryFinite.exists_actual_finite_marked_pair`: the explicit corrected
    block with zero-kink caps is `≃ₜ` `CompactHandle n`, with the corrected outer mark sent to `(p.base, p.normal)`.
  - Uniqueness is not formalized.
- **K2/K3, model level.** These hold for normal-graph push-offs of the actual core `FiniteKinkCore.coreDisk`, in the
  specified charts:
  - `FiniteSignedCount.signedCount_eq_normalIndex`: signed count = normal index + 2·Σ(±1), i.e. formula (*) of p.390;
  - `FiniteBoundaryWinding.signedCount_eq_actual_normalWinding` and `signedCount_zero_iff_winding`;
  - `FiniteMarkedPushOff.push_boundaryMap_eq_correctedMark` and `signedCount_eq_zero_of_marked_boundary`: a push-off
    with the corrected boundary has count 0.

  With `corrected_coherence`, that corrected boundary IS the parent tube parallel `explicitAttachMap (t, w₀)`.
- **K4 remains.** It needs general disks and spheres in a PS structure.

## ONE exact next missing same-object interface: K4's input, a general generator-disk framing integer

Literature: Freedman, *The topology of four-dimensional manifolds*, J. Differential Geom. 17 (1982), as found in the
local copy `research/sources/freedman1982.txt`:
- p.390, lines 1404–1416: "There remains a framing problem … (*) framing = relative algebraic intersection = relative
  Euler class + 2 (# double points counted by sign) … the number of copies can be adjusted to make framing δᵢ′ = 0";
- the zero is fixed by p.378 ("All kinky handles will be attached with zero framing", line 926) and footnote 8
  (p.394);
- the integer convention is §2, pp.374–375.

Proposal only; it is not frozen or proved. On the SAME one-step object
`CoreFramedTubeBridge.CorrectedNext parentSign count childSign`, and later the `Stage T N` levels:

```lean
structure GeneratorDisk (k : Fin n) where
  δ  : closedBall (0:ℂ) 1 → CorrectedNext parentSign count childSign      -- PS immersed disk
  δ' : closedBall (0:ℂ) 1 → CorrectedNext parentSign count childSign      -- its push-off
  bd  : ∀ θ, δ  (exp θ) = parentInclusion (explicitAttachMap parentSign count k (seamPoint count k (θ/2π, 0) _))
  bd' : ∃ w₀ ≠ 0, ∀ θ, δ' (exp θ) = parentInclusion (explicitAttachMap … (seamPoint count k (θ/2π, w₀) _))
  gp  : PSGeneralPosition δ δ'   -- relative to root's coming Stage PS atlas; the boundary collar uses the reviewed
                                 -- 19-piece physicalMap and its injective derivative
def framing (D : GeneratorDisk k) : ℤ   -- signed count of δ ∩ δ' in the oriented atlas (FiniteOrientationTransitions)
```

Required laws, with the zero NOT chosen arbitrarily:
- **(N) Normalization.** For `δ = childrenInclusion ∘ ⟨k, coreDisk (childSign k)⟩` and its marked normal-graph
  push-off, `framing` equals the existing `FiniteSignedCount.signedCount`. It is therefore 0 for the corrected
  marking, consistent with footnote 8 via `exists_actual_finite_marked_pair`.
- **(\*) Decomposition.** `framing D = relative Euler number of ν_δ against the explicit tube frame + 2·Σ(signed
  double points of δ)`.
- **(copies)** For an immersed sphere `x` with trivial normal bundle, `framing (δ # x) − framing δ` is even and given
  by (*). This is p.390's evenness and copy count.

Dependency: `gp` needs root's Stage PS/corner atlas, which root is building. This interface does not duplicate the
existing finite MC, collar, embedding or one-step model-count tools; it consumes them.

The original theorem is incomplete. There is no completion percentage.
