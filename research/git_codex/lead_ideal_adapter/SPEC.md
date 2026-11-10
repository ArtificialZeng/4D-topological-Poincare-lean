# I2 adapter specification — phase 1, 2026-11-11

Status: **STATEMENTS ONLY; independent target review pending.** This packet proves none of the targets. The original
four-dimensional topological Poincaré theorem remains **INCOMPLETE**. Authority is the human's scoped
`LEAD-CX-ADAPTER` brief and integration `coord/LEADERSHIP.json` (Claude leads). No dispatch or integration is attempted.

## 1. Source-level check of the one-step sketch

Write `A = Real.Angle × ℂ`, `σ = idealShift`, `a_k = childA k`, `c_n = childC`, and
`B = gaugeH(sign k) ≫ twistH ≫ tubeChart ≫ conjH(sign k ^^ true)`. The source definitions give

```
idealStep sign k (x) = affH a_k c_n (rotC σ (B x))
stepChart sign k (x) = affH a_k c_n (rotH (childPhase sign k) (B x)).
```

`rotH` preserves the second coordinate. Thus, if `B x = (θ,z)` and `Z = a_k + c_n • z`, the required correction
in PARENT coordinates is the circle-valued function

```
u_k(Z) = childPhase sign k (c_n⁻¹ • (Z − a_k)) * (angleH (σ : Real.Angle))⁻¹.
```

A real lift `L_k` of `u_k` gives the raw local correction `(θ,Z) ↦ (θ + (L_k Z : Real.Angle),Z)`.
The affine pullback and the subtraction of `σ` are essential. `childPhase` is continuous on ALL of `ℂ`, by its clamp
and `innerPhaseExtension` definition; it depends on all sibling signs, not just `sign k`. There is no valence bound
or phase-size hypothesis. The ideal chart, in contrast, uses only `n`, `k`, `sign k`, exactly as `Step` records.

**What must be corrected in the sketch.** A raw correction does not fix a boundary collar. For `n = 1`,
`innerPhaseExtension_one` makes `childPhase = 1`, so the raw correction is the nonidentity constant rotation `−σ`.
One cannot use that raw correction globally and assert it is the identity near the boundary. It must be cut off
outside each child hosting block, after choosing a REAL lift. Interpolating principal `arg` without controlling its
branch is insufficient. Also, the supported equality is required on `stageT` (the closed input frame), not on the
whole source of the partial charts. Their SOURCES nevertheless agree, since only global trailing homeomorphisms
are replaced.

## 2. Exact support convention

The frozen definitions are

```
childCore k   = closedBall (childA k) (2 * childC)
nodeSupport n = ⋃ k : Fin n, ball (childA k) ((9/4) * childC).
```

These are hosting CROSS-SECTION disks, not Whitehead tubes. From the explicit constants (algebra recorded here
for review, not a Lean proof in this packet),

```
childA k = (2*k/(n+1) : ℝ) in ℂ,       childC = 7/(16*(n+1)) > 0,
inner radius = 7/(8*(n+1)),           outer radius = 63/(64*(n+1)).
```

Adjacent centres are `2/(n+1)` apart, so the outer disks have disjoint closures. The largest outer norm bound for
`k < n` is `2 − 193/(64*(n+1)) < 2`. The empty-port case `n = 0` has empty support. `IdealStep.idealStep_sub_le`
bounds the actual ideal child cross-section by `childC * 17/64`, well inside `childCore`; `stepChart` has the same
second coordinate. These margins give room for a cutoff equal to one on `childCore` and zero off its outer disk.

`IsOneStepAdapter` asks for ONE continuous real function `ℓ` and ONE ambient homeomorphism `Ψ` for ALL children of a
node, with its exact additive formula, the phase prescription on each core, zero lift off `nodeSupport`, an explicit
existential radial collar `0 < ρ < 2`, preservation of `stageT`, and

```
∀ k, ∀ x ∈ stageT, stepChart sign k x = Ψ (idealStep sign k x).
```

It makes no claim that the cutoff correction equals the raw correction off the cores. Its inverse preserves the
same cross-section and is the shear with `−ℓ`.

**“Identity outside the first stage” must specify a set.** Our finite maps and quotient comparison fix the complement
of the root's first-generation HOSTING region `rootSupport T`, and therefore fix a parent-boundary collar and the
entire complement of the root coattaching torus. They are not asserted to fix the complement of the union of depth-1
child tubes. A finite homeomorphism fixing the complement of the standard depth-1 union preserves that union;
carrying it onto a different ideal union would then require equality of the unions. That equality is not provided
by these definitions. The support of SUCCESSIVE increments is instead precisely the target depth-D tube union,
as required by `SupportedFamily.support`. Neither that increment condition nor stabilization implies that the
initial first-generation change is the identity outside the child tubes. If “first stage” means the depth-0 root
frame, the weaker identity-off-first-stage formulation is valid.

## 3. What the existing standard and actual tubes are

There are three ambient spaces; the target keeps their distinctions explicit.

* `Parameters = Real.Angle × closedBall (0 : ℂ) 2`; `toPair` embeds it in `A` and has image `stageT`.
  Standard parameter tubes are `range (stdPath T d w)`. `stepChart_toPair` and `openStage_props` identify these with
  the iterated `stepChart` tubes. The original actual parameter tubes are `range (actPath T d w)`.
* In the root `BoundarySphere (rootN T)`, `standardPoint T d w a = rootCoface T (stdPath T d w a)`.
  These LITERAL ranges, not a newly chosen model called standard, are the target tubes of
  `rootDecomposition_holds`. The source tubes of that theorem are `range (actualPoint T d w)`, where
  `actualPoint` is the original `nodeEmbedding` applied to the coface parameters.
* `Ambient` of the ideal α construction is four-dimensional and includes the real height coordinate. Neither
  `Parameters` nor the root boundary sphere is that space.

`rootDecomposition_holds` already compares the original actual root end quotient to the standard root end quotient.
Our new `rootStandardTube` is definitionally `range (standardPoint T d w)`. Our `rootIdealTube` is the image under the
SAME `rootCoface T` of the ideal tube read back in `Parameters`.

## 4. Which path design a LevelTree supplies

`vertexPath T 0 w = []`. At a successor, append (on the RIGHT) the step

```
⟨T.kinkCount d v, k, T.sign d v k⟩,
where (v,k) = T.children d w.
```

This orders steps outermost first, matching `pathMap = foldr (stepMap ∘ ·) id`, `stdPath`, and `relIdeal`.
The target `treePathDesignTarget` requires length `d`, injectivity on `Vertex T d`, equality of `pathMap` with
`relIdeal T 0 d`, and `IsPathDesign` for the exact definition

```
treeDesign T e = range (vertexPath T (e.length + 1)).
```

The `+1` is deliberate: the α disk/core consumers exclude the empty path. Starting at depth `|e|` would put `[]`
over the empty word and fail that hypothesis. Omitting depth 0 changes no end intersection: it is the full frame.
The tree is used identically over all Cantor cells of the same length; its valences/signs may vary by vertex and
depth. This is a special case of the general branch-dependent `IsPathDesign`, not a parametrization of every such
design. In a regular tree with valence `n₀` and constant sign `s₀`, this is `uniformDesign n₀ s₀ 1`; the already
proved uniform instance is a consistency check, not a replacement for the general tree bridge. Zero valences and
extinct levels are allowed; the targets introduce no nonemptiness assumption.

The ideal parameter tube is defined without a new parametrization or a membership proof:

```
idealTube T d w = toPair ⁻¹' (pathMap (vertexPath T d w) '' stageT).
```

The new bridge and the standard `toPair` identification will establish that it is exactly the intended closed
ideal tube. This is a proposition to prove after review, not an assumed compactness/embedding certificate.

## 5. Frozen I2 statements and orientation

All names below are in `Poincare4D.IdealAdapter`. All are definitions of propositions, not theorems asserting them.

1. `oneStepAdapterTarget` (`IdealOneStepAdapterTarget.lean`): for every `n` and `sign`, a supported simultaneous shear exists
   with `IsOneStepAdapter`. No lifting/cutoff/existence assumption is added.
2. `treePathDesignTarget` (`IdealTreeAdapterTarget.lean`): the precise tree-to-path bridge above.
   `treeTubeAdapterTarget`: for every `T : LevelTree`, there EXIST parameter and root `SupportedFamily` records,
   with `IsParameterAdapter T F` and `IsRootAdapter T R`, and the exact coface formula
   `R.G d (rootCoface T a) = rootCoface T (F.G d a)`.
3. `decompositionAdapterTarget` (`IdealDecompositionAdapterTarget.lean`): for every tree a root adapter exists and its
   standard/ideal end quotients are homeomorphic, with exterior agreement, partner existence in both directions,
   the same-index path law on end classes, and quotient identity off `rootSupport T`.

The formal direction is **STANDARD → IDEAL**, so `F.A` is the standard union and `F.S` the ideal union. The sketch's
`Ξ_D : ideal → standard` is `(F.G D).symm`. This is a direction choice, not a change of mathematical content.
`IsParameterAdapter.tubes` and `IsRootAdapter.tubes` have the EXACT `IsTubeData F (parent T) tA tS` type consumed by S3.
They require all indexed depth-`d` tube image equalities for `d ≤ D`, not only the deepest union. Both families start
with the identity; the parameter family also has the deepest pointwise parametrization formula. The
`SupportedFamily` fields, including closedness, nesting, image and supported increments, are part of the existential
conclusion, not successful-input hypotheses. No canonical family or global residual-set map is chosen in phase 1.

The corollary uses canonical relations `endRel (rootStdEnds T) (rootStandardTube T)` and
`endRel (rootIdealEnds T) (rootIdealTube T)`. It retains all four clauses of `decompositionHomeomorphTarget` and adds
the explicit relative clause. Rewriting `F.endsA`/`F.endsS` using the stage equations connects S3 to these relations.

## 6. Consumers and excluded conclusions

Immediate consumers: the proven generic `ActualDesignDecomposition.decompositionHomeomorph_holds` (S3), then
composition with `rootDecomposition_holds` to compare the ORIGINAL actual root end quotient with the ideal one.
Existing root boundary markings/exterior identifications remain those of the original theorem. Finite maps can
also transport statements that explicitly respect these parametrizations, within the stated finite range.

The α side's `idealStepOne_holds`, `idealStepTwo_holds`, and the in-progress Step 3 use GENERAL path designs in the
four-dimensional model. This packet supplies the tree special case and the 3D/root end-quotient bridge; it does not
silently identify that quotient with `Wh`, a heightwise piece quotient, or the complete `D(α)` quotient. A later
assembly must provide the height/product or branch-dependent adapter, cofinal indexing/endpoint checks, and the
compatibility with the disks and holes it actually consumes. No such statement is proved or smuggled into S3 here.
The review should confirm that this scope is the intended I2 leaf before proof begins.

In particular, I2 does not give a homeomorphism of the uncollapsed ambient spaces across the end sets, convergence
of `Ξ_D` there, diameter decay/nullity, transfer of shrinkability from a quotient homeomorphism alone, a finished
Step 3/Theorem 8.1, a β-side theorem, Freedman §5 geometric control, reembedding, Casson standardness, DET, a proper
product, or the original Poincaré theorem. The arbitrary branch-dependent path-design adapter is not asserted.

## 7. Evidence and review boundary

The three target modules are officially elaborated under the prepared Lean 4.35.0 environment. Build receipts bind
source snapshots and objects; `TARGET_FREEZE.sha256` freezes the target source bytes. Elaborated proposition
statements are not mathematical proofs. `PROOF_DAG.md` names the proposed dependencies and the genuinely new work.
`HANDOFF.md` records the exact build results, failures retained, hashes and first three review points.

STOP after this packet. An independent reviewer must check these frozen statements before any proof of them.
