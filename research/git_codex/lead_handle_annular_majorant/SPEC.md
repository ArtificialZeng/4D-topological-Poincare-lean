**LEAD-CX-OB-ANNULAR — application-specific annular majorants, revision 2, 2026-11-11**

**Scope and review boundary.** This packet defines two proposed replacement targets and compiles their statements. Neither target is proved in this run. It follows the lead's decision to avoid formalizing general manifold MSP now. The previous frozen `IdealHandleTargets` and the previous majorant-restriction scope remain read-only. The original theorem remains INCOMPLETE. The task-local `TASK.md` contains a generic proof-task template and an `x` placeholder; the current direct human instruction governs this statement-only run and its stop for independent review.

**Exact old use.** Let H denote `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_handle_model`, W its sibling `lead_ideal_whole_model`, and WP its sibling `lead_ideal_whole_model_proofs`. The frozen arrow at H/`source/IdealHandleTargets.lean:111–115` has eleven premises. The eighth is `majorantOpenRestrictionTarget`. H/`SPEC.md:120` describes choosing an Ambient quotient from c2, restricting it, then transporting its restriction through the explicit chart. H/`PROOF_DAG.md:25–36,68` gives the same intended use. There is no existing proof of that whole reduction to edit; this is a replacement of its statement and proposed proof step.

| Slot in the old generic restriction call | Exact specialization |
|---|---|
| Source X | `Ambient = Real.Angle × ℝ × ℂ` |
| Target Y | A metric realization Z of the **same** `AmbientMinusRel P θ` quotient |
| Map | `qa : Ambient → Z` with `IsAmbientMinusQuotient P θ qa` |
| Design data | `AdmissibleDesign P θ`; unpack its existing path, tolerance, disk and separator witnesses |
| Open set U | `annularDomain = {X | 0 < X.2.1 ∧ X.2.1 < 1 ∧ ‖X.2.2‖ < 4}` |
| Closed relative set A in Ambient | `coreUᶜ`, where `coreU = {X | -1 < t ∧ t < 2 ∧ ‖w‖ < 3}` |
| Needed fixed set in the restriction | `Subtype.val ⁻¹' coreUᶜ : Set Annular` |
| Needed result | `MajorantNearHomeomorphismRel (imageRestriction qa annularDomain) (Subtype.val ⁻¹' coreUᶜ)` |

The metric Ambient quotient is supplied by `idealAmbientLocalization_holds` with the explicit `idealStepThreeTarget` input. Its universal clause with the extra closed set ∅ gives properness and global majorant approximation relative to `coreUᶜ`. The general MSP call was to use exactly this input. `coreUᶜ` is closed, and c1 makes its fibres singleton. `annularSaturation_holds` supplies `qa ⁻¹' (qa '' annularDomain) = annularDomain` via the exact quotient relation. The chart sanity module supplies openness of the annular domain. These geometric/topological facts are still available; none is replaced by a successful-quotient assumption in the new statement.

Inside Annular, the fixed set is simply `{X | 3 ≤ ‖X.2.2‖}`: its height is already in (0,1), hence in (-1,2). Under the literal handle chart, `protectedCollar` has base norm ≥7/2, so its part in the chart image lies in this fixed set. The new target retains the exact old output, rather than weakening it to only the 7/2 collar. After annular quotient comparison and `majorantTransportTarget`, one can weaken that fixed set to the protected collar, as the original plan requires.

**Proposed replacement.** Module `source/AnnularMajorantTarget.lean`, namespace `Poincare4D.IdealHandleModel`:

```lean
def annularMajorantTarget : Prop :=
  idealStepThreeTarget →
  ∀ (P : List Bool → Set (List Step))
    (θ : List Bool → List Step → ℝ × ℝ → ℝ),
    AdmissibleDesign P θ →
    ∀ {Z : Type} [MetricSpace Z] (qa : Ambient → Z),
      IsAmbientMinusQuotient P θ qa →
      MajorantNearHomeomorphismRel
        (imageRestriction qa annularDomain)
        (Subtype.val ⁻¹' coreUᶜ)
```

Thus, for every continuous positive `η : Annular → ℝ`, the requested homeomorphism is

`h : Annular ≃ₜ ↥(qa '' annularDomain)`

with `dist (imageRestriction qa annularDomain X) (h X) < η X` for every X, and `h X = imageRestriction qa annularDomain X` whenever `(X : Ambient) ∉ coreU`. These are distances/equalities in the metric image subtype. This statement is about one fixed decomposition construction and one fixed open domain, uniformly for the existing admissible design parameters and all metric realizations of that same quotient. It does not quantify over arbitrary manifolds, arbitrary relations, arbitrary opens or arbitrary relative sets.

The all-realizations clause is deliberate: c2 can choose any metric presentation, while `handleQuotientTopologyTarget` supplies its annular diagram for every such qa. No canonical quotient metric has to be chosen in the replacement. The target does not assume an annular approximant, a successful local support system, general MSP, or the whole handle conclusion. Step 3 is explicitly retained. It does not additionally assert quotient existence/properness: those remain supplied by the unchanged c1/c2/topology premises of the reduction.

**Reduction R2.** Module `source/IdealTheorem81ReductionR2Target.lean` contains:

```lean
def idealTheorem81ReductionR2Target : Prop :=
  idealStepThreeTarget → idealAmbientRelationTarget → idealAmbientLocalizationTarget →
    annularSaturationTarget → typeIIIFlatTarget → handleQuotientTopologyTarget →
    ambientManifoldTarget → annularMajorantTarget → majorantTransportTarget →
    annularCollarGluingTarget → singleFlatCellCompletionTarget → idealTheorem81Target
```

This replaces **only premise 8** of the old reduction. The other ten premises, their order, and the literal conclusion are unchanged. In particular `ambientManifoldTarget` is retained at the lead's request even though the new direct annular argument should not need the generic manifold packaging. The repeated Step 3 occurrence (outer premise and antecedent of the new annular target) is intentional: the reduction supplies the same Step 3 proof to the annular construction. R2 itself is also an unproved proposition, not an implication theorem delivered here.

Its future proof chooses qa using c2, then applies the new annular target directly to the same P, θ, admissibility and Step 3. All later steps are the original plan: chart/quotient transport, weakening to the protected collar, annular-collar gluing, flat central-cell completion, and canonical quotient comparison. Keeping c2 is necessary for its metric realization and properness and is also required by the requested unchanged-premise policy. No proof of R2 or of its annular premise is attempted in this run.

**What is actually available to rerun.** The following are proved inputs, not proofs of the new target:

| Source | Construction/control it supplies | Limitation to preserve |
|---|---|---|
| WP/`IdealCompactAssembly.lean`, `idealCompactAssembly_holds` | Compact-core composite approximation relative to a chosen closed A missing one stage, all placed disks and all closed holes, conditional on Step 3 | Does not state a locally finite annular construction |
| WP/`IdealAmbientRelation.lean`, `idealAmbientRelation_holds` | Exact generated relation and strict spatial support in `coreU` | Does not alone localize approximation |
| WP/`MajorantLocalization.lean:10–77` | Compact supported core gluing, agreement on its frontier, and a positive minimum of a source majorant on the compact core | Requires one compact supported core and a matching core homeomorphism |
| WP/`IdealAmbientLocalization.lean`, `idealAmbientLocalization_holds` | Whole-Ambient metric quotient, properness and relative source-majorant approximation | Not a theorem about every restriction of that map |
| `lead_handle_saturation/source/AnnularSaturation.lean` | Wh height constancy, whole disks/closed holes inside the annulus, and saturation of the full generated relation | Geometric saturation is not shrinkability |
| `ideal_step_one/source/IdealStepOne.lean`, `IdealStageShrink`, `PieceQuotient` | Shrinking inside finite stage pieces, preserving components and supported in a specified earlier stage | A fixed padded stage includes heights outside (0,1); supports must be selected inside the annulus |
| `shrinking/NullShrinkingRel`, `NullStarLikeRel`, and `ideal_step_three/source/IdealAssembly.lean` | Local shrinking maps in arbitrarily small neighborhoods of a fibre; flat disk and star-like hole producers; relative finite shrinking and compact assembly | Final approximation/assembly interfaces used here are compact and use constant errors |

The available compact relative result means: **for each eligible closed set**, an approximant can be chosen agreeing with q on that set. It does not assert that one approximant agrees simultaneously on every singleton point, nor that it agrees with q on a nondegenerate frontier fibre. The future annular construction must use the local support control of the shrinking maps themselves. It cannot infer strong restriction behavior solely by unpacking the abstract proposition “q is ABH.”

**Application-specific route to be reviewed, not a proved route.**

1. **Topology on the chosen domain.** Put D=`annularDomain`, V=`qa '' D`, and r=`imageRestriction qa D`. Properness of qa, saturation of D and openness of D make V open and r a proper quotient. D is locally compact, metrizable and second countable. Existing Ambient recognition gives the corresponding target topology if needed, without making an approximation on D. The closed fixed set B=`Subtype.val ⁻¹' coreUᶜ` has only singleton fibres.

2. **An exhaustion and locally finite supports inside D.** Use a relatively compact locally finite cover of V, with nested shrinkings of its members. Properness makes preimages of their compact closures compact in D and saturated for the full relation. Subrelations from the three quotient stages preserve D as well. Every such compact preimage has positive distance, in Ambient, from Dᶜ. Its local support neighborhoods can therefore have compact closure in D and avoid B when shrinking a nondegenerate fibre. The cover is locally finite **in D/V**, not necessarily in all Ambient at t=0 or t=1. Accumulation at the deleted frontier is allowed. The stage-piece selection needed for Wh must be re-executed at depths depending on the compact band: along retained interior Cantor levels, sufficiently deep padded cells lie wholly in (0,1). The endpoint branches are not retained. Entire disks and closed holes, including their gap endpoints and amalgamated hairs, must remain together; do not cut them by an arbitrary height slice.

3. **Fine control, including the frontier.** For the arbitrary input η on D, first choose a continuous positive control no larger than

   `min (η(X)/8) (min (infDist (X : Ambient) Dᶜ / 8) 1)`.

   It is positive on D and tends to zero at every finite frontier point of D. On each compact support closure one can take a positive minimum and invoke compact local shrinking with a smaller constant budget. If target-neighborhood control is needed, use properness/compact fibres to choose a positive continuous target minorant below the fibrewise source control; a fibrewise infimum is lower semicontinuous, and metric paracompactness supplies a positive continuous minorant. Budgets must be allocated for both forward and inverse control and their composition, e.g. a summable sequence further refined on each compact band. A target-distance estimate by itself does not ensure that a source homeomorphism preserves D; preservation comes from its support lying inside D.

4. **Rerun the three constructions internally.** For Wh, select and shrink finitely many relevant deep pieces at a time inside the chosen support neighborhoods, retaining the component/support laws of the original construction. For disk and hole stages, restrict the flat/star-like charts to neighborhoods of the **whole compact fibre** in the respective open restricted quotient; use locally supported shrinking maps avoiding the fixed set. Step 3 supplies the same star-like hole charts as before and remains a hypothesis. Assemble the relative shrinking operations over the exhaustion with controlled supports. This requires a locally finite/summably controlled construction and a noncompact relative Bing-limit argument; independently chosen approximating homeomorphisms on overlapping compact bands cannot simply be pasted. Finally compose the three annular factors with the allocated fine-error budgets and keep equality on B.

5. **Endpoint and presentation.** Identify the composite fibres with r using c1 and quotient comparison. If the construction first uses a convenient metric presentation, transfer to the specified qa through the commuting quotient homeomorphism, using source-majorant transport/error selection. This produces exactly the new target's homeomorphism into `qa '' D`, not a restriction of an arbitrary Ambient approximant and not a recognition of the whole handle.

**Why this avoids general MSP, and the exact gap.** There is no call in this proposed route to a theorem saying that every ABH manifold map restricts to every saturated open set. Every local operation is to be built from this design's stage pieces, disks and star-like holes, with its support in D, followed by controlled limits. A general Edwards–Kirby deformation is not part of the proposed input list. This is a specialization of the *construction*, not an invocation of the old generic implication under different names.

However the cited endpoint theorems do **not** yet contain the variable-depth, locally finite supported annular construction or its noncompact relative approximation limit. The exact missing work is steps 2–4: subordinate the available local shrinking maps to compact saturated bands inside D, preserve whole fibres and B while handling overlaps, and prove convergence/homeomorphism and fine errors over the noncompact exhaustion. This must be proved after review; it is not supplied by the freeze or by saturation. The target deliberately does not hide this missing work in an extra “successful support system” premise.

Two tempting shortcuts fail:

- `coreK ∩ D` is not compact in D. The compact proof's single positive minimum of η on `coreK` has no direct counterpart there. A positive η on D may tend to zero at t=0 or t=1.
- A positive continuous Ambient error generally cannot minorize a given annular η. For example η(X)=t(1−t) is positive on D and tends to zero toward t=0 with angle/base fixed. Any continuous Ambient error positive at that frontier point fails to lie below η nearby. Moreover an arbitrary global approximant need not take D onto qa(D). Thus using c2 once and restricting its chosen homeomorphism is insufficient.

Nor can the deleted frontier be inserted into the compact theorem's eligible fixed set: it can carry nontrivial Wh classes at Cantor levels 0 and 1 and need not miss any fixed stage. An annulus-supported **source autohomeomorphism** may be the identity outside D; a whole-Ambient approximating homeomorphism cannot be forced equal to q on a non-singleton frontier fibre.

**Review questions (three).**

1. Does the new target's universal quantification over admissible P, θ and all metric presentations of their exact quotient, with Step 3 explicit, match the intended application without introducing general MSP or a hidden success input?
2. Is the fixed set `Subtype.val ⁻¹' coreUᶜ` the correct old output and sufficient for protected-collar transport, and does the new R2 change only the eighth premise while preserving every other premise and the conclusion?
3. Is the proposed locally finite support/variable-depth route justified by the detailed stage, disk and star-like constructors, and what precise construction lemmas are still needed for the noncompact limit? In particular, inspect saturation of intermediate pieces, whole hairy fibres near height seams, and inverse control; do not infer these from compact ABH alone.

**Stop.** Once the two statement modules, freeze hashes and structural statement audit are compiled, stop for independent review. Compilation here establishes elaboration and statement integrity only. No theorem inhabiting either new proposition is included, and no statement has been accepted by independent review in this run.
