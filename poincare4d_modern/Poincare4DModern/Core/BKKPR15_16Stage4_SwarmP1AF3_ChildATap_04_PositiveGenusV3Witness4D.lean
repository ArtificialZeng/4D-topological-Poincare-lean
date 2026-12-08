import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildATap_04B_SelectedWideSpecV3Builder4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_OutCor_04C_DirectWideAndLongitudeReady4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PositiveChildB4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_68_WideRawDualSphere4D
import Poincare4DModern.Core.GPTLead29MixedHitPuncture4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_04_BBLinkingObstruction4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_27_CaseAGenericFromBCores4D

/-!
# Frontier #3 `Sub2.5` `ChildA` Taper — Module 04: Positive-Genus Same-`Body` Joint Witness (`ChildATapBumpedPathSpecV3`)
(`BKKPR15_16Stage4_SwarmP1AF3_ChildATap_04_PositiveGenusV3Witness4D`)

Discharges the **GPT Review Priority #1** and **`CLAUDE_LEAD_MSG_29`/`30` Separate Provenance** mandate
for our Obstruction-20/21-free zero-vertical-slab `ChildATapBumpedPathSpecV3` (`ChildATap_03B`):

Constructs **ONE SAME** concrete positive-genus selected wide Case-A body `D : CdxUltra25SelectedWideBodyData Sel`
(`0 < (D.B.branch x).g`) carrying SIMULTANEOUSLY (`ChildATapPositiveSameBodyJointBundle D x j`):
1. `spec : ChildATapBumpedPathSpecV3 D.Body` (ZERO vertical `τ`-slab in spec, ZERO Obstruction 20/21, ZERO `R2BChildAEntryBundle`),
2. `childA : Extra05ESub25ChildAData D.Body` (literal `k = 0` `ChildA` caps produced directly by `ChildATap_03B`),
3. `coreEntry : ∀ x' j', CdxUltra25WideCoreEntryCap D.B x' ((D.B.branch x').bA j')`,
4. `outCor : Sub25SealOutCorBodyCert D.Body`,
5. `rawSphere : S31SLocRawSphere ... (⋃ w, (D.B.branch w).bodyEnv) t.1` (`Cdx25B_68`),
6. All-body-clear smooth regular framed 4D `ChildB` meridian exit annulus at `(x, D.f x j)` (`OutCor_04C`),
7. Uniform positive-width `CdxAstra25_PositiveChildB4D` excursion clearance at `(x, D.f x j)`.

## Strict Separate Provenance Accounting (Zero Overclaiming!)
- **Tier 1 (`childATap_positiveGenus_sameBody_of_punc`)**: Given `(G, Sel, p : S2BPuncIdx Sel, hCaseA)` and
  `V0Stage1ClearV3_ClosedLoc` (plus standard `hε`, `hεA`).
- **Tier 2 (`childATap_positiveGenus_sameBody_of_mixedHit`)**: Zero `p` supplied; given `(G, Sel, hCaseA)` and a
  physical mixed crossing `hit : (G.C x).disc.core u = (G.C y).disc.core v` (`x` B-branch, `y` A-branch),
  forces `p = ⟨x, u, hu⟩` via `gpt29_forced_mixed_puncture`.
- **Tier 3 (`childATap_positiveGenus_sameBody_of_crossingSlab_and_initBCores`)**: Zero `p`, zero `G`, zero `Sel`,
  zero `hCaseA` supplied! Given ONLY `CaseASepBBCrossingSlabCert (s2bInitCap sep) x y` (`x` B-branch, `y` A-branch)
  and embedded initial B cores (`hB_core`), constructs `G` & `Sel` with `hCaseA` (`CdxUltra25_27`), forces a
  physical mixed hit (`CaseASep_04`), and builds ONE SAME positive-genus `D` carrying the full joint bundle!
- **Honest Upstream Boundary**: Zero-hypothesis existence of Stage-4 `Extra05Round1SeparatedCapsV2` remains gated
  on `Sub2.4` (and a zero-hypothesis `Euc4` two-disc Hopf witness is already compiled in `ChildALead_02B`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section PositiveGenusV3Witness

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

/-- Complete same-`Body` positive-genus joint coexistence property at an explicit puncture `(x, j)`
on a concrete selected wide Case-A body `D`: simultaneously carries `ChildATapBumpedPathSpecV3 D.Body`,
literal `Extra05ESub25ChildAData D.Body` (`k = 0`), `CdxUltra25WideCoreEntryCap`, `Sub25SealOutCorBodyCert`,
localized raw dual sphere (`Cdx25B_68`), all-body-clear regular `ChildB` meridian exit annulus (`OutCor_04C`),
and uniform positive-width `CdxAstra25_PositiveChildB4D` excursion clearance. -/
def ChildATapPositiveSameBodyJoint
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (D : CdxUltra25SelectedWideBodyData Sel)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (D.Body.branch x).genus) : Prop :=
  0 < (D.B.branch x).g ∧
  Nonempty (ChildATapBumpedPathSpecV3 D.Body) ∧
  Nonempty (Extra05ESub25ChildAData D.Body) ∧
  (∀ x' (j' : Fin (D.B.branch x').g), Nonempty (CdxUltra25WideCoreEntryCap D.B x' ((D.B.branch x').bA j'))) ∧
  Nonempty (Sub25SealOutCorBodyCert D.Body) ∧
  Nonempty (S31SLocRawSphere (η_sixth := s31sSixthCapRadius η_fill) Qv hLift S1 sep
    (⋃ w, (D.B.branch w).bodyEnv)
    (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv (D.f x j))).1).1) ∧
  (let p : S2BPuncIdx Sel := ⟨x, (D.B.branch x).puncEquiv (D.f x j)⟩
   let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
   let F := cdxUltra25_widePlanTEnd D.W.old p (D.GN.glued p).sgnV1
   let U := cdxUltra25_meridianExitAnnulusDom
   ∃ d : ℝ, 0 < d ∧ d ≤ 1 / 16 ∧
     let L := F ∘ cdxUltra25_meridianExitAnnulusModel d
     IsOpen U ∧ cdx25B_annulus ⊆ U ∧
     ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ L U ∧
     (∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (L z) ∘ L) z)) ∧
     Set.InjOn L U ∧
     (∀ q : attachingRegion,
       L (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = ((D.B.branch x).bB (D.f x j)).map q) ∧
     (∀ q : attachingRegion, L (handleToEuc4 q.1) = F (cdxUltra25_wideExitRawFramed d (1, q))) ∧
     Disjoint (L '' cdx25B_openAnnulus) (⋃ y, (D.B.branch y).bodyEnv) ∧
     Disjoint (L '' cdx25B_openAnnulus) (F '' swarmFullThickTorus4D) ∧
     Disjoint (L '' cdx25B_annulus)
       (v6StepDKbB Qv ∪ (⋃ l, (S1.T l).stage.toThickened.thickening) ∪
         cdxUltra25_fixedShellObs sep t.1 t.2.1) ∧
     HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (L '' cdx25B_annulus) ∧
     HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill) (L '' cdx25B_annulus)) ∧
  (let p : S2BPuncIdx Sel := ⟨x, (D.B.branch x).puncEquiv (D.f x j)⟩
   let F := cdxUltra25_widePlanTEnd D.W.old p (D.GN.glued p).sgnV1
   ∃ (d δ : ℝ), 0 < d ∧ d ≤ 1 / 16 ∧ 0 < δ ∧
     let L := F ∘ cdxUltra25_meridianExitAnnulusModel d
     (∀ q : attachingRegion, L (handleToEuc4 q.1) = F (cdxUltra25_wideExitRawFramed d (1, q))) ∧
     (∀ q : attachingRegion,
       L (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = ((D.B.branch x).bB (D.f x j)).map q) ∧
     Disjoint (L '' cdx25B_openAnnulus) (cdxUltra25_directChildCarrierObs D.B x) ∧
     HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (L '' cdx25B_annulus) ∧
     Metric.thickening δ ((F '' swarmFullThickTorus4D) ∪ (L '' cdx25B_annulus)) ⊆
       F '' swarmParTorusOpenDom ∧
     ∀ f : C(ClosedD2, M), (∀ u : ClosedD2, ∀ hu : ‖u.1‖ = 1,
       ∃ w : ClosedD2, f u = ((D.B.branch x).bB (D.f x j)).map
         ⟨(u, w), mem_sphere_zero_iff_norm.mpr hu⟩) →
       ∃ u : ClosedD2, ‖u.1‖ < 1 ∧ f u ∉ F '' swarmParTorusOpenDom)

/-- Assemble `ChildATapPositiveSameBodyJoint` on any `D` already carrying `ChildATapBumpedPathSpecV3 D.Body`. -/
theorem childATap_build_positiveSameBodyJoint
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (D : CdxUltra25SelectedWideBodyData Sel)
    (Spec : ChildATapBumpedPathSpecV3 D.Body)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (D.Body.branch x).genus) :
    ChildATapPositiveSameBodyJoint D x j := by
  obtain ⟨chA⟩ := childATap_bumpedPathSpecV3_sub25_childA_uncond Qv hLift hFull outCaps probe hε hεA S1
    hClear.1 sep G D.Body Spec
  exact ⟨Fin.pos (D.f x j), ⟨Spec⟩, ⟨chA⟩,
    fun x' j' => ⟨cdx25p1_selected_childA_coreEntry D chA x' j'⟩,
    cdx25p1_selectedWide_OutCor_cert D,
    cdx25B_wide_raw_dual_sphere_at_puncture D.B hFull probe hClear x (D.f x j),
    outCor_actual_wide_meridianExitAnnulus_clear_allBody D.B x (D.f x j),
    cdxAstra25_positive_childB_exit_clearance D.B x (D.f x j)⟩

/-- **Tier 1 (Given `p : S2BPuncIdx Sel`)**:
Under `V0Stage1ClearV3_ClosedLoc` and `hCaseA`, produces ONE SAME concrete selected wide Case-A body `D`
realizing `p` at positive genus `0 < (D.B.branch p.1).g` and carrying the full `ChildATapBumpedPathSpecV3`
+ literal `ChildA` (`k = 0`) + `ChildB` meridian room + raw dual sphere joint bundle! -/
theorem childATap_positiveGenus_sameBody_of_punc
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (hCaseA : ∀ q : S2BPuncIdx Sel, (Sel.partner q.1 q.2).1.2.1.isRight = false)
    (p : S2BPuncIdx Sel) :
    ∃ (D : CdxUltra25SelectedWideBodyData Sel) (j : Fin (D.Body.branch p.1).genus),
      cdx25p1_selectedPunc D p.1 j = p ∧
      ChildATapPositiveSameBodyJoint D p.1 j := by
  have hGuard : cdxUltra25_selectedLimitClear Sel := cdxUltra25_selectedLimitClear_of_closedLoc hClear.2
  obtain ⟨D, ⟨Spec⟩⟩ := childATap_exists_selectedWideBody_and_bumpedPathSpecV3 Qv hLift hFull outCaps probe S1
    hClear.1 sep G Sel hGuard hCaseA
  obtain ⟨j, hj⟩ := cdx25p1_selectedWide_realizes_puncture D p
  exact ⟨D, j, hj, childATap_build_positiveSameBodyJoint hFull probe hε hεA hClear.1 D Spec p.1 j⟩

/-- **Tier 2 (Zero `p` Supplied — Physical Mixed Crossing Input)**:
Given a physical mixed crossing `hit : (G.C x).disc.core u = (G.C y).disc.core v` (`x` B-branch, `y` A-branch),
forces the positive-genus puncture `u ∈ Sel.P x` via `gpt29_forced_mixed_puncture` and produces ONE SAME
selected wide body `D` carrying the full `ChildATapBumpedPathSpecV3` + literal `ChildA` (`k = 0`) + `ChildB`
meridian room + raw dual sphere joint bundle! -/
theorem childATap_positiveGenus_sameBody_of_mixedHit
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (hCaseA : ∀ q : S2BPuncIdx Sel, (Sel.partner q.1 q.2).1.2.1.isRight = false)
    {x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (hx : x.2.1.isRight = true) (hy : y.2.1.isRight = false)
    {u v : ClosedD2} (hit : (G.C x).disc.core u = (G.C y).disc.core v) :
    ∃ (hu : u ∈ Sel.P x) (D : CdxUltra25SelectedWideBodyData Sel) (j : Fin (D.Body.branch x).genus),
      Sel.partner x ⟨u, hu⟩ = (y, v) ∧
      cdx25p1_selectedPunc D x j = ⟨x, u, hu⟩ ∧
      ChildATapPositiveSameBodyJoint D x j := by
  obtain ⟨hu, hpart, _⟩ := gpt29_forced_mixed_puncture hCaseA hx hy hit
  obtain ⟨D, j, hj, hBundle⟩ :=
    childATap_positiveGenus_sameBody_of_punc hFull probe hε hεA hClear hCaseA ⟨x, u, hu⟩
  exact ⟨hu, D, j, hpart, hj, hBundle⟩

/-- **Tier 3 (Zero `p`, Zero `G`, Zero `Sel`, Zero `hCaseA` Supplied — Pure Geometric Crossing-Slab + Embedded Initial B Cores)**:
Constructs `G` and `Sel` with `hCaseA` from embedded initial B cores (`cdxUltra25_exists_generic_caseA_of_initial_B_cores`),
forces a physical mixed crossing from `CaseASepBBCrossingSlabCert (s2bInitCap sep) x y` (`caseASep_generic_pair_hits_of_crossingSlab`),
and produces ONE SAME positive-genus selected wide body `D` carrying `ChildATapBumpedPathSpecV3 D.Body`, literal
`Extra05ESub25ChildAData D.Body` (`k = 0`), `Sub25SealOutCorBodyCert D.Body`, raw dual sphere (`Cdx25B_68`), and
all-body-clear + uniform-clearance `ChildB` meridian room! -/
theorem childATap_positiveGenus_sameBody_of_crossingSlab_and_initBCores
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hB_core : ∀ (a b : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u v : ClosedD2),
      a.2.1.isRight = true → b.2.1.isRight = true →
      (extra05E_sub25_initCap sep a).disc.core u =
        (extra05E_sub25_initCap sep b).disc.core v → (a, u) = (b, v))
    {x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (hx : x.2.1.isRight = true) (hy : y.2.1.isRight = false)
    (hSlabCert : CaseASepBBCrossingSlabCert (extra05E_sub25_initCap sep) x y) :
    ∃ (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
          (extra05E_sub25_initCap sep) P.orient (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
      (Sel : Extra05EPunctureSelection G)
      (D : CdxUltra25SelectedWideBodyData Sel)
      (j : Fin (D.Body.branch x).genus),
      ChildATapPositiveSameBodyJoint D x j := by
  obtain ⟨G, Sel, hCaseA'⟩ := cdxUltra25_exists_generic_caseA_of_initial_B_cores hFull hB_core
  have hCaseA : ∀ q : S2BPuncIdx Sel, (Sel.partner q.1 q.2).1.2.1.isRight = false :=
    fun q => hCaseA' q.1 q.2
  obtain ⟨u, v, hit⟩ := caseASep_generic_pair_hits_of_crossingSlab G hSlabCert
  obtain ⟨_, D, j, _, _, hBundle⟩ :=
    childATap_positiveGenus_sameBody_of_mixedHit hFull probe hε hεA hClear hCaseA hx hy hit
  exact ⟨G, Sel, D, j, hBundle⟩

end PositiveGenusV3Witness

#print axioms Poincare4DModern.Core.childATap_build_positiveSameBodyJoint
#print axioms Poincare4DModern.Core.childATap_positiveGenus_sameBody_of_punc
#print axioms Poincare4DModern.Core.childATap_positiveGenus_sameBody_of_mixedHit
#print axioms Poincare4DModern.Core.childATap_positiveGenus_sameBody_of_crossingSlab_and_initBCores

end Poincare4DModern.Core
