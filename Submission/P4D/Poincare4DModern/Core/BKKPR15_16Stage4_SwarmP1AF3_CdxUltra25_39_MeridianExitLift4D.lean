import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_39_MeridianExitAnnulus4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_27_WideBodyInterface4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
Lift the model annular exit to the actual wide Case-A glued shell,
preserving both control bounds, exact framed endpoints, and fixed
obstacle clearance. The subsequent turn and joining to the separate
base annulus are not assumed here.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Lift
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M}

/-- Actual regular full framed local exit in a wide normal chart.
Unlike a core path, this annulus retains its two independent framing
coordinates and has bijective ambient derivative on an open domain. -/
theorem cdxUltra25_meridianExitAnnulus_lift
    {b : FramedDiskBoundary M K}
    (F : Euc4 → M)
    (hFcd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F swarmParTorusOpenDom)
    (hFbij : ∀ z ∈ swarmParTorusOpenDom,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hFinj : Set.InjOn F swarmParTorusOpenDom)
    (hSeam : ∀ q : attachingRegion, F (torusBasisBMap q) = b.map q)
    (Z : Set M) (hClear : Disjoint (F '' swarmParTorusOpenDom) Z)
    (η₁ η₂ : ControlRadius)
    (hSmall₁ : HasControlDiameter r η₁ (F '' swarmParTorusOpenDom))
    (hSmall₂ : HasControlDiameter r η₂ (F '' swarmParTorusOpenDom))
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/16) :
    let U := cdxUltra25_meridianExitAnnulusDom
    let L := F ∘ cdxUltra25_meridianExitAnnulusModel d
    IsOpen U ∧ cdx25B_annulus ⊆ U ∧
    ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ L U ∧
    (∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (L z) ∘ L) z)) ∧
    Set.InjOn L U ∧
    (∀ q : attachingRegion,
      L (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) = b.map q) ∧
    (∀ q : attachingRegion, L (handleToEuc4 q.1) =
      F (cdxUltra25_wideExitRawFramed d (1,q))) ∧
    Disjoint (L '' cdx25B_openAnnulus) (F '' swarmFullThickTorus4D) ∧
    Disjoint (L '' cdx25B_annulus) Z ∧
    HasControlDiameter r η₁ (L '' cdx25B_annulus) ∧
    HasControlDiameter r η₂ (L '' cdx25B_annulus) := by
  intro U L
  let J := cdxUltra25_meridianExitAnnulusModel d
  obtain ⟨hcd,hbij,hinj,hDom,_⟩ := cdxUltra25_meridianExitAnnulus_regular hd hd'
  have hU := cdxUltra25_meridianExitAnnulusDom_open
  have hsub := cdxUltra25_annulus_sub_exitDom
  have hLsub : L '' cdx25B_annulus ⊆ F '' swarmParTorusOpenDom := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨J z,hDom (hsub hz),rfl⟩
  refine ⟨hU,hsub,hFcd.comp hcd.contMDiffOn hDom,?_,?_,?_,?_,?_,
    hClear.mono_left hLsub,hSmall₁.mono hLsub,hSmall₂.mono hLsub⟩
  · intro z hz
    let c := chartAt Euc4 (F (J z))
    have hDc : DifferentiableAt ℝ (c ∘ F) (J z) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          (hFcd.contMDiffAt (isOpen_swarmParTorusOpenDom.mem_nhds (hDom hz))))).differentiableAt (by simp)
    have hDJ := (hcd.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((c ∘ F) ∘ J) z)
    rw [fderiv_comp _ hDc hDJ]
    exact (hFbij _ (hDom hz)).comp (hbij _ hz)
  · intro z hz w hw heq
    exact hinj hz hw (hFinj (hDom hz) (hDom hw) heq)
  · intro q
    change F (J _) = b.map q
    unfold J
    rw [cdxUltra25_meridianExitAnnulus_outer,hSeam]
  · intro q
    exact congrArg F (cdxUltra25_meridianExitAnnulus_inner hd.le hd' q)
  · rw [Set.disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,heq⟩
    have hzu : z ∈ U := hsub ⟨hz.1,hz.2.1.le,hz.2.2⟩
    have hEq : J z = w := hFinj (hDom hzu) (s2b_fullThick_sub_openDom hw) heq.symm
    have hw' : J z ∈ swarmFullThickTorus4D := by rw [hEq]; exact hw
    exact Set.disjoint_left.mp (cdxUltra25_meridianExitAnnulus_open_disj_shell hd hd')
      ⟨z,hz,rfl⟩ hw'

end Lift

section Actual
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep η_tor η_branch η_arm η_body : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlanGen η_branch Sel V ρ_B}

/-- Concrete local ChildB annulus on the actual glued wide shell with
the exact body B attaching map. Positive-time clearance against
the shell's raw closed thickening and the globally fixed obstacles
is certified; the extra neck/base and foreign-body clearances for the
subsequent route are not part of this local endpoint. -/
theorem cdxUltra25_actual_wide_meridianExitAnnulus
    (GN : CdxUltra25WideGluedNeckAndOuterDataGen η_arm W)
    (Body : CdxUltra25WideBodyDataGen η_body GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).g)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/16) :
    let p : S2BPuncIdx Sel := ⟨x,(Body.branch x).puncEquiv j⟩
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let F := cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1
    let L := F ∘ cdxUltra25_meridianExitAnnulusModel d
    let U := cdxUltra25_meridianExitAnnulusDom
    IsOpen U ∧ cdx25B_annulus ⊆ U ∧
    ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ L U ∧
    (∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (L z) ∘ L) z)) ∧
    Set.InjOn L U ∧
    (∀ q : attachingRegion,
      L (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) = ((Body.branch x).bB j).map q) ∧
    (∀ q : attachingRegion, L (handleToEuc4 q.1) =
      F (cdxUltra25_wideExitRawFramed d (1,q))) ∧
    Disjoint (L '' cdx25B_openAnnulus) (F '' swarmFullThickTorus4D) ∧
    Disjoint (L '' cdx25B_annulus)
      (v6StepDKbB Qv ∪ (⋃ l, (S1.T l).stage.toThickened.thickening) ∪
        cdxUltra25_fixedShellObs sep t.1 t.2.1) ∧
    HasControlDiameter r η (L '' cdx25B_annulus) ∧
    HasControlDiameter r η_branch (L '' cdx25B_annulus) := by
  intro p t F L U
  obtain ⟨hFcd,hFbij,hFinj,hClear,hSmall₁,hSmall₂⟩ := W.regular p (GN.glued p).sgnV1
  have hSeam (q : attachingRegion) : F (torusBasisBMap q) = ((Body.branch x).bB j).map q := by
    rw [(Body.branch x).hbB_eq j q]
    exact ((GN.glued p).hbasisB_eq (Body.branch x).hρx0
      (((Body.branch x).hρx_le j).trans (GN.hρcap_le_max p)) q).symm
  exact cdxUltra25_meridianExitAnnulus_lift F hFcd hFbij hFinj hSeam _ hClear η η_branch hSmall₁ hSmall₂ hd hd'

end Actual

#print axioms cdxUltra25_meridianExitAnnulus_lift
#print axioms cdxUltra25_actual_wide_meridianExitAnnulus

end Poincare4DModern.Core
