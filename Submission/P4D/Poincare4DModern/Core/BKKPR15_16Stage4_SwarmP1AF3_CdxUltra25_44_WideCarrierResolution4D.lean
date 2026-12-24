import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_43_WideDirectCaps4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_42_WidePushedBranch4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Construct a carrier-only resolution from the actual internal wide
body and the selected child caps. No full local-fill ball contact guard. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterData W}

variable (B : CdxUltra25WideBodyData GN) (D : CdxUltra25WideDirectCaps B)

def cdxUltra25_directWidePush (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    SwarmV5.SwarmOblig2BPushedCapBranchData (extra05E_sub25_parBdry x)
      (S1.T x.1).stage.toThickened.thickening :=
  cdxUltra25_widePush (B.branch x) (D.CA x) (D.CB x)
    (fun j => D.hOpenA_body x j x) (fun j => D.hOpenB_body x j x) (D.hFinA x) (D.hFinB x)

theorem cdxUltra25_directWidePush_bodyEnv
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    (cdxUltra25_directWidePush B D x).bodyEnv = (B.branch x).bodyEnv :=
  cdxUltra25_widePush_bodyEnv (B.branch x) (D.CA x) (D.CB x)
    (fun j => D.hOpenA_body x j x) (fun j => D.hOpenB_body x j x) (D.hFinA x) (D.hFinB x)

structure CdxUltra25WideOpenFacts (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : Prop where
  stage1 : ∀ l, Disjoint (cdxUltra25_directWidePush B D x).openCapsEnv (S1.T l).stage.toThickened.thickening
  other : ∀ y, x ≠ y → Disjoint (cdxUltra25_directWidePush B D x).openCapsEnv (B.branch y).bodyEnv
  localFill : Disjoint (cdxUltra25_directWidePush B D x).openCapsEnv (s2bLocalFillGropeUnion S1)
  ownCollar : Disjoint (cdxUltra25_directWidePush B D x).openCapsEnv ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf)
  foreignCollar : ∀ l, l ≠ x.1 → Disjoint (cdxUltra25_directWidePush B D x).openCapsEnv (Set.range (Qv.Q.S.outerCollar l).collarMap)
  small : HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill)
    ((cdxUltra25_directWidePush B D x).bodyEnv ∪ (cdxUltra25_directWidePush B D x).openCapsEnv)

theorem cdxUltra25_directWidePush_clear
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    CdxUltra25WideOpenFacts B D x := by
  let E := B.branch x
  have hB := cdxUltra25_directWidePush_bodyEnv B D x
  by_cases hg : E.g = 0
  · have hO : (cdxUltra25_directWidePush B D x).openCapsEnv = E.C'.disc.framing '' handleInterior :=
      cdxUltra25_widePush_openCapsEnv_zero E (D.CA x) (D.CB x)
        (fun j => D.hOpenA_body x j x) (fun j => D.hOpenB_body x j x) (D.hFinA x) (D.hFinB x) hg
    have hRange := cdxUltra25_wide_bodyEnv_zero E hg
    have hSub : (cdxUltra25_directWidePush B D x).openCapsEnv ⊆ E.bodyEnv := by
      rw [hO,hRange]
      exact Set.image_subset_range _ _
    refine ⟨?_,fun y hxy => (B.hBody_pw hxy).mono_left hSub,
      E.hBody_clear_localFill.mono_left hSub,E.hBody_clear_ownCollar.mono_left hSub,
      fun l h => (E.hBody_clear_foreignCollar l h).mono_left hSub,?_⟩
    · intro l
      by_cases hl : l = x.1
      · rw [hl,hO]
        exact cdxUltra25_wide_zero_openCaps_disj_lower E hg
      · exact (E.hBody_clear_foreign_stage1 l hl).mono_left hSub
    · have hsmall := hasControlDiameter_mono_radius
        (fun t => (extra05E_body_le_topCapRadius η_fill t).trans
          ((extra05_topCap_le_branchSub η_fill t).trans
            (SwarmV5.swarmTwoRoundBranchSubRadius_le (SwarmV5.swarmGuidePieceRadius η_fill) t)))
        E.hBody_small
      apply hsmall.mono
      rw [hB]
      exact union_subset subset_rfl hSub
  · have hO : (cdxUltra25_directWidePush B D x).openCapsEnv =
        (⋃ j : Fin E.g, (D.CA x j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
        (⋃ j : Fin E.g, (D.CB x j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) :=
      cdxUltra25_widePush_openCapsEnv_pos E (D.CA x) (D.CB x)
        (fun j => D.hOpenA_body x j x) (fun j => D.hOpenB_body x j x) (D.hFinA x) (D.hFinB x) hg
    have hClear (Z : Set M)
        (hA : ∀ j : Fin E.g, Disjoint ((D.CA x j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) Z)
        (hB' : ∀ j : Fin E.g, Disjoint ((D.CB x j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) Z) :
        Disjoint (cdxUltra25_directWidePush B D x).openCapsEnv Z := by
      rw [hO]
      exact Disjoint.union_left (disjoint_iUnion_left.mpr hA) (disjoint_iUnion_left.mpr hB')
    refine ⟨fun l => hClear _ (fun j => D.hOpenA_stage1 x j l) (fun j => D.hOpenB_stage1 x j l),
      fun y _ => hClear _ (fun j => D.hOpenA_body x j y) (fun j => D.hOpenB_body x j y),
      hClear _ (D.hOpenA_loc x) (D.hOpenB_loc x),
      hClear _ (D.hOpenA_ownCol x) (D.hOpenB_ownCol x),
      fun l hl => hClear _ (fun j => D.hOpenA_forCol x j l hl) (fun j => D.hOpenB_forCol x j l hl),?_⟩
    let C : Fin E.g ⊕ Fin E.g → Set M :=
      Sum.elim (fun j => Set.range (D.CA x j).disc.framing) (fun j => Set.range (D.CB x j).disc.framing)
    have hC : ∀ j, HasControlDiameter r (extra05_r1CapRadius η_fill) (C j) := by
      rintro (j|j)
      · exact (D.hGoodA x j).1
      · exact (D.hGoodB x j).1
    have hBC : ∀ j, (E.bodyEnv ∩ C j).Nonempty := by
      rintro (j|j)
      · exact ⟨(E.bA j).map extra05E_baseAttPt,
          (cdxUltra25_wideBody_basis_sub E j).1 ⟨_,rfl⟩,
          ⟨extra05E_baseAttPt.1,(D.CA x j).disc.agrees_boundary _⟩⟩
      · exact ⟨(E.bB j).map extra05E_baseAttPt,
          (cdxUltra25_wideBody_basis_sub E j).2 ⟨_,rfl⟩,
          ⟨extra05E_baseAttPt.1,(D.CB x j).disc.agrees_boundary _⟩⟩
    have hSmall := (extra05E_sub25_fullBranch_small η_fill E.hBody_small hC hBC).2
    apply hSmall.mono
    rw [hB,hO]
    refine union_subset subset_union_left (union_subset ?_ ?_)
    · exact (Set.iUnion_subset fun j => (Set.image_subset_range _ _).trans
        (Set.subset_iUnion C (.inl j))).trans subset_union_right
    · exact (Set.iUnion_subset fun j => (Set.image_subset_range _ _).trans
        (Set.subset_iUnion C (.inr j))).trans subset_union_right

set_option maxHeartbeats 5000000 in
def cdxUltra25_directWideCarrierResolution :
    CdxUltra25CarrierBranchResolution S1 (SwarmV5.swarmGuidePieceRadius η_fill) := by
  classical
  let Rb := cdxUltra25_directWidePush B D
  have hB x := cdxUltra25_directWidePush_bodyEnv B D x
  have hO x := cdxUltra25_directWidePush_clear B D x
  refine {
    hG_eq := sep.hG_eq
    branchA := fun k j h => Rb ⟨k,⟨.inl j,h⟩⟩
    branchB := fun k j h => Rb ⟨k,⟨.inr j,h⟩⟩
    parBodies_pw := ?_
    parBody_disj_foreign_stage1 := ?_
    par_disj_localFill := ?_
    parOpenCaps_disj_stage1 := ?_
    parOpenCaps_disj_otherParBodies := ?_
    parOwnCollar := ?_
    parForeignCollar := ?_
    parSmall := ?_ }
  · intro x y hxy
    have h := B.hBody_pw hxy
    change Disjoint (B.branch x).bodyEnv (B.branch y).bodyEnv at h
    rw [← hB x,← hB y] at h
    rcases x with ⟨k₁,⟨i₁|i₁,h₁⟩⟩ <;> rcases y with ⟨k₂,⟨i₂|i₂,h₂⟩⟩ <;> exact h
  · intro k l hkl j h
    let xA : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨k,⟨.inl j,h⟩⟩
    let xB : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨k,⟨.inr j,h⟩⟩
    exact ⟨(hB xA).symm ▸ (B.branch xA).hBody_clear_foreign_stage1 l hkl.symm,
      (hB xB).symm ▸ (B.branch xB).hBody_clear_foreign_stage1 l hkl.symm⟩
  · intro k j h
    let xA : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨k,⟨.inl j,h⟩⟩
    let xB : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨k,⟨.inr j,h⟩⟩
    exact ⟨Disjoint.union_left ((hB xA).symm ▸ (B.branch xA).hBody_clear_localFill) (hO xA).localFill,
      Disjoint.union_left ((hB xB).symm ▸ (B.branch xB).hBody_clear_localFill) (hO xB).localFill⟩
  · intro k l j h
    exact ⟨(hO ⟨k,⟨.inl j,h⟩⟩).stage1 l,(hO ⟨k,⟨.inr j,h⟩⟩).stage1 l⟩
  · intro x y hxy
    have h := (hO x).other y hxy
    rw [← hB y] at h
    rcases x with ⟨k₁,⟨i₁|i₁,h₁⟩⟩ <;> rcases y with ⟨k₂,⟨i₂|i₂,h₂⟩⟩ <;> exact h
  · intro k j h
    let xA : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨k,⟨.inl j,h⟩⟩
    let xB : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨k,⟨.inr j,h⟩⟩
    exact ⟨Disjoint.union_left ((hB xA).symm ▸ (B.branch xA).hBody_clear_ownCollar) (hO xA).ownCollar,
      Disjoint.union_left ((hB xB).symm ▸ (B.branch xB).hBody_clear_ownCollar) (hO xB).ownCollar⟩
  · intro k l hkl j h
    let xA : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨k,⟨.inl j,h⟩⟩
    let xB : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨k,⟨.inr j,h⟩⟩
    exact ⟨Disjoint.union_left ((hB xA).symm ▸ (B.branch xA).hBody_clear_foreignCollar l hkl.symm) ((hO xA).foreignCollar l hkl.symm),
      Disjoint.union_left ((hB xB).symm ▸ (B.branch xB).hBody_clear_foreignCollar l hkl.symm) ((hO xB).foreignCollar l hkl.symm)⟩
  · intro k j h
    exact ⟨(hO ⟨k,⟨.inl j,h⟩⟩).small,(hO ⟨k,⟨.inr j,h⟩⟩).small⟩

theorem cdxUltra25_directWideCarrierResolution_push
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    cdxUltra25_carrierPush (sep := sep) (cdxUltra25_directWideCarrierResolution B D) x =
      cdxUltra25_directWidePush B D x := by
  rcases x with ⟨k,⟨j|j,h⟩⟩ <;> rfl

#print axioms cdxUltra25_directWidePush_bodyEnv
#print axioms cdxUltra25_directWidePush_clear
#print axioms cdxUltra25_directWideCarrierResolution
#print axioms cdxUltra25_directWideCarrierResolution_push
end Poincare4DModern.Core
