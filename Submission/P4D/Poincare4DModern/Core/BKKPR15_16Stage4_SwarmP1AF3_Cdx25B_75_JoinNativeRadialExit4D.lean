import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_74_NativeRadialExitPieces4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_51_DirectMeridianBudget4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Smooth the actual base turns while retaining a strict native
normal-radius separator. The smoothing region is intersected with
the open image of the native radial upper side, so it cannot cross
the subsequent bridge. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
section Pointwise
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



theorem cdx25B_join_radial_exit_pieces
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) k)
    {Room : Set M} (hRoom : IsOpen Room)
    (hSmall : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) Room)
    (hMeet : (Room ∩ (Qv.Q.cornerChart k).chart.imgBall).Nonempty)
    (C E : Cdx25B2RegularAnnulus M)
    (hCin : ∀ q : attachingRegion, C.F (handleToEuc4 q.1) = Sph.b_punc.map q)
    (hSeam : ∀ q : attachingRegion,
      C.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) = E.F (handleToEuc4 q.1))
    (hSep : Disjoint (C.F '' cdx25B_openAnnulus) (E.F '' cdx25B_annulus))
    (hCW : C.F '' cdx25B_annulus ⊆ Room ∪ (Qv.Q.cornerChart k).chart.imgBall)
    (hEW : E.F '' cdx25B_annulus ⊆ Room)
    (hCSphere : Disjoint (C.F '' cdx25B_annulus)
      (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}))
    (hESphere : Disjoint (E.F '' cdx25B_annulus) (Set.range Sph.D_sph.disc.framing))
    (hObs : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus))
      (stage3WhitneyObstacle P Qv.Q.S.F' ∪ (⋃ y, (B.branch y).bodyEnv) ∪
        (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
        (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))))
    {R_out : ℝ} {U_nat : Set Euc4} (hU_nat : IsOpen U_nat)
    (hU_cd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ ((S1.B.base k).F (S1.ρ k)) U_nat)
    (hU_bij : ∀ p ∈ U_nat, Function.Bijective (fderiv ℝ
      (chartAt Euc4 ((S1.B.base k).F (S1.ρ k) p) ∘ (S1.B.base k).F (S1.ρ k)) p))
    (hC_above : C.F '' cdx25B_annulus ⊆ (S1.B.base k).F (S1.ρ k) ''
      (U_nat ∩ {p | R_out < ‖(euc4ToEuc2Prod p).2‖}))
    (hE_above : E.F '' cdx25B_openAnnulus ⊆ (S1.B.base k).F (S1.ρ k) ''
      (U_nat ∩ {p | R_out < ‖(euc4ToEuc2Prod p).2‖}))
    (hE_closed : E.F '' cdx25B_annulus ⊆ (S1.B.base k).F (S1.ρ k) ''
      (U_nat ∩ {p | R_out ≤ ‖(euc4ToEuc2Prod p).2‖}))
    (hExt : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus))
      (s2bLocalFillGropeUnion S1 ∪ ⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap)) :
    ∃ A : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) = Sph.b_punc.map q) ∧
      (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        E.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1))) ∧
      A.F '' cdx25B_openAnnulus ⊆ (S1.B.base k).F (S1.ρ k) ''
        (U_nat ∩ {p | R_out < ‖(euc4ToEuc2Prod p).2‖}) ∧
      A.F '' cdx25B_annulus ⊆ (S1.B.base k).F (S1.ρ k) ''
        (U_nat ∩ {p | R_out ≤ ‖(euc4ToEuc2Prod p).2‖}) ∧
      A.F '' cdx25B_annulus ⊆ Room ∪ (Qv.Q.cornerChart k).chart.imgBall ∧
      Disjoint (A.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs B x) ∧
      Disjoint (A.F '' cdx25B_annulus)
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪
          ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
      Disjoint (A.F '' cdx25B_annulus)
        (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∧
      HasControlDiameter r (cdx25B_directIncomingRadius η_fill) (A.F '' cdx25B_annulus) := by
  let Z := cdxUltra25_directChildCarrierObs B x
  let Kex := stage3WhitneyObstacle P Qv.Q.S.F' ∪
    ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)
  let Sq := Set.range Sph.D_sph.disc.framing
  have hKex : IsClosed Kex := by
    apply Qv.Q.S.isClosed_obstacleW.union
    simp_rw [cdx25B2_exactDualCore_eq (sep := sep)]
    rw [Set.iUnion_union_distrib]
    exact (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1.union
      (((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
        (fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed))
  have hSq : IsClosed Sq := (isCompact_range Sph.D_sph.disc.framing.continuous).isClosed
  have hCar : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus)) Z := by
    unfold Z cdxUltra25_directChildCarrierObs
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
      (hObs.mono_right (subset_union_right.trans (subset_union_left.trans subset_union_left)))
      (hObs.mono_right (subset_union_right.trans subset_union_left))) (hExt.mono_right subset_union_left))
      (hExt.mono_right ?_)) (hExt.mono_right ?_)
    · intro p hp
      exact Or.inr (mem_iUnion.mpr ⟨x.1,Set.image_subset_range _ _ hp⟩)
    · rintro p hp
      obtain ⟨l,hl⟩ := mem_iUnion.mp hp
      exact Or.inr (mem_iUnion.mpr ⟨l.1,hl⟩)
  have hEx : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus)) Kex :=
    Disjoint.union_right (hObs.mono_right (subset_union_left.trans (subset_union_left.trans subset_union_left)))
      (hObs.mono_right subset_union_right)
  let Hi := (S1.B.base k).F (S1.ρ k) '' (U_nat ∩ {p | R_out < ‖(euc4ToEuc2Prod p).2‖})
  have hHi : IsOpen Hi :=
    isOpen_image_of_contMDiffOn_bijective_fderiv hU_nat hU_cd hU_bij
      (hU_nat.inter (isOpen_lt continuous_const euc4SndCLM.continuous.norm)) inter_subset_left
  let V := (Room ∩ (Z ∪ Kex ∪ Sq)ᶜ) ∩ Hi
  have hV : IsOpen V := (hRoom.inter (((cdxUltra25_directChildCarrierObs_isClosed B x).union hKex).union hSq).isOpen_compl).inter hHi
  have hVclear : Disjoint V (Z ∪ Kex ∪ Sq) := Set.disjoint_left.mpr fun _ hp => hp.1.2
  have hSeamV (q : attachingRegion) : E.F (handleToEuc4 q.1) ∈ V := by
    have he : E.F (handleToEuc4 q.1) ∈ E.F '' cdx25B_annulus :=
      ⟨_,by simpa [handleToEuc4] using cdx25B2_param_mem (by norm_num : (1:ℝ) ≤ 1) (by norm_num) q,rfl⟩
    refine ⟨⟨hEW he,?_⟩, hC_above ⟨_,cdx25B2_param_mem (by norm_num) le_rfl q,hSeam q⟩⟩
    rintro ((hz|hk)|hs)
    · exact Set.disjoint_left.mp hCar (Or.inr he) hz
    · exact Set.disjoint_left.mp hEx (Or.inr he) hk
    · exact Set.disjoint_left.mp hESphere he hs
  obtain ⟨A,hAin,hAout,hSub,hOpenSub⟩ := cdx25B2_join_annuli C E hV hSeam hSep hSeamV
  have hAW : A.F '' cdx25B_annulus ⊆ Room ∪ (Qv.Q.cornerChart k).chart.imgBall :=
    hSub.trans (union_subset (union_subset hCW ((inter_subset_left.trans inter_subset_left).trans subset_union_left))
      (hEW.trans subset_union_left))
  have split {S : Set M}
      (h₁ : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus)) S)
      (h₂ : Disjoint V S) : Disjoint (A.F '' cdx25B_annulus) S :=
    (Disjoint.union_left (Disjoint.union_left (h₁.mono_left subset_union_left) h₂)
      (h₁.mono_left subset_union_right)).mono_left hSub
  have hSphere : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus))
      (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) :=
    hCSphere.union_left (hESphere.mono_right (Set.image_subset_range _ _))
  let Lo := (S1.B.base k).F (S1.ρ k) '' (U_nat ∩ {p | R_out ≤ ‖(euc4ToEuc2Prod p).2‖})
  have hHiLo : Hi ⊆ Lo := Set.image_mono (fun p hp => ⟨hp.1,by
    change R_out ≤ ‖(euc4ToEuc2Prod p).2‖
    exact le_of_lt (show R_out < ‖(euc4ToEuc2Prod p).2‖ from hp.2)⟩)
  have hAopen : A.F '' cdx25B_openAnnulus ⊆ Hi :=
    hOpenSub.trans (union_subset (union_subset hC_above inter_subset_right) hE_above)
  have hAclosed : A.F '' cdx25B_annulus ⊆ Lo :=
    hSub.trans (union_subset (union_subset (hC_above.trans hHiLo)
      (inter_subset_right.trans hHiLo)) hE_closed)
  refine ⟨A,fun q => (hAin q).trans (hCin q),hAout,hAopen,hAclosed,hAW,
    split hCar (hVclear.mono_right (subset_union_left.trans subset_union_left)),
    split hEx (hVclear.mono_right (subset_union_right.trans subset_union_left)),
    split hSphere (hVclear.mono_right ((Set.image_subset_range _ _).trans subset_union_right)),?_⟩
  exact (cdx25B_two_native_segments_small η_fill hSmall (s31c_sub25_cball_props Qv sep k).1 hMeet).mono hAW

end Pointwise
#print axioms cdx25B_join_radial_exit_pieces
end Poincare4DModern.Core
