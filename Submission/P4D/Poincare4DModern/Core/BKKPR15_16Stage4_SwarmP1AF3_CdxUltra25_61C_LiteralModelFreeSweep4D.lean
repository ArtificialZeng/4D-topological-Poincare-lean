import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_60C_StandardSweepPinch4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_61B_ParallelCapClearFreeSweep4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! The angular pinch extends over a full open four-dimensional torus
neighborhood with smooth local inverse. Consequently an actual free
punctured sweep contains a regular embedded copy of the literal stage
model, with no assumption on all-Case-A selection. The remaining task is
to attach its new puncture rim to the initial cap and supply its two
children. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private rotByUnit_norm rotByUnit_left_inv rotByUnit_contDiff
  from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_53A_LowSweepThickPuncture4D
open private torusThickInv_unit_and_v
  from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusParallelCopy4D

private def pinchConj61 (a : Euc2) : Euc2 := WithLp.toLp 2 ![a 0,-a 1]

private def pinchFrom61 (p : BoundaryS1) (t : ℝ) (u : Euc2) : Euc2 :=
  cdxUltra25_pinchCircle t⁻¹ (cdxUltra25_rotByUnit (pinchConj61 (-(p:Euc2))) u)

private theorem pinchFrom_left61 (p : BoundaryS1) (t : ℝ) (ht : 0 < t) (u : Euc2)
    (hu : ‖u‖ = 1) : pinchFrom61 p t (cdxUltra25_pinchTo p t u) = u := by
  unfold pinchFrom61 cdxUltra25_pinchTo pinchConj61
  rw [rotByUnit_left_inv _ _ (by rw [norm_neg]; exact norm_eq_one_of_boundaryS1 p)]
  exact cdxUltra25_pinchCircle_inverse t ht u hu

private theorem pinchConj_norm61 (a : Euc2) : ‖pinchConj61 a‖ = ‖a‖ := by
  have h : ‖pinchConj61 a‖^2 = ‖a‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two,pinchConj61,Real.norm_eq_abs,sq_abs]
  nlinarith [norm_nonneg a,norm_nonneg (pinchConj61 a)]

private theorem pinchFrom_unit61 (p : BoundaryS1) (t : ℝ) (ht : 0 < t) (u : Euc2)
    (hu : ‖u‖ = 1) : ‖pinchFrom61 p t u‖ = 1 := by
  unfold pinchFrom61
  apply cdxUltra25_pinchCircle_unit _ (inv_pos.mpr ht)
  rw [rotByUnit_norm _ _ (by rw [pinchConj_norm61,norm_neg]; exact norm_eq_one_of_boundaryS1 p),hu]

private theorem pinchTo_smooth61 (p : BoundaryS1) (t : ℝ) (ht : 0 < t) (u : Euc2)
    (hu : ‖u‖ = 1) : ContDiffAt ℝ ∞ (cdxUltra25_pinchTo p t) u :=
  (rotByUnit_contDiff _).contDiffAt.comp u (cdxUltra25_pinchCircle_smoothAt t ht u hu)

private theorem pinchFrom_smooth61 (p : BoundaryS1) (t : ℝ) (ht : 0 < t) (u : Euc2)
    (hu : ‖u‖ = 1) : ContDiffAt ℝ ∞ (pinchFrom61 p t) u := by
  apply (cdxUltra25_pinchCircle_smoothAt t⁻¹ (inv_pos.mpr ht) _ ?_).comp u
    (rotByUnit_contDiff _).contDiffAt
  rw [rotByUnit_norm _ _ (by rw [pinchConj_norm61,norm_neg]; exact norm_eq_one_of_boundaryS1 p),hu]

/-- Reparametrization of the angles of the full 4D torus, leaving
the normal coordinate exactly unchanged. -/
def cdxUltra25_pinchThickMap (p q : BoundaryS1) (t : ℝ) (z : Euc4) : Euc4 :=
  torusThickMap (cdxUltra25_pinchTo p t (torusThickInvTheta z))
    (cdxUltra25_pinchTo q t (torusThickInvPhi z)) (torusThickInvV z)

private def pinchThickInv61 (p q : BoundaryS1) (t : ℝ) (z : Euc4) : Euc4 :=
  torusThickMap (pinchFrom61 p t (torusThickInvTheta z))
    (pinchFrom61 q t (torusThickInvPhi z)) (torusThickInvV z)

private theorem pinchThick_spec61 (p q : BoundaryS1) (t : ℝ) (ht : 0 < t)
    {z : Euc4} (hz : z ∈ torusThickOpenDom) :
    torusThickInvTheta (cdxUltra25_pinchThickMap p q t z) =
        cdxUltra25_pinchTo p t (torusThickInvTheta z) ∧
    torusThickInvPhi (cdxUltra25_pinchThickMap p q t z) =
        cdxUltra25_pinchTo q t (torusThickInvPhi z) ∧
    torusThickInvV (cdxUltra25_pinchThickMap p q t z) = torusThickInvV z ∧
    cdxUltra25_pinchThickMap p q t z ∈ torusThickOpenDom := by
  obtain ⟨ha,hb,hv0,hv1⟩ := torusThickInv_unit_and_v hz
  exact torusThickInv_leftInverse_open (cdxUltra25_pinchTo_unit p t ht _ ha)
    (cdxUltra25_pinchTo_unit q t ht _ hb) hv0 hv1

private theorem pinchThick_left61 (p q : BoundaryS1) (t : ℝ) (ht : 0 < t)
    {z : Euc4} (hz : z ∈ torusThickOpenDom) :
    pinchThickInv61 p q t (cdxUltra25_pinchThickMap p q t z) = z := by
  obtain ⟨h1,h2,h3,h4⟩ := pinchThick_spec61 p q t ht hz
  obtain ⟨ha,hb,_,_⟩ := torusThickInv_unit_and_v hz
  unfold pinchThickInv61
  rw [h1,h2,h3,pinchFrom_left61 p t ht _ ha,pinchFrom_left61 q t ht _ hb]
  exact torusThickMap_rightInverse hz

private theorem pinchThick_smooth_gen61
    (A B : Euc2 → Euc2) {z : Euc4} (hz : z ∈ torusThickOpenDom)
    (hA : ContDiffAt ℝ ∞ A (torusThickInvTheta z))
    (hB : ContDiffAt ℝ ∞ B (torusThickInvPhi z)) :
    ContDiffAt ℝ ∞ (fun w => torusThickMap (A (torusThickInvTheta w))
      (B (torusThickInvPhi w)) (torusThickInvV w)) z := by
  have hi := contDiffOn_torusThickInv.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz)
  have hT : ContDiff ℝ ∞ (fun p : (Euc2 × Euc2) × Euc2 => torusThickMap p.1.1 p.1.2 p.2) := by
    unfold torusThickMap
    have hθ : ContDiff ℝ ∞ (fun p : (Euc2 × Euc2) × Euc2 => p.1.1) := contDiff_fst.comp contDiff_fst
    have hφ : ContDiff ℝ ∞ (fun p : (Euc2 × Euc2) × Euc2 => p.1.2) := contDiff_snd.comp contDiff_fst
    have hv0 : ContDiff ℝ ∞ (fun p : (Euc2 × Euc2) × Euc2 => p.2 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
    have hv1 : ContDiff ℝ ∞ (fun p : (Euc2 × Euc2) × Euc2 => p.2 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
    exact euc2ProdToEuc4CLM.contDiff.comp
      (((contDiff_const.add (contDiff_const.mul hv0)).smul hθ).prodMk
      ((contDiff_const.add (contDiff_const.mul hv1)).smul hφ))
  exact hT.contDiffAt.comp z (((hA.comp z hi.fst).prodMk (hB.comp z hi.snd.fst)).prodMk hi.snd.snd)

/-- Full 4D regularity of the reparametrization, not just topology
of the two-dimensional central surface. -/
theorem cdxUltra25_pinchThick_regular (p q : BoundaryS1) (t : ℝ) (ht : 0 < t) :
    InjOn (cdxUltra25_pinchThickMap p q t) torusThickOpenDom ∧
    (∀ z ∈ torusThickOpenDom, ContDiffAt ℝ ∞ (cdxUltra25_pinchThickMap p q t) z ∧
      Bijective (fderiv ℝ (cdxUltra25_pinchThickMap p q t) z)) := by
  refine ⟨fun a ha b hb h => ?_,?_⟩
  · rw [← pinchThick_left61 p q t ht ha,← pinchThick_left61 p q t ht hb,h]
  · intro z hz
    obtain ⟨ha,hb,_,_⟩ := torusThickInv_unit_and_v hz
    have hF : ContDiffAt ℝ ∞ (cdxUltra25_pinchThickMap p q t) z :=
      pinchThick_smooth_gen61 _ _ hz (pinchTo_smooth61 p t ht _ ha) (pinchTo_smooth61 q t ht _ hb)
    have hOut := (pinchThick_spec61 p q t ht hz).2.2.2
    obtain ⟨h'a,h'b,_,_⟩ := torusThickInv_unit_and_v hOut
    have hG : ContDiffAt ℝ ∞ (pinchThickInv61 p q t) (cdxUltra25_pinchThickMap p q t z) :=
      pinchThick_smooth_gen61 _ _ hOut (pinchFrom_smooth61 p t ht _ h'a) (pinchFrom_smooth61 q t ht _ h'b)
    have hL : pinchThickInv61 p q t ∘ cdxUltra25_pinchThickMap p q t =ᶠ[𝓝 z] id := by
      filter_upwards [isOpen_torusThickOpenDom.mem_nhds hz] with w hw
      exact pinchThick_left61 p q t ht hw
    exact ⟨hF,bijective_fderiv_of_local_leftInverse_A3
      (hF.differentiableAt (by simp)) (hG.differentiableAt (by simp)) hL⟩

/-- The literal model lies inside the given free punctured torus after
one smooth angular reparametrization. Full normal fibers are retained. -/
theorem cdxUltra25_pinchThick_into_freeModel (p q : BoundaryS1) (R : ℝ) :
    ∃ t : ℝ, 0 < t ∧
      cdxUltra25_pinchThickMap p q t '' modelPuncturedTorus4D ⊆
        cdxUltra25_freeThickModel (Set.univ \ cdxUltra25_productStereo p q '' ball (0:Euc2) R) := by
  let U := (cdxUltra25_productStereo p q '' closedBall (0:Euc2) R)ᶜ
  have hU : IsOpen U := ((isCompact_closedBall _ _).image
    (cdxUltra25_productStereo_continuous p q)).isClosed.isOpen_compl
  have hCross : (({p} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {q})) ⊆ U := by
    intro w hw hw'
    obtain ⟨x,hx,h⟩ := hw'
    rcases hw with hw | hw
    · exact (cdxUltra25_productStereo_avoids_poles p q x).1
        ((congrArg Prod.fst h).trans hw.1)
    · exact (cdxUltra25_productStereo_avoids_poles p q x).2
        ((congrArg Prod.snd h).trans hw.2)
  obtain ⟨t,ht,hsub⟩ := cdxUltra25_pinchPair_standard_into_open p q hU hCross
  refine ⟨t,ht,?_⟩
  rintro _ ⟨z,⟨⟨w,n⟩,hw,rfl⟩,rfl⟩
  have hW := hsub ⟨w,hw.1,rfl⟩
  let w' := cdxUltra25_pinchPair p q t ht w
  refine ⟨(w',n),⟨⟨mem_univ _,fun h => hW (image_mono ball_subset_closedBall h)⟩,mem_univ _⟩,?_⟩
  obtain ⟨h1,h2,h3⟩ := torusThickInv_leftInverse (norm_eq_one_of_boundaryS1 w.1)
    (norm_eq_one_of_boundaryS1 w.2) (mem_closedBall_zero_iff.mp n.2)
  unfold cdxUltra25_pinchThickMap
  rw [h1,h2,h3]
  rfl

section Actual
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r
    (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- Genuine standard stage-model embedding after the actual all-core
free-puncture construction. Every point of the thickened domain,
including the rim and canonical A/B attaching regions, is regular,
injective, controlled and disjoint from the separated caps and fixed
walls. This certifies a full model torus, not just an arbitrary free
stereographic puncture; the exact cap-to-rim neck is not asserted. -/
theorem cdxUltra25_exists_literalModel_clear_allRound1Cores
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (m : Qv.Q.S.κ) (α : ℝ)
    (Z : Set M) (hZ : IsClosed Z)
    (hClear : Disjoint ((Qv.Q.cornerChart m).chart.scaledEmbed '' cdxUltra25_lowSweepSet α) Z)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ v : Euc4, ‖v‖ < ε ∧ ∃ p q : BoundaryS1, ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ t < 1/8 ∧
      let C := (Qv.Q.cornerChart m).chart
      let F := cdxUltra25_freeSweepBody C α v t ∘ cdxUltra25_pinchThickMap p q s
      let E := F '' modelPuncturedTorus4D
      InjOn F modelPuncturedTorus4D ∧
      (∀ z ∈ modelPuncturedTorus4D, ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F z ∧
        Bijective (fderiv ℝ (cdxUltra25_freeSweepCoord C α v t ∘ cdxUltra25_pinchThickMap p q s) z)) ∧
      E ⊆ C.imgOpenBall ∧ Disjoint E Z ∧
      (∀ n, Disjoint E (Set.range (sep.M_A1 n).disc.core)) ∧
      (∀ n, Disjoint E (Set.range (sep.M_B1 n).disc.core)) ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) E ∧
      HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill) E ∧
      (∀ n, Disjoint E ((Qv.Q.cornerChart n).chart.scaledEmbed '' cdxUltra25_lowSweepFixedEnvelope)) := by
  obtain ⟨v,hv,p,q,R,t,hR,ht,ht8,_,hI,hReg,hIn,hDisj,hA,hB,hSmall,hGuide,hFixed⟩ :=
    cdxUltra25_exists_regular_freeSweep_clear_allRound1Cores sep hFull m α Z hZ hClear ε hε
  obtain ⟨s,hs,hsub⟩ := cdxUltra25_pinchThick_into_freeModel p q R
  let C := (Qv.Q.cornerChart m).chart
  let G := cdxUltra25_pinchThickMap p q s
  let F := cdxUltra25_freeSweepBody C α v t
  let T := cdxUltra25_freeThickModel (Set.univ \ cdxUltra25_productStereo p q '' ball (0:Euc2) R)
  have hMaps : MapsTo G modelPuncturedTorus4D T := fun z hz => hsub ⟨z,hz,rfl⟩
  have hRegG := cdxUltra25_pinchThick_regular p q s hs
  have hSub : (F ∘ G) '' modelPuncturedTorus4D ⊆ F '' T := by
    rw [image_comp]
    exact image_mono hsub
  refine ⟨v,hv,p,q,s,t,hs,ht,ht8,hI.comp (hRegG.1.mono modelPuncturedTorus4D_subset_openDom) hMaps,
    ?_,hSub.trans hIn,hDisj.mono_left hSub,fun n => (hA n).mono_left hSub,fun n => (hB n).mono_left hSub,
    hSmall.mono hSub,hGuide.mono hSub,fun n => (hFixed n).mono_left hSub⟩
  intro z hz
  obtain ⟨hG,hGb⟩ := hRegG.2 z (modelPuncturedTorus4D_subset_openDom hz)
  obtain ⟨hF,hFb⟩ := hReg (G z) (hMaps hz)
  have hFcoord : DifferentiableAt ℝ (cdxUltra25_freeSweepCoord C α v t) (G z) := by
    have hPt : G z ∈ torusThickOpenDom := by
      obtain ⟨⟨w,n⟩,_,h⟩ := hMaps hz
      rw [← h]
      exact torusThickMap_mem_openDom (norm_eq_one_of_boundaryS1 w.1)
        (norm_eq_one_of_boundaryS1 w.2) (mem_closedBall_zero_iff.mp n.2)
    unfold cdxUltra25_freeSweepCoord SmoothChart4D.scaledAffine
    exact ((contDiffAt_const.add
      (((cdxUltra25_lowSweepBodyMap_smooth α torusBaseE0 torusBaseE0 t).contDiffAt
        (isOpen_torusThickOpenDom.mem_nhds hPt)).const_smul C.scale)).add contDiffAt_const
       : ContDiffAt ℝ ∞ _ (G z)).differentiableAt (by simp)
  refine ⟨hF.comp z hG.contMDiffAt,?_⟩
  rw [fderiv_comp z hFcoord (hG.differentiableAt (by simp))]
  exact hFb.comp hGb

/-- A standard punctured stage-model donor selected from the actual
separated and current parallel cap family. Both core families and
the full fixed outer frames are avoided even in the presence of B–B
hits. The literal tight Stage-2 body radius holds; no all-Case-A or
additional sweep-clearance hypothesis is used. It is not a glued
Stage-2 branch: the prescribed neck and child caps remain. -/
theorem cdxUltra25_exists_literalModel_clear_parallelAndRound1Cores
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (G₁ : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (m : Qv.Q.S.κ) (α : ℝ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ v : Euc4, ‖v‖ < ε ∧ ∃ p q : BoundaryS1, ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ t < 1/8 ∧
      let C := (Qv.Q.cornerChart m).chart
      let F := cdxUltra25_freeSweepBody C α v t ∘ cdxUltra25_pinchThickMap p q s
      let E := F '' modelPuncturedTorus4D
      InjOn F modelPuncturedTorus4D ∧
      (∀ z ∈ modelPuncturedTorus4D, ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F z ∧
        Bijective (fderiv ℝ (cdxUltra25_freeSweepCoord C α v t ∘ cdxUltra25_pinchThickMap p q s) z)) ∧
      E ⊆ C.imgOpenBall ∧ Disjoint E (cdxUltra25_round1OuterFrameObs sep) ∧
      (∀ n, Disjoint E (Set.range (sep.M_A1 n).disc.core)) ∧
      (∀ n, Disjoint E (Set.range (sep.M_B1 n).disc.core)) ∧
      (∀ x, Disjoint E (Set.range (G₁.C x).disc.core)) ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) E ∧
      HasControlDiameter r (extra05E_r1BodyRadius η_fill) E ∧
      HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill) E ∧
      (∀ n, Disjoint E ((Qv.Q.cornerChart n).chart.scaledEmbed '' cdxUltra25_lowSweepFixedEnvelope)) := by
  obtain ⟨v,hv,p,q,R,t,hR,ht,ht8,_,hI,hReg,hIn,hDisj,hA,hB,hPar,hSmall,hTight,hGuide,hFixed⟩ :=
    cdxUltra25_exists_regular_freeSweep_clear_parallelAndRound1Cores sep hFull G₁ m α ε hε
  obtain ⟨s,hs,hsub⟩ := cdxUltra25_pinchThick_into_freeModel p q R
  let C := (Qv.Q.cornerChart m).chart
  let G := cdxUltra25_pinchThickMap p q s
  let F := cdxUltra25_freeSweepBody C α v t
  let T := cdxUltra25_freeThickModel (Set.univ \ cdxUltra25_productStereo p q '' ball (0:Euc2) R)
  have hMaps : MapsTo G modelPuncturedTorus4D T := fun z hz => hsub ⟨z,hz,rfl⟩
  have hRegG := cdxUltra25_pinchThick_regular p q s hs
  have hSub : (F ∘ G) '' modelPuncturedTorus4D ⊆ F '' T := by
    rw [image_comp]
    exact image_mono hsub
  refine ⟨v,hv,p,q,s,t,hs,ht,ht8,hI.comp (hRegG.1.mono modelPuncturedTorus4D_subset_openDom) hMaps,
    ?_,hSub.trans hIn,hDisj.mono_left hSub,fun n => (hA n).mono_left hSub,fun n => (hB n).mono_left hSub,
    (fun x => (hPar x).mono_left hSub),hSmall.mono hSub,hTight.mono hSub,hGuide.mono hSub,fun n => (hFixed n).mono_left hSub⟩
  intro z hz
  obtain ⟨hG,hGb⟩ := hRegG.2 z (modelPuncturedTorus4D_subset_openDom hz)
  obtain ⟨hF,hFb⟩ := hReg (G z) (hMaps hz)
  have hFcoord : DifferentiableAt ℝ (cdxUltra25_freeSweepCoord C α v t) (G z) := by
    have hPt : G z ∈ torusThickOpenDom := by
      obtain ⟨⟨w,n⟩,_,h⟩ := hMaps hz
      rw [← h]
      exact torusThickMap_mem_openDom (norm_eq_one_of_boundaryS1 w.1)
        (norm_eq_one_of_boundaryS1 w.2) (mem_closedBall_zero_iff.mp n.2)
    unfold cdxUltra25_freeSweepCoord SmoothChart4D.scaledAffine
    exact ((contDiffAt_const.add
      (((cdxUltra25_lowSweepBodyMap_smooth α torusBaseE0 torusBaseE0 t).contDiffAt
        (isOpen_torusThickOpenDom.mem_nhds hPt)).const_smul C.scale)).add contDiffAt_const
       : ContDiffAt ℝ ∞ _ (G z)).differentiableAt (by simp)
  refine ⟨hF.comp z hG.contMDiffAt,?_⟩
  rw [fderiv_comp z hFcoord (hG.differentiableAt (by simp))]
  exact hFb.comp hGb

end Actual

#print axioms cdxUltra25_pinchThick_regular
#print axioms cdxUltra25_pinchThick_into_freeModel
#print axioms cdxUltra25_exists_literalModel_clear_allRound1Cores
#print axioms cdxUltra25_exists_literalModel_clear_parallelAndRound1Cores
end Poincare4DModern.Core
