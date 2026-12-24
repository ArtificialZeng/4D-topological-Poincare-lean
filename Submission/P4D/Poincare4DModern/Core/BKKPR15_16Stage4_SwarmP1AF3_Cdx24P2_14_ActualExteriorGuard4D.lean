import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_13_PostGuardExactAssembly4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

def cdx24P2ExteriorDomain : Set Euc4 := modelPuncturedTorus4D \ cdx24Neck516Domain

theorem cdx24P2_exteriorDomain_compact : IsCompact cdx24P2ExteriorDomain := by
  let U : Set Euc4 := torusChordOpenDom ∩ {z | ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16}
  have hU : IsOpen U :=
    (euc4FstCLM.continuous.comp_continuousOn contDiffOn_torusChordInv.continuousOn).norm.isOpen_inter_preimage
      isOpen_torusChordOpenDom isOpen_Iio
  have he : cdx24P2ExteriorDomain = modelPuncturedTorus4D ∩ Uᶜ := by
    ext z
    simp only [cdx24P2ExteriorDomain, cdx24Neck516Domain, U, Set.mem_sdiff, Set.mem_inter_iff,
      Set.mem_compl_iff, Set.mem_ofPred_eq]
    tauto
  rw [he]
  exact SwarmV5.swarm_isCompact_modelPuncturedTorus4D.inter_right hU.isClosed_compl

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

def cdx24P2ExteriorAt (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ) : Set M :=
  ⋃ j : {j : Fin (S1.C l).g // S1.isParTorus l j}, (S1.t l).torusMap j.1 '' cdx24P2ExteriorDomain

def cdx24P2ExteriorUnion (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Set M :=
  ⋃ l : Qv.Q.S.κ, cdx24P2ExteriorAt S1 l

lemma cdx24P2_tor_sub_stage1
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) :
    (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ (S1.T l).stage.toThickened.thickening := by
  rw [S1.stage1_thickening_eq l]
  exact fun _ h => Or.inr (Set.mem_iUnion.mpr ⟨j,h⟩)

lemma cdx24P2_ret_sub_stage1
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ) :
    S1.B.swarmRetainedBase S1.ρ l ⊆ (S1.T l).stage.toThickened.thickening := by
  rw [S1.stage1_thickening_eq l]
  exact Set.subset_union_left

lemma cdx24P2_exteriorAt_sub_stage1
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ) :
    cdx24P2ExteriorAt S1 l ⊆ (S1.T l).stage.toThickened.thickening := by
  intro y hy
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
  exact cdx24P2_tor_sub_stage1 S1 l j.1 (Set.image_mono Set.sdiff_subset hj)

theorem cdx24P2_exteriorUnion_closed
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    IsClosed (cdx24P2ExteriorUnion S1) := by
  refine ((s24c_stage1_lf S1).subset (cdx24P2_exteriorAt_sub_stage1 S1)).isClosed_iUnion fun l => ?_
  exact isClosed_iUnion_of_finite fun j =>
    (cdx24P2_exteriorDomain_compact.image_of_continuousOn
      (((S1.t l).htor_cd j.1).continuousOn.mono (Set.sdiff_subset.trans ((S1.t l).htor_dom j.1)))).isClosed

theorem cdx24P2_exteriorUnion_sub_shell
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {Z_extra : Set M} (hSplit : V0Stage1NeckSplit516 Z_extra S1)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1) :
    cdx24P2ExteriorUnion S1 ⊆ s24cParTorusShellUnion Qv := by
  intro y hy
  obtain ⟨l,hl⟩ := Set.mem_iUnion.mp hy
  obtain ⟨j,z,hz,he⟩ := Set.mem_iUnion.mp hl
  have hh := hSplit l j.1
  have hkd := hKind l j.1
  cases hk : S1.kind l j.1 with
  | localFill =>
    have hp := j.2
    simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus,hk] at hp
  | parallelTorus m sgn α ρ hα hρ0 hρ hA hB =>
    rw [hk] at hh hkd
    obtain ⟨Kn,_,_,hs⟩ := hh
    have hzNot : ¬ (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16) :=
      fun hn => hz.2 ⟨hz.1,hn⟩
    obtain ⟨w,hw,hwEq⟩ := (hs z hz.1).2 hzNot
    rw [(SwarmV5.swarmLiftParTorus Qv hLift m sgn hα hρ0 hρ).torusMap_eq] at hwEq
    exact Set.mem_iUnion.mpr ⟨m,swarmParTorusMap sgn α ρ w,
      s24c_parTorus_subset_modelParTorusShell sgn hkd.1 hkd.2.1 hρ0 hkd.2.2.1 ⟨w,hw,rfl⟩,hwEq.trans he⟩

theorem cdx24P2_retained_disj_exteriorUnion
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ) :
    Disjoint (S1.B.swarmRetainedBase S1.ρ l) (cdx24P2ExteriorUnion S1) := by
  rw [Set.disjoint_left]
  intro y hRet hExt
  obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hExt
  by_cases hml : m = l
  · subst m
    obtain ⟨j,z,hz,rfl⟩ := Set.mem_iUnion.mp hm
    obtain ⟨⟨⟨θ,φ⟩,v⟩,⟨hp,_⟩,rfl⟩ := hz.1
    have hQ : (1 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
      refine lt_of_le_of_ne hp fun he => hz.2 ((cdx24P2_neck516_iff_angular θ φ v).2 ⟨hp,by linarith⟩)
    exact cdx24_torus_strictQ_disj_retainedBase Qv hLift S1 l j.1 hQ v hRet
  · exact Set.disjoint_left.mp (S1.stage1_pw (Ne.symm hml)) (cdx24P2_ret_sub_stage1 S1 l hRet)
      (cdx24P2_exteriorAt_sub_stage1 S1 m hm)

theorem cdx24P2_localBall_disj_exteriorUnion
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hCL : V0Stage1ClosedLocalFillClear S1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (hn : ¬ S1.isParTorus l j) :
    Disjoint (s24cPunctureClosedBall S1 l j) (cdx24P2ExteriorUnion S1) := by
  rw [Set.disjoint_left]
  intro y hLoc hExt
  obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hExt
  by_cases hml : m = l
  · subst m
    obtain ⟨j',hj'⟩ := Set.mem_iUnion.mp hm
    exact Set.disjoint_left.mp (hCL.hLoc_disj_own_parTor l j j'.1 hn j'.2) hLoc
      (Set.image_mono Set.sdiff_subset hj')
  · exact Set.disjoint_left.mp (hCL.hLoc_disj_foreign_stage1 l j m hn hml) hLoc
      (cdx24P2_exteriorAt_sub_stage1 S1 m hm)

theorem cdx24P2_neck_disj_exteriorUnion
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) :
    Disjoint ((S1.t l).torusMap j '' cdx24Neck516Domain) (cdx24P2ExteriorUnion S1) := by
  rw [Set.disjoint_left]
  intro y hNeck hExt
  obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hExt
  have hN : y ∈ (S1.t l).torusMap j '' modelPuncturedTorus4D :=
    Set.image_mono (show cdx24Neck516Domain ⊆ modelPuncturedTorus4D from fun _ h => h.1) hNeck
  by_cases hml : m = l
  · subst m
    obtain ⟨j',hj'⟩ := Set.mem_iUnion.mp hm
    by_cases hj : j'.1 = j
    · obtain ⟨z,hz,he⟩ := hNeck
      obtain ⟨w,hw,he'⟩ := hj'
      rw [hj] at he'
      have hEq := (S1.t l).htor_inj j hz.1 hw.1 (he.trans he'.symm)
      exact hw.2 (hEq ▸ hz)
    · exact Set.disjoint_left.mp ((S1.t l).htor_pw (Ne.symm hj)) hN
        (Set.image_mono Set.sdiff_subset hj')
  · exact Set.disjoint_left.mp (S1.stage1_pw (Ne.symm hml)) (cdx24P2_tor_sub_stage1 S1 l j hN)
      (cdx24P2_exteriorAt_sub_stage1 S1 m hm)

/-- Actual exterior guard: all six geometric guard fields are established.
The all-parameter coverage is separate and is not asserted here. -/
theorem cdx24P2_actualExterior_postGuard
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {Z_extra : Set M} (hSplit : V0Stage1NeckSplit516 Z_extra S1)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hCL : V0Stage1ClosedLocalFillClear S1) :
    Cdx24P2PostGuard S1 (cdx24P2ExteriorUnion S1) where
  closed := cdx24P2_exteriorUnion_closed S1
  subShell := cdx24P2_exteriorUnion_sub_shell S1 hSplit hKind
  retained := cdx24P2_retained_disj_exteriorUnion S1
  localBall := cdx24P2_localBall_disj_exteriorUnion S1 hCL
  neck := fun l j _ => cdx24P2_neck_disj_exteriorUnion S1 l j
  exterior := fun l j hp _ hy => Set.mem_iUnion.mpr ⟨l,Set.mem_iUnion.mpr ⟨⟨j,hp⟩,hy⟩⟩

end

#print axioms cdx24P2_exteriorDomain_compact
#print axioms cdx24P2_tor_sub_stage1
#print axioms cdx24P2_ret_sub_stage1
#print axioms cdx24P2_exteriorAt_sub_stage1
#print axioms cdx24P2_exteriorUnion_closed
#print axioms cdx24P2_exteriorUnion_sub_shell
#print axioms cdx24P2_retained_disj_exteriorUnion
#print axioms cdx24P2_localBall_disj_exteriorUnion
#print axioms cdx24P2_neck_disj_exteriorUnion
#print axioms cdx24P2_actualExterior_postGuard
end Poincare4DModern.Core
