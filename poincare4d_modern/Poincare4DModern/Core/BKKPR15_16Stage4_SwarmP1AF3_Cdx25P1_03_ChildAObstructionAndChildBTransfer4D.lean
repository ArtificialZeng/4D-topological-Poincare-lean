import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_02_ChildBasisSwap4D

/-!
# Sub2.5: necessary opposite-cap containment and transport to ChildB

The unrestricted Body quantifier in the frozen ChildA factory forces containment
of the B attaching boundary as well as A, since a swapped body is an equally
valid input. Its cap data also transfer to the original B boundary, with all
hit, pairing and disjointness conditions unchanged. The remaining distinction
is the literal ChildB diameter envelope.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Rebase

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M} {b b' : FramedDiskBoundary M K}

/-- Transport a cap along equality of the entire framed attaching boundary. -/
def cdx25p1_rebaseCap (h : b = b') (C : SmoothCap4D b) : SmoothCap4D b' :=
  h ▸ C

@[simp] theorem cdx25p1_rebaseCap_framing (h : b = b') (C : SmoothCap4D b) :
    (cdx25p1_rebaseCap h C).disc.framing = C.disc.framing := by
  cases h; rfl

@[simp] theorem cdx25p1_rebaseCap_core (h : b = b') (C : SmoothCap4D b) :
    (cdx25p1_rebaseCap h C).disc.core = C.disc.core := by
  cases h; rfl

@[simp] theorem cdx25p1_rebaseCap_doublePoints (h : b = b') (C : SmoothCap4D b) :
    (cdx25p1_rebaseCap h C).disc.doublePoints = C.disc.doublePoints := by
  cases h; rfl

@[simp] theorem cdx25p1_rebaseCap_coreMap (h : b = b') (C : SmoothCap4D b) :
    discCoreMap4D (cdx25p1_rebaseCap h C).disc = discCoreMap4D C.disc := by
  cases h; rfl

end Rebase

section Necessary
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}

/-- The literal A-data on the swapped body imply B-boundary containment in
the original opposite cap, even though no such containment is required in
the abstract body package. -/
theorem cdx25p1_swapped_childA_forces_bB_sub_Mcap
    (Body : Extra05ESub25BodyData G)
    (D : Extra05ESub25ChildAData (cdx25p1_swapBody Body))
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus) :
    let y := (Body.branch x).target j
    let l := r2bChildATargetLabel sep y
    Set.range ((Body.branch x).bB j).map ⊆
      (if y.2.1.isRight then Set.range (sep.M_A1 l).disc.framing
       else Set.range (sep.M_B1 l).disc.framing) := by
  intro y l z hz
  rcases hz with ⟨q, rfl⟩
  let j' := cdx25p1_swapIdx (Body.branch x) j
  have hm := D.hSub_Mcap x j' ⟨q.1, (D.CA x j').disc.agrees_boundary q⟩
  change ((cdx25p1_swapBranch (Body.branch x)).bA j').map q ∈
    (if ((cdx25p1_swapBranch (Body.branch x)).target j').2.1.isRight then
      Set.range (sep.M_A1 (r2bChildATargetLabel sep ((cdx25p1_swapBranch (Body.branch x)).target j'))).disc.framing
    else Set.range (sep.M_B1 (r2bChildATargetLabel sep ((cdx25p1_swapBranch (Body.branch x)).target j'))).disc.framing) at hm
  have hy : (cdx25p1_swapBranch (Body.branch x)).target j' = (Body.branch x).target j :=
    cdx25p1_swapBranch_target (Body.branch x) j
  have hb : (cdx25p1_swapBranch (Body.branch x)).bA j' = (Body.branch x).bB j :=
    cdx25p1_swapBranch_bA (Body.branch x) j
  rw [hy, hb] at hm
  exact hm

/-- A B-boundary point outside the opposite cap gives a genuine emptiness
certificate for the swapped body's literal ChildA package. -/
theorem cdx25p1_obstruction18B_swapped_childA_empty
    (Body : Extra05ESub25BodyData G)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus) (q : attachingRegion)
    (hNot :
      let y := (Body.branch x).target j
      let l := r2bChildATargetLabel sep y
      ((Body.branch x).bB j).map q ∉
        (if y.2.1.isRight then Set.range (sep.M_A1 l).disc.framing
         else Set.range (sep.M_B1 l).disc.framing)) :
    IsEmpty (Extra05ESub25ChildAData (cdx25p1_swapBody Body)) :=
  ⟨fun D => hNot (cdx25p1_swapped_childA_forces_bB_sub_Mcap Body D x j ⟨q, rfl⟩)⟩

end Necessary

section ChildBTransfer
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}

/-- All exact ChildB fields follow from ChildA on the swapped body if the
opposite-cap frame fits the stated alternate envelope: the merTube budget
is needed only for the A-target case. No concrete pinched-shell specification
is used. -/
theorem cdx25p1_childB_of_swapped_childA
    (Body : Extra05ESub25BodyData G)
    (D : Extra05ESub25ChildAData (cdx25p1_swapBody Body))
    (hChart : ∀ l : Qv.Q.S.κ, HasControlDiameter r η (Qv.Q.cornerChart l).chart.imgBall)
    (hChartB : ∀ l : Qv.Q.S.κ,
      ((Qv.Q.cornerChart l).chart.imgBall ∩ Set.range (sep.M_B1 l).disc.framing).Nonempty)
    (hMA_small : ∀ x (j : Fin (Body.branch x).genus),
      ((Body.branch x).target j).2.1.isRight = true →
      HasControlDiameter r η (Set.range (sep.M_A1
        (r2bChildATargetLabel sep ((Body.branch x).target j))).disc.framing)) :
    Nonempty (Extra05ESub25ChildBData Body) := by
  let I := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  let J (x : I) := Fin (Body.branch x).genus
  let j' (x : I) (j : J x) := cdx25p1_swapIdx (Body.branch x) j
  let CB (x : I) (j : J x) : SmoothCap4D ((Body.branch x).bB j) :=
    cdx25p1_rebaseCap (cdx25p1_swapBranch_bA (Body.branch x) j) (D.CA x (j' x j))
  let l (x : I) (j : J x) := r2bChildATargetLabel sep ((Body.branch x).target j)
  let Cball (x : I) (j : J x) : Set M := (Qv.Q.cornerChart (l x j)).chart.imgBall
  let Dual (x : I) (j : J x) : Set M :=
    Cball x j ∪ Set.range (sep.M_B1 (l x j)).disc.framing
  let Mer (x : I) (j : J x) : Set M :=
    if ((Body.branch x).target j).2.1.isRight then Set.range (sep.M_A1 (l x j)).disc.framing
    else Cball x j
  have hf (x : I) (j : J x) : (CB x j).disc.framing = (D.CA x (j' x j)).disc.framing :=
    cdx25p1_rebaseCap_framing _ _
  have hc (x : I) (j : J x) : (CB x j).disc.core = (D.CA x (j' x j)).disc.core :=
    cdx25p1_rebaseCap_core _ _
  have hd (x : I) (j : J x) : (CB x j).disc.doublePoints = (D.CA x (j' x j)).disc.doublePoints :=
    cdx25p1_rebaseCap_doublePoints _ _
  have hm (x : I) (j : J x) : discCoreMap4D (CB x j).disc = discCoreMap4D (D.CA x (j' x j)).disc :=
    cdx25p1_rebaseCap_coreMap _ _
  have ht (x : I) (j : J x) :
      (cdx25p1_swapBranch (Body.branch x)).target (j' x j) = (Body.branch x).target j :=
    cdx25p1_swapBranch_target (Body.branch x) j
  refine ⟨{
    CB := CB
    hFin := ?_
    hOpen_disj_stage1 := ?_
    hOpen_disj_body := ?_
    hOpen_disj_ext := ?_
    hInner_clear_capBdy := ?_
    hClear_neckSlab := ?_
    m_dual := l
    merTube := Mer
    S_dual := Dual
    C_ball := Cball
    hMer_small := ?_
    hCball_small := fun x j => hChart (l x j)
    hCM := fun x j => hChartB (l x j)
    hSdual_sub := fun x j => Set.Subset.rfl
    hMerS := ?_
    hSub_merS := ?_
    hHit_inner := ?_
    hHit_transv := ?_
    hPair := ?_ }⟩
  · intro x j
    rw [hd x j]
    exact D.hFin x (j' x j)
  · intro x j k
    rw [hf x j]
    exact D.hOpen_disj_stage1 x (j' x j) k
  · intro x j y
    simpa only [CB, cdx25p1_rebaseCap_framing, cdx25p1_swapBody,
      cdx25p1_swapBranch_bodyEnv] using D.hOpen_disj_body x (j' x j) y
  · intro x j
    rw [hf x j]
    exact D.hOpen_disj_ext x (j' x j)
  · intro x j m
    rw [hc x j]
    exact D.hInner_clear_capBdy x (j' x j) m
  · intro x j m
    rw [hc x j]
    exact D.hClear_neckSlab x (j' x j) m
  · intro x j
    by_cases h : ((Body.branch x).target j).2.1.isRight = true
    · simpa only [Mer, h, ite_true, l] using hMA_small x j h
    · unfold Mer
      rw [ite_eq_right h]
      exact hChart (l x j)
  · intro x j
    by_cases h : ((Body.branch x).target j).2.1.isRight = true
    · let p : StandardHandle :=
        (⟨torusBaseE0, mem_closedBall_zero_iff.mpr (by rw [norm_torusBaseE0])⟩,
         ⟨0, mem_closedBall_self zero_le_one⟩)
      have hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ := by
        change (1 / 2 : ℝ) ≤ ‖torusBaseE0‖
        rw [norm_torusBaseE0]; norm_num
      refine ⟨(sep.M_A1 (l x j)).disc.framing p, ?_, Or.inl ?_⟩
      · simp only [Mer, h, ite_true]
        exact ⟨p, rfl⟩
      · change (sep.M_A1 (l x j)).disc.framing p ∈ (Qv.Q.cornerChart (l x j)).chart.imgBall
        rw [sep.hMA1_collar _ p hp]
        exact outCaps.toF3S2.capA_outer_mem_imgBall _ p hp
    · obtain ⟨z, hz, _⟩ := hChartB (l x j)
      refine ⟨z, ?_, Or.inl hz⟩
      unfold Mer
      rw [ite_eq_right h]
      exact hz
  · intro x j
    have hsub := D.hSub_Mcap x (j' x j)
    change Set.range (D.CA x (j' x j)).disc.framing ⊆
      (if ((cdx25p1_swapBranch (Body.branch x)).target (j' x j)).2.1.isRight then
        Set.range (sep.M_A1 (r2bChildATargetLabel sep ((cdx25p1_swapBranch (Body.branch x)).target (j' x j)))).disc.framing
       else Set.range (sep.M_B1 (r2bChildATargetLabel sep ((cdx25p1_swapBranch (Body.branch x)).target (j' x j)))).disc.framing) at hsub
    rw [ht x j] at hsub
    rw [hf x j]
    by_cases h : ((Body.branch x).target j).2.1.isRight = true
    · intro z hz
      left
      unfold Mer
      rw [ite_eq_left h]
      rw [ite_eq_left h] at hsub
      exact hsub hz
    · intro z hz
      right
      right
      rw [ite_eq_right h] at hsub
      exact hsub hz
  · intro x j m u v
    rw [hc x j]
    exact D.hHit_inner x (j' x j) m u v
  · intro x j m u v
    rw [hc x j, hm x j]
    exact D.hHit_transv x (j' x j) m u v
  · intro x j m
    rw [hc x j, hm x j]
    exact D.hPair x (j' x j) m

end ChildBTransfer

#print axioms cdx25p1_rebaseCap
#print axioms cdx25p1_rebaseCap_framing
#print axioms cdx25p1_rebaseCap_core
#print axioms cdx25p1_rebaseCap_doublePoints
#print axioms cdx25p1_rebaseCap_coreMap
#print axioms cdx25p1_swapped_childA_forces_bB_sub_Mcap
#print axioms cdx25p1_obstruction18B_swapped_childA_empty
#print axioms cdx25p1_childB_of_swapped_childA

end Poincare4DModern.Core
