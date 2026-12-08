import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_04B_Assembly_4D
import Poincare4DModern.Core.BKKPR17_18CapArcCorePushDown4D

/-! Routing through the attaching region of a parallel B-cap meets Stage 1.
This applies to paths on moving target sheets and to paths in their normal
fibres. The time-dependent caps only have to retain their attaching data. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}

/-- All normal fibres over the attaching circle, including the outer edge
of those fibres, lie in the actual target Stage-1 thickening. -/
theorem cdxAstra25_attaching_fibre_mem_stage1
    (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (D : SmoothCap4D ((S1.T k).stage.toThickened.basisB j))
    {v w : Euc 2} (hv : ‖v‖ = 1) (hw : ‖w‖ ≤ 1) :
    D.disc.extMap (euc2ProdToEuc4 (v,w)) ∈ (S1.T k).stage.toThickened.thickening := by
  let p : StandardHandle := (⟨v,mem_closedBall_zero_iff.mpr hv.le⟩,
    ⟨w,mem_closedBall_zero_iff.mpr hw⟩)
  let a : attachingRegion := ⟨p,mem_sphere_zero_iff_norm.mpr hv⟩
  exact (S1.T k).stage.toThickened.basisB_subset j
    ⟨a,((D.disc.extMap_eq p).trans (D.disc.agrees_boundary a)).symm⟩

/-- A tracked path from inside the B-disk to its exterior which avoids the
target stage must leave the normal unit disk at a base-circle crossing. -/
theorem cdxAstra25_pipe_exit_forces_normal_exit
    (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (D : ℝ → SmoothCap4D ((S1.T k).stage.toThickened.basisB j))
    (v w : ℝ → Euc 2) (hv : ContinuousOn v (Icc 0 1))
    (h0 : ‖v 0‖ < 1) (h1 : 1 ≤ ‖v 1‖)
    (hAvoid : ∀ t ∈ Icc (0 : ℝ) 1, (D t).disc.extMap (euc2ProdToEuc4 (v t,w t)) ∉
      (S1.T k).stage.toThickened.thickening) :
    ∃ t ∈ Icc (0 : ℝ) 1, ‖v t‖ = 1 ∧ 1 < ‖w t‖ := by
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hv.norm ⟨h0.le,h1⟩
  refine ⟨t,ht,he,lt_of_not_ge fun hn => ?_⟩
  exact hAvoid t ht (cdxAstra25_attaching_fibre_mem_stage1 k j (D t) he hn)

/-- An interior point of a legal source B-cap cannot be tracked across the
attaching circle on a target zero sheet. The source points and both cap
families may vary in time, and the two cap labels may coincide. -/
theorem cdxAstra25_moving_B_hit_cannot_exit_on_zeroSheet
    (sep : ℝ → Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (l : Qv.Q.S.κ) (i : Fin (S1.T l).stage.toThickened.genus)
    (hPar : ∀ t, S1.isParTorus l (i.cast ((sep t).hG_eq l)))
    (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (D : ℝ → SmoothCap4D ((S1.T k).stage.toThickened.basisB j))
    (u : ℝ → ClosedD2) (v : ℝ → Euc 2) (hv : ContinuousOn v (Icc 0 1))
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, (u t).1 ∈ OpenD2)
    (h0 : ‖v 0‖ < 1) (hTrack : ∀ t ∈ Icc (0 : ℝ) 1,
      ((sep t).C_parB l i (hPar t)).disc.core (u t) = (D t).zeroSheetPush (v t)) :
    ‖v 1‖ < 1 := by
  have hAvoid (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (D t).zeroSheetPush (v t) ∉ (S1.T k).stage.toThickened.thickening := by
    rw [← hTrack t ht]
    by_cases hlk : k = l
    · subst k
      exact fun hm => disjoint_left.mp ((sep t).hCpar_open_disj_ownStage1 l i (hPar t)).2
        ⟨u t,hu t ht,rfl⟩ hm
    · exact fun hm => disjoint_left.mp ((sep t).hCpar_clear_ext l i (hPar t)).2
        ⟨u t,rfl⟩ (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨k,hlk⟩,hm⟩)))
  by_contra! h1
  obtain ⟨_,_,_,hn⟩ := cdxAstra25_pipe_exit_forces_normal_exit k j D v (fun _ => 0) hv h0 h1 hAvoid
  norm_num at hn

/-- For the relative arc push-down, every boundary parameter would have to
belong to the exceptional set if the supporting open room avoids Stage 1.
In particular there can be no admissible boundary endpoint outside it. -/
theorem cdxAstra25_pushDown_room_requires_entire_boundary
    (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (D : SmoothCap4D ((S1.T k).stage.toThickened.basisB j))
    (B : Set (Euc 2)) (V : Set M) (hRoom : Disjoint V (extra05E_sub25_Zopen Qv S1))
    (hRoute : ∀ u ∈ ClosedD2, u ∉ B → D.zeroSheetPush u ∈ V) :
    (BoundaryS1 : Set (Euc 2)) ⊆ B := by
  intro v hv
  by_contra hbad
  have hBody := cdxAstra25_attaching_fibre_mem_stage1 k j D (mem_sphere_zero_iff_norm.mp hv)
    (show ‖(0 : Euc 2)‖ ≤ 1 by simp)
  exact disjoint_left.mp hRoom (hRoute v (sphere_subset_closedBall hv) hbad)
    (Or.inl (Or.inl (mem_iUnion.mpr ⟨k,hBody⟩)))

#print axioms cdxAstra25_attaching_fibre_mem_stage1
#print axioms cdxAstra25_pushDown_room_requires_entire_boundary
#print axioms cdxAstra25_pipe_exit_forces_normal_exit
#print axioms cdxAstra25_moving_B_hit_cannot_exit_on_zeroSheet
end Poincare4DModern.Core
