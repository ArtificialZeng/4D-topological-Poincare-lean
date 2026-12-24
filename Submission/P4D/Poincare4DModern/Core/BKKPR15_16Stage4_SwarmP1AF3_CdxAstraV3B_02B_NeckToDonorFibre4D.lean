import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02A_RawExteriorBaseAnnulus4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_03B_CloseHP1A_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_02_AnnulusSeam4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Transport of a normal meridian from an actual halfway-neck chart to
a prescribed strictly retained fibre in the same Stage-1 base. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- The parametrized circle on the neck side agrees with the raw
retained-base circle for normals outside the unit disk. The annulus is
a full-dimensional regular thickening in the complement of every
Stage-1 body. The entry point can be taken on any incoming radial ray. -/
theorem cdxAstraV3B_halfway_neck_to_retained_fibre
    (H : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hp : S1.isParTorus k j)
    (θ : BoundaryS1) (z : Euc2) (hz : ‖z‖ < 1/2)
    (hzc : ∀ i, (S1.δ k).1 i < ‖z-(S1.C k).u i‖)
    {Z : Set M} (hZ : IsClosed Z) (hClear : Disjoint (S1.B.swarmRetainedBase S1.ρ k) Z) :
    ∃ (t R : ℝ) (A : Cdx25B2RegularAnnulus M), 1/4-1/1024 < t ∧ t < 1/4 ∧
      1 < R ∧ R < 9/8 ∧
      (∀ u : BoundaryS1, A.F (euc2ProdToEuc4 (u.1,0)) =
        (S1.t k).torusMap j (torusChordMap (euc2ProdToEuc4 (t • θ.1,R • u.1)))) ∧
      (∀ u : BoundaryS1, A.F (euc2ProdToEuc4 ((3/2:ℝ) • u.1,0)) =
        (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (z,R • u.1))) ∧
      Disjoint (A.F '' cdx25B_annulus) (Z ∪ ⋃ l, (S1.T l).stage.toThickened.thickening) := by
  classical
  obtain ⟨b,hb⟩ := H.outer_collar_eq k j hp
  let v := tgReflX2D b θ.1
  have hv : ‖v‖ = 1 := (tgReflX2D_norm _ _).trans (norm_eq_one_of_boundaryS1 _)
  let c := (S1.C k).u j
  let d := (S1.δ k).1 j
  have hd : 0 < d := (S1.C k).size_pos (S1.δ k) j
  let a (t : ℝ) := c + (d*(3-8*t)) • v
  have ha : Continuous a := continuous_const.add
    ((continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))).smul continuous_const)
  have hdist (t : ℝ) (ht : t ≤ 3/8) : ‖a t - c‖ = d*(3-8*t) := by
    simp only [a,add_sub_cancel_left,norm_smul,hv,mul_one]
    exact Real.norm_of_nonneg (mul_nonneg hd.le (by linarith))
  have hmid : ‖a (1/4) - c‖ = d := by rw [hdist _ (by norm_num)]; ring
  have hmidnorm : ‖a (1/4)‖ < 1/2 := by
    have ht := norm_add_le (a (1/4) - c) c
    rw [sub_add_cancel,hmid] at ht
    linarith [(S1.C k).size_half (S1.δ k) j]
  have hother (i : Fin (S1.C k).g) (hne : i ≠ j) :
      (S1.δ k).1 i < ‖a (1/4) - (S1.C k).u i‖ := by
    have ht := norm_sub_le_norm_sub_add_norm_sub c (a (1/4)) ((S1.C k).u i)
    rw [norm_sub_rev c (a (1/4)),hmid] at ht
    have hg := (S1.C k).size_gap (S1.δ k) hne.symm
    change d + _ < ‖c-_‖ at hg
    linarith
  have hmne : a (1/4) ≠ z := by
    intro h
    rw [h] at hmid
    exact (ne_of_gt (hzc j)) hmid
  let V : Set ℝ := {t | 1/4-1/1024 < t} ∩ {t | ‖a t‖ < 1/2} ∩
    {t | a t ≠ z} ∩ ⋂ i : {i : Fin (S1.C k).g // i ≠ j},
      {t | (S1.δ k).1 i.1 < ‖a t-(S1.C k).u i.1‖}
  have hVo : IsOpen V :=
    (((isOpen_lt continuous_const continuous_id).inter (isOpen_lt ha.norm continuous_const)).inter
      (isOpen_ne.preimage ha)).inter
        (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (ha.sub continuous_const).norm)
  have hm : (1/4:ℝ) ∈ V :=
    ⟨⟨⟨by norm_num,hmidnorm⟩,hmne⟩,mem_iInter.mpr fun i => hother i.1 i.2⟩
  obtain ⟨e,he,hball⟩ := Metric.isOpen_iff.mp hVo _ hm
  let t := 1/4-e/2
  have htv : t ∈ V := hball (by rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (by dsimp [t]; linarith)]; dsimp [t]; linarith)
  have ht : t < 1/4 := by dsimp [t]; linarith
  have ht0 : 0 < t := (by norm_num : (0:ℝ) < 1/4-1/1024).trans htv.1.1.1
  have hca (i : Fin (S1.C k).g) : (S1.δ k).1 i < ‖a t - (S1.C k).u i‖ := by
    by_cases hij : i = j
    · subst i
      rw [show (S1.C k).u j = c from rfl,hdist _ (by linarith)]
      change d < d*(3-8*t)
      nlinarith [mul_lt_mul_of_pos_left ht hd]
    · exact (mem_iInter.mp htv.2 ⟨i,hij⟩)
  obtain ⟨R,U,F,hR,hR',hU,hsub,hcd,hbij,hinj,hIn,hOut,hdisj⟩ :=
    cdxAstraV3B_raw_base_annulus S1 (1/8) (by norm_num) htv.1.2 htv.1.1.2 hz hca hzc hZ hClear
  have hR9 : R < 9/8 := by linarith
  refine ⟨t,R,⟨U,F,hU,hsub,hcd,hbij,hinj⟩,htv.1.1.1,ht,hR,hR9,?_,hOut,hdisj⟩
  intro u
  have hq : ‖t • θ.1‖ = t := by rw [norm_smul,Real.norm_of_nonneg ht0.le,norm_eq_one_of_boundaryS1,mul_one]
  have hEq := hb (t • θ.1) (R • u.1) (by rw [hq]; exact htv.1.1.1) (by rw [hq]; linarith)
    (by rw [norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ R),norm_eq_one_of_boundaryS1,mul_one]; exact hR9)
  rw [hEq]
  have hu : (S1.C k).u j + (S1.δ k).1 j • swarmNeckU b (t • θ.1) = a t := by
    unfold swarmNeckU
    rw [hq,smul_smul,mul_assoc,inv_mul_cancel₀ ht0.ne',mul_one,map_smul,smul_smul]
  rw [hu]
  exact hIn u

#print axioms cdxAstraV3B_halfway_neck_to_retained_fibre
end Poincare4DModern.Core
