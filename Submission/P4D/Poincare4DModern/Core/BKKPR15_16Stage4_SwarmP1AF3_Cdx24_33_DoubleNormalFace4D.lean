import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_32_ActualFillExactBridge4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private lemma cdx24_torusThickInv_norm_coords {z : Euc4} (hz : z ∈ torusThickOpenDom) :
    ‖torusThickInvTheta z‖ = 1 ∧ ‖torusThickInvPhi z‖ = 1 ∧
    |torusThickInvV z 0| < 2 ∧ |torusThickInvV z 1| < 2 := by
  have hn1 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
  have hn2 : 0 < ‖(euc4ToEuc2Prod z).2‖ := by linarith [hz.2.2.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold torusThickInvTheta
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn1, inv_mul_cancel₀ hn1.ne']
  · unfold torusThickInvPhi
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn2, inv_mul_cancel₀ hn2.ne']
  · have hv0 : torusThickInvV z 0 = 4 * (‖(euc4ToEuc2Prod z).1‖ - 1) := by simp [torusThickInvV]
    rw [hv0]; exact abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2.1]⟩
  · have hv1 : torusThickInvV z 1 = 4 * (‖(euc4ToEuc2Prod z).2‖ - 1) := by simp [torusThickInvV]
    rw [hv1]; exact abs_lt.mpr ⟨by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩

lemma cdx24_modelTorusInt_isOpen : IsOpen modelPuncturedTorus4DInt := by
  have hEq : modelPuncturedTorus4DInt =
      (torusThickOpenDom ∩ {z : Euc4 | (1 / 16 : ℝ) <
        ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}) ∩
      (torusThickOpenDom ∩ {z : Euc4 | ‖torusThickInvV z‖ < 1}) := by
    ext z; constructor
    · rintro ⟨⟨⟨θ, φ⟩, v⟩, ⟨h1, h2⟩, rfl⟩
      have hinv := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
        (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
      have hdom := torusThickMap_mem_openDom (mem_sphere_zero_iff_norm.mp θ.2)
        (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
      refine ⟨⟨hdom, ?_⟩, ⟨hdom, ?_⟩⟩
      · change (1 / 16 : ℝ) < ‖torusThickInvTheta (torusThickMap θ.1 φ.1 v.1) - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi (torusThickMap θ.1 φ.1 v.1) - torusBaseE0‖ ^ 2
        rw [hinv.1, hinv.2.1]; exact h1
      · change ‖torusThickInvV (torusThickMap θ.1 φ.1 v.1)‖ < 1
        rw [hinv.2.2]; exact mem_ball_zero_iff.mp h2
    · rintro ⟨⟨hz, h1⟩, ⟨_, h2⟩⟩
      have hc := cdx24_torusThickInv_norm_coords hz
      refine ⟨((⟨torusThickInvTheta z, mem_sphere_zero_iff_norm.mpr hc.1⟩,
        ⟨torusThickInvPhi z, mem_sphere_zero_iff_norm.mpr hc.2.1⟩),
        ⟨torusThickInvV z, mem_closedBall_zero_iff.mpr h2.le⟩),
        ⟨h1, mem_ball_zero_iff.mpr h2⟩, torusThickMap_rightInverse hz⟩
  rw [hEq]
  have hinv_c := contDiffOn_torusThickInv.continuousOn
  have hθ_c : ContinuousOn torusThickInvTheta torusThickOpenDom := continuous_fst.comp_continuousOn hinv_c
  have hφ_c : ContinuousOn torusThickInvPhi torusThickOpenDom :=
    (continuous_fst.comp continuous_snd).comp_continuousOn hinv_c
  have hv_c : ContinuousOn torusThickInvV torusThickOpenDom :=
    (continuous_snd.comp continuous_snd).comp_continuousOn hinv_c
  have hfun1 : ContinuousOn (fun z => ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
      ‖torusThickInvPhi z - torusBaseE0‖ ^ 2) torusThickOpenDom :=
    ((hθ_c.sub continuousOn_const).norm.pow 2).add ((hφ_c.sub continuousOn_const).norm.pow 2)
  exact (hfun1.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Ioi).inter
    (hv_c.norm.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Iio)

lemma cdx24_modelTorusInt_sub : modelPuncturedTorus4DInt ⊆ modelPuncturedTorus4D := by
  rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hθφ, _⟩, rfl⟩
  exact ⟨((θ, φ), v), ⟨(show (1/16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 from (show (1/16 : ℝ) < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 from hθφ).le), Set.mem_univ _⟩, rfl⟩

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- A strict retained-base point is interior to the actual retained base by the
native regular chart. No auxiliary chosen closed-local-fill chart is necessary. -/
theorem cdx24_strictRetained_mem_interior
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (p : StandardHandle)
    (hu : ‖(p.1 : Euc 2)‖ < 1) (hv : (p.2 : Euc 2) ∈ OpenD2)
    (hret : ∀ j, (S1.δ l).1 j < ‖(p.1 : Euc 2) - (S1.C l).u j‖) :
    (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) ∈ interior (S1.B.swarmRetainedBase S1.ρ l) := by
  let A : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧
      ‖(euc4ToEuc2Prod z).2‖ < 1 ∧
      ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖(euc4ToEuc2Prod z).1 - (S1.C l).u j‖}
  have hA_open : IsOpen A := by
    let U : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1}
    let V : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ < 1}
    let R : Fin (S1.C l).g → Set Euc4 := fun j =>
      {z : Euc4 | (S1.δ l).1 j < ‖(euc4ToEuc2Prod z).1 - (S1.C l).u j‖}
    have hU : IsOpen U := isOpen_lt euc4FstCLM.continuous.norm continuous_const
    have hV : IsOpen V := isOpen_lt euc4SndCLM.continuous.norm continuous_const
    have hR : IsOpen (⋂ j, R j) := isOpen_iInter_of_finite fun j =>
      isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm
    have he : A = U ∩ (V ∩ ⋂ j, R j) := by ext z; simp [A, U, V, R]
    rw [he]; exact hU.inter (hV.inter hR)
  have hA_sub : A ⊆ handleToEuc4 ''
        {q : StandardHandle | ∀ j, (S1.δ l).1 j ≤ ‖(q.1 : Euc 2) - (S1.C l).u j‖} := by
    intro z hz
    let q : StandardHandle :=
      (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.1.le⟩,
       ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2.1.le⟩)
    refine ⟨q, fun j => (hz.2.2 j).le, ?_⟩
    ext i; fin_cases i <;> rfl
  have hOK := (S1.B.base l).chartOK (S1.ρ l)
  have hOpen := s24c_isOpen_image_of_bij_fderiv hOK.1 hOK.2.1 hOK.2.2.1
    hA_open (hA_sub.trans hOK.2.2.2.1)
  have hp : handleToEuc4 p ∈ A := by
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).1‖ < 1 ∧
      ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).2‖ < 1 ∧ _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact ⟨hu, mem_ball_zero_iff.mp hv, by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hret⟩
  exact mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (hOpen.mem_nhds ⟨_, hp, rfl⟩) (Set.image_mono hA_sub))

/-- The core/private corner point is interior to the retained base, for every
native S1. This is independent of the extra obstacle and of the type of all punctures. -/
theorem cdx24_privateHit_interior_retained
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ) :
    Qv.Q.q l ∈ interior (S1.B.swarmRetainedBase S1.ρ l) := by
  obtain ⟨x, hx, _, hroom, hgap, _⟩ := S1.B.swarm_private_hit_retained S1.ρ l
  let p : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hp := cdx24_strictRetained_mem_interior S1 l p
    (hroom.trans ((Qv.Q.bandStart_lt_half l).trans (by norm_num)))
    (mem_ball_self zero_lt_one) hgap
  rw [show (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) = Qv.Q.q l from
    (S1.B.swarmF_core_eq S1.ρ l x).trans hx] at hp
  exact hp

lemma cdx24_strictTorus_mem_interior
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (θ φ : BoundaryS1) (v : ClosedD2)
    (hQ : (1 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2)
    (hv : (v : Euc 2) ∈ OpenD2) :
    (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∈
      interior ((S1.t l).torusMap j '' modelPuncturedTorus4D) := by
  have hopen := s24c_isOpen_image_of_bij_fderiv ((S1.t l).htor_open j) ((S1.t l).htor_cd j)
    ((S1.t l).htor_bij j) cdx24_modelTorusInt_isOpen
    (cdx24_modelTorusInt_sub.trans ((S1.t l).htor_dom j))
  have hz : torusThickMap θ.1 φ.1 v.1 ∈ modelPuncturedTorus4DInt :=
    ⟨((θ, φ), v), ⟨hQ, hv⟩, rfl⟩
  exact mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (hopen.mem_nhds ⟨_, hz, rfl⟩) (Set.image_mono cdx24_modelTorusInt_sub))

/-- Distinct actual tori cannot contact the closed local ball at a point in
the strict angular and strict normal interior of their own chart. The
exceptional contacts are further narrowed beyond the one-sided face condition. -/
theorem cdx24_localBall_disj_strictTorusInterior
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (i : Fin (S1.C l).g) (hn : ¬ S1.isParTorus l i)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (hne : (⟨l,i⟩ : Σ m : Qv.Q.S.κ, Fin (S1.C m).g) ≠ ⟨k,j⟩) :
    Disjoint (s24cPunctureClosedBall S1 l i)
      (interior ((S1.t k).torusMap j '' modelPuncturedTorus4D)) := by
  apply cdx24_closedLocal_disj_interior_of_open_disj
  by_cases hk : k = l
  · subst k
    have hij : j ≠ i := fun h => hne (by subst j; rfl)
    cases he : S1.kind l i with
    | parallelTorus => exact False.elim (hn (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, he]))
    | localFill _ _ _ _ hOther _ _ _ =>
      exact hOther j hij
  · have hF := S1.localFill_disj_foreign_stage1 l k (Ne.symm hk) i
    cases he : S1.kind l i with
    | parallelTorus => exact False.elim (hn (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, he]))
    | localFill =>
      rw [he] at hF
      exact hF.mono_right ((subset_iUnion (fun j => (S1.t k).torusMap j '' modelPuncturedTorus4D) j).trans
        Set.subset_union_right)

theorem cdx24_localBall_contact_parallel_strictAngle_normalBoundary
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (i : Fin (S1.C l).g) (hn : ¬ S1.isParTorus l i)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hp : S1.isParTorus k j)
    (θ φ : BoundaryS1) (v : ClosedD2)
    (hQ : (1 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2)
    (hit : (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v.1) ∈ s24cPunctureClosedBall S1 l i) :
    ‖(v : Euc 2)‖ = 1 := by
  have hne : (⟨l,i⟩ : Σ m : Qv.Q.S.κ, Fin (S1.C m).g) ≠ ⟨k,j⟩ := by
    intro he
    have hk : l = k := congrArg Sigma.fst he
    subst k
    have hj : i = j := eq_of_heq (Sigma.mk.inj he).2
    subst j; exact hn hp
  refine le_antisymm (mem_closedBall_zero_iff.mp v.2) (le_of_not_gt fun hv => ?_)
  exact Set.disjoint_left.mp (cdx24_localBall_disj_strictTorusInterior S1 l i hn k j hne) hit
    (cdx24_strictTorus_mem_interior S1 k j θ φ v hQ (mem_ball_zero_iff.mpr hv))

/-- The analogous two-normal-face condition for strict retained-base points. -/
theorem cdx24_localBall_contact_strictRetained_normalBoundary
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (i : Fin (S1.C l).g) (hn : ¬ S1.isParTorus l i)
    (k : Qv.Q.S.κ) (p : StandardHandle)
    (hu : ‖(p.1 : Euc 2)‖ < 1)
    (hret : ∀ j, (S1.δ k).1 j < ‖(p.1 : Euc 2) - (S1.C k).u j‖)
    (hit : (S1.B.base k).F (S1.ρ k) (handleToEuc4 p) ∈ s24cPunctureClosedBall S1 l i) :
    ‖(p.2 : Euc 2)‖ = 1 := by
  have hD : Disjoint (cdx24LocalOpenBall S1 l i) (S1.B.swarmRetainedBase S1.ρ k) := by
    by_cases hk : k = l
    · subst k
      cases he : S1.kind l i with
      | parallelTorus => exact False.elim (hn (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, he]))
      | localFill _ _ _ hr _ _ _ _ => exact hr
    · have h := S1.localFill_disj_foreign_stage1 l k (Ne.symm hk) i
      cases he : S1.kind l i with
      | parallelTorus => exact False.elim (hn (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, he]))
      | localFill =>
        rw [he] at h; exact h.mono_right Set.subset_union_left
  refine le_antisymm (mem_closedBall_zero_iff.mp p.2.2) (le_of_not_gt fun hv => ?_)
  exact Set.disjoint_left.mp (cdx24_closedLocal_disj_interior_of_open_disj S1 l i hD) hit
    (cdx24_strictRetained_mem_interior S1 k p hu (mem_ball_zero_iff.mpr hv) hret)

end
#print axioms cdx24_modelTorusInt_isOpen
#print axioms cdx24_modelTorusInt_sub
#print axioms cdx24_strictRetained_mem_interior
#print axioms cdx24_privateHit_interior_retained
#print axioms cdx24_strictTorus_mem_interior
#print axioms cdx24_localBall_disj_strictTorusInterior
#print axioms cdx24_localBall_contact_parallel_strictAngle_normalBoundary
#print axioms cdx24_localBall_contact_strictRetained_normalBoundary
end Poincare4DModern.Core
