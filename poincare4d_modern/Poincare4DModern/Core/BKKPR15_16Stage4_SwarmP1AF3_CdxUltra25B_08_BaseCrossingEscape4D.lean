import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46C_RobustBBRepairObstruction4D

/-!
# Quantitative escape from a transverse base-meridian collision

An admissible parallel B cap must avoid BOTH the A base core and the
entire exact B dual core. Thus simply taking ever thinner parallel
copies of a colliding B base meridian cannot produce a new separating
witness. The obstruction allows arbitrary continuous deformations
of the copy, and simultaneously small changes to the opposing
base meridian. No fixed-carrier or fixed-framing assumption is needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Abstract

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

/-- A transverse cap intersection forces a positive metric excursion
in at least one of two disjoint replacement cores. The replacement may
be any continuous disk, without carrier or collar containment. -/
theorem cdxUltra25B_disjoint_replacements_force_escape
    {K : Set M} {b₁ b₂ : FramedDiskBoundary M K}
    (C₁ : SmoothCap4D b₁) (C₂ : SmoothCap4D b₂)
    (x y : ClosedD2)
    (hx : (x : Euc2) ∈ OpenD2) (hy : (y : Euc2) ∈ OpenD2)
    (hEq : C₁.disc.core x = C₂.disc.core y)
    (htr : IsManifoldTransverseAt 4 (discCoreMap4D C₁.disc)
      (discCoreMap4D C₂.disc) x.1 y.1) :
    ∃ ε > 0, ∀ f g : C(ClosedD2,M),
      Disjoint (Set.range f) (Set.range g) →
      (∃ u, ε ≤ dist (C₁.disc.core u) (f u)) ∨
      (∃ v, ε ≤ dist (C₂.disc.core v) (g v)) := by
  obtain ⟨ε,hε,hStable⟩ :=
    cdxUltra25_transverse_caps_local_repair_hits C₁ C₂ x y
      (hV := Metric.isOpen_ball) (hW := Metric.isOpen_ball)
      Subset.rfl Subset.rfl hx hy hEq htr
  refine ⟨ε,hε,?_⟩
  intro f g hDisj
  by_contra! hNear
  obtain ⟨u,v,_,_,he⟩ := hStable f g hNear.1 hNear.2
  exact Set.disjoint_left.mp hDisj ⟨u,rfl⟩ ⟨v,he.symm⟩

end Abstract

section Actual

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- Undo the norm-preserving puncture parametrization of a parallel cap
before comparing it to the parent meridian disk. -/
def cdxUltra25B_unpunctureDisk (u : ClosedD2) : ClosedD2 :=
  ⟨swarmPuncDiskDiffeo2D.toEquiv.symm u.1, by
    have he := norm_swarmPuncDiskDiffeo2D (swarmPuncDiskDiffeo2D.toEquiv.symm u.1)
    rw [Equiv.apply_symm_apply] at he
    exact mem_closedBall_zero_iff.mpr (he.symm.trans_le (mem_closedBall_zero_iff.mp u.2))⟩

theorem cdxUltra25B_unpunctureDisk_continuous : Continuous cdxUltra25B_unpunctureDisk :=
  (swarmPuncDiskDiffeo2D.contDiff_invFun.continuous.comp continuous_subtype_val).subtype_mk _

/-- Every genuine parallel B core is disjoint not only from its own B
dual but from every base A and B meridian core. This follows directly
from the unchanged separator seam. -/
theorem cdxUltra25B_parallelB_disj_base_cores
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (k m : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (sep.hG_eq k))) :
    Disjoint (Set.range (sep.C_parB k j h).disc.core) (Set.range (sep.M_A1 m).disc.core) ∧
    Disjoint (Set.range (sep.C_parB k j h).disc.core) (Set.range (sep.M_B1 m).disc.core) := by
  have H := (sep.hCpar_disj_M1 m k j h).2
  exact ⟨H.mono_right Set.subset_union_left,
    H.mono_right (Set.subset_union_right.trans Set.subset_union_right)⟩

/-- A genuine base A/B intersection forces a positive excursion in
any separated B parallel copy of the B base, or in the obstructing
base A core. The second separator may be completely different. -/
theorem cdxUltra25B_AB_base_crossing_escape
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (k m : Qv.Q.S.κ) (u v : ClosedD2)
    (hHit : (sep.M_A1 m).disc.core v = (sep.M_B1 k).disc.core u) :
    ∃ ε > 0, ∀ (sep' : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
      (k' : Qv.Q.S.κ) (j' : Fin (S1.T k').stage.toThickened.genus)
      (h' : S1.isParTorus k' (j'.cast (sep'.hG_eq k'))),
      (∃ w, ε ≤ dist ((sep.M_A1 m).disc.core w) ((sep'.M_A1 m).disc.core w)) ∨
      (∃ w, ε ≤ dist ((sep.M_B1 k).disc.core w)
        ((sep'.C_parB k' j' h').disc.core (cdxUltra25B_unpunctureDisk w))) := by
  have hne : ((m,false),v) ≠ ((k,true),u) := by
    intro h
    have hBool := congrArg (fun p : (Qv.Q.S.κ × Bool) × ClosedD2 => p.1.2) h
    simp at hBool
  have ⟨hv,hu⟩ := sep.hM1_hit_inner m k false v u hne hHit
  have htr := sep.hM1_hit_transv m k false v u hne hHit
  obtain ⟨ε,hε,hEscape⟩ := cdxUltra25B_disjoint_replacements_force_escape
    (sep.M_A1 m) (sep.M_B1 k) v u
    (mem_ball_zero_iff.mpr (hv.trans (by norm_num)))
    (mem_ball_zero_iff.mpr (hu.trans (by norm_num))) hHit htr
  refine ⟨ε,hε,?_⟩
  intro sep' k' j' h'
  let f : C(ClosedD2,M) := (sep'.M_A1 m).disc.core
  let g : C(ClosedD2,M) := ⟨fun w => (sep'.C_parB k' j' h').disc.core (cdxUltra25B_unpunctureDisk w),
    (sep'.C_parB k' j' h').disc.core.continuous.comp cdxUltra25B_unpunctureDisk_continuous⟩
  have hDisj : Disjoint (Set.range f) (Set.range g) :=
    ((cdxUltra25B_parallelB_disj_base_cores sep' k' m j' h').1.symm).mono_right
      (by rintro _ ⟨w,rfl⟩; exact ⟨cdxUltra25B_unpunctureDisk w,rfl⟩)
  exact hEscape f g hDisj

/-- The analogous escape theorem for a true B/B base collision,
including distinct parameter points on the same B meridian.
When the opposing base B core is kept literally fixed,
the positive excursion must occur on the replacement parallel B cap. -/
theorem cdxUltra25B_BB_base_crossing_escape
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (k m : Qv.Q.S.κ) (u v : ClosedD2)
    (hne : (m,v) ≠ (k,u))
    (hHit : (sep.M_B1 m).disc.core v = (sep.M_B1 k).disc.core u) :
    ∃ ε > 0, ∀ (sep' : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
      (k' : Qv.Q.S.κ) (j' : Fin (S1.T k').stage.toThickened.genus)
      (h' : S1.isParTorus k' (j'.cast (sep'.hG_eq k'))),
      (∃ w, ε ≤ dist ((sep.M_B1 m).disc.core w) ((sep'.M_B1 m).disc.core w)) ∨
      (∃ w, ε ≤ dist ((sep.M_B1 k).disc.core w)
        ((sep'.C_parB k' j' h').disc.core (cdxUltra25B_unpunctureDisk w))) := by
  have hn : ((m,true),v) ≠ ((k,true),u) := by
    intro h
    exact hne (congrArg (fun p : (Qv.Q.S.κ × Bool) × ClosedD2 => (p.1.1,p.2)) h)
  have ⟨hv,hu⟩ := sep.hM1_hit_inner m k true v u hn hHit
  have htr := sep.hM1_hit_transv m k true v u hn hHit
  obtain ⟨ε,hε,hEscape⟩ := cdxUltra25B_disjoint_replacements_force_escape
    (sep.M_B1 m) (sep.M_B1 k) v u
    (mem_ball_zero_iff.mpr (hv.trans (by norm_num)))
    (mem_ball_zero_iff.mpr (hu.trans (by norm_num))) hHit htr
  refine ⟨ε,hε,?_⟩
  intro sep' k' j' h'
  let f : C(ClosedD2,M) := (sep'.M_B1 m).disc.core
  let g : C(ClosedD2,M) := ⟨fun w => (sep'.C_parB k' j' h').disc.core (cdxUltra25B_unpunctureDisk w),
    (sep'.C_parB k' j' h').disc.core.continuous.comp cdxUltra25B_unpunctureDisk_continuous⟩
  have hDisj : Disjoint (Set.range f) (Set.range g) :=
    ((cdxUltra25B_parallelB_disj_base_cores sep' k' m j' h').2.symm).mono_right
      (by rintro _ ⟨w,rfl⟩; exact ⟨cdxUltra25B_unpunctureDisk w,rfl⟩)
  exact hEscape f g hDisj

/-- Fixed-base specialisation: every repair of a parallel B cap
that holds its obstructing base B meridian fixed, including the
relative replacement path, must leave a positive metric neighborhood
of the colliding base copy. -/
theorem cdxUltra25B_BB_fixed_base_parallel_escape
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (k m : Qv.Q.S.κ) (u v : ClosedD2)
    (hne : (m,v) ≠ (k,u))
    (hHit : (sep.M_B1 m).disc.core v = (sep.M_B1 k).disc.core u) :
    ∃ ε > 0, ∀ (sep' : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
      (k' : Qv.Q.S.κ) (j' : Fin (S1.T k').stage.toThickened.genus)
      (h' : S1.isParTorus k' (j'.cast (sep'.hG_eq k'))),
      sep'.M_B1 m = sep.M_B1 m →
      ∃ w, ε ≤ dist ((sep.M_B1 k).disc.core w)
        ((sep'.C_parB k' j' h').disc.core (cdxUltra25B_unpunctureDisk w)) := by
  obtain ⟨ε,hε,H⟩ := cdxUltra25B_BB_base_crossing_escape sep k m u v hne hHit
  refine ⟨ε,hε,?_⟩
  intro sep' k' j' h' hem
  rcases H sep' k' j' h' with ⟨w,hw⟩ | hFar
  · rw [hem,dist_self] at hw
    exact (not_le_of_gt hε hw).elim
  · exact hFar

end Actual

#print axioms cdxUltra25B_disjoint_replacements_force_escape
#print axioms cdxUltra25B_unpunctureDisk
#print axioms cdxUltra25B_unpunctureDisk_continuous
#print axioms cdxUltra25B_parallelB_disj_base_cores
#print axioms cdxUltra25B_AB_base_crossing_escape
#print axioms cdxUltra25B_BB_base_crossing_escape
#print axioms cdxUltra25B_BB_fixed_base_parallel_escape
end Poincare4DModern.Core
