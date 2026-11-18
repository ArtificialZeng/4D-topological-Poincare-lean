import B7CylinderStageConsumer
import B7CylinderTie

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function
open DifferentialGeometry.Topology unitInterval
namespace Poincare4D.B7ParentTie

open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open B7CylinderRim (N N_pos)
open BlockSpineConstruction (localCoordinates)

abbrev gap : ℝ := BoundaryPeriodicLocal.gap

def clampTurn (x : ℝ) : ℝ := min 1 (max 0 ((gap-x)/(2*gap)))

def score (z : Ambient) : ℝ := clampTurn (‖z.1‖-‖z.2‖)

theorem gap_pos : 0 < gap := BoundaryPeriodicLocal.gap_pos

theorem continuous_score : Continuous score := by
  unfold score clampTurn
  fun_prop

theorem clampTurn_zero {x : ℝ} (hx : gap ≤ x) : clampTurn x = 0 := by
  rw [clampTurn,max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (mul_nonneg (by norm_num) gap_pos.le)),min_eq_right zero_le_one]

theorem clampTurn_one {x : ℝ} (hx : x ≤ -gap) : clampTurn x = 1 := by
  have hd : 0 < 2*gap := mul_pos (by norm_num) gap_pos
  exact min_eq_left (le_trans ((le_div_iff₀ hd).2 (by linarith)) (le_max_right _ _))

theorem score_half_iff (z : Ambient) : score z = 1/2 ↔ ‖z.1‖ = ‖z.2‖ := by
  have hd : 0 < 2*gap := mul_pos (by norm_num) gap_pos
  unfold score clampTurn
  constructor
  · intro h
    by_cases h₀ : 0 ≤ (gap-(‖z.1‖-‖z.2‖))/(2*gap)
    · rw [max_eq_right h₀] at h
      have he : (gap-(‖z.1‖-‖z.2‖))/(2*gap) = 1/2 := by
        by_cases h₁ : (gap-(‖z.1‖-‖z.2‖))/(2*gap) ≤ 1
        · rwa [min_eq_right h₁] at h
        · rw [min_eq_left (le_of_lt (lt_of_not_ge h₁))] at h
          norm_num at h
      apply (div_eq_iff hd.ne').mp at he
      linarith
    · rw [max_eq_left (le_of_lt (lt_of_not_ge h₀)),min_eq_right zero_le_one] at h
      norm_num at h
  · intro h
    have he : (gap-(‖z.1‖-‖z.2‖))/(2*gap) = 1/2 := by
      apply (div_eq_iff hd.ne').2
      linarith
    rw [he,max_eq_right (by norm_num),min_eq_right (by norm_num)]

theorem score_bounds (z : Ambient) : score z ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem coe_half_ne_zero : ((1/2:ℝ) : loopCircle) ≠ 0 := by
  intro h
  have he : (1/2:ℝ) = 0 :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ)) (a := 0) (by norm_num) (by norm_num)).mp
      (by simpa using h)
  norm_num at he

theorem coe_score_eq_half (z : Ambient) :
    (score z : loopCircle) = ((1/2:ℝ) : loopCircle) ↔ ‖z.1‖ = ‖z.2‖ := by
  have hb := score_bounds z
  by_cases h : score z = 1
  · have hne : (score z : loopCircle) ≠ ((1/2:ℝ) : loopCircle) := by
      rw [h,AddCircle.coe_period]
      exact coe_half_ne_zero.symm
    exact iff_of_false hne (fun he => by have := (score_half_iff z).2 he; linarith)
  · rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ)) (a := 0)
      ⟨hb.1,by simpa only [zero_add] using lt_of_le_of_ne hb.2 h⟩ (by norm_num)]
    exact score_half_iff z

variable {n : ℕ} {sign : Fin n → Bool}

def projectionRep (k : Fin n) : FiniteKinkPlumbing.LocalPatches sign ⊕ FiniteKinkPorts.Outside n → loopCircle :=
  Sum.elim (fun p => if p.1 = k then (score (localCoordinates (sign p.1) p.2 : Ambient) : loopCircle) else 0)
    (fun _ => 0)

theorem score_port (s : Bool) (a : GlobalSelfPlumbing.Ports) :
    (score (localCoordinates s (GlobalSelfPlumbing.localPorts s a) : Ambient) : loopCircle) = 0 := by
  obtain ⟨j,z,w⟩ := a
  have hz := mem_sphere_zero_iff_norm.mp z.property
  have hw := mem_closedBall_zero_iff.mp w.property
  have he : (localCoordinates s (GlobalSelfPlumbing.localPorts s (j,z,w)) : Ambient) =
      if j then KinkyPlumbing.signedSwap s ((z : ℂ),(w : ℂ)) else ((z : ℂ),(w : ℂ)) :=
    GlobalPlumbingCore.localPorts_realization s (j,z,w)
  cases j
  · rw [he]
    change (clampTurn (‖(z:ℂ)‖-‖(w:ℂ)‖) : loopCircle) = 0
    rw [clampTurn_zero (by unfold gap BoundaryPeriodicLocal.gap; linarith),AddCircle.coe_zero]
  · rw [he]
    simp only [ite_true, KinkyPlumbing.signedSwap_apply]
    change (clampTurn (‖KinkyPlumbing.planeTwist s (w:ℂ)‖-‖KinkyPlumbing.planeTwist s (z:ℂ)‖) : loopCircle) = 0
    rw [KinkyPlumbing.norm_planeTwist,KinkyPlumbing.norm_planeTwist,
      clampTurn_one (by unfold gap BoundaryPeriodicLocal.gap; linarith),AddCircle.coe_period]

theorem projectionRep_rel (k : Fin n)
    (p q : FiniteKinkPlumbing.LocalPatches sign ⊕ FiniteKinkPorts.Outside n)
    (h : adjunctionRel (FiniteKinkPlumbing.localPorts sign) FiniteKinkPorts.outsidePort p q) :
    projectionRep (sign := sign) k p = projectionRep (sign := sign) k q := by
  rcases h with ⟨a,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  all_goals
    simp [projectionRep,FiniteKinkPlumbing.localPorts,score_port]

/-- On the selected plumbing, count passage between its two actual end
ports. The outside piece and all other plumbings map to zero. -/
def projection (sign : Fin n → Bool) (k : Fin n) : C(FiniteKinkPlumbing.Space sign,loopCircle) :=
  ⟨Quot.lift (projectionRep (sign := sign) k) (projectionRep_rel k),by
    apply continuous_adjunction_lift _ _ (projectionRep_rel k)
    apply Continuous.sumElim
    · apply continuous_sigma
      intro j
      by_cases h : j = k
      · subst j
        simp only [ite_true]
        apply (show Continuous (fun z : ℝ => (z : loopCircle)) from continuous_quot_mk).comp
        exact continuous_score.comp (continuous_subtype_val.comp (localCoordinates (sign k)).continuous)
      · simpa only [projectionRep,Sum.elim_inl,h,ite_false] using
          (continuous_const : Continuous (fun _ : GlobalSelfPlumbing.LocalPatch (sign j) => (0:loopCircle)))
    · exact continuous_const⟩

theorem projection_local (k j : Fin n) (p : GlobalSelfPlumbing.LocalPatch (sign j)) :
    projection sign k (FiniteKinkPlumbing.localInclusion sign j p) =
      if j = k then (score (localCoordinates (sign j) p : Ambient) : loopCircle) else 0 := rfl

theorem projection_outside (k : Fin n) (o : FiniteKinkPorts.Outside n) :
    projection sign k (FiniteKinkPlumbing.outsideInclusion sign o) = 0 := rfl

theorem projection_half (k : Fin n) {p : FiniteKinkPlumbing.Space sign}
    (hp : projection sign k p = ((1/2:ℝ) : loopCircle)) :
    ∃ u : GlobalSelfPlumbing.LocalPatch (sign k),
      p = FiniteKinkPlumbing.localInclusion sign k u ∧
      ‖(localCoordinates (sign k) u : Ambient).1‖ = ‖(localCoordinates (sign k) u : Ambient).2‖ := by
  have hcover : p ∈ range (FiniteKinkPlumbing.localsInclusion sign) ∪
      range (FiniteKinkPlumbing.outsideInclusion sign) :=
    FiniteKinkPlumbing.inclusions_cover sign ▸ mem_univ p
  rcases hcover with ⟨⟨j,u⟩,rfl⟩ | ⟨o,rfl⟩
  · change projection sign k (FiniteKinkPlumbing.localInclusion sign j u) = _ at hp
    rw [projection_local] at hp
    split_ifs at hp with h
    · subst j
      exact ⟨u,rfl,(coe_score_eq_half _).1 hp⟩
    · exact (coe_half_ne_zero hp.symm).elim
  · rw [projection_outside] at hp
    exact (coe_half_ne_zero hp.symm).elim

end Poincare4D.B7ParentTie
