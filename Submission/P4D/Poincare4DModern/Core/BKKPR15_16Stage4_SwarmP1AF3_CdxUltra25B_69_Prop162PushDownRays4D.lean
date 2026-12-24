import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B1_FingerStripAndGlue4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2A_GenericCapsAndVoronoi4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The guide stage of the Fig. 16.12 operation, on the actual
selected generic family. Every incoming partner point is routed to
the literal original attaching circle along a clean cap ray, with one
smooth planar diffeomorphism per target cap. The rays are simultaneous
and do not depend on whether the partner is A or B. The interior of
each ray, after its starting intersection, meets no other core sheet
and has no repeat point. This does not yet perform the body surgery. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Generic
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {I : Type} {K : Set M} {b : I → FramedDiskBoundary M K}
  {C₀ : ∀ x : I, SmoothCap4D (b x)} {orient : SmoothOrientation4D M}
  {Zo : Set M} {Zc : I → Set M}
  {G : Extra05EGenericCapFamily b C₀ orient Zo Zc}
  (Sel : Extra05EPunctureSelection G)

/-- The finite set of incoming parameter points on a fixed target
disk, with all selected opposite endpoints retained. -/
def cdxUltra25B_incomingTargetSet (y : I) : Set ClosedD2 :=
  {v | ∃ (x : I) (u : Sel.P x), Sel.partner x u = (y,v)}

theorem cdxUltra25B_incomingTargetSet_disj_P (y : I) :
    Disjoint (cdxUltra25B_incomingTargetSet Sel y) (Sel.P y : Set ClosedD2) := by
  refine disjoint_left.mpr ?_
  rintro v ⟨x,u,he⟩ hv
  exact Sel.partner_not_P x u (by rw [he]; exact hv)

/-- A retained core point that is not an incoming partner is a
globally unique parameter point, even among all punctured sheets. -/
theorem cdxUltra25B_core_unique_off_selected_and_incoming
    (y : I) (v : ClosedD2) (hP : v ∉ Sel.P y)
    (hIn : v ∉ cdxUltra25B_incomingTargetSet Sel y)
    (z : I) (w : ClosedD2)
    (he : (G.C y).disc.core v = (G.C z).disc.core w) :
    (z,w) = (y,v) := by
  by_cases hw : w ∈ Sel.P z
  · rcases Sel.partner_unique z ⟨w,hw⟩ y v
      ((Sel.partner_hit z ⟨w,hw⟩).symm.trans he.symm) with h | h
    · exact h.symm
    · exact (hIn ⟨z,⟨w,hw⟩,h.symm⟩).elim
  · by_cases hz : z = y
    · subst z
      by_contra hne
      exact Sel.self_inj_off_P y v w hP hw
        (fun h => hne (Prod.ext rfl h.symm)) he
    · exact (Sel.pair_disj_off_P y z (Ne.symm hz) v w hP hw he).elim

/-- An explicitly chosen collection of clean planar rays. The normal
strip and its planar map are common to all hits on this target. -/
structure CdxUltra25BPushDownRays (y : I) where
  H : Euc2 ≃ₜ Euc2
  hH : ContDiff ℝ ∞ H
  hHinv : ContDiff ℝ ∞ H.symm
  θ : cdxUltra25B_incomingTargetSet Sel y → Euc2
  hθ : ∀ v, ‖θ v‖ = 1
  θ_inj : Injective θ
  hStart : ∀ v, H ((G.r_col y / 2) • θ v) = (v.1 : Euc2)
  hEnd : ∀ v, H (θ v) = θ v
  hExterior : ∀ z, 1 ≤ ‖z‖ → H z = z
  hBound : ∀ v (t : ℝ), G.r_col y / 2 ≤ t → t ≤ 1 →
    ‖H (t • θ v)‖ ≤ 1
  hInterior : ∀ v (t : ℝ), G.r_col y / 2 ≤ t → t < 1 →
    ‖H (t • θ v)‖ < 1
  hAwayP : ∀ v (t : ℝ), G.r_col y / 2 ≤ t →
    H (t • θ v) ∉ Subtype.val '' (Sel.P y : Set ClosedD2)
  hNoIncoming : ∀ v (t : ℝ), G.r_col y / 2 < t →
    H (t • θ v) ∉ Subtype.val '' cdxUltra25B_incomingTargetSet Sel y

/-- Simultaneous rays exist on each actual cap, for any selected
incoming points, including incoming B-to-B and self crossings. -/
theorem cdxUltra25B_exists_pushDownRays (y : I) :
    Nonempty (CdxUltra25BPushDownRays Sel y) := by
  classical
  let T := cdxUltra25B_incomingTargetSet Sel y
  let _ : Fintype T := (Sel.partner_set_fin y).fintype
  let n := Fintype.card T
  let e : T ≃ Fin n := Fintype.equivFin T
  let v : Fin n → Euc2 := fun i => ((e.symm i).1 : Euc2)
  let Z := Subtype.val '' (Sel.P y : Set ClosedD2)
  let rlo := G.r_col y
  let r1 := (rlo + 1)/2
  have hlo : 1/2 ≤ rlo := (G.hr_col y).1
  have hlt : rlo < 1 := (G.hr_col y).2
  have hv_inj : Injective v := fun i j h =>
    e.symm.injective (Subtype.ext (Subtype.ext h))
  have hv_ball (i : Fin n) : v i ∈ ball (0 : Euc2) rlo := by
    obtain ⟨x,u,he⟩ := (e.symm i).2
    have h := Sel.partner_lt_rcol x u
    rw [he] at h
    exact mem_ball_zero_iff.mpr h
  have hZfin : Z.Finite := (Sel.P y).finite_toSet.image _
  have hZball (z : Euc2) (hz : z ∈ Z) : z ∈ ball (0 : Euc2) rlo := by
    obtain ⟨u,hu,rfl⟩ := hz
    exact mem_ball_zero_iff.mpr (Sel.P_lt_rcol y u hu)
  have hvZ (i : Fin n) : v i ∉ Z := by
    rintro ⟨u,hu,he⟩
    have he' : u = (e.symm i).1 := Subtype.ext he
    exact disjoint_left.mp (cdxUltra25B_incomingTargetSet_disj_P Sel y)
      (e.symm i).2 (he' ▸ hu)
  let τ : Fin n → ℝ := fun i => ((i.1 : ℝ) + 1)/(64*((n : ℝ)+1))
  have hden : 0 < 64*((n : ℝ)+1) := by positivity
  have hτ_inj : Injective τ := by
    intro i j h
    have h' : (i.1 : ℝ)+1 = (j.1 : ℝ)+1 :=
      (div_left_inj' hden.ne').mp h
    have h'' : (i.1 : ℝ) = (j.1 : ℝ) := by linarith
    exact Fin.ext (Nat.cast_injective h'')
  have hτ (i : Fin n) : τ i ∈ Ioc (0 : ℝ) (1/64) := by
    have hle : (i.1 : ℝ)+1 ≤ (n : ℝ)+1 := by
      exact_mod_cast Nat.add_le_add_right i.2.le 1
    refine ⟨div_pos (by positivity) hden,?_⟩
    apply (div_le_iff₀ hden).mpr
    linarith
  obtain ⟨H,δ,hH,hHinv,hFix,hBall,hV,hδ,_,_,hAvoid⟩ :=
    s2b_exists_multi_ray_strips_2d hlo (show rlo < r1 by dsimp [r1]; linarith)
      (show r1 < 1 by dsimp [r1]; linarith) v hv_inj hv_ball hZfin hZball hvZ τ hτ_inj hτ
  let θ : T → Euc2 := fun p => rotAngle2D (τ (e p)) torusAntiE0
  have hn (p : T) : ‖θ p‖ = 1 := by
    dsimp [θ]; rw [norm_rotAngle2D,norm_torusAntiE0]
  have hθinj : Injective θ := by
    intro p q he
    have hs := congrArg (fun u : Euc2 => u 1) he
    have he' : Real.sin (τ (e p)) = Real.sin (τ (e q)) := by
      simp only [θ,rotAngle2D_torusAntiE0,Matrix.cons_val_one,Matrix.cons_val_zero] at hs
      linarith
    have hbd (i : Fin n) : τ i ∈ Icc (-(Real.pi/2)) (Real.pi/2) :=
      ⟨by linarith [(hτ i).1,Real.pi_pos],by linarith [(hτ i).2,Real.two_le_pi]⟩
    exact e.injective (hτ_inj (Real.injOn_sin (hbd _) (hbd _) he'))
  have hStart (p : T) : H ((rlo/2) • θ p) = (p.1 : Euc2) := by
    simpa only [θ,v,e.symm_apply_apply] using hV (e p)
  have hNorm (p : T) (t : ℝ) (ht : rlo/2 ≤ t) : ‖t • θ p‖ = t := by
    rw [norm_smul,Real.norm_of_nonneg (by linarith),hn,mul_one]
  have hInterior (p : T) (t : ℝ) (ht : rlo/2 ≤ t) (ht1 : t < 1) :
      ‖H (t • θ p)‖ < 1 := by
    by_cases h : r1 ≤ t
    · rw [(hFix _ (by rw [hNorm p t ht]; exact h)).1,hNorm p t ht]
      exact ht1
    · exact (hBall _ (by rw [hNorm p t ht]; exact lt_of_not_ge h)).trans
        (by dsimp [r1]; linarith)
  have hEnd (p : T) : H (θ p) = θ p := (hFix _ (by rw [hn]; dsimp [r1]; linarith)).1
  refine ⟨⟨H,hH,hHinv,θ,hn,hθinj,hStart,hEnd,(fun z hz => (hFix z (le_trans (by dsimp [r1]; linarith) hz)).1),?_,hInterior,?_,?_⟩⟩
  · intro p t ht ht1
    rcases lt_or_eq_of_le ht1 with hl | rfl
    · exact (hInterior p t ht hl).le
    · rw [one_smul,hEnd,hn]
  · intro p t ht
    have hRay := s2bRayAffFun_axis (rlo/2) (θ p) (t-rlo/2)
    rw [show rlo/2 + (t-rlo/2) = t by ring] at hRay
    rw [← hRay]
    exact hAvoid (e p) _ (by simp; linarith) (by simpa using hδ.le)
  · intro p t ht
    rintro ⟨q,hq,he⟩
    let q' : T := ⟨q,hq⟩
    have hEq : t • θ p = (rlo/2) • θ q' :=
      H.injective (he.symm.trans (hStart q').symm)
    have hn1 := congrArg norm hEq
    rw [hNorm p t ht.le,hNorm q' (rlo/2) le_rfl] at hn1
    linarith

variable {Sel}

/-- Parameter of the actual target cap on a chosen guide ray. -/
def CdxUltra25BPushDownRays.param {y : I}
    (R : CdxUltra25BPushDownRays Sel y) (p : cdxUltra25B_incomingTargetSet Sel y)
    (t : Icc (G.r_col y/2) 1) : ClosedD2 :=
  ⟨R.H (t.1 • R.θ p),mem_closedBall_zero_iff.mpr (R.hBound p t t.2.1 t.2.2)⟩

theorem CdxUltra25BPushDownRays.param_continuous {y : I}
    (R : CdxUltra25BPushDownRays Sel y) (p : cdxUltra25B_incomingTargetSet Sel y) :
    Continuous (R.param p) :=
  (R.H.continuous.comp (continuous_subtype_val.smul continuous_const)).subtype_mk _

theorem CdxUltra25BPushDownRays.param_injective {y : I}
    (R : CdxUltra25BPushDownRays Sel y) :
    Injective (fun a : cdxUltra25B_incomingTargetSet Sel y × Icc (G.r_col y/2) 1 =>
      R.param a.1 a.2) := by
  rintro ⟨p,s⟩ ⟨q,t⟩ he
  have hs : 0 < s.1 := by linarith [(G.hr_col y).1,s.2.1]
  have ht : 0 < t.1 := by linarith [(G.hr_col y).1,t.2.1]
  have h := R.H.injective (congrArg Subtype.val he)
  have hNorm := congrArg norm h
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hs.le,Real.norm_of_nonneg ht.le,
    R.hθ,R.hθ,mul_one,mul_one] at hNorm
  have hst : s = t := Subtype.ext hNorm
  subst t
  exact Prod.ext (R.θ_inj (smul_right_injective Euc2 hs.ne' h)) rfl

/-- Away from the hit, the ray is a globally unique core point. It
cannot meet another ray on a different target disk, any discarded
puncture, or another point on its own disk. -/
theorem CdxUltra25BPushDownRays.core_unique_after_start {y : I}
    (R : CdxUltra25BPushDownRays Sel y) (p : cdxUltra25B_incomingTargetSet Sel y)
    (t : Icc (G.r_col y/2) 1) (ht : G.r_col y/2 < t.1)
    (z : I) (w : ClosedD2)
    (he : (G.C y).disc.core (R.param p t) = (G.C z).disc.core w) :
    (z,w) = (y,R.param p t) := by
  apply cdxUltra25B_core_unique_off_selected_and_incoming Sel y (R.param p t) ?_ ?_ z w he
  · intro h
    exact R.hAwayP p t.1 t.2.1 ⟨R.param p t,h,rfl⟩
  · intro h
    exact R.hNoIncoming p t.1 ht ⟨R.param p t,h,rfl⟩

end Generic

section Actual
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

local notation "I" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq

/-- Prop. 16.2 tags by *stage*, not by the A/B bit. Main-versus-
parallel intersections are the must-separate class. The class is
empty for every actual selected generic family. Internal parallel
hits, including A/A, A/B and B/B, are the transfer class. -/
theorem cdxUltra25B_prop162_mustSeparate_empty (y : I) (m : Qv.Q.S.κ) :
    Disjoint (Set.range (G.C y).disc.core)
      (Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) :=
  (G.core_disj y).mono_right
    ((Set.subset_iUnion (fun m => Set.range (sep.M_A1 m).disc.core ∪
      SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) m).trans subset_union_right)

/-- Every incoming ray reaches the actual attaching circle, not merely
an arbitrarily chosen nearby point in the original cap. Its open
portion is clear of every Stage-1 thickening, and the entire ray
preserves the must-separate class. -/
theorem cdxUltra25B_prop162_ray_reaches_stage1
    (y : I) (R : CdxUltra25BPushDownRays Sel y)
    (p : cdxUltra25B_incomingTargetSet Sel y) :
    let a : Icc (G.r_col y/2) 1 := ⟨1,by
      constructor
      · linarith [(G.hr_col y).2]
      · rfl⟩
    (G.C y).disc.core (R.param p a) ∈ (S1.T y.1).stage.toThickened.thickening ∧
    (∀ t : Icc (G.r_col y/2) 1, t.1 < 1 →
      ∀ k, (G.C y).disc.core (R.param p t) ∉ (S1.T k).stage.toThickened.thickening) ∧
    (∀ t : Icc (G.r_col y/2) 1, ∀ k,
      (G.C y).disc.core (R.param p t) ∉
        Set.range (sep.M_A1 k).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k)) := by
  intro a
  have hnorm : ‖((R.param p a : ClosedD2) : Euc2)‖ = 1 := by
    change ‖R.H (1 • R.θ p)‖ = 1
    rw [one_smul,R.hEnd,R.hθ]
  let w : attachingRegion := ⟨(R.param p a,⟨0,mem_closedBall_self zero_le_one⟩),
    mem_sphere_zero_iff_norm.mpr hnorm⟩
  have hAttach : (G.C y).disc.core (R.param p a) = (s2bParBdry y).map w :=
    (G.C y).disc.agrees_boundary w
  have hSub : Set.range (s2bParBdry y).map ⊆ (S1.T y.1).stage.toThickened.thickening := by
    rcases y with ⟨k,⟨j|j,h⟩⟩
    · exact (S1.T k).stage.toThickened.basisA_subset j
    · exact (S1.T k).stage.toThickened.basisB_subset j
  refine ⟨hSub ⟨w,hAttach.symm⟩,?_,?_⟩
  · intro t ht k hm
    exact G.open_disj y (R.param p t)
      (mem_ball_zero_iff.mpr (R.hInterior p t.1 t.2.1 ht))
      (Or.inl (Or.inl (mem_iUnion.mpr ⟨k,hm⟩)))
  · intro t k
    exact disjoint_left.mp (cdxUltra25B_prop162_mustSeparate_empty (G := G) y k)
      (mem_range_self (R.param p t))

end Actual

#print axioms cdxUltra25B_incomingTargetSet
#print axioms cdxUltra25B_incomingTargetSet_disj_P
#print axioms cdxUltra25B_core_unique_off_selected_and_incoming
#print axioms cdxUltra25B_exists_pushDownRays
#print axioms CdxUltra25BPushDownRays.param
#print axioms CdxUltra25BPushDownRays.param_continuous
#print axioms CdxUltra25BPushDownRays.param_injective
#print axioms CdxUltra25BPushDownRays.core_unique_after_start
#print axioms cdxUltra25B_prop162_mustSeparate_empty
#print axioms cdxUltra25B_prop162_ray_reaches_stage1

end Poincare4DModern.Core
