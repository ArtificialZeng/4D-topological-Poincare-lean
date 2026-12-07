import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_01_RelativeBBoundaryObstruction4D

/-!
Case B of the existing pinched shell has a full B-boundary collision
on its punctured domain, even with the actual existential collar margin.
This is a restriction on that shell family, not on arbitrary Stage-2 bodies.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- The strip crossing is separated from the small normal-angle arc.
The exact arcsine derivative on that arc would force unit norm. -/
theorem cdxUltra25_strip_root_abs_one_gt_half {v : Euc 2}
    (hn : 1 < ‖v‖) (hprod : v 0 * stripDeriv (v 1) = -1) :
    1 / 2 < |v 1| := by
  by_contra! h
  have hs : 0 < 1 - (v 1)^2 := by
    have h' := abs_le.mp h
    nlinarith
  rw [stripDeriv_eq_arcsin_deriv h] at hprod
  have hsq := Real.sq_sqrt hs.le
  have hpos := Real.sqrt_pos.mpr hs
  have he : v 0 = -Real.sqrt (1 - (v 1)^2) := by
    rw [← div_eq_mul_inv] at hprod
    exact (div_eq_iff hpos.ne').mp hprod |>.trans (by ring)
  have hv := EuclideanSpace.norm_sq_eq v
  rw [Fin.sum_univ_two] at hv
  simp only [Real.norm_eq_abs, sq_abs] at hv
  rw [he, neg_sq, hsq] at hv
  nlinarith [norm_nonneg v]

private lemma cdxUltra25_rot_add (a b : ℝ) (u : Euc 2) :
    rotAngle2D a (rotAngle2D b u) = rotAngle2D (a+b) u := by
  ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_add, Real.sin_add] <;> ring

private lemma cdxUltra25_abs_rot_one_le (a : ℝ) {u : Euc 2} (hu : ‖u‖ = 1) :
    |rotAngle2D a u 1| ≤ |a| + |u 1| := by
  have h0 : |u 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans_eq hu
  change |Real.sin a * u 0 + Real.cos a * u 1| ≤ _
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul (Real.abs_sin_le_abs) h0 (abs_nonneg _) (abs_nonneg a)
  have h2 := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one a) (abs_nonneg (u 1))
  linarith

section Lift

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)

set_option maxHeartbeats 3000000 in
/-- Case B: the crossing cannot be removed merely by deleting the standard
puncture. The margin is existential, as in the corrected Case A theorem. -/
theorem cdxUltra25_caseB_punctured_shell_hits_full_bB
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g}
    {m : Qv.Q.S.κ} {sgnV1 : Bool} {α ρ : ℝ}
    {hα : |α| ≤ 1/16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1/32} {hA hB}
    (hk : S1.kind k j = .parallelTorus m sgnV1 α ρ hα hρ0 hρ hA hB)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    {τ φ s ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    (hExt_margin : ∃ ε_ext : ℝ, ε_s < ε_ext ∧
      (∀ (θ φ : BoundaryS1) (v : Euc 2),
        (7/16 : ℝ)^2 < ‖(θ : Euc 2)-torusBaseE0‖^2 + ‖(φ : Euc 2)-torusBaseE0‖^2 →
        ‖v‖ < 1+ε_ext →
        torusThickMap θ.1 φ.1 v ∈ (S1.t k).torusOpenDom j ∧
        (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) =
          (SwarmV5.swarmLiftParTorus Qv hLift m sgnV1 hα hρ0 hρ).torusMap
            (torusThickMap θ.1 φ.1 v))) :
    ∃ z ∈ modelPuncturedTorus4D,
      z ∈ modelPuncturedTorusCore ∧
      (1/16 : ℝ) < ‖torusThickInvTheta z-torusBaseE0‖^2 +
        ‖torusThickInvPhi z-torusBaseE0‖^2 ∧
      (S1.t k).torusMap j (s2bShellPinched true τ φ s ε_s ε_t0 ε_t1 sgn z) ∈
        Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map := by
  have hKd := hKind k j
  rw [hk] at hKd
  obtain ⟨hα0,hαsmall,hρsmall,_,_⟩ := hKd
  obtain ⟨ε_ext,hεs,hEq⟩ := hExt_margin
  obtain ⟨ψ, _, hvn, hprod, _, hvx, hvangle⟩ :=
    cdx25p1_negative_strip_root hp.hεs0 hp.hεs_le
  let vf : Euc 2 := (1+ε_s) • rotAngle2D (-ψ) torusBaseE0
  let v := swarmParFlipV1 sgnV1 vf
  have hvflip : swarmParFlipV1 sgnV1 v = vf := swarmParFlipV1_involutive _ _
  have hv : ‖v‖ = 1+ε_s := (norm_swarmParFlipV1 _ _).trans hvn
  have hvbig : 1/2 < |vf 1| := cdxUltra25_strip_root_abs_one_gt_half
    (by rw [hvn]; linarith [hp.hεs0]) hprod
  have hvbig' : 1/2 < |v 1| := by
    dsimp only [v]; rw [swarmParFlipV1_apply1]; split_ifs <;> simpa using hvbig
  let Θ := torusAntiE0
  let Φ := rotAngle2D τ torusAntiE0
  have hΘ : ‖Θ‖ = 1 := norm_torusAntiE0
  have hΦ : ‖Φ‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hanti4 : ‖Θ-torusBaseE0‖^2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Θ,torusAntiE0,torusBaseE0]; norm_num
  have hQ : (7/16 : ℝ)^2 < ‖Θ-torusBaseE0‖^2+‖Φ-torusBaseE0‖^2 := by
    rw [hanti4]; nlinarith [sq_nonneg ‖Φ-torusBaseE0‖]
  let θin := rotAngle2D (-φ) torusBaseE0
  let φmid := rotAngle2D ((if sgnV1 then ψ else -ψ)-Real.pi-s) torusBaseE0
  have hθin : ‖θin‖ = 1 := by rw [norm_rotAngle2D,norm_torusBaseE0]
  have hmid : ‖φmid‖ = 1 := by rw [norm_rotAngle2D,norm_torusBaseE0]
  obtain ⟨φin,hφin,hpin⟩ := s2bPinch2D_surj_sphere hmid
  have hθeq : rotAngle2D φ (-θin) = Θ := by
    have hrotneg (a : ℝ) (u : Euc 2) : rotAngle2D a (-u) = -(rotAngle2D a u) := by
      ext i; fin_cases i <;> simp [rotAngle2D] <;> ring
    dsimp only [θin,Θ]; rw [hrotneg,cdxUltra25_rot_add,add_neg_cancel,rotAngle2D_zero]
    ext i; fin_cases i <;> simp [torusBaseE0,torusAntiE0]
  have hveq : -(1+ε_s) • rotAngle2D s φmid = v := by
    dsimp only [φmid,v,vf]
    rw [cdxUltra25_rot_add, show s + ((if sgnV1 then ψ else -ψ)-Real.pi-s) =
      (if sgnV1 then ψ else -ψ)-Real.pi by ring]
    cases sgnV1 <;> ext i <;> fin_cases i <;>
      simp [swarmParFlipV1,rotAngle2D_torusBaseE0,Real.cos_sub,Real.sin_sub,Real.cos_neg,Real.sin_neg,
        Real.cos_pi,Real.sin_pi] <;> ring
  -- A point deleted by the puncture would have a small second angular
  -- coordinate. The pinch and shift cannot enlarge it to a strip root.
  have hφfar : 1/4 < ‖φin-torusBaseE0‖ := by
    by_contra! hh
    have h1 : |φin 1| ≤ 1/4 := by
      calc
        |φin 1| = ‖(φin-torusBaseE0) 1‖ := by simp [torusBaseE0,Real.norm_eq_abs]
        _ ≤ ‖φin-torusBaseE0‖ := PiLp.norm_apply_le _ _
        _ ≤ 1/4 := hh
    have hm1 : |φmid 1| ≤ 3/8 := by
      rw [← hpin,s2bPinch2D,hφin,div_one]
      have h := cdxUltra25_abs_rot_one_le ((1/2:ℝ)*φin 1) hφin
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at h
      linarith
    have hrot := cdxUltra25_abs_rot_one_le s hmid
    have hbound : |v 1| ≤ (1+ε_s)*(7/16) := by
      rw [← hveq,PiLp.smul_apply,smul_eq_mul,abs_mul,abs_neg,
        abs_of_pos (by linarith [hp.hεs0] : 0 < 1+ε_s)]
      apply mul_le_mul_of_nonneg_left (by linarith [hp.hs_abs,hm1,hrot])
      linarith [hp.hεs0]
    nlinarith [hp.hεs_le]
  let z := torusThickMap θin φin 0
  have hfar : (1/16 : ℝ) < ‖θin-torusBaseE0‖^2 + ‖φin-torusBaseE0‖^2 := by
    nlinarith [sq_nonneg ‖θin-torusBaseE0‖,norm_nonneg (φin-torusBaseE0)]
  have hz : z ∈ modelPuncturedTorus4D := by
    refine ⟨((⟨θin,mem_sphere_zero_iff_norm.mpr hθin⟩,
      ⟨φin,mem_sphere_zero_iff_norm.mpr hφin⟩),⟨0,mem_closedBall_self zero_le_one⟩),
      ⟨hfar.le,trivial⟩,rfl⟩
  have hzfar : (1/16 : ℝ) < ‖torusThickInvTheta z-torusBaseE0‖^2 +
        ‖torusThickInvPhi z-torusBaseE0‖^2 := by
    have hinv := torusThickInv_leftInverse hθin hφin (by simp : ‖(0:Euc 2)‖ ≤ 1)
    dsimp only [z]; rw [hinv.1,hinv.2.1]; exact hfar
  have hS : s2bShellPinched true τ φ s ε_s ε_t0 ε_t1 sgn z = torusThickMap Θ Φ v := by
    unfold s2bShellPinched
    have hP : s2bPinchTorus z = torusThickMap θin φmid 0 := by
      dsimp only [z]; rw [s2bPinchTorus_on_thick (by simp : |(0:Euc 2) 1|<2),hpin]
    rw [hP]
    change s2bShellMidB τ φ s ε_s ε_t0 ε_t1 sgn (torusThickMap θin φmid 0) = _
    rw [s2bShellMidB_on_thick τ φ s ε_s ε_t0 ε_t1 sgn hθin hmid (by simp) (by simp)]
    have hzero : tgReflY2D (!sgn) (0:Euc 2) = 0 := by
      cases sgn <;> ext i <;> fin_cases i <;> simp [tgReflY2D]
    rw [hzero]
    simp only [PiLp.zero_apply,mul_zero,add_zero,hθeq,hveq,Φ]
  let u := swarmPuncDiskDiffeo2D.toEquiv Φ
  let t := -8*(α+ρ*stripAngle (vf 1))
  have hu : ‖u‖ = 1 := by rw [norm_swarmPuncDiskDiffeo2D,hΦ]
  have ht : |t| ≤ 1/2 := by
    dsimp only [t]; rw [abs_mul,abs_of_neg (by norm_num : (-8:ℝ)<0),neg_neg]
    have ha := abs_add_le α (ρ*stripAngle (vf 1))
    rw [abs_of_pos hα0,abs_mul,abs_of_pos hρ0] at ha
    nlinarith [mul_le_mul_of_nonneg_left hvangle.le hρ0.le]
  have hzcore : z ∈ modelPuncturedTorusCore := by
    refine ⟨(⟨θin,mem_sphere_zero_iff_norm.mpr hθin⟩,
      ⟨φin,mem_sphere_zero_iff_norm.mpr hφin⟩), hfar.le, rfl⟩
  refine ⟨z,hz,hzcore,hzfar,?_⟩
  rw [hS,(hEq ⟨Θ,mem_sphere_zero_iff_norm.mpr hΘ⟩
    ⟨Φ,mem_sphere_zero_iff_norm.mpr hΦ⟩ v hQ (by rw [hv]; linarith only [hεs])).2,
    (SwarmV5.swarmLiftParTorus Qv hLift m sgnV1 hα hρ0 hρ).torusMap_eq]
  have heq := cdx25p1_par_map_at_negative_chord sgnV1 (α:=α) (ρ:=ρ) (τ:=0) (φ:=Φ) (v:=v)
    (by norm_num) hΦ (show ‖v‖ < 2 by rw [hv]; linarith [hp.hεs_le])
    (by rw [hvflip]; exact hprod) (by rw [hvflip]; exact hvx)
  rw [rotAngle2D_zero,hvflip,mul_zero,mul_zero] at heq
  change (Qv.Q.cornerChart m).chart.scaledEmbed
    (swarmParTorusMap sgnV1 α ρ (torusThickMap torusAntiE0 Φ v)) ∈ _
  rw [heq]
  exact cdx25p1_bFiber_mem_full_bB Qv hLift m hu (by norm_num) ht


/-- If an arbitrary Stage-2 candidate includes the transported old Case-B
shell core away from the seam, a relative ambient move preserving full bB
cannot rescue it.  The ambient map need not be a meridian-coordinate map. -/
theorem cdxUltra25_no_v3_relative_move_of_caseB_core
    {η_branch η_r1 η_body : ControlRadius}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g}
    {m : Qv.Q.S.κ} {sgnV1 : Bool} {α ρ : ℝ}
    {hα : |α| ≤ 1/16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1/32} {hA hB}
    (hk : S1.kind k j = .parallelTorus m sgnV1 α ρ hα hρ0 hρ hA hB)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    {τ φ s ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    (hExt_margin : ∃ ε_ext : ℝ, ε_s < ε_ext ∧
      (∀ (θ φ : BoundaryS1) (v : Euc 2),
        (7/16 : ℝ)^2 < ‖(θ : Euc 2)-torusBaseE0‖^2 + ‖(φ : Euc 2)-torusBaseE0‖^2 →
        ‖v‖ < 1+ε_ext →
        torusThickMap θ.1 φ.1 v ∈ (S1.t k).torusOpenDom j ∧
        (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) =
          (SwarmV5.swarmLiftParTorus Qv hLift m sgnV1 hα hρ0 hρ).torusMap
            (torusThickMap θ.1 φ.1 v))) 
    (S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (l : Qv.Q.S.κ) (i : Fin (S1.T l).stage.toThickened.genus)
    (f : M → M) (hf : Injective f)
    (hfix : ∀ x ∈ (S1.T l).stage.toThickened.thickening, f x = x)
    (A : Set M)
    (hCore : ∀ z ∈ modelPuncturedTorusCore,
      (1/16 : ℝ) < ‖torusThickInvTheta z-torusBaseE0‖^2 +
        ‖torusThickInvPhi z-torusBaseE0‖^2 →
      (S1.t k).torusMap j (s2bShellPinched true τ φ s ε_s ε_t0 ε_t1 sgn z) ∈ A)
    (hAway : Disjoint A (S1.T l).stage.toThickened.thickening)
    (hBpres : MapsTo f
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map))
    (hBody : (f '' A ⊆ (S2.GA l i).bodyCarrier) ∨ (f '' A ⊆ (S2.GB l i).bodyCarrier)) :
    IsEmpty (V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2) := by
  obtain ⟨z, _, hzcore, hzfar, hzB⟩ :=
    cdxUltra25_caseB_punctured_shell_hits_full_bB Qv hLift S1 hk hKind hp sgn hExt_margin
  have hHit : (A ∩ Set.range
      (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map).Nonempty :=
    ⟨_, hCore z hzcore hzfar, hzB⟩
  rcases hBody with hbody | hbody
  · exact cdxUltra25_no_v3_A_after_relative_ambient_move l m i f hf hfix A hHit hAway hBpres hbody
  · exact cdxUltra25_no_v3_B_after_relative_ambient_move l m i f hf hfix A hHit hAway hBpres hbody

end Lift

#print axioms cdxUltra25_strip_root_abs_one_gt_half
#print axioms cdxUltra25_caseB_punctured_shell_hits_full_bB
#print axioms cdxUltra25_no_v3_relative_move_of_caseB_core

end Poincare4DModern.Core
