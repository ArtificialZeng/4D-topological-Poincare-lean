import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35B_ArbitraryWindingSweep4D

/-!
The exact raw parallel torus formula remains obstructed well beyond the
previous narrow agreement collar. The inverse identities hold when the
normal coordinates have magnitude less than four (all radial scaling
factors then remain positive). If the true Stage-1 chart follows that
formula at the antipodal wall root, enlarging the radial sweep in this
range cannot improve clearance.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- The analytic inverse identities, without the narrower open-domain
restriction used for differentiability in the original chart. -/
theorem cdxUltra25_torusInv_wide {θ φ v : Euc 2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv0 : |v 0| < 4) (hv1 : |v 1| < 4) :
    torusThickInvTheta (torusThickMap θ φ v) = θ ∧
    torusThickInvPhi (torusThickMap θ φ v) = φ ∧
    torusThickInvV (torusThickMap θ φ v) = v := by
  have hc0 : 0 < 1 + (1 / 4 : ℝ) * v 0 := by linarith [(abs_lt.mp hv0).1]
  have hc1 : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith [(abs_lt.mp hv1).1]
  have hn1 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ = 1 + (1 / 4 : ℝ) * v 0 := by
    unfold torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, hθ, mul_one, abs_of_pos hc0]
  have hn2 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ = 1 + (1 / 4 : ℝ) * v 1 := by
    unfold torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, hφ, mul_one, abs_of_pos hc1]
  refine ⟨?_, ?_, ?_⟩
  · unfold torusThickInvTheta; rw [hn1]; unfold torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul]
  · unfold torusThickInvPhi; rw [hn2]; unfold torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hc1.ne', one_smul]
  · ext i; unfold torusThickInvV; rw [hn1, hn2]; fin_cases i <;> simp

/-- Extension of the exact negative-chord formula from the sibling
Cdx25P1 lane, now throughout the larger positive-radial box. -/
theorem cdxUltra25_par_map_wide_negative_chord
    (sgn : Bool) {α ρ τ : ℝ} {φ v : Euc 2}
    (hτ : |τ| ≤ 1/16) (hφ : ‖φ‖ = 1)
    (hv : ‖v‖ < 4)
    (hprod : (swarmParFlipV1 sgn v) 0 * stripDeriv ((swarmParFlipV1 sgn v) 1) = -1)
    (hx : (swarmParFlipV1 sgn v) 0 ≤ -(1/2 : ℝ)) :
    swarmParTorusMap sgn α ρ (torusThickMap (rotAngle2D τ torusAntiE0) φ v) =
      cdx25p1_bFiber id (swarmPuncDiskDiffeo2D.toEquiv φ) (8*(ρ*τ))
        (-8*(α+ρ*stripAngle ((swarmParFlipV1 sgn v) 1))) := by
  let θ := rotAngle2D τ torusAntiE0
  let vf := swarmParFlipV1 sgn v
  have hθn : ‖θ‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hv0 : |v 0| < 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0)).trans_lt hv
  have hv1 : |v 1| < 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1)).trans_lt hv
  have hvf : ‖vf‖ < 4 := by rw [norm_swarmParFlipV1]; exact hv
  have hvf0 : |vf 0| < 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vf 0)).trans_lt hvf
  have hvf1 : |vf 1| < 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vf 1)).trans_lt hvf
  obtain ⟨h1,h2,h3⟩ := cdxUltra25_torusInv_wide hθn hφ hv0 hv1
  obtain ⟨k1,k2,k3⟩ := cdxUltra25_torusInv_wide
    (by rw [norm_swarmPuncDiskDiffeo2D,hθn]) (by rw [norm_swarmPuncDiskDiffeo2D,hφ]) hvf0 hvf1
  have hN : normalStripMap α ρ vf =
      rotAngle2D (-(α+ρ*stripAngle (vf 1))) torusAntiE0 := by
    ext i; fin_cases i
    · change vf 0 * Real.cos (α+ρ*stripAngle (vf 1)) * stripDeriv (vf 1) = _
      rw [rotAngle2D_torusAntiE0]
      change _ = -Real.cos (-(α+ρ*stripAngle (vf 1)))
      rw [Real.cos_neg]
      calc _ = (vf 0 * stripDeriv (vf 1)) * Real.cos (α+ρ*stripAngle (vf 1)) := by ring
           _ = _ := by rw [hprod]; ring
    · change Real.sin (α+ρ*stripAngle (vf 1)) = _
      rw [rotAngle2D_torusAntiE0]
      change _ = -Real.sin (-(α+ρ*stripAngle (vf 1)))
      rw [Real.sin_neg, neg_neg]
  change swarmPsiShift (a4CliffordTwist (swarmParStrip4D sgn α ρ (torusThickMap θ φ v))) = _
  unfold swarmParStrip4D swarmNarrowStrip4D swarmParPreMap
  rw [h1,h2,h3,k1,k2,k3]
  change swarmPsiShift (a4CliffordTwist (torusThickMap
      (swarmNarrowPinchMap (thetaPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv θ))
      (swarmNarrowPinchMap (phiPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv φ))
      (normalStripMap α ρ vf))) = _
  rw [thetaPinchScale_eq_rho hx, phiPinchScale_eq_one (by linarith), swarmNarrowPinchMap_one, hN]
  dsimp only [θ, cdx25p1_bFiber, id_eq]
  rw [swarmPuncDiskDiffeo2D_eq_id_near_anti (hτ.trans (by norm_num)),
      swarmNarrowPinchMap_rotAntiE0 ρ (hτ.trans (by norm_num))]
  rw [show 8*(ρ*τ)/8 = ρ*τ by ring, show -8*(α+ρ*stripAngle ((swarmParFlipV1 sgn v) 1))/8 = -(α+ρ*stripAngle (vf 1)) by dsimp [vf]; ring]

section ActualChart
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- At an exterior antipodal strip root with normal radius below four,
the true model map collides with the full B attaching region. The small
Stage-1 kind parameters, not an imposed 5/4 radial bound, guarantee this. -/
theorem cdxUltra25_wide_antipode_hits_full_bB
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (m : Qv.Q.S.κ) (sgnV1 : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1/200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α/8)
    {φ v : Euc 2} (hφ : ‖φ‖ = 1) (hv : ‖v‖ < 4)
    (hw : v 0 * stripDeriv (v 1) = -1) :
    (Qv.Q.cornerChart m).chart.scaledEmbed
      (swarmParTorusMap sgnV1 α ρ (torusThickMap torusAntiE0 φ v)) ∈
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map := by
  let vf := swarmParFlipV1 sgnV1 v
  have hvf : ‖vf‖ < 4 := (norm_swarmParFlipV1 _ _).trans_lt hv
  have h0 : vf 0 = v 0 := swarmParFlipV1_apply0 _ _
  have hsd : stripDeriv (vf 1) = stripDeriv (v 1) := by
    have hsq : (vf 1)^2 = (v 1)^2 := by
      dsimp only [vf]; rw [swarmParFlipV1_apply1]; split_ifs <;> ring
    unfold stripDeriv; rw [hsq]
  have hprod : vf 0 * stripDeriv (vf 1) = -1 := by rw [h0,hsd]; exact hw
  have hs2 : Real.sqrt 2 < 3/2 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hx : vf 0 ≤ -(1/2 : ℝ) := by
    by_contra! h
    have hh := mul_lt_mul_of_pos_right h (show 0 < stripDeriv (vf 1) by
      linarith only [(stripDeriv_bounds (vf 1)).1])
    rw [hprod] at hh
    linarith only [hh,(stripDeriv_bounds (vf 1)).2,hs2]
  have hyv : |vf 1| < 4 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vf 1).trans_lt hvf
  have hang : |stripAngle (vf 1)| ≤ 6 := by
    have h := abs_stripAngle_le (vf 1)
    nlinarith only [h,hs2,mul_le_mul_of_nonneg_left hyv.le (Real.sqrt_nonneg 2)]
  have hβ : |-8*(α+ρ*stripAngle (vf 1))| ≤ 1/2 := by
    rw [abs_mul,abs_of_neg (by norm_num : (-8:ℝ)<0),neg_neg]
    have hs := abs_add_le α (ρ*stripAngle (vf 1))
    rw [abs_of_pos hα0,abs_mul,abs_of_pos hρ0] at hs
    have hb := mul_le_mul_of_nonneg_left hang hρ0.le
    linarith only [hs,hb,hρ,hα]
  have heq := cdxUltra25_par_map_wide_negative_chord sgnV1 (α:=α) (ρ:=ρ)
    (τ:=0) (φ:=φ) (v:=v) (by norm_num) hφ hv hprod hx
  rw [rotAngle2D_zero] at heq
  rw [heq]
  have hu : ‖swarmPuncDiskDiffeo2D.toEquiv φ‖ = 1 := by rw [norm_swarmPuncDiskDiffeo2D,hφ]
  change cdx25p1_bFiber (Qv.Q.cornerChart m).chart.scaledEmbed
    (swarmPuncDiskDiffeo2D.toEquiv φ) (8*(ρ*0)) (-8*(α+ρ*stripAngle (vf 1))) ∈ _
  exact cdx25p1_bFiber_mem_full_bB Qv hLift m hu (by norm_num) hβ

/-- A nonsingular angular winding sweep, with normal radii below four
on its retained region, cannot avoid the full attaching wall if the actual
Stage-1 chart agrees with the original analytic formula at its antipodal
points. No agreement or radial upper bound is needed on the filled-in
puncture. -/
theorem cdxUltra25_wide_windingSweep_hits_full_bB
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g}
    {m : Qv.Q.S.κ} {sgnV1 : Bool} {α ρ : ℝ}
    {hα : |α| ≤ 1/16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1/32} {hA hB}
    (hk : S1.kind k j = .parallelTorus m sgnV1 α ρ hα hρ0 hρ hA hB)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (F : Euc 2 → Euc 2) (hF : Continuous F)
    (L : Euc 2 ≃L[ℝ] Euc 2)
    (hshift : ∀ (x : Euc 2) (n : Fin 2 → ℤ),
      F (x + cdxUltra25_intVec n) = F x + L (cdxUltra25_intVec n))
    (φ : Euc 2 → BoundaryS1) (R : Euc 2 → ℝ) (hR : Continuous R)
    (hR_gt : ∀ x, 1 < R x)
    (D : Set (Euc 2)) (hR_bd : ∀ x ∈ D, R x < 4)
    (hRemoved : ∀ x ∉ D, F x 0 ≠ 0 ∨ |(R x • rotAngle2D (F x 1) torusBaseE0) 1| ≤ 1/2)
    (hAgree : ∀ x ∈ D, F x 0 = 0 →
      let z := torusThickMap torusAntiE0 (φ x).1 (R x • rotAngle2D (F x 1) torusBaseE0)
      (S1.t k).torusMap j z = (SwarmV5.swarmLiftParTorus Qv hLift m sgnV1 hα hρ0 hρ).torusMap z) :
    ∃ x ∈ D, F x 0 = 0 ∧ (S1.t k).torusMap j (torusThickMap
        (rotAngle2D (F x 0) torusAntiE0) (φ x).1 (R x • rotAngle2D (F x 1) torusBaseE0)) ∈
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map := by
  have hKd := hKind k j
  rw [hk] at hKd
  obtain ⟨hα0,hαsmall,hρsmall,_,_⟩ := hKd
  obtain ⟨x,hx0,hw⟩ := cdxUltra25_windingLift_simultaneous_wall F hF L hshift R hR hR_gt
  let v := R x • rotAngle2D (F x 1) torusBaseE0
  have hvn : ‖v‖ = R x := by
    unfold v
    rw [norm_smul, Real.norm_of_nonneg (by linarith [hR_gt x]), norm_rotAngle2D,
      norm_torusBaseE0, mul_one]
  have hx : x ∈ D := by
    by_contra! hh
    rcases hRemoved x hh with h | h
    · exact h hx0
    · have hvgt : 1 < ‖v‖ := hvn.symm ▸ hR_gt x
      exact (not_lt_of_ge h) (cdxUltra25_strip_root_abs_one_gt_half hvgt hw)
  refine ⟨x,hx,hx0,?_⟩
  rw [hx0,rotAngle2D_zero,hAgree x hx hx0,(SwarmV5.swarmLiftParTorus Qv hLift m sgnV1 hα hρ0 hρ).torusMap_eq]
  exact cdxUltra25_wide_antipode_hits_full_bB Qv hLift m sgnV1 hα0 hαsmall hρ0 hρsmall
    (mem_sphere_zero_iff_norm.mp (φ x).2) (by rw [hvn]; exact hR_bd x hx) hw

/-- Exact V3 no-go for a candidate whose open body contains the wide
winding sweep. This does not impose any shape restriction on its
remaining body material or the other branch bodies. -/
theorem cdxUltra25_no_v3_of_wide_windingSweep
    {η_branch η_r1 η_body : ControlRadius}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g}
    {m : Qv.Q.S.κ} {sgnV1 : Bool} {α ρ : ℝ}
    {hα : |α| ≤ 1/16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1/32} {hA hB}
    (hk : S1.kind k j = .parallelTorus m sgnV1 α ρ hα hρ0 hρ hA hB)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (F : Euc 2 → Euc 2) (hF : Continuous F)
    (L : Euc 2 ≃L[ℝ] Euc 2)
    (hshift : ∀ (x : Euc 2) (n : Fin 2 → ℤ),
      F (x + cdxUltra25_intVec n) = F x + L (cdxUltra25_intVec n))
    (φ : Euc 2 → BoundaryS1) (R : Euc 2 → ℝ) (hR : Continuous R)
    (hR_gt : ∀ x, 1 < R x)
    (D : Set (Euc 2)) (hR_bd : ∀ x ∈ D, R x < 4)
    (hRemoved : ∀ x ∉ D, F x 0 ≠ 0 ∨ |(R x • rotAngle2D (F x 1) torusBaseE0) 1| ≤ 1/2)
    (hAgree : ∀ x ∈ D, F x 0 = 0 →
      let z := torusThickMap torusAntiE0 (φ x).1 (R x • rotAngle2D (F x 1) torusBaseE0)
      (S1.t k).torusMap j z = (SwarmV5.swarmLiftParTorus Qv hLift m sgnV1 hα hρ0 hρ).torusMap z)
    (S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (l : Qv.Q.S.κ) (i : Fin (S1.T l).stage.toThickened.genus)
    (isB : Bool)
    (hSub : ∀ x ∈ D,
      (S1.t k).torusMap j (torusThickMap
          (rotAngle2D (F x 0) torusAntiE0) (φ x).1 (R x • rotAngle2D (F x 1) torusBaseE0)) ∈
      if isB then
        (S2.GB l i).bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisB i).map
      else
        (S2.GA l i).bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisA i).map) :
    IsEmpty (V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2) := by
  obtain ⟨x,hx,_,hmem⟩ := cdxUltra25_wide_windingSweep_hits_full_bB Qv hLift S1 hk hKind
    F hF L hshift φ R hR hR_gt D hR_bd hRemoved hAgree
  refine ⟨fun W => ?_⟩
  have hp := hSub x hx
  cases isB
  · exact Set.disjoint_left.mp (W.hGA_openBody_clear_bB l i m) (by simpa using hp) hmem
  · exact Set.disjoint_left.mp (W.hGB_openBody_clear_bB l i m) (by simpa using hp) hmem

end ActualChart

#print axioms cdxUltra25_torusInv_wide
#print axioms cdxUltra25_par_map_wide_negative_chord
#print axioms cdxUltra25_wide_antipode_hits_full_bB
#print axioms cdxUltra25_wide_windingSweep_hits_full_bB
#print axioms cdxUltra25_no_v3_of_wide_windingSweep

end Poincare4DModern.Core
