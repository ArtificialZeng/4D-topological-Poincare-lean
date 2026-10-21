import SmoothSphereArcsTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric Bundle
open scoped Manifold ContDiff
namespace Poincare4D.SmoothDisjointSphereArcs
open CleanSphereArcs DifferentialGeometry.Analysis.ODE

/-- A genuinely smooth compactly supported field translates a short straight
segment. Uniqueness on an OPEN time interval identifies its time-one endpoint. -/
theorem smooth_small_point_push {U : Set Plane} (hU : IsOpen U)
    (p : Plane) (hp : p∈U) :
    ∃ δ : ℝ, 0<δ ∧ ∀ q : Plane, dist q p<δ →
      ∃ h : PlaneDiffeomorph, EqOn h id Uᶜ ∧ h p=q := by
  obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp hU p hp
  obtain ⟨χ,hχ,_,hχsupp,hχone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) (s := ball p (r/2)) (t := closedBall p (r/4))
    isOpen_ball isClosed_closedBall (closedBall_subset_ball (by linarith))
  have hχc : HasCompactSupport χ := by
    change IsCompact (closure (Function.support χ))
    rw [hχsupp]
    exact (isCompact_closedBall p (r/2)).of_isClosed_subset
      isClosed_closure closure_ball_subset_closedBall
  refine ⟨r/8,by positivity,?_⟩
  intro q hq
  let v : (x : Plane) → TangentSpace 𝓘(ℝ,Plane) x := fun x => χ x • (q-p)
  have hv : ContMDiff 𝓘(ℝ,Plane) (𝓘(ℝ,Plane).prod 𝓘(ℝ,Plane)) ∞
      (fun x : Plane => (⟨x,v x⟩ : TangentBundle 𝓘(ℝ,Plane) Plane)) := by
    intro x
    rw [Bundle.contMDiffAt_section]
    simp only [TangentBundle.trivializationAt_apply,mfld_simps,fderivWithin_univ,
      fderiv_id,ContinuousLinearMap.id_apply,v,Pi.smul_apply]
    convert! (((hχ.smul (contDiff_const (c := q-p))).contMDiff).contMDiffAt (x := x)) using 1
  have hvc : IsCompact (tsupport v) := hχc.smul_right
  let hc := exists_globalIntegralCurve_of_compactSupport v hv hvc
  obtain ⟨h,hh,_⟩ := globalFlow_diffeomorph_of_complete v hv hc 1
  let line : ℝ → Plane := fun t => p+t • (q-p)
  have hline : ∀ t∈Ioo (-1:ℝ) 2, χ (line t)=1 := by
    intro t ht
    apply (hχone (line t)).mp
    change dist (p+t • (q-p)) p ≤ r/4
    have htbound : |t|<2 := abs_lt.mpr ⟨by linarith [ht.1],ht.2⟩
    have hqnorm : ‖q-p‖<r/8 := by simpa [dist_eq_norm] using hq
    rw [dist_eq_norm]
    have hsub : p+t • (q-p)-p=t • (q-p) := by abel
    rw [hsub,norm_smul,Real.norm_eq_abs]
    nlinarith [norm_nonneg (q-p),abs_nonneg t]
  have hint : IsMIntegralCurveOn line v (Ioo (-1:ℝ) 2) := by
    intro t ht
    have hd : HasDerivAt line (q-p) t := by
      simpa [line] using (hasDerivAt_id t).smul_const (q-p) |>.const_add p
    have he : v (line t)=q-p := by
      change χ (line t) • (q-p)=q-p
      rw [hline t ht,one_smul]
    rw [he]
    exact hd.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
  have heq : EqOn (curveAt v hc p) line (Ioo (-1:ℝ) 2) :=
    isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
      (t₀ := 0) (by norm_num) (hv.of_le (by norm_num))
      ((curveAt_integralCurve v hc p).isMIntegralCurveOn _) hint (by
        simp [curveAt_zero,line])
  refine ⟨h,?_,?_⟩
  · intro x hx
    rw [hh]
    apply curveAt_eq_self_of_not_mem_tsupport v hv hc
    intro hxv
    have hxχ : x∈tsupport χ := (tsupport_smul_subset_left (f := χ) (g := fun _ : Plane => q-p)) hxv
    have hxball : x∈closedBall p (r/2) := by
      have ht : tsupport χ⊆closedBall p (r/2) := by
        change closure (Function.support χ)⊆closedBall p (r/2)
        rw [hχsupp]
        exact closure_ball_subset_closedBall
      exact ht hxχ
    apply hx
    apply hrU
    change dist x p<r
    exact lt_of_le_of_lt hxball (half_lt_self hr)
  · rw [hh,heq (by norm_num)]
    simp [line]

end Poincare4D.SmoothDisjointSphereArcs
