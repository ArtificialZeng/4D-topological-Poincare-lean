import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingCollarIso5D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SmoothSurgeryCore4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Positive linear changes of frame realized by diffeomorphisms supported
in a prescribed Euclidean ball. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped ContDiff

private theorem localLinearStep {R : ℝ} (hR : 0 < R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : Euc 4 →L[ℝ] Euc 4, ‖A‖ < δ →
      ∃ ψ : SmoothEucDiffeo 4, (∀ x, R ≤ ‖x‖ → ψ.toEquiv x = x) ∧
        (ψ.toEquiv : Euc 4 → Euc 4) =ᶠ[𝓝 0] fun x => x + A x := by
  let χ : ContDiffBump (0 : Euc 4) := ⟨R/2, R, half_pos hR, half_lt_self hR⟩
  let b : Euc 4 → Euc 4 := fun x => χ x • x
  have hb : ContDiff ℝ ∞ b := χ.contDiff.smul contDiff_id
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Euc 4) R).exists_bound_of_continuousOn
    (hb.continuous_fderiv (by simp)).continuousOn
  let B := max C 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  have hbound (x : Euc 4) : ‖fderiv ℝ b x‖ ≤ B := by
    by_cases hx : ‖x‖ ≤ R
    · exact (hC x (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left _ _)
    · have he : b =ᶠ[𝓝 x] fun _ => (0 : Euc 4) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (lt_of_not_ge hx)] with y hy
        change χ y • y = 0
        rw [χ.zero_of_le_dist (by simpa [χ,dist_zero_right] using hy.le), zero_smul]
      rw [he.fderiv_eq]
      simpa using hB.le
  refine ⟨1 / (2*B), by positivity, fun A hA => ?_⟩
  let g : Euc 4 → Euc 4 := fun x => A (b x)
  have hg : ContDiff ℝ ∞ g := A.contDiff.comp hb
  have hsmall (x : Euc 4) : ‖fderiv ℝ g x‖ ≤ 1/2 := by
    rw [show fderiv ℝ g x = A.comp (fderiv ℝ b x) from
      (A.hasFDerivAt.comp x ((hb.differentiable (by simp) x).hasFDerivAt)).fderiv]
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    apply (mul_le_mul_of_nonneg_left (hbound x) (norm_nonneg A)).trans
    have h := (lt_div_iff₀ (by positivity : 0 < 2*B)).mp hA
    linarith
  refine ⟨banachContractionDiffeoEuc g hg hsmall, fun x hx => ?_, ?_⟩
  · change x + A (χ x • x) = x
    rw [χ.zero_of_le_dist (by simpa [χ,dist_zero_right] using hx), zero_smul,map_zero,add_zero]
  · filter_upwards [Metric.ball_mem_nhds (0 : Euc 4) (half_pos hR)] with x hx
    change x + A (χ x • x) = x + A x
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hx),one_smul]

private abbrev RealizesLinear (R : ℝ) (A : Euc 4 →L[ℝ] Euc 4) : Prop :=
  ∃ ψ : SmoothEucDiffeo 4, (∀ x, R ≤ ‖x‖ → ψ.toEquiv x = x) ∧
    (ψ.toEquiv : Euc 4 → Euc 4) =ᶠ[𝓝 0] (A : Euc 4 → Euc 4)

private theorem realizesAlongPath {R : ℝ} (hR : 0 < R)
    (T : ℝ → Euc 4 →L[ℝ] Euc 4) (hT : Continuous T)
    (hdet : ∀ t, (T t).det ≠ 0) (hzero : T 0 = ContinuousLinearMap.id ℝ _) :
    RealizesLinear R (T 1) := by
  obtain ⟨δ,hδ,step⟩ := localLinearStep hR
  let U := {t : ℝ | RealizesLinear R (T t)}
  have loc (t : ℝ) : ∀ᶠ s in 𝓝 t, s ∈ U ↔ t ∈ U := by
    let E := (T t).toContinuousLinearEquivOfDetNeZero (hdet t)
    let a (s : ℝ) := (T s - T t).comp E.symm.toContinuousLinearMap
    have hc : Continuous a := (hT.sub continuous_const).clm_comp continuous_const
    have hz : a t = 0 := by simp [a]
    have near : ∀ᶠ s in 𝓝 t, ‖a s‖ < δ :=
      (isOpen_lt hc.norm continuous_const).mem_nhds (by simpa [hz] using hδ)
    filter_upwards [near] with s hs
    obtain ⟨ψ,hout,hin⟩ := step (a s) hs
    have htend : Tendsto (T t) (𝓝 0) (𝓝 0) := by simpa using (T t).continuous.tendsto (0 : Euc 4)
    have transport : ∀ᶠ x in 𝓝 0, ψ.toEquiv (T t x) = T s x := by
      filter_upwards [htend.eventually hin] with x hx
      change ψ.toEquiv (T t x) = (T t x) + a s (T t x) at hx
      rw [hx]
      have he : E.symm (T t x) = x := E.symm_apply_apply x
      simp only [a,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,he,
        sub_apply]
      abel
    constructor
    · rintro ⟨φ,hφ,hg⟩
      refine ⟨φ.trans ψ.symm,fun x hx => ?_,?_⟩
      · change ψ.toEquiv.symm (φ.toEquiv x) = x
        rw [hφ x hx]
        exact ψ.toEquiv.symm_apply_eq.mpr (hout x hx).symm
      · filter_upwards [hg,transport] with x hx hy
        change ψ.toEquiv.symm (φ.toEquiv x) = T t x
        rw [hx,← hy,Equiv.symm_apply_apply]
    · rintro ⟨φ,hφ,hg⟩
      refine ⟨φ.trans ψ,fun x hx => ?_,?_⟩
      · change ψ.toEquiv (φ.toEquiv x) = x
        rw [hφ x hx,hout x hx]
      · filter_upwards [hg,transport] with x hx hy
        change ψ.toEquiv (φ.toEquiv x) = T s x
        rw [hx,hy]
  have hU : IsClopen U := by
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_mem_nhds.mpr fun t ht => (loc t).mono fun s hs hu => ht (hs.mp hu)
    · exact isOpen_iff_mem_nhds.mpr fun t ht => (loc t).mono fun s hs => hs.mpr ht
  have hm : (0 : ℝ) ∈ U := by
    change RealizesLinear R (T 0)
    rw [hzero]
    exact ⟨SmoothEucDiffeo.refl 4,fun _ _ => rfl,Filter.EventuallyEq.rfl⟩
  have hu := hU.eq_univ ⟨0,hm⟩
  change (1 : ℝ) ∈ U
  rw [hu]
  exact Set.mem_univ _

/-- Every positive linear change of four-dimensional coordinates is the germ
of a smooth diffeomorphism fixing the exterior of the prescribed ball. -/
theorem cdxAstraV3B_local_gl4_diffeo (L : Euc 4 ≃L[ℝ] Euc 4)
    (hdet : 0 < LinearMap.det (L : Euc 4 →L[ℝ] Euc 4).toLinearMap)
    {R : ℝ} (hR : 0 < R) :
    ∃ ψ : SmoothEucDiffeo 4, (∀ x, R ≤ ‖x‖ → ψ.toEquiv x = x) ∧
      (ψ.toEquiv : Euc 4 → Euc 4) =ᶠ[𝓝 0] (L : Euc 4 → Euc 4) := by
  classical
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let A := LinearMap.toMatrix b b L.toContinuousLinearMap.toLinearMap
  have hA : 0 < A.det := by simpa [A,LinearMap.det_toMatrix] using hdet
  obtain ⟨p,hp,h0,h1,hd⟩ := Poincare4DModern.Outer.exists_smooth_path_in_GL_pos A hA
  let F := ((LinearMap.toMatrix b b).symm.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
  let T (t : ℝ) := F (p t)
  have hT : Continuous T := F.continuous.comp (continuous_matrix fun i j => (hp i j).continuous)
  have hEq (t : ℝ) : LinearMap.toMatrix b b (T t).toLinearMap = p t :=
    (LinearMap.toMatrix b b).apply_symm_apply _
  have hdT (t : ℝ) : (T t).det ≠ 0 := by
    change (T t).toLinearMap.det ≠ 0
    rw [← LinearMap.det_toMatrix b, hEq]
    exact (hd t).ne'
  have hT0 : T 0 = ContinuousLinearMap.id ℝ _ := by
    apply ContinuousLinearMap.coe_injective
    apply (LinearMap.toMatrix b b).injective
    rw [hEq,h0 0 le_rfl]
    exact (LinearMap.toMatrix_id b).symm
  have hT1 : T 1 = L.toContinuousLinearMap := by
    apply ContinuousLinearMap.coe_injective
    apply (LinearMap.toMatrix b b).injective
    rw [hEq,h1 1 le_rfl]
  have hr := realizesAlongPath hR T hT hdT hT0
  rwa [hT1] at hr

#print axioms cdxAstraV3B_local_gl4_diffeo
end Poincare4DModern.Core
