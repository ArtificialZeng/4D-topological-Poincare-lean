import IntervalBridgeRibbon
import RawIntervalCornerFinal

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMatchedWhitneyCollar
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar NormalTubeParallelTransversality PrescribedLocalCornerPatch
open PrescribedCornerImmersion
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- The original corner immersion forces regularity of its actual two edge
curves on a REAL open endpoint interval, including outside [0,1]. -/
theorem corner_curves_regular_local {p : X} {A B : ℝ→X} {src : Plane→Plane}
    (C : CornerPiece O T Q S a b p A B src) {t : ℝ} (ht : |t|<C.radius) :
    Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A t) ∧
      Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) B t) := by
  have hA : ContMDiff 𝓘(ℝ,ℝ) planeModel ∞ (fun q : ℝ=>(q,(0:ℝ))) := by
    apply ContDiff.contMDiff; fun_prop
  have hB : ContMDiff 𝓘(ℝ,ℝ) planeModel ∞ (fun q : ℝ=>((0:ℝ),q)) := by
    apply ContDiff.contMDiff; fun_prop
  have hn : ∀ᶠ q : ℝ in 𝓝 t,|q|<C.radius :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds ht
  have h0 : (0:ℝ)∈Ioo (-2*C.radius) (2*C.radius) := by constructor <;> linarith [C.radius_pos]
  have hts : t∈Ioo (-2*C.radius) (2*C.radius) := by
    constructor <;> linarith [(abs_lt.mp ht).1,(abs_lt.mp ht).2,C.radius_pos]
  have hdA : Injective (mfderiv 𝓘(ℝ,ℝ) planeModel (fun q : ℝ=>(q,(0:ℝ))) t) := by
    apply normed_mfderiv_injective_of_fderiv_injective
    have hd : HasFDerivAt (fun q : ℝ=>(q,(0:ℝ)))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ→L[ℝ]ℝ)) t :=
      (hasFDerivAt_id t).prodMk (hasFDerivAt_const (0:ℝ) t)
    rw [hd.fderiv]
    intro u v he
    exact congrArg Prod.fst he
  have hdB : Injective (mfderiv 𝓘(ℝ,ℝ) planeModel (fun q : ℝ=>((0:ℝ),q)) t) := by
    apply normed_mfderiv_injective_of_fderiv_injective
    have hd : HasFDerivAt (fun q : ℝ=>((0:ℝ),q))
        ((0 : ℝ→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) t :=
      (hasFDerivAt_const (0:ℝ) t).prodMk (hasFDerivAt_id t)
    rw [hd.fderiv]
    intro u v he
    exact congrArg Prod.snd he
  have heA : (C.map ∘ (fun q : ℝ=>(q,(0:ℝ)))) =ᶠ[𝓝 t] A := by
    filter_upwards [hn] with q hq
    exact C.patch.first_edge q hq.le
  have heB : (C.map ∘ (fun q : ℝ=>((0:ℝ),q))) =ᶠ[𝓝 t] B := by
    filter_upwards [hn] with q hq
    exact C.patch.second_edge q hq.le
  have hU : IsOpen (openSquare C.radius) := isOpen_Ioo.prod isOpen_Ioo
  have hKs (z : Plane) (hz : z∈openSquare C.radius) :=
    ((C.patch.smooth_open z hz).contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp)
  have hrA : Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (C.map ∘ (fun q : ℝ=>(q,(0:ℝ)))) t) := by
    rw [mfderiv_comp t (hKs (t,0) ⟨hts,h0⟩) (hA.mdifferentiableAt (by simp))]
    exact (C.frame.injective_derivative (t,0) ⟨hts,h0⟩).comp hdA
  have hrB : Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (C.map ∘ (fun q : ℝ=>((0:ℝ),q))) t) := by
    rw [mfderiv_comp t (hKs (0,t) ⟨h0,hts⟩) (hB.mdifferentiableAt (by simp))]
    exact (C.frame.injective_derivative (0,t) ⟨h0,hts⟩).comp hdB
  rw [heA.mfderiv_eq] at hrA
  rw [heB.mfderiv_eq] at hrB
  constructor
  · intro u v huv
    apply hrA
    change tangentSpaceCast (𝓡∂ 4) (A t) ((C.map ∘ (fun q : ℝ=>(q,(0:ℝ)))) t)
      ((mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A t) u)=_
    rw [huv]
    rfl
  · intro u v huv
    apply hrB
    change tangentSpaceCast (𝓡∂ 4) (B t) ((C.map ∘ (fun q : ℝ=>((0:ℝ),q))) t)
      ((mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) B t) u)=_
    rw [huv]
    rfl

/-- Only the actual endpoint velocities are needed for the two corner
normal vectors. No global extension regularity is assumed. -/
theorem corner_normal_velocities_at_zero {p : X} {A B : ℝ→X} {src : Plane→Plane}
    (C : CornerPiece O T Q S a b p A B src)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A) (hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B)
    (hAs : ∀t,A t∈range (normalSlice O T a)) (hBs : ∀t,B t∈range (normalSlice Q S b)) :
    cornerLowerNormal O T Q S a b C≠0 ∧ cornerUpperNormal O T Q S a b C≠0 := by
  have h0 : (0:ℝ)∈Ioo (-2*C.radius) (2*C.radius) := by constructor <;> linarith [C.radius_pos]
  have hr := corner_curves_regular_local O T Q S a b C (t:=0) (by simpa using C.radius_pos)
  exact ⟨second_curve_coordinate_velocity_ne_zero O T Q S a b C.chart B hB hBs
      isOpen_Ioo (fun t ht=>(C.patch.curves_source t ht).2) h0
      (RawIntervalCorner.velocity_ne_zero_at B 0 hr.2),
    first_curve_coordinate_velocity_ne_zero O T Q S a b C.chart A hA hAs
      isOpen_Ioo (fun t ht=>(C.patch.curves_source t ht).1) h0
      (RawIntervalCorner.velocity_ne_zero_at A 0 hr.1)⟩

end Poincare4D.ActualMatchedWhitneyCollar
