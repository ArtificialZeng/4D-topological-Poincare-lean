import EndpointNormalGauge
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! A true relative nonlinear endpoint patch. Its smooth cutoff interpolates
actual maps, and all blended derivatives are proved invertible on a uniform
endpoint window. A tangent-shear first-jet condition is sufficient; no
invertibility of an arbitrary convex combination is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CleanArcRealization
open Set Metric Topology Function Filter
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

def axis (t : ℝ) : FourSpace := ((t : Plane),0)

def endpointBlend (F₀ F₁ : FourSpace → FourSpace) (β : ℝ → ℝ) (p : FourSpace) : FourSpace :=
  (1-β p.1.re) • F₀ p+β p.1.re • F₁ p

theorem endpointBlend_axis (F₀ F₁ : FourSpace → FourSpace) (β : ℝ → ℝ)
    (heq : ∀ t : ℝ,F₁ (axis t)=F₀ (axis t)) (t : ℝ) :
    endpointBlend F₀ F₁ β (axis t)=F₀ (axis t) := by
  simp only [endpointBlend,heq]
  module

theorem endpointBlend_surface (F₀ F₁ : FourSpace → FourSpace) (β : ℝ → ℝ)
    (heq : ∀ z : Plane,F₁ (z,0)=F₀ (z,0)) (z : Plane) :
    endpointBlend F₀ F₁ β (z,0)=F₀ (z,0) := by
  simp only [endpointBlend,heq]
  module

theorem contDiff_endpointBlend {F₀ F₁ : FourSpace → FourSpace} {β : ℝ → ℝ}
    (hF₀ : ContDiff ℝ ∞ F₀) (hF₁ : ContDiff ℝ ∞ F₁) (hβ : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ (endpointBlend F₀ F₁ β) :=
  ((contDiff_const.sub (hβ.comp (Complex.reCLM.contDiff.comp contDiff_fst))).smul hF₀).add
    ((hβ.comp (Complex.reCLM.contDiff.comp contDiff_fst)).smul hF₁)

theorem hasFDerivAt_endpointBlend_axis {F₀ F₁ : FourSpace → FourSpace} {β : ℝ → ℝ}
    (hF₀ : ContDiff ℝ ∞ F₀) (hF₁ : ContDiff ℝ ∞ F₁) (hβ : ContDiff ℝ ∞ β)
    (heq : ∀ t : ℝ,F₁ (axis t)=F₀ (axis t)) (t : ℝ) :
    HasFDerivAt (endpointBlend F₀ F₁ β)
      ((1-β t) • fderiv ℝ F₀ (axis t)+β t • fderiv ℝ F₁ (axis t)) (axis t) := by
  have hb := ((hβ.comp (Complex.reCLM.contDiff.comp contDiff_fst)).differentiable
    (by simp) (axis t)).hasFDerivAt
  have h0 := (hF₀.differentiable (by simp) (axis t)).hasFDerivAt
  have h1 := (hF₁.differentiable (by simp) (axis t)).hasFDerivAt
  have he : F₁ (((t : Plane),0) : FourSpace)=F₀ (((t : Plane),0) : FourSpace) := heq t
  convert ((hb.const_sub 1).smul h0).add (hb.smul h1) using 1
  · rfl
  · ext p <;> simp [axis,he] <;> module

/-- All interpolation parameters share a genuine open interval of invertible
derivatives. Compactness is used only for the actual parameter interval. -/
theorem exists_uniform_endpoint_window {F₀ F₁ : FourSpace → FourSpace}
    (hF₀ : ContDiff ℝ ∞ F₀) (hF₁ : ContDiff ℝ ∞ F₁) (e : ℝ)
    (E : FourSpace ≃L[ℝ] FourSpace) (T : Plane →L[ℝ] Plane)
    (h₀ : fderiv ℝ F₀ (axis e)=E.toContinuousLinearMap)
    (h₁ : fderiv ℝ F₁ (axis e)=
      E.toContinuousLinearMap.comp (tangentShear T 1).toContinuousLinearMap) :
    ∃ ε : ℝ,0<ε ∧ ∀ c ∈ Icc (0 : ℝ) 1,∀ t : ℝ,|t-e|≤ε →
      Function.Injective ((1-c) • fderiv ℝ F₀ (axis t)+c • fderiv ℝ F₁ (axis t)) := by
  let A : ℝ × ℝ → FourSpace →L[ℝ] FourSpace := fun p =>
    (1-p.1) • fderiv ℝ F₀ (axis p.2)+p.1 • fderiv ℝ F₁ (axis p.2)
  have haxis : Continuous axis := Complex.continuous_ofReal.prodMk continuous_const
  have hd₀ : ContDiff ℝ ∞ (fderiv ℝ F₀) := hF₀.fderiv_right (by simp)
  have hd₁ : ContDiff ℝ ∞ (fderiv ℝ F₁) := hF₁.fderiv_right (by simp)
  have hA : Continuous A :=
    ((continuous_const.sub continuous_fst).smul
      ((hd₀.continuous.comp haxis).comp continuous_snd)).add
    (continuous_fst.smul ((hd₁.continuous.comp haxis).comp continuous_snd))
  let O : Set (ℝ × ℝ) := {p | Function.Injective (A p)}
  have hO : IsOpen O := ContinuousLinearMap.isOpen_injective.preimage hA
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ {e}
  have hK : IsCompact K := isCompact_Icc.prod isCompact_singleton
  have hKO : K⊆O := by
    rintro ⟨c,t⟩ ⟨hc,ht⟩
    have ht' : t=e := ht
    subst t
    change Function.Injective ((1-c) • fderiv ℝ F₀ (axis e)+c • fderiv ℝ F₁ (axis e))
    rw [h₀,h₁]
    exact convex_tangent_frames_injective E T c
  obtain ⟨ε,hε,hsub⟩ := hK.exists_cthickening_subset_open hO hKO
  refine ⟨ε,hε,?_⟩
  intro c hc t ht
  change (c,t)∈O
  apply hsub
  apply mem_cthickening_of_dist_le (c,t) (c,e) ε K ⟨hc,rfl⟩
  simpa [Prod.dist_eq,Real.dist_eq,abs_of_nonneg hε.le] using ht

/-- The resulting actual map agrees with the prescribed nonlinear endpoint
germ, is fixed off an arbitrarily short longitudinal window, and remains a
local diffeomorphism along the entire arc. -/
theorem exists_endpoint_germ_patch {F₀ F₁ : FourSpace → FourSpace}
    (hF₀ : ContDiff ℝ ∞ F₀) (hF₁ : ContDiff ℝ ∞ F₁)
    (heq : ∀ t : ℝ,F₁ (axis t)=F₀ (axis t))
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (fderiv ℝ F₀ (axis t)))
    (e : ℝ) (E : FourSpace ≃L[ℝ] FourSpace) (T : Plane →L[ℝ] Plane)
    (h₀ : fderiv ℝ F₀ (axis e)=E.toContinuousLinearMap)
    (h₁ : fderiv ℝ F₁ (axis e)=
      E.toContinuousLinearMap.comp (tangentShear T 1).toContinuousLinearMap)
    (d : ℝ) (hd : 0<d) :
    ∃ F : FourSpace → FourSpace,ContDiff ℝ ∞ F ∧
      (∀ t : ℝ,F (axis t)=F₀ (axis t)) ∧
      ((∀ z : Plane,F₁ (z,0)=F₀ (z,0)) → ∀ z : Plane,F (z,0)=F₀ (z,0)) ∧
      (F=ᶠ[𝓝 (axis e)] F₁) ∧
      (∀ p : FourSpace,d≤|p.1.re-e| → F p=F₀ p) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        IsLocalDiffeomorphAt 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞ F (axis t)) := by
  obtain ⟨ε,hε,hwindow⟩ := exists_uniform_endpoint_window hF₀ hF₁ e E T h₀ h₁
  let r := min ε d/2
  have hr : 0<r := by dsimp [r]; positivity
  have hmin : 0≤min ε d := (lt_min hε hd).le
  have hrmin : r≤min ε d := by dsimp [r]; exact half_le_self hmin
  have hrε : r≤ε := hrmin.trans (min_le_left _ _)
  have hrd : r≤d := hrmin.trans (min_le_right _ _)
  let β : ContDiffBump e := ⟨r/2,r,by positivity,by linarith⟩
  let F := endpointBlend F₀ F₁ β
  have hF : ContDiff ℝ ∞ F := contDiff_endpointBlend hF₀ hF₁ β.contDiff
  refine ⟨F,hF,endpointBlend_axis F₀ F₁ β heq,?_,?_,?_,?_⟩
  · intro hz z
    exact endpointBlend_surface F₀ F₁ β hz z
  · have hn : {p : FourSpace | |p.1.re-e|<r/2}∈𝓝 (axis e) := by
      exact (isOpen_lt (continuous_abs.comp ((Complex.reCLM.continuous.comp continuous_fst).sub continuous_const))
        continuous_const).mem_nhds (by simpa [axis] using (half_pos hr))
    filter_upwards [hn] with p hp
    have hb : β p.1.re=1 := β.one_of_mem_closedBall (by simpa [β,mem_closedBall,Real.dist_eq] using hp.le)
    simp [F,endpointBlend,hb]
  · intro p hp
    have hb : β p.1.re=0 := β.zero_of_le_dist (by simpa [β,Real.dist_eq] using hrd.trans hp)
    simp [F,endpointBlend,hb]
  · intro t ht
    let L := (1-β t) • fderiv ℝ F₀ (axis t)+β t • fderiv ℝ F₁ (axis t)
    have hL : Function.Injective L := by
      by_cases hb : β t=0
      · simpa [L,hb] using hreg t ht
      · apply hwindow (β t) ⟨β.nonneg,β.le_one⟩ t
        have htr : |t-e|<r := by
          have hm := (β.support_eq ▸ hb : t∈Metric.ball e β.rOut)
          simpa [β,mem_ball,Real.dist_eq] using hm
        exact htr.le.trans hrε
    let A := (LinearEquiv.ofInjectiveEndo L.toLinearMap hL).toContinuousLinearEquiv
    exact DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv
      F hF.contMDiff.contMDiffOn isOpen_univ (axis t) (mem_univ _) A
        (hasFDerivAt_endpointBlend_axis hF₀ hF₁ β.contDiff heq t).hasMFDerivAt

end Poincare4D.CleanArcRealization
