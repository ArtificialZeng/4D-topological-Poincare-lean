import I3CUpperCrossings
import I3CShellRegular

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open scoped unitInterval

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open I3DiskSource I3NativePeriodic I3Middle I3StrictLower I3SmoothMiddle I3UpperSide I3AttachingCircle I3AttachingAnnulus
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
variable {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
  {s : Side} {p q : W U} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
  {D : EmbeddedLowerMiddle T}

theorem marked_boundary_regular_of_upper (E : FullLowerEmbedding D) (K : FullUpperEmbedding T)
    (hK : UpperFrontierRegular K) :
    ∀ z : Circle, N.ρ (diskBoundaryRead E K z) = N.c →
      mfderiv (𝓡 1) 𝓘(ℝ) (N.ρ ∘ diskBoundaryRead E K) z ≠ 0 := by
  intro z hz hZero
  obtain ⟨θ,hθ₁,hRep⟩ := circle_representative (markedCircleParam.symm z)
  let j : ℝ → Circle := markedCircleParam ∘ circleParam
  have hj : ContMDiff 𝓘(ℝ,ℝ) (𝓡 1) ∞ j :=
    markedCircleParam.contMDiff.comp AddCircle.contMDiff_coe
  have hzj : j θ = z := (congrArg markedCircleParam hRep).trans (markedCircleParam.apply_symm_apply z)
  have hEq (t : ℝ) : diskBoundaryRead E K (j t) = actualAngular E K t := by
    change actualCircle E K (markedCircleParam.symm (markedCircleParam (circleParam t))) = _
    rw [Diffeomorph.symm_apply_apply]
    rfl
  have hValue : N.ρ (actualAngular E K θ) = N.c := (congrArg N.ρ (hEq θ)).symm.trans (hzj ▸ hz)
  by_cases hHalf : (θ : ℝ) ≤ 1/2
  · let t : unitInterval := ⟨2*(θ:ℝ),⟨by linarith [θ.property.1],by linarith⟩⟩
    have h := angularRead_lower E.improved.lower K.upper t
    have ht : lowerPhase t = (θ:ℝ) := by change 2*(θ:ℝ)/2 = _; ring
    rw [ht] at h
    change actualAngular E K θ = E.improved.lower t at h
    have hgt : N.c < N.ρ (E.improved.lower t) := (E.improved.lower_in_strict_band t).1
    exact hgt.ne ((congrArg N.ρ h).symm.trans hValue).symm
  · have hθ : (θ : ℝ) ∈ Ioo (1/2) 1 := ⟨lt_of_not_ge hHalf,hθ₁⟩
    let a (v : ℝ) := 2 + (-2)*v
    have hat (v : ℝ) (hv : v ∈ Ioo (1/2) 1) : a v ∈ Icc 0 1 :=
      ⟨by dsimp [a]; linarith [hv.2],by dsimp [a]; linarith [hv.1]⟩
    have hUpper (v : ℝ) (hv : v ∈ Ioo (1/2) 1) :
        actualAngular E K v = K.real_read (a v) := by
      let t : unitInterval := ⟨a v,hat v hv⟩
      have ht : upperPhase t = v := by change 1-(2+(-2)*v)/2 = v; ring
      have he := angularRead_upper E.improved.lower K.upper t
      rw [ht] at he
      exact he.trans (K.real_path t).symm
    have hReg := hK (a θ) (hat θ hθ) ((congrArg N.ρ (hUpper θ hθ)).symm.trans hValue)
    have hR : ContDiff ℝ ∞ (N.ρ ∘ K.real_read) := contMDiff_iff_contDiff.mp (N.smooth.comp K.smooth)
    have ha : HasDerivAt a (-2) (θ:ℝ) := by
      have ht := (hasDerivAt_const (θ : ℝ) (2:ℝ)).add ((hasDerivAt_id (θ:ℝ)).const_mul (-2))
      rw [mul_one,zero_add] at ht
      exact ht
    have hComp := ((hR.differentiable (by simp) (a θ)).hasDerivAt.comp (θ:ℝ) ha)
    have hAgree : (N.ρ ∘ K.real_read) ∘ a =ᶠ[𝓝 (θ:ℝ)] (N.ρ ∘ diskBoundaryRead E K) ∘ j := by
      filter_upwards [isOpen_Ioo.mem_nhds hθ] with v hv
      exact congrArg N.ρ ((hUpper v hv).symm.trans (hEq v).symm)
    have hd := (hComp.congr_of_eventuallyEq hAgree.symm).deriv
    have hm := mfderiv_comp (θ:ℝ)
      ((N.smooth.comp (diskBoundaryRead_smooth E K)).mdifferentiableAt (by simp) (x := j θ))
      (hj.mdifferentiableAt (by simp) (x := (θ : ℝ)))
    have hM : mfderiv (𝓡 1) 𝓘(ℝ) (N.ρ ∘ diskBoundaryRead E K) (j θ) = 0 := hzj.symm ▸ hZero
    rw [hM,ContinuousLinearMap.zero_comp,mfderiv_eq_fderiv] at hm
    have he := DFunLike.congr_fun hm (1:ℝ)
    have he' : deriv ((N.ρ ∘ diskBoundaryRead E K) ∘ j) θ = 0 := by
      change fderiv ℝ ((N.ρ ∘ diskBoundaryRead E K) ∘ j) θ 1 = 0 at he
      exact he
    have hNZ : deriv (N.ρ ∘ K.real_read) (a θ) * (-2) ≠ 0 := mul_ne_zero hReg (by norm_num)
    exact hNZ (hd.symm.trans he')

theorem actual_admitted_annulus_of_prepared_pair (E : FullLowerEmbedding D)
    (K : FullUpperEmbedding T) :
    ∃ K' : FullUpperEmbedding T, UpperFrontierRegular K' ∧ EqOn K'.upper K.upper (Icc T.a T.d)ᶜ ∧
      ∃ M : OriginalMarkedAnnulus E K', AdmittedCollar M := by
  obtain ⟨K',hr,hSame⟩ := regular_upper_embedding K
  obtain ⟨M⟩ := markedAnnulusLeaf_holds E K'
  obtain ⟨M',_,_,had⟩ := admit_actual_marked_annulus_of_boundary_regular M
    (marked_boundary_regular_of_upper E K' hr)
  exact ⟨K',hr,hSame,M',had⟩

end Poincare4D.H1.Handle.I3C
