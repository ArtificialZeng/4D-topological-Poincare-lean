import TwoCapSphereTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualTwoCapCompressionSphere
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualRoundedCompressionProfiles ActualIncomingImmersedCap
open ActualPhaseLiftCompression ActualCompressionWholeImage

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold JFour ∞ X]

/-- SAME fixed old numerical profiles and ONE honest supplied cap. No successful
joint smoothness or branch rank is an input. Both phase lifts retain the SAME source. -/
def fixedProfileCapRankTarget : Prop :=
  ∀ (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (R ε : ℝ) (_hR : 0<R) (_hε : 0<ε) (_hεR : ε<R) (_hsmall : ε<1/4)
    (_hsrc : NativeImmersedCap.annulus R⊆c.source)
    (β : Circle) (δ a b : ℝ) (_hδ : 0<δ) (_hδπ : δ<Real.pi)
    (_hprofiles : fixedProfileFacts ε δ a b)
    (d : ℂ → X) (_hd : ContMDiff IPlane JFour ∞ d)
    (_hrank : ∀ z∈closedBall (0:ℂ) 1,Injective (mfderiv IPlane JFour d z))
    (_hcol : ∀ z : ℂ,|‖z‖-1|<ε → d z=c (z,(β:ℂ))),
    ContMDiff ((𝓘(ℝ,ℝ)).prod IPlane) JFour ∞ (jointCap c d ε β) ∧
    (∀ p : CellBoundary 3,Injective (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) JFour
      (roundedCompressionMap c d ε β (phaseClock δ b) (radialProfile a b)) p)) ∧
    (∀ p : CellBoundary 3,Injective (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) JFour
      (roundedCompressionMap c d ε β (fun h=>phaseClock δ b h-2*Real.pi)
        (radialProfile a b)) p))

end Poincare4D.ActualTwoCapCompressionSphere
#print axioms Poincare4D.ActualTwoCapCompressionSphere.fixedProfileCapRankTarget

namespace Poincare4D.ActualTwoCapCompressionSphere
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualRoundedCompressionProfiles ActualIncomingImmersedCap
open ActualPhaseLiftCompression ActualCompressionWholeImage

/-- Evaluate the given whole-sphere bound at a genuine SAME-source height point.
No new profile or alternative parametrization is selected. -/
theorem fixedProfile_scalar_margin {ε δ a b : ℝ}
    (hFacts : fixedProfileFacts ε δ a b) :
    ∀ h : ℝ, |h|≤b →
      |radialProfile a b h * Real.sqrt (1-h^2)-1|<ε/4 := by
  rcases hFacts with ⟨ha,hab,hbh,_hθ,_hell,hpos,_hlow,_hhigh,_hclock,_houter,_hinner,hm⟩
  intro h hh
  have hb : 0<b := ha.trans hab
  have hsq : h^2≤b^2 := by
    rw [←sq_abs h]
    exact pow_le_pow_left₀ (abs_nonneg h) hh 2
  have hh0 : 0≤1-h^2 := by nlinarith
  let q : EuclideanSpace ℝ (Fin 3) := !₂[Real.sqrt (1-h^2),0,h]
  have hq : ‖q‖=1 := by
    have h2 : ‖q‖^2=1 := by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
      simp only [q,Real.norm_eq_abs,sq_abs]
      simp
      nlinarith [Real.sq_sqrt hh0]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2
  let p : CellBoundary 3 := ⟨q,hq⟩
  have hsh : CompressionSphere.sh p=h := by simp [CompressionSphere.sh,p,q]
  have hp : |CompressionSphere.sh p|≤b := by simpa only [hsh] using hh
  have hm' := hm p hp
  rw [norm_smul,Real.norm_of_nonneg (hpos _).le,sphere_horizontal_radius,hsh] at hm'
  exact hm'

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold JFour ∞ X]

/-- The actual fixed-profile producer. Both seams use their genuine flat jets;
the upper clock is shifted only by its literal constant 2π. -/
theorem actual_fixed_profile_cap_rank : fixedProfileCapRankTarget (X:=X) := by
  intro c R ε hR hε hεR hsmall hsrc β δ a b _hδ _hδπ hFacts d hd hrank hcol
  have hm := fixedProfile_scalar_margin hFacts
  obtain ⟨hJ,hDrank,_⟩ := jointCollarTarget_holds X c R ε hR hε hεR hsmall
    hsrc β d hd hrank hcol
  rcases hFacts with ⟨ha,hab,hbh,hθ,hell,hpos,_hlow,_hhigh,hclock,_houter,_hinner,hsphere⟩
  have hb : 0<b := ha.trans hab
  have hbranch (k : ℝ) (p : CellBoundary 3) :
      Injective (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) JFour
        (roundedCompressionMap c d ε β (fun h=>phaseClock δ b h-k)
          (radialProfile a b)) p) := by
    have hθk : ContDiff ℝ ∞ (fun h : ℝ=>phaseClock δ b h-k) := hθ.sub contDiff_const
    by_cases hp : |CompressionSphere.sh p|<b
    · exact roundedCompressionMap_rank_middle c d hR hε hεR hsrc β hθk hell p
        (by simpa only [deriv_sub_const] using (hclock _ hp).ne')
        (hpos _).ne' (hsphere p hp.le)
    · have hp' : b≤|CompressionSphere.sh p| := le_of_not_gt hp
      have hn : CompressionSphere.sh p≠0 := by
        intro he
        rw [he,abs_zero] at hp'
        linarith
      exact roundedCompressionMap_rank_cap c d ε β hθk hell hJ p
        (by simpa only [deriv_sub_const] using phaseClock_deriv_flat δ hb hp')
        (radialProfile_deriv_flat hab hbh hp') (radialProfile_outer hab hp')
        (ActualCompressionHemisphereRank.original_capCoord_derivative_injective p hn)
        (hDrank _ _ (capCoord_in_rank_region hε hab hb hbh hm p hp'))
  refine ⟨hJ,?_,?_⟩
  · intro p
    have he : (fun h : ℝ=>phaseClock δ b h-(0:ℝ))=phaseClock δ b := by
      funext h
      exact sub_zero _
    have hh := hbranch 0 p
    rw [he] at hh
    exact hh
  · exact hbranch (2*Real.pi)

end Poincare4D.ActualTwoCapCompressionSphere
#print axioms Poincare4D.ActualTwoCapCompressionSphere.fixedProfile_scalar_margin
#print axioms Poincare4D.ActualTwoCapCompressionSphere.actual_fixed_profile_cap_rank
