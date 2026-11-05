import MaskedTwoCapSphereTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualMaskedTwoCapSphere
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility
open ActualSameGMixedHitContinuation ActualOriginalMixedHitApplication
open ActualTwoCapCompressionSphere ActualIncomingJointCollar ActualRoundedCompressionProfiles
open ActualPhaseLiftCompression
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {P : IsolatedDoublePointPacket cap sourceDisk}

/-- The actual old mask vanishes on the whole retained protected source. -/
theorem mask_zero_on_protectedSource
    (G : CompatiblePlumbingData cap sourceDisk P) (χ : ℂ → ℝ) (ao : ℝ)
    (hsupport : tsupport χ⊆G.Omega \ protectedSource ao)
    (z : ℂ) (hz : z∈protectedSource ao) : χ z=0 := by
  by_contra hn
  exact (hsupport (subset_closure (show z∈Function.support χ from hn))).2 hz

/-- Literal common collar for ALL parameters, not just source-set image agreement. -/
theorem maskedParallel_literal_collar
    (G : CompatiblePlumbingData cap sourceDisk P) (χ : ℂ → ℝ)
    (ao : ℝ) (hao : 0<ao) (hao1 : ao<1)
    (hsupport : tsupport χ⊆G.Omega \ protectedSource ao)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    {ε : ℝ} (hεao : ε<ao/2) (β : Circle)
    (hcol : ∀ z : ℂ, |‖z‖-1|<ε → cap z=c (z,(β:ℂ)))
    (v z : ℂ) (hz : |‖z‖-1|<ε) : maskedParallel G χ v z=c (z,(β:ℂ)) := by
  have hK : z∈protectedSource ao :=
    original_annulus_in_protectedSource ao hao hao1 (hz.trans hεao)
  have hzero := mask_zero_on_protectedSource G χ ao hsupport z hK
  simp only [maskedParallel,hzero,↓reduceIte]
  exact hcol z hz

theorem masked_neg_mem
    (G : CompatiblePlumbingData cap sourceDisk P) (v : ℂ) (hv : v∈ball (0:ℂ) G.rho) :
    -v∈ball (0:ℂ) G.rho := by
  simpa only [mem_ball_zero_iff,norm_neg] using hv

/-- Genuine joint positive family from the actual joint-on-open source map. -/
theorem masked_joint_positive
    (G : CompatiblePlumbingData cap sourceDisk P) (χ : ℂ → ℝ)
    (hj : ContMDiffOn (IPlane.prod IPlane) JFour ∞
      (fun p : ℂ × ℂ=>maskedParallel G χ p.2 p.1)
      (univ ×ˢ ball (0:ℂ) G.rho)) :
    Continuous (fun q : ball (0:ℂ) G.rho × ℂ=>maskedParallel G χ q.1.val q.2) := by
  apply hj.continuousOn.comp_continuous
    (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
  exact fun q=>⟨mem_univ q.2,q.1.property⟩

/-- Negation stays in the SAME radius and gives a genuine joint other cap family. -/
theorem masked_joint_negative
    (G : CompatiblePlumbingData cap sourceDisk P) (χ : ℂ → ℝ)
    (hj : ContMDiffOn (IPlane.prod IPlane) JFour ∞
      (fun p : ℂ × ℂ=>maskedParallel G χ p.2 p.1)
      (univ ×ˢ ball (0:ℂ) G.rho)) :
    Continuous (fun q : ball (0:ℂ) G.rho × ℂ=>maskedParallel G χ (-q.1.val) q.2) := by
  apply hj.continuousOn.comp_continuous
    (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst).neg)
  exact fun q=>⟨mem_univ q.2,masked_neg_mem G q.1.val q.1.property⟩

theorem time_parameter_mem
    (G : CompatiblePlumbingData cap sourceDisk P) (v : ℂ)
    (hv : v∈ball (0:ℂ) G.rho) (t : unitInterval) :
    (t:ℝ) • v∈ball (0:ℂ) G.rho :=
  maskedParallel_normal_mem G (fun _=>(t:ℝ)) (fun _=>t.property) v hv 0

end Poincare4D.ActualMaskedTwoCapSphere
#print axioms Poincare4D.ActualMaskedTwoCapSphere.maskedParallel_literal_collar
#print axioms Poincare4D.ActualMaskedTwoCapSphere.masked_joint_positive
#print axioms Poincare4D.ActualMaskedTwoCapSphere.masked_joint_negative
#print axioms Poincare4D.ActualMaskedTwoCapSphere.time_parameter_mem
