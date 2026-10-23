import OriginalCornerOpenIdentity
import OriginalSourceOpenAxis

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualOriginalStationaryOpenGerm
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open NormalTubeParallelTransversality ActualNativeStartData PrescribedLocalCornerPatch
open ActualOriginalStationarySourceChart ActualHalfDiskLensCoordinates
open ActualHalfDiskSmoothDomainExtension WhitneyBoundaryRealization
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b}

/-- The original matched data supplies a genuine shared open parameter germ.
Both the source chart and the final global disk are the same selected objects. -/
theorem originalStationaryOpenGermTarget_holds : originalStationaryOpenGermTarget := by
  intro X _ _ _ _ r s O T Q S a b A γL γR E W F N B
  obtain ⟨c,haxis,hclock⟩ := exists_original_source_open_axis γL γR E
  obtain ⟨U,hU,hIU,hβ⟩ := beta_left_open W.collar B
  let τ : ℝ → ℝ := fun t => (t+1)/2
  let J : Set ℝ := (τ ⁻¹' U ∩ UpperArc.circle ⁻¹' preservedStrip) ∩
    (fun t : ℝ => (t:ℂ)) ⁻¹' c.target
  have hτ : Continuous τ := (continuous_id.add continuous_const).div_const 2
  have hJ : IsOpen J := ((hU.preimage hτ).inter
    (preservedStrip_isOpen.preimage UpperArc.contDiff_circle.continuous)).inter
      (c.open_target.preimage Complex.continuous_ofReal)
  have hIJ : Icc (-1:ℝ) 1 ⊆ J := by
    intro t ht
    have hu : τ t ∈ Icc (0:ℝ) 1 := by
      change (t+1)/2 ∈ Icc (0:ℝ) 1
      constructor <;> linarith [ht.1,ht.2]
    refine ⟨⟨hIU hu,?_⟩,?_⟩
    · change -(1/2:ℝ) < (UpperArc.circle t).im
      linarith [UpperArc.circle_im_nonneg ht]
    · have hc := c.map_source (hclock ⟨τ t,hu⟩).1
      rw [(hclock ⟨τ t,hu⟩).2] at hc
      change ((2*τ t-1:ℝ):ℂ) ∈ c.target at hc
      have he : 2*τ t-1 = t := by dsimp [τ]; ring
      change (t:ℂ) ∈ c.target
      rw [he] at hc
      exact hc
  refine ⟨c,J,hJ,hIJ,fun t ht => ht.2,haxis,hclock,?_⟩
  intro t ht
  have hd : globalHalfDiskMap B.beta (UpperArc.circle t) =
      B.beta (planeCoordinates.symm (diam (τ t))) := by
    rw [globalHalfDiskMap_eqOn B.beta ht.1.2]
    change B.beta (planeCoordinates.symm (originalCoordinates (UpperArc.circle t))) = _
    rw [originalCoordinates_circle]
  rw [haxis]
  exact (E.edges.F.left_arc (τ t)).trans ((hβ (τ t) ht.1.1).symm.trans hd.symm)

end Poincare4D.ActualOriginalStationaryOpenGerm
