import SphereOriginalChartCore
import OriginalFiniteCollapseCoordinates

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalFiniteSphereChart
open DifferentialGeometry.Homology DifferentialGeometry.LocalDegree DifferentialGeometry.Topology
open ActualSphereFiniteLocalDegree ActualSphereChartLocalIndex ActualSmoothMorseNormalProducts
open ManifoldRelativeImmersion NormalTubeParallelTransversality ActualOriginalNormalTubeCollapse
open ActualWhitneyMeetingEndpointSignComparison ActualTransverseSphereCornerChart
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Actual SAME-e finite chart transfers the independent index to the original ambient-normal map. -/
theorem originalFiniteTargetChart_canonical :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (s : ℝ) (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (e : OnePoint (NormalBall s) ≃ₜ Sphere) (b₀ : NormalBall s),
    let d := actualFiniteSphereChart e b₀;
    let hds := actualFiniteSphereChart_source e b₀;
      d.target=range (Subtype.val : NormalBall s→E) ∧
      (∀ v : NormalBall s,d (e (v : OnePoint (NormalBall s)))=v.val) ∧
      (∀ (x : X) (hx : x∈Q),
        let H := fun z=>d (e (normalTubeCollapse Q S z))
        H x=ambientNormal Q S x ∧ H =ᶠ[𝓝 x] ambientNormal Q S ∧
        ContMDiffAt JFour 𝓘(ℝ,E) ∞ H x ∧
        mfderiv JFour 𝓘(ℝ,E) H x=mfderiv JFour 𝓘(ℝ,E) (ambientNormal Q S) x) ∧
      ∀ (f : C(Sphere,X)) (v : NormalBall s)
        (hf : {z | f z∈range (sliceMap Q S v)}.Finite)
        (p : {z | f z∈range (sliceMap Q S v)})
        (c : OpenPartialHomeomorph Sphere E) (hc : p.val∈c.source),
        let n := fun z=>ambientNormal Q S (f (c.symm z))-v.val
        ∃ hi : isolatedZero n (c p.val),
          actualTubeSourceIndex Q S e f v hf p=
            sphereChartFactor c p.val hc *
              sphereChartFactor d (e (v : OnePoint (NormalBall s)))
                (by rw [hds]; exact ⟨v,rfl⟩) *
              euclideanLocalDegree n (c p.val) hi ∧
          ∀ (_hn : DifferentiableAt ℝ n (c p.val)),
            LinearMap.det (fderiv ℝ n (c p.val)).toLinearMap≠0 →
            actualTubeSourceIndex Q S e f v hf p=
              sphereChartFactor c p.val hc *
                sphereChartFactor d (e (v : OnePoint (NormalBall s)))
                  (by rw [hds]; exact ⟨v,rfl⟩) *
                (SignType.sign (LinearMap.det (fderiv ℝ n (c p.val)).toLinearMap) : ℤ)
 := by
  intro X _ _ _ _ s Q S e b₀
  let d := actualFiniteSphereChart e b₀
  have hds := actualFiniteSphereChart_source e b₀
  refine ⟨actualFiniteSphereChart_target e b₀,actualFiniteSphereChart_value e b₀,?_,?_⟩
  · intro x hx
    exact ⟨finite_chart_collapse_on_tube Q S e b₀ x hx,
      finite_chart_collapse_germ Q S e b₀ x hx,finite_chart_collapse_actual_jet Q S e b₀ x hx⟩
  · intro f v hf p c hc
    let y := e (v : OnePoint (NormalBall s))
    let G := collapsedSphereMap Q S e f
    let hZ := tubeSphereFibreFinite Q S e f v hf
    let pG : sphereFibre G y := (tubeSphereFibreEquiv Q S e f v).symm p
    have hdy : y∈d.source := by rw [hds]; exact ⟨v,rfl⟩
    obtain ⟨hi,hlocal,hsign⟩ := originalSphereChartTarget_holds.2 G y hZ pG c d hc hdy
    have hpF : G p.val=y := pG.property
    have hpread : d (G p.val)=v.val :=
      (congrArg d hpF).trans (actualFiniteSphereChart_value e b₀ v)
    have hpQ : f p.val∈Q := by
      obtain ⟨z,hz⟩ := p.property
      have hq : sliceMap Q S v z∈Q := (S (v,cellSphereDiffeomorph.symm z)).property
      exact hz ▸ hq
    have hcCont : ContinuousAt (fun z=>f (c.symm z)) (c p.val) :=
      f.continuous.continuousAt.comp
        (c.symm.continuousOn.continuousAt (c.open_target.mem_nhds (c.map_source hc)))
    have hcTend : Tendsto (fun z=>f (c.symm z)) (𝓝 (c p.val)) (𝓝 (f p.val)) := by
      change Tendsto (fun z=>f (c.symm z)) (𝓝 (c p.val))
        (𝓝 (f (c.symm (c p.val)))) at hcCont
      simpa only [c.left_inv hc] using hcCont
    have hread := (finite_chart_collapse_germ Q S e b₀ (f p.val) hpQ).comp_tendsto hcTend
    let n := fun z=>ambientNormal Q S (f (c.symm z))-v.val
    have hg : sphereCoordinateCentered G c d p.val =ᶠ[𝓝 (c p.val)] n := by
      filter_upwards [hread] with z hz
      change d (G (c.symm z))-d (G p.val)=ambientNormal Q S (f (c.symm z))-v.val
      change d (G (c.symm z))=ambientNormal Q S (f (c.symm z)) at hz
      rw [hz,hpread]
    have hin : isolatedZero n (c p.val) := (isolatedZero_congr hg).mp hi
    have hdegree := euclideanLocalDegree_congr hi hin hg
    have hidx : actualTubeSourceIndex Q S e f v hf p=
        sphereChartFactor c p.val hc * sphereChartFactor d y hdy *
          euclideanLocalDegree n (c p.val) hin :=
      hlocal.trans (congrArg (fun z=>sphereChartFactor c p.val hc*sphereChartFactor d y hdy*z) hdegree)
    refine ⟨hin,hidx,?_⟩
    intro hn hdet
    rw [hidx,euclideanLocalDegree_eq_sign_det_fderiv hin hn hdet]

/-- Exact frozen existential raw follows from the one actual canonical construction. -/
theorem originalFiniteTargetChartTarget_holds : originalFiniteTargetChartTarget := by
  intro X _ _ _ _ s Q S e b₀
  exact ⟨actualFiniteSphereChart e b₀,actualFiniteSphereChart_source e b₀,
    originalFiniteTargetChart_canonical X s Q S e b₀⟩

end Poincare4D.ActualOriginalFiniteSphereChart
#print axioms Poincare4D.ActualOriginalFiniteSphereChart.originalFiniteTargetChartTarget_holds

#print axioms Poincare4D.ActualOriginalFiniteSphereChart.originalFiniteTargetChart_canonical
