import GammaComplementTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualPrescribedGammaComplementHomotopy
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualSameGProtectedAmbientCollar
open ActualAnnularNormalJetIsotopy ActualSameGNormalInverseComparison
open ActualIntegerFramingObstruction ActualPrescribedGammaNonlinearWinding

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c β a}
  {R : MarkedBoundaryRefinement cap g C c β a S} {U : Set X}
  (Dov : SameGMarkedOverlap cap g C P G c β a S R U)
  (B : ProtectedAmbientCollar Dov) {M : MarkedBoundaryFrame cap c β}
  (D : NormalizedMarkedComparison cap P G c β M)

theorem graph_eq_fibre (r : ℝ) (θ : Circle) :
    graphPoint G D r θ=G.H (fibreNormalJet Dov.coordinates ((θ:ℂ),r • (1:ℂ))) := by
  apply congrArg G.H
  apply Prod.ext
  · rfl
  · change r • (D.reading θ).val=normalBlock Dov.coordinates (θ:ℂ) (r • (1:ℂ))
    rw [map_smul,actual_normal_reading Dov D θ]

theorem scalar_closed {r : ℝ} (hr : 0<r) (hlt : r<B.sigma) :
    r • (1:ℂ)∈closedBall (0:ℂ) B.sigma := by
  apply mem_closedBall_zero_iff.mpr
  rw [norm_smul,Real.norm_of_nonneg hr.le,norm_one,mul_one]
  exact hlt.le

theorem marked_domain {r : ℝ} (hr : 0<r) (hlt : r<B.sigma) (θ : Circle) :
    ((θ:ℂ),r • (1:ℂ))∈markedBoundaryAnnulus Dov.placed.placed.child.delta ×ˢ
      ball (0:ℂ) Dov.placed.placed.child.radius := by
  refine ⟨ActualSameGAnnularJetRoom.actual_circle_in_base Dov θ.property,?_⟩
  apply mem_ball_zero_iff.mpr
  rw [norm_smul,Real.norm_of_nonneg hr.le,norm_one,mul_one]
  exact hlt.trans B.sigma_lt_child

theorem graph_terminal {r : ℝ} (hr : 0<r) (hlt : r<B.sigma) (θ : Circle) :
    B.H 1 (graphPoint G D r θ)=markedBoundaryPhysical c β ((θ:ℂ),r • (1:ℂ)) := by
  rw [graph_eq_fibre Dov D]
  exact B.terminal θ θ.property (r • (1:ℂ)) (scalar_closed Dov B hr hlt)

theorem endpoint_avoids {r : ℝ} (hr : 0<r) (hlt : r<B.sigma) (θ : Circle) :
    markedBoundaryPhysical c β ((θ:ℂ),r • (1:ℂ))∉cap '' disk ∧
      markedBoundaryPhysical c β ((θ:ℂ),r • (1:ℂ))∉g '' C := by
  have hp := marked_domain Dov B hr hlt θ
  constructor
  · rintro ⟨z,hz,he⟩
    have hn := ((Dov.placed.placed.whole_cap_recognition _ hp z hz).mp he.symm).1
    exact (smul_ne_zero hr.ne' one_ne_zero) hn
  · intro hg
    exact Dov.placed.placed.whole_product_clear _ hp (Or.inr hg)

/-- Compact support INSIDE U implies genuine forward/backward U invariance;
no global continuity of an arbitrary extension of G.H is presumed. -/
theorem ambient_mem_U (t : ℝ) (p : X) : B.H t p∈U ↔ p∈U := by
  constructor
  · intro h
    by_contra hp
    have hout : p∉B.support := fun hs => hp (B.support_in_U hs)
    rw [(B.outside_support t).1 hout] at h
    exact hp h
  · intro hp
    by_contra hn
    have hout : B.H t p∉B.support := fun hs => hn (B.support_in_U hs)
    have hi := (B.outside_support t).2 hout
    have he : p=B.H t p := ((B.H t).symm_apply_apply p).symm.trans hi
    rw [←he] at hn
    exact hn hp

theorem graph_avoids {r : ℝ} (hr : 0<r) (hlt : r<B.sigma) (θ : Circle) :
    graphPoint G D r θ∉cap '' disk ∧ graphPoint G D r θ∉g '' C := by
  have he := graph_terminal Dov B D hr hlt θ
  have hn := endpoint_avoids Dov B hr hlt θ
  constructor
  · rintro ⟨z,hz,hzq⟩
    apply hn.1
    refine ⟨z,hz,?_⟩
    rw [←he,←hzq,B.fixed_cap 1 z hz]
  · rintro ⟨z,hz,hzq⟩
    apply hn.2
    refine ⟨z,hz,?_⟩
    rw [←he,←hzq,B.fixed_g 1 z hz]

theorem graph_continuous {r : ℝ} (hr : 0<r) (hlt : r<B.sigma) :
    Continuous (graphPoint G D r) := by
  have hc : Continuous (fun θ : Circle => markedBoundaryPhysical c β ((θ:ℂ),r • (1:ℂ))) :=
    Dov.placed.placed.child.smooth.continuousOn.comp_continuous
      (continuous_subtype_val.prodMk continuous_const) (fun θ => marked_domain Dov B hr hlt θ)
  have he (θ : Circle) : (B.H 1).symm
      (markedBoundaryPhysical c β ((θ:ℂ),r • (1:ℂ)))=graphPoint G D r θ := by
    rw [←graph_terminal Dov B D hr hlt θ]
    exact (B.H 1).symm_apply_apply _
  exact ((B.H 1).symm.continuous.comp hc).congr he

theorem ambient_graph_in_complement {r : ℝ} (hr : 0<r) (hlt : r<B.sigma)
    (t : ℝ) (θ : Circle) :
    B.H t (graphPoint G D r θ)∈protectedComplement cap g C U := by
  have he := graph_terminal Dov B D hr hlt θ
  have heU : markedBoundaryPhysical c β ((θ:ℂ),r • (1:ℂ))∈U :=
    Dov.placed.product_in_open (marked_domain Dov B hr hlt θ)
  have hpU : graphPoint G D r θ∈U := (ambient_mem_U Dov B 1 _).mp (he ▸ heU)
  have hn := graph_avoids Dov B D hr hlt θ
  refine ⟨(ambient_mem_U Dov B t _).mpr hpU,?_,?_⟩
  · rintro ⟨z,hz,hzq⟩
    apply hn.1
    exact ⟨z,hz,(B.H t).injective ((B.fixed_cap t z hz).trans hzq)⟩
  · rintro ⟨z,hz,hzq⟩
    apply hn.2
    exact ⟨z,hz,(B.H t).injective ((B.fixed_g t z hz).trans hzq)⟩

end Poincare4D.ActualPrescribedGammaComplementHomotopy
