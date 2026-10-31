import GammaComplementCore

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

def gammaComplementPath (r : ℝ) (hr : 0<r) (hlt : r<B.sigma) :
    C(unitInterval × Circle,protectedComplement cap g C U) where
  toFun q := ⟨B.H (q.1:ℝ) (graphPoint G D r q.2),
    ambient_graph_in_complement Dov B D hr hlt q.1 q.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact B.joint_forward.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        ((graph_continuous Dov B D hr hlt).comp continuous_snd))

theorem prescribedGammaComplementTarget_holds : prescribedGammaComplementTarget := by
  intro X _ _ _ _ cap g C P G c β a S R U Dov B M D
  have he : B.sigma/2<B.sigma := half_lt_self B.sigma_pos
  refine ⟨{
    radius := B.sigma/2
    radius_pos := half_pos B.sigma_pos
    radius_lt := he
    path := fun r hr hlt => gammaComplementPath Dov B D r hr (hlt.trans he)
    initial := ?_
    terminal := ?_
    ambient := fun _ _ _ _ => rfl
    winding := ?_
  }⟩
  · intro r hr hlt θ
    change B.H 0 (graphPoint G D r θ)=graphPoint G D r θ
    rw [B.initial]
    rfl
  · intro r hr hlt θ
    exact graph_terminal Dov B D hr (hlt.trans he) θ
  · intro r hr _
    exact (scaledReading_winding r hr D.reading).trans D.integer.value_eq_integerWinding.symm

end Poincare4D.ActualPrescribedGammaComplementHomotopy
#print axioms Poincare4D.ActualPrescribedGammaComplementHomotopy.prescribedGammaComplementTarget_holds
