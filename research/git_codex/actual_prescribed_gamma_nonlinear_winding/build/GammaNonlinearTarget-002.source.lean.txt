import SameGAnnularJetMain
import SameGNormalInverseMain
import ActualIntegerFraming
import WindingTwists

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualPrescribedGammaNonlinearWinding
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualAnnularNormalJetIsotopy
open ActualSameGAnnularJetRoom ActualSameGNormalInverseComparison
open ActualIntegerFramingObstruction ActualWhitneyBoundaryFraming

/-- Positive rescaling of the ACTUAL free-normal reading, without normalization. -/
def scaledReading (r : ℝ) (hr : 0<r) (c : C(Circle,Punctured)) : C(Circle,Punctured) where
  toFun u := ⟨r • (c u).val,smul_ne_zero hr.ne' (c u).property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_const : Continuous (fun _ : Circle => r)).smul
      (continuous_subtype_val.comp c.continuous)

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c β a}
  {R : MarkedBoundaryRefinement cap g C c β a S} {U : Set X}

/-- Nonlinear marked Gamma data in the SAME G inverse coordinates. Tangential
base drift is retained. No whole-disk extension or Euler/zero is assumed. -/
structure GammaNonlinearData
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U)
    (M : MarkedBoundaryFrame cap c β) (D : NormalizedMarkedComparison cap P G c β M) where
  jet : SameGAnnularJetRoom cap g C P G c β a S R U Dov
  radius : ℝ
  radius_pos : 0<radius
  radius_lt : radius<jet.jet.room.radius
  normal_nonzero : ∀ (t : unitInterval) (θ : Circle) (w : ℂ),
    w∈ball (0:ℂ) radius → w≠0 →
      (annularJetFamily Dov.coordinates ((t:ℝ),((θ:ℂ),w))).2≠0
  loop : ∀ (r : ℝ),0<r → r<radius → C(Circle,Punctured)
  loop_value : ∀ (r : ℝ) (hr : 0<r) (hlt : r<radius) (θ : Circle),
    (loop r hr hlt θ).val=(Dov.coordinates ((θ:ℂ),r • (1:ℂ))).2
  true_homotopy : ∀ (r : ℝ) (hr : 0<r) (hlt : r<radius),
    (scaledReading r hr D.reading).Homotopic (loop r hr hlt)
  winding : ∀ (r : ℝ) (hr : 0<r) (hlt : r<radius),
    integerWinding (loop r hr hlt)=D.integer.value
  extension_iff : ∀ (r : ℝ) (hr : 0<r) (hlt : r<radius),
    HasNonzeroExtension M.sigma ↔ integerWinding (loop r hr hlt)=0
  prescribed_physical : ∀ (r : ℝ) (_hr : 0<r) (_hlt : r<radius) (θ : Circle),
    G.H (Dov.coordinates ((θ:ℂ),r • (1:ℂ)))=
      markedBoundaryPhysical c β ((θ:ℂ),r • (1:ℂ))
  physical_in_U : ∀ (r : ℝ) (_hr : 0<r) (_hlt : r<radius)
      (t : unitInterval) (θ : Circle),
    G.H (annularJetFamily Dov.coordinates ((t:ℝ),((θ:ℂ),r • (1:ℂ))))∈U

def prescribedGammaNonlinearTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (C : Set ℂ)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (_hfree : G.jets.free.H=G.H)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a)
    (R : MarkedBoundaryRefinement cap g C c β a S) (U : Set X)
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U)
    (M : MarkedBoundaryFrame cap c β) (D : NormalizedMarkedComparison cap P G c β M),
    Nonempty (GammaNonlinearData Dov M D)

end Poincare4D.ActualPrescribedGammaNonlinearWinding
#print axioms Poincare4D.ActualPrescribedGammaNonlinearWinding.prescribedGammaNonlinearTarget
