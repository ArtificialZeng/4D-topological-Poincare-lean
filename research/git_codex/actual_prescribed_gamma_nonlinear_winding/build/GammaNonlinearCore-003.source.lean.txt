import GammaNormalRoom
import GammaLoopScaling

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

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c β a}
  {R : MarkedBoundaryRefinement cap g C c β a S} {U : Set X}
  (Dov : SameGMarkedOverlap cap g C P G c β a S R U)
  (M : MarkedBoundaryFrame cap c β) (D : NormalizedMarkedComparison cap P G c β M)
  (J : SameGAnnularJetRoom cap g C P G c β a S R U Dov)
  (e : ℝ) (he : 0<e) (heJ : e<J.jet.room.radius)
  (hno : ∀ (t : unitInterval) (θ : Circle) (w : ℂ),w∈ball (0:ℂ) e → w≠0 →
    (annularJetFamily Dov.coordinates ((t:ℝ),((θ:ℂ),w))).2≠0)

theorem scalar_normal_mem (heJ : e<J.jet.room.radius) {r : ℝ} (hr : 0<r) (hlt : r<e) :
    r • (1:ℂ)∈ball (0:ℂ) J.jet.room.radius := by
  apply mem_ball_zero_iff.mpr
  rw [norm_smul,Real.norm_of_nonneg hr.le,norm_one,mul_one]
  exact hlt.trans heJ

def actualGammaTrace (r : ℝ) (hr : 0<r) (hlt : r<e) :
    C(unitInterval × Circle,Punctured) where
  toFun p := ⟨(annularJetFamily Dov.coordinates ((p.1:ℝ),((p.2:ℂ),r • (1:ℂ)))).2,
    hno p.1 p.2 (r • (1:ℂ))
      (by apply mem_ball_zero_iff.mpr; rw [norm_smul,Real.norm_of_nonneg hr.le,norm_one,mul_one]; exact hlt)
      (smul_ne_zero hr.ne' one_ne_zero)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hh := J.jet.room.joint_smooth.continuousOn
    have hin : Continuous (fun p : unitInterval × Circle => ((p.1:ℝ),((p.2:ℂ),r • (1:ℂ)))) := by fun_prop
    exact (hh.comp_continuous hin (by
      intro p
      exact ⟨J.jet.room.time_contains p.1.property,
        J.jet.room.source_contains p.2.property,scalar_normal_mem Dov J e heJ hr hlt⟩)).snd

def actualGammaLoop (r : ℝ) (hr : 0<r) (hlt : r<e) : C(Circle,Punctured) :=
  (actualGammaTrace Dov J e heJ hno r hr hlt).comp
    ⟨fun θ => (1,θ),continuous_const.prodMk continuous_id⟩

def actualGammaHomotopy (r : ℝ) (hr : 0<r) (hlt : r<e) :
    (scaledReading r hr D.reading).Homotopy (actualGammaLoop Dov J e heJ hno r hr hlt) where
  toFun := actualGammaTrace Dov J e heJ hno r hr hlt
  continuous_toFun := (actualGammaTrace Dov J e heJ hno r hr hlt).continuous
  map_zero_left := by
    intro θ
    apply Subtype.ext
    change (annularJetFamily Dov.coordinates (0,((θ:ℂ),r • (1:ℂ)))).2=r • (D.reading θ).val
    rw [J.jet.initial]
    change normalBlock Dov.coordinates (θ:ℂ) (r • (1:ℂ))=r • (D.reading θ).val
    rw [map_smul,actual_normal_reading Dov D θ]
  map_one_left := by
    intro θ
    rfl

theorem actualGammaLoop_value (r : ℝ) (hr : 0<r) (hlt : r<e) (θ : Circle) :
    (actualGammaLoop Dov J e heJ hno r hr hlt θ).val=
      (Dov.coordinates ((θ:ℂ),r • (1:ℂ))).2 := by
  change (annularJetFamily Dov.coordinates (1,((θ:ℂ),r • (1:ℂ)))).2=_
  rw [J.jet.terminal]

theorem actualGammaLoop_winding (r : ℝ) (hr : 0<r) (hlt : r<e) :
    integerWinding (actualGammaLoop Dov J e heJ hno r hr hlt)=D.integer.value := by
  calc
    _=integerWinding (scaledReading r hr D.reading) :=
      (integerWinding_homotopy ⟨actualGammaHomotopy Dov M D J e heJ hno r hr hlt⟩).symm
    _=integerWinding D.reading := scaledReading_winding r hr D.reading
    _=D.integer.value := D.integer.value_eq_integerWinding.symm

end Poincare4D.ActualPrescribedGammaNonlinearWinding
