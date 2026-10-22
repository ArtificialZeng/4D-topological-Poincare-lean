import TriangularDeterminant
import DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible
import DifferentialGeometry.Topology.Manifold.SmoothOrientationPullback
import DifferentialGeometry.Topology.Manifold.SmoothOrientationComparison
import DifferentialGeometry.Topology.Manifold.SmoothOrientationComposition
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace
open scoped ContDiff Manifold Topology
namespace Poincare4D.ActualOrientedPlumbingSigns
open ActualGlobalPlumbingCompatibility ActualTriangularPlumbingIsotopy
open ManifoldRelativeImmersion ActualImmersionSelfPairs OriginalRawGenericWhitneyFilling
open DifferentialGeometry.Topology.Manifold
abbrev Ambient := CoreReembedding.WhitneyGeneralPosition.Ambient
abbrev EFour := EuclideanSpace ℝ (Fin 4)
local instance : ChartedSpace Ambient Ambient := chartedSpaceSelf Ambient
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ}

def freeRoom (F : FreeImmersion d S) : Opens Ambient :=
  ⟨F.Omega ×ˢ Metric.ball (0:ℂ) F.rho,F.open_Omega.prod Metric.isOpen_ball⟩

theorem freeRoom_smooth (F : FreeImmersion d S) :
    ContMDiff ICoord JFour ∞ (fun p : freeRoom F => F.H p.val) := by
  have hf : ContMDiff (IPlane.prod IPlane) JFour ∞ (fun p : freeRoom F => F.H p.val) := by
    intro p
    exact (F.smooth.contMDiffAt ((freeRoom F).isOpen.mem_nhds p.property)).comp p
      (contMDiff_subtype_val (I := IPlane.prod IPlane) (U := freeRoom F)).contMDiffAt
  unfold IPlane at hf
  rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod] at hf
  exact hf

theorem freeRoom_bijective (F : FreeImmersion d S) (p : freeRoom F) :
    Bijective (mfderiv ICoord JFour (fun p : freeRoom F => F.H p.val) p) := by
  rw [DifferentialGeometry.mfderiv_restrict_open]
  have hi := F.rank p.val p.property
  unfold IPlane at hi
  rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod] at hi
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank ℝ Ambient = Module.finrank ℝ EFour by
      simp [Ambient,EFour,Module.finrank_prod,Complex.finrank_real_complex])).mp hi⟩

def freeDerivative (F : FreeImmersion d S) (p : freeRoom F) : Ambient ≃L[ℝ] EFour :=
  differentialEquivOfBijective ICoord JFour (fun p : freeRoom F => F.H p.val)
    (freeRoom_bijective F) p

theorem freeDerivative_apply (F : FreeImmersion d S) (p : freeRoom F) (v : Ambient) :
    freeDerivative F p v = mfderiv ICoord JFour F.H p.val v := by
  change mfderiv ICoord JFour (fun p : freeRoom F => F.H p.val) p v = _
  rw [DifferentialGeometry.mfderiv_restrict_open]
  rfl

def ambientSmoothOrientation (oX : DifferentialGeometry.ManifoldOrientation JFour X 4) :
    SmoothOrientation JFour X :=
  smoothOrientationOfManifoldOrientation JFour (by simpa using oX)

def freePullbackOrientation (F : FreeImmersion d S)
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4) :
    SmoothOrientation ICoord (freeRoom F) :=
  pullbackSmoothOrientation ICoord JFour (fun p : freeRoom F => F.H p.val)
    (freeRoom_smooth F) (freeRoom_bijective F) (ambientSmoothOrientation oX)

/-- The canonical tangent coordinates on an open Euclidean set have identity
chart derivative. No connectedness of the open set is asserted. -/
theorem openEuclidean_orientation_locallyConstant (U : Opens Ambient)
    (o : SmoothOrientation ICoord U) : IsLocallyConstant o.val := by
  apply isLocallyConstant_of_open_neighborhoods
  intro p
  let V : Opens U := ⟨(chartAt Ambient p).source,(chartAt Ambient p).open_source⟩
  refine ⟨V,mem_chart_source Ambient p,?_⟩
  have h := o.property p
  have he : (fun x : V => Orientation.map (Fin (Module.finrank ℝ Ambient))
      (preferredChartTangentEquiv ICoord p x.val x.property).toLinearEquiv (o.val x.val)) =
      (fun x : V => o.val x.val) := by
    funext x
    rw [preferredChartTangentEquiv_open,preferredChartTangentEquiv_model]
    change Orientation.map _ (LinearEquiv.refl ℝ Ambient) (o.val x.val) = _
    rw [Orientation.map_refl]
    rfl
  exact he ▸ h

def freeZeroPoint (F : FreeImmersion d S) (z : S) : freeRoom F :=
  ⟨(z.val,0),F.source_sub z.property,Metric.mem_ball_self F.rho_pos⟩

theorem freeZeroPoint_continuous (F : FreeImmersion d S) : Continuous (freeZeroPoint F) :=
  (continuous_subtype_val.prodMk continuous_const).subtype_mk _

theorem freePullback_zero_eq [PreconnectedSpace S] (F : FreeImmersion d S)
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4) (x y : S) :
    (freePullbackOrientation F oX).val (freeZeroPoint F x) =
      (freePullbackOrientation F oX).val (freeZeroPoint F y) :=
  ((openEuclidean_orientation_locallyConstant (freeRoom F) (freePullbackOrientation F oX)).comp_continuous (freeZeroPoint_continuous F)).apply_eq_of_preconnectedSpace x y

theorem freeDerivative_actual (F : FreeImmersion d S) (p : freeRoom F) :
    (freeDerivative F p).toContinuousLinearMap =
      mfderiv (IPlane.prod IPlane) JFour F.H p.val := by
  unfold IPlane
  rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
  apply ContinuousLinearMap.ext
  intro v
  exact freeDerivative_apply F p v

end Poincare4D.ActualOrientedPlumbingSigns
