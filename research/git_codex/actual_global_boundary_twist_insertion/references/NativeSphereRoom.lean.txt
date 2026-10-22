import NativeSphereInverse
import OriginalMiddleBaseline
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTwistRoom
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ActualLowerWhitneyRepresentative CanonicalSphereArcNormal

theorem sphere_room_of_curve (γ : ℝ → CellBoundary 3)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) sphereModel ∞ γ)
    (hr : Injective (mfderiv 𝓘(ℝ,ℝ) sphereModel γ (1/2))) : Nonempty (SphereRoom γ) := by
  obtain ⟨G,hp,hform,hsm,hinv⟩ := exists_sphere_inverse γ hγ hr
  obtain ⟨d,hd,hbox⟩ := open_center_box
    (G.open_source.preimage (Homeomorph.prodComm ℝ ℝ).continuous)
    (by simpa using hp)
  have hb : ∀ t v, |t-1/2|<d → |v|<d → (t,v)∈G.source := by
    intro t v ht hv
    exact hbox t v ht hv
  have haxis : ∀ t, |t-1/2|<d → G (t,0)=γ t := by
    intro t ht
    exact (hform (hb t 0 ht (by simpa using hd))).trans (strip_axis γ t)
  refine ⟨⟨d,hd,G,hb,hform,hsm,hinv,canonicalNativeNormal γ,
    canonical_source_normal_of_ambient_formula γ (canonicalNativeNormal γ) (canonicalNativeNormal_inclusion γ hγ),
    haxis,?_⟩⟩
  intro t ht
  refine ⟨haxis t ht,?_⟩
  have hp := hb t 0 ht (by simpa using hd)
  have heq : (G : Plane → CellBoundary 3) =ᶠ[𝓝 (t,0)] gammaStrip γ :=
    Filter.eventuallyEq_of_mem (G.open_source.mem_nhds hp) hform
  have he := heq.mfderiv_eq (I:=planeModel) (I':=sphereModel)
  have hD : mfderiv planeModel sphereModel G (t,0) (0,1)=canonicalNativeNormal γ t := by
    exact (DFunLike.congr_fun he (0,1)).trans (strip_vertical γ t)
  change Eq.ndrec (motive:=fun z=>TangentSpace sphereModel z)
    (mfderiv planeModel sphereModel G (t,0) (0,1)) (haxis t ht)=canonicalNativeNormal γ t
  exact (tangent_transport (haxis t ht) _).trans hD

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold ManifoldRelativeImmersion.JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,ManifoldRelativeImmersion.JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,ManifoldRelativeImmersion.JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}

theorem actualSphereRoomTarget_holds : actualSphereRoomTarget (O:=O) (T:=T) (Q:=Q) (S:=S) (a:=a) (b:=b) := by
  intro A γL γR E
  exact sphere_room_of_curve γL (actual_ribbon_curve_smooth E.edges.F.P)
    (same_original_left_gamma_regular A E (1/2) (by constructor <;> norm_num))

/-- Original marked input consumer: no smoothness, regularity, field or room premise. -/
theorem original_sphere_room (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) : Nonempty (SphereRoom γL) :=
  actualSphereRoomTarget_holds A γL γR E
end Poincare4D.ActualNativeTwistRoom
