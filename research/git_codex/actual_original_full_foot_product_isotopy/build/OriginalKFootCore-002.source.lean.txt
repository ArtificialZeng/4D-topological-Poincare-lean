import OriginalKFootTarget
import FootProductIsotopyMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFootProductIsotopy
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalResidualNormalTubes
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop ActualOriginalFootProduct
open ActualNativeNormalLinearization ActualOriginalJointPlumbing ActualOriginalFiniteCollars
open ActualFootIsotopyAnnularControl
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ → X} {S : Set ℂ} {F : FullDiskNormalFamily d S}
  {e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞}
  {N : Set X} {center : ℂ} {r coordRadius : ℝ} {right : Bool}



lemma isotopy_slice_smooth (B : CollarBundle X)
    (P : FootProductIsotopy B.selected.foot B.selected.product (footDomain B.selected.foot))
    (t : ℝ) (ht : t∈P.time) : ContDiffOn ℝ ∞
      (fun p => kIsotopy B.selected.product.K B.center (t,p)) (P.base ×ˢ ball (0:ℂ) P.radius) :=
  P.joint_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hp => ⟨ht,hp⟩)

lemma isotopy_slice_native (B : CollarBundle X)
    (P : FootProductIsotopy B.selected.foot B.selected.product (footDomain B.selected.foot))
    (t : ℝ) (ht : t∈P.time) : ContMDiffOn (IPlane.prod IPlane) (IPlane.prod IPlane) ∞
      (fun p => kIsotopy B.selected.product.K B.center (t,p)) (P.base ×ˢ ball (0:ℂ) P.radius) :=
  product_native_smooth (isotopy_slice_smooth B P t ht)

lemma isotopy_physical_native (B : CollarBundle X)
    (P : FootProductIsotopy B.selected.foot B.selected.product (footDomain B.selected.foot))
    (t : ℝ) (ht : t∈P.time) : ContMDiffOn (IPlane.prod IPlane) JFour ∞
      (fun p => B.F.H (kIsotopy B.selected.product.K B.center (t,p)))
      (P.base ×ˢ ball (0:ℂ) P.radius) :=
  B.selected.foot.room.footTube.smooth_on.comp (isotopy_slice_native B P t ht)
    (fun _ hp => B.selected.foot.room.product_in_tube (P.old_domain t ht hp))

theorem produce_original_k_foot_branch (B : CollarBundle X) : Nonempty (OriginalKFootBranch B) := by
  let E := B.selected.foot
  let K := B.selected.product
  have hV : IsOpen (footDomain E) := E.room.base_open.prod isOpen_ball
  have hFoot : (fun z : ℂ => (z,(0:ℂ))) '' closedBall B.center B.P.plumbing.radius⊆footDomain E := by
    rintro p ⟨z,hz,rfl⟩
    exact ⟨E.room.foot_inside hz,mem_ball_self E.room.normalRadius_pos⟩
  obtain ⟨P⟩ := footProductIsotopyTarget_holds X B.d B.S B.F B.P.plumbing.normalForm.chart
    B.P.neighborhood B.center B.P.plumbing.radius B.P.plumbing.normalForm.radius B.side E K
    (footDomain E) hV hFoot
  obtain ⟨A⟩ := produce_foot_isotopy_annular_control B (footDomain E) P
  obtain ⟨C⟩ := produce_closed_foot_isotopy_annular_control B (footDomain E) P A
  exact ⟨{
    isotopy := P,annulus := A,closed := C
    native_smooth := isotopy_slice_native B P
    physical_native_smooth := isotopy_physical_native B P
    native_horizontal := fun t ht z hz a => by
      change ((show (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) from
        mfderiv (IPlane.prod IPlane) (IPlane.prod IPlane)
          (fun p => kIsotopy B.selected.product.K B.center (t,p)) (z,0)) (a,0))=(a,0)
      exact (congrArg (fun L : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) => L (a,0))
        (product_native_derivative _ _)).trans (P.horizontal t ht z hz a) }⟩

theorem allOriginalKFootIsotopiesTarget_holds : allOriginalKFootIsotopiesTarget := by
  intro X _ _ _ _ cap g S C J D B i
  exact produce_original_k_foot_branch (branchBundle D i (B i))

end Poincare4D.ActualFootProductIsotopy
#print axioms Poincare4D.ActualFootProductIsotopy.allOriginalKFootIsotopiesTarget_holds
