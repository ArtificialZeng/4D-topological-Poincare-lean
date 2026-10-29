import SupportedTubeCallerRefinementTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSupportedTubeCallerRefinement
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalResidualNormalTubes ActualUniformZeroFamilyRoom
open ActualResidualFamilyPhysicalRoom
variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ → X} {S R : Set ℂ} {U : Set X} {F : FullDiskNormalFamily d S}
variable {Psi : ℝ × (ℂ × ℂ) → ℂ × ℂ} {rho : ℝ}
variable (T : SubcoreTube F R U) (C : ResidualFamilyPhysicalRoom T Psi rho)

/-- TRUE joint physical continuity: only the actual old T smooth domain is used,
and coordinate.image_in places every joint point there. -/
lemma supported_physical_joint_continuous :
    ContinuousOn (fun q : ℝ × (ℂ × ℂ) => F.H (Psi q))
      (C.coordinate.time ×ˢ (C.coordinate.base ×ˢ ball (0:ℂ) C.coordinate.radius)) :=
  T.smooth_on.continuousOn.comp C.coordinate.joint_smooth.continuousOn
    (fun q hq => C.coordinate.image_in q.1 hq.1 hq.2)

/-- Restriction preserves the SAME maps and actual native/physical evidence;
this does not assert that Psi preserves the new source product. -/
def restrictResidualFamilyRoom (O : Set ℂ) (hO : IsOpen O) (hRO : R ⊆ O)
    (hOld : O ⊆ C.coordinate.base) (r : ℝ) (hr : 0 < r) (hrOld : r < C.coordinate.radius) :
    ResidualFamilyPhysicalRoom T Psi rho := by
  have hDomain : O ×ˢ ball (0:ℂ) r ⊆ C.coordinate.base ×ˢ ball (0:ℂ) C.coordinate.radius :=
    fun p hp => ⟨hOld hp.1,ball_subset_ball hrOld.le hp.2⟩
  have hJoint : C.coordinate.time ×ˢ (O ×ˢ ball (0:ℂ) r) ⊆
      C.coordinate.time ×ˢ (C.coordinate.base ×ˢ ball (0:ℂ) C.coordinate.radius) :=
    fun q hq => ⟨hq.1,hDomain hq.2⟩
  let inc : (O ×ˢ ball (0:ℂ) r) → (C.coordinate.base ×ˢ ball (0:ℂ) C.coordinate.radius) :=
    Set.inclusion hDomain
  have hInc : IsOpenEmbedding inc := IsOpenEmbedding.of_comp inc
    (C.coordinate.base_open.prod isOpen_ball).isOpenEmbedding_subtypeVal
    (hO.prod isOpen_ball).isOpenEmbedding_subtypeVal
  let A : UniformZeroFamilyRoom Psi T.base rho R (T.base ×ˢ ball (0:ℂ) T.radius) := {
    base := O,base_open := hO,source_contains := hRO,base_old := hOld.trans C.coordinate.base_old
    radius := r,radius_pos := hr,radius_lt := hrOld.trans C.coordinate.radius_lt
    time := C.coordinate.time,time_open := C.coordinate.time_open,time_contains := C.coordinate.time_contains
    joint_smooth := C.coordinate.joint_smooth.mono hJoint
    zero := fun t ht z hz => C.coordinate.zero t ht z (hOld hz)
    derivative_invertible := fun t ht p hp => C.coordinate.derivative_invertible t ht p (hDomain hp)
    local_homeomorph := fun t ht p hp => C.coordinate.local_homeomorph t ht p (hDomain hp)
    open_embedding := fun t ht => (C.coordinate.open_embedding t ht).comp hInc
    augmented_injective := C.coordinate.augmented_injective.mono hJoint
    image_in := fun t ht p hp => C.coordinate.image_in t ht (hDomain hp)
  }
  exact {
    coordinate := A
    coordinate_native_smooth := fun t ht => (C.coordinate_native_smooth t ht).mono hDomain
    coordinate_local_diffeomorph := fun t ht p => C.coordinate_local_diffeomorph t ht ⟨p.val,hDomain p.property⟩
    physical_open_embedding := fun t ht => (C.physical_open_embedding t ht).comp hInc
    physical_native_smooth := fun t ht => (C.physical_native_smooth t ht).mono hDomain
    physical_local_diffeomorph := fun t ht p => C.physical_local_diffeomorph t ht ⟨p.val,hDomain p.property⟩
    physical_full_rank := fun t ht p hp => C.physical_full_rank t ht p (hDomain hp)
    physical_image := fun t ht p hp => C.physical_image t ht (hDomain hp)
    physical_zero := fun t ht z hz => C.physical_zero t ht z (hOld hz)
    physical_chain := fun t ht p hp => C.physical_chain t ht p (hDomain hp)
    zero_chain := fun t ht z hz => C.zero_chain t ht z (hOld hz)
  }

end Poincare4D.ActualSupportedTubeCallerRefinement
#print axioms Poincare4D.ActualSupportedTubeCallerRefinement.supported_physical_joint_continuous
#print axioms Poincare4D.ActualSupportedTubeCallerRefinement.restrictResidualFamilyRoom
