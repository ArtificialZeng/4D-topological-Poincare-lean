import ResidualFamilyPhysicalTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualResidualFamilyPhysicalRoom
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalResidualNormalTubes ActualOriginalFootProduct
open ActualUniformZeroFamilyRoom
variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ → X} {S R : Set ℂ} {U : Set X} {F : FullDiskNormalFamily d S}
variable {Psi : ℝ × (ℂ × ℂ) → ℂ × ℂ} {rho : ℝ}
variable (T : SubcoreTube F R U)
  (C : UniformZeroFamilyRoom Psi T.base rho R (T.base ×ˢ ball (0:ℂ) T.radius))

lemma residual_slice_smooth (t : ℝ) (ht : t ∈ C.time) :
    ContDiffOn ℝ ∞ (fun p => Psi (t,p)) (C.base ×ˢ ball (0:ℂ) C.radius) :=
  C.joint_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hp => ⟨ht,hp⟩)

lemma residual_coordinate_native (t : ℝ) (ht : t ∈ C.time) :
    ContMDiffOn (IPlane.prod IPlane) (IPlane.prod IPlane) ∞ (fun p => Psi (t,p))
      (C.base ×ˢ ball (0:ℂ) C.radius) :=
  product_native_smooth (residual_slice_smooth T C t ht)

lemma residual_coordinate_local (t : ℝ) (ht : t ∈ C.time) :
    IsLocalDiffeomorphOn (IPlane.prod IPlane) (IPlane.prod IPlane) ∞ (fun p => Psi (t,p))
      (C.base ×ˢ ball (0:ℂ) C.radius) := by
  intro p
  have hi : (mfderiv (IPlane.prod IPlane) (IPlane.prod IPlane) (fun q => Psi (t,q)) p.val).IsInvertible := by
    have hi' : (show (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) from
        mfderiv (IPlane.prod IPlane) (IPlane.prod IPlane) (fun q => Psi (t,q)) p.val).IsInvertible :=
      (congrArg (fun L : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) => L.IsInvertible)
        (product_native_derivative (fun q => Psi (t,q)) p.val)).mpr
        (C.derivative_invertible t ht p.val p.property)
    exact hi'
  exact DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
    (C.base_open.prod isOpen_ball) p.property (residual_coordinate_native T C t ht) hi

/-- Actual old tube embedding composed with an actual new coordinate embedding
cod-restricted to the SAME old whole-product domain. -/
lemma residual_physical_embedding (t : ℝ) (ht : t ∈ C.time) :
    IsOpenEmbedding (fun p : C.base ×ˢ ball (0:ℂ) C.radius => F.H (Psi (t,p.val))) := by
  let f : (C.base ×ˢ ball (0:ℂ) C.radius) → (T.base ×ˢ ball (0:ℂ) T.radius) := fun p =>
    ⟨Psi (t,p.val),C.image_in t ht p.property⟩
  have hopen : IsOpen (T.base ×ˢ ball (0:ℂ) T.radius) := T.base_open.prod isOpen_ball
  have hf : IsOpenEmbedding f :=
    IsOpenEmbedding.of_comp f hopen.isOpenEmbedding_subtypeVal (C.open_embedding t ht)
  exact T.open_embedding.comp hf

lemma residual_physical_native (t : ℝ) (ht : t ∈ C.time) :
    ContMDiffOn (IPlane.prod IPlane) JFour ∞ (fun p => F.H (Psi (t,p)))
      (C.base ×ˢ ball (0:ℂ) C.radius) :=
  T.smooth_on.comp (residual_coordinate_native T C t ht) (C.image_in t ht)

lemma residual_physical_local (t : ℝ) (ht : t ∈ C.time) :
    IsLocalDiffeomorphOn (IPlane.prod IPlane) JFour ∞ (fun p => F.H (Psi (t,p)))
      (C.base ×ˢ ball (0:ℂ) C.radius) := by
  intro p
  exact IsLocalDiffeomorphAt.comp JFour X
    (residual_coordinate_local T C t ht p)
    (T.local_diffeomorph ⟨Psi (t,p.val),C.image_in t ht p.property⟩)

/-- TRUE native chain in the standard Euclidean tangent representation.
The new normal derivative is composed with the actual coordinate derivative. -/
lemma residual_physical_chain (t : ℝ) (ht : t ∈ C.time) (p : ℂ × ℂ)
    (hp : p ∈ C.base ×ˢ ball (0:ℂ) C.radius) :
    (show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv (IPlane.prod IPlane) JFour (fun q => F.H (Psi (t,q))) p) =
      (show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv (IPlane.prod IPlane) JFour F.H (Psi (t,p))).comp
        (fderiv ℝ (fun q => Psi (t,q)) p) := by
  have hPsi := (residual_coordinate_native T C t ht).contMDiffAt
    ((C.base_open.prod isOpen_ball).mem_nhds hp)
  have hH := T.smooth_on.contMDiffAt
    ((T.base_open.prod isOpen_ball).mem_nhds (C.image_in t ht hp))
  have hc := mfderiv_comp p (hH.mdifferentiableAt (by simp)) (hPsi.mdifferentiableAt (by simp))
  have hc' : (show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv (IPlane.prod IPlane) JFour (fun q => F.H (Psi (t,q))) p) =
      (show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv (IPlane.prod IPlane) JFour F.H (Psi (t,p))).comp
        (show (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) from
          mfderiv (IPlane.prod IPlane) (IPlane.prod IPlane) (fun q => Psi (t,q)) p) := hc
  rw [product_native_derivative] at hc'
  exact hc'

lemma residual_physical_rank (t : ℝ) (ht : t ∈ C.time) (p : ℂ × ℂ)
    (hp : p ∈ C.base ×ˢ ball (0:ℂ) C.radius) :
    Injective (mfderiv (IPlane.prod IPlane) JFour (fun q => F.H (Psi (t,q))) p) := by
  obtain ⟨L,hL⟩ := C.derivative_invertible t ht p hp
  have hi : Injective (fderiv ℝ (fun q => Psi (t,q)) p) := by
    rw [←hL]
    exact L.injective
  intro a b hab
  have hc := residual_physical_chain T C t ht p hp
  have ha := congrArg (fun M : (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) => M a) hc
  have hb := congrArg (fun M : (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) => M b) hc
  exact hi ((T.full_rank (Psi (t,p)) (C.image_in t ht hp)) (ha.symm.trans (hab.trans hb)))

lemma residual_physical_zero_chain (t : ℝ) (ht : t ∈ C.time) (z : ℂ) (hz : z ∈ C.base) :
    (show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv (IPlane.prod IPlane) JFour (fun q => F.H (Psi (t,q))) (z,0)) =
      (show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv (IPlane.prod IPlane) JFour F.H (z,0)).comp
        (fderiv ℝ (fun q => Psi (t,q)) (z,0)) := by
  have hc := residual_physical_chain T C t ht (z,0) ⟨hz,mem_ball_self C.radius_pos⟩
  rw [C.zero t ht z hz] at hc
  exact hc

end Poincare4D.ActualResidualFamilyPhysicalRoom
#print axioms Poincare4D.ActualResidualFamilyPhysicalRoom.residual_physical_zero_chain
#print axioms Poincare4D.ActualResidualFamilyPhysicalRoom.residual_physical_rank
