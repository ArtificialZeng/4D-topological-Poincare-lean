import SupportedRoomRestrictionCore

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

/-- True compact-time/residual-zero tube lemma gives one positive caller cut,
including EMPTY/holey/disconnected residuals, with SAME maps and larger domain. -/
theorem produce_supported_tube_caller_refinement (T : SubcoreTube F R U)
    (C : ResidualFamilyPhysicalRoom T Psi rho) (hR : IsCompact R)
    (V : Set X) (hV : IsOpen V) (hImage : d '' R ⊆ V) :
    Nonempty (SupportedTubeCallerRefinement T Psi rho C V) := by
  let D := C.coordinate.time ×ˢ (C.coordinate.base ×ˢ ball (0:ℂ) C.coordinate.radius)
  have hD : IsOpen D := C.coordinate.time_open.prod (C.coordinate.base_open.prod isOpen_ball)
  let G := D ∩ (fun q : ℝ × (ℂ × ℂ) => F.H (Psi q)) ⁻¹' V
  have hG : IsOpen G := (supported_physical_joint_continuous T C).isOpen_inter_preimage hD hV
  have hK : Icc (0:ℝ) 1 ×ˢ (R ×ˢ ({0} : Set ℂ)) ⊆ G := by
    rintro ⟨t,z,w⟩ ⟨ht,hz,hw⟩
    have hw0 : w = 0 := mem_singleton_iff.mp hw
    subst w
    have hzC := C.coordinate.source_contains hz
    refine ⟨⟨C.coordinate.time_contains ht,hzC,mem_ball_self C.coordinate.radius_pos⟩,?_⟩
    change F.H (Psi (t,(z,0))) ∈ V
    rw [C.physical_zero t (C.coordinate.time_contains ht) z hzC]
    exact hImage ⟨z,hz,rfl⟩
  let assoc : (ℝ × ℂ) × ℂ → ℝ × (ℂ × ℂ) := fun p => (p.1.1,(p.1.2,p.2))
  have ha : Continuous assoc := by fun_prop
  have hRect : (Icc (0:ℝ) 1 ×ˢ R) ×ˢ ({0} : Set ℂ) ⊆ assoc ⁻¹' G := by
    rintro ⟨⟨t,z⟩,w⟩ ⟨⟨ht,hz⟩,hw⟩
    exact hK ⟨ht,hz,hw⟩
  obtain ⟨L,Z,hL,hZ,hIL,h0Z,hLZ⟩ := generalized_tube_lemma (isCompact_Icc.prod hR)
    isCompact_singleton (hG.preimage ha) hRect
  obtain ⟨J,O,_hJ,hO,hIJ,hRO,hJO⟩ := generalized_tube_lemma isCompact_Icc hR hL hIL
  obtain ⟨nu,hNu,hBall⟩ := Metric.mem_nhds_iff.mp (hZ.mem_nhds (h0Z (mem_singleton 0)))
  let rad := min nu (C.coordinate.radius/2)
  have hRad : 0 < rad := lt_min hNu (half_pos C.coordinate.radius_pos)
  have hRadOld : rad < C.coordinate.radius := (min_le_right _ _).trans_lt (half_lt_self C.coordinate.radius_pos)
  let base := O ∩ C.coordinate.base
  have hBase : IsOpen base := hO.inter C.coordinate.base_open
  have hRBase : R ⊆ base := fun z hz => ⟨hRO hz,C.coordinate.source_contains hz⟩
  let N := restrictResidualFamilyRoom T C base hBase hRBase (fun _ hz => hz.2) rad hRad hRadOld
  have hSource : N.coordinate.base ×ˢ ball (0:ℂ) N.coordinate.radius ⊆
      C.coordinate.base ×ˢ ball (0:ℂ) C.coordinate.radius := by
    intro p hp
    exact ⟨hp.1.2,ball_subset_ball hRadOld.le hp.2⟩
  have hRoom : ∀ t ∈ Icc (0:ℝ) 1,
      ∀ p ∈ N.coordinate.base ×ˢ ball (0:ℂ) N.coordinate.radius,(t,p) ∈ G := by
    intro t ht p hp
    change p ∈ base ×ˢ ball (0:ℂ) rad at hp
    have hn : p.2 ∈ ball (0:ℂ) nu := ball_subset_ball (min_le_left _ _) hp.2
    have hh : ((t,p.1),p.2) ∈ L ×ˢ Z := ⟨hJO ⟨hIJ ht,hp.1.1⟩,hBall hn⟩
    exact hLZ hh
  have hInj : InjOn (fun p => F.H (Psi (1,p)))
      (C.coordinate.base ×ˢ ball (0:ℂ) C.coordinate.radius) :=
    injOn_iff_injective.mpr
      (C.physical_open_embedding 1 (C.coordinate.time_contains ⟨zero_le_one,le_rfl⟩)).injective
  exact ⟨{
    room := N
    base_old := fun _ hz => hz.2
    radius_lt := hRadOld
    time_eq := rfl
    source_domain := hSource
    caller_image := fun t ht p hp => (hRoom t ht p hp).2
    larger_joint_continuous := supported_physical_joint_continuous T C
    endpoint_injOn_larger := hInj
  }⟩

theorem supportedTubeCallerRefinementTarget_holds : supportedTubeCallerRefinementTarget := by
  intro X _ _ _ _ d S R U F T Psi rho C hR V hV hImage
  exact produce_supported_tube_caller_refinement T C hR V hV hImage

end Poincare4D.ActualSupportedTubeCallerRefinement
#print axioms Poincare4D.ActualSupportedTubeCallerRefinement.supportedTubeCallerRefinementTarget_holds
