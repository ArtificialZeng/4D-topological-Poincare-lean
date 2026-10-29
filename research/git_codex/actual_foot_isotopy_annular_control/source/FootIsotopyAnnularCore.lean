import FootIsotopyAnnularTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFootIsotopyAnnularControl
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalFiniteCollars
open ActualOriginalResidualPlumbingOverlap ActualFootProductIsotopy
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

lemma actual_source_circle_compact (B : CollarBundle X) :
    IsCompact (sphere B.center B.P.plumbing.radius) :=
  isCompact_sphere _ _

/-- Existing annular data supplies the actual old zero circle for every time. -/
lemma actual_circle_zero_in_old (B : CollarBundle X) (V : Set (ℂ × ℂ))
    (P : FootProductIsotopy B.selected.foot B.selected.product V)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {z : ℂ}
    (hz : z ∈ sphere B.center B.P.plumbing.radius) :
    kIsotopy B.selected.product.K B.center (t,(z,0)) ∈
      B.T.base ×ˢ ball (0:ℂ) B.T.radius := by
  rw [P.zero t (P.time_contains ht) z (P.foot_inside (sphere_subset_closedBall hz))]
  exact ⟨B.selected.annular.annulus_base (B.selected.annular.circle_inside hz),
    mem_ball_self B.T.radius_pos⟩

/-- Joint time/circle openness gives uniform positive whole-annulus old-tube
control. No old residual control is assumed over the interior of the foot. -/
theorem produce_foot_isotopy_annular_control (B : CollarBundle X) (V : Set (ℂ × ℂ))
    (P : FootProductIsotopy B.selected.foot B.selected.product V) :
    Nonempty (FootIsotopyAnnularControl B V P) := by
  let D := P.time ×ˢ (P.base ×ˢ ball (0:ℂ) P.radius)
  have hD : IsOpen D := P.time_open.prod (P.base_open.prod isOpen_ball)
  let Q := D ∩ (kIsotopy B.selected.product.K B.center) ⁻¹'
    (B.T.base ×ˢ ball (0:ℂ) B.T.radius)
  have hQ : IsOpen Q := P.joint_smooth.continuousOn.isOpen_inter_preimage
    hD (B.T.base_open.prod isOpen_ball)
  have hCircle := actual_source_circle_compact B
  have hKQ : Icc (0:ℝ) 1 ×ˢ (sphere B.center B.P.plumbing.radius ×ˢ ({0} : Set ℂ)) ⊆ Q := by
    rintro ⟨t,z,w⟩ ⟨ht,hz,hw⟩
    have hw0 : w = 0 := mem_singleton_iff.mp hw
    subst w
    exact ⟨⟨P.time_contains ht,P.foot_inside (sphere_subset_closedBall hz),
      mem_ball_self P.radius_pos⟩,actual_circle_zero_in_old B V P ht hz⟩
  let assoc : (ℝ × ℂ) × ℂ → ℝ × (ℂ × ℂ) := fun p => (p.1.1,(p.1.2,p.2))
  have ha : Continuous assoc := by fun_prop
  have hRect : (Icc (0:ℝ) 1 ×ˢ sphere B.center B.P.plumbing.radius) ×ˢ ({0} : Set ℂ) ⊆
      assoc ⁻¹' Q := by
    rintro ⟨⟨t,z⟩,w⟩ ⟨⟨ht,hz⟩,hw⟩
    exact hKQ ⟨ht,hz,hw⟩
  obtain ⟨C,Z,hC,hZ,hIC,h0Z,hCZ⟩ := generalized_tube_lemma (isCompact_Icc.prod hCircle)
    isCompact_singleton (hQ.preimage ha) hRect
  obtain ⟨J,O,_hJ,hO,hIJ,hSO,hJO⟩ := generalized_tube_lemma isCompact_Icc hCircle hC hIC
  obtain ⟨eps,hEps,hThick⟩ := hCircle.exists_thickening_subset_open hO hSO
  let width := min eps (B.selected.overlap.width/2)
  have hWidth : 0 < width := lt_min hEps (half_pos B.selected.overlap.width_pos)
  have hWidthLt : width < B.selected.overlap.width :=
    (min_le_right _ _).trans_lt (half_lt_self B.selected.overlap.width_pos)
  have hAnn : sourceAnnulus B.center B.P.plumbing.radius width ⊆ O :=
    (thickening_mono (min_le_left _ _) _).trans hThick
  obtain ⟨nu,hNu,hBall⟩ := Metric.mem_nhds_iff.mp (hZ.mem_nhds (h0Z (mem_singleton 0)))
  let radius := min nu (min (P.radius/2) (B.selected.overlap.radius/2))
  have hRadius : 0 < radius := lt_min hNu
    (lt_min (half_pos P.radius_pos) (half_pos B.selected.overlap.radius_pos))
  have hRadiusLt : radius < P.radius := (min_le_right _ _).trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self P.radius_pos))
  have hRadiusOld : radius < B.selected.overlap.radius := (min_le_right _ _).trans_lt
    ((min_le_right _ _).trans_lt (half_lt_self B.selected.overlap.radius_pos))
  have hRoom : ∀ t ∈ Icc (0:ℝ) 1,
      ∀ p ∈ sourceAnnulus B.center B.P.plumbing.radius width ×ˢ ball (0:ℂ) radius,
      (t,p) ∈ Q := by
    intro t ht p hp
    have hn : p.2 ∈ ball (0:ℂ) nu := ball_subset_ball (min_le_left _ _) hp.2
    have hh : ((t,p.1),p.2) ∈ C ×ˢ Z := ⟨hJO ⟨hIJ ht,hAnn hp.1⟩,hBall hn⟩
    exact hCZ hh
  exact ⟨{
    width := width
    width_pos := hWidth
    width_lt := hWidthLt
    radius := radius
    radius_pos := hRadius
    radius_lt := hRadiusLt
    radius_old_lt := hRadiusOld
    source_subset := fun p hp => (hRoom 0 ⟨le_rfl,zero_le_one⟩ p hp).1.2
    old_domain := fun t ht p hp => (hRoom t ht p hp).2
  }⟩

theorem footIsotopyAnnularControlTarget_holds : footIsotopyAnnularControlTarget := by
  intro X _ _ _ _ B V P
  exact produce_foot_isotopy_annular_control B V P

end Poincare4D.ActualFootIsotopyAnnularControl
#print axioms Poincare4D.ActualFootIsotopyAnnularControl.footIsotopyAnnularControlTarget_holds
