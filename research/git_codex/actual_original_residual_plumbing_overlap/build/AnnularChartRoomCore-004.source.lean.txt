import AnnularPlumbingOverlapTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalResidualPlumbingOverlap
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff Classical
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion ManifoldRelativeCompletion
open ActualOriginalResidualNormalTubes ActualImmersedNormalThickening ActualEmbeddedNormalNeighborhood
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S R : Set ℂ} {U : Set X}

omit [T2Space X] in
/-- Actual compact-circle tube/chart room, then explicit uniform metric annulus.
The SAME H and chart are used; ambient inverse/embedding and zero marking are
proved on the ENTIRE annular product. No branch-source interior assumption. -/
theorem annular_chart_room (F : FullDiskNormalFamily d S) (T : SubcoreTube F R U)
    (e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (N : Set X) (hN : IsOpen N) (hNe : N⊆e.source)
    (c : ℂ) (r coordRadius : ℝ) (right : Bool)
    (hr : 0<r) (hrC : r<coordRadius) (hCircle : sphere c r⊆R)
    (hImage : MapsTo d (sphere c r) N)
    (hAxis : ∀ z∈ball c coordRadius,e (d z)=axisValue right (z-c)) :
    Nonempty (AnnularOverlap F T e N c r coordRadius right) := by
  let P := T.base ×ˢ ball (0:ℂ) T.radius
  have hP : IsOpen P := T.base_open.prod isOpen_ball
  let V := P∩F.H ⁻¹' N
  have hV : IsOpen V := T.smooth_on.continuousOn.isOpen_inter_preimage hP hN
  have hK : IsCompact (sphere c r) := isCompact_sphere c r
  have hZeroRoom : ∀ z∈sphere c r,(z,(0:ℂ))∈V := by
    intro z hz
    have hzBase := T.source_contains (hCircle hz)
    refine ⟨⟨hzBase,mem_ball_self T.radius_pos⟩,?_⟩
    change F.H (z,0)∈N
    rw [T.zero z hzBase]
    exact hImage hz
  obtain ⟨O,hO,hKO,nu,hNu,hProduct⟩ :=
    compact_source_normal_radius (sphere c r) hK V hV hZeroRoom
  have hKB : sphere c r⊆O∩ball c coordRadius := by
    intro z hz
    refine ⟨hKO hz,?_⟩
    rw [mem_ball,mem_sphere.mp hz]
    exact hrC
  obtain ⟨delta,hDelta,hThick⟩ := hK.exists_thickening_subset_open (hO.inter isOpen_ball) hKB
  let eps := min delta (r/2)
  have hEps : 0<eps := lt_min hDelta (half_pos hr)
  have hEpsR : eps<r := (min_le_right _ _).trans_lt (half_lt_self hr)
  have hAnn : sourceAnnulus c r eps⊆O∩ball c coordRadius :=
    (thickening_mono (min_le_left _ _) _).trans hThick
  let eta := min nu (T.radius/2)
  have hEta : 0<eta := lt_min hNu (half_pos T.radius_pos)
  have hEtaOld : eta<T.radius := (min_le_right _ _).trans_lt (half_lt_self T.radius_pos)
  have hRoom : sourceAnnulus c r eps ×ˢ ball (0:ℂ) eta⊆V := by
    intro p hp
    exact hProduct ⟨(hAnn hp.1).1,ball_subset_ball (min_le_left _ _) hp.2⟩
  have hInTube : sourceAnnulus c r eps ×ˢ ball (0:ℂ) eta⊆P := fun _ hp => (hRoom hp).1
  have hBase : sourceAnnulus c r eps⊆T.base := by
    intro z hz
    exact (hInTube (show (z,(0:ℂ))∈sourceAnnulus c r eps ×ˢ ball (0:ℂ) eta from
      ⟨hz,mem_ball_self hEta⟩)).1
  have hMapsN : MapsTo F.H (sourceAnnulus c r eps ×ˢ ball (0:ℂ) eta) N :=
    fun _ hp => (hRoom hp).2
  have hMapsChart : MapsTo F.H (sourceAnnulus c r eps ×ˢ ball (0:ℂ) eta) e.source :=
    fun _ hp => hNe (hMapsN hp)
  have hLocal : IsLocalDiffeomorphOn (IPlane.prod IPlane) ICoord ∞ (e ∘ F.H)
      (sourceAnnulus c r eps ×ˢ ball (0:ℂ) eta) := by
    intro p
    have he : IsLocalDiffeomorphAt JFour ICoord ∞ e (F.H p.val) :=
      ⟨e,hMapsChart p.property,fun _ _ => rfl⟩
    exact IsLocalDiffeomorphAt.comp ICoord (ℂ × ℂ)
      (T.local_diffeomorph ⟨p.val,hInTube p.property⟩) he
  have hInjH : InjOn F.H P := injOn_iff_injective.mpr T.open_embedding.injective
  have hInj : InjOn (e ∘ F.H) (sourceAnnulus c r eps ×ˢ ball (0:ℂ) eta) := by
    intro p hp q hq heq
    exact hInjH (hInTube hp) (hInTube hq)
      (e.toOpenPartialHomeomorph.injOn (hMapsChart hp) (hMapsChart hq) heq)
  have hAnnOpen : IsOpen (sourceAnnulus c r eps) := isOpen_thickening
  have hEmb : IsOpenEmbedding (fun p : sourceAnnulus c r eps ×ˢ ball (0:ℂ) eta =>
      e (F.H p.val)) := open_embedding_of_local_homeomorph_on (e ∘ F.H) _
    (hAnnOpen.prod isOpen_ball) hLocal.isLocalHomeomorphOn hInj
  refine ⟨{
    width := eps
    width_pos := hEps
    width_lt := hEpsR
    normalRadius := eta
    normalRadius_pos := hEta
    normalRadius_lt := hEtaOld
    circle_inside := self_subset_thickening hEps _
    annulus_base := hBase
    annulus_coordinate := fun _ hz => (hAnn hz).2
    product_in_tube := hInTube
    image_neighborhood := hMapsN
    image_chart := hMapsChart
    smooth_transition := hLocal.contMDiffOn
    local_diffeomorph := hLocal
    open_embedding := hEmb
    zero_formula := ?_ }⟩
  intro z hz
  rw [T.zero z (hBase hz)]
  exact hAxis z (hAnn hz).2

end Poincare4D.ActualOriginalResidualPlumbingOverlap
#print axioms Poincare4D.ActualOriginalResidualPlumbingOverlap.annular_chart_room
