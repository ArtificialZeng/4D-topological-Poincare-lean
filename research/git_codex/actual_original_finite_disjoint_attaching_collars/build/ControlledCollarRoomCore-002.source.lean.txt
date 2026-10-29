import ControlledCollarShrinkTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFiniteCollars
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersedNormalThickening
open ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop ActualOriginalFootProduct
open ActualOriginalFootCell ActualOriginalAttachingCollar
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

structure ControlledRoom (B : CollarBundle X) (V : Set X) where
  room : AttachingCollarRoom B.P B.selected.annular B.selected.foot B.selected.product
    B.selected.cell B.selected.overlap
  eps_lt : room.eps<B.selected.collar.room.eps
  eta_lt : room.eta<B.selected.collar.room.eta
  image_in : MapsTo (bundleMap B room.eps room.eta) univ V

/-- Relative continuity on the actual open K-domain and the REAL compact
core circle produce genuine control of the whole CLOSED smaller collar. -/
theorem produce_controlled_room (B : CollarBundle X) (V : Set X) (hV : IsOpen V)
    (hCore : range (bundleCore B)⊆V) : Nonempty (ControlledRoom B V) := by
  let K := B.selected.product
  let L := B.selected.collar.room
  let Z : Set (ℂ × ℂ) := (K.base ×ˢ ball (0:ℂ) K.radius) ∩ (B.F.H ∘ K.K) ⁻¹' V
  have hZ : IsOpen Z := (ambient_product_continuous B.P B.selected.foot K).isOpen_inter_preimage
    (K.base_open.prod isOpen_ball) hV
  have hCircle : IsCompact (sphere B.center B.P.plumbing.radius) := isCompact_sphere _ _
  have hZero : ∀ z∈sphere B.center B.P.plumbing.radius,(z,(0:ℂ))∈Z := by
    intro z hz
    have hzK := K.foot_inside (sphere_subset_closedBall hz)
    refine ⟨⟨hzK,mem_ball_self K.radius_pos⟩,?_⟩
    change B.F.H (K.K (z,0))∈V
    rw [K.ambient_zero z hzK]
    obtain ⟨u,hu⟩ := footCircle_surjective B.center B.P.plumbing.radius_pos z hz
    apply hCore
    refine ⟨u,?_⟩
    change B.d (B.center+B.P.plumbing.radius*(u:ℂ))=B.d z
    rw [hu]
  obtain ⟨G,hG,hCG,nu,hNu,hProduct⟩ := compact_source_normal_radius _ hCircle Z hZ hZero
  obtain ⟨width,hWidth,hThick⟩ := hCircle.exists_thickening_subset_open hG hCG
  let eps := min (width/2) (L.eps/2)
  have hEps : 0<eps := lt_min (half_pos hWidth) (half_pos L.eps_pos)
  have hEpsLt : eps<L.eps := (min_le_right _ _).trans_lt (half_lt_self L.eps_pos)
  have hWidthLt : eps<width := (min_le_left _ _).trans_lt (half_lt_self hWidth)
  let eta := min (nu/2) (L.eta/2)
  have hEta : 0<eta := lt_min (half_pos hNu) (half_pos L.eta_pos)
  have hEtaLt : eta<L.eta := (min_le_right _ _).trans_lt (half_lt_self L.eta_pos)
  have hNuLt : eta<nu := (min_le_left _ _).trans_lt (half_lt_self hNu)
  let inc := parameterInclusion hEpsLt.le hEtaLt.le
  have hSourceEq : ∀ p : CollarParameters eps eta,
      collarSource B.center B.P.plumbing.radius eps eta p=
        collarSource B.center B.P.plumbing.radius L.eps L.eta (inc p) := fun _ => rfl
  have hImages : MapsTo (bundleMap B eps eta) univ V := by
    intro p _
    have hpG : (collarSource B.center B.P.plumbing.radius eps eta p).1∈G := by
      apply hThick
      apply mem_thickening_iff.mpr
      refine ⟨B.center+B.P.plumbing.radius*(p.1:ℂ),footCircle_sphere B.center B.P.plumbing.radius_pos p.1,?_⟩
      change dist (B.center+(B.P.plumbing.radius+(p.2.1:ℝ))*(p.1:ℂ))
        (B.center+B.P.plumbing.radius*(p.1:ℂ))<width
      rw [collar_radial_distance]
      exact (abs_le.mpr p.2.1.property).trans_lt hWidthLt
    have hpW : p.2.2.val∈ball (0:ℂ) nu :=
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp p.2.2.property).trans_lt hNuLt)
    exact (hProduct (show collarSource B.center B.P.plumbing.radius eps eta p∈G ×ˢ ball (0:ℂ) nu from
      ⟨hpG,hpW⟩)).2
  refine ⟨⟨{
    eps := eps,eps_pos := hEps,eps_lt_r := hEpsLt.trans L.eps_lt_r,
    eps_lt_width := hEpsLt.trans L.eps_lt_width,
    eta := eta,eta_pos := hEta,eta_lt_cut := hEtaLt.trans L.eta_lt_cut,
    eta_lt_overlap := hEtaLt.trans L.eta_lt_overlap,
    radial_pos := fun t ht => L.radial_pos t ⟨by linarith [ht.1],ht.2.trans hEpsLt.le⟩,
    source_overlap := fun p => by rw [hSourceEq p];exact L.source_overlap (inc p),
    source_cut := fun p => by rw [hSourceEq p];exact L.source_cut (inc p),
    source_domain := fun p => by rw [hSourceEq p];exact L.source_domain (inc p),
    old_domain := fun p => by rw [hSourceEq p];exact L.old_domain (inc p),
    strict_normal := fun w hw => L.strict_normal w (closedBall_subset_closedBall hEtaLt.le hw) },
    hEpsLt,hEtaLt,hImages⟩⟩

end Poincare4D.ActualOriginalFiniteCollars
#print axioms Poincare4D.ActualOriginalFiniteCollars.produce_controlled_room
