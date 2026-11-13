import HTP2RadialSection
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap Classical
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open DifferentialGeometry.VectorField
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The frozen centre chart in the interior placement. -/
theorem htp2_center_interior {X : Set (W U)} {N : NeatFrontier U X}
    (S : HandleSiteR2 X N .attach) (hp : S.placement = .interior)
    (G : Set (W U)) (hG : IsOpen G) (hSG : S.disk ⊆ G) : Nonempty (HACenterChart S G) := by
  let E5 := Euclidean4 × EuclideanSpace ℝ (Fin 1)
  have h0 : (0 : Disk S.k) ∈ coreDom S.placement S.k := by
    rw [htp2_coreDom S]; simp
  have hs0 : S.core 0 ∈ interiorStratum U := by
    have h := S.in_stratum
    rw [hp] at h
    exact h ⟨0,by simpa only [hp] using h0,rfl⟩
  have hb := CappedBoundary.boundary_eq_ends (E := Euclidean4) U
  have hin : nativeModel.IsInteriorPoint (S.core 0) := by
    apply (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint _).mpr
    intro h; exact hs0 (hb ▸ h)
  obtain ⟨d,hd0,hdint,_hd,_hdi⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_interior_coordinates hin
  let A := S.core ⁻¹' d.source
  have hA : IsOpen A := d.open_source.preimage S.smooth.continuous
  let f : Disk S.k → E5 := d ∘ S.core
  have hf : ContDiffOn ℝ ∞ f A := contMDiffOn_iff_contDiffOn.mp
    (d.contMDiffOn.comp S.smooth.contMDiffOn (fun _ hx => hx))
  obtain ⟨g,hg,hgf⟩ := htp2_smooth_representative f hA hf hd0
  have hder (u : Disk S.k) : fderiv ℝ g 0 u = mfderiv nativeModel 𝓘(ℝ,E5) d (S.core 0)
      (mfderiv 𝓘(ℝ,Disk S.k) nativeModel S.core 0 u) := by
    have h := DFunLike.congr_fun (hgf.mfderiv_eq.trans
      (mfderiv_comp 0 (d.mdifferentiableAt (by simp) hd0)
        (S.smooth.mdifferentiableAt (by simp)))) u
    rw [mfderiv_eq_fderiv] at h
    convert! h using 1
  obtain ⟨L0,hL0⟩ := isInvertible_mfderiv_partialDiffeomorph d (by simp) hd0
  have hgi : Injective (fderiv ℝ g 0) := by
    intro u v huv
    apply S.immersion 0 h0
    apply L0.injective
    have h := (hder u).symm.trans (huv.trans (hder v))
    have hh (z : TangentSpace nativeModel (S.core 0)) : L0 z =
        mfderiv nativeModel 𝓘(ℝ,E5) d (S.core 0) z := DFunLike.congr_fun hL0 z
    exact (hh _).trans (h.trans (hh _).symm)
  have hdim : Module.finrank ℝ (Disk S.k) + Module.finrank ℝ (Disk (5-S.k)) = Module.finrank ℝ E5 := by
    have hk := S.le_two
    simp [Disk,Euclidean4,E5]
    omega
  obtain ⟨L,hL⟩ := htp_exists_linear_completion (fderiv ℝ g 0) hgi hdim
  let T := d.target ∩ d.symm ⁻¹' G
  have hT : IsOpen T := d.symm.contMDiffOn.continuousOn.isOpen_inter_preimage d.open_target hG
  have hg0 : g 0 = d (S.core 0) := hgf.self_of_nhds
  have hgT : g 0 ∈ T := by
    rw [hg0]
    refine ⟨d.map_source hd0,?_⟩
    change d.symm (d (S.core 0)) ∈ G
    exact (d.left_inv hd0).symm ▸ hSG ⟨0,h0,rfl⟩
  obtain ⟨e,O,he,hO,h0O,hOe,hes,heis,hie,hOT,hecore⟩ :=
    htp_normal_completion_chart g hg 0 L hL T hT hgT
  obtain ⟨B,hBsub,hB,h0B⟩ := _root_.mem_nhds_iff.mp hgf
  let Q := O ∩ Prod.fst ⁻¹' (A ∩ B)
  have hQ : IsOpen Q := hO.inter ((hA.inter hB).preimage continuous_fst)
  have h0Q : (0 : MS S.k) ∈ Q := ⟨h0O,hd0,h0B⟩
  obtain ⟨r,hr,hrQ⟩ := Metric.nhds_basis_ball.mem_iff.mp (hQ.mem_nhds h0Q)
  have hbox : haBox S.placement S.k r = ball (0 : MS S.k) r := by
    ext q
    simp [haBox,hp,modelDomain,Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff]
  let D := haBox S.placement S.k r
  have hD : IsOpen D := by change IsOpen (haBox _ _ _); rw [hbox]; exact isOpen_ball
  have hDQ : D ⊆ Q := by change haBox _ _ _ ⊆ Q; rw [hbox]; exact hrQ
  have hDO : D ⊆ O := fun y hy => (hDQ hy).1
  have heDt : e '' D ⊆ d.target := by
    rintro z ⟨y,hy,rfl⟩
    exact (hOT ⟨y,hDO hy,rfl⟩).1
  let chart : MS S.k → W U := d.symm ∘ e
  let inv : W U → MS S.k := e.symm ∘ d
  have hchart : ContMDiffOn 𝓘(ℝ,MS S.k) nativeModel ∞ chart D :=
    d.symm.contMDiffOn.comp ((hes.mono hDO).contMDiffOn) (fun y hy => heDt ⟨y,hy,rfl⟩)
  have himage : chart '' D = d.symm '' (e '' D) := image_comp _ _ _
  have hopen : IsOpen (chart '' D) := by
    rw [himage]
    exact d.symm.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (e.isOpen_image_of_subset_source hD (hDO.trans hOe)) heDt
  have hchartd (y : MS S.k) (hy : y ∈ D) : d (chart y) = e y :=
    d.right_inv (heDt ⟨y,hy,rfl⟩)
  have hmaps : MapsTo d (chart '' D) (e '' O) := by
    rintro w ⟨y,hy,rfl⟩
    rw [hchartd y hy]
    exact ⟨y,hDO hy,rfl⟩
  have hsrc : chart '' D ⊆ d.source := by
    rintro w ⟨y,hy,rfl⟩
    exact d.map_target (heDt ⟨y,hy,rfl⟩)
  have hinv : ContMDiffOn nativeModel 𝓘(ℝ,MS S.k) ∞ inv (chart '' D) :=
    heis.contMDiffOn.comp (d.contMDiffOn.mono hsrc) hmaps
  refine ⟨{
    r := r
    r_pos := hr
    chart := chart
    smooth := hchart
    isOpen_image := hopen
    inv := inv
    inv_smooth := hinv
    left_inv := ?_
    core := ?_
    face := ?_
    off_face := ?_
    in_G := ?_ }⟩
  · intro y hy
    change e.symm (d (chart y)) = y
    rw [hchartd y hy]
    exact e.left_inv (hOe (hDO hy))
  · intro x hx
    have hxD : (x,0) ∈ D := by
      change (x,0) ∈ haBox S.placement S.k r
      rw [hbox]
      simpa [Metric.mem_ball,dist_zero_right,Prod.norm_def,hr] using hx
    have hxQ := hDQ hxD
    change d.symm (e (x,0)) = S.core x
    rw [hecore,hBsub hxQ.2.2]
    exact d.left_inv hxQ.2.1
  · intro s hs
    simp [hp] at hs
  · intro w hw
    obtain ⟨y,hy,rfl⟩ := hw
    have hi := hdint (hsrc ⟨y,hy.1,rfl⟩)
    change chart y ∉ range (bottom (U : Set P)) ∪ range (top (U : Set P))
    rw [← hb]
    exact (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint _).mp hi
  · rintro w ⟨y,hy,rfl⟩
    exact (hOT ⟨y,hDO hy,rfl⟩).2
end Poincare4D.H1.Handle
