import HTP2RadialSection
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap Classical
namespace Poincare4D.H1.Handle
open DifferentialGeometry.Topology DifferentialGeometry.Manifold DifferentialGeometry.VectorField
variable {D Z E F H M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- Ordinary normal coordinates, before selecting a parameter box or physical height. -/
structure HTP2NormalCoordinates (I : ModelWithCorners ℝ F H) (c : D → M) (G : Set M) where
  source : Set (D × Z)
  open_source : IsOpen source
  zero_mem : (0,0) ∈ source
  chart : D × Z → M
  smooth : ContMDiffOn 𝓘(ℝ,D × Z) I ∞ chart source
  open_image : IsOpen (chart '' source)
  inv : M → D × Z
  inv_smooth : ContMDiffOn I 𝓘(ℝ,D × Z) ∞ inv (chart '' source)
  left_inv : ∀ q ∈ source, inv (chart q) = q
  core : ∀ x, (x,0) ∈ source → chart (x,0) = c x
  support : chart '' source ⊆ G

variable {I : ModelWithCorners ℝ F H} [IsManifold I ∞ M]
  [FiniteDimensional ℝ D] [FiniteDimensional ℝ Z] [FiniteDimensional ℝ E]

/-- Construct ordinary normal coordinates using only an interior chart and an injective
core differential. This is also used for projected half cores in the boundaryless P. -/
theorem htp2_normal_coordinates (c : D → M) (hc : ContMDiff 𝓘(ℝ,D) I ∞ c)
    (hi : Injective (mfderiv 𝓘(ℝ,D) I c 0))
    (d : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞) (hd0 : c 0 ∈ d.source)
    (hdim : Module.finrank ℝ D + Module.finrank ℝ Z = Module.finrank ℝ E)
    (G : Set M) (hG : IsOpen G) (hcG : c 0 ∈ G) :
    Nonempty (HTP2NormalCoordinates (Z:=Z) I c G) := by
  let A := c ⁻¹' d.source
  have hA : IsOpen A := d.open_source.preimage hc.continuous
  let f : D → E := d ∘ c
  have hf : ContDiffOn ℝ ∞ f A := contMDiffOn_iff_contDiffOn.mp
    (d.contMDiffOn.comp hc.contMDiffOn (fun _ hx => hx))
  obtain ⟨g,hg,hgf⟩ := htp2_smooth_representative f hA hf hd0
  have hder (u : D) : fderiv ℝ g 0 u = mfderiv I 𝓘(ℝ,E) d (c 0)
      (mfderiv 𝓘(ℝ,D) I c 0 u) := by
    have h := DFunLike.congr_fun (hgf.mfderiv_eq.trans
      (mfderiv_comp 0 (d.mdifferentiableAt (by simp) hd0)
        (hc.mdifferentiableAt (by simp)))) u
    rw [mfderiv_eq_fderiv] at h
    convert! h using 1
  obtain ⟨L0,hL0⟩ := isInvertible_mfderiv_partialDiffeomorph d (by simp) hd0
  have hgi : Injective (fderiv ℝ g 0) := by
    intro u v huv
    apply hi
    apply L0.injective
    have h := (hder u).symm.trans (huv.trans (hder v))
    have hh (z : TangentSpace I (c 0)) : L0 z =
        mfderiv I 𝓘(ℝ,E) d (c 0) z := DFunLike.congr_fun hL0 z
    exact (hh _).trans (h.trans (hh _).symm)
  obtain ⟨L,hL⟩ := htp_exists_linear_completion (fderiv ℝ g 0) hgi hdim
  let T := d.target ∩ d.symm ⁻¹' G
  have hT : IsOpen T := d.symm.contMDiffOn.continuousOn.isOpen_inter_preimage d.open_target hG
  have hg0 : g 0 = d (c 0) := hgf.self_of_nhds
  have hgT : g 0 ∈ T := by
    rw [hg0]
    refine ⟨d.map_source hd0,?_⟩
    change d.symm (d (c 0)) ∈ G
    exact (d.left_inv hd0).symm ▸ hcG
  obtain ⟨e,O,_he,hO,h0O,hOe,hes,heis,_hie,hOT,hecore⟩ :=
    htp_normal_completion_chart g hg 0 L hL T hT hgT
  obtain ⟨B,hBsub,hB,h0B⟩ := _root_.mem_nhds_iff.mp hgf
  let Q := O ∩ Prod.fst ⁻¹' (A ∩ B)
  have hQ : IsOpen Q := hO.inter ((hA.inter hB).preimage continuous_fst)
  have h0Q : (0,0) ∈ Q := ⟨h0O,hd0,h0B⟩
  have hQO : Q ⊆ O := inter_subset_left
  have heQt : e '' Q ⊆ d.target := by
    rintro z ⟨y,hy,rfl⟩
    exact (hOT ⟨y,hQO hy,rfl⟩).1
  let chart : D × Z → M := d.symm ∘ e
  let inv : M → D × Z := e.symm ∘ d
  have hchart : ContMDiffOn 𝓘(ℝ,D × Z) I ∞ chart Q :=
    d.symm.contMDiffOn.comp ((hes.mono hQO).contMDiffOn) (fun y hy => heQt ⟨y,hy,rfl⟩)
  have hopen : IsOpen (chart '' Q) := by
    rw [show chart '' Q = d.symm '' (e '' Q) from image_comp _ _ _]
    exact d.symm.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (e.isOpen_image_of_subset_source hQ (hQO.trans hOe)) heQt
  have hchartd (y : D × Z) (hy : y ∈ Q) : d (chart y) = e y := d.right_inv (heQt ⟨y,hy,rfl⟩)
  have hmaps : MapsTo d (chart '' Q) (e '' O) := by
    rintro w ⟨y,hy,rfl⟩
    rw [hchartd y hy]
    exact ⟨y,hQO hy,rfl⟩
  have hsrc : chart '' Q ⊆ d.source := by
    rintro w ⟨y,hy,rfl⟩
    exact d.map_target (heQt ⟨y,hy,rfl⟩)
  refine ⟨{
    source := Q
    open_source := hQ
    zero_mem := h0Q
    chart := chart
    smooth := hchart
    open_image := hopen
    inv := inv
    inv_smooth := heis.contMDiffOn.comp (d.contMDiffOn.mono hsrc) hmaps
    left_inv := ?_
    core := ?_
    support := ?_ }⟩
  · intro y hy
    change e.symm (d (chart y)) = y
    rw [hchartd y hy]
    exact e.left_inv (hOe (hQO hy))
  · intro x hx
    change d.symm (e (x,0)) = c x
    rw [hecore,hBsub hx.2.2]
    exact d.left_inv hx.2.1
  · rintro w ⟨y,hy,rfl⟩
    exact (hOT ⟨y,hQO hy,rfl⟩).2
end Poincare4D.H1.Handle
