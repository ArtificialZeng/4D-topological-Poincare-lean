import HTP2RadialSection
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap Classical
namespace Poincare4D.H1.Handle
open DifferentialGeometry.Topology DifferentialGeometry.Manifold DifferentialGeometry.VectorField

variable {D E F H M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] {I : ModelWithCorners ℝ F H}
  [IsManifold I ∞ M]

/-- Exact local radial sections from ordinary coordinates and compact-core isolation. -/
theorem htp2_radial_in_chart (c : D → M) (hc : ContMDiff 𝓘(ℝ, D) I ∞ c)
    (K : Set D) (hK : IsCompact K) (hinj : InjOn c K) (a : D) (ha : a ∈ K)
    (hi : Injective (mfderiv 𝓘(ℝ, D) I c a))
    (d : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (hda : c a ∈ d.source) :
    ∃ O : Set M, IsOpen O ∧ c a ∈ O ∧ O ⊆ d.source ∧
      ∃ V : (y : M) → TangentSpace I y,
        ContMDiffOn I I.tangent ∞ (fun y => (⟨y,V y⟩ : TangentBundle I M)) O ∧
        ∀ x ∈ K, c x ∈ O → V (c x) = mfderiv 𝓘(ℝ,D) I c x (-x) := by
  let A := c ⁻¹' d.source
  have hA : IsOpen A := d.open_source.preimage hc.continuous
  let f : D → E := d ∘ c
  have hf : ContDiffOn ℝ ∞ f A := contMDiffOn_iff_contDiffOn.mp
    (d.contMDiffOn.comp hc.contMDiffOn (fun _ hx => hx))
  obtain ⟨g,hg,hgf⟩ := htp2_smooth_representative f hA hf hda
  have hder (u : D) : fderiv ℝ g a u = mfderiv I 𝓘(ℝ,E) d (c a)
      (mfderiv 𝓘(ℝ,D) I c a u) := by
    have h := DFunLike.congr_fun (hgf.mfderiv_eq.trans
      (mfderiv_comp a (d.mdifferentiableAt (by simp) hda)
        (hc.mdifferentiableAt (by simp)))) u
    rw [mfderiv_eq_fderiv] at h
    convert! h using 1
  obtain ⟨L,hL⟩ := isInvertible_mfderiv_partialDiffeomorph d (by simp) hda
  have hgi : Injective (fderiv ℝ g a) := by
    intro u v huv
    apply hi
    apply L.injective
    have h := (hder u).symm.trans (huv.trans (hder v))
    have hLi (z : TangentSpace I (c a)) : L z = mfderiv I 𝓘(ℝ,E) d (c a) z :=
      DFunLike.congr_fun hL z
    exact (hLi _).trans (h.trans (hLi _).symm)
  obtain ⟨R,hR,_hRc,_hRs,hRc⟩ := htp_exists_local_radial_extension g hg a hgi univ isOpen_univ (mem_univ _)
  let V := _root_.VectorField.mpullback I 𝓘(ℝ,E) d R
  have hV := htp2_pullback_section d R hR
  obtain ⟨B,hBsub,hB,haB⟩ := _root_.mem_nhds_iff.mp hgf
  have hnear : ∀ᶠ x in 𝓝 a, V (c x) = mfderiv 𝓘(ℝ,D) I c x (-x) := by
    filter_upwards [hA.mem_nhds hda, hB.mem_nhds haB, hRc] with x hxA hxB hxR
    have hfx : g =ᶠ[𝓝 x] d ∘ c := by
      filter_upwards [hB.mem_nhds hxB] with y hy
      exact hBsub hy
    apply htp2_pullback_value d c (hc.mdifferentiableAt (by simp)) hxA g hfx R
    change R (f x) = _
    rw [← hBsub hxB]
    exact hxR
  obtain ⟨O,hO,haO,hOc⟩ := htp_isolate_compact_core c hc.continuous K hK hinj a ha
    {x | V (c x) = mfderiv 𝓘(ℝ,D) I c x (-x)} hnear
  refine ⟨O ∩ d.source,hO.inter d.open_source,⟨haO,hda⟩,inter_subset_right,V,
    hV.mono inter_subset_right,?_⟩
  intro x hx hxO
  exact hOc x hx hxO.1
end Poincare4D.H1.Handle
