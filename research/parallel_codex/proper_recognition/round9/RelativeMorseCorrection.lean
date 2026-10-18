import InteriorMorseStability

/-! A compact relative Morse correction that permits and preserves genuine
nondegenerate critical points in the protected region. The ambient manifold
may have boundary/corners; only the new compact correction set is interior. -/
noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace Poincare4D.GlobalProperMorse
open DifferentialGeometry.Morse DifferentialGeometry.Topology.Morse
variable {E H : Type} {M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [T2Space M]

omit [T2Space M] in
private theorem eventually_morse_interior {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) {x : M} (hx : I.IsInteriorPoint x)
    (hm : IsCriticalPointAt I f x → IsNondegenerateCriticalPointAt I f x) :
    ∀ᶠ y in 𝓝 x, IsCriticalPointAt I f y → IsNondegenerateCriticalPointAt I f y := by
  let φ : Fin 0 → M → ℝ := fun i => Fin.elim0 i
  have hh := eventually_morse_finitePerturbation_interior (φ := φ) hf (fun i => Fin.elim0 i) hx hm
  have hmap : ContinuousAt (fun y : M => ((0 : Fin 0 → ℝ),y)) x := by fun_prop
  filter_upwards [hmap.eventually hh] with y hy
  simpa only [finitePerturbation_zero] using hy

/-- The degenerate critical locus in an interior compact set is compact.
Thus protected nondegenerate critical points have an actual open buffer. -/
theorem isCompact_bad_morse_locus {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) {K : Set M} (hK : IsCompact K)
    (hKI : ∀ x ∈ K, I.IsInteriorPoint x) :
    IsCompact {x | x ∈ K ∧ ¬ (IsCriticalPointAt I f x → IsNondegenerateCriticalPointAt I f x)} := by
  apply hK.of_isClosed_subset _ (fun _ hx => hx.1)
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  by_cases hxK : x ∈ K
  · have hm : IsCriticalPointAt I f x → IsNondegenerateCriticalPointAt I f x := by
      by_contra hn; exact hx ⟨hxK,hn⟩
    filter_upwards [eventually_morse_interior hf (hKI x hxK) hm] with y hy hn
    exact hn.2 hy
  · exact Filter.mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hxK) (fun _ hy hc => hy hc.1)

/-- Correct a new compact interior region with a compactly supported smooth
perturbation in U, while leaving an OPEN neighborhood of Uᶜ exactly fixed.
The protected points may be actual nondegenerate critical points, not merely
noncritical points. Arbitrary positive pointwise C⁰ bounds are retained. -/
theorem exists_relative_morse_correction {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) {ε : M → ℝ}
    (hε : Continuous ε) (hεpos : ∀ x, 0 < ε x) {K U : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hKI : ∀ x ∈ K, I.IsInteriorPoint x)
    (houtside : ∀ x ∈ K, x ∉ U → IsCriticalPointAt I f x → IsNondegenerateCriticalPointAt I f x) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ,ℝ) ∞ g ∧
      (∀ x, dist (g x) (f x) < ε x) ∧
      HasCompactSupport (fun x => g x-f x) ∧ tsupport (fun x => g x-f x) ⊆ U ∧
      (∃ N : Set M, IsOpen N ∧ Uᶜ ⊆ N ∧ EqOn g f N) ∧
      (∀ x ∈ K, IsCriticalPointAt I g x → IsNondegenerateCriticalPointAt I g x) ∧
      {x | x ∈ K ∧ IsCriticalPointAt I g x}.Finite := by
  classical
  let C : Set M := {x | x ∈ K ∧ ¬ (IsCriticalPointAt I f x → IsNondegenerateCriticalPointAt I f x)}
  have hC : IsCompact C := isCompact_bad_morse_locus hf hK hKI
  have hCU : C ⊆ U := fun x hx => by
    by_contra h; exact hx.2 (houtside x hx.1 h)
  obtain ⟨n,φ,hφ,hspan⟩ := exists_supported_differentials_span_of_isCompact (I := I) hC hU hCU
  choose V hV hxV hregV using fun x : C => exists_open_surjective_parameterDifferential
    (fun i => (hφ i).1) (hKI x x.property.1)
    (surjective_parameterDifferential (hspan x x.property))
  let R : Set M := ⋃ x : C, V x
  have hR : IsOpen R := isOpen_iUnion hV
  have hCR : C ⊆ R := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hxV ⟨x,hx⟩⟩
  have hRR : ∀ x ∈ R, Surjective (parameterDifferential (I := I) φ x) := by
    intro x hx; obtain ⟨y,hy⟩ := mem_iUnion.mp hx; exact (hregV y x hy).2
  have hstable := eventually_morse_finitePerturbation_on_compact hf (fun i => (hφ i).1)
    (hK.inter_right hR.isClosed_compl) (fun x hx => hKI x hx.1) (fun x hx => by
      by_contra hn; exact hx.2 (hCR ⟨hx.1,hn⟩))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hstable
  obtain ⟨η,hη,hclose⟩ := exists_radius_dist_finitePerturbation
    (fun i => (hφ i).1.continuous) (fun i => (hφ i).2.1) hε hεpos
  have hae := ae_nondegenerate_finitePerturbation_on_isCompact hf (fun i => (hφ i).1) hK hKI
  obtain ⟨p,hp,hgood⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae
    (Metric.measure_ball_pos (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
      0 (lt_min hδ hη)).ne' (MeasureTheory.ae_restrict_of_ae hae)
  have hp' : ‖p‖ < min δ η := by simpa only [Metric.mem_ball,dist_zero_right] using hp
  have hg := contMDiff_finitePerturbation hf (fun i => (hφ i).1) p
  have hm : ∀ x ∈ K, IsCriticalPointAt I (finitePerturbation f φ p) x →
      IsNondegenerateCriticalPointAt I (finitePerturbation f φ p) x := by
    intro x hx hc
    by_cases hxR : x ∈ R
    · exact isNondegenerateCriticalPointAt_of_bijective_hessian hg (hKI x hx) hc
        (hgood x hx (hRR x hxR) hc)
    · exact hball (by simpa only [Metric.mem_ball,dist_zero_right] using
        (lt_of_lt_of_le hp' (min_le_left _ _))) x ⟨hx,hxR⟩ hc
  let S : Set M := ⋃ i, tsupport (φ i)
  have hS : IsCompact S := isCompact_iUnion (fun i => (hφ i).2.1)
  have hsupp : tsupport (fun x => finitePerturbation f φ p x-f x) ⊆ S := by
    apply closure_minimal _ hS.isClosed
    intro x hx
    by_contra hn
    have hz : ∀ i, φ i x=0 := fun i => image_eq_zero_of_notMem_tsupport
      (fun hi => hn (mem_iUnion.mpr ⟨i,hi⟩))
    exact hx (by simp [finitePerturbation,hz])
  exact ⟨finitePerturbation f φ p,hg,
    hclose p (lt_of_lt_of_le hp' (min_le_right _ _)) f,
    hS.of_isClosed_subset (isClosed_tsupport _) hsupp,
    hsupp.trans (iUnion_subset (fun i => (hφ i).2.2)),
    (by obtain ⟨N,hN,hUN,heq⟩ := exists_open_finitePerturbation_eq (f := f) (fun i => (hφ i).2.2)
        exact ⟨N,hN,hUN,heq p⟩),hm,finite_criticalPoints_inter_of_isCompact hg hK hKI hm⟩

/-- The same correction preserves global properness by a uniform value bound,
without assuming all critical points lie in a single compact set. -/
theorem exists_proper_relative_morse_correction {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) (hp : IsProperMap f) {ε : M → ℝ}
    (hε : Continuous ε) (hεpos : ∀ x, 0 < ε x) {K U : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hKI : ∀ x ∈ K, I.IsInteriorPoint x)
    (houtside : ∀ x ∈ K, x ∉ U → IsCriticalPointAt I f x → IsNondegenerateCriticalPointAt I f x) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ,ℝ) ∞ g ∧ IsProperMap g ∧
      (∀ x, dist (g x) (f x) < min (ε x) 1) ∧
      HasCompactSupport (fun x => g x-f x) ∧ tsupport (fun x => g x-f x) ⊆ U ∧
      (∃ N : Set M, IsOpen N ∧ Uᶜ ⊆ N ∧ EqOn g f N) ∧
      (∀ x ∈ K, IsCriticalPointAt I g x → IsNondegenerateCriticalPointAt I g x) ∧
      {x | x ∈ K ∧ IsCriticalPointAt I g x}.Finite := by
  obtain ⟨g,hg,hclose,hc,hs,hfix,hm,hfinite⟩ := exists_relative_morse_correction hf
    (hε.min continuous_const) (fun x => lt_min (hεpos x) zero_lt_one) hK hU hKI houtside
  have hproper : IsProperMap g := by
    apply isProperMap_iff_isCompact_preimage.mpr
    refine ⟨hg.continuous,fun L hL => ?_⟩
    obtain ⟨r,hr⟩ := hL.isBounded.subset_closedBall (0:ℝ)
    apply (hp.isCompact_preimage (isCompact_closedBall (0:ℝ) (1+r))).of_isClosed_subset
      (hL.isClosed.preimage hg.continuous)
    intro x hx
    have hfg : dist (f x) (g x) ≤ 1 := by rw [dist_comm]; exact (hclose x).le.trans (min_le_right _ _)
    exact (dist_triangle (f x) (g x) 0).trans (add_le_add hfg (hr hx))
  exact ⟨g,hg,hproper,hclose,hc,hs,hfix,hm,hfinite⟩

end Poincare4D.GlobalProperMorse
