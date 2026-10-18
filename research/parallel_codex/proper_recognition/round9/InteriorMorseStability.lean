import DifferentialGeometry.Topology.Morse.RelativeApproximation

/-! Interior Morse stability on a manifold with corners. The Euclidean
joint-neighborhood proof below reuses the private argument in the reference
Stability.lean, with its actual finite-dimensional hypotheses retained.
No Boundaryless instance on the ambient manifold is assumed. -/
noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace Poincare4D.GlobalProperMorse
open DifferentialGeometry.Morse DifferentialGeometry.Topology.Morse
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem model_nondegenerate_iff {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) :
    IsNondegenerateCriticalPointAt 𝓘(ℝ,E) f x ↔
      fderiv ℝ f x = 0 ∧ Injective (fderiv ℝ (fderiv ℝ f) x) := by
  change mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f x = 0 ∧
    (QuadraticMap.associated (R := ℝ) (chartHessianAt f x)).SeparatingLeft ↔ _
  rw [mfderiv_eq_fderiv,separatingLeft_chartHessianAt_iff hf]
  rfl

private theorem eventually_isNondegenerateCriticalPointAt_model
    {f : P → E → ℝ} {a : P} {x : E}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (a, x))
    (ha : IsCriticalPointAt 𝓘(ℝ, E) (f a) x →
      IsNondegenerateCriticalPointAt 𝓘(ℝ, E) (f a) x) :
    ∀ᶠ p : P × E in 𝓝 (a, x), IsCriticalPointAt 𝓘(ℝ, E) (f p.1) p.2 →
      IsNondegenerateCriticalPointAt 𝓘(ℝ, E) (f p.1) p.2 := by
  have hgrad : ContDiffAt ℝ 1 (fun p : P × E => fderiv ℝ (f p.1) p.2) (a, x) := by
    have hbase : ContDiffAt ℝ 2 (fun q : (P × E) × E => f q.1.1 q.2) ((a, x), x) :=
      hf.comp ((a, x), x) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    exact hbase.fderiv contDiffAt_snd (by norm_num)
  have hhess : ContDiffAt ℝ 0
      (fun p : P × E => fderiv ℝ (fderiv ℝ (f p.1)) p.2) (a, x) := by
    have hbase : ContDiffAt ℝ 1 (fun q : (P × E) × E => fderiv ℝ (f q.1.1) q.2)
        ((a, x), x) :=
      hgrad.comp ((a, x), x) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    exact hbase.fderiv contDiffAt_snd (by norm_num)
  by_cases hzero : fderiv ℝ (f a) x = 0
  · have hcrit : IsCriticalPointAt 𝓘(ℝ, E) (f a) x := by
      unfold IsCriticalPointAt
      rw [mfderiv_eq_fderiv]
      exact hzero
    have hfa : ContDiffAt ℝ 2 (f a) x :=
      hf.comp x (contDiffAt_const.prodMk contDiffAt_id)
    have hinj := ((model_nondegenerate_iff hfa).mp (ha hcrit)).2
    have hev := hhess.continuousAt.preimage_mem_nhds
      (ContinuousLinearMap.isOpen_injective.mem_nhds hinj)
    have hreg : ∀ᶠ p : P × E in 𝓝 (a, x), ContDiffAt ℝ 2 (Function.uncurry f) p :=
      hf.eventually (by norm_num)
    filter_upwards [hev, hreg] with p hp hfp hcp
    have hfp' : ContDiffAt ℝ 2 (Function.uncurry f) (p.1, p.2) := hfp
    have hfpx : ContDiffAt ℝ 2 (f p.1) p.2 :=
      hfp'.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
    apply (model_nondegenerate_iff hfpx).mpr
    refine ⟨?_, hp⟩
    unfold IsCriticalPointAt at hcp
    rw [mfderiv_eq_fderiv] at hcp
    exact hcp
  · filter_upwards [hgrad.continuousAt.eventually_ne hzero] with p hp hcp
    apply False.elim
    apply hp
    unfold IsCriticalPointAt at hcp
    rw [mfderiv_eq_fderiv] at hcp
    exact hcp


variable {H : Type} {M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

private theorem injective_hessian_bijective {A : E →L[ℝ] (E →L[ℝ] ℝ)}
    (h : Injective A) : Bijective A := by
  have hrank : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).finrank_eq]
    exact Subspace.dual_finrank_eq.symm
  exact ⟨h,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp h⟩

/-- Finite smooth perturbations preserve Morseness on a joint neighborhood of
an INTERIOR point of an arbitrary smooth manifold with corners. Existing
nondegenerate critical points are explicitly permitted. -/
theorem eventually_morse_finitePerturbation_interior {n : ℕ} {f : M → ℝ}
    {φ : Fin n → M → ℝ} (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (φ i)) {x : M}
    (hx : I.IsInteriorPoint x)
    (hm : IsCriticalPointAt I f x → IsNondegenerateCriticalPointAt I f x) :
    ∀ᶠ q : (Fin n → ℝ) × M in 𝓝 (0,x),
      IsCriticalPointAt I (finitePerturbation f φ q.1) q.2 →
        IsNondegenerateCriticalPointAt I (finitePerturbation f φ q.1) q.2 := by
  let g : Option (Fin n) → M → ℝ := fun i => match i with | none => f | some j => φ j
  have hg : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (g i) := by
    intro i; cases i with | none => exact hf | some j => exact hφ j
  obtain ⟨W,F,hW,hxW,hWc,hF⟩ := exists_contDiff_interiorChart_extensions hg hx
  let c := DifferentialGeometry.Manifold.interiorChart I ∞ x
  have hxc : x ∈ c.source := (DifferentialGeometry.Manifold.mem_interiorChart_source_iff I ∞ x).mpr hx
  have hccont : ContinuousAt c x := c.toOpenPartialHomeomorph.continuousOn.continuousAt (c.open_source.mem_nhds hxc)
  have hFeq : ∀ p z, z ∈ W → finitePerturbation (F none) (fun i => F (some i)) p =ᶠ[𝓝 z]
      (fun w => finitePerturbation f φ p (c.symm w)) := by
    intro p z hz
    filter_upwards [hW.mem_nhds hz] with w hw
    unfold finitePerturbation
    congr 1
    · exact (hF none).2.2.2 hw
    · exact Finset.sum_congr rfl fun i _ => congrArg (fun t : ℝ => p i*t) ((hF (some i)).2.2.2 hw)
  let G : (Fin n → ℝ) → E → ℝ := fun p => finitePerturbation (F none) (fun i => F (some i)) p
  have hG : ContDiff ℝ ∞ (Function.uncurry G) := by
    apply ((hF none).1.comp contDiff_snd).add
    apply ContDiff.sum
    intro i _
    exact (show ContDiff ℝ ∞ (fun q : (Fin n → ℝ) × E => q.1 i) from
      (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).comp contDiff_fst).mul ((hF (some i)).1.comp contDiff_snd)
  have hGm : IsCriticalPointAt 𝓘(ℝ,E) (G 0) (c x) → IsNondegenerateCriticalPointAt 𝓘(ℝ,E) (G 0) (c x) := by
    intro hcrit
    have hzero : fderiv ℝ (G 0) (c x) = 0 := by
      unfold IsCriticalPointAt at hcrit
      rw [mfderiv_eq_fderiv] at hcrit
      exact hcrit
    have hnative : IsCriticalPointAt I f x := by
      have he := hFeq 0 (c x) hxW
      rw [he.fderiv_eq,finitePerturbation_zero] at hzero
      have hh := (fderiv_scalar_partialDiffeomorph_symm_eq_zero_iff hf c (hWc hxW)).mp hzero
      change mfderiv I 𝓘(ℝ,ℝ) f (c.symm (c x)) = 0 at hh
      let D : M → E →L[ℝ] ℝ := fun y => mfderiv I 𝓘(ℝ,ℝ) f y
      exact (congrArg D (c.left_inv hxc)).symm.trans hh
    have hnd := hm hnative
    have hfc : ContDiffAt ℝ 2 (fun z => f (c.symm z)) (c x) :=
      (((hf.comp_contMDiffOn c.symm.contMDiffOn).contMDiffAt
        (c.open_target.mem_nhds (c.map_source hxc))).contDiffAt).of_le (by simp)
    have hinj : Injective (fderiv ℝ (fderiv ℝ (fun z => f (c.symm z))) (c x)) :=
      (separatingLeft_chartHessianAt_iff hfc).mp hnd.2
    have hslice : ContDiffAt ℝ 2 (G 0) (c x) :=
      (hG.contDiffAt.comp (c x) (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
    apply (model_nondegenerate_iff hslice).mpr
    refine ⟨hzero,?_⟩
    have he : G 0 =ᶠ[𝓝 (c x)] (fun z => f (c.symm z)) := by
      simpa only [G,finitePerturbation_zero] using hFeq 0 (c x) hxW
    rw [he.fderiv.fderiv_eq]
    exact hinj
  have hnear := eventually_isNondegenerateCriticalPointAt_model (hG.of_le (by simp)).contDiffAt hGm
  have hmap : ContinuousAt (fun q : (Fin n → ℝ) × M => (q.1,c q.2)) (0,x) :=
    continuous_fst.continuousAt.prodMk (hccont.comp continuous_snd.continuousAt)
  have hsource : ∀ᶠ q : (Fin n → ℝ) × M in 𝓝 (0,x), q.2 ∈ c.source :=
    continuous_snd.continuousAt.eventually (c.open_source.mem_nhds hxc)
  have hWnear : ∀ᶠ q : (Fin n → ℝ) × M in 𝓝 (0,x), c q.2 ∈ W :=
    (hccont.comp continuous_snd.continuousAt).eventually (hW.mem_nhds hxW)
  filter_upwards [hmap.eventually hnear,hsource,hWnear] with q hq hqs hqW hcrit
  have hfp := contMDiff_finitePerturbation hf hφ q.1
  have hc0 : fderiv ℝ (G q.1) (c q.2) = 0 := by
    rw [(hFeq q.1 (c q.2) hqW).fderiv_eq]
    apply (fderiv_scalar_partialDiffeomorph_symm_eq_zero_iff hfp c (hWc hqW)).mpr
    let D : M → E →L[ℝ] ℝ := fun y => mfderiv I 𝓘(ℝ,ℝ) (finitePerturbation f φ q.1) y
    exact (congrArg D (c.left_inv hqs)).trans hcrit
  have hmodel := hq (by unfold IsCriticalPointAt; rw [mfderiv_eq_fderiv]; exact hc0)
  have hslice : ContDiffAt ℝ 2 (G q.1) (c q.2) :=
    (hG.contDiffAt.comp (c q.2) (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
  have hess := injective_hessian_bijective ((model_nondegenerate_iff hslice).mp hmodel).2
  rw [(hFeq q.1 (c q.2) hqW).fderiv.fderiv_eq] at hess
  let d := DifferentialGeometry.Manifold.interiorChart I ∞ q.2
  have hyI : I.IsInteriorPoint q.2 := DifferentialGeometry.Manifold.isInteriorPoint_of_mem_interiorChart_source I ∞ (by simp) hqs
  have hyd : q.2 ∈ d.source := (DifferentialGeometry.Manifold.mem_interiorChart_source_iff I ∞ q.2).mpr hyI
  exact isNondegenerateCriticalPointAt_of_bijective_hessian hfp hyI hcrit
    ((bijective_hessian_partialDiffeomorph_chart_iff hfp c d hqs hyd hcrit).mpr hess)

/-- Uniform parameter stability on a compact subset of the actual interior;
no Boundaryless hypothesis on the full manifold. -/
theorem eventually_morse_finitePerturbation_on_compact {n : ℕ} {f : M → ℝ}
    {φ : Fin n → M → ℝ} (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (φ i)) {K : Set M}
    (hK : IsCompact K) (hKI : ∀ x ∈ K, I.IsInteriorPoint x)
    (hm : ∀ x ∈ K, IsCriticalPointAt I f x → IsNondegenerateCriticalPointAt I f x) :
    ∀ᶠ p : Fin n → ℝ in 𝓝 0, ∀ x ∈ K,
      IsCriticalPointAt I (finitePerturbation f φ p) x →
        IsNondegenerateCriticalPointAt I (finitePerturbation f φ p) x := by
  apply hK.eventually_forall_of_forall_eventually
  intro x hx
  exact eventually_morse_finitePerturbation_interior hf hφ (hKI x hx) (hm x hx)

end Poincare4D.GlobalProperMorse
