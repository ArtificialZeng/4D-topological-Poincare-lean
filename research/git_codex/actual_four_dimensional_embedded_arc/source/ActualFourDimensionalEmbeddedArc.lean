import ContinuousLoopToEmbeddedLoop
import LocalSupportedPointCorrection
import RegularLoopHalfArc

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Manifold ContDiff

namespace Poincare4D.ActualFourDimensionalEmbeddedArc
open ContinuousLoopToEmbeddedLoop LocalSupportedPointCorrection RegularLoopHalfArc

private theorem diffeomorph_mem_open_of_supported
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} (F : M ≃ₘ⟮I, I⟯ M)
    {K D : Set M} (hKD : K ⊆ D)
    (hfix : ∀ x ∉ K, F x = x ∧ F.symm x = x) {x : M} (hx : x ∈ D) :
    F x ∈ D := by
  by_contra hnot
  have hxK : F x ∉ K := fun h => hnot (hKD h)
  have he : x = F x := by
    simpa only [Diffeomorph.symm_apply_apply] using (hfix (F x) hxK).2
  exact hnot (he ▸ hx)

variable {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (I4 : ModelWithCorners ℝ (Fin 4 → ℝ) H)
  [IsManifold I4 ∞ M] [T2Space M] [I4.Boundaryless]

/-- An actual path in an open subset of a genuine boundaryless smooth
four-manifold produces a smooth regular embedded interval arc with the
EXACT original endpoints. No smooth/regular curve or embedding is an input.
The curve is defined smoothly on all of ℝ, including at both endpoints. -/
theorem exists_regular_embedded_arc
    {D : Set M} (hD : IsOpen D) {p q : M} (hpq : p ≠ q)
    (hjoin : JoinedIn D p q) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I4 ∞ γ ∧ γ 0 = p ∧ γ 1 = q ∧
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D) ∧ InjOn γ (Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) I4 γ t (1 : ℝ) ≠ 0 := by
  obtain ⟨Vp, Vq, hVp, hVq, hpVp, hqVq, hdisj⟩ := t2_separation hpq
  obtain ⟨A, hA, hpA, hAVp, hcorrectP⟩ :=
    exists_local_supported_correction I4 (D ∩ Vp) (hD.inter hVp) p
      ⟨hjoin.source_mem, hpVp⟩
  obtain ⟨B, hB, hqB, hBVq, hcorrectQ⟩ :=
    exists_local_supported_correction I4 (D ∩ Vq) (hD.inter hVq) q
      ⟨hjoin.target_mem, hqVq⟩
  obtain ⟨c, hc, _hper, hcD, hcA, hcB, hcimm, hcinj⟩ :=
    exists_embedded_periodic_loop_near_path I4 hD hjoin hA hB hpA hqB
  obtain ⟨Fp, Kp, _hKpc, hKp, hFp, hFpfix⟩ := hcorrectP (c 0) hcA
  obtain ⟨Fq, Kq, _hKqc, hKq, hFq, hFqfix⟩ := hcorrectQ (c (1 / 2)) hcB
  have hpnotKq : p ∉ Kq := by
    intro hpKq
    exact Set.disjoint_left.mp hdisj hpVp (hKq hpKq).2
  have hhalfnotKp : c (1 / 2 : ℝ) ∉ Kp := by
    intro hhalfKp
    exact Set.disjoint_left.mp hdisj (hKp hhalfKp).2 (hBVq hcB).2
  let F := Fp.trans Fq
  let d : ℝ → M := F ∘ c
  have hd : ContMDiff 𝓘(ℝ, ℝ) I4 ∞ d := F.contMDiff.comp hc
  have hd0 : d 0 = p := by
    change Fq (Fp (c 0)) = p
    rw [hFp, (hFqfix p hpnotKq).1]
  have hdhalf : d (1 / 2 : ℝ) = q := by
    change Fq (Fp (c (1 / 2))) = q
    rw [(hFpfix _ hhalfnotKp).1, hFq]
  have hdD : ∀ t, d t ∈ D := by
    intro t
    apply diffeomorph_mem_open_of_supported Fq (hKq.trans inter_subset_left) hFqfix
    exact diffeomorph_mem_open_of_supported Fp (hKp.trans inter_subset_left) hFpfix (hcD t)
  have hdimm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I4 d t (1 : ℝ) ≠ 0 :=
    fun t => postcompose_immersion I4 F hc t (hcimm t)
  have hdinj : ∀ t s, d t = d s → ∃ k : ℤ, s = t + k := by
    intro t s hts
    exact hcinj t s (F.injective hts)
  refine ⟨halfArc d, contMDiff_halfArc I4 hd, ?_, ?_, ?_,
    halfArc_injOn I4 hdinj, ?_⟩
  · simpa only [halfArc, zero_div] using hd0
  · simpa only [halfArc, one_div] using hdhalf
  · intro t _
    exact hdD (t / 2)
  · intro t _
    exact halfArc_immersion I4 hd hdimm t

end Poincare4D.ActualFourDimensionalEmbeddedArc
