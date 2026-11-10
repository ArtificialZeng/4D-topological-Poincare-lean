import StarLikeChart

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology Filter

/-- A continuous star radius can be chosen simultaneously on every fibre of a
compact base quotient. This is the fibre form of the October insertion lemma. -/
theorem exists_continuous_fibre_radius {Z0 Z : Type} [MetricSpace Z0] [CompactSpace Z0] [MetricSpace Z]
    (g : Z0 → Z) (hg : Continuous g) {q : Z → ℝ} (hq : UpperSemicontinuous q) (hq0 : ∀ z, 0 ≤ q z)
    {O : Set (Z0 × ℝ)} (hO : IsOpen O)
    (hseg : ∀ a : Z0, ∀ s ∈ Icc (0 : ℝ) (q (g a)), (a,s) ∈ O) :
    ∃ r : Z → ℝ, Continuous r ∧ (∀ z, q z < r z) ∧
      ∀ a : Z0, ∀ s ∈ Icc (0 : ℝ) (r (g a)), (a,s) ∈ O := by
  let adm : Z → Set ℝ := fun z => {c | q z < c ∧ ∀ a : Z0, g a = z → ∀ s ∈ Icc (0 : ℝ) c, (a,s) ∈ O}
  have hconv : ∀ z, Convex ℝ (adm z) := by
    intro z
    rw [convex_iff_ordConnected]
    refine ⟨fun c1 h1 c2 h2 c hc => ⟨h1.1.trans_le hc.1,?_⟩⟩
    intro a ha s hs
    exact h2.2 a ha s ⟨hs.1,hs.2.trans hc.2⟩
  have hlocal : ∀ z0 : Z, ∃ c : ℝ, ∀ᶠ z in 𝓝 z0, c ∈ adm z := by
    intro z0
    have hK : IsCompact (g ⁻¹' {z0}) := (isClosed_singleton.preimage hg).isCompact
    have hKS : (g ⁻¹' {z0}) ×ˢ Icc (0 : ℝ) (q z0) ⊆ O := by
      rintro ⟨a,s⟩ ⟨ha,hs⟩
      have he : g a = z0 := ha
      exact hseg a s (he.symm ▸ hs)
    obtain ⟨u,v,hu,hv,hKu,hIv,huv⟩ := generalized_tube_lemma hK isCompact_Icc hO hKS
    obtain ⟨eta,heta,hball⟩ := Metric.isOpen_iff.mp hv (q z0) (hIv ⟨hq0 z0,le_rfl⟩)
    have h1 : ∀ᶠ z in 𝓝 z0, q z < q z0+eta/2 := hq z0 _ (by linarith)
    have h2 : ∀ᶠ z in 𝓝 z0, ∀ a : Z0, g a = z → a ∈ u := by
      have hh := hg.isClosedMap.eventually_nhds_fiber z0 (fun a ha => hu.mem_nhds (hKu ha))
      filter_upwards [hh] with z hz
      intro a ha
      exact hz a ha
    refine ⟨q z0+eta/2,?_⟩
    filter_upwards [h1,h2] with z hz hzu
    refine ⟨hz,?_⟩
    intro a ha s hs
    apply huv
    refine ⟨hzu a ha,?_⟩
    by_cases hsq : s ≤ q z0
    · exact hIv ⟨hs.1,hsq⟩
    · apply hball
      rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (by linarith : 0 < s-q z0)]
      linarith [hs.2]
  obtain ⟨r,hr⟩ := exists_continuous_forall_mem_convex_of_local_const hconv hlocal
  exact ⟨r,r.continuous,fun z => (hr z).1,fun a s hs => (hr (g a)).2 a rfl s hs⟩

end Poincare4D.IdealDesign.HoleParam
