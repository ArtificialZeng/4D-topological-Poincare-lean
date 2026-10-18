import CorneredCutoffPerturbation
import RelativeSelfSeparation

/-! The protected-region self-separation theorem is consumed by the actual
two-cutoff family. One parameter bound preserves immersion on the regular
part and excludes near-diagonal coincidences on the entire compact source,
including protected corners. The old protected local injectivity and regular
buffer remain explicit geometric inputs, not assertions about the final map. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CoreReembedding.CorneredSelfSeparation
open Set Filter Metric Topology
open WhitneyGeneralPosition DoubleCutoffPerturbation CorneredCutoffPerturbation
open scoped ContDiff

theorem exists_small_separated_doublePerturbation
    (δ : ℂ → Ambient) (ρ₀ ρ₁ : ℂ → ℝ)
    (hδcont : Continuous δ) {O S K P : Set ℂ}
    (hO : IsOpen O) (hδ : ContDiffOn ℝ ∞ δ O)
    (hS : IsCompact S) (hK : IsCompact K) (hKO : K ⊆ O) (hP : IsOpen P)
    (hcover : S ⊆ P ∪ interior K)
    (hlocal : ∀ x ∈ S ∩ P, ∃ V : Set ℂ,
      IsOpen V ∧ x ∈ V ∧ InjOn δ (V ∩ S))
    (hKimm : ∀ z ∈ K, Function.Injective (fderiv ℝ δ z))
    (hρ₀ : ContDiff ℝ ∞ ρ₀) (hρ₁ : ContDiff ℝ ∞ ρ₁)
    (hc₀ : HasCompactSupport ρ₀) (hc₁ : HasCompactSupport ρ₁)
    (hs₀ : tsupport ρ₀ ⊆ S ∩ O) (hs₁ : tsupport ρ₁ ⊆ S ∩ O)
    (hdisjoint : Disjoint P (tsupport ρ₀ ∪ tsupport ρ₁))
    (hbound₀ : ∀ z, 0 ≤ ρ₀ z ∧ ρ₀ z ≤ 1)
    (hbound₁ : ∀ z, 0 ≤ ρ₁ z ∧ ρ₁ z ≤ 1)
    (himm : ∀ z ∈ S ∩ O, Function.Injective (fderiv ℝ δ z))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∃ r > 0, ∀ v : Ambient × Ambient, ‖v‖ < η →
      Continuous (doublePerturb δ ρ₀ ρ₁ v.1 v.2) ∧
      ContDiffOn ℝ ∞ (doublePerturb δ ρ₀ ρ₁ v.1 v.2) O ∧
      (∀ z ∈ S ∩ O,
        Function.Injective (fderiv ℝ (doublePerturb δ ρ₀ ρ₁ v.1 v.2) z)) ∧
      (∀ z, ‖doublePerturb δ ρ₀ ρ₁ v.1 v.2 z - δ z‖ < ε) ∧
      (∀ z, ‖fderiv ℝ (doublePerturb δ ρ₀ ρ₁ v.1 v.2) z - fderiv ℝ δ z‖ < ε) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        doublePerturb δ ρ₀ ρ₁ v.1 v.2 x = doublePerturb δ ρ₀ ρ₁ v.1 v.2 y →
        r ≤ dist x y) ∧
      ∀ z ∉ tsupport ρ₀ ∪ tsupport ρ₁,
        doublePerturb δ ρ₀ ρ₁ v.1 v.2 =ᶠ[𝓝 z] δ := by
  have hD : ContinuousOn (fderiv ℝ δ) K := by
    intro z hz
    exact ((hδ.contDiffAt (hO.mem_nhds (hKO hz))).continuousAt_fderiv
      (by simp)).continuousWithinAt
  obtain ⟨κ,hκ,r,hr,hsep⟩ := hS.exists_pos_self_separation_of_eqOn_protected
    hK hP hcover hlocal hD hKimm
  obtain ⟨η,hη,hsmall⟩ := exists_small_relative_doublePerturbation
    δ ρ₀ ρ₁ hδcont hO hδ hρ₀ hρ₁ hc₀ hc₁ hs₀ hs₁ hbound₀ hbound₁
    himm (lt_min hε hκ)
  refine ⟨η,hη,r,hr,?_⟩
  intro v hv
  obtain ⟨hgcont,hg,hgimm,hg₀,hg₁,hfixed⟩ := hsmall v hv
  refine ⟨hgcont,hg,hgimm,fun z => (hg₀ z).trans_le (min_le_left _ _),
    fun z => (hg₁ z).trans_le (min_le_left _ _),?_,hfixed⟩
  apply hsep
  · intro z hz
    exact (hfixed z (fun hc => disjoint_left.mp hdisjoint hz.2 hc)).self_of_nhds
  · intro z hz
    exact (hg.contDiffAt (hO.mem_nhds (hKO hz))).differentiableAt (by simp)
  · intro z _
    exact (hg₁ z).trans_le (min_le_right _ _)

end Poincare4D.CoreReembedding.CorneredSelfSeparation
