import EndChartTransfer

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff
namespace Poincare4D.EndLocalRounding
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

/-- Compact ellipsoidal collar region in physical inward coordinates. -/
def endRegion (n : ℕ) (R : ℝ) : Set (MorseModel n × ℝ) :=
  {z | 0≤z.2 ∧ morseNorm n z.1^2+2*z.2≤R^2}

theorem endRegion_isCompact (n : ℕ) (R : ℝ) (hR : 0≤R) :
    IsCompact (endRegion n R) := by
  have hρ : Continuous (morseNorm n) :=
    continuous_norm.comp (PiLp.continuous_toLp (p:=(2:ENNReal)) (β:=fun _ : Fin n => ℝ))
  have hC : IsCompact {y : MorseModel n | morseNorm n y≤R} := by
    apply (isCompact_closedBall (0:MorseModel n) R).of_isClosed_subset
      (isClosed_le hρ continuous_const)
    intro y hy
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (morseNorm_piNorm_le y).trans hy
  have hclosed : IsClosed (endRegion n R) :=
    (isClosed_le continuous_const continuous_snd).inter
      (isClosed_le ((hρ.comp continuous_fst).pow 2 |>.add (continuous_snd.const_mul 2)) continuous_const)
  apply (hC.prod isCompact_Icc).of_isClosed_subset hclosed
  intro z hz
  change (morseNorm n z.1≤R) ∧ z.2∈Icc (0:ℝ) (R^2/2)
  have hρ0 : 0≤morseNorm n z.1 := norm_nonneg _
  constructor
  · nlinarith [hz.1,hz.2]
  · exact ⟨hz.1,by nlinarith [hz.2,sq_nonneg (morseNorm n z.1)]⟩

/-- Relative to the physical closed inward half-space, the correction has
actual compact support. Outside the old collar ellipsoid it is exactly zero. -/
theorem endFamily_compact_correction {n k : ℕ} (hk : k≤n)
    (c ε r δ R₀ R₁ s : ℝ) (hR : R₀<R₁) (hR₀ : 0≤R₀) :
    HasCompactSupport (fun z : {z : MorseModel n × ℝ // 0≤z.2} =>
      endFamily hk c ε r δ R₀ R₁ s z.val-
        (morseNormalForm hk c z.val.1+z.val.2-c+ε*(1-2*s))) := by
  let K : Set {z : MorseModel n × ℝ // 0≤z.2} := Subtype.val ⁻¹' endRegion n R₁
  have hclosed : IsClosed {z : MorseModel n × ℝ | 0≤z.2} :=
    isClosed_le continuous_const continuous_snd
  have hK : IsCompact K :=
    (IsClosed.isClosedEmbedding_subtypeVal hclosed).isCompact_preimage
      (endRegion_isCompact n R₁ (hR₀.trans hR.le))
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal
  · intro z hz
    change 0≤z.val.2 ∧ morseNorm n z.val.1^2+2*z.val.2≤R₁^2
    refine ⟨z.property,?_⟩
    by_contra h
    have hout := endFamily_outside hk c ε r δ R₀ R₁ s hR hR₀ z.val (le_of_not_ge h)
    exact hz (sub_eq_zero.mpr hout)
  · exact ((endRegion_isCompact n R₁ (hR₀.trans hR.le)).isClosed.preimage continuous_subtype_val)

#print axioms endRegion_isCompact
#print axioms endFamily_compact_correction
end Poincare4D.EndLocalRounding
