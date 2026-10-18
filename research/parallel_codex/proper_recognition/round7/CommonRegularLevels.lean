import ControlledSmoothBarriers
import DifferentialGeometry.Topology.Manifold.Sard

/-! Common regular values for the ACTUAL ambient barrier and both complete
face restrictions. This is a null-critical-values argument, not an intersection
of arbitrary dense sets. The actual capped-barrier consumer follows immediately. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.RegularProperEnds
open Set Topology Filter MeasureTheory ProperCobordism
open scoped Manifold ContDiff ContinuousMap
universe u
variable {P : Type u} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]

omit [T2Space P] in
/-- One level in (0,1) is regular for the ambient function and BOTH actual
face restrictions. The restrictions' smooth compact support is already proved
for the constructed barriers; it is ordinary analytic data here. -/
theorem exists_common_regular_value (f : P × ℝ → ℝ)
    (hf : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,ℝ) ∞ f)
    (hc : HasCompactSupport f)
    (hface : ∀ t : ℝ, ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ (fun x => f (x,t)) ∧
      HasCompactSupport (fun x => f (x,t))) :
    ∃ r ∈ Ioo (0 : ℝ) 1,
      (∀ z, f z = r → mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,ℝ) f z ≠ 0) ∧
      (∀ x, f (x,0) = r → mfderiv (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) (fun y => f (y,0)) x ≠ 0) ∧
      (∀ x, f (x,1) = r → mfderiv (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) (fun y => f (y,1)) x ≠ 0) := by
  let I := (𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))
  let bad := f '' {z | z ∈ tsupport f ∧ ¬ Function.Surjective (mfderiv I 𝓘(ℝ,ℝ) f z)}
  let badFace (t : ℝ) := (fun x => f (x,t)) ''
    {x | x ∈ tsupport (fun y => f (y,t)) ∧ ¬ Function.Surjective
      (mfderiv (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) (fun y => f (y,t)) x)}
  have hbad : volume bad = 0 := hf.sard_of_isCompact hc volume
  have hfaceNull (t : ℝ) : volume (badFace t) = 0 :=
    (hface t).1.sard_of_isCompact (hface t).2 volume
  have hnull : volume (bad ∪ badFace 0 ∪ badFace 1) = 0 :=
    measure_union_null (measure_union_null hbad (hfaceNull 0)) (hfaceNull 1)
  have hgood : ∀ᵐ r ∂volume, r ∉ bad ∪ badFace 0 ∪ badFace 1 := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using hnull
  obtain ⟨r,hr,hreg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show volume (Ioo (0 : ℝ) 1) ≠ 0 by simp) (ae_restrict_of_ae hgood)
  refine ⟨r,hr,?_,?_,?_⟩
  · intro z hz hd
    apply hreg
    refine Or.inl (Or.inl ⟨z,⟨subset_tsupport f (by change f z ≠ 0; rw [hz]; exact hr.1.ne'),?_⟩,hz⟩)
    rw [hd]
    change ¬ Function.Surjective (0 : (Euclidean4 × ℝ) →L[ℝ] ℝ)
    intro hs
    obtain ⟨v,hv⟩ := hs 1
    simp at hv
  · intro x hx hd
    apply hreg
    refine Or.inl (Or.inr ⟨x,⟨subset_tsupport (fun y => f (y,0)) (by change f (x,0) ≠ 0; rw [hx]; exact hr.1.ne'),?_⟩,hx⟩)
    rw [hd]
    change ¬ Function.Surjective (0 : Euclidean4 →L[ℝ] ℝ)
    intro hs
    obtain ⟨v,hv⟩ := hs 1
    simp at hv
  · intro x hx hd
    apply hreg
    refine Or.inr ⟨x,⟨subset_tsupport (fun y => f (y,1)) (by change f (x,1) ≠ 0; rw [hx]; exact hr.1.ne'),?_⟩,hx⟩
    rw [hd]
    change ¬ Function.Surjective (0 : Euclidean4 →L[ℝ] ℝ)
    intro hs
    obtain ⟨v,hv⟩ := hs 1
    simp at hv

/-- The constructed actual barrier now has an actual common regular level.
No regular-neighborhood or regular-value witness is an assumed field. -/
theorem exists_capped_regular_barrier (U : TopologicalSpace.Opens P)
    {K O : Set (CappedCylinder (U : Set P))}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ (f : P × ℝ → ℝ) (r : ℝ),
      ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,ℝ) ∞ f ∧
      HasCompactSupport f ∧ (∀ z, 0 ≤ f z) ∧
      (∀ z ∈ K, 1 ≤ f (ambientInclusion U z)) ∧
      (∀ t : ℝ, ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ (fun x => f (x,t)) ∧
        HasCompactSupport (fun x => f (x,t))) ∧ r ∈ Ioo (0 : ℝ) 1 ∧
      IsCompact {z | r ≤ f (ambientInclusion U z)} ∧
      K ⊆ interior {z | r ≤ f (ambientInclusion U z)} ∧
      {z | r ≤ f (ambientInclusion U z)} ⊆ O ∧
      frontier {z | r ≤ f (ambientInclusion U z)} ⊆ {z | f (ambientInclusion U z) = r} ∧
      (bottom (U : Set P)) ⁻¹' {z | r ≤ f (ambientInclusion U z)} = {x | r ≤ f (x,0)} ∧
      (top (U : Set P)) ⁻¹' {z | r ≤ f (ambientInclusion U z)} = {x : U | r ≤ f (x.val,1)} ∧
      (∀ z, f z = r → mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,ℝ) f z ≠ 0) ∧
      (∀ x, f (x,0) = r → mfderiv (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) (fun y => f (y,0)) x ≠ 0) ∧
      (∀ x, f (x,1) = r → mfderiv (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) (fun y => f (y,1)) x ≠ 0) := by
  obtain ⟨f,hf,hc,hn,hkf,hface,hlevel⟩ := exists_capped_smooth_barrier U hK hO hKO
  obtain ⟨r,hr,hreg,hreg0,hreg1⟩ := exists_common_regular_value f hf hc hface
  obtain ⟨hD,hKi,hDO,hfr,hb,ht⟩ := hlevel r hr
  exact ⟨f,r,hf,hc,hn,hkf,hface,hr,hD,hKi,hDO,hfr,hb,ht,hreg,hreg0,hreg1⟩

end Poincare4D.RegularProperEnds
