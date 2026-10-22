import QuotientSectionLiftingTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open Set Function Filter Topology Bundle
open scoped Classical

namespace Poincare4D.ActualQuotientSectionLifting

section BundleOperations
variable {B F : Type*} {E : B → Type*}
  [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- Fiberwise scalar multiplication is continuous for genuine bundle sections. -/
theorem continuousAt_smul_section (φ : B → ℝ) (v : ∀ b, E b) (b : B)
    (hφ : ContinuousAt φ b) (hv : ContinuousAt (fun y => (⟨y,v y⟩ : TotalSpace F E)) b) :
    ContinuousAt (fun y => (⟨y,φ y • v y⟩ : TotalSpace F E)) b := by
  rw [FiberBundle.continuousAt_section F b] at hv ⊢
  let e := trivializationAt F E b
  apply (hφ.smul hv).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E b)] with y hy
  exact (e.linear ℝ hy).map_smul (φ y) (v y)

/-- Finite fiberwise sums retain continuity in the actual total-space topology. -/
theorem continuous_add_section (v w : ∀ b, E b)
    (hv : Continuous (fun y => (⟨y,v y⟩ : TotalSpace F E)))
    (hw : Continuous (fun y => (⟨y,w y⟩ : TotalSpace F E))) :
    Continuous (fun y => (⟨y,v y+w y⟩ : TotalSpace F E)) := by
  apply continuous_iff_continuousAt.mpr
  intro b
  have hvb := hv.continuousAt (x := b)
  have hwb := hw.continuousAt (x := b)
  rw [FiberBundle.continuousAt_section F b] at hvb hwb ⊢
  let e := trivializationAt F E b
  apply (hvb.add hwb).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E b)] with y hy
  exact (e.linear ℝ hy).map_add (v y) (w y)

theorem continuous_finset_section_sum {ι : Type*} (s : Finset ι) (v : ι → ∀ b, E b)
    (hv : ∀ i ∈ s, Continuous (fun y => (⟨y,v i y⟩ : TotalSpace F E))) :
    Continuous (fun y => (⟨y,∑ i ∈ s, v i y⟩ : TotalSpace F E)) := by
  induction s using Finset.induction_on with
  | empty =>
      convert! (Bundle.Trivialization.continuous_zeroSection (F := F) (E := E) ℝ) using 1
  | @insert i s hi ih =>
      simpa only [Finset.sum_insert hi] using
        continuous_add_section (v i) (fun y => ∑ j ∈ s, v j y)
          (hv i (Finset.mem_insert_self i s))
          (ih (fun j hj => hv j (Finset.mem_insert_of_mem hj)))

/-- A local section weighted by a function supported inside its genuine open
continuity patch extends continuously by zero; no global lift is assumed. -/
theorem continuous_weighted_local_section (φ : B → ℝ) (hφ : Continuous φ)
    (U : Set B) (hU : IsOpen U) (hsub : tsupport φ ⊆ U)
    (v : ∀ b, E b) (hv : ContinuousOn (fun y => (⟨y,v y⟩ : TotalSpace F E)) U) :
    Continuous (fun y => (⟨y,φ y • v y⟩ : TotalSpace F E)) := by
  apply continuous_iff_continuousAt.mpr
  intro b
  by_cases hb : b∈U
  · exact continuousAt_smul_section φ v b hφ.continuousAt (hv.continuousAt (hU.mem_nhds hb))
  · have hbt : b∉tsupport φ := fun ht => hb (hsub ht)
    have hz : ∀ᶠ y in 𝓝 b, φ y=0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hbt] with y hy
      by_contra hn
      exact hy (subset_closure (show y∈support φ from hn))
    apply (Bundle.Trivialization.continuousAt_zeroSection (F := F) (E := E) ℝ b).congr_of_eventuallyEq
    filter_upwards [hz] with y hy
    simp only [hy,zero_smul,Bundle.zeroSection]

end BundleOperations
end Poincare4D.ActualQuotientSectionLifting
