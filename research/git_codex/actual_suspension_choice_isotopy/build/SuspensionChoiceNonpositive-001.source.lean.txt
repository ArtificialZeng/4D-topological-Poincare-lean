import SuspensionChoiceIsotopyCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualSuspensionChoiceIsotopy

open ProperCobordism NativeComparisonTransport NativeJointSuspension
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {H : CappedCylinder (U : Set P) × ℝ → ℝ} {εS εT : ℝ}

/-- A sign change would yield a genuine zero by the real IVT on the connected
parameter interval, contradicting the proved all-time zero iff. No sign or
sublevel-preservation input is used. -/
theorem actualChoice_nonpositive_iff (S : GeneralComparisonSuspension U H εS)
    (T : GeneralComparisonSuspension U H εT) (s : unitInterval)
    (x : CappedCylinder (U : Set P)) :
    H (actualChoice S T s x,1)≤0 ↔ H (x,1)≤0 := by
  let f : unitInterval → ℝ := fun u => H (actualChoice S T u x,1)
  have hf : Continuous f := S.H_smooth.continuous.comp
    (((actualChoice_continuous S T).comp (continuous_id.prodMk continuous_const)).prodMk
      continuous_const)
  have hf1 : f 1=H (x,1) := by
    change H (actualChoice S T 1 x,1)=H (x,1)
    rw [actualChoice_one]
    rfl
  by_cases hz : H (x,1)=0
  · have hs := (actualChoice_zero_iff S T s x).mpr hz
    rw [hs,hz]
  · have hne (u : unitInterval) : f u≠0 := fun hu =>
      hz ((actualChoice_zero_iff S T u x).mp hu)
    change f s≤0 ↔ H (x,1)≤0
    constructor
    · intro hs
      by_contra hn
      have hp : 0<H (x,1) := lt_of_not_ge hn
      have hm : (0:ℝ)∈Icc (f s) (f 1) := ⟨hs,by rw [hf1]; exact hp.le⟩
      obtain ⟨u,hu⟩ := intermediate_value_univ s 1 hf hm
      exact hne u hu
    · intro hx
      by_contra hn
      have hp : 0<f s := lt_of_not_ge hn
      have hm : (0:ℝ)∈Icc (f 1) (f s) := ⟨by rw [hf1]; exact hx,hp.le⟩
      obtain ⟨u,hu⟩ := intermediate_value_univ 1 s hf hm
      exact hne u hu

def actualNonpositiveChoice (S : GeneralComparisonSuspension U H εS)
    (T : GeneralComparisonSuspension U H εT) (s : unitInterval) :
    {x : CappedCylinder (U : Set P) | H (x,1)≤0} ≃ₜ
      {x : CappedCylinder (U : Set P) | H (x,1)≤0} :=
  (actualChoice S T s).subtype (fun x => (actualChoice_nonpositive_iff S T s x).symm)

theorem actualNonpositiveChoice_continuous (S : GeneralComparisonSuspension U H εS)
    (T : GeneralComparisonSuspension U H εT) :
    Continuous (fun sx : unitInterval×{x : CappedCylinder (U : Set P) | H (x,1)≤0} =>
      actualNonpositiveChoice S T sx.1 sx.2) :=
  ((actualChoice_continuous S T).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem actualNonpositiveChoice_inverse_continuous (S : GeneralComparisonSuspension U H εS)
    (T : GeneralComparisonSuspension U H εT) :
    Continuous (fun sx : unitInterval×{x : CappedCylinder (U : Set P) | H (x,1)≤0} =>
      (actualNonpositiveChoice S T sx.1).symm sx.2) :=
  ((actualChoice_inverse_continuous S T).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem actualNonpositiveChoice_one (S : GeneralComparisonSuspension U H εS)
    (T : GeneralComparisonSuspension U H εT) :
    actualNonpositiveChoice S T 1=Homeomorph.refl {x : CappedCylinder (U : Set P) | H (x,1)≤0} := by
  apply Homeomorph.ext
  intro x
  apply Subtype.ext
  change actualChoice S T 1 x.val=x.val
  rw [actualChoice_one]
  rfl

theorem choiceNonpositiveProperty_holds (S : GeneralComparisonSuspension U H εS)
    (T : GeneralComparisonSuspension U H εT) : choiceNonpositiveProperty S T := by
  refine ⟨actualChoice S T,fun _ _ => rfl,fun _ _ => rfl,actualChoice_continuous S T,
    actualChoice_inverse_continuous S T,actualChoice_zero S T,actualChoice_one S T,
    actualChoice_zero_iff S T,actualChoice_nonpositive_iff S T,actualNonpositiveChoice S T,
    actualNonpositiveChoice_continuous S T,actualNonpositiveChoice_inverse_continuous S T,
    fun _ _ => rfl,fun _ _ => rfl,?_,actualNonpositiveChoice_one S T⟩
  intro x
  change actualChoice S T 0 x.val=T.endpointHomeomorph (S.endpointHomeomorph.symm x.val)
  rw [actualChoice_zero]
  rfl

theorem actual_choice_nonpositive : choiceNonpositiveTarget := by
  intro P _ _ _ _ U H εS εT S T
  exact choiceNonpositiveProperty_holds S T

#print axioms actual_choice_nonpositive
end Poincare4D.ActualSuspensionChoiceIsotopy
