import FiniteSupportedZeroTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFiniteDisjointSupportedZeroFamily
open Set Function Filter Metric Topology
open scoped ContDiff BigOperators
variable {ι : Type} [Fintype ι]
  {F : ι → ℝ × (ℂ × ℂ) → ℂ × ℂ} {C : ι → Set ℂ}

lemma aggregate_eq_one_of_others_identity (i : ι) (s : ℝ) (p : ℂ × ℂ)
    (hother : ∀ j, j ≠ i → F j (s,p) = p) :
    finiteSupportedAggregate F (s,p) = F i (s,p) := by
  classical
  have hsum : (∑ j, (F j (s,p)-p)) = F i (s,p)-p := by
    apply Finset.sum_eq_single i
    · intro j _ hji
      rw [hother j hji,sub_self]
    · simp
  change p + (∑ j, (F j (s,p)-p)) = _
  rw [hsum]
  abel

lemma aggregate_on_source_support
    (hsep : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hout : ∀ i (s : ℝ) p, p.1 ∉ C i → F i (s,p) = p)
    (i : ι) (s : ℝ) (p : ℂ × ℂ) (hp : p.1 ∈ C i) :
    finiteSupportedAggregate F (s,p) = F i (s,p) := by
  apply aggregate_eq_one_of_others_identity i s p
  intro j hji
  apply hout j s p
  intro hpj
  exact Set.disjoint_left.mp (hsep hji.symm) hp hpj

lemma aggregate_outside_source_union
    (hout : ∀ i (s : ℝ) p, p.1 ∉ C i → F i (s,p) = p)
    (s : ℝ) (p : ℂ × ℂ) (hp : p.1 ∉ ⋃ i, C i) :
    finiteSupportedAggregate F (s,p) = p := by
  have hi : ∀ i, F i (s,p) = p :=
    fun i => hout i s p (fun h => hp (mem_iUnion.mpr ⟨i,h⟩))
  simp [finiteSupportedAggregate,hi]

/-- All closed source supports except the one actually active. -/
def otherSourceSupports (C : ι → Set ℂ) (i : ι) : Set ℂ :=
  ⋃ j : {j : ι // j ≠ i}, C j.val

lemma other_source_supports_closed (hC : ∀ i, IsClosed (C i)) (i : ι) :
    IsClosed (otherSourceSupports C i) :=
  isClosed_iUnion_of_finite (fun j : {j : ι // j ≠ i} => hC j.val)

omit [Fintype ι] in
lemma source_avoids_other_supports
    (hsep : Pairwise (fun i j => Disjoint (C i) (C j)))
    {i : ι} {z : ℂ} (hz : z ∈ C i) : z ∉ otherSourceSupports C i := by
  rintro hzother
  obtain ⟨j,hj⟩ := mem_iUnion.mp hzother
  exact Set.disjoint_left.mp (hsep j.property.symm) hz hj

/-- On an actual support, OTHER summands are literally identity on an open
neighborhood obtained from the finite CLOSED union of other supports. -/
lemma aggregate_germ_on_source_support
    (hC : ∀ i, IsClosed (C i))
    (hsep : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hout : ∀ i (s : ℝ) p, p.1 ∉ C i → F i (s,p) = p)
    (i : ι) (s : ℝ) (p0 : ℂ × ℂ) (hp0 : p0.1 ∈ C i) :
    (fun p => finiteSupportedAggregate F (s,p)) =ᶠ[𝓝 p0] (fun p => F i (s,p)) := by
  have hO : IsOpen (otherSourceSupports C i)ᶜ :=
    (other_source_supports_closed hC i).isOpen_compl
  have hN : ∀ᶠ p : ℂ × ℂ in 𝓝 p0, p.1 ∈ (otherSourceSupports C i)ᶜ :=
    (hO.preimage continuous_fst).mem_nhds (source_avoids_other_supports hsep hp0)
  filter_upwards [hN] with p hp
  apply aggregate_eq_one_of_others_identity i s p
  intro j hji
  apply hout j s p
  intro hj
  exact hp (mem_iUnion.mpr ⟨⟨j,hji⟩,hj⟩)

/-- Outside the finite CLOSED union, the WHOLE actual aggregate has an identity
germ. No nonempty support or positive distance is assumed. -/
lemma aggregate_germ_outside_source_union
    (hC : ∀ i, IsClosed (C i))
    (hout : ∀ i (s : ℝ) p, p.1 ∉ C i → F i (s,p) = p)
    (s : ℝ) (p0 : ℂ × ℂ) (hp0 : p0.1 ∉ ⋃ i, C i) :
    (fun p => finiteSupportedAggregate F (s,p)) =ᶠ[𝓝 p0] (fun p => p) := by
  have hO : IsOpen (⋃ i, C i)ᶜ := (isClosed_iUnion_of_finite hC).isOpen_compl
  have hN : ∀ᶠ p : ℂ × ℂ in 𝓝 p0, p.1 ∈ (⋃ i, C i)ᶜ :=
    (hO.preimage continuous_fst).mem_nhds hp0
  filter_upwards [hN] with p hp
  exact aggregate_outside_source_union hout s p hp

end Poincare4D.ActualFiniteDisjointSupportedZeroFamily
#print axioms Poincare4D.ActualFiniteDisjointSupportedZeroFamily.aggregate_germ_on_source_support
#print axioms Poincare4D.ActualFiniteDisjointSupportedZeroFamily.aggregate_germ_outside_source_union
