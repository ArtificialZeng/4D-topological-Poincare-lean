import FiniteSupportedGermCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFiniteDisjointSupportedZeroFamily
open Set Function Filter Metric Topology
open scoped ContDiff BigOperators
variable {ι : Type} [Fintype ι]
  {F : ι → ℝ × (ℂ × ℂ) → ℂ × ℂ} {C : ι → Set ℂ} {rho : ℝ}

lemma aggregate_joint_smooth
    (hF : ∀ i, ContDiffOn ℝ ∞ (F i) (univ ×ˢ (univ ×ˢ ball (0:ℂ) rho))) :
    ContDiffOn ℝ ∞ (finiteSupportedAggregate F) (univ ×ˢ (univ ×ˢ ball (0:ℂ) rho)) := by
  have hsum : ContDiffOn ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => ∑ i, (F i q - q.2))
      (univ ×ˢ (univ ×ˢ ball (0:ℂ) rho)) :=
    ContDiffOn.sum (fun i _ => (hF i).sub contDiff_snd.contDiffOn)
  exact contDiff_snd.contDiffOn.add hsum

lemma aggregate_zero (hzero : ∀ i (s : ℝ) (z : ℂ), F i (s,(z,0)) = (z,0))
    (s : ℝ) (z : ℂ) : finiteSupportedAggregate F (s,(z,0)) = (z,0) := by
  simp [finiteSupportedAggregate,hzero]

lemma aggregate_start (hstart : ∀ i p, F i (0,p) = p) (p : ℂ × ℂ) :
    finiteSupportedAggregate F (0,p) = p := by
  simp [finiteSupportedAggregate,hstart]

lemma aggregate_empty (hEmpty : IsEmpty ι) (q : ℝ × (ℂ × ℂ)) :
    finiteSupportedAggregate F q = q.2 := by
  let : IsEmpty ι := hEmpty
  simp [finiteSupportedAggregate]

/-- COMPLETE actual zero derivative by local function equality to the sole
active family, with all other summands literally identity nearby. -/
lemma aggregate_complete_zero_jet_on_support
    (hC : ∀ i, IsClosed (C i))
    (hsep : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hout : ∀ i (s : ℝ) p, p.1 ∉ C i → F i (s,p) = p)
    (i : ι) (s : ℝ) (z : ℂ) (hz : z ∈ C i) :
    fderiv ℝ (fun p => finiteSupportedAggregate F (s,p)) (z,0) =
      fderiv ℝ (fun p => F i (s,p)) (z,0) :=
  (aggregate_germ_on_source_support hC hsep hout i s (z,0) hz).fderiv_eq

lemma aggregate_complete_zero_jet_outside
    (hC : ∀ i, IsClosed (C i))
    (hout : ∀ i (s : ℝ) p, p.1 ∉ C i → F i (s,p) = p)
    (s : ℝ) (z : ℂ) (hz : z ∉ ⋃ i, C i) :
    fderiv ℝ (fun p => finiteSupportedAggregate F (s,p)) (z,0) =
      ContinuousLinearMap.id ℝ (ℂ × ℂ) := by
  have h := (aggregate_germ_outside_source_union hC hout s (z,0) hz).fderiv_eq (𝕜 := ℝ)
  simpa using h

/-- Invertibility is inherited from the actual active-family germ or actual
identity germ. No invertibility statement about a sum of matrices is used. -/
lemma aggregate_zero_derivative_invertible
    (hC : ∀ i, IsClosed (C i))
    (hsep : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hout : ∀ i (s : ℝ) p, p.1 ∉ C i → F i (s,p) = p)
    (hinv : ∀ i (s : ℝ) (z : ℂ), (fderiv ℝ (fun p => F i (s,p)) (z,0)).IsInvertible)
    (s : ℝ) (z : ℂ) :
    (fderiv ℝ (fun p => finiteSupportedAggregate F (s,p)) (z,0)).IsInvertible := by
  classical
  by_cases hz : z ∈ ⋃ i, C i
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    rw [aggregate_complete_zero_jet_on_support hC hsep hout i s z hi]
    exact hinv i s z
  · rw [aggregate_complete_zero_jet_outside hC hout s z hz]
    exact ⟨ContinuousLinearEquiv.refl ℝ (ℂ × ℂ),rfl⟩

theorem finiteSupportedZeroFamilyTarget_holds : finiteSupportedZeroFamilyTarget := by
  intro ι _ rho F C _hr hF hzero hinv hstart hC hsep hout
  exact ⟨{
    joint_smooth := aggregate_joint_smooth hF
    zero := aggregate_zero hzero
    start := aggregate_start hstart
    on_support := aggregate_on_source_support hsep hout
    outside := aggregate_outside_source_union hout
    germ_on_support := fun i s z hz => aggregate_germ_on_source_support hC hsep hout i s (z,0) hz
    germ_outside := fun s z hz => aggregate_germ_outside_source_union hC hout s (z,0) hz
    complete_jet_on_support := aggregate_complete_zero_jet_on_support hC hsep hout
    complete_jet_outside := aggregate_complete_zero_jet_outside hC hout
    derivative_invertible := aggregate_zero_derivative_invertible hC hsep hout hinv
    empty := aggregate_empty
  }⟩

end Poincare4D.ActualFiniteDisjointSupportedZeroFamily
#print axioms Poincare4D.ActualFiniteDisjointSupportedZeroFamily.finiteSupportedZeroFamilyTarget_holds
