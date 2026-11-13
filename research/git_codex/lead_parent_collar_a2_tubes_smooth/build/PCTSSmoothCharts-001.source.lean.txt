import PCTSMain

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
namespace PCTS
open ThreeStageSmoothAtlas PCA2
open GlobalSelfPlumbing (Ambient)

/-- The strictly negative portion removes the closed half-space constraint. -/
theorem negWindow_eq (δ ε τ₀ : ℝ) : negWindow δ ε τ₀ =
    {q : Ambient | |q.1.im| < ε ∧ ‖q.2‖ < δ + ε ∧
      |q.1.re - τ₀| < 1/4 ∧ q.1.im < 0} := by
  ext q
  simp only [negWindow, parentSide, SmoothStageLead.seamModel, SmoothStageLead.phaseWindow,
    mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨⟨⟨ha,hb,_⟩,_⟩,hc⟩,hd⟩
    exact ⟨ha,hb,hc,hd⟩
  · rintro ⟨ha,hb,hc,hd⟩
    exact ⟨⟨⟨⟨ha,hb,Or.inl hd.le⟩,hd.le⟩,hc⟩,hd⟩

theorem isOpen_negWindow (δ ε τ₀ : ℝ) : IsOpen (negWindow δ ε τ₀) := by
  rw [negWindow_eq]
  exact (isOpen_lt contDiff_im_fst.continuous.abs continuous_const).inter
    ((isOpen_lt continuous_snd.norm continuous_const).inter
      ((isOpen_lt ((contDiff_re_fst.continuous).sub continuous_const).abs continuous_const).inter
        (isOpen_lt contDiff_im_fst.continuous continuous_const)))

/-- Canonical transitions from a genuine local coordinate diffeomorphism on an open
source. Injectivity is supplied for the actual map, not assumed of a replacement chart. -/
theorem canonical_compat_of_chart {n : ℕ} (sign : Fin n → Bool)
    (S : Set Ambient) (hS : IsOpen S) (f : S → FiniteKinkPlumbing.Space sign)
    (hf : Function.Injective f) (a : Option (FiniteKinkPorts.Label n))
    (F : Ambient → Ambient) (hF : ContDiffOn ℝ ∞ F S)
    (hder : ∀ q ∈ S, (fderiv ℝ F q).IsInvertible)
    (hd : ∀ q ∈ S, F q ∈ blockSrc a)
    (hform : ∀ q : S, f q = (blockMap sign a ⟨F q, hd q q.2⟩ : FiniteKinkPlumbing.Space sign))
    (i : Option (FiniteKinkPorts.Label n)) :
    compatOn f (fun p : blockSrc i => (blockMap sign i p : FiniteKinkPlumbing.Space sign)) ∧
    compatOn (fun p : blockSrc i => (blockMap sign i p : FiniteKinkPlumbing.Space sign)) f := by
  have hinj : InjOn F S := by
    intro q hq q' hq' he
    have hp : (⟨F q,hd q hq⟩ : blockSrc a) = ⟨F q',hd q' hq'⟩ := Subtype.ext he
    have he' : f ⟨q,hq⟩ = f ⟨q',hq'⟩ := by rw [hform, hform, hp]
    exact congrArg Subtype.val (hf he')
  obtain ⟨hop,hInverse⟩ := pcs_ift_on hS hF hder
  obtain ⟨Q,hQ,hQl⟩ := hInverse hinj
  have himg : IsOpen (F '' S) := hop S subset_rfl hS
  have hQa : ∀ q ∈ S, ContDiffAt ℝ ∞ Q (F q) :=
    fun q hq => hQ.contDiffAt (himg.mem_nhds ⟨q,hq,rfl⟩)
  obtain ⟨τ₁,hτ₁,he₁⟩ := (blockFamily sign).trans i a
  obtain ⟨τ₂,hτ₂,he₂⟩ := (blockFamily sign).trans a i
  constructor
  · refine compatOn_of_pointwise (τ₂ ∘ F) fun q p he => ?_
    have hb : blockMap sign a ⟨F q,hd q q.2⟩ = blockMap sign i p := by
      apply Subtype.ext
      exact (hform q).symm.trans he
    exact ⟨hτ₂.contDiffAt.comp (q : Ambient) (hF.contDiffAt (hS.mem_nhds q.2)),he₂ _ _ hb⟩
  · refine compatOn_of_pointwise (Q ∘ τ₁) fun p q he => ?_
    have hb : blockMap sign i p = blockMap sign a ⟨F q,hd q q.2⟩ := by
      apply Subtype.ext
      exact he.trans (hform q)
    have ht : F q = τ₁ p := he₁ _ _ hb
    constructor
    · have hQ' := hQa q q.2
      rw [ht] at hQ'
      exact hQ'.comp (p : Ambient) hτ₁.contDiffAt
    · change (q : Ambient) = Q (τ₁ p)
      rw [← ht]
      exact (hQl q q.2).symm

end PCTS
end Poincare4D.ParentCollarLead
