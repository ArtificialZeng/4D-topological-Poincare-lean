import AllStrataRegularGap

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.TwoCommonCriticalAttachments
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRegularSlabProduct OrderedInteriorSlabs NativeCriticalAttachment
open HCAllStrataCriticalValueContract ControlledAllStrataAttachment NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}
  {F : JointFamily U g f₀ f₁ u v N} {c₁ c₂ η₁ η₂ : ℝ}

/-- Both original cell contributions are retained in the literal recursive
quotient. This is not the interior-only initial-lower trace. -/
def twoCommonTrace (A₁ : JointRoundings F c₁ η₁) (A₂ : JointRoundings F c₂ η₂)
    (J₁ : A₁.cut.adjunction≃ₜSublevelSpace g (c₁+A₁.b/4))
    (R : RegularTransport U g (c₁+A₁.b/4) (c₂-A₂.b/4))
    (Q : Set (CappedCylinder (U:Set P))) (z : twoCommonModel A₁ A₂ J₁ R) : Prop :=
  (∃x : A₁.cut.lowerSet, x.val∈Q ∧ z=firstCopy A₁ A₂ J₁ R (A₁.cut.lowerCopy x)) ∨
  (∃q : A₁.cut.cells, A₁.cut.allCellMap q∈Q ∧ z=firstCopy A₁ A₂ J₁ R (A₁.cut.cellCopy q)) ∨
  (∃q : A₂.cut.cells, A₂.cut.allCellMap q∈Q ∧ z=secondCellCopy A₁ A₂ J₁ R q)

variable [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.isManifold_capped

/-- Two distinct adjacent ORIGINAL all-three-stratum critical values, with
both actual one-value attachment producers and the actual interposed regular
gap transport internally instantiated. The already proved global regular-
product supplier remains an EXPLICIT dependency; this is not claimed as a
producer from bare F alone or as a proper countable handle decomposition. -/
theorem exists_actual_two_common_critical_attachments
    (F : JointFamily U g f₀ f₁ u v N)
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c₁ c₂ : ℝ) (hc₁ : c₁∈allCriticalValues F) (hc₂ : c₂∈allCriticalValues F)
    (hcc : c₁<c₂) (hadj : ∀d∈allCriticalValues F, d≤c₁ ∨ c₂≤d)
    (η : ℝ) (hη : 0<η)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀a : ℝ, IsCompact {x : CappedCylinder (U:Set P) | g x≤a})
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x)
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x)
    (hproducts : HasAllNativeRegularSlabProducts U g f₀ f₁) :
    ∃ρ₁ : ℝ, 0<ρ₁ ∧ ρ₁≤η ∧ ∃A₁ : JointRoundings F c₁ ρ₁,
      ∃J₁ : A₁.cut.adjunction≃ₜSublevelSpace g (c₁+A₁.b/4),
      ∃ρ₂ : ℝ, 0<ρ₂ ∧ ρ₂≤η ∧ ∃A₂ : JointRoundings F c₂ ρ₂,
      ∃J₂ : A₂.cut.adjunction≃ₜSublevelSpace g (c₂+A₂.b/4),
      ∃R : RegularTransport U g (c₁+A₁.b/4) (c₂-A₂.b/4),
        c₁+A₁.b/4<c₂-A₂.b/4 ∧
        Nonempty (twoCommonModel A₁ A₂ J₁ R) ∧
        (∀x : A₁.cut.lowerSet, g x.val≤twoCommonDeepCut A₁ A₂ R →
          (twoCommonUpperHomeomorph A₁ A₂ J₁ R J₂
            (firstCopy A₁ A₂ J₁ R (A₁.cut.lowerCopy x))).val=x.val) ∧
        (∀y : SublevelSpace g (c₂+A₂.b/4), g y.val≤twoCommonDeepCut A₁ A₂ R →
          ∃hx : g y.val≤c₁-A₁.cut.δ,
            (twoCommonUpperHomeomorph A₁ A₂ J₁ R J₂).symm y=
              firstCopy A₁ A₂ J₁ R (A₁.cut.lowerCopy ⟨y.val,hx⟩)) ∧
        (∀z : twoCommonModel A₁ A₂ J₁ R,
          ((twoCommonUpperHomeomorph A₁ A₂ J₁ R J₂ z).val∈range (bottom (U:Set P)) ↔
            twoCommonTrace A₁ A₂ J₁ R (range (bottom (U:Set P))) z) ∧
          ((twoCommonUpperHomeomorph A₁ A₂ J₁ R J₂ z).val∈range (top (U:Set P)) ↔
            twoCommonTrace A₁ A₂ J₁ R (range (top (U:Set P))) z)) := by
  let ε := min η ((c₂-c₁)/8)
  have hε : 0<ε := lt_min hη (by linarith)
  have hεη : ε≤η := min_le_left _ _
  have hεc : ε≤(c₂-c₁)/8 := min_le_right _ _
  obtain ⟨ρ₁,hρ₁,hρ₁ε,A₁,-,-,-,-,-,-,-,-,J₁,-,-,h₁,-,ht₁⟩ :=
    exists_actual_relative_all_cell_attachment F hends c₁ hc₁ ε hε hg hsub hbottom htop
  obtain ⟨ρ₂,hρ₂,hρ₂ε,A₂,-,-,-,-,-,-,-,-,J₂,-,-,h₂,-,ht₂⟩ :=
    exists_actual_relative_all_cell_attachment F hends c₂ hc₂ ε hε hg hsub hbottom htop
  have hgap : c₁+A₁.b/4<c₂-A₂.b/4 := by linarith [A₁.small,A₂.small]
  obtain ⟨R⟩ := exists_all_strata_gap_transport F hg hproducts hc₁ hc₂ hadj
    (show c₁<c₁+A₁.b/4 by linarith [A₁.positive])
    (show c₂-A₂.b/4<c₂ by linarith [A₂.positive]) hgap
  have hn : Nonempty (SublevelSpace g (c₂+A₂.b/4)) := by
    rcases (exact_membership_checkpoint F c₂).mp hc₂ with
      ⟨x,-,-,he⟩|⟨x,-,-,he⟩|⟨x,-,-,he⟩
    · exact ⟨⟨x,by change g x≤c₂+A₂.b/4; linarith [A₂.positive]⟩⟩
    · exact ⟨⟨bottom (U:Set P) x,by change g (bottom (U:Set P) x)≤_; rw [hbottom]; linarith [A₂.positive]⟩⟩
    · exact ⟨⟨top (U:Set P) x,by change g (top (U:Set P) x)≤_; rw [htop]; linarith [A₂.positive]⟩⟩
  refine ⟨ρ₁,hρ₁,hρ₁ε.trans hεη,A₁,J₁,ρ₂,hρ₂,hρ₂ε.trans hεη,A₂,J₂,R,hgap,
    hn.map (twoCommonUpperHomeomorph A₁ A₂ J₁ R J₂).symm,
    twoCommonUpper_deep_first_lower A₁ A₂ J₁ R J₂ h₁ h₂,
    twoCommonUpper_inverse_deep A₁ A₂ J₁ R J₂ h₁ h₂,?_⟩
  intro z
  exact ⟨twoCommonUpper_complete_trace A₁ A₂ J₁ R J₂ _ (fun x => (R.ends x).1)
    (fun x => (ht₁ x).1) (fun x => (ht₂ x).1) z,
    twoCommonUpper_complete_trace A₁ A₂ J₁ R J₂ _ (fun x => (R.ends x).2)
    (fun x => (ht₁ x).2) (fun x => (ht₂ x).2) z⟩
end Poincare4D.TwoCommonCriticalAttachments
