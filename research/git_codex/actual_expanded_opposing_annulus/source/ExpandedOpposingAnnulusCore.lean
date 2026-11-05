import ExpandedOpposingAnnulusTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualExpandedOpposingAnnulus
open Set Function Filter Metric Topology
open scoped Classical

/-- Identity on BOTH complex source coordinates. Expanded-hit exhaustion
supplies the inverse; no desired expanded equivalence is assumed. -/
def literal_cut_expanded_equiv {X : Type} (family : ℂ → ℂ → X) (g : ℂ → X)
    (r R : ℝ) (hrR : r≤R) (v : ℂ)
    (hinside : ∀ z∈closedBall (0:ℂ) 1, ∀ y∈closedBall (0:ℂ) R,
      family v z=g y → ‖y‖<r) :
    {p : ℂ × ℂ // p.1∈closedBall (0:ℂ) 1 ∧
      p.2∈closedBall (0:ℂ) r ∧ family v p.1=g p.2} ≃
    {p : ℂ × ℂ // p.1∈closedBall (0:ℂ) 1 ∧
      p.2∈closedBall (0:ℂ) R ∧ family v p.1=g p.2} where
  toFun p := ⟨p.val,p.property.1,
    closedBall_subset_closedBall hrR p.property.2.1,p.property.2.2⟩
  invFun p := ⟨p.val,p.property.1,
    mem_closedBall_zero_iff.mpr (hinside p.val.1 p.property.1 p.val.2
      p.property.2.1 p.property.2.2).le,p.property.2.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Reuse actual compact mixed-hit exhaustion with the true open right-radius
condition, then restrict and literally lift the SAME old parameter family e. -/
theorem expandedOpposingAnnulusTarget_holds : expandedOpposingAnnulusTarget := by
  intro X _ _ family g r R rho _hr hrR hrho hfamily hg hzero I _ e he
  let O : Set (ℂ × ℂ) := {p | ‖p.2‖<r}
  have hO : IsOpen O := isOpen_lt continuous_snd.norm continuous_const
  obtain ⟨eta,heta,hetarho,hall⟩ :=
    ActualSameGMixedHitContinuation.uniform_mixed_hit_exhaustion
      family g rho hrho hfamily hg (closedBall (0:ℂ) 1) (closedBall (0:ℂ) R)
      (isCompact_closedBall (0:ℂ) 1) (isCompact_closedBall (0:ℂ) R) O hO
      (fun z hz y hy hh => hzero z hz y hy hh)
  have hinside : ∀ v∈ball (0:ℂ) eta, ∀ z∈closedBall (0:ℂ) 1,
      ∀ y∈closedBall (0:ℂ) R, family v z=g y → ‖y‖<r := hall
  refine ⟨eta,heta,hetarho,?_,?_,hinside,?_,?_⟩
  · intro v hv
    simpa only [mem_ball_zero_iff,norm_neg] using hv
  · intro t v hv
    apply mem_ball_zero_iff.mpr
    rw [norm_smul,Real.norm_of_nonneg t.property.1]
    have ht1 := t.property.2
    have hn := norm_nonneg v
    have hnv := mem_ball_zero_iff.mp hv
    nlinarith
  · intro v hv z hz y hy hh
    exact hy.2 (mem_ball_zero_iff.mpr (hinside v hv z hz y hy.1 hh))
  · let oldv : ball (0:ℂ) eta → ball (0:ℂ) rho :=
      fun v => ⟨v.val,ball_subset_ball hetarho.le v.property⟩
    let E : ∀ v : ball (0:ℂ) eta,
        I ≃ {p : ℂ × ℂ // p.1∈closedBall (0:ℂ) 1 ∧
          p.2∈closedBall (0:ℂ) R ∧ family v.val p.1=g p.2} :=
      fun v => (e (oldv v)).trans
        (literal_cut_expanded_equiv family g r R hrR.le v.val (hinside v.val v.property))
    refine ⟨E,?_,?_,?_⟩
    · intro v i
      rfl
    · intro i
      rfl
    · have hrestrict : Continuous oldv := continuous_subtype_val.subtype_mk _
      change Continuous (fun p : ball (0:ℂ) eta × I => (e (oldv p.1) p.2).val)
      exact he.comp ((hrestrict.comp continuous_fst).prodMk continuous_snd)

end Poincare4D.ActualExpandedOpposingAnnulus
#print axioms Poincare4D.ActualExpandedOpposingAnnulus.literal_cut_expanded_equiv
#print axioms Poincare4D.ActualExpandedOpposingAnnulus.expandedOpposingAnnulusTarget_holds
