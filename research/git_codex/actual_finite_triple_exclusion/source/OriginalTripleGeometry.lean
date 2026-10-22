import FiniteTripleExclusionTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFiniteTripleExclusion
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualLocalTripleExclusion

def TripleFreeOn {X : Type} (d : ℂ → X) (K : Set Triple) : Prop :=
  ∀ q ∈ K, ¬ (d q.1 = d q.2.1 ∧ d q.1 = d q.2.2)

/-- Ordered triples are obtained from two actual ordered pairs sharing a source. -/
theorem finite_selfTriples_of_finite_selfPairs {X : Type} (d : ℂ → X) (S : Set ℂ)
    (h : (selfPairs d S).Finite) : (selfTriples d S).Finite := by
  apply ((h.prod h).image (fun p : (ℂ × ℂ) × (ℂ × ℂ) => (p.1.1,p.1.2,p.2.2))).subset
  intro q hq
  rcases hq with ⟨hx,hy,hz,hxy,hxz,hyz,hexy,hexz⟩
  exact ⟨((q.1,q.2.1),(q.1,q.2.2)),⟨⟨hx,hy,hxy,hexy⟩,⟨hx,hz,hxz,hexz⟩⟩,rfl⟩

/-- Only coordinate permutations are used; they are genuine homeomorphisms
of the original ordered source triple, not a new source model. -/
inductive TripleOrder where
  | same | swapLast | cycle
  deriving DecidableEq

def TripleOrder.homeomorph : TripleOrder → Triple ≃ₜ Triple
  | .same => Homeomorph.refl _
  | .swapLast =>
    { toFun := fun q => (q.1,q.2.2,q.2.1)
      invFun := fun q => (q.1,q.2.2,q.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  | .cycle =>
    { toFun := fun q => (q.2.1,q.2.2,q.1)
      invFun := fun q => (q.2.2,q.1,q.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

theorem same_image_order_iff {X : Type} (d : ℂ → X) (o : TripleOrder) (q : Triple) :
    (d (o.homeomorph q).1 = d (o.homeomorph q).2.1 ∧
      d (o.homeomorph q).1 = d (o.homeomorph q).2.2) ↔
    (d q.1 = d q.2.1 ∧ d q.1 = d q.2.2) := by
  cases o with
  | same => rfl
  | swapLast => exact and_comm
  | cycle =>
    change (d q.2.1 = d q.2.2 ∧ d q.2.1 = d q.1) ↔ _
    constructor
    · rintro ⟨hbc,hba⟩
      exact ⟨hba.symm,hba.symm.trans hbc⟩
    · rintro ⟨hab,hac⟩
      exact ⟨hab.symm.trans hac,hab.symm⟩

theorem selfTriples_order_iff {X : Type} (d : ℂ → X) (S : Set ℂ)
    (o : TripleOrder) (q : Triple) :
    o.homeomorph q ∈ selfTriples d S ↔ q ∈ selfTriples d S := by
  have him := same_image_order_iff d o q
  cases o <;> simp only [selfTriples,mem_ofPred_eq,TripleOrder.homeomorph,
    Homeomorph.refl_apply] at *
  · rfl
  · aesop
  · aesop

/-- Protected injectivity ensures that at least two of the three actual
distinct preimages are movable, even when the third point is protected. -/
theorem exists_two_movable_order {X : Type} (d : ℂ → X) (S U : Set ℂ)
    (hprotected : InjOn d (S \ U)) (q : Triple) (hq : q ∈ selfTriples d S) :
    ∃ o : TripleOrder, (o.homeomorph q).1 ∈ U ∧ (o.homeomorph q).2.1 ∈ U := by
  rcases hq with ⟨hx,hy,hz,hxy,hxz,hyz,hexy,hexz⟩
  by_cases hxU : q.1 ∈ U
  · by_cases hyU : q.2.1 ∈ U
    · exact ⟨.same,hxU,hyU⟩
    · have hzU : q.2.2 ∈ U := by
        by_contra hzU
        exact hyz (hprotected ⟨hy,hyU⟩ ⟨hz,hzU⟩ (hexy.symm.trans hexz))
      exact ⟨.swapLast,hxU,hzU⟩
  · have hyU : q.2.1 ∈ U := by
      by_contra hyU
      exact hxy (hprotected ⟨hx,hxU⟩ ⟨hy,hyU⟩ hexy)
    have hzU : q.2.2 ∈ U := by
      by_contra hzU
      exact hxz (hprotected ⟨hx,hxU⟩ ⟨hz,hzU⟩ hexz)
    exact ⟨.cycle,hyU,hzU⟩

theorem tripleFreeOn_order_image_iff {X : Type} (d : ℂ → X)
    (o : TripleOrder) (K : Set Triple) :
    TripleFreeOn d (o.homeomorph '' K) ↔ TripleFreeOn d K := by
  constructor
  · intro h q hq heq
    exact h (o.homeomorph q) ⟨q,hq,rfl⟩ ((same_image_order_iff d o q).mpr heq)
  · intro h q hq heq
    obtain ⟨r,hr,rfl⟩ := hq
    exact h r hr ((same_image_order_iff d o r).mp heq)

end Poincare4D.ActualFiniteTripleExclusion
