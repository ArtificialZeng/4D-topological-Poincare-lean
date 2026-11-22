import H1I3OriginalFullUpperSideEmbedding
import DifferentialGeometry.Topology.Manifold.AddCircle.ParameterDerivative
import DifferentialGeometry.Topology.Manifold.Quotient

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3AttachingCircle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic I3UpperSide
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def lowerPhase (t : I) : ℝ := (t:ℝ)/2
def upperPhase (t : I) : ℝ := 1-(t:ℝ)/2

def lowerMark (t : I) : Circle1 := circleParam (lowerPhase t)
def upperMark (t : I) : Circle1 := circleParam (upperPhase t)

section Pair
variable {M : Type*} [TopologicalSpace M] {p q : M} (l u : Path p q)

def pastedLoop : Path p p := l.trans u.symm
def angularRead : ℝ → M := periodicPath (pastedLoop l u)
def circleRead : Circle1 → M := AddCircle.liftIco 1 0 (pastedLoop l u).extend

theorem circleRead_phase (θ : ℝ) : circleRead l u (circleParam θ) = angularRead l u θ := rfl

theorem angularRead_periodic : Periodic (angularRead l u) 1 := periodicPath_periodic _

theorem circleRead_continuous : Continuous (circleRead l u) := by
  apply AddCircle.liftIco_zero_continuous _ (pastedLoop l u).continuous_extend.continuousOn
  simp

theorem angularRead_unit (t : I) : angularRead l u t = pastedLoop l u t := by
  by_cases ht : (t:ℝ) < 1
  · exact periodicPath_agrees _ t ht
  have h : t = 1 := Subtype.ext (le_antisymm t.property.2 (le_of_not_gt ht))
  subst t
  change angularRead l u (1:ℝ) = pastedLoop l u 1
  have e := angularRead_periodic l u 0
  rw [zero_add] at e
  rw [e]
  exact (periodicPath_agrees (pastedLoop l u) (0:I) (by norm_num)).trans
    ((pastedLoop l u).source.trans (pastedLoop l u).target.symm)

theorem angularRead_lower (t : I) : angularRead l u (lowerPhase t) = l t := by
  let v : I := ⟨lowerPhase t,⟨by unfold lowerPhase; linarith [t.property.1],
    by unfold lowerPhase; linarith [t.property.2]⟩⟩
  have hv : (v:ℝ) ≤ 1/2 := by change (t:ℝ)/2 ≤ 1/2; linarith [t.property.2]
  change angularRead l u v = l t
  rw [angularRead_unit, pastedLoop,Path.trans_apply,dite_eq_left hv]
  apply congrArg l
  apply Subtype.ext
  change 2*((t:ℝ)/2) = (t:ℝ)
  ring

theorem angularRead_upper (t : I) : angularRead l u (upperPhase t) = u t := by
  by_cases ht : t = 1
  · subst t
    have hp : upperPhase (1:I) = lowerPhase (1:I) := by norm_num [upperPhase,lowerPhase]
    rw [hp,angularRead_lower,l.target,u.target]
  have h₁ : (t:ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun h => ht (Subtype.ext h))
  let v : I := ⟨upperPhase t,⟨by unfold upperPhase; linarith [t.property.2],
    by unfold upperPhase; linarith [t.property.1]⟩⟩
  have hv : ¬ (v:ℝ) ≤ 1/2 := by change ¬ 1-(t:ℝ)/2 ≤ 1/2; linarith
  change angularRead l u v = u t
  rw [angularRead_unit,pastedLoop,Path.trans_apply,dite_eq_right hv,Path.symm_apply,Function.comp_apply]
  apply congrArg u
  apply Subtype.ext
  rw [unitInterval.coe_symm_eq]
  change 1-(2*(1-(t:ℝ)/2)-1) = (t:ℝ)
  ring

theorem circleRead_lower (t : I) : circleRead l u (lowerMark t) = l t := angularRead_lower l u t
theorem circleRead_upper (t : I) : circleRead l u (upperMark t) = u t := angularRead_upper l u t

theorem unit_forward_repr {t : I} (ht : (t:ℝ) ≤ 1/2) :
    ∃ k : I, lowerPhase k = (t:ℝ) := by
  let k : I := ⟨2*(t:ℝ),⟨by linarith [t.property.1],by linarith⟩⟩
  exact ⟨k,by unfold lowerPhase; change 2*(t:ℝ)/2 = (t:ℝ); ring⟩

theorem unit_return_repr {t : I} (ht : 1/2 < (t:ℝ)) :
    ∃ k : I, upperPhase k = (t:ℝ) := by
  let k : I := ⟨2-2*(t:ℝ),⟨by linarith [t.property.2],by linarith⟩⟩
  exact ⟨k,by unfold upperPhase; change 1-(2-2*(t:ℝ))/2 = (t:ℝ); ring⟩

theorem circle_representative (z : Circle1) :
    ∃ t : I, (t:ℝ) < 1 ∧ circleParam t = z := by
  let x := AddCircle.equivIco (1:ℝ) 0 z
  have hx : (x:ℝ) ∈ Ico 0 1 := by simpa using x.property
  exact ⟨⟨x,⟨hx.1,hx.2.le⟩⟩,hx.2,AddCircle.coe_equivIco⟩

theorem circleRead_range : range (circleRead l u) = range l ∪ range u := by
  ext z
  constructor
  · rintro ⟨w,rfl⟩
    obtain ⟨t,_,ht⟩ := circle_representative w
    rw [← ht]
    by_cases h : (t:ℝ) ≤ 1/2
    · obtain ⟨k,hk⟩ := unit_forward_repr h
      rw [← hk]
      exact Or.inl ⟨k,(circleRead_lower l u k).symm⟩
    · obtain ⟨k,hk⟩ := unit_return_repr (lt_of_not_ge h)
      rw [← hk]
      exact Or.inr ⟨k,(circleRead_upper l u k).symm⟩
  · rintro (⟨t,rfl⟩ | ⟨t,rfl⟩)
    · exact ⟨lowerMark t,circleRead_lower l u t⟩
    · exact ⟨upperMark t,circleRead_upper l u t⟩

theorem circleRead_injective (hl : Injective l) (hu : Injective u)
    (hi : range l ∩ range u = {p,q}) : Injective (circleRead l u) := by
  have hcross {t v a b : I} (hv : 1/2 < (v:ℝ)) (hv₁ : (v:ℝ) < 1)
      (hb : upperPhase b = (v:ℝ)) (e : l a = u b) : False := by
    have hx : u b ∈ range l ∩ range u := ⟨⟨a,e⟩,⟨b,rfl⟩⟩
    rw [hi] at hx
    have hb₀ : (b:ℝ) ≠ 0 := by
      intro h
      unfold upperPhase at hb
      linarith
    have hb₁ : (b:ℝ) ≠ 1 := by
      intro h
      unfold upperPhase at hb
      linarith
    rcases mem_insert_iff.mp hx with hx | hx
    · exact hb₀ (congrArg Subtype.val (hu (hx.trans u.source.symm)))
    · have h : u b = q := hx
      exact hb₁ (congrArg Subtype.val (hu (h.trans u.target.symm)))
  intro x y e
  obtain ⟨t,ht,hx⟩ := circle_representative x
  obtain ⟨v,hv,hy⟩ := circle_representative y
  rw [← hx,← hy] at e ⊢
  by_cases h₁ : (t:ℝ) ≤ 1/2 <;> by_cases h₂ : (v:ℝ) ≤ 1/2
  · obtain ⟨a,ha⟩ := unit_forward_repr h₁
    obtain ⟨b,hb⟩ := unit_forward_repr h₂
    rw [← ha,← hb] at e ⊢
    exact congrArg lowerMark (hl ((circleRead_lower l u a).symm.trans (e.trans (circleRead_lower l u b))))
  · obtain ⟨a,ha⟩ := unit_forward_repr h₁
    obtain ⟨b,hb⟩ := unit_return_repr (lt_of_not_ge h₂)
    rw [← ha,← hb] at e
    exact False.elim (hcross (t := t) (lt_of_not_ge h₂) hv hb
      ((circleRead_lower l u a).symm.trans (e.trans (circleRead_upper l u b))))
  · obtain ⟨a,ha⟩ := unit_return_repr (lt_of_not_ge h₁)
    obtain ⟨b,hb⟩ := unit_forward_repr h₂
    rw [← ha,← hb] at e
    exact False.elim (hcross (t := v) (lt_of_not_ge h₁) ht ha
      ((circleRead_lower l u b).symm.trans (e.symm.trans (circleRead_upper l u a))))
  · obtain ⟨a,ha⟩ := unit_return_repr (lt_of_not_ge h₁)
    obtain ⟨b,hb⟩ := unit_return_repr (lt_of_not_ge h₂)
    rw [← ha,← hb] at e ⊢
    exact congrArg upperMark (hu ((circleRead_upper l u a).symm.trans (e.trans (circleRead_upper l u b))))

theorem circleRead_embedding [T2Space M] (hl : Injective l) (hu : Injective u)
    (hi : range l ∩ range u = {p,q}) : IsEmbedding (circleRead l u) := by
  let _ : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
  exact ((circleRead_continuous l u).isClosedEmbedding (circleRead_injective l u hl hu hi)).isEmbedding

end Pair
end Poincare4D.H1.Handle.I3AttachingCircle
