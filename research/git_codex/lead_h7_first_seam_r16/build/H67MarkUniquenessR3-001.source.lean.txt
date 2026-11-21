import H67RootedItineraryR3

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped ContinuousMap
namespace Poincare4D.H67.R3

open Section10Skeleton Section10H6 ProperCobordism H7S

variable {P : Type} [TopologicalSpace P] {U : Opens P}

theorem affineTime_injective_of_lt {a b : unitInterval} (h : a < b) :
    Function.Injective (affineTime a b) := by
  intro t u e
  apply Subtype.ext
  have he := congrArg Subtype.val e
  change (1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ) =
    (1 - (u : ℝ)) * (a : ℝ) + (u : ℝ) * (b : ℝ) at he
  have hEq : ((t : ℝ) - u) * ((b : ℝ) - a) = 0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hEq).resolve_right (ne_of_gt (sub_pos.mpr h)))

/-- The remaining collisions compare distinct charts, or two points in the
same odd chart. The same even chart needs no independent injectivity assumption. -/
def RemainingMarkCollisions (S : ChunkSystem U) (M : LowerMarks S) (stop : Stops S) : Prop :=
  ∀ i j (x : (S.Z i).carrier) (y : (S.Z j).carrier), (i ≠ j ∨ i % 2 ≠ 0) →
    S.mark (baseOf M) (startOf M) stop i x =
      S.mark (baseOf M) (startOf M) stop j y → x.val = y.val

variable {S : ChunkSystem U} {stop : Stops S} {read : BottomReadLeaf S}
  {roots : OddRootSourcesLeaf S} {agree : IncomingAgreementLeaf S stop}

theorem firstChunk_mark_injective (A : AllSeamReads S (rootedPasting S stop read roots agree))
    (physical : EvenLowerPhysicalLeaf S) (positive : EvenStopPositiveLeaf S stop)
    (i : ℕ) (hi : i % 2 = 0) :
    Function.Injective (S.mark (baseOf A.mark) (startOf A.mark) (finalStops S stop) i) := by
  intro x y eq
  let p := S.product i
  let u := (p.e x).1
  let v := (p.e y).1
  have hb := congrArg (fun q : P × unitInterval => q.1) eq
  change baseOf A.mark i u = baseOf A.mark i v at hb
  simp only [baseOf, A.first_eq i hi] at hb
  change u.val.val.1 = v.val.val.1 at hb
  have ht₀ := (mem_physicalBottom_iff u.val).mp (physical i hi u.property)
  have ht₁ := (mem_physicalBottom_iff v.val).mp (physical i hi v.property)
  have huv : u = v := Subtype.ext (Subtype.ext (Prod.ext hb (ht₀.trans ht₁.symm)))
  apply p.e.injective
  refine Prod.ext huv ?_
  have ht := congrArg (fun q : P × unitInterval => q.2) eq
  change affineTime (startOf A.mark i u) (finalStops S stop i u) (p.e x).2 =
    affineTime (startOf A.mark i v) (finalStops S stop i v) (p.e y).2 at ht
  rw [huv, finalStops_even stop i hi] at ht
  have hz : startOf A.mark i v = 0 := by
    simp only [startOf, A.first_eq i hi]
    rfl
  rw [hz] at ht
  exact affineTime_injective_of_lt (positive i hi v) ht

theorem markInjectivity_of_remaining
    (A : AllSeamReads S (rootedPasting S stop read roots agree))
    (physical : EvenLowerPhysicalLeaf S) (positive : EvenStopPositiveLeaf S stop)
    (remaining : RemainingMarkCollisions S A.mark (finalStops S stop)) :
    MarkInjectivityLeaf S A.mark (finalStops S stop) := by
  intro i j x y heq
  by_cases hij : i = j
  · subst j
    by_cases hi : i % 2 = 0
    · exact congrArg Subtype.val (firstChunk_mark_injective A physical positive i hi heq)
    · exact remaining i i x y (Or.inr hi) heq
  · exact remaining i j x y (Or.inl hij) heq

end Poincare4D.H67.R3
