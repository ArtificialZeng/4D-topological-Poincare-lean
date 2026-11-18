import B7PeripheralWinding
import Poincare4D.FinitePositiveGenerators
import Poincare4D.FiniteTubeGeneratorHomotopy

/-! Independent phase corrections on the original signed block, indexed by the actual kinks. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Topology unitInterval
open scoped ContinuousMap
namespace Poincare4D.B7ChildOutgoing

open DifferentialGeometry.Topology (loopCircle unitInterval_to_loopCircle_surjective)
open FiniteKinkCoreGraph (PinchedInterval AxisInterval intervalSetoid intervalRelation
  centerParameter centerParameter_value)
open FiniteKinkFundamentalGroup (pinchedCircle pinchedCircle_interval parameterPoint quotientMap
  actual_circle_factorization)

variable {n : ℕ}

private def realPhase (k : Fin n) (x : ℝ) : ℝ :=
  max 0 (min 1 ((x-(4*(k : ℝ)-1))/2))

private theorem continuous_realPhase (k : Fin n) : Continuous (realPhase k) :=
  continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const 2))

private theorem phase_coordinate_eq (k j : Fin n) (t : I) :
    (realPhase k (parameterPoint n j t : ℝ) : loopCircle) =
      if k = j then ((t : ℝ) : loopCircle) else 0 := by
  by_cases h : k = j
  · subst j
    rw [ite_eq_left rfl]
    have hr : ((4*(k : ℝ)-1+2*(t : ℝ))-(4*(k : ℝ)-1))/2 = (t : ℝ) := by ring
    change ((max 0 (min 1 (((4*(k : ℝ)-1+2*(t : ℝ))-(4*(k : ℝ)-1))/2)) : ℝ) : loopCircle) = _
    rw [hr,min_eq_right t.property.2,max_eq_right t.property.1]
  · rw [ite_eq_right h]
    change ((max 0 (min 1 (((4*(j : ℝ)-1+2*(t : ℝ))-(4*(k : ℝ)-1))/2)) : ℝ) : loopCircle) = _
    rcases lt_or_gt_of_ne h with hlt | hlt
    · have hk : (k : ℝ) + 1 ≤ (j : ℝ) := by
        exact_mod_cast (show k.val+1 ≤ j.val from hlt)
      rw [min_eq_left (by linarith [t.property.1]),max_eq_right (by norm_num)]
      exact AddCircle.coe_period 1
    · have hk : (j : ℝ) + 1 ≤ (k : ℝ) := by
        exact_mod_cast (show j.val+1 ≤ k.val from hlt)
      have hq : (((4*(j : ℝ)-1+2*(t : ℝ))-(4*(k : ℝ)-1))/2) ≤ 0 :=
        by linarith [t.property.2]
      rw [max_eq_left (le_trans (min_le_right _ _) hq)]
      rfl

private theorem phase_centers (k j : Fin n) (b : Bool) :
    (realPhase k (centerParameter (j,b) : ℝ) : loopCircle) = 0 := by
  cases b
  · rw [← FiniteKinkFundamentalGroup.parameterPoint_one]
    rw [phase_coordinate_eq]
    simp [AddCircle.coe_period]
  · rw [← FiniteKinkFundamentalGroup.parameterPoint_zero]
    rw [phase_coordinate_eq]
    simp

def kinkPhase (k : Fin n) : C(PinchedInterval n,loopCircle) :=
  let F := fun x : AxisInterval n => (realPhase k x.val : loopCircle)
  have h : ∀ x y, intervalRelation n x y → F x = F y := by
    rintro x y (rfl | ⟨j,b,rfl,rfl⟩)
    · rfl
    · exact (phase_centers k j b).trans (phase_centers k j (!b)).symm
  ⟨Quotient.lift F h,
    (realQuotient.continuous.comp ((continuous_realPhase k).comp continuous_subtype_val)).quotient_lift _⟩

def diagonalPhase (k j : Fin n) : C(loopCircle,loopCircle) :=
  if k = j then ContinuousMap.id loopCircle else ContinuousMap.const loopCircle 0

theorem kinkPhase_circle (k j : Fin n) :
    (kinkPhase k).comp (pinchedCircle n j) = diagonalPhase k j := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨t,rfl⟩ := unitInterval_to_loopCircle_surjective z
  change kinkPhase k (pinchedCircle n j (t.val : loopCircle)) = _
  rw [pinchedCircle_interval]
  change (realPhase k (parameterPoint n j t : ℝ) : loopCircle) = diagonalPhase k j (t.val : loopCircle)
  rw [phase_coordinate_eq]
  split <;> simp [diagonalPhase, *]

def signedKinkPhase (s : Fin n → Bool) (k : Fin n) : C(FiniteKinkPlumbing.Space s,loopCircle) :=
  (kinkPhase k).comp (FiniteKinkHomotopyType.homotopyEquivPinchedInterval s).toFun

theorem signedKinkPhase_center (s : Fin n → Bool) (k j : Fin n) :
    ((signedKinkPhase s k).comp (FiniteKinkGeneratorTubes.coreCircle s j)).Homotopic
      (diagonalPhase k j) := by
  let e := FiniteKinkHomotopyType.homotopyEquivPinchedInterval s
  have h₁ := FiniteKinkTubeGenerators.centerCircle_homotopic_canonicalCircle s j
  have h₂ := (ContinuousMap.Homotopic.refl (signedKinkPhase s k)).comp h₁
  refine h₂.trans ?_
  rw [← actual_circle_factorization, ← kinkPhase_circle]
  let c := pinchedCircle n j
  have hh := (ContinuousMap.Homotopic.refl (kinkPhase k)).comp
    (e.right_inv.comp (ContinuousMap.Homotopic.refl c))
  exact hh

end Poincare4D.B7ChildOutgoing
