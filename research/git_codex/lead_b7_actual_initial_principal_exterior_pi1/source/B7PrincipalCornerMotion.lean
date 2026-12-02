import B7AnnularCornerFree
import B7SharedOutsideWhiskers

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology unitInterval Function
open scoped ContinuousMap
namespace Poincare4D.B7InitialPrincipal

open FiniteBranchingPlumbingTower (LevelTree)
open FiniteKinkPorts (Base bandRadius outerRadius outer_band_mem_base)
open GlobalSelfPlumbing (Plane)
open B7PositiveRoot B7PositiveFaceCover
open B7AnnularAccess (cornerFree)
open B7Roof (positiveFace sign rootBlock)
open B7WholeExterior (negativeCorner)
open PlacementContract (negativeFace)
open DifferentialGeometry.Topology

variable {n : ℕ}

def clipRadius (n : ℕ) (u : I) : ℝ := outerRadius n - u.val / 2

private theorem band_le_clipRadius (u : I) : bandRadius n ≤ clipRadius n u := by
  unfold clipRadius bandRadius
  linarith [u.property.2]

private theorem clipRadius_pos (u : I) : 0 < clipRadius n u := by
  have h : 0 < bandRadius n := by unfold bandRadius outerRadius; linarith [Nat.cast_nonneg (α := ℝ) n]
  exact h.trans_le (band_le_clipRadius u)

private theorem clipRadius_le (u : I) : clipRadius n u ≤ outerRadius n := by
  unfold clipRadius
  linarith [u.property.1]

def clipFactor (u : I) (p : Base n) : ℝ :=
  clipRadius n u / max (clipRadius n u) ‖p.val‖

private theorem clipFactor_one (u : I) (p : Base n) (h : ‖p.val‖ ≤ clipRadius n u) :
    clipFactor u p = 1 := by
  rw [clipFactor,max_eq_left h,div_self (clipRadius_pos u).ne']

theorem clip_scaled_norm (u : I) (p : Base n) :
    ‖clipFactor u p • p.val‖ = min (clipRadius n u) ‖p.val‖ := by
  by_cases h : ‖p.val‖ ≤ clipRadius n u
  · rw [clipFactor_one u p h,one_smul,min_eq_right h]
  · have h' := lt_of_not_ge h
    rw [clipFactor,max_eq_right h'.le,min_eq_left h'.le,norm_smul,
      Real.norm_of_nonneg (div_nonneg (clipRadius_pos u).le (norm_nonneg _)),
      div_mul_cancel₀ _ (lt_trans (clipRadius_pos u) h').ne']

def clipBase (u : I) (p : Base n) : Base n := by
  refine ⟨clipFactor u p • p.val,?_⟩
  by_cases h : ‖p.val‖ ≤ clipRadius n u
  · rw [clipFactor_one u p h,one_smul]
    exact p.property
  · exact outer_band_mem_base (by rw [clip_scaled_norm, min_eq_left (le_of_not_ge h)]; exact clipRadius_le u)
      (by rw [clip_scaled_norm, min_eq_left (le_of_not_ge h)]; exact band_le_clipRadius u)

def clipOutside (u : I) (p : OutsideRim n) : OutsideRim n := (clipBase u p.1,p.2)

private theorem clipOutside_fixed (u : I) (p : OutsideRim n) (h : ‖p.1.val‖ ≤ clipRadius n u) :
    clipOutside u p = p := by
  unfold clipOutside
  apply Prod.ext
  · apply Subtype.ext
    change clipFactor u p.1 • p.1.val = p.1.val
    rw [clipFactor_one u p.1 h,one_smul]
  · rfl

theorem clipOutside_attachment (u : I) (v : BoundaryTrace n) :
    clipOutside u (attachOutside v) = attachOutside v := by
  apply clipOutside_fixed
  apply le_trans _ (band_le_clipRadius u)
  have h := FiniteKinkPorts.port_base_norm_le v.1 v.2.1
  change ‖FiniteKinkPorts.center v.1 + (v.2.1 : Plane)‖ ≤ bandRadius n
  unfold bandRadius outerRadius
  linarith

private theorem continuous_clipOutside :
    Continuous (fun z : OutsideRim n × I => clipOutside z.2 z.1) := by
  have cr : Continuous (fun z : OutsideRim n × I => clipRadius n z.2) := by
    unfold clipRadius
    exact continuous_const.sub ((continuous_subtype_val.comp continuous_snd).div_const 2)
  have cp : Continuous (fun z : OutsideRim n × I => z.1.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have cf : Continuous (fun z : OutsideRim n × I => clipFactor z.2 z.1.1) :=
    cr.div (cr.max cp.norm) (fun z => ((clipRadius_pos z.2).trans_le (le_max_left _ _)).ne')
  exact (cf.smul cp).subtype_mk _ |>.prodMk (continuous_snd.comp continuous_fst)

variable (s : Fin n → Bool)

private def cornerPushSum (u : I) : Representatives n → X s :=
  Sum.elim (cell s) (fun p => outside s (clipOutside u p))

def cornerPush (u : I) : X s → X s := Quot.lift (cornerPushSum s u) (by
  rintro _ _ ⟨v,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · change cell s (attachCell s v) = outside s (clipOutside u (attachOutside v))
    rw [clipOutside_attachment]
    exact adjunction_coherence _ _ v
  · change outside s (clipOutside u (attachOutside v)) = cell s (attachCell s v)
    rw [clipOutside_attachment]
    exact (adjunction_coherence _ _ v).symm)

theorem cornerPush_cell (u : I) (c : BoundaryCells n) : cornerPush s u (cell s c) = cell s c := rfl

theorem cornerPush_outside (u : I) (p : OutsideRim n) :
    cornerPush s u (outside s p) = outside s (clipOutside u p) := rfl

theorem continuous_cornerPush : Continuous (fun z : I × X s => cornerPush s z.1 z.2) := by
  have hc : Continuous (fun p : BoundaryCells n × I => cell s p.1) :=
    (continuous_adjunctionCell _ _).comp continuous_fst
  have ho : Continuous (fun p : OutsideRim n × I => outside s (clipOutside p.2 p.1)) :=
    (continuous_adjunctionLower _ _).comp continuous_clipOutside
  have h : Continuous (fun p : (BoundaryCells n × I) ⊕ (OutsideRim n × I) =>
      Sum.elim (fun q : BoundaryCells n × I => cell s q.1)
        (fun q : OutsideRim n × I => outside s (clipOutside q.2 q.1)) p) :=
    continuous_sum_dom.mpr ⟨hc,ho⟩
  have hq : Continuous (fun p : Representatives n × I => cornerPush s p.2 (quotient s p.1)) := by
    let e : Representatives n × I ≃ₜ (BoundaryCells n × I) ⊕ (OutsideRim n × I) := Homeomorph.sumProdDistrib
    convert h.comp e.continuous using 1
    ext ⟨p,u⟩
    cases p <;> rfl
  have hu : Continuous (fun p : X s × I => cornerPush s p.2 p.1) :=
    (isQuotientMap_adjunctionMk (attachCell s) attachOutside).continuous_lift_prod_left
      (g := fun p : X s × I => cornerPush s p.2 p.1) hq
  exact hu.comp continuous_swap

theorem cornerPush_zero (x : X s) : cornerPush s 0 x = x := by
  refine Quot.induction_on x ?_
  intro c
  cases c with
  | inl c => rfl
  | inr p =>
    change cornerPush s 0 (outside s p) = outside s p
    rw [cornerPush_outside,clipOutside_fixed]
    simpa [clipRadius] using mem_closedBall_zero_iff.mp p.1.property.1

end Poincare4D.B7InitialPrincipal
