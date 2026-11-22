import I4CDiskH1
import I4CCompactSideH0

/-! Embedding `H₁(B¹(0,1), B¹(0,1) \ {0}; ℤ) ↪ ℤ × ℤ` (`I4CPunctBall1`). -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap CategoryTheory
open scoped unitInterval Classical

namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1.Handle DifferentialGeometry.Topology

theorem puncturedBall1_h1_embeds_int2 :
    ∃ φ : integralRelativeHomology 1 ({z : ball (0 : Disk 1) 1 | z.val ≠ 0} : Set (ball (0 : Disk 1) 1)) →ₗ[ℤ] ℤ × ℤ,
      Injective φ := by
  let B := ball (0 : Disk 1) 1
  let A : Set B := {z | z.val ≠ 0}
  let : ContractibleSpace B := (convex_ball 0 1).contractibleSpace ⟨0, mem_ball_self zero_lt_one⟩
  have hB1 : Subsingleton (integralSingularHomology 1 B) :=
    integralSingularHomology_subsingleton_of_contractible 1 (by decide) B
  have hδ_inj : Injective (integralRelativeConnecting 0 A) := (injective_iff_map_eq_zero _).mpr fun x hx => by
    obtain ⟨a, ha⟩ := (integralRelative_exact_relative 0 A x).mp hx
    rw [hB1.allEq a 0, map_zero] at ha; exact ha.symm
  have hsign (a : A) : a.val.val 0 ≠ 0 := fun h0 => a.property (PiLp.ext fun i => by rw [Fin.eq_zero i]; exact h0)
  let sgn : A → Bool := fun a => decide (0 < a.val.val 0)
  let posPt : A := ⟨⟨PiLp.single 2 (0 : Fin 1) (1 / 2 : ℝ), by rw [mem_ball_zero_iff, PiLp.norm_single]; norm_num⟩,
    fun h => by have := congrArg (fun v : Disk 1 => v 0) h; simp at this⟩
  let negPt : A := ⟨⟨PiLp.single 2 (0 : Fin 1) (-(1 / 2 : ℝ)), by rw [mem_ball_zero_iff, PiLp.norm_single]; norm_num⟩,
    fun h => by have := congrArg (fun v : Disk 1 => v 0) h; simp at this⟩
  have hjoin_pos (a : A) (ha : 0 < a.val.val 0) : Joined a posPt := by
    let seg (t : unitInterval) : Disk 1 := (1 - (t : ℝ)) • a.val.val + (t : ℝ) • posPt.val.val
    have hsegB (t : unitInterval) : seg t ∈ B :=
      convex_ball (0 : Disk 1) 1 a.val.property posPt.val.property (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))
    have hsegNe (t : unitInterval) : seg t ≠ 0 := fun h0 => by
      have hval : seg t 0 = 0 := by simpa using congrArg (fun v : Disk 1 => v 0) h0
      have hpos : 0 < (1 - (t : ℝ)) * a.val.val 0 + (t : ℝ) * (1 / 2 : ℝ) := by
        rcases eq_or_lt_of_le t.property.1 with ht | ht
        · rw [← ht]; linarith
        · have : 0 ≤ (1 - (t : ℝ)) * a.val.val 0 := mul_nonneg (sub_nonneg.mpr t.property.2) ha.le; linarith
      have : seg t 0 = (1 - (t : ℝ)) * a.val.val 0 + (t : ℝ) * (1 / 2 : ℝ) := by simp [seg, posPt]
      linarith
    exact ⟨⟨⟨fun t => ⟨⟨seg t, hsegB t⟩, hsegNe t⟩,
      ((((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)).subtype_mk hsegB).subtype_mk hsegNe⟩,
      Subtype.ext (Subtype.ext (by simp [seg])), Subtype.ext (Subtype.ext (by simp [seg]))⟩⟩
  have hjoin_neg (a : A) (ha : a.val.val 0 < 0) : Joined a negPt := by
    let seg (t : unitInterval) : Disk 1 := (1 - (t : ℝ)) • a.val.val + (t : ℝ) • negPt.val.val
    have hsegB (t : unitInterval) : seg t ∈ B :=
      convex_ball (0 : Disk 1) 1 a.val.property negPt.val.property (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))
    have hsegNe (t : unitInterval) : seg t ≠ 0 := fun h0 => by
      have hval : seg t 0 = 0 := by simpa using congrArg (fun v : Disk 1 => v 0) h0
      have hneg : (1 - (t : ℝ)) * a.val.val 0 + (t : ℝ) * (-(1 / 2 : ℝ)) < 0 := by
        rcases eq_or_lt_of_le t.property.1 with ht | ht
        · rw [← ht]; linarith
        · have : (1 - (t : ℝ)) * a.val.val 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.property.2) ha.le; linarith
      have : seg t 0 = (1 - (t : ℝ)) * a.val.val 0 + (t : ℝ) * (-(1 / 2 : ℝ)) := by simp [seg, negPt]
      linarith
    exact ⟨⟨⟨fun t => ⟨⟨seg t, hsegB t⟩, hsegNe t⟩,
      ((((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)).subtype_mk hsegB).subtype_mk hsegNe⟩,
      Subtype.ext (Subtype.ext (by simp [seg])), Subtype.ext (Subtype.ext (by simp [seg]))⟩⟩
  have hpos_clopen : IsClopen {a : A | 0 < a.val.val 0} := by
    refine ⟨?_, isOpen_lt continuous_const ((PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp
      (continuous_subtype_val.comp continuous_subtype_val))⟩
    have hEq : {a : A | 0 < a.val.val 0} = {a : A | 0 ≤ a.val.val 0} :=
      ext fun a => ⟨fun (h : 0 < a.val.val 0) => show 0 ≤ a.val.val 0 from le_of_lt h,
        fun (h : 0 ≤ a.val.val 0) => show 0 < a.val.val 0 from lt_of_le_of_ne h (hsign a).symm⟩
    rw [hEq]
    exact isClosed_le continuous_const ((PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp
      (continuous_subtype_val.comp continuous_subtype_val))
  have hsgn_inv : ∀ a b : A, Joined a b → sgn a = sgn b := fun a b ⟨p⟩ => by
    by_cases ha : 0 < a.val.val 0
    · have hb : 0 < (p 1).val.val 0 :=
        (isPreconnected_univ.image p p.continuous.continuousOn).subset_isClopen hpos_clopen
          ⟨p 0, ⟨0, trivial, rfl⟩, by rw [p.source]; exact ha⟩ ⟨1, trivial, rfl⟩
      rw [p.target] at hb; simp [sgn, ha, hb]
    · have hb : ¬ (0 < (p 1).val.val 0) :=
        (isPreconnected_univ.image p p.continuous.continuousOn).subset_isClopen hpos_clopen.compl
          ⟨p 0, ⟨0, trivial, rfl⟩, by rw [p.source]; exact ha⟩ ⟨1, trivial, rfl⟩
      rw [p.target] at hb; simp [sgn, ha, hb]
  let eZ : ZerothHomotopy A ≃ Bool :=
    { toFun := Quotient.lift sgn hsgn_inv
      invFun := fun b => if b then Quotient.mk _ posPt else Quotient.mk _ negPt
      left_inv := fun q => Quotient.inductionOn q fun a => by
        change (if decide (0 < a.val.val 0) then Quotient.mk _ posPt else Quotient.mk _ negPt) = Quotient.mk _ a
        by_cases ha : 0 < a.val.val 0
        · simp only [decide_eq_true ha, ite_true]; exact Quotient.sound (hjoin_pos a ha).symm
        · simp only [decide_eq_false ha, Bool.false_eq_true, ite_false]
          exact Quotient.sound (hjoin_neg a (lt_of_le_of_ne (not_lt.mp ha) (hsign a))).symm
      right_inv := fun b => by cases b <;> simp [sgn, posPt, negPt] }
  let : Fintype (ZerothHomotopy A) := Fintype.ofEquiv Bool eZ.symm
  let e1 := TopCat.singularHomology₀Iso (TopCat.of A) integralSingularCoefficients.{0}
  let e2 := ModuleCat.coprodIsoDirectSum (fun _ : ZerothHomotopy A => integralSingularCoefficients.{0})
  let eH0 : integralSingularHomology 0 A ≃ₗ[ℤ] ℤ × ℤ :=
    (((e1 ≪≫ e2).toLinearEquiv).trans (DirectSum.linearEquivFunOnFintype ℤ (ZerothHomotopy A) (fun _ => ULift.{0} ℤ))).trans
      { toFun := fun f => ((f (eZ.symm true)).down, (f (eZ.symm false)).down)
        invFun := fun p q => ULift.up (if eZ q then p.1 else p.2)
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
        left_inv := fun f => by ext q; cases hq : eZ q <;> simp [← hq]
        right_inv := fun ⟨_, _⟩ => by simp }
  exact ⟨eH0.toLinearMap.comp (integralRelativeConnecting 0 A), eH0.injective.comp hδ_inj⟩

end Poincare4D.H1.Handle.I4C