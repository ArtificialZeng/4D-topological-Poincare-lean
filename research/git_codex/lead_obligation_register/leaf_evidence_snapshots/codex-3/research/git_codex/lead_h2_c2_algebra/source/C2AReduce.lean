import C2AIndependent

namespace Poincare4D.H2.C2Algebra
open Matrix

/-- Integral column reduction, using only the three specified elementary operations. -/
theorem columnReductionTarget_holds : columnReductionTarget := by
  classical
  intro n m
  induction m with
  | zero =>
    intro A
    exact ⟨[], 0, le_refl _, by simp, linearIndependent_empty_type⟩
  | succ m ih =>
    intro A
    by_cases hzero : ∀ i j, A i j = 0
    · haveI : IsEmpty {j : Fin (m + 1) // m + 1 ≤ j.val} :=
        ⟨fun j => by have := j.val.isLt; have := j.property; omega⟩
      refine ⟨[], m + 1, le_refl _, ?_, linearIndependent_empty_type⟩
      intro i j _
      simpa using hzero i j
    · push Not at hzero
      obtain ⟨i, j, hij⟩ := hzero
      obtain ⟨K, hK⟩ := row_concentrate (A i) (Fin.last m)
      let B := A * colOpsMatrix K
      have hBi : ∀ k : Fin m, B i k.castSucc = 0 := by
        intro k
        change rowAct (A i) K k.castSucc = 0
        exact hK _ (Fin.castSucc_lt_last k).ne
      have hBp : B i (Fin.last m) ≠ 0 := by
        intro hp
        have hrow : rowAct (A i) K = 0 := by
          funext k
          exact Fin.lastCases hp hBi k
        have ha := (rowAct_eq_zero_iff (A i) K).mp hrow
        exact hij (congrFun ha j)
      obtain ⟨L, r, hr, hz, hI⟩ := ih (dropLast B)
      let C := B * colOpsMatrix (L.map ColOp.lift)
      have hC : A * colOpsMatrix (K ++ L.map ColOp.lift) = C := by
        dsimp [C, B]
        rw [colOpsMatrix_append, Matrix.mul_assoc]
      have hdrop : ∀ a b, C a b.castSucc = (dropLast B * colOpsMatrix L) a b := by
        intro a b
        exact congrFun (congrFun (dropLast_mul_lift B L) a) b
      have hlast : ∀ a, C a (Fin.last m) = B a (Fin.last m) := mul_lift_last B L
      have hCi : ∀ k : Fin m, C i k.castSucc = 0 := by
        intro k
        rw [hdrop, Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro b _
        change B i b.castSucc * _ = 0
        rw [hBi b, zero_mul]
      refine ⟨K ++ L.map ColOp.lift, r, by omega, ?_, ?_⟩
      · rw [hC]
        intro a b
        refine Fin.lastCases ?_ (fun k hk => ?_) b
        · intro hb
          simp only [Fin.val_last] at hb
          omega
        · rw [hdrop]
          exact hz a k hk
      · rw [hC, suffix_independent_iff]
        intro w hw hzw
        have hpw : w (Fin.last m) = 0 := by
          have he := congrFun hzw i
          change (∑ b, C i b * w b) = 0 at he
          rw [Fin.sum_univ_castSucc] at he
          have hs : (∑ b : Fin m, C i b.castSucc * w b.castSucc) = 0 := by
            apply Finset.sum_eq_zero
            intro b _; rw [hCi b, zero_mul]
          rw [hs, zero_add, hlast] at he
          exact (mul_eq_zero.mp he).resolve_left hBp
        have hsmall : (dropLast B * colOpsMatrix L).mulVec (fun b => w b.castSucc) = 0 := by
          ext a
          have he := congrFun hzw a
          change (∑ b, C a b * w b) = 0 at he
          rw [Fin.sum_univ_castSucc, hpw, mul_zero, add_zero] at he
          change (∑ b : Fin m, (dropLast B * colOpsMatrix L) a b * w b.castSucc) = 0
          simpa only [hdrop] using he
        have hws : (fun b : Fin m => w b.castSucc) = 0 :=
          (suffix_independent_iff _ r).mp hI _ (fun b hb => hw b.castSucc hb) hsmall
        funext b
        exact Fin.lastCases hpw (fun k => congrFun hws k) b

end Poincare4D.H2.C2Algebra
