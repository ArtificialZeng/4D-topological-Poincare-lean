import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_A6_EuclideanNeckPrimitives5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Linear algebra of a transverse cap in an adapted guide chart. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop

/-- Schur decomposition of the full cap-framing derivative in the
horizontal/arch split. Transversality gives the invertible block P.
Full regularity then forces the normal-to-arch residual block Q to be
invertible as well, without a metric orthonormality hypothesis. -/
theorem step3_endpointSchur
    (J : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2))
    (hJ : Function.Bijective J)
    (P : Euc 2 →L[ℝ] Euc 2) (hP : Function.Bijective P)
    (hP_eq : ∀ w, (J (w,0)).1 = P w) :
    ∃ (B K Q : Euc 2 →L[ℝ] Euc 2),
      Function.Bijective Q ∧
      ∀ w v : Euc 2, J (w,v) = (P w+B v,K (P w+B v)+Q v) := by
  let eP : Euc 2 ≃L[ℝ] Euc 2 :=
    (LinearEquiv.ofBijective P.toLinearMap hP).toContinuousLinearEquiv
  let B := (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp
    (J.comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2)))
  let A := (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp
    (J.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)))
  let R := (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp
    (J.comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2)))
  let K := A.comp eP.symm.toContinuousLinearMap
  let Q := R-K.comp B
  have hKP (w : Euc 2) : K (P w) = A w := by
    change A (eP.symm (eP w)) = A w
    rw [eP.symm_apply_apply]
  have hsplit (w v : Euc 2) : J (w,v) = (P w+B v,K (P w+B v)+Q v) := by
    have h := J.map_add (w,0) (0,v)
    change J (w+0,0+v) = J (w,0)+J (0,v) at h
    rw [add_zero,zero_add] at h
    rw [h]
    apply Prod.ext
    · change (J (w,0)).1+(J (0,v)).1 = P w+B v
      rw [hP_eq]; rfl
    · change A w + R v = K (P w+B v) + (R v-K (B v))
      rw [map_add,hKP]; abel
  refine ⟨B,K,Q,⟨?_,?_⟩,hsplit⟩
  · intro v v' h
    let w := eP.symm (-B v)
    let w' := eP.symm (-B v')
    have hw : P w+B v=0 := by
      change eP (eP.symm (-B v))+B v=0
      rw [eP.apply_symm_apply,neg_add_cancel]
    have hw' : P w'+B v'=0 := by
      change eP (eP.symm (-B v'))+B v'=0
      rw [eP.apply_symm_apply,neg_add_cancel]
    have hh : J (w,v)=J (w',v') := by
      rw [hsplit,hsplit,hw,hw',h]
    exact congrArg Prod.snd (hJ.1 hh)
  · intro y
    obtain ⟨⟨w,v⟩,he⟩ := hJ.2 (0,y)
    rw [hsplit] at he
    have h := congrArg Prod.fst he
    change P w+B v=0 at h
    have hy := congrArg Prod.snd he
    change K (P w+B v)+Q v=y at hy
    rw [h,map_zero,zero_add] at hy
    exact ⟨v,hy⟩

/-- If the chosen guide-axis direction is the positive second Schur
direction and the first has positive transverse arch component, the
derivative has exactly the triangular block required by the A6 blend. -/
theorem step3_endpointSchur_triangular
    (J : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2))
    (P B K Q : Euc 2 →L[ℝ] Euc 2)
    (hJ : ∀ w v : Euc 2, J (w,v) = (P w+B v,K (P w+B v)+Q v))
    (ha : 0 < Q (WithLp.toLp 2 ![(1:ℝ),0]) 0)
    (hc : 0 < Q (WithLp.toLp 2 ![(0:ℝ),1]) 1)
    (ht : Q (WithLp.toLp 2 ![(0:ℝ),1]) 0=0) :
    ∃ (Bx Bt : Euc 2) (a b c : ℝ), 0<a ∧ 0<c ∧
      ∀ (w v : Euc 2),
        let X := P w + v 0 • Bx + v 1 • Bt
        J (w,v)=(X,K X+WithLp.toLp 2 ![a*(v 0),b*(v 0)+c*(v 1)]) := by
  let e₀ : Euc 2 := WithLp.toLp 2 ![(1:ℝ),0]
  let e₁ : Euc 2 := WithLp.toLp 2 ![(0:ℝ),1]
  refine ⟨B e₀,B e₁,Q e₀ 0,Q e₀ 1,Q e₁ 1,ha,hc,?_⟩
  intro w v
  have hv : v = v 0 • e₀+v 1 • e₁ := by ext i; fin_cases i <;> simp [e₀,e₁]
  have hB : B v=v 0 • B e₀+v 1 • B e₁ := by conv_lhs => rw [hv]; simp only [map_add,map_smul]
  have hQ : Q v=WithLp.toLp 2 ![Q e₀ 0*(v 0),Q e₀ 1*(v 0)+Q e₁ 1*(v 1)] := by
    conv_lhs => rw [hv]
    rw [map_add,map_smul,map_smul]
    ext i; fin_cases i
    · change v 0 * Q e₀ 0+v 1 * Q e₁ 0=_
      rw [show Q e₁ 0=0 from ht]
      change v 0 * Q e₀ 0+v 1*0=Q e₀ 0*v 0
      ring
    · change v 0 * Q e₀ 1+v 1 * Q e₁ 1=Q e₀ 1*v 0+Q e₁ 1*v 1
      ring
  rw [hJ,hB,hQ]
  simp only [add_assoc]

#print axioms step3_endpointSchur
#print axioms step3_endpointSchur_triangular
end Poincare4DModern.Outer
