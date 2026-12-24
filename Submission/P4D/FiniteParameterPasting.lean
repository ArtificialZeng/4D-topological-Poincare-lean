import Submission.P4D.Port436
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.OrderClosed

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The finite interval-pasting operation in Lashof, Aarhus 1970, pp.320–321.
The local families are actual homeomorphisms, produced by the recentered local
section. Their reference embeddings may differ. This module constructs the
pasted total homeomorphism; it does not assume a global extension of the input. -/

noncomputable section
set_option autoImplicit false
open Set Topology Function
open scoped unitInterval

namespace LashofLocalToParametric

variable {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X]

/-- With ordinary right-to-left function composition, this is
`R(t) ∘ R(s)⁻¹ ∘ L(s)`, not the reverse order. -/
def correctedRight (L R : P × unitInterval → X ≃ₜ X)
    (s : unitInterval) (p : P × unitInterval) : X ≃ₜ X :=
  ((L (p.1,s)).trans (R (p.1,s)).symm).trans (R p)

/-- The two pieces have the same entire ambient map at the seam. -/
def paste (L R : P × unitInterval → X ≃ₜ X)
    (s : unitInterval) (p : P × unitInterval) : X ≃ₜ X :=
  if p.2 ≤ s then L p else correctedRight L R s p

omit [TopologicalSpace P] in
@[simp] theorem correctedRight_seam (L R : P × unitInterval → X ≃ₜ X)
    (s : unitInterval) (p : P) (x : X) :
    correctedRight L R s (p,s) x = L (p,s) x := by
  simp [correctedRight]

/-- Joint forward continuity follows from the actual seam equality. -/
theorem continuous_paste (L R : P × unitInterval → X ≃ₜ X)
    (s : unitInterval)
    (hL : Continuous (fun z : (P × unitInterval) × X => L z.1 z.2))
    (hR : Continuous (fun z : (P × unitInterval) × X => R z.1 z.2))
    (hRi : Continuous (fun z : (P × unitInterval) × X => (R z.1).symm z.2)) :
    Continuous (fun z : (P × unitInterval) × X => paste L R s z.1 z.2) := by
  have hLs : Continuous (fun z : (P × unitInterval) × X => L (z.1.1,s) z.2) :=
    hL.comp ((continuous_fst.fst.prodMk continuous_const).prodMk continuous_snd)
  have hRs : Continuous (fun z : (P × unitInterval) × X =>
      (R (z.1.1,s)).symm (L (z.1.1,s) z.2)) :=
    hRi.comp ((continuous_fst.fst.prodMk continuous_const).prodMk hLs)
  have hc : Continuous (fun z : (P × unitInterval) × X =>
      correctedRight L R s z.1 z.2) :=
    hR.comp (continuous_fst.prodMk hRs)
  have hp := hL.if_le hc continuous_fst.snd continuous_const (by
    rintro ⟨⟨p,t⟩,x⟩ ht
    dsimp at ht ⊢
    subst t
    exact (correctedRight_seam L R s p x).symm)
  convert hp using 1
  funext z
  simp only [paste]
  split_ifs <;> rfl

/-- The same actual pasting has a jointly continuous inverse. -/
theorem continuous_paste_symm (L R : P × unitInterval → X ≃ₜ X)
    (s : unitInterval)
    (hLi : Continuous (fun z : (P × unitInterval) × X => (L z.1).symm z.2))
    (hR : Continuous (fun z : (P × unitInterval) × X => R z.1 z.2))
    (hRi : Continuous (fun z : (P × unitInterval) × X => (R z.1).symm z.2)) :
    Continuous (fun z : (P × unitInterval) × X => (paste L R s z.1).symm z.2) := by
  have hRs : Continuous (fun z : (P × unitInterval) × X =>
      R (z.1.1,s) ((R z.1).symm z.2)) :=
    hR.comp ((continuous_fst.fst.prodMk continuous_const).prodMk hRi)
  have hc : Continuous (fun z : (P × unitInterval) × X =>
      (correctedRight L R s z.1).symm z.2) :=
    hLi.comp ((continuous_fst.fst.prodMk continuous_const).prodMk hRs)
  have hp : Continuous (fun z : (P × unitInterval) × X =>
      if z.1.2 ≤ s then (L z.1).symm z.2 else
        (correctedRight L R s z.1).symm z.2) :=
    hLi.if_le hc continuous_fst.snd continuous_const (by
    rintro ⟨⟨p,t⟩,x⟩ ht
    dsimp at ht ⊢
    subst t
    change (L (p,s)).symm x = (L (p,s)).symm
      (R (p,s) ((R (p,s)).symm x))
    rw [Homeomorph.apply_symm_apply])
  convert hp using 1
  funext z
  simp only [paste]
  split_ifs <;> rfl

/-- An actual total homeomorphism; neither an inverse nor its continuity is an
additional output certificate. -/
def pasteTotal (L R : P × unitInterval → X ≃ₜ X) (s : unitInterval)
    (hL : Continuous (fun z : (P × unitInterval) × X => L z.1 z.2))
    (hLi : Continuous (fun z : (P × unitInterval) × X => (L z.1).symm z.2))
    (hR : Continuous (fun z : (P × unitInterval) × X => R z.1 z.2))
    (hRi : Continuous (fun z : (P × unitInterval) × X => (R z.1).symm z.2)) :
    ((P × unitInterval) × X) ≃ₜ ((P × unitInterval) × X) where
  toFun z := (z.1,paste L R s z.1 z.2)
  invFun z := (z.1,(paste L R s z.1).symm z.2)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := continuous_fst.prodMk (continuous_paste L R s hL hR hRi)
  continuous_invFun := continuous_fst.prodMk (continuous_paste_symm L R s hLi hR hRi)

omit [TopologicalSpace P] in
/-- Different local reference embeddings are allowed. The seam correction
recovers exactly the right reference point, so the original family is retained
on the entire prescribed source, not only at one spatial point. -/
theorem paste_agrees (L R : P × unitInterval → X ≃ₜ X) (s : unitInterval)
    (j₀ j₁ : P × Y → X) (f : (P × unitInterval) × Y → X)
    (hL : ∀ p t, t ≤ s → ∀ y, L (p,t) (j₀ (p,y)) = f ((p,t),y))
    (hR : ∀ p t, s ≤ t → ∀ y, R (p,t) (j₁ (p,y)) = f ((p,t),y)) :
    ∀ p t y, paste L R s (p,t) (j₀ (p,y)) = f ((p,t),y) := by
  intro p t y
  by_cases ht : t ≤ s
  · simpa only [paste, ite_eq_left ht] using hL p t ht y
  · have hs : L (p,s) (j₀ (p,y)) = R (p,s) (j₁ (p,y)) :=
      (hL p s le_rfl y).trans (hR p s le_rfl y).symm
    simp only [paste, ite_eq_right ht, correctedRight, Homeomorph.trans_apply]
    rw [hs, Homeomorph.symm_apply_apply]
    exact hR p t (le_of_not_ge ht) y

omit [TopologicalSpace P] in
/-- A common support is produced by finite union, with no image-of-support
term required because all three factors fix the complement pointwise. -/
theorem paste_fixed (L R : P × unitInterval → X ≃ₜ X) (s : unitInterval)
    (K₀ K₁ : Set X)
    (hL : ∀ p x, x ∉ K₀ → L p x = x)
    (hR : ∀ p x, x ∉ K₁ → R p x = x) :
    ∀ p x, x ∉ K₀ ∪ K₁ → paste L R s p x = x := by
  intro p x hx
  have hx₀ : x ∉ K₀ := fun h => hx (Or.inl h)
  have hx₁ : x ∉ K₁ := fun h => hx (Or.inr h)
  have hi : (R (p.1,s)).symm x = x := by
    apply (R (p.1,s)).injective
    simp [hR _ x hx₁]
  simp only [paste]
  split_ifs
  · exact hL p x hx₀
  · simp [correctedRight, hL _ x hx₀, hi, hR p x hx₁]

omit [TopologicalSpace P] in
/-- Initial normalization is only needed at the original parameter vertex. -/
theorem paste_initial (L R : P × unitInterval → X ≃ₜ X) (s : unitInterval)
    (p₀ : P) : paste L R s (p₀,0) = L (p₀,0) := by
  simp [paste]

omit [TopologicalSpace P] in
/-- If the normalized local slice families fix the parameter origin for all
times, the finite-pasting step retains this stronger normalization. -/
theorem paste_parameter_identity (L R : P × unitInterval → X ≃ₜ X)
    (s : unitInterval) (p₀ : P)
    (hL : ∀ t, L (p₀,t) = Homeomorph.refl X)
    (hR : ∀ t, R (p₀,t) = Homeomorph.refl X) (t : unitInterval) :
    paste L R s (p₀,t) = Homeomorph.refl X := by
  unfold paste
  split_ifs
  · exact hL t
  · ext x
    simp [correctedRight,hL,hR]

/-- Only finitely many of the displayed local families are used. -/
def finitePaste (A : ℕ → P × unitInterval → X ≃ₜ X)
    (cut : ℕ → unitInterval) : ℕ → P × unitInterval → X ≃ₜ X :=
  Nat.rec (A 0) (fun n previous => paste previous (A (n+1)) (cut n))

/-- The finite concatenation has joint forward AND inverse continuity. -/
theorem continuous_finitePaste (A : ℕ → P × unitInterval → X ≃ₜ X)
    (cut : ℕ → unitInterval) (n : ℕ)
    (hA : ∀ i, i ≤ n → Continuous (fun z : (P × unitInterval) × X => A i z.1 z.2))
    (hAi : ∀ i, i ≤ n → Continuous
      (fun z : (P × unitInterval) × X => (A i z.1).symm z.2)) :
    Continuous (fun z : (P × unitInterval) × X => finitePaste A cut n z.1 z.2) ∧
      Continuous (fun z : (P × unitInterval) × X => (finitePaste A cut n z.1).symm z.2) := by
  induction n with
  | zero => exact ⟨hA 0 le_rfl,hAi 0 le_rfl⟩
  | succ n ih =>
    obtain ⟨hF,hFi⟩ := ih (fun i hi => hA i (hi.trans (Nat.le_succ n)))
      (fun i hi => hAi i (hi.trans (Nat.le_succ n)))
    exact ⟨continuous_paste _ _ _ hF (hA _ le_rfl) (hAi _ le_rfl),
      continuous_paste_symm _ _ _ hFi (hA _ le_rfl) (hAi _ le_rfl)⟩

/-- The resulting actual total homeomorphism on the whole parameter cylinder. -/
def finiteTotal (A : ℕ → P × unitInterval → X ≃ₜ X)
    (cut : ℕ → unitInterval) (n : ℕ)
    (hA : ∀ i, i ≤ n → Continuous (fun z : (P × unitInterval) × X => A i z.1 z.2))
    (hAi : ∀ i, i ≤ n → Continuous
      (fun z : (P × unitInterval) × X => (A i z.1).symm z.2)) :
    ((P × unitInterval) × X) ≃ₜ ((P × unitInterval) × X) where
  toFun z := (z.1,finitePaste A cut n z.1 z.2)
  invFun z := (z.1,(finitePaste A cut n z.1).symm z.2)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := continuous_fst.prodMk (continuous_finitePaste A cut n hA hAi).1
  continuous_invFun := continuous_fst.prodMk (continuous_finitePaste A cut n hA hAi).2

omit [TopologicalSpace P] in
/-- The local reference embeddings may vary with BOTH the piece and the other
parameters. Every stage agrees with the SAME original family on its entire
initial interval, without successively shrinking the prescribed source. -/
theorem finitePaste_agrees (A : ℕ → P × unitInterval → X ≃ₜ X)
    (cut : ℕ → unitInterval) (hcut : Monotone cut) (n : ℕ)
    (j : ℕ → P × Y → X) (f : (P × unitInterval) × Y → X)
    (hstart : ∀ p t, t ≤ cut 0 → ∀ y, A 0 (p,t) (j 0 (p,y)) = f ((p,t),y))
    (hstep : ∀ i, i < n → ∀ p t, cut i ≤ t → t ≤ cut (i+1) →
      ∀ y, A (i+1) (p,t) (j (i+1) (p,y)) = f ((p,t),y)) :
    ∀ p t, t ≤ cut n → ∀ y, finitePaste A cut n (p,t) (j 0 (p,y)) = f ((p,t),y) := by
  induction n with
  | zero => exact hstart
  | succ n ih =>
    have ih' := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    intro p t ht y
    change paste (finitePaste A cut n) (A (n+1)) (cut n) (p,t)
      (j 0 (p,y)) = f ((p,t),y)
    by_cases htn : t ≤ cut n
    · simpa only [paste,ite_eq_left htn] using ih' p t htn y
    · have hs : finitePaste A cut n (p,cut n) (j 0 (p,y)) =
          A (n+1) (p,cut n) (j (n+1) (p,y)) :=
        (ih' p _ le_rfl y).trans
          (hstep n (Nat.lt_succ_self n) p _ le_rfl (hcut (Nat.le_succ n)) y).symm
      simp only [paste,ite_eq_right htn,correctedRight,Homeomorph.trans_apply]
      rw [hs,Homeomorph.symm_apply_apply]
      exact hstep n (Nat.lt_succ_self n) p t (le_of_not_ge htn) ht y

omit [TopologicalSpace P] in
/-- Setting the final cut to one covers the complete original parameter cube
cross interval, not merely the union of arbitrarily shortened time domains. -/
theorem finitePaste_agrees_all (A : ℕ → P × unitInterval → X ≃ₜ X)
    (cut : ℕ → unitInterval) (hcut : Monotone cut) (n : ℕ) (hfinal : cut n = 1)
    (j : ℕ → P × Y → X) (f : (P × unitInterval) × Y → X)
    (hstart : ∀ p t, t ≤ cut 0 → ∀ y, A 0 (p,t) (j 0 (p,y)) = f ((p,t),y))
    (hstep : ∀ i, i < n → ∀ p t, cut i ≤ t → t ≤ cut (i+1) →
      ∀ y, A (i+1) (p,t) (j (i+1) (p,y)) = f ((p,t),y)) :
    ∀ p t y, finitePaste A cut n (p,t) (j 0 (p,y)) = f ((p,t),y) := by
  intro p t y
  apply finitePaste_agrees A cut hcut n j f hstart hstep p t _ y
  rw [hfinal]
  exact t.property.2

/-- The compact support does not accumulate infinitely many sets. -/
def finiteSupport (K : ℕ → Set X) : ℕ → Set X :=
  Nat.rec (K 0) (fun n previous => previous ∪ K (n+1))

theorem isCompact_finiteSupport (K : ℕ → Set X) (n : ℕ)
    (hK : ∀ i, i ≤ n → IsCompact (K i)) : IsCompact (finiteSupport K n) := by
  induction n with
  | zero => exact hK 0 le_rfl
  | succ n ih =>
    exact (ih (fun i hi => hK i (hi.trans (Nat.le_succ n)))).union (hK _ le_rfl)

omit [TopologicalSpace P] in
/-- The entire finite pasted family fixes the complement of that same support. -/
theorem finitePaste_fixed (A : ℕ → P × unitInterval → X ≃ₜ X)
    (cut : ℕ → unitInterval) (K : ℕ → Set X) (n : ℕ)
    (hfix : ∀ i, i ≤ n → ∀ p x, x ∉ K i → A i p x = x) :
    ∀ p x, x ∉ finiteSupport K n → finitePaste A cut n p x = x := by
  induction n with
  | zero => exact hfix 0 le_rfl
  | succ n ih =>
    exact paste_fixed (finitePaste A cut n) (A (n+1)) (cut n)
      (finiteSupport K n) (K (n+1))
      (ih (fun i hi => hfix i (hi.trans (Nat.le_succ n)))) (hfix _ le_rfl)

omit [TopologicalSpace P] in
/-- The original parameter vertex is preserved, without requiring all initial
parameter faces to be the inclusion. -/
theorem finitePaste_initial (A : ℕ → P × unitInterval → X ≃ₜ X)
    (cut : ℕ → unitInterval) (n : ℕ) (p₀ : P) :
    finitePaste A cut n (p₀,0) = A 0 (p₀,0) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (paste_initial _ _ _ p₀).trans ih

omit [TopologicalSpace P] in
/-- The stronger all-times origin normalization is retained when supplied by
base-path normalization and the lower-dimensional slice induction. -/
theorem finitePaste_parameter_identity (A : ℕ → P × unitInterval → X ≃ₜ X)
    (cut : ℕ → unitInterval) (n : ℕ) (p₀ : P)
    (hA : ∀ i, i ≤ n → ∀ t, A i (p₀,t) = Homeomorph.refl X) (t : unitInterval) :
    finitePaste A cut n (p₀,t) = Homeomorph.refl X := by
  induction n generalizing t with
  | zero => exact hA 0 le_rfl t
  | succ n ih =>
    exact paste_parameter_identity (finitePaste A cut n) (A (n+1)) (cut n) p₀
      (fun t => ih (fun i hi => hA i (hi.trans (Nat.le_succ n))) t)
      (hA _ le_rfl) t

/-- A concrete nonconstant ambient family, used only as a nonvacuity test of
this finite-pasting operation (translations do not have compact support). -/
def realTranslation (a : ℝ) : ℝ ≃ₜ ℝ where
  toFun x := x+a
  invFun x := x-a
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := continuous_id.add continuous_const
  continuous_invFun := continuous_id.sub continuous_const

/-- The seam correction is genuinely nontrivial in this explicit example:
translation by 2t must be corrected by minus one half after the seam. -/
theorem pasted_translations_move_zero :
    paste (fun p : PUnit × unitInterval => realTranslation (p.2 : ℝ))
      (fun p : PUnit × unitInterval => realTranslation (2*(p.2 : ℝ)))
      (⟨1/2,by norm_num⟩ : unitInterval) (PUnit.unit,1) 0 = 3/2 := by
  have ht : ¬ (1 : unitInterval) ≤ ⟨1/2,by norm_num⟩ := by
    change ¬ (1 : ℝ) ≤ 1/2
    norm_num
  simp only [paste,ite_eq_right ht,correctedRight,Homeomorph.trans_apply]
  change ((0+(1/2 : ℝ))-2*(1/2))+2*1 = 3/2
  norm_num

end LashofLocalToParametric
