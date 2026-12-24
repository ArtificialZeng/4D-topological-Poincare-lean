import Submission.P4D.Port436
import Submission.P4D.TimeClamp
import Submission.P4D.FiniteParameterPasting

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology Function
open scoped ContinuousMap

namespace LashofTimeCoverAssembly

variable {P X Y ι : Type*} [TopologicalSpace P] [TopologicalSpace X]
  [TopologicalSpace Y]

/-- Assemble actual local ambient families on an open time cover. The spatial
agreement neighborhoods may vary with the cover member; only finitely many
are intersected. Local families are extended to full time by actual clamping,
and may use different reference embeddings. -/
theorem exists_family_of_open_cover
    (C : Set Y) (N₀ : TopologicalSpace.Opens Y) (hCN₀ : C ⊆ N₀)
    (V : ι → TopologicalSpace.Opens unitInterval)
    (hcover : univ ⊆ ⋃ i, (V i : Set unitInterval))
    (N : ι → TopologicalSpace.Opens Y) (hCN : ∀ i, C ⊆ N i)
    (K₀ : Set X) (hK₀ : IsCompact K₀)
    (K : ι → Set X) (hK : ∀ i, IsCompact (K i))
    (L : P → X ≃ₜ X)
    (hL : Continuous (fun z : P × X => L z.1 z.2))
    (hLi : Continuous (fun z : P × X => (L z.1).symm z.2))
    (hLfix : ∀ p x, x ∉ K₀ → L p x = x)
    (A : ∀ i, P × V i → X ≃ₜ X)
    (hA : ∀ i, Continuous (fun z : (P × V i) × X => A i z.1 z.2))
    (hAi : ∀ i, Continuous (fun z : (P × V i) × X => (A i z.1).symm z.2))
    (hAfix : ∀ i p x, x ∉ K i → A i p x = x)
    (j₀ : P × Y → X) (j : ι → P × Y → X)
    (f : (P × unitInterval) × Y → X)
    (hstart : ∀ p y, y ∈ N₀ → L p (j₀ (p,y)) = f ((p,0),y))
    (hagrees : ∀ i p (t : V i) y, y ∈ N i →
      A i (p,t) (j i (p,y)) = f ((p,t.val),y)) :
    ∃ S : Set X, IsCompact S ∧
      ∃ R : P × unitInterval → X ≃ₜ X,
        Continuous (fun z : (P × unitInterval) × X => R z.1 z.2) ∧
        Continuous (fun z : (P × unitInterval) × X => (R z.1).symm z.2) ∧
        (∀ p x, x ∉ S → R p x = x) ∧
        (∀ p, R (p,0) = L p) ∧
        (∃ M : TopologicalSpace.Opens Y, C ⊆ M ∧ M ≤ N₀ ∧
          ∀ p t y, y ∈ M → R (p,t) (j₀ (p,y)) = f ((p,t),y)) ∧
        (∀ p₀, L p₀ = Homeomorph.refl X →
          (∀ i t, A i (p₀,t) = Homeomorph.refl X) →
          ∀ t, R (p₀,t) = Homeomorph.refl X) := by
  classical
  obtain ⟨cut,hzero,hmono,⟨n,hmax⟩,hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (fun i => (V i).isOpen) hcover
  choose idx hidx using hsub
  let B : ℕ → P × unitInterval → X ≃ₜ X := fun i => Nat.casesOn i
    (fun p => L p.1)
    (fun k => LashofTimeClamp.extend (V (idx k)) (cut k) (cut (k+1))
      (hmono (Nat.le_succ k)) (hidx k) (A (idx k)))
  let J : ℕ → P × Y → X := fun i => Nat.casesOn i j₀ (fun k => j (idx k))
  let Ks : ℕ → Set X := fun i => Nat.casesOn i K₀ (fun k => K (idx k))
  let M : TopologicalSpace.Opens Y :=
    ⟨(N₀ : Set Y) ∩ ⋂ k : Fin n, (N (idx k.val) : Set Y),
      N₀.isOpen.inter (isOpen_iInter_of_finite (fun k : Fin n => (N (idx k.val)).isOpen))⟩
  have hCM : C ⊆ M := by
    intro y hy
    exact ⟨hCN₀ hy, mem_iInter.mpr (fun k => hCN (idx k.val) hy)⟩
  have hMN₀ : M ≤ N₀ := fun _ hy => hy.1
  have hMN (k : ℕ) (hk : k < n) : (M : Set Y) ⊆ N (idx k) := by
    intro y hy
    exact mem_iInter.mp hy.2 ⟨k,hk⟩
  have hB (i : ℕ) : Continuous
      (fun z : (P × unitInterval) × X => B i z.1 z.2) := by
    cases i with
    | zero => exact hL.comp (continuous_fst.fst.prodMk continuous_snd)
    | succ k => exact LashofTimeClamp.continuous_extend _ _ _ _ _ _ (hA (idx k))
  have hBi (i : ℕ) : Continuous
      (fun z : (P × unitInterval) × X => (B i z.1).symm z.2) := by
    cases i with
    | zero => exact hLi.comp (continuous_fst.fst.prodMk continuous_snd)
    | succ k => exact LashofTimeClamp.continuous_extend_symm _ _ _ _ _ _ (hAi (idx k))
  have hKs (i : ℕ) : IsCompact (Ks i) := by
    cases i with
    | zero => exact hK₀
    | succ k => exact hK (idx k)
  have hBfix (i : ℕ) : ∀ p x, x ∉ Ks i → B i p x = x := by
    cases i with
    | zero => exact fun p x hx => hLfix p.1 x hx
    | succ k => exact LashofTimeClamp.extend_fixed _ _ _ _ _ _ _ (hAfix (idx k))
  have hs : ∀ p t, t ≤ cut 0 → ∀ y : M,
      B 0 (p,t) (J 0 (p,y.val)) = f ((p,t),y.val) := by
    intro p t ht y
    have ht0 : t = 0 := le_antisymm (hzero ▸ ht) bot_le
    subst t
    exact hstart p y.val (hMN₀ y.property)
  have hstep : ∀ k, k < n → ∀ p t, cut k ≤ t → t ≤ cut (k+1) → ∀ y : M,
      B (k+1) (p,t) (J (k+1) (p,y.val)) = f ((p,t),y.val) := by
    intro k hk p t ha hb y
    change LashofTimeClamp.extend _ _ _ _ _ _ (p,t) (j (idx k) (p,y.val)) = _
    rw [LashofTimeClamp.extend_eq _ _ _ _ _ _ p t ⟨ha,hb⟩]
    exact hagrees (idx k) p _ y.val (hMN k hk y.property)
  let R := LashofLocalToParametric.finitePaste B cut n
  obtain ⟨hR,hRi⟩ := LashofLocalToParametric.continuous_finitePaste B cut n
    (fun i _ => hB i) (fun i _ => hBi i)
  refine ⟨LashofLocalToParametric.finiteSupport Ks n,
    LashofLocalToParametric.isCompact_finiteSupport Ks n (fun i _ => hKs i),
    R,hR,hRi,LashofLocalToParametric.finitePaste_fixed B cut Ks n (fun i _ => hBfix i),
    ?_,⟨M,hCM,hMN₀,?_⟩,?_⟩
  · intro p
    exact LashofLocalToParametric.finitePaste_initial B cut n p
  · intro p t y hy
    exact LashofLocalToParametric.finitePaste_agrees_all B cut hmono n (hmax n le_rfl)
      (fun i (z : P × M) => J i (z.1,z.2.val))
      (fun z : (P × unitInterval) × M => f (z.1,z.2.val)) hs hstep p t ⟨y,hy⟩
  · intro p₀ hL₀ hA₀ t
    apply LashofLocalToParametric.finitePaste_parameter_identity B cut n p₀ _ t
    intro i _ s
    cases i with
    | zero => exact hL₀
    | succ k =>
      exact LashofTimeClamp.extend_parameter_identity _ _ _ _ _ _ p₀ (hA₀ (idx k)) s

end LashofTimeCoverAssembly
