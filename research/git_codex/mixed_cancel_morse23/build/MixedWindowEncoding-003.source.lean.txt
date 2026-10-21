import MixedCancelTarget

/-! Index transport only. Existing CLI4 Nat-indexed assembly/preservation
is reused unchanged. Unused codes have EMPTY CLOSED windows [1,0]. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Classical
namespace Poincare4D.NativeRelativeCriticalSwap.MixedWindowEncoding
variable {I : Type} [Encodable I]

def pad {A : Type*} (fallback : A) (f : I→A) (n : ℕ) : A :=
  match Encodable.decode₂ I n with
  | none => fallback
  | some i => f i

@[simp] theorem pad_encode {A : Type*} (fallback : A) (f : I→A) (i : I) :
    pad fallback f (Encodable.encode i)=f i := by
  simp [pad,Encodable.decode₂_encode]

theorem pad_disjoint {a b : I→ℝ}
    (hd : Pairwise (fun i j=>Disjoint (Icc (a i) (b i)) (Icc (a j) (b j)))) :
    Pairwise (fun n m=>Disjoint (Icc (pad 1 a n) (pad 0 b n)) (Icc (pad 1 a m) (pad 0 b m))) := by
  intro n m hnm
  cases hn : Encodable.decode₂ I n with
  | none => norm_num [pad,hn]
  | some i =>
    cases hm : Encodable.decode₂ I m with
    | none => norm_num [pad,hm]
    | some j =>
      have hij : i≠j := by
        intro he
        have hi := Encodable.decode₂_eq_some.mp hn
        have hj := Encodable.decode₂_eq_some.mp hm
        exact hnm (hi.symm.trans (he ▸ hj))
      simpa only [pad,hn,hm] using hd hij

/-- Local finiteness survives faithful encoding. No repeated or nonempty
dummy window is inserted at unused codes. This works for I empty as well. -/
theorem pad_locallyFinite {a b : I→ℝ}
    (hlf : LocallyFinite (fun i=>Icc (a i) (b i))) :
    LocallyFinite (fun n=>Icc (pad 1 a n) (pad 0 b n)) := by
  intro x
  obtain ⟨T,hT,hfinite⟩ := hlf x
  refine ⟨T,hT,(hfinite.image Encodable.encode).subset ?_⟩
  intro n hn
  change (Icc (pad 1 a n) (pad 0 b n) ∩ T).Nonempty at hn
  cases hdec : Encodable.decode₂ I n with
  | none => norm_num [pad,hdec] at hn
  | some i =>
    refine ⟨i,?_,Encodable.decode₂_eq_some.mp hdec⟩
    change (Icc (a i) (b i) ∩ T).Nonempty
    simpa only [pad,hdec] using hn

theorem forall_not_open_pad (a b : I→ℝ) (x : ℝ) :
    (∀ n, x∉Ioo (pad 1 a n) (pad 0 b n)) ↔ ∀ i, x∉Ioo (a i) (b i) := by
  constructor
  · intro H i
    simpa only [pad_encode] using H (Encodable.encode i)
  · intro H n
    cases hn : Encodable.decode₂ I n with
    | none => norm_num [pad,hn]
    | some i => simpa only [pad,hn] using H i

theorem empty_pad {A : Type*} (fallback : A) (f : I→A) (hI : IsEmpty I) :
    pad fallback f=(fun _ : ℕ=>fallback) := by
  funext n
  cases hn : Encodable.decode₂ I n with
  | none => simp [pad,hn]
  | some i => exact (hI.false i).elim

end Poincare4D.NativeRelativeCriticalSwap.MixedWindowEncoding
