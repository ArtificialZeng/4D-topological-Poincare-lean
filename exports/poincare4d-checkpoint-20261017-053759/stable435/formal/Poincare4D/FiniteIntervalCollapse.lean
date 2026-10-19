import Poincare4D.FinitePinchedCircle
import Mathlib.Analysis.Convex.Contractible

/-! Actual simultaneous collapse of finitely many disjoint real loop
segments. Its fibers and contractible real image are proved explicitly. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FinitePinchedNullity
open Set Topology ContinuousMap Function
open FiniteKinkCoreGraph FiniteKinkFundamentalGroup

def loopLeft (k:ℕ):ℝ:=4*(k:ℝ)-1
def loopRight (k:ℕ):ℝ:=4*(k:ℝ)+1

def loopSegment {n:ℕ} (k:Fin n):Set ℝ:=Icc (loopLeft k.val) (loopRight k.val)

theorem previous_right_lt {n:ℕ} (k:Fin n):loopRight k.val<loopLeft n:=by
  have hk:(k:ℝ)+1≤(n:ℝ):=by exact_mod_cast (show k.val+1≤n from k.2)
  dsimp [loopRight,loopLeft]
  linarith

def lastFold (n:ℕ) (s:ℝ):ℝ:=min s (loopLeft n)+max (s-loopRight n) 0

theorem continuous_lastFold (n:ℕ):Continuous (lastFold n):=by
  unfold lastFold
  fun_prop

theorem lastFold_of_le (n:ℕ) {s:ℝ} (hs:s≤loopLeft n):lastFold n s=s:=by
  rw [lastFold,min_eq_left hs,max_eq_right (by dsimp [loopLeft,loopRight] at *;linarith),add_zero]

theorem lastFold_of_ge (n:ℕ) {s:ℝ} (hs:loopRight n≤s):lastFold n s=s-2:=by
  rw [lastFold,min_eq_right (by dsimp [loopLeft,loopRight] at *;linarith),max_eq_left (by linarith)]
  dsimp [loopLeft,loopRight]
  ring

theorem lastFold_of_mem (n:ℕ) {s:ℝ} (hs:s∈Icc (loopLeft n) (loopRight n)):
    lastFold n s=loopLeft n:=by
  rw [lastFold,min_eq_right hs.1,max_eq_right (by linarith [hs.2]),add_zero]

theorem lastFold_ge_left (n:ℕ) {s:ℝ} (hs:loopLeft n≤s):loopLeft n≤lastFold n s:=by
  rw [lastFold,min_eq_right hs]
  linarith [le_max_right (s-loopRight n) 0]

theorem lastFold_eq_of_below (n:ℕ) {s:ℝ} (hs:lastFold n s<loopLeft n):lastFold n s=s:=by
  apply lastFold_of_le
  by_contra h
  exact (not_le_of_gt hs) (lastFold_ge_left n (le_of_not_ge h))

theorem lastFold_fibers_ordered (n:ℕ) {s t:ℝ} (hst:s≤t) (he:lastFold n s=lastFold n t):
    s=t ∨ s∈Icc (loopLeft n) (loopRight n) ∧ t∈Icc (loopLeft n) (loopRight n):=by
  by_cases ht:t≤loopLeft n
  · left
    simpa only [lastFold_of_le n (hst.trans ht),lastFold_of_le n ht] using he
  by_cases hs:loopRight n≤s
  · left
    rw [lastFold_of_ge n hs,lastFold_of_ge n (hs.trans hst)] at he
    linarith
  have hsl:loopLeft n≤s:=by
    by_contra h
    have hfold:lastFold n s=s:=lastFold_of_le n (le_of_not_ge h)
    have hft:=lastFold_ge_left n (le_of_not_ge ht)
    rw [←he,hfold] at hft
    exact h (by linarith)
  have hsm:s∈Icc (loopLeft n) (loopRight n):=⟨hsl,(lt_of_not_ge hs).le⟩
  have htr:t≤loopRight n:=by
    by_contra h
    rw [lastFold_of_mem n hsm,lastFold_of_ge n (le_of_not_ge h)] at he
    dsimp [loopLeft,loopRight] at he
    dsimp [loopRight] at h
    linarith
  exact Or.inr ⟨hsm,hsl.trans hst,htr⟩

theorem lastFold_fibers (n:ℕ) {s t:ℝ} (he:lastFold n s=lastFold n t):
    s=t ∨ s∈Icc (loopLeft n) (loopRight n) ∧ t∈Icc (loopLeft n) (loopRight n):=by
  rcases le_total s t with h|h
  · exact lastFold_fibers_ordered n h he
  · rcases lastFold_fibers_ordered n h he.symm with h|⟨ht,hs⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hs,ht⟩

def collapse:ℕ→ℝ→ℝ
  | 0 => id
  | n+1 => collapse n ∘ lastFold n

theorem continuous_collapse (n:ℕ):Continuous (collapse n):=by
  induction n with
  |zero=>exact continuous_id
  |succ n ih=>exact ih.comp (continuous_lastFold n)

theorem collapse_same_segment (n:ℕ) (k:Fin n) {s t:ℝ}
    (hs:s∈loopSegment k) (ht:t∈loopSegment k):collapse n s=collapse n t:=by
  induction n with
  |zero=>exact Fin.elim0 k
  |succ n ih=>
    revert hs ht
    refine Fin.lastCases ?_ (fun j=>?_) k
    · intro hs ht
      change collapse n (lastFold n s)=collapse n (lastFold n t)
      rw [lastFold_of_mem n hs,lastFold_of_mem n ht]
    · intro hs ht
      have hsj:s≤loopLeft n:=hs.2.trans (previous_right_lt j).le
      have htj:t≤loopLeft n:=ht.2.trans (previous_right_lt j).le
      change collapse n (lastFold n s)=collapse n (lastFold n t)
      rw [lastFold_of_le n hsj,lastFold_of_le n htj]
      exact ih j hs ht

theorem collapse_fibers (n:ℕ) {s t:ℝ} (he:collapse n s=collapse n t):
    s=t ∨ ∃k:Fin n,s∈loopSegment k ∧ t∈loopSegment k:=by
  induction n generalizing s t with
  |zero=>exact Or.inl he
  |succ n ih=>
    change collapse n (lastFold n s)=collapse n (lastFold n t) at he
    rcases ih he with h|⟨k,hs,ht⟩
    · rcases lastFold_fibers n h with h|⟨hs,ht⟩
      · exact Or.inl h
      · exact Or.inr ⟨Fin.last n,hs,ht⟩
    · have hsl:lastFold n s<loopLeft n:=hs.2.trans_lt (previous_right_lt k)
      have htl:lastFold n t<loopLeft n:=ht.2.trans_lt (previous_right_lt k)
      rw [lastFold_eq_of_below n hsl] at hs
      rw [lastFold_eq_of_below n htl] at ht
      exact Or.inr ⟨k.castSucc,hs,ht⟩
end Poincare4D.FinitePinchedNullity
