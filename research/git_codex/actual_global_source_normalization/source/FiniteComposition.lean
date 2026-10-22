import GlobalSourceTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualGlobalSourceNormalization
abbrev Diff := Ambient ≃ₘ[ℝ] Ambient
variable {J : Type*}

def compose (F : J → ℝ → Diff) (l : List J) (t : ℝ) : Diff :=
  l.foldr (fun j f => (F j t).trans f) (Diffeomorph.refl 𝓘(ℝ,Ambient) Ambient ∞)

theorem compose_smooth (F : J → ℝ → Diff)
    (h : ∀ j, ContDiff ℝ ∞ (fun q : ℝ × Ambient => F j q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × Ambient => (F j q.1).symm q.2)) (l : List J) :
    ContDiff ℝ ∞ (fun q : ℝ × Ambient => compose F l q.1 q.2) ∧
    ContDiff ℝ ∞ (fun q : ℝ × Ambient => (compose F l q.1).symm q.2) := by
  induction l with
  | nil => exact ⟨contDiff_snd,contDiff_snd⟩
  | cons j l ih =>
    constructor
    · change ContDiff ℝ ∞ (fun q : ℝ × Ambient => compose F l q.1 (F j q.1 q.2))
      simpa only [Function.comp_def] using!
        ih.1.comp (contDiff_fst.prodMk (h j).1)
    · change ContDiff ℝ ∞ (fun q : ℝ × Ambient => (F j q.1).symm ((compose F l q.1).symm q.2))
      simpa only [Function.comp_def] using!
        (h j).2.comp (contDiff_fst.prodMk ih.2)

theorem compose_initial (F : J → ℝ → Diff)
    (h : ∀ j, F j 0 = Diffeomorph.refl 𝓘(ℝ,Ambient) Ambient ∞) (l : List J) :
    compose F l 0 = Diffeomorph.refl 𝓘(ℝ,Ambient) Ambient ∞ := by
  induction l with
  | nil => rfl
  | cons j l ih => change (F j 0).trans (compose F l 0) = _; rw [h j,ih,Diffeomorph.refl_trans]

theorem compose_fixed (F : J → ℝ → Diff) (l : List J) (t : ℝ) (p : Ambient)
    (h : ∀ j ∈ l, F j t p = p ∧ (F j t).symm p = p) :
    compose F l t p = p ∧ (compose F l t).symm p = p := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons j l ih =>
    have hj := h j (List.mem_cons_self ..)
    have hl := ih (fun a ha => h a (List.mem_cons_of_mem j ha))
    constructor
    · change compose F l t (F j t p) = p
      rw [hj.1,hl.1]
    · change (F j t).symm ((compose F l t).symm p) = p
      rw [hl.2,hj.2]

theorem compose_room (F : J → ℝ → Diff) (R : J → Set Ambient)
    (hpres : ∀ j t, MapsTo (F j t) (R j) (R j) ∧ MapsTo (F j t).symm (R j) (R j))
    (hother : ∀ j k, j ≠ k → ∀ t p, p ∈ R k → F j t p = p ∧ (F j t).symm p = p)
    (l : List J) : l.Nodup → ∀ k ∈ l, ∀ t p, p ∈ R k →
      compose F l t p = F k t p ∧ (compose F l t).symm p = (F k t).symm p := by
  induction l with
  | nil => simp
  | cons j l ih =>
    intro hnd k hk t p hp
    obtain ⟨hj,hnd⟩ := List.nodup_cons.mp hnd
    by_cases hjk : j = k
    · subst j
      have habs : ∀ a ∈ l, a ≠ k := by intro a ha he; subst a; exact hj ha
      have fix : ∀ q ∈ R k, compose F l t q = q ∧ (compose F l t).symm q = q := by
        intro q hq
        exact compose_fixed F l t q (fun a ha => hother a k (habs a ha) t q hq)
      constructor
      · change compose F l t (F k t p) = F k t p
        exact (fix _ ((hpres k t).1 hp)).1
      · change (F k t).symm ((compose F l t).symm p) = (F k t).symm p
        rw [(fix p hp).2]
    · have hkl : k ∈ l := (List.mem_cons.mp hk).resolve_left (Ne.symm hjk)
      have hl := ih hnd k hkl t p hp
      have hh := hother j k hjk t p hp
      constructor
      · change compose F l t (F j t p) = F k t p
        rw [hh.1,hl.1]
      · change (F j t).symm ((compose F l t).symm p) = (F k t).symm p
        rw [hl.2]
        exact (hother j k hjk t _ ((hpres k t).2 hp)).2
end Poincare4D.ActualGlobalSourceNormalization
