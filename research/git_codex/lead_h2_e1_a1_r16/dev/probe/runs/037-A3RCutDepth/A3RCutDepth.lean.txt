import A3RPatch

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5
open NativeComparisonTransport DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem shifted_deriv {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {f : M → ℝ} {x : M} {c : ℝ}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) :
    mvfderiv I (fun y => f y - c) x = mvfderiv I f x := by
  rw [mvfderiv_fun_sub hf (mdifferentiableAt_const (c := c)),mvfderiv_const,sub_zero]

private theorem product_regular {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {f g : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hg : MDifferentiableAt I 𝓘(ℝ) g x)
    (hf0 : f x = 0) (hg0 : g x ≠ 0) (hr : ¬ Morse.IsCriticalPointAt I f x) :
    ¬ Morse.IsCriticalPointAt I (fun y => f y * g y) x := by
  change mvfderiv I f x ≠ 0 at hr
  change mvfderiv I (fun y => f y * g y) x ≠ 0
  rw [mvfderiv_fun_mul hf hg,hf0,zero_smul,zero_add]
  exact smul_ne_zero hg0 hr

/-- A defining function with the actual native regularity and the two
actual physical-face restrictions. -/
structure A3TailDepth (T : Set (W U)) where
  value : W U → ℝ
  smooth : ContMDiff nativeModel 𝓘(ℝ) ∞ value
  tail_iff : ∀ x, x ∈ T ↔ 0 ≤ value x
  interior_iff : ∀ x, x ∈ interior T ↔ 0 < value x
  regular : ∀ x, value x = 0 → ¬ Morse.IsCriticalPointAt nativeModel value x
  bottom_regular : ∀ p : P, value (bottom (U : Set P) p) = 0 →
    ¬ Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun q : P => value (bottom (U : Set P) q)) p
  top_regular : ∀ p : U, value (top (U : Set P) p) = 0 →
    ¬ Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun q : U => value (top (U : Set P) q)) p

def a3TailDepth (O : AnchoredOutput seed) (n : ℕ) : A3TailDepth (O.ends.raw.tail n) := by
  by_cases hn : 0 < n
  · let N := O.neat n hn
    refine ⟨fun x => N.ρ x - N.c,N.smooth.sub contMDiff_const,?_,?_,?_,?_,?_⟩
    · intro x
      conv_lhs => rw [N.eq]
      change N.c ≤ N.ρ x ↔ 0 ≤ N.ρ x - N.c
      exact sub_nonneg.symm
    · intro x
      rw [e1a_tail_interior_eq O hn]
      change N.c < N.ρ x ↔ 0 < N.ρ x - N.c
      exact sub_pos.symm
    · intro x hx
      change mvfderiv nativeModel (fun y => N.ρ y - N.c) x ≠ 0
      rw [shifted_deriv (N.smooth.mdifferentiableAt (by simp))]
      exact N.regular x (sub_eq_zero.mp hx)
    · intro p hp
      change mvfderiv 𝓘(ℝ,Euclidean4) (fun q : P => (N.ρ ∘ bottom (U : Set P)) q - N.c) p ≠ 0
      rw [shifted_deriv ((N.smooth.comp e1a_bottom_smooth).mdifferentiableAt (by simp))]
      exact N.bottom_regular p (sub_eq_zero.mp hp)
    · intro p hp
      change mvfderiv 𝓘(ℝ,Euclidean4) (fun q : U => (N.ρ ∘ fun u : U => top (U : Set P) u) q - N.c) p ≠ 0
      rw [shifted_deriv ((N.smooth.comp e1a_top_smooth).mdifferentiableAt (by simp))]
      exact N.top_regular p (sub_eq_zero.mp hp)
  · have hn0 : n = 0 := by omega
    refine ⟨fun _ => 1,contMDiff_const,?_,?_,?_,?_,?_⟩
    · simp [hn0,O.ends.raw.zero]
    · simp [hn0,O.ends.raw.zero]
    all_goals intro _ h; norm_num at h

def a3ShellDepth (O : AnchoredOutput seed) (n m : ℕ) (x : W U) : ℝ :=
  (a3TailDepth O n).value x * (-(a3TailDepth O m).value x)

theorem a3ShellDepth_smooth (O : AnchoredOutput seed) (n m : ℕ) :
    ContMDiff nativeModel 𝓘(ℝ) ∞ (a3ShellDepth O n m) :=
  (a3TailDepth O n).smooth.mul (a3TailDepth O m).smooth.neg

private theorem upper_nonneg_of_lower_nonpos (O : AnchoredOutput seed) {n m : ℕ}
    (hnm : n < m) (x : W U) (hx : (a3TailDepth O n).value x ≤ 0) :
    0 < -(a3TailDepth O m).value x := by
  apply neg_pos.mpr
  by_contra! hm
  have hxM := ((a3TailDepth O m).tail_iff x).2 hm
  exact (not_lt_of_ge hx) (((a3TailDepth O n).interior_iff x).1 (e1a_nested_interior O hnm hxM))

theorem a3ShellDepth_mem (O : AnchoredOutput seed) {n m : ℕ} (hnm : n < m) (x : W U) :
    x ∈ O.ends.raw.tail n \ interior (O.ends.raw.tail m) ↔ 0 ≤ a3ShellDepth O n m x := by
  let a := (a3TailDepth O n).value x
  let b := -(a3TailDepth O m).value x
  change (x ∈ O.ends.raw.tail n ∧ x ∉ interior (O.ends.raw.tail m)) ↔ 0 ≤ a*b
  rw [(a3TailDepth O n).tail_iff,(a3TailDepth O m).interior_iff,not_lt,← neg_nonneg]
  change (0 ≤ a ∧ 0 ≤ b) ↔ 0 ≤ a*b
  constructor
  · exact fun h => mul_nonneg h.1 h.2
  · intro h
    by_cases ha : a ≤ 0
    · have hb := upper_nonneg_of_lower_nonpos O hnm x ha
      exact ⟨(nonneg_of_mul_nonneg_left h hb), hb.le⟩
    · have ha' := lt_of_not_ge ha
      exact ⟨ha'.le,nonneg_of_mul_nonneg_right h ha'⟩

theorem a3TailDepth_zero_iff (O : AnchoredOutput seed) (n : ℕ) (x : W U) :
    (a3TailDepth O n).value x = 0 ↔ x ∈ frontier (O.ends.raw.tail n) := by
  rw [frontier,(O.ends.raw.closed n).closure_eq]
  change _ ↔ x ∈ O.ends.raw.tail n ∧ x ∉ interior (O.ends.raw.tail n)
  rw [(a3TailDepth O n).tail_iff,(a3TailDepth O n).interior_iff,not_lt]
  exact ⟨fun h => ⟨h.ge,h.le⟩,fun h => le_antisymm h.2 h.1⟩

theorem a3ShellDepth_zero_iff (O : AnchoredOutput seed) (n m : ℕ) (x : W U) :
    a3ShellDepth O n m x = 0 ↔
      x ∈ frontier (O.ends.raw.tail n) ∪ frontier (O.ends.raw.tail m) := by
  rw [a3ShellDepth,mul_eq_zero,neg_eq_zero,a3TailDepth_zero_iff,a3TailDepth_zero_iff]
  rfl

private theorem two_cut_product_regular
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euclidean4 M] (j : M → W U)
    {O : AnchoredOutput seed} {n m : ℕ} (hnm : n < m) (p : M)
    (hj : MDifferentiableAt 𝓘(ℝ,Euclidean4) nativeModel j p)
    (hf : a3ShellDepth O n m (j p) = 0)
    (h₁ : (a3TailDepth O n).value (j p) = 0 →
      ¬ Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4) ((a3TailDepth O n).value ∘ j) p)
    (h₂ : (a3TailDepth O m).value (j p) = 0 →
      ¬ Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4) ((a3TailDepth O m).value ∘ j) p) :
    ¬ Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4) (a3ShellDepth O n m ∘ j) p := by
  let f := (a3TailDepth O n).value ∘ j
  let g := (a3TailDepth O m).value ∘ j
  have hf' := ((a3TailDepth O n).smooth.mdifferentiableAt (by simp)).comp p hj
  have hg' := ((a3TailDepth O m).smooth.mdifferentiableAt (by simp)).comp p hj
  have hzero : f p = 0 ∨ g p = 0 := by
    change f p * (-g p) = 0 at hf
    simpa only [mul_eq_zero,neg_eq_zero] using hf
  rcases hzero with h | h
  · exact product_regular hf' hg'.neg h
      (upper_nonneg_of_lower_nonpos O hnm _ h.le).ne' (h₁ h)
  · have hp : 0 < f p := by
      apply ((a3TailDepth O n).interior_iff (j p)).1
      exact e1a_nested_interior O hnm (((a3TailDepth O m).tail_iff (j p)).2 h.ge)
    have hng : ¬ Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun q => -g q) p := by
      change mvfderiv 𝓘(ℝ,Euclidean4) (fun q => -g q) p ≠ 0
      rw [mvfderiv_fun_neg]
      exact neg_ne_zero.mpr (h₂ h)
    have hr := product_regular hg'.neg hf' (show -g p = 0 by rw [h,neg_zero]) hp.ne' hng
    have he : a3ShellDepth O n m ∘ j = fun q => (-g q) * f q := funext fun q => mul_comm _ _
    rwa [he]

theorem a3ShellDepth_bottom_regular (O : AnchoredOutput seed) {n m : ℕ} (hnm : n < m)
    (p : P) (h : a3ShellDepth O n m (bottom (U : Set P) p) = 0) :
    ¬ Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4)
      (fun q : P => a3ShellDepth O n m (bottom (U : Set P) q)) p :=
  two_cut_product_regular (bottom (U : Set P)) hnm p (e1a_bottom_smooth.mdifferentiableAt (by simp))
    h ((a3TailDepth O n).bottom_regular p) ((a3TailDepth O m).bottom_regular p)

theorem a3ShellDepth_top_regular (O : AnchoredOutput seed) {n m : ℕ} (hnm : n < m)
    (p : U) (h : a3ShellDepth O n m (top (U : Set P) p) = 0) :
    ¬ Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4)
      (fun q : U => a3ShellDepth O n m (top (U : Set P) q)) p :=
  two_cut_product_regular (fun q : U => top (U : Set P) q) hnm p
    (e1a_top_smooth.mdifferentiableAt (by simp)) h
    ((a3TailDepth O n).top_regular p) ((a3TailDepth O m).top_regular p)

theorem a3ShellDepth_regular (O : AnchoredOutput seed) {n m : ℕ} (hnm : n < m)
    (x : W U) (hx : a3ShellDepth O n m x = 0) :
    ¬ Morse.IsCriticalPointAt nativeModel (a3ShellDepth O n m) x := by
  let f := (a3TailDepth O n).value
  let g := (a3TailDepth O m).value
  have hf := (a3TailDepth O n).smooth.mdifferentiableAt (by simp) (x := x)
  have hg := (a3TailDepth O m).smooth.mdifferentiableAt (by simp) (x := x)
  change f x * (-g x) = 0 at hx
  rcases mul_eq_zero.mp hx with h | h
  · exact product_regular hf hg.neg h
      (upper_nonneg_of_lower_nonpos O hnm _ h.le).ne' ((a3TailDepth O n).regular x h)
  · have hp : 0 < f x := by
      apply ((a3TailDepth O n).interior_iff x).1
      have h' : g x = 0 := neg_eq_zero.mp h
      exact e1a_nested_interior O hnm (((a3TailDepth O m).tail_iff x).2 h'.ge)
    have hng : ¬ Morse.IsCriticalPointAt nativeModel (fun y => -g y) x := by
      change mvfderiv nativeModel (fun y => -g y) x ≠ 0
      rw [mvfderiv_fun_neg]
      exact neg_ne_zero.mpr ((a3TailDepth O m).regular x (neg_eq_zero.mp h))
    have hr := product_regular hg.neg hf h hp.ne' hng
    have he : a3ShellDepth O n m = fun y => (-g y) * f y := funext fun y => mul_comm _ _
    rwa [he]

end Poincare4D.H2F
