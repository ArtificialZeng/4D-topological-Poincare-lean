import GPLJointPlanStatements

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff
namespace Poincare4D.GPL.Global

theorem continuous_frameTime (n k : ℕ) : Continuous (frameTime n k) :=
  (continuous_const.mul continuous_id).sub continuous_const

theorem smooth_frameTime (n k : ℕ) : ContDiff ℝ ∞ (frameTime n k) :=
  (contDiff_const.mul contDiff_id).sub contDiff_const

variable {ι Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]

/-- Forward and inverse continuity for the literal scheduled product. -/
theorem scheduledFrames_joint (n : ℕ) (F : ι → ℝ → Z ≃ₜ Z)
    (hF : ∀ i, Continuous (fun p : ℝ × Z => F i p.1 p.2))
    (hFi : ∀ i, Continuous (fun p : ℝ × Z => (F i p.1).symm p.2)) :
    ∀ l k, Continuous (fun p : ℝ × Z => scheduledFrames n F l k p.1 p.2) ∧
      Continuous (fun p : ℝ × Z => (scheduledFrames n F l k p.1).symm p.2) := by
  intro l
  induction l with
  | nil => intro k; exact ⟨continuous_snd, continuous_snd⟩
  | cons i l ih =>
    intro k
    have ht : Continuous (fun p : ℝ × Z => (frameTime n k p.1, p.2)) :=
      ((continuous_frameTime n k).comp continuous_fst).prodMk continuous_snd
    have hA : Continuous (fun p : ℝ × Z => F i (frameTime n k p.1) p.2) := (hF i).comp ht
    have hAi : Continuous (fun p : ℝ × Z => (F i (frameTime n k p.1)).symm p.2) := (hFi i).comp ht
    have hB := ih (k + 1)
    exact ⟨hB.1.comp (continuous_fst.prodMk hA), hAi.comp (continuous_fst.prodMk hB.2)⟩

theorem scheduledFrames_before (n : ℕ) (F : ι → ℝ → Z ≃ₜ Z)
    (hF : ∀ i t, t ≤ 0 → F i t = Homeomorph.refl Z) :
    ∀ (l : List ι) (k : ℕ) (t : ℝ), (n : ℝ) * t ≤ (k : ℝ) → scheduledFrames n F l k t = Homeomorph.refl Z := by
  intro l
  induction l with
  | nil => intro k t _; rfl
  | cons i l ih =>
    intro k t ht
    have ht' : (n : ℝ) * t ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hz : frameTime n k t ≤ 0 := sub_nonpos.mpr ht
    rw [scheduledFrames_cons, hF i _ hz, ih (k + 1) t ht']
    rfl

private theorem foldl_with_prefix (F : ι → Z ≃ₜ Z) :
    ∀ (l : List ι) (A : Z ≃ₜ Z),
      l.foldl (fun H i => H.trans (F i)) A =
        A.trans (l.foldl (fun H i => H.trans (F i)) (Homeomorph.refl Z)) := by
  intro l
  induction l with
  | nil => intro A; rfl
  | cons i l ih =>
    intro A
    simp only [List.foldl_cons]
    rw [ih (A.trans (F i)), ih ((Homeomorph.refl Z).trans (F i))]
    rfl

theorem scheduledFrames_after (n : ℕ) (F : ι → ℝ → Z ≃ₜ Z)
    (hF : ∀ i t, 1 ≤ t → F i t = F i 1) :
    ∀ (l : List ι) (k : ℕ) (t : ℝ), (k + l.length : ℝ) ≤ (n : ℝ) * t →
      scheduledFrames n F l k t =
        l.foldl (fun H i => H.trans (F i 1)) (Homeomorph.refl Z) := by
  intro l
  induction l with
  | nil => intro k t _; rfl
  | cons i l ih =>
    intro k t ht
    have ht' : ((k + 1 : ℕ) + l.length : ℝ) ≤ (n : ℝ) * t := by
      simp only [List.length_cons, Nat.cast_succ] at ht
      push_cast
      linarith
    have hone : 1 ≤ frameTime n k t := by
      simp only [List.length_cons, Nat.cast_succ] at ht
      unfold frameTime
      linarith [show (0 : ℝ) ≤ (l.length : ℝ) by positivity]
    rw [scheduledFrames_cons, hF i _ hone, ih (k + 1) t ht']
    simp only [List.foldl_cons]
    rw [foldl_with_prefix (fun j => F j 1) l ((Homeomorph.refl Z).trans (F i 1))]
    rfl

/-- The literal marking commutes with each stage of the scheduled product. -/
theorem scheduledFrames_marking (n : ℕ) (F : ι → ℝ → Z ≃ₜ Z) (G : ι → ℝ → W ≃ₜ W)
    (m : W → Z) (h : ∀ i t x, m (G i t x) = F i t (m x)) :
    ∀ l k t x, m (scheduledFrames n G l k t x) = scheduledFrames n F l k t (m x) := by
  intro l
  induction l with
  | nil => intro k t x; rfl
  | cons i l ih =>
    intro k t x
    change m (scheduledFrames n G l (k + 1) t (G i (frameTime n k t) x)) =
      scheduledFrames n F l (k + 1) t (F i (frameTime n k t) (m x))
    rw [ih, h]

theorem scheduledFrames_fixed (n : ℕ) (F : ι → ℝ → Z ≃ₜ Z) (U : Set Z)
    (h : ∀ i t x, x ∉ U → F i t x = x) :
    ∀ l k t x, x ∉ U → scheduledFrames n F l k t x = x := by
  intro l
  induction l with
  | nil => intro k t x _; rfl
  | cons i l ih =>
    intro k t x hx
    change scheduledFrames n F l (k + 1) t (F i (frameTime n k t) x) = x
    rw [h i _ x hx, ih (k + 1) t x hx]

/-- Each frame spends at most its allowance, at every real time. -/
theorem scheduledFrames_dist (n : ℕ) (F : ι → ℝ → Z ≃ₜ Z)
    (d : Z → Z → ℝ) (diag : ∀ x, d x x = 0)
    (triangle : ∀ x y z, d x z ≤ d x y + d y z)
    (ε : ℝ) (h : ∀ i t x, d (F i t x) x ≤ ε) :
    ∀ l k t x, d (scheduledFrames n F l k t x) x ≤ (l.length : ℝ) * ε := by
  intro l
  induction l with
  | nil =>
    intro k t x
    change d x x ≤ ((0 : ℕ) : ℝ) * ε
    simp [diag]
  | cons i l ih =>
    intro k t x
    let y := F i (frameTime n k t) x
    let z := scheduledFrames n F l (k + 1) t y
    change d z x ≤ ((l.length + 1 : ℕ) : ℝ) * ε
    have h₁ : d z y ≤ (l.length : ℝ) * ε := ih (k + 1) t y
    have h₂ : d y x ≤ ε := h i _ x
    push_cast
    linarith [triangle z y x]

end Poincare4D.GPL.Global
