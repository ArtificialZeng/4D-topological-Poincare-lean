import ThreeSideFrameTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualThreeSideFrameExtension
open Set Topology
open SquareThreeSideStraightening

abbrev UnitSquare : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

def scale (q : ℝ × ℝ) : ℝ × ℝ := (q.1, q.2 / 2)
def unscale (q : ℝ × ℝ) : ℝ × ℝ := (q.1, 2 * q.2)
def foot (t : ℝ) : ℝ × ℝ := straighten.symm (t, 0)

theorem foot_mem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 3) :
    foot t ∈ UnitSquare ∧ ((foot t).1 = 0 ∨ (foot t).2 = 1 ∨ (foot t).1 = 1) := by
  by_cases h1 : t ≤ 1
  · have he : foot t = (0, t) := by
      apply straighten.injective
      simpa [foot] using (straighten_left ⟨t, ht.1, h1⟩).symm
    rw [he]
    exact ⟨⟨⟨by norm_num, by norm_num⟩, ht.1, h1⟩, Or.inl rfl⟩
  · by_cases h2 : t ≤ 2
    · have he : foot t = (t - 1, 1) := by
        apply straighten.injective
        simpa [foot] using (straighten_top ⟨t - 1, by constructor <;> linarith⟩).symm
      rw [he]
      exact ⟨⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩, Or.inr (Or.inl rfl)⟩
    · have he : foot t = (1, 3 - t) := by
        apply straighten.injective
        simpa [foot] using (straighten_right ⟨3 - t, by constructor <;> linarith [ht.2]⟩).symm
      rw [he]
      exact ⟨⟨⟨by norm_num, by norm_num⟩, by linarith [ht.2], by linarith⟩, Or.inr (Or.inr rfl)⟩

theorem scale_mem (q : Rectangle) : scale q.val ∈ UnitSquare := by
  rcases q.property with ⟨hx, hy⟩
  exact ⟨hx, by dsimp [scale]; constructor <;> linarith [hy.1, hy.2]⟩

theorem straight_horizontal_mem (q : Rectangle) :
    (straighten (scale q.val)).1 ∈ Icc (0 : ℝ) 3 := by
  have h := (straighten_mem_triangle_iff (scale q.val)).2 (scale_mem q)
  change (straighten (scale q.val)).2 ≤ 0 ∧
    0 ≤ (straighten (scale q.val)).1 + 3 * (straighten (scale q.val)).2 ∧
    2 * (straighten (scale q.val)).1 - 3 * (straighten (scale q.val)).2 ≤ 6 at h
  constructor <;> linarith [h.1, h.2.1, h.2.2]

def retractPoint (q : Rectangle) : ℝ × ℝ :=
  unscale (foot (straighten (scale q.val)).1)

theorem retractPoint_mem (q : Rectangle) : retractPoint q ∈ Rectangle := by
  have h := (foot_mem _ (straight_horizontal_mem q)).1
  exact ⟨h.1, by dsimp [retractPoint, unscale]; constructor <;> linarith [h.2.1, h.2.2]⟩

theorem retractPoint_sides (q : Rectangle) :
    (retractPoint q).1 = 0 ∨ (retractPoint q).2 = 2 ∨ (retractPoint q).1 = 1 := by
  rcases (foot_mem _ (straight_horizontal_mem q)).2 with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (by dsimp [retractPoint, unscale]; rw [h]; norm_num))
  · exact Or.inr (Or.inr h)

def retract (q : Rectangle) : Side :=
  ⟨⟨retractPoint q, retractPoint_mem q⟩, retractPoint_sides q⟩

theorem continuous_retract : Continuous retract := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  unfold retractPoint unscale foot scale
  fun_prop

theorem straighten_scale_side (q : Side) : (straighten (scale q.val.val)).2 = 0 := by
  rcases q.property with h | h | h
  · have he : scale q.val.val = (0, q.val.val.2 / 2) := by ext <;> simp [scale, h]
    rw [he, straighten_left ⟨q.val.val.2 / 2, (scale_mem q.val).2⟩]
  · have he : scale q.val.val = (q.val.val.1, 1) := by ext <;> simp [scale, h]
    rw [he, straighten_top ⟨q.val.val.1, (scale_mem q.val).1⟩]
  · have he : scale q.val.val = (1, q.val.val.2 / 2) := by ext <;> simp [scale, h]
    rw [he, straighten_right ⟨q.val.val.2 / 2, (scale_mem q.val).2⟩]

theorem retract_fixed (q : Side) : retract q.val = q := by
  apply Subtype.ext
  apply Subtype.ext
  change unscale (straighten.symm ((straighten (scale q.val.val)).1, 0)) = q.val.val
  rw [← straighten_scale_side q, Prod.mk.eta, straighten.symm_apply_apply]
  apply Prod.ext
  · rfl
  · dsimp [unscale, scale]
    ring

theorem retractionTarget_holds : retractionTarget :=
  ⟨retract, continuous_retract, retract_fixed⟩

def extendFrame (f : Side → (ℂ ≃L[ℝ] ℂ)) (q : Rectangle) : ℂ ≃L[ℝ] ℂ := f (retract q)

theorem extendFrame_fixed (f : Side → (ℂ ≃L[ℝ] ℂ)) (q : Side) : extendFrame f q.val = f q := by
  simp only [extendFrame, retract_fixed]

theorem continuous_extendFrame (f : Side → (ℂ ≃L[ℝ] ℂ))
    (hf : Continuous (fun p : Side × ℂ => f p.1 p.2)) :
    Continuous (fun p : Rectangle × ℂ => extendFrame f p.1 p.2) := by
  exact hf.comp ((continuous_retract.comp continuous_fst).prodMk continuous_snd)

theorem continuous_extendFrame_symm (f : Side → (ℂ ≃L[ℝ] ℂ))
    (hf : Continuous (fun p : Side × ℂ => (f p.1).symm p.2)) :
    Continuous (fun p : Rectangle × ℂ => (extendFrame f p.1).symm p.2) := by
  exact hf.comp ((continuous_retract.comp continuous_fst).prodMk continuous_snd)

theorem frameExtensionTarget_holds : frameExtensionTarget := by
  intro f hf hi
  exact ⟨extendFrame f, continuous_extendFrame f hf, continuous_extendFrame_symm f hi,
    extendFrame_fixed f⟩

/-- Expanded literal rectangle consumer: all three original gluing sides,
with full real-linear automorphisms, not only a chosen vector or determinant. -/
theorem frameExtensionTarget_expanded :
    ∀ f : Side → (ℂ ≃L[ℝ] ℂ),
      Continuous (fun p : Side × ℂ => f p.1 p.2) →
      Continuous (fun p : Side × ℂ => (f p.1).symm p.2) →
      ∃ F : Rectangle → (ℂ ≃L[ℝ] ℂ),
        Continuous (fun p : Rectangle × ℂ => F p.1 p.2) ∧
        Continuous (fun p : Rectangle × ℂ => (F p.1).symm p.2) ∧
        ∀ q : Side, F q.val = f q := frameExtensionTarget_holds

end Poincare4D.ActualThreeSideFrameExtension
