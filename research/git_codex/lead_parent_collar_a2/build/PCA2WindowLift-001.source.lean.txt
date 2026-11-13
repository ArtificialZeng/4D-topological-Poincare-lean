import PCA2ReadoutDef

/-! Indexed phase lifts on windows of length one half; no global-continuity claim. -/
noncomputable section
set_option autoImplicit false
open Set Topology Filter
namespace Poincare4D.ParentCollarLead.PCA2

def windowLift (τ s : ℝ) : ℝ := τ-1/2+Int.fract (s-(τ-1/2))

theorem phaseWindow_width (τ : ℝ) (q : ℂ × ℂ) :
    q ∈ SmoothStageLead.phaseWindow τ ↔ τ-1/4 < q.1.re ∧ q.1.re < τ+1/4 := by
  change |q.1.re-τ| < 1/4 ↔ _
  rw [abs_lt]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

theorem windowLift_self (τ s : ℝ) (hs : |s-τ| < 1/4) : windowLift τ s = s := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hs
  unfold windowLift
  rw [Int.fract_eq_self.mpr (show 0 ≤ s-(τ-1/2) ∧ s-(τ-1/2) < 1 by constructor <;> linarith)]
  ring

theorem windowLift_add_int (τ s : ℝ) (z : ℤ) : windowLift τ (s+z) = windowLift τ s := by
  unfold windowLift
  have he : s+z-(τ-1/2) = (s-(τ-1/2))+z := by ring
  rw [he,Int.fract_add_intCast]

theorem windowLift_eq_sub_int (τ s : ℝ) (z : ℤ) (hs : |s-z-τ| < 1/4) :
    windowLift τ s = s-z := by
  have he : s = (s-z)+z := by ring
  calc windowLift τ s = windowLift τ ((s-z)+z) := congrArg (windowLift τ) he
    _ = windowLift τ (s-z) := windowLift_add_int τ (s-z) z
    _ = s-z := windowLift_self τ (s-z) hs

/-- Each translated branch is continuous where the lifted phase lies strictly in the window. -/
theorem continuousAt_windowLift (τ s : ℝ) (z : ℤ) (hs : |s-z-τ| < 1/4) :
    ContinuousAt (windowLift τ) s := by
  have ho : IsOpen {x : ℝ | |x-z-τ| < 1/4} :=
    isOpen_lt ((continuous_id.sub continuous_const).sub continuous_const).abs continuous_const
  have he : windowLift τ =ᶠ[𝓝 s] (fun x : ℝ => x-z) := by
    filter_upwards [ho.mem_nhds hs] with x hx
    exact windowLift_eq_sub_int τ x z hx
  exact (continuousAt_id.sub continuousAt_const).congr_of_eventuallyEq he

/-- Integer changes of local inverse phase disappear in a fixed window lift. -/
theorem windowLift_agree (τ s s' : ℝ) (z : ℤ) (he : s' = s+z) :
    windowLift τ s' = windowLift τ s := by rw [he,windowLift_add_int]

def windowReadout {X : Type*} (τ : ℝ) (R : X → ℂ × ℂ) (p : X) : ℂ × ℂ :=
  (⟨windowLift τ (R p).1.re,(R p).1.im⟩,(R p).2)

theorem windowReadout_left {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) (R : FiniteKinkPlumbing.Space sign → ℂ × ℂ)
    (hR : ReadoutLaw C N R) (τ : ℝ) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (hw : q ∈ SmoothStageLead.phaseWindow τ) : windowReadout τ R (pieceMap C N q) = q := by
  obtain ⟨hζ,him,z,hre⟩ := hR q hq
  apply Prod.ext
  · apply Complex.ext
    · change windowLift τ (R (pieceMap C N q)).1.re = q.1.re
      rw [hre,windowLift_add_int,windowLift_self τ q.1.re hw]
    · exact him
  · exact hζ

end Poincare4D.ParentCollarLead.PCA2
