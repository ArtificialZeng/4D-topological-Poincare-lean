import ActualEndRoundingScalesContract

noncomputable section
set_option autoImplicit false
open Set Manifold Topology
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualEndRoundingScalesContract

open NativeCriticalAttachment NativeFiniteCluster
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open DifferentialGeometry.Topology.Morse.CellAttachment
open ProperMorseHandleAttachment CommonEndCutProducer

variable {n k : ℕ} {hk : k ≤ n} {c a : ℝ}
  {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel n) H} {g : X → ℝ}

/-- The original handle radius is positive (same shape as `handleHeight_pos`). -/
theorem handleRadius_pos' (D : MorseChart n k hk c I g) : 0 < handleRadius D := by
  have hR := lt_min D.radius_pos D.smoothRadius_pos
  dsimp [handleRadius]
  positivity

/-- Radius-only refinement: only `R` and the dependent epsilon data change; the
point, coordinate map and smoothness radius remain literally the original ones. -/
def smallChart (D : MorseChart n k hk c I g) (ρ : ℝ) (hρ : 0 < ρ) (hρR : ρ ≤ D.R)
    (hρS : ρ ≤ D.smoothRadius) : MorseChart n k hk c I g :=
  { D with
    R := ρ
    ε := ρ ^ 2 / 4
    radius_pos := hρ
    epsilon_pos := by positivity
    sqrt_two_epsilon_le_radius := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨hρ.le, by nlinarith [sq_nonneg ρ]⟩
    normalForm_on := fun y hy => D.normalForm_on y (hy.trans hρR)
    closedBall_subset_source := fun y hy => D.closedBall_subset_source y (hy.trans hρR) }

@[simp] theorem smallChart_R (D : MorseChart n k hk c I g) (ρ : ℝ) (hρ : 0 < ρ)
    (hρR : ρ ≤ D.R) (hρS : ρ ≤ D.smoothRadius) :
    (smallChart D ρ hρ hρR hρS).R = ρ := rfl

@[simp] theorem smallChart_smoothRadius (D : MorseChart n k hk c I g) (ρ : ℝ) (hρ : 0 < ρ)
    (hρR : ρ ≤ D.R) (hρS : ρ ≤ D.smoothRadius) :
    (smallChart D ρ hρ hρR hρS).smoothRadius = D.smoothRadius := rfl

/-- Checkpoint 1: a radius-only refinement whose rounding radius is below any
prescribed positive constant, keeping the literal point, chart and smoothness
radius of the original native chart. -/
theorem exists_small_refinement (D : MorseChart n k hk c I g) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ D' : MorseChart n k hk c I g,
      D'.χ = D.χ ∧ D'.p = D.p ∧ D'.smoothRadius = D.smoothRadius ∧
        D'.R ≤ D.R ∧ (roundingChart D').R ≤ c₀ := by
  classical
  set ρ : ℝ := min D.R (min D.smoothRadius (8 * c₀)) with hρdef
  have hρ0 : 0 < ρ :=
    lt_min D.radius_pos (lt_min D.smoothRadius_pos (by linarith))
  have hρR : ρ ≤ D.R := min_le_left _ _
  have hρS : ρ ≤ D.smoothRadius := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨smallChart D ρ hρ0 hρR hρS, rfl, rfl, rfl, hρR, ?_⟩
  change min ρ D.smoothRadius / 8 ≤ c₀
  have h8 : ρ ≤ 8 * c₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hmin : min ρ D.smoothRadius ≤ 8 * c₀ := le_trans (min_le_left _ _) h8
  linarith

/-- Checkpoint 2: the exact physical uniform rounding input for a finite, possibly
empty, heterogeneous family of original native charts. -/
theorem physical_uniform_rounding_input : PhysicalUniformRoundingInput := by
  intro ι _ n k hk c H X _ _ _ I g D e he a ha
  classical
  haveI : Fintype ι := Fintype.ofFinite ι
  -- per-member prescribed rounding radius from the physical extent and handle radius
  let cfun : ι → ℝ := fun i => min (Real.sqrt (e i) / 2) (handleRadius (D i) / 2)
  have hcfun : ∀ i, 0 < cfun i := by
    intro i
    refine lt_min ?_ ?_
    · have := he i; positivity
    · have := handleRadius_pos' (D i); linarith
  choose Dsmall hχ hp hS hRle hround using fun i => exists_small_refinement (D i) (hcfun i)
  -- the proposed charts are the rounded small refinements
  let D' : ∀ i, MorseChart (n i) (k i) (hk i) (c i) (I i) (g i) := fun i => roundingChart (Dsmall i)
  have hD'χ : ∀ i, (D' i).χ = (D i).χ := fun i => by
    show (roundingChart (Dsmall i)).χ = (D i).χ
    rw [show (roundingChart (Dsmall i)).χ = (Dsmall i).χ from rfl, hχ i]
  have hD'p : ∀ i, (D' i).p = (D i).p := fun i => by
    show (roundingChart (Dsmall i)).p = (D i).p
    rw [show (roundingChart (Dsmall i)).p = (Dsmall i).p from rfl, hp i]
  have hD'S : ∀ i, (D' i).smoothRadius = (D i).smoothRadius := fun i => by
    show (roundingChart (Dsmall i)).smoothRadius = (D i).smoothRadius
    rw [show (roundingChart (Dsmall i)).smoothRadius = (Dsmall i).smoothRadius from rfl, hS i]
  have hD'R : ∀ i, (D' i).R ≤ (D i).R := fun i => by
    show min (Dsmall i).R (Dsmall i).smoothRadius / 8 ≤ (D i).R
    have hpos : 0 < min (Dsmall i).R (Dsmall i).smoothRadius :=
      lt_min (Dsmall i).radius_pos (Dsmall i).smoothRadius_pos
    have h1 : min (Dsmall i).R (Dsmall i).smoothRadius / 8 ≤
        min (Dsmall i).R (Dsmall i).smoothRadius := by nlinarith
    exact h1.trans ((min_le_left _ _).trans (hRle i))
  have hD'c : ∀ i, (D' i).R ≤ cfun i := fun i => by
    show (roundingChart (Dsmall i)).R ≤ cfun i
    exact hround i
  -- the common scale
  let b : ℝ := if h : Nonempty ι then
      haveI : Nonempty ι := h
      min a (min (Finset.univ.inf' Finset.univ_nonempty (fun i => (D' i).R ^ 2 / 16))
        (Finset.univ.inf' Finset.univ_nonempty (fun i => handleHeight (D i))))
    else a / 2
  have hb : 0 < b := by
    by_cases h : Nonempty ι
    · haveI : Nonempty ι := h
      have hbdef : b = min a (min (Finset.univ.inf' Finset.univ_nonempty
          (fun i => (D' i).R ^ 2 / 16))
          (Finset.univ.inf' Finset.univ_nonempty (fun i => handleHeight (D i)))) := dif_pos h
      rw [hbdef]
      refine lt_min ha (lt_min ?_ ?_)
      · obtain ⟨i, -, hi⟩ :=
          Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => (D' i).R ^ 2 / 16)
        rw [hi]
        have := (D' i).radius_pos
        positivity
      · obtain ⟨i, -, hi⟩ :=
          Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => handleHeight (D i))
        rw [hi]
        exact handleHeight_pos (D i)
    · have hbdef : b = a / 2 := dif_neg h
      rw [hbdef]
      linarith
  have hba : b ≤ a := by
    by_cases h : Nonempty ι
    · haveI : Nonempty ι := h
      have hbdef : b = min a (min _ _) := dif_pos h
      rw [hbdef]
      exact min_le_left _ _
    · have hbdef : b = a / 2 := dif_neg h
      rw [hbdef]
      linarith
  have hbR : ∀ i, b ≤ (D' i).R ^ 2 / 16 := by
    intro i
    by_cases h : Nonempty ι
    · haveI : Nonempty ι := h
      have hbdef : b = min a (min (Finset.univ.inf' _ (fun i => (D' i).R ^ 2 / 16))
          (Finset.univ.inf' _ (fun i => handleHeight (D i)))) := dif_pos h
      rw [hbdef]
      exact (min_le_right _ _).trans ((min_le_left _ _).trans
        (Finset.inf'_le _ (Finset.mem_univ i)))
    · exact absurd ⟨i⟩ h
  have hbh : ∀ i, b ≤ handleHeight (D i) := by
    intro i
    by_cases h : Nonempty ι
    · haveI : Nonempty ι := h
      have hbdef : b = min a (min (Finset.univ.inf' _ (fun i => (D' i).R ^ 2 / 16))
          (Finset.univ.inf' _ (fun i => handleHeight (D i)))) := dif_pos h
      rw [hbdef]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans
        (Finset.inf'_le _ (Finset.mem_univ i)))
    · exact absurd ⟨i⟩ h
  -- the pointwise rounding data at the common scale
  choose q hqε hqr hqδ hqθ hqτ using fun i =>
    exists_roundingData_with_scales (Dsmall i) (a := a) hb hba (hbR i)
  refine ⟨D', fun i => ⟨hD'χ i, hD'p i, hD'S i, hD'R i⟩, b, hb, hba, q, ?_⟩
  intro i
  have hR2 := (q i).R₂_le
  have hR2pos : 0 ≤ (q i).R₂ := by
    have h0 := (q i).R₀_nonneg
    have h1 := (q i).R₀_R₁
    have h2 := (q i).R₁_R₂
    linarith
  have hc2 : (q i).R₂ ≤ handleRadius (D i) / 2 :=
    hR2.trans ((hD'c i).trans (min_le_right _ _))
  have he2 : (q i).R₂ ≤ Real.sqrt (e i) / 2 :=
    hR2.trans ((hD'c i).trans (min_le_left _ _))
  have hε := hqε i
  have hr := hqr i
  have hδ := hqδ i
  have hθ := hqθ i
  have hτ := hqτ i
  refine ⟨hε, hr, hδ, hθ, hτ, ?_, ?_, ?_⟩
  · have hpos := handleRadius_pos' (D i)
    linarith
  · have hepos := he i
    have hsqrt : Real.sqrt (e i) ^ 2 = e i := Real.sq_sqrt hepos.le
    nlinarith [sq_nonneg ((q i).R₂), Real.sqrt_nonneg (e i)]
  · have hH := handleHeight_pos (D i)
    rw [hε]
    have := hbh i
    linarith

end Poincare4D.ActualEndRoundingScalesContract

#print axioms Poincare4D.ActualEndRoundingScalesContract.exists_small_refinement
#print axioms Poincare4D.ActualEndRoundingScalesContract.physical_uniform_rounding_input
