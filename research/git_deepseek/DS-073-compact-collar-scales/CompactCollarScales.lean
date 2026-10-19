import CompactCollarScaleContract

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCompactCollarScaleContract

open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open NativeCriticalAttachment ProperMorseHandleAttachment CommonEndCutProducer ProperCobordism
open AllStrataCommonCut HCCommonEndCutContract ActualJointRoundingContract

section OneChart
variable {n k : ℕ} {hk : k ≤ n} {c η : ℝ}
  {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel n) H} {f : X → ℝ}
  {D : MorseChart n k hk c I f}

/-- Checkpoint 1: the exact compact collar scales exist for every rounding datum
and every source energy below the proved `R₀²/64` threshold, including `σ = 0`. -/
theorem compact_collar_scale_input : CompactCollarScaleInput (D := D) (η := η) := by
  intro q σ hσ0 hσbound
  have hSU := rounding_gap q σ hσ0 hσbound
  set S : ℝ := max (q.r ^ 2) σ with hS
  set U : ℝ := q.R₂ ^ 2 / 2 - q.ε with hU
  have hSU' : S < U := hSU
  set M : ℝ := (S + U) / 2 with hM
  have hSM : S < M := by rw [hM]; linarith
  have hSpos : 0 < S := lt_of_lt_of_le (sq_pos_of_pos q.r_pos) (le_max_left _ _)
  have hMpos : 0 < M := lt_trans hSpos hSM
  have hgap : 2 * q.ε + 2 * M < q.R₂ ^ 2 := by
    rw [hU] at hSU'
    rw [hM]
    linarith
  refine ⟨{ L := Real.sqrt M
            depth := (q.R₂ ^ 2 - (2 * q.ε + 2 * M)) / 2
            L_pos := Real.sqrt_pos.mpr hMpos
            radius_lt := ?_
            source_lt := ?_
            depth_pos := by linarith
            support_lt := ?_ }⟩
  · have hlt : q.r ^ 2 < (Real.sqrt M) ^ 2 := by
      rw [Real.sq_sqrt hMpos.le]
      exact lt_of_le_of_lt (le_max_left _ _) hSM
    have h := sq_lt_sq.mp hlt
    rwa [abs_of_nonneg q.r_pos.le, abs_of_nonneg (Real.sqrt_nonneg M)] at h
  · rw [Real.sq_sqrt hMpos.le]
    exact lt_of_le_of_lt (le_max_right _ _) hSM
  · rw [Real.sq_sqrt hMpos.le]
    linarith

end OneChart

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ} {N : Set (CappedCylinder (U : Set P))}

/-- Checkpoint 2: the actual three-stratum compact collar scales at the SAME
original `JointRoundings`, with the original support bounds. -/
theorem joint_compact_collar_scale_input :
    @JointCompactCollarScaleInput P _ _ U g f₀ f₁ u v N := by
  intro F c η A
  have hnn : ∀ d : CutData, 0 ≤ sourceEnergy d := by
    intro d
    rw [sourceEnergy]
    have h1 : 0 ≤ d.R ^ 2 * d.s ^ 2 := by positivity
    have h2 : 0 ≤ d.e * d.s := (mul_pos d.e_pos d.s_pos).le
    linarith
  have hI : ∀ p, Nonempty (CollarScaleData (A.qI p).ε (A.qI p).r (A.qI p).R₂
      (sourceEnergy (A.cut.d (.inl p)))) := fun p =>
    compact_collar_scale_input (D := A.DI p) (η := η) (A.qI p)
      (sourceEnergy (A.cut.d (.inl p))) (hnn _) ((A.energyI p).trans_le (min_le_right _ _))
  have hB : ∀ p, Nonempty (CollarScaleData (A.qB p).ε (A.qB p).r (A.qB p).R₂
      (sourceEnergy (A.cut.d (.inr (.inl p))))) := fun p =>
    compact_collar_scale_input (D := A.DB p) (η := η) (A.qB p)
      (sourceEnergy (A.cut.d (.inr (.inl p)))) (hnn _) ((A.energyB p).trans_le (min_le_right _ _))
  have hT : ∀ p, Nonempty (CollarScaleData (A.qT p).ε (A.qT p).r (A.qT p).R₂
      (sourceEnergy (A.cut.d (.inr (.inr p))))) := fun p =>
    compact_collar_scale_input (D := A.DT p) (η := η) (A.qT p)
      (sourceEnergy (A.cut.d (.inr (.inr p)))) (hnn _) ((A.energyT p).trans_le (min_le_right _ _))
  let iD : ∀ p, CollarScaleData (A.qI p).ε (A.qI p).r (A.qI p).R₂
      (sourceEnergy (A.cut.d (.inl p))) := fun p => (hI p).some
  let bD : ∀ p, CollarScaleData (A.qB p).ε (A.qB p).r (A.qB p).R₂
      (sourceEnergy (A.cut.d (.inr (.inl p)))) := fun p => (hB p).some
  let tD : ∀ p, CollarScaleData (A.qT p).ε (A.qT p).r (A.qT p).R₂
      (sourceEnergy (A.cut.d (.inr (.inr p)))) := fun p => (hT p).some
  have hR2pos : ∀ p, 0 < (A.qI p).R₂ := fun p => by
    have h1 := (A.qI p).R₀_nonneg
    have h2 := (A.qI p).R₀_R₁
    have h3 := (A.qI p).R₁_R₂
    linarith
  have hR2posB : ∀ p, 0 < (A.qB p).R₂ := fun p => by
    have h1 := (A.qB p).R₀_nonneg
    have h2 := (A.qB p).R₀_R₁
    have h3 := (A.qB p).R₁_R₂
    linarith
  have hR2posT : ∀ p, 0 < (A.qT p).R₂ := fun p => by
    have h1 := (A.qT p).R₀_nonneg
    have h2 := (A.qT p).R₀_R₁
    have h3 := (A.qT p).R₁_R₂
    linarith
  refine ⟨{ interior := iD
            bottom := bD
            top := tD
            interior_base := ?_
            bottom_base := ?_
            top_base := ?_
            bottom_physical := ?_
            top_physical := ?_ }⟩
  · intro p
    have hs := (iD p).support_lt
    have hR := (A.boundI p).1
    have hp := hR2pos p
    have hsq : (A.qI p).R₂ ^ 2 < (handleRadius (F.interior.D p.val)) ^ 2 := by nlinarith
    linarith
  · intro p
    have hs := (bD p).support_lt
    have hR := (A.boundB p).1
    have hp := hR2posB p
    have hsq : (A.qB p).R₂ ^ 2 < (handleRadius (F.bottom.D p.val)) ^ 2 := by nlinarith
    linarith
  · intro p
    have hs := (tD p).support_lt
    have hR := (A.boundT p).1
    have hp := hR2posT p
    have hsq : (A.qT p).R₂ ^ 2 < (handleRadius (F.top.D p.val)) ^ 2 := by nlinarith
    linarith
  · intro p
    have hs := (bD p).support_lt
    have hR := (A.boundB p).2.1
    linarith
  · intro p
    have hs := (tD p).support_lt
    have hR := (A.boundT p).2.1
    linarith

end Poincare4D.ActualCompactCollarScaleContract

#print axioms Poincare4D.ActualCompactCollarScaleContract.compact_collar_scale_input
#print axioms Poincare4D.ActualCompactCollarScaleContract.joint_compact_collar_scale_input
