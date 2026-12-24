import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_ShrinkLowerSlabControl5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_SimultaneousTubeClearance5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Uniform control on an arbitrary upper half and its replacements -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Generic

variable {W_hi M_mid M₁ κ : Type}
  [TopologicalSpace W_hi] [T2Space W_hi]
  [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]

set_option maxHeartbeats 2400000 in
/-- Simultaneous positive shrinking of every tube on one actual regular half.
The returned full radius-two tube equals the scaled original tube exactly.
All radius windows are controlled by a uniform real bound, independent of
the possibly very small individual shrink ratios. -/
theorem exists_controlled_shrinkUpperHalf_5d
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (rad : W_hi → ℝ) (hrad : Continuous rad) (center : κ → ℝ)
    (K : ℝ) (hK : 0 ≤ K)
    (hH3 : ∀ j (q : ModelH3), |rad ((H.hi.h3Chart j).symm q).1 - center j| ≤ K)
    (hCol : ∀ (m : M₁) (s : unitInterval),
      |rad (H.hi.collarHiHomeo.symm (m,s)).1 - rad (H.hi.collarHiHomeo.symm (m,0)).1| ≤ K)
    (ρ : κ → ℝ) (hρ0 : ∀ j, 0 < ρ j) (hρ1 : ∀ j, ρ j ≤ 1 / 2) :
    ∃ H' : RegularUpper3Half5D W_hi M_mid M₁ κ,
      H'.hi.botEmb = H.hi.botEmb ∧
      H'.hi_r₀ = H.hi_r₀ ∧
      H'.hiBelt3 = H.hiBelt3 ∧
      (∀ (m : M₁) (s : unitInterval), 1 / 2 ≤ (s : ℝ) →
        (H'.hi.collarHiHomeo.symm (m,s)).1 = (H.hi.collarHiHomeo.symm (m,s)).1) ∧
      (∀ j, H'.hiTube j = step2ScaleTube (H.hiTube j) (ρ j) (hρ0 j) (hρ1 j)) ∧
      (∀ j (q : ModelH3), |rad ((H'.hi.h3Chart j).symm q).1 - center j| ≤ 9 * K + 4) ∧
      (∀ (m : M₁) (s : unitInterval),
        |rad (H'.hi.collarHiHomeo.symm (m,s)).1 - rad (H'.hi.collarHiHomeo.symm (m,0)).1| ≤ 9 * K + 4) ∧
      (∀ j p, |rad (H'.hi.botEmb (H'.hiTube j p)) - center j| ≤ K) := by
  obtain ⟨ε, hε, hb⟩ := exists_extendTightUpperTube_radius_bound H rad hrad center K hH3
  let H_tight := extendTightUpperTube H ε hε
  let H' := shrinkUpperHalf_5d H_tight Set.univ ρ hρ0 hρ1
  have hzone : ∀ j ∈ (Set.univ : Set κ), ∀ p : L5,
      |rad (embL5UpperHalf H_tight j (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num) p) -
        center j| ≤ 2 * K + 1 := by
    intro j _ p
    have h := embL5UpperHalf_radius_bound H_tight rad center hK j (hH3 j) (hb j) hCol
      (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num) p
    rw [max_eq_right (by linarith : K ≤ K + 1)] at h
    linarith
  obtain ⟨hshift3, hshiftC⟩ :=
    shrinkUpperHalf_5d_radius_displacement H_tight Set.univ ρ hρ0 hρ1 rad center
      (show 0 ≤ 2 * K + 1 by linarith) hzone
  have hTube : ∀ j, H'.hiTube j = step2ScaleTube (H.hiTube j) (ρ j) (hρ0 j) (hρ1 j) := by
    intro j
    funext p
    change (shrinkUpperHalf_5d H_tight Set.univ ρ hρ0 hρ1).hiTube j p = _
    rw [shrinkUpperHalf_5d_hiTube_mem H_tight Set.univ ρ hρ0 hρ1 (mem_univ j)]
    let v : Metric.closedBall (0 : Euc 2) 2 := ⟨ρ j • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hρ0 j)]
      nlinarith [hρ1 j, mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]⟩
    have hv : ‖v.1‖ ≤ 1 := by
      change ‖ρ j • p.2.1‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρ0 j)]
      nlinarith [hρ1 j, mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]
    change H_tight.hiTube j (p.1, v) = H.hiTube j (p.1, v)
    exact extendTightUpperTube_hiTube_of_le_one H ε hε j (p.1,v) hv
  refine ⟨H', rfl, rfl, rfl, ?_, hTube, ?_, ?_, ?_⟩
  · intro m s hs
    exact shrinkUpperHalf_5d_collarHi_high H_tight Set.univ ρ hρ0 hρ1 m s hs
  · intro j q
    have hs := hshift3 j q
    change |rad ((H'.hi.h3Chart j).symm q).1 - rad ((H.hi.h3Chart j).symm q).1| ≤
      2 * (2 * K + 1) at hs
    have hh := hH3 j q
    rw [abs_le] at hs hh ⊢
    constructor <;> linarith
  · intro m s
    have hs := hshiftC m s
    have h0 := hshiftC m 0
    change |rad (H'.hi.collarHiHomeo.symm (m,s)).1 - rad (H.hi.collarHiHomeo.symm (m,s)).1| ≤
      2 * (2 * K + 1) at hs
    change |rad (H'.hi.collarHiHomeo.symm (m,0)).1 - rad (H.hi.collarHiHomeo.symm (m,0)).1| ≤
      2 * (2 * K + 1) at h0
    have hh := hCol m s
    rw [abs_le] at hs h0 hh ⊢
    constructor <;> linarith
  · intro j p
    change |rad (H.hi.botEmb (H'.hiTube j p)) - center j| ≤ K
    rw [hTube j]
    let v : Metric.closedBall (0 : Euc 2) 2 := ⟨ρ j • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hρ0 j)]
      nlinarith [hρ1 j, mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]⟩
    have hv : ‖v.1‖ ≤ 1 := by
      change ‖ρ j • p.2.1‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρ0 j)]
      nlinarith [hρ1 j, mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]
    change |rad (H.hi.botEmb (H.hiTube j (p.1,v))) - center j| ≤ K
    rw [hiTube_eq_attach3_of_le_one H j (p.1,v) hv, H.hi.botEmb_attach3]
    exact hH3 j _

end Generic

section Regular

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
  {Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ}
  {M_mid M₁ : Type}
  [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
  {c₂ c₃ : ℕ → ℕ}
  {R : Regular23HandleCobordism5D (CappedCylinder U) P M_mid M₁
    (Σ n : ℕ, Fin (c₂ n)) (Σ n : ℕ, Fin (c₃ n))}

/-- Transfer a real control bound on an arbitrary replacement upper half to the
integer slab bound required by the full regular cobordism interface. -/
def regular23SlabControl_replaceUpperHalf_of_bounds
    (ctrl : Regular23SlabControl5D Wctrl R)
    (H : RegularUpper3Half5D R.C.upper M_mid M₁ (Σ n : ℕ, Fin (c₃ n)))
    (hbot : H.hi.botEmb = R.hi.botEmb)
    (K : ℝ)
    (hH3 : ∀ j (q : ModelH3), |(Wctrl.r ((H.hi.h3Chart j).symm q).1.1).1 - (j.1 : ℝ)| ≤ K)
    (hCol : ∀ (m : M₁) (s : unitInterval),
      |(Wctrl.r (H.hi.collarHiHomeo.symm (m,s)).1.1).1 -
        (Wctrl.r (H.hi.collarHiHomeo.symm (m,0)).1.1).1| ≤ K) :
    Regular23SlabControl5D Wctrl (R.replaceUpperHalf H hbot) := by
  let K' := max ctrl.K ⌈K⌉₊
  have hOld : (ctrl.K : ℝ) ≤ (K' : ℝ) := by exact_mod_cast (le_max_left ctrl.K ⌈K⌉₊)
  have hNew : K ≤ (K' : ℝ) := (Nat.le_ceil K).trans (by exact_mod_cast (le_max_right ctrl.K ⌈K⌉₊))
  exact
    { K := K'
      bot_eq := ctrl.bot_eq
      collarLo_ctrl := fun x t => (ctrl.collarLo_ctrl x t).trans hOld
      h2_ctrl := fun i q => (ctrl.h2_ctrl i q).trans hOld
      collarMid_ctrl := fun m t => (ctrl.collarMid_ctrl m t).trans hOld
      h3_ctrl := fun j q => (hH3 j q).trans hNew
      collarHi_ctrl := fun m s => (hCol m s).trans hNew }

/-- Transfer a real bound on an arbitrary replacement of the dual lower half.
Fixing its high collar fixes the actual marked bottom, and the new lower collar
is controlled by twice its dual oscillation bound. -/
def regular23SlabControl_replaceLowerHalf_of_bounds
    (ctrl : Regular23SlabControl5D Wctrl R)
    (H : RegularUpper3Half5D R.C.lower M_mid P (Σ n : ℕ, Fin (c₂ n)))
    (hbot : H.hi.botEmb = R.lo.topEmb)
    (K : ℝ) (hK : 0 ≤ K)
    (hH3 : ∀ i (q : ModelH3), |(Wctrl.r ((H.hi.h3Chart i).symm q).1.1).1 - (i.1 : ℝ)| ≤ K)
    (hCol : ∀ (x : P) (s : unitInterval),
      |(Wctrl.r (H.hi.collarHiHomeo.symm (x,s)).1.1).1 -
        (Wctrl.r (H.hi.collarHiHomeo.symm (x,0)).1.1).1| ≤ K)
    (hHigh : ∀ (x : P) (s : unitInterval), 1 / 2 ≤ (s : ℝ) →
      (H.hi.collarHiHomeo.symm (x,s)).1 =
        (R.toDualLowerHalf.hi.collarHiHomeo.symm (x,s)).1) :
    Regular23SlabControl5D Wctrl (R.replaceLowerHalf H hbot) := by
  let K' := max ctrl.K ⌈2 * K⌉₊
  have hOld : (ctrl.K : ℝ) ≤ (K' : ℝ) := by exact_mod_cast (le_max_left ctrl.K ⌈2 * K⌉₊)
  have hNew : 2 * K ≤ (K' : ℝ) :=
    (Nat.le_ceil (2 * K)).trans (by exact_mod_cast (le_max_right ctrl.K ⌈2 * K⌉₊))
  have hTop : ∀ x : P, (H.hi.collarHiHomeo.symm (x, (1 : unitInterval))).1.1 = cappedBottom U x := by
    intro x
    have hb := hHigh x 1 (by norm_num)
    change (H.hi.collarHiHomeo.symm (x,1)).1 =
      (R.lo.collarLoHomeo.symm (x, flipIcc013.symm (1 : unitInterval))).1 at hb
    have hf : flipIcc013.symm (1 : unitInterval) = ⟨0, le_rfl, by norm_num⟩ := by
      apply Subtype.ext
      change (1 - (1 : ℝ)) / 3 = 0
      norm_num
    rw [hb, hf]
    exact ctrl.bot_eq x
  refine
    { K := K'
      bot_eq := ?_
      collarLo_ctrl := ?_
      h2_ctrl := ?_
      collarMid_ctrl := ?_
      h3_ctrl := fun j q => (ctrl.h3_ctrl j q).trans hOld
      collarHi_ctrl := fun m s => (ctrl.collarHi_ctrl m s).trans hOld }
  · intro x
    change (H.hi.collarHiHomeo.symm (x, flipIcc013 ⟨0, le_rfl, by norm_num⟩)).1.1 = cappedBottom U x
    have hf : flipIcc013 ⟨0, le_rfl, by norm_num⟩ = (1 : unitInterval) := by
      apply Subtype.ext
      change 1 - 3 * (0 : ℝ) = 1
      norm_num
    rw [hf]
    exact hTop x
  · intro x t
    change |(Wctrl.r (H.hi.collarHiHomeo.symm (x, flipIcc013 t)).1.1).1 -
      (Wctrl.r (cappedBottom U x)).1| ≤ (K' : ℝ)
    rw [← hTop x]
    have hs := hCol x (flipIcc013 t)
    have h1 := hCol x 1
    rw [abs_le] at hs h1 ⊢
    constructor <;> linarith
  · intro i q
    change |(Wctrl.r ((H.hi.h3Chart i).symm (modelH2EquivModelH3R (H.hi_r₀_pos i) q)).1.1).1 -
      (i.1 : ℝ)| ≤ (K' : ℝ)
    exact (hH3 i _).trans (by linarith)
  · intro m t
    change |(Wctrl.r (R.C.collarHomeo.symm (m,t)).1).1 -
      (Wctrl.r (H.hi.botEmb m).1).1| ≤ (K' : ℝ)
    rw [hbot]
    exact (ctrl.collarMid_ctrl m t).trans hOld

end Regular

#print axioms exists_controlled_shrinkUpperHalf_5d
#print axioms regular23SlabControl_replaceUpperHalf_of_bounds
#print axioms regular23SlabControl_replaceLowerHalf_of_bounds

end Poincare4DModern.Outer
