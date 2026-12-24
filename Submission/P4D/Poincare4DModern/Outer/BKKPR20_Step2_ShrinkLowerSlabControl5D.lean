import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_ShrinkSlabControl5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_TightTubeExtension5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Dual lower-handle control and tight extension of the actual regular 2/3 cobordism -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold

section Regular23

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

/-- The old lower collar control gives twice the old constant on the
upside-down collar, now measured from its inner seam instead of the bottom. -/
lemma regular23_dualLowerHalf_collar_ctrl
    (ctrl : Regular23SlabControl5D Wctrl R) (x : P) (s : unitInterval) :
    |(Wctrl.r (R.toDualLowerHalf.hi.collarHiHomeo.symm (x, s)).1.1).1 -
      (Wctrl.r (R.toDualLowerHalf.hi.collarHiHomeo.symm (x, 0)).1.1).1| ≤ 2 * (ctrl.K : ℝ) := by
  change |(Wctrl.r (R.lo.collarLoHomeo.symm (x, flipIcc013.symm s)).1.1).1 -
      (Wctrl.r (R.lo.collarLoHomeo.symm (x, flipIcc013.symm 0)).1.1).1| ≤ _
  have h₁ := ctrl.collarLo_ctrl x (flipIcc013.symm s)
  have h₂ := ctrl.collarLo_ctrl x (flipIcc013.symm 0)
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

/-- Lower handle chart control viewed in the dual model coordinates. -/
lemma regular23_dualLowerHalf_h3_ctrl
    (ctrl : Regular23SlabControl5D Wctrl R) (i : Σ n : ℕ, Fin (c₂ n)) (q : ModelH3) :
    |(Wctrl.r ((R.toDualLowerHalf.hi.h3Chart i).symm q).1.1).1 - (i.1 : ℝ)| ≤ (ctrl.K : ℝ) := by
  change |(Wctrl.r ((R.lo.h2Chart i).symm
      ((modelH2EquivModelH3R (R.lo_r₀_pos i)).symm q)).1.1).1 - (i.1 : ℝ)| ≤ _
  exact ctrl.h2_ctrl i _

set_option maxHeartbeats 2400000 in
/-- Lower shrinking transfers the slab bounds and fixes the actual bottom marking.
The upper half and middle collar are unchanged. -/
def regular23SlabControl_shrinkLower2Handles_5d
    (ctrl : Regular23SlabControl5D Wctrl R)
    (S_idx : Set (Σ n : ℕ, Fin (c₂ n)))
    (ρ : (Σ n : ℕ, Fin (c₂ n)) → ℝ)
    (hρ0 : ∀ i, 0 < ρ i) (hρ1 : ∀ i, ρ i ≤ 1 / 2)
    (K_T : ℕ)
    (hTube : ∀ i ∈ S_idx, ∀ q,
      |(Wctrl.r (R.lo.topEmb (R.loTube i q)).1).1 - (i.1 : ℝ)| ≤ (K_T : ℝ)) :
    Regular23SlabControl5D Wctrl (shrinkLower2Handles_5d R S_idx ρ hρ0 hρ1) := by
  let H := R.toDualLowerHalf
  let H' := shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1
  let L : ℕ := max ctrl.K K_T + 2 * ctrl.K
  let K' : ℕ := ctrl.K + 2 * L
  let rad : R.C.lower → ℝ := fun w => (Wctrl.r w.1).1
  let center : (Σ n : ℕ, Fin (c₂ n)) → ℝ := fun i => (i.1 : ℝ)
  have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have hzone : ∀ i ∈ S_idx, ∀ p : L5,
      |rad (embL5UpperHalf H i (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num) p) -
        center i| ≤ (L : ℝ) := by
    intro i hi p
    have ht : ∀ q, |rad (H.hi.botEmb (H.hiTube i q)) - center i| ≤ (K_T : ℝ) :=
      fun q => hTube i hi (q.2, q.1)
    have hh := embL5UpperHalf_radius_bound H rad center
      (show 0 ≤ 2 * (ctrl.K : ℝ) by positivity) i
      (regular23_dualLowerHalf_h3_ctrl ctrl i) ht (regular23_dualLowerHalf_collar_ctrl ctrl)
      (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num) p
    simpa only [L, Nat.cast_add, Nat.cast_max, Nat.cast_mul, Nat.cast_ofNat] using hh
  obtain ⟨hshift3, hshiftC⟩ :=
    shrinkUpperHalf_5d_radius_displacement H S_idx ρ hρ0 hρ1 rad center hL hzone
  have hKle : (ctrl.K : ℝ) ≤ (K' : ℝ) := by
    dsimp only [K']; push_cast; linarith
  refine
    { K := K'
      bot_eq := fun x => (congrArg Subtype.val
        (shrinkLower2Handles_5d_collarLo_zero R S_idx ρ hρ0 hρ1 x)).trans (ctrl.bot_eq x)
      collarLo_ctrl := ?_
      h2_ctrl := ?_
      collarMid_ctrl := fun m t => (ctrl.collarMid_ctrl m t).trans hKle
      h3_ctrl := fun j q => (ctrl.h3_ctrl j q).trans hKle
      collarHi_ctrl := fun m s => (ctrl.collarHi_ctrl m s).trans hKle }
  · intro x t
    have hs := hshiftC x (flipIcc013 t)
    change |rad (H'.hi.collarHiHomeo.symm (x, flipIcc013 t)).1 -
      rad (R.lo.collarLoHomeo.symm (x, flipIcc013.symm (flipIcc013 t))).1| ≤ 2 * (L : ℝ) at hs
    rw [flipIcc013.symm_apply_apply] at hs
    have hb := ctrl.collarLo_ctrl x t
    change |rad (R.lo.collarLoHomeo.symm (x, t)).1 - (Wctrl.r (cappedBottom U x)).1| ≤ (ctrl.K : ℝ) at hb
    change |rad (H'.hi.collarHiHomeo.symm (x, flipIcc013 t)).1 - (Wctrl.r (cappedBottom U x)).1| ≤ (K' : ℝ)
    rw [abs_le] at hs hb ⊢
    dsimp only [K']; push_cast
    constructor <;> linarith
  · intro i q
    let e := modelH2EquivModelH3R (R.lo_r₀_pos i)
    have hs := hshift3 i (e q)
    change |rad ((H'.hi.h3Chart i).symm (e q)).1 -
      rad ((R.lo.h2Chart i).symm (e.symm (e q))).1| ≤ 2 * (L : ℝ) at hs
    rw [e.symm_apply_apply] at hs
    have hb := ctrl.h2_ctrl i q
    change |rad ((R.lo.h2Chart i).symm q).1 - center i| ≤ (ctrl.K : ℝ) at hb
    change |rad ((H'.hi.h3Chart i).symm (e q)).1 - center i| ≤ (K' : ℝ)
    rw [abs_le] at hs hb ⊢
    dsimp only [K']; push_cast
    constructor <;> linarith

end Regular23

section TightRegular

variable {W M₀ M_mid M₁ ι κ : Type*}
  [TopologicalSpace W] [T2Space W]
  [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
  [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]

/-- Tighten only the lower tube extension. The actual lower half is definitionally
unchanged, rather than transformed twice by duality. -/
def extendTightLower2Handles_5d
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (ε : ι → unitInterval) (hε : ∀ i, 0 < (ε i).1) :
    Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ :=
  let H := extendTightUpperTube R.toDualLowerHalf ε hε
  { R with
    loTube := fun i p => H.hiTube i (p.2, p.1)
    continuous_loTube := fun i => (H.continuous_hiTube i).comp (continuous_snd.prodMk continuous_fst)
    injective_loTube := fun i p₁ p₂ h => by
      have hh := H.injective_hiTube i h
      exact Prod.ext (Prod.mk.inj hh).2 (Prod.mk.inj hh).1
    disjoint_loTube := fun i₁ i₂ hne => (H.disjoint_hiTube hne).mono
      (by rintro _ ⟨p, rfl⟩; exact ⟨(p.2, p.1), rfl⟩)
      (by rintro _ ⟨p, rfl⟩; exact ⟨(p.2, p.1), rfl⟩)
    locallyFinite_loTube := H.locallyFinite_hiTube.subset
      (fun i => by rintro _ ⟨p, rfl⟩; exact ⟨(p.2, p.1), rfl⟩)
    loBelt_eq_loTube := fun i q => by
      rw [R.loBelt_eq_loTube i q]
      let p : Metric.closedBall (0 : Euc 2) 2 × unitSphere 3 :=
        (⟨(modelH2ToDiskCap (R.lo_r₀_pos i) ⟨q.1, q.2.1⟩).1.1, by
          have h1 : ‖(modelH2ToDiskCap (R.lo_r₀_pos i) ⟨q.1, q.2.1⟩).1.1‖ ≤ 1 :=
            mem_closedBall_zero_iff.mp (modelH2ToDiskCap (R.lo_r₀_pos i) ⟨q.1, q.2.1⟩).1.2
          rw [mem_closedBall_zero_iff]; linarith⟩,
         ⟨(modelH2ToDiskCap (R.lo_r₀_pos i) ⟨q.1, q.2.1⟩).2.1,
          (modelH2ToDiskCap_mem_ModelBelt2 (R.lo_r₀_pos i) ⟨q.1, q.2.1⟩).mpr q.2⟩)
      have hw : ‖p.1.1‖ ≤ 1 :=
        mem_closedBall_zero_iff.mp (modelH2ToDiskCap (R.lo_r₀_pos i) ⟨q.1, q.2.1⟩).1.2
      change R.loTube i p = H.hiTube i (p.2, p.1)
      exact (extendTightUpperTube_hiTube_of_le_one R.toDualLowerHalf ε hε i (p.2, p.1) hw).symm }

/-- The upper tube extension changes without moving the actual upper half. -/
def extendTightUpper3Handles_5d
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (ε : κ → unitInterval) (hε : ∀ j, 0 < (ε j).1) :
    Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ :=
  R.replaceUpperHalf (extendTightUpperTube R.toUpperHalf ε hε) rfl

lemma extendTightLower2Handles_5d_loTube_of_le_one
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (ε : ι → unitInterval) (hε : ∀ i, 0 < (ε i).1)
    (i : ι) (p : Metric.closedBall (0 : Euc 2) 2 × unitSphere 3) (hp : ‖p.1.1‖ ≤ 1) :
    (extendTightLower2Handles_5d R ε hε).loTube i p = R.loTube i p :=
  extendTightUpperTube_hiTube_of_le_one R.toDualLowerHalf ε hε i (p.2, p.1) hp

lemma extendTightUpper3Handles_5d_hiTube_of_le_one
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (ε : κ → unitInterval) (hε : ∀ j, 0 < (ε j).1)
    (j : κ) (p : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) (hp : ‖p.2.1‖ ≤ 1) :
    (extendTightUpper3Handles_5d R ε hε).hiTube j p = R.hiTube j p :=
  extendTightUpperTube_hiTube_of_le_one R.toUpperHalf ε hε j p hp

end TightRegular

section TightCtrl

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

/-- Tightening the extension changes none of the geometry measured by slab control. -/
def regular23SlabControl_extendTightLower2Handles_5d
    (ctrl : Regular23SlabControl5D Wctrl R)
    (ε : (Σ n : ℕ, Fin (c₂ n)) → unitInterval) (hε : ∀ i, 0 < (ε i).1) :
    Regular23SlabControl5D Wctrl (extendTightLower2Handles_5d R ε hε) where
  K := ctrl.K
  bot_eq := ctrl.bot_eq
  collarLo_ctrl := ctrl.collarLo_ctrl
  h2_ctrl := ctrl.h2_ctrl
  collarMid_ctrl := ctrl.collarMid_ctrl
  h3_ctrl := ctrl.h3_ctrl
  collarHi_ctrl := ctrl.collarHi_ctrl

def regular23SlabControl_extendTightUpper3Handles_5d
    (ctrl : Regular23SlabControl5D Wctrl R)
    (ε : (Σ n : ℕ, Fin (c₃ n)) → unitInterval) (hε : ∀ j, 0 < (ε j).1) :
    Regular23SlabControl5D Wctrl (extendTightUpper3Handles_5d R ε hε) where
  K := ctrl.K
  bot_eq := ctrl.bot_eq
  collarLo_ctrl := ctrl.collarLo_ctrl
  h2_ctrl := ctrl.h2_ctrl
  collarMid_ctrl := ctrl.collarMid_ctrl
  h3_ctrl := ctrl.h3_ctrl
  collarHi_ctrl := ctrl.collarHi_ctrl

/-- Every slab-controlled regular cobordism has tight lower tube extensions,
with the full tube bound one more than the original handle constant. -/
theorem exists_extendTightLower2Handles_radius_bound
    (ctrl : Regular23SlabControl5D Wctrl R) :
    ∃ (ε : (Σ n : ℕ, Fin (c₂ n)) → unitInterval) (hε : ∀ i, 0 < (ε i).1),
      ∀ i p,
        |(Wctrl.r ((extendTightLower2Handles_5d R ε hε).lo.topEmb
          ((extendTightLower2Handles_5d R ε hε).loTube i p)).1).1 - (i.1 : ℝ)| ≤ (ctrl.K : ℝ) + 1 := by
  have hrad : Continuous (fun w : R.C.lower => (Wctrl.r w.1).1) :=
    continuous_subtype_val.comp (Wctrl.continuous_r.comp continuous_subtype_val)
  obtain ⟨ε, hε, hb⟩ := exists_extendTightUpperTube_radius_bound R.toDualLowerHalf
    (fun w : R.C.lower => (Wctrl.r w.1).1) hrad (fun i => (i.1 : ℝ))
    (ctrl.K : ℝ) (regular23_dualLowerHalf_h3_ctrl ctrl)
  exact ⟨ε, hε, fun i p => hb i (p.2, p.1)⟩

theorem exists_extendTightUpper3Handles_radius_bound
    (ctrl : Regular23SlabControl5D Wctrl R) :
    ∃ (ε : (Σ n : ℕ, Fin (c₃ n)) → unitInterval) (hε : ∀ j, 0 < (ε j).1),
      ∀ j p,
        |(Wctrl.r ((extendTightUpper3Handles_5d R ε hε).hi.botEmb
          ((extendTightUpper3Handles_5d R ε hε).hiTube j p)).1).1 - (j.1 : ℝ)| ≤ (ctrl.K : ℝ) + 1 := by
  have hrad : Continuous (fun w : R.C.upper => (Wctrl.r w.1).1) :=
    continuous_subtype_val.comp (Wctrl.continuous_r.comp continuous_subtype_val)
  exact exists_extendTightUpperTube_radius_bound R.toUpperHalf
    (fun w : R.C.upper => (Wctrl.r w.1).1) hrad (fun j => (j.1 : ℝ))
    (ctrl.K : ℝ) ctrl.h3_ctrl

end TightCtrl

#print axioms regular23SlabControl_shrinkLower2Handles_5d
#print axioms regular23SlabControl_extendTightLower2Handles_5d
#print axioms regular23SlabControl_extendTightUpper3Handles_5d
#print axioms exists_extendTightLower2Handles_radius_bound
#print axioms exists_extendTightUpper3Handles_radius_bound

end Poincare4DModern.Outer
