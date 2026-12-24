import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_FingerMoveDuals5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The slab control of the reindexed regular 2/3-cobordism survives an
upper-half isotopy when its upper bottom-collar twist is uniformly controlled
in the ORIGINAL cobordism radius. The bound grows from K to K + 2L. This is
not an existence theorem for controlled ambient isotopies: displacement over
the entire upper collar is an additional geometric premise. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace

/-- Transport the slab-control certificate through the upper-half twist and
the same reindexing. The control premise is on the upper-half homeomorphism,
not merely its restriction to the middle level. No smoothness or
transversality assumptions on the terminal isotopy are needed for this
control calculation. -/
def BKKPR20Step2Data5D.isotopyUpperHalfSlabControl
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}
    {Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ}
    {M_mid : Type} [MetricSpace M_mid] [ChartedSpace Euc4 M_mid]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid] {orient : SmoothOrientation4D M_mid}
    (A : BKKPR20Step2Data5D hU Wctrl orient)
    (F : GlobalIsotopy M_mid) (L : ℕ)
    (hΨ : ∀ y : A.R.C.upper,
      |(Wctrl.r (upperCollarTwistHomeo A.R.U_bot F.symm y).1).1 -
        (Wctrl.r y.1).1| ≤ (L : ℝ)) :
    Regular23SlabControl5D Wctrl
      (reindexRegular23Cobordism5D (A.R.isotopyUpperHalf F) A.eι A.eκ) := by
  let Ψ := upperCollarTwistHomeo A.R.U_bot F.symm
  have hback : ∀ y : A.R.C.upper,
      |(Wctrl.r (Ψ.symm y).1).1 - (Wctrl.r y.1).1| ≤ (L : ℝ) := by
    intro y
    have hh := hΨ (Ψ.symm y)
    change |(Wctrl.r (Ψ (Ψ.symm y)).1).1 - (Wctrl.r (Ψ.symm y).1).1| ≤ (L : ℝ) at hh
    rw [Ψ.apply_symm_apply, abs_sub_comm] at hh
    exact hh
  have hK_le : (A.ctrl.K : ℝ) ≤ ((A.ctrl.K + 2 * L : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) L]
  refine
    { K := A.ctrl.K + 2 * L
      bot_eq := A.ctrl.bot_eq
      collarLo_ctrl := fun x t => (A.ctrl.collarLo_ctrl x t).trans hK_le
      h2_ctrl := fun i q => (A.ctrl.h2_ctrl i q).trans hK_le
      collarMid_ctrl := fun m t => (A.ctrl.collarMid_ctrl m t).trans hK_le
      h3_ctrl := ?_
      collarHi_ctrl := ?_ }
  · intro j q
    let y : A.R.C.upper := ((A.R.hi.h3Chart (A.eκ j)).symm q).1
    change |(Wctrl.r (Ψ.symm y).1).1 - (j.1 : ℝ)| ≤ ((A.ctrl.K + 2 * L : ℕ) : ℝ)
    have hold := A.ctrl.h3_ctrl j q
    change |(Wctrl.r y.1).1 - (j.1 : ℝ)| ≤ (A.ctrl.K : ℝ) at hold
    calc
      _ ≤ |(Wctrl.r (Ψ.symm y).1).1 - (Wctrl.r y.1).1| +
            |(Wctrl.r y.1).1 - (j.1 : ℝ)| := abs_sub_le _ _ _
      _ ≤ (L : ℝ) + (A.ctrl.K : ℝ) := add_le_add (hback y) hold
      _ ≤ _ := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) L]
  · intro m₁ s
    let y : A.R.C.upper := (A.R.hi.collarHiHomeo.symm (m₁, s)).1
    let z : A.R.C.upper := (A.R.hi.collarHiHomeo.symm (m₁, 0)).1
    change |(Wctrl.r (Ψ.symm y).1).1 - (Wctrl.r (Ψ.symm z).1).1| ≤
      ((A.ctrl.K + 2 * L : ℕ) : ℝ)
    have hold := A.ctrl.collarHi_ctrl m₁ s
    change |(Wctrl.r y.1).1 - (Wctrl.r z.1).1| ≤ (A.ctrl.K : ℝ) at hold
    have hz := hback z
    rw [abs_sub_comm] at hz
    calc
      _ ≤ |(Wctrl.r (Ψ.symm y).1).1 - (Wctrl.r y.1).1| +
          |(Wctrl.r y.1).1 - (Wctrl.r (Ψ.symm z).1).1| := abs_sub_le _ _ _
      _ ≤ |(Wctrl.r (Ψ.symm y).1).1 - (Wctrl.r y.1).1| +
          (|(Wctrl.r y.1).1 - (Wctrl.r z.1).1| +
           |(Wctrl.r z.1).1 - (Wctrl.r (Ψ.symm z).1).1|) :=
            add_le_add_right (abs_sub_le _ _ _) _
      _ ≤ (L : ℝ) + ((A.ctrl.K : ℝ) + (L : ℝ)) :=
            add_le_add (hback y) (add_le_add hold hz)
      _ = _ := by push_cast; ring

#print axioms BKKPR20Step2Data5D.isotopyUpperHalfSlabControl

end Poincare4DModern.Outer
