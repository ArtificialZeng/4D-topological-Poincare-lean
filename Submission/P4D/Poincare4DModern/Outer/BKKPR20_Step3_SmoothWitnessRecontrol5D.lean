import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_PreparedSmoothGeometryResidual5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Recontrol the actual same geometric collar and prepared smooth neck
witness. Only diameter certificates depend on the control function and
DET scale; the annular geometry and algebraic intersection data stay fixed. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold

section Recontrol

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r₀ r : M → HalfLine} {δ₀ δ : ControlRadius} {ι κ χ : Type}
  {belt : ι → AnnularCInfFramedSphere M ∅} {att : κ → AnnularCInfFramedSphere M ∅}
  {perm : ι ≃ κ} {p : ι → M} {pairX : χ → ι} {pairY : χ → κ}

/-- The identical thick Whitney collar at a different control scale. -/
def SmoothOuterCollarSystem.recontrol_step3
    (C : SmoothOuterCollarSystem r₀ δ₀ ι κ χ belt att perm p pairX pairY)
    (hsmall : ∀ k, HasControlDiameter r (chainControlRadius δ 4 (by omega))
      (C.φ k '' whitneyModelOuterThickOpen)) :
    SmoothOuterCollarSystem r δ ι κ χ belt att perm p pairX pairY where
  φ := C.φ
  φ_sm := C.φ_sm
  φ_open := C.φ_open
  φ_bij := C.φ_bij
  φ_pw := C.φ_pw
  φ_lf := C.φ_lf
  φ_small := hsmall
  φ_disj_p := C.φ_disj_p
  φ_A_thick := C.φ_A_thick
  φ_B_thick := C.φ_B_thick
  φ_otherA_thick := C.φ_otherA_thick
  φ_otherB_thick := C.φ_otherB_thick
  excess_cover := C.excess_cover

lemma SmoothOuterCollarSystem.recontrol_step3_φ
    (C : SmoothOuterCollarSystem r₀ δ₀ ι κ χ belt att perm p pairX pairY)
    (hsmall : ∀ k, HasControlDiameter r (chainControlRadius δ 4 (by omega))
      (C.φ k '' whitneyModelOuterThickOpen)) :
    (C.recontrol_step3 hsmall).φ = C.φ := rfl

variable {orient : SmoothOrientation4D M}
  (C : SmoothOuterCollarSystem r₀ (step3CollarRadius δ₀) ι κ χ belt att perm p pairX pairY)
  (S₀ : AnnularSphereCollarDualSystem r₀ (step3CollarRadius δ₀) (ι ⊕ κ) χ)
  (S : AnnularSphereCollarDualSystem r (step3CollarRadius δ) (ι ⊕ κ) χ)
  (hC : ∀ k, HasControlDiameter r (chainControlRadius (step3CollarRadius δ) 4 (by omega))
      (C.φ k '' whitneyModelOuterThickOpen))

/-- Recontrol the selected disc and Clifford sphere input without changing a
single map, assuming only equality of the underlying big obstacle set. -/
def Step3PreparedNeckInput5D.recontrol_step3
    (I : Step3PreparedNeckInput5D orient C S₀)
    (hObs : S.ObsAll = S₀.ObsAll)
    (hdisc : ∀ k, HasControlDiameter r δ (Set.range (I.discCInf k).framing))
    (hL : ∀ k, HasControlDiameter r (chainControlRadius δ 4 (by omega))
      (Set.range (I.L k).framing)) :
    Step3PreparedNeckInput5D orient (C.recontrol_step3 hC) S where
  discCInf := I.discCInf
  L := I.L
  H_L := I.H_L
  disc_small := hdisc
  disc_bij := I.disc_bij
  disc_dp_open := I.disc_dp_open
  disc_fin_dp := I.disc_fin_dp
  disc_disj_ne := I.disc_disj_ne
  disc_int_disj := I.disc_int_disj
  disc_core_ext := I.disc_core_ext
  disc_core_col := I.disc_core_col
  disc_avoid_big := fun k u hu => hObs.symm ▸ I.disc_avoid_big k u hu
  L_sub_big := I.L_sub_big
  L_sub_thick := I.L_sub_thick
  L_small := hL
  L_inj := I.L_inj
  L_bij := I.L_bij
  L_mid_KW := I.L_mid_KW
  L_disj_bdy := I.L_disj_bdy
  L_pw := I.L_pw
  L_disc_diag := I.L_disc_diag
  L_disc_off := I.L_disc_off
  HL_bdy := I.HL_bdy

/-- Recontrol the entire selected smooth neck witness. The geometric
certificate (the G family, both ψ maps, the attached neck cores and all
intersection witnesses) is unchanged. -/
def Step3PreparedSmoothNeckWitness5D.recontrol_step3
    (W : Step3PreparedSmoothNeckWitness5D orient C S₀)
    (hObs : S.ObsAll = S₀.ObsAll)
    (hdisc : ∀ k, HasControlDiameter r δ (Set.range (W.I.discCInf k).framing))
    (hL : ∀ k, HasControlDiameter r (chainControlRadius δ 4 (by omega))
      (Set.range (W.I.L k).framing))
    (hD : ∀ k, HasControlDiameter r δ (Set.range (W.F.N k).toAnnularCInfFramedSphere.framing)) :
    Step3PreparedSmoothNeckWitness5D orient (C.recontrol_step3 hC) S where
  I := W.I.recontrol_step3 C S₀ S hC hObs hdisc hL
  F := { W.F with D_small := hD }

end Recontrol

#print axioms SmoothOuterCollarSystem.recontrol_step3
#print axioms Step3PreparedNeckInput5D.recontrol_step3
#print axioms Step3PreparedSmoothNeckWitness5D.recontrol_step3

end Poincare4DModern.Outer
