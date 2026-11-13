import PCJTransfer3
import Lean
noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas
theorem pcj_strip_reuse4 (negative j : Bool) (lam : ℝ → ℝ) (η : ℝ) (q : ℂ × ℂ)
    (hW : 0 < regDepth lam (-q.1.im) q.2) (v : ℂ × ℂ) :
    pcjStripD2 (2 * jRL negative) j (pcjConeY2 j lam q) (pcjDepthT2 lam q) (pcjCutoffT2 j lam η q) v =
      pcjLocalD2 negative j (pcjCutoffT2 j lam η q) v +
      (1 - Real.smoothTransition (pcjConeY2 j lam q)) •
        (mB j v - pcjLocalD2 negative j (pcjCutoffT2 j lam η q) v) +
      (-(stD (pcjConeY2 j lam q) / regDepth lam (-q.1.im) q.2) *
        (2 * jSide j * v.1.re + pcjConeY2 j lam q * pcjDepthT2 lam q * v.1.im)) •
      (((⟨jSide j * (2 * jRL negative - 3 / 2) * (q.1.re - jTau j) + regDepth lam (-q.1.im) q.2, 0⟩ : ℂ), 0) : ℂ × ℂ) := by
  run_tac do
    let n := Lean.mkPrivateNameCore `PCJTransfer3 `Poincare4D.ParentCollarLead.pcj_strip_formula3
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n) $(Lean.mkIdent `negative) $(Lean.mkIdent `j) $(Lean.mkIdent `lam) $(Lean.mkIdent `η) $(Lean.mkIdent `q) $(Lean.mkIdent `hW) $(Lean.mkIdent `v)))
end Poincare4D.ParentCollarLead
