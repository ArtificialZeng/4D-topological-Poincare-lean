import PCA2ConeFar10
import PCA2InjFinal

noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.ParentCollarLead.PCA2

/-- Public reuse of the accepted finite noncore case assembly. No core case is assumed. -/
theorem noncore_fundamental_inj (hγ : OutsideGammaInjective) {n : ℕ} {sign : Fin n → Bool}
    {k : Fin n} {ε₀ : ℝ} (T : PreparedTube sign k ε₀) (N : ℕ) (hL : ConeLocalRemainingCase T N)
    (q r : ℂ × ℂ) (hq : ParentCond T q) (hr : ParentCond T r)
    (hc : ¬CoreCond sign k q) (hc' : ¬CoreCond sign k r)
    (ht : 0 ≤ q.1.re ∧ q.1.re < 1) (ht' : 0 ≤ r.1.re ∧ r.1.re < 1)
    (he : pieceMap T.coordinates N q = pieceMap T.coordinates N r) : q = r := by
  have hF := coneFarOutsideCase_holds T N
  have hO := outsideDiagonal_of_gamma hγ T N
  run_tac
    let id := Lean.mkIdent ((Lean.Name.num `_private.PCA2InjFinal 0) ++
      `Poincare4D.ParentCollarLead.PCA2.noncore_ordered_inj)
    let h := Lean.mkIdent `hordered
    Lean.withEnv ((← Lean.getEnv).setExporting false) do
      Lean.Elab.Tactic.evalTactic (← `(tactic| have $h := @$id))
  by_cases horder : q.1.re ≤ r.1.re
  · exact hordered T N hL hF hO q r hq hr hc hc' ht ht' horder he
  · exact (hordered T N hL hF hO r q hr hq hc' hc ht' ht (le_of_not_ge horder) he.symm).symm

end Poincare4D.ParentCollarLead.PCA2
