import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ActiveAxisSourceGerms4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The new clean active widths and exact raw core germ agreement imply
precisely the old Whitney collar strip equations for the rebased
current arc system at its new positive model width. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ δ' : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ} (D : Stage3MixedWhitneyArcs S)
  (V : Stage2BalancedDETData P δ') (L : Set D.κ)
  (dm gm : D.κ → ℝ)
  (hdm : ∀ k, 0 < dm k ∧ dm k ≤ D.discMargin k)
  (hgm : ∀ k, 0 < gm k ∧ gm k ≤ D.sphereMargin k)
  (hdiag : ∀ i, (V.diag_dual_pt i).1 = (S.diag_dual_pt i).1)
  (hexact : ∀ i j, V.excessMixed i j = D.pendingMixed L i j)
  (hSign : ∀ k ∈ L, ∀ s, manifoldTransverseSign4D P.orient
    (discCoreMap4D (V.F₁ (D.pair k).disc))
    (sphereLocalCoreMap4D (V.G₁ (D.pair k).sphere) ((D.pair k).spherePoint s))
    ((D.pair k).discPoint s).1 (sphereLocalCoord4D ((D.pair k).spherePoint s)) = signToInt s)
  (hRectD : ∀ k ∈ L, ∀ u : Euc 2, |u 0| ≤ 1/4+dm k → |u 1-D.discY k| ≤ dm k →
    D.discMap k u ∉ V.discCrossBad (D.pair k).disc)
  (hRectG : ∀ k ∈ L, ∀ u : Euc 2, |u 0| ≤ 1/4+gm k → |u 1-D.sphereY k| ≤ gm k →
    D.rawSphereParam k u ∉ V.sphereCrossBad (D.pair k).sphere)

local notation "D'" => D.rebasePending V L dm gm hdm hgm hdiag hexact hSign hRectD hRectG

namespace Stage3MixedWhitneyArcs

/-- Actual new clean guide strips agree with the original collar maps
on the new narrower rectangles. This accepts the raw map equality
produced by the clean-axis compactness theorem, not the much stronger
protected ambient-neighborhood agreement used before F clearing. -/
theorem rebasePending_stripCore_eq_of_raw
    (hEqF : ∀ k ∈ L, ∀ u : Euc 2, |u 0| ≤ 1/4+dm k → |u 1-D.discY k| ≤ dm k →
      D.currentRawDiscCore V k u = D.currentRawDiscCore S k u)
    (hEqG : ∀ k ∈ L, ∀ u : Euc 2, |u 0| ≤ 1/4+gm k → |u 1-D.sphereY k| ≤ gm k →
      D.currentRawSphereCore V k u = D.currentRawSphereCore S k u) :
    (∀ (k : L) (b : Bool) (q : Euc 2),
      |q 0| ≤ 1+(D').stripRadius k → |q 1| ≤ (D').stripRadius k →
        (D').orientedDiscStripMap k b (euc2ProdToEuc4 (q,0)) =
        D.orientedDiscStripMap k.1 b (euc2ProdToEuc4 (q,0))) ∧
    (∀ (k : L) (q : Euc 2),
      |q 1| ≤ 1+(D').stripRadius k → |q 0| ≤ (D').stripRadius k →
        (D').sphereStripCore k q = D.sphereStripCore k.1 q) := by
  constructor
  · intro k b q h0 h1
    let v := flipEuc2 b q
    let u := stage3ArcAffine (D.discY k.1) false v
    have hr : (D').stripRadius k ≤ dm k.1 := (min_le_right _ _).trans (min_le_left _ _)
    have hv0 : |v 0| ≤ 1+(D').stripRadius k := by change |flipEuc2 b q 0| ≤ _; rw [flipEuc2_apply0]; exact h0
    have hv1 : |v 1| ≤ (D').stripRadius k := by change |flipEuc2 b q 1| ≤ _; rw [flipEuc2_abs1]; exact h1
    have hu0 : |u 0| ≤ 1/4+dm k.1 := by
      change |v 0 / 4| ≤ _
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
      linarith [(hdm k.1).1]
    have hu1 : |u 1-D.discY k.1| ≤ dm k.1 := by
      change |D.discY k.1 + v 1-D.discY k.1| ≤ _
      rw [add_sub_cancel_left]; exact hv1.trans hr
    unfold orientedDiscStripMap discStripMap stage3StripBaseLift
    simp only [Function.comp_apply,euc4ToEuc2Prod_euc2ProdToEuc4]
    exact hEqF k.1 k.2 u hu0 hu1
  · intro k q h1 h0
    let u := stage3ArcAffine (D.sphereY k.1) true q
    have hr : (D').stripRadius k ≤ gm k.1 := (min_le_right _ _).trans (min_le_right _ _)
    have hu0 : |u 0| ≤ 1/4+gm k.1 := by
      change |q 1/4| ≤ _
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
      linarith [(hgm k.1).1]
    have hu1 : |u 1-D.sphereY k.1| ≤ gm k.1 := by
      change |D.sphereY k.1 + q 0-D.sphereY k.1| ≤ _
      rw [add_sub_cancel_left]; exact h0.trans hr
    calc
      (D').sphereStripCore k q = D.currentRawSphereCore V k.1 u := (D').sphereStripCore_param k q
      _ = D.currentRawSphereCore S k.1 u := hEqG k.1 k.2 u hu0 hu1
      _ = D.sphereStripCore k.1 q := (D.sphereStripCore_param k.1 q).symm

end Stage3MixedWhitneyArcs
#print axioms Stage3MixedWhitneyArcs.rebasePending_stripCore_eq_of_raw
end Poincare4DModern.Core
