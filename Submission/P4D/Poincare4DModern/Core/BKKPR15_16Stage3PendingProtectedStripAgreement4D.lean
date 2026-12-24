import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3PendingProtectedRebase4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Actual ambient guide strips of the rebased pending arc data agree
with the preselected original guide strips throughout their fixed
positive rectangles. Consequently the old Whitney collar equations
remain true at every sufficiently narrowed width. -/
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
  (V : Stage2BalancedDETData P δ')
  (L : Set D.κ) (N : D.κ → Set M) (dm gm : D.κ → ℝ)
  (hdm : ∀ k, 0 < dm k ∧ dm k ≤ D.discMargin k)
  (hgm : ∀ k, 0 < gm k ∧ gm k ≤ D.sphereMargin k)
  (hN : ∀ k, D.image k ⊆ interior (N k))
  (hFmargin : ∀ k (u : Euc 2), |u 0| ≤ 1/4+dm k → |u 1-D.discY k| ≤ dm k →
    discCoreMap4D (S.F₁ (D.pair k).disc) (D.discMap k u) ∈ interior (N k))
  (hGmargin : ∀ k (u : Euc 2), |u 0| ≤ 1/4+gm k → |u 1-D.sphereY k| ≤ gm k →
    (S.G₁ (D.pair k).sphere).core (D.rawSphereParam k u) ∈ interior (N k))
  (hProtect : D.ProtectedCoreAgreement V L N)
  (hdiag : ∀ i, (V.diag_dual_pt i).1 = (S.diag_dual_pt i).1)
  (hexact : ∀ i j, V.excessMixed i j = D.pendingMixed L i j)

local notation "D'" => D.rebasePendingOfProtected V L N dm gm hdm hgm hN hFmargin hGmargin hProtect hdiag hexact

namespace Stage3MixedWhitneyArcs

/-- The current central ambient arcs are exactly the originally fixed
arcs; source parameter and chart equality are definitional. -/
theorem rebasePendingOfProtected_arcs_eq :
    (∀ (k : L), (D').discArc k = D.discArc k.1) ∧
    (∀ (k : L), (D').sphereArc k = D.sphereArc k.1) ∧
    (∀ (k : L), (D').image k = D.image k.1) := by
  have hF (k : L) : (D').discArc k = D.discArc k.1 := by
    ext t
    change (V.F₁ (D.pair k.1).disc).core (D.α k.1 t) = D.discArc k.1 t
    exact (hProtect k.1 k.2).1 _ _ (Or.inl (interior_subset (hN k.1 (Or.inl ⟨t,rfl⟩))))
  have hG (k : L) : (D').sphereArc k = D.sphereArc k.1 := by
    ext t
    change (V.G₁ (D.pair k.1).sphere).core (D.β k.1 t) = D.sphereArc k.1 t
    exact (hProtect k.1 k.2).2 _ _ (Or.inl (interior_subset (hN k.1 (Or.inr ⟨t,rfl⟩))))
  refine ⟨hF,hG,fun k => ?_⟩
  unfold Stage3MixedWhitneyArcs.image
  rw [hF k,hG k]

/-- Exact equality of the core strip maps on the fixed narrower
rectangles, not merely equality on the axial guiding curves. -/
theorem rebasePendingOfProtected_stripCore_eq :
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
    let x : ClosedD2 := ⟨D.discMap k.1 u,Metric.ball_subset_closedBall
      (D.discRect k.1 u (by linarith [(hdm k.1).2]) (hu1.trans (hdm k.1).2)).1⟩
    have hOld : D.orientedDiscStripMap k.1 b (euc2ProdToEuc4 (q,0)) = (S.F₁ (D.pair k.1).disc).core x := by
      unfold orientedDiscStripMap discStripMap stage3StripBaseLift
      simp only [Function.comp_apply,euc4ToEuc2Prod_euc2ProdToEuc4]
      exact (S.F₁ (D.pair k.1).disc).extMap_eq (x,⟨0,mem_closedBall_self zero_le_one⟩)
    have hNew : (D').orientedDiscStripMap k b (euc2ProdToEuc4 (q,0)) = (V.F₁ (D.pair k.1).disc).core x := by
      unfold orientedDiscStripMap discStripMap stage3StripBaseLift
      simp only [Function.comp_apply,euc4ToEuc2Prod_euc2ProdToEuc4]
      exact (V.F₁ (D.pair k.1).disc).extMap_eq (x,⟨0,mem_closedBall_self zero_le_one⟩)
    rw [hNew,hOld]
    apply (hProtect k.1 k.2).1
    apply Or.inl
    apply interior_subset
    rw [← discCoreMap4D_eq_core]
    exact hFmargin k.1 u hu0 hu1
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
      (D').sphereStripCore k q = (V.G₁ (D.pair k.1).sphere).core (D.rawSphereParam k.1 u) :=
        (D').sphereStripCore_param k q
      _ = (S.G₁ (D.pair k.1).sphere).core (D.rawSphereParam k.1 u) :=
        (hProtect k.1 k.2).2 _ _ (Or.inl (interior_subset (hGmargin k.1 u hu0 hu1)))
      _ = D.sphereStripCore k.1 q := (D.sphereStripCore_param k.1 q).symm

end Stage3MixedWhitneyArcs

#print axioms Stage3MixedWhitneyArcs.rebasePendingOfProtected_arcs_eq
#print axioms Stage3MixedWhitneyArcs.rebasePendingOfProtected_stripCore_eq

end Poincare4DModern.Core
