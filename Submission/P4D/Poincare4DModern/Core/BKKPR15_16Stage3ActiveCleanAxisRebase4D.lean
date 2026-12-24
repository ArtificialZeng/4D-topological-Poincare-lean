import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3PendingArcRebase4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! After finitely many stationary F source pushes, the original
protected rectangle of the ACTIVE guide need not remain free of new
FF double points. Its central axis remains unchanged and avoids all
current intrafamily double points and retained diagonal sources.
Compactness gives new positive narrower actual rectangles, without
reselecting any pair or guide chart. Optional germ agreement on the
central axis yields equality with the old collar sheet maps on the
entire newly chosen rectangle. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

section Current
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ δ' : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ} (D : Stage3MixedWhitneyArcs S)
  (V : Stage2BalancedDETData P δ') (L : Set D.κ)

namespace Stage3MixedWhitneyArcs

/-- The compact central axis is disjoint from the current finite bad
source set. Choose positive narrower parameters on every pending label,
also avoiding any additional specified closed SOURCE obstacles disjoint
from the axial segments. This is a new current-state width choice,
not an assumption that the original protected width survived. -/
theorem exists_current_clean_source_margins_avoiding
    (hDAxis : ∀ k ∈ L, ∀ t : unitInterval,
      (D.α k t : Euc 2) ∉ V.discCrossBad (D.pair k).disc)
    (hGAxis : ∀ k ∈ L, ∀ t : unitInterval,
      D.β k t ∉ V.sphereCrossBad (D.pair k).sphere)
    (ZD ZG : D.κ → Set (Euc 2)) (hZD : ∀ k, IsClosed (ZD k)) (hZG : ∀ k, IsClosed (ZG k))
    (hDZ : ∀ k ∈ L, ∀ t : unitInterval, stripLine (D.discY k) t ∉ ZD k)
    (hGZ : ∀ k ∈ L, ∀ t : unitInterval, stripLine (D.sphereY k) t ∉ ZG k) :
    ∃ dm gm : D.κ → ℝ,
      (∀ k, 0 < dm k ∧ dm k ≤ D.discMargin k) ∧
      (∀ k, 0 < gm k ∧ gm k ≤ D.sphereMargin k) ∧
      (∀ k ∈ L, ∀ u : Euc 2, |u 0| ≤ 1/4+dm k → |u 1-D.discY k| ≤ dm k →
        D.discMap k u ∉ V.discCrossBad (D.pair k).disc ∧ u ∉ ZD k) ∧
      (∀ k ∈ L, ∀ u : Euc 2, |u 0| ≤ 1/4+gm k → |u 1-D.sphereY k| ≤ gm k →
        D.rawSphereParam k u ∉ V.sphereCrossBad (D.pair k).sphere ∧ u ∉ ZG k) := by
  classical
  have hD (k : D.κ) : ∃ d > 0, d ≤ D.discMargin k ∧
      (k ∈ L → ∀ u : Euc 2, |u 0| ≤ 1/4+d → |u 1-D.discY k| ≤ d →
        D.discMap k u ∉ V.discCrossBad (D.pair k).disc ∧ u ∉ ZD k) := by
    by_cases hk : k∈L
    · let Z := (D.discMap k) ⁻¹' V.discCrossBad (D.pair k).disc ∪ ZD k
      have hZ : IsClosed Z := ((V.finite_discCrossBad (D.pair k).disc).isClosed.preimage
        (D.discMap k).continuous).union (hZD k)
      have hAxis (t : unitInterval) : id (stripLine (D.discY k) t) ∉ Z := by
        intro h
        rcases h with h|h
        · exact hDAxis k hk t h
        · exact hDZ k hk t h
      obtain ⟨d,hd,hdd⟩ := stage3_exists_raw_rect_around_arc continuous_id hZ _ hAxis
      let a := min d (D.discMargin k)
      refine ⟨a,lt_min hd (D.discMargin_pos k),min_le_right _ _,?_⟩
      intro _ u h0 h1
      have h := hdd u (by linarith [min_le_left d (D.discMargin k)]) (h1.trans (min_le_left _ _))
      exact ⟨fun h' => h (Or.inl h'),fun h' => h (Or.inr h')⟩
    · exact ⟨D.discMargin k,D.discMargin_pos k,le_rfl,fun h => (hk h).elim⟩
  have hG (k : D.κ) : ∃ d > 0, d ≤ D.sphereMargin k ∧
      (k ∈ L → ∀ u : Euc 2, |u 0| ≤ 1/4+d → |u 1-D.sphereY k| ≤ d →
        D.rawSphereParam k u ∉ V.sphereCrossBad (D.pair k).sphere ∧ u ∉ ZG k) := by
    by_cases hk : k∈L
    · let Z := (D.rawSphereParam k) ⁻¹' V.sphereCrossBad (D.pair k).sphere ∪ ZG k
      have hZ : IsClosed Z := ((V.finite_sphereCrossBad (D.pair k).sphere).isClosed.preimage
        (D.rawSphereParam_continuous k)).union (hZG k)
      have hAxis (t : unitInterval) : id (stripLine (D.sphereY k) t) ∉ Z := by
        intro h
        rcases h with h|h
        · exact hGAxis k hk t h
        · exact hGZ k hk t h
      obtain ⟨d,hd,hdd⟩ := stage3_exists_raw_rect_around_arc continuous_id hZ _ hAxis
      let a := min d (D.sphereMargin k)
      refine ⟨a,lt_min hd (D.sphereMargin_pos k),min_le_right _ _,?_⟩
      intro _ u h0 h1
      have h := hdd u (by linarith [min_le_left d (D.sphereMargin k)]) (h1.trans (min_le_left _ _))
      exact ⟨fun h' => h (Or.inl h'),fun h' => h (Or.inr h')⟩
    · exact ⟨D.sphereMargin k,D.sphereMargin_pos k,le_rfl,fun h => (hk h).elim⟩
  choose dm hdm hdmle hD using hD
  choose gm hgm hgmle hG using hG
  exact ⟨dm,gm,fun k => ⟨hdm k,hdmle k⟩,fun k => ⟨hgm k,hgmle k⟩,hD,hG⟩

/-- The central-axis condition alone restores an actual narrow clean
source strip for every pending label. -/
theorem exists_current_clean_source_margins
    (hDAxis : ∀ k ∈ L, ∀ t : unitInterval,
      (D.α k t : Euc 2) ∉ V.discCrossBad (D.pair k).disc)
    (hGAxis : ∀ k ∈ L, ∀ t : unitInterval,
      D.β k t ∉ V.sphereCrossBad (D.pair k).sphere) :
    ∃ dm gm : D.κ → ℝ,
      (∀ k, 0 < dm k ∧ dm k ≤ D.discMargin k) ∧
      (∀ k, 0 < gm k ∧ gm k ≤ D.sphereMargin k) ∧
      (∀ k ∈ L, ∀ u : Euc 2, |u 0| ≤ 1/4+dm k → |u 1-D.discY k| ≤ dm k →
        D.discMap k u ∉ V.discCrossBad (D.pair k).disc) ∧
      (∀ k ∈ L, ∀ u : Euc 2, |u 0| ≤ 1/4+gm k → |u 1-D.sphereY k| ≤ gm k →
        D.rawSphereParam k u ∉ V.sphereCrossBad (D.pair k).sphere) := by
  obtain ⟨dm,gm,hdm,hgm,hD,hG⟩ := D.exists_current_clean_source_margins_avoiding V L
    hDAxis hGAxis (fun _ => ∅) (fun _ => ∅) (fun _ => isClosed_empty) (fun _ => isClosed_empty)
    (fun _ _ _ h => h) (fun _ _ _ h => h)
  exact ⟨dm,gm,hdm,hgm,fun k hk u h0 h1 => (hD k hk u h0 h1).1,
    fun k hk u h0 h1 => (hG k hk u h0 h1).1⟩

/-- The current disc core in the ORIGINAL raw source coordinates. -/
def currentRawDiscCore (k : D.κ) (u : Euc 2) : M :=
  discCoreMap4D (V.F₁ (D.pair k).disc) (D.discMap k u)

/-- The current sphere core in the ORIGINAL raw source coordinates. -/
def currentRawSphereCore (k : D.κ) (u : Euc 2) : M :=
  (V.G₁ (D.pair k).sphere).core (D.rawSphereParam k u)

/-- If the original source germs on the central guide were preserved
by the finite local disc edits, the current rectangles can also be
chosen within the exact equality region of the original collar core
maps. Equality at just the central line is not used to infer any
unjustified equality of neighboring source maps. -/
theorem exists_current_clean_equal_source_margins
    (hDAxis : ∀ k ∈ L, ∀ t : unitInterval,
      (D.α k t : Euc 2) ∉ V.discCrossBad (D.pair k).disc)
    (hGAxis : ∀ k ∈ L, ∀ t : unitInterval,
      D.β k t ∉ V.sphereCrossBad (D.pair k).sphere)
    (hDGerm : ∀ k ∈ L, ∀ t : unitInterval,
      D.currentRawDiscCore V k =ᶠ[𝓝 (stripLine (D.discY k) t)] D.currentRawDiscCore S k)
    (hGGerm : ∀ k ∈ L, ∀ t : unitInterval,
      D.currentRawSphereCore V k =ᶠ[𝓝 (stripLine (D.sphereY k) t)] D.currentRawSphereCore S k) :
    ∃ dm gm : D.κ → ℝ,
      (∀ k, 0 < dm k ∧ dm k ≤ D.discMargin k) ∧
      (∀ k, 0 < gm k ∧ gm k ≤ D.sphereMargin k) ∧
      (∀ k ∈ L, ∀ u : Euc 2, |u 0| ≤ 1/4+dm k → |u 1-D.discY k| ≤ dm k →
        D.discMap k u ∉ V.discCrossBad (D.pair k).disc ∧
        D.currentRawDiscCore V k u = D.currentRawDiscCore S k u) ∧
      (∀ k ∈ L, ∀ u : Euc 2, |u 0| ≤ 1/4+gm k → |u 1-D.sphereY k| ≤ gm k →
        D.rawSphereParam k u ∉ V.sphereCrossBad (D.pair k).sphere ∧
        D.currentRawSphereCore V k u = D.currentRawSphereCore S k u) := by
  let ZD (k : D.κ) := (interior {u | D.currentRawDiscCore V k u = D.currentRawDiscCore S k u})ᶜ
  let ZG (k : D.κ) := (interior {u | D.currentRawSphereCore V k u = D.currentRawSphereCore S k u})ᶜ
  have hZD (k : D.κ) : IsClosed (ZD k) := isOpen_interior.isClosed_compl
  have hZG (k : D.κ) : IsClosed (ZG k) := isOpen_interior.isClosed_compl
  have hDZ (k : D.κ) (hk : k∈L) (t : unitInterval) : stripLine (D.discY k) t ∉ ZD k := by
    intro h
    exact h (mem_interior_iff_mem_nhds.mpr (hDGerm k hk t))
  have hGZ (k : D.κ) (hk : k∈L) (t : unitInterval) : stripLine (D.sphereY k) t ∉ ZG k := by
    intro h
    exact h (mem_interior_iff_mem_nhds.mpr (hGGerm k hk t))
  obtain ⟨dm,gm,hdm,hgm,hD,hG⟩ := D.exists_current_clean_source_margins_avoiding V L
    hDAxis hGAxis ZD ZG hZD hZG hDZ hGZ
  refine ⟨dm,gm,hdm,hgm,?_,?_⟩
  · intro k hk u h0 h1
    obtain ⟨hb,hz⟩ := hD k hk u h0 h1
    have hmem : u ∈ interior {v | D.currentRawDiscCore V k v = D.currentRawDiscCore S k v} := by
      by_contra hn; exact hz hn
    refine ⟨hb,?_⟩
    exact (show u ∈ {v : Euc 2 | D.currentRawDiscCore V k v = D.currentRawDiscCore S k v} from interior_subset hmem)
  · intro k hk u h0 h1
    obtain ⟨hb,hz⟩ := hG k hk u h0 h1
    have hmem : u ∈ interior {v | D.currentRawSphereCore V k v = D.currentRawSphereCore S k v} := by
      by_contra hn; exact hz hn
    refine ⟨hb,?_⟩
    exact (show u ∈ {v : Euc 2 | D.currentRawSphereCore V k v = D.currentRawSphereCore S k v} from interior_subset hmem)

section ActualArcs
variable (dm gm : D.κ → ℝ)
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

/-- The exact rebased current ambient central arcs agree with the old
ones, when their actual source values have been preserved. The raw
parameter maps and paired endpoint labels are identical by construction. -/
theorem rebasePending_arcs_eq_of_axis_values
    (hF : ∀ k ∈ L, ∀ t : unitInterval,
      (V.F₁ (D.pair k).disc).core (D.α k t) = D.discArc k t)
    (hG : ∀ k ∈ L, ∀ t : unitInterval,
      (V.G₁ (D.pair k).sphere).core (D.β k t) = D.sphereArc k t) :
    (∀ k : L, (D').discArc k = D.discArc k.1) ∧
    (∀ k : L, (D').sphereArc k = D.sphereArc k.1) ∧
    (∀ k : L, (D').image k = D.image k.1) := by
  have hD (k : L) : (D').discArc k = D.discArc k.1 := by
    ext t
    exact hF k.1 k.2 t
  have hG' (k : L) : (D').sphereArc k = D.sphereArc k.1 := by
    ext t
    exact hG k.1 k.2 t
  exact ⟨hD,hG',fun k => by unfold image; rw [hD k,hG' k]⟩

end ActualArcs
end Stage3MixedWhitneyArcs
end Current

#print axioms Stage3MixedWhitneyArcs.exists_current_clean_source_margins
#print axioms Stage3MixedWhitneyArcs.exists_current_clean_equal_source_margins
#print axioms Stage3MixedWhitneyArcs.rebasePending_arcs_eq_of_axis_values

end Poincare4DModern.Core
