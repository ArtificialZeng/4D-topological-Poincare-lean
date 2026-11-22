import H67ExchangeR3
import H67WindowSupportR3

/-! Read the common raw frontiers and isolate the additional collar incidence. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped ContDiff Manifold
namespace Poincare4D.H67.R3

open OriginalCountableMorseDecomposition Section10Skeleton Section10H6
open H1.Handle.H1F H2F H2R5 H345 H7S

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {O : AnchoredOutput seed} {w : Windows O} {L : Layout w} {S : SlabLayout L}
  {push : ∀ i, SlabPushR2 S i} {labels : Diagram106Labels}

/-- The unchanged shell intersection is now an exact common frontier.
The physical end read of H2 gives no interior-face marking there. -/
def SharedCutUpperLeaf (L : Layout w) : Prop :=
  ∀ i (x : W U), x ∈ frontier (tail w (w.finish i)) →
    x ∈ (L.Z i).carrier → x ∈ (L.Z (i + 1)).carrier →
    x ∉ (L.Z i).side ∩ (L.Z (i + 1)).side →
    x ∈ (L.Z i).upper ∧ x ∈ (L.Z (i + 1)).upper

/-- The placed slabs and the points whose original source can move need
the literal Diagram 10.6 off-side rule. Fixed points need only the common cut read. -/
def MovingPieceIncidenceLeaf (S : SlabLayout L) (push : ∀ i, SlabPushR2 S i) : Prop :=
  ∀ i j (x : W U), i ≠ j →
    x ∈ (L.Z i).carrier → x ∈ (L.Z j).carrier →
    (x ∈ movingPieces S push i ∨ x ∈ movingPieces S push j) →
    x ∉ (L.Z i).side ∩ (L.Z j).side →
    i % 2 ≠ j % 2 ∧ x ∈ (L.Z i).upper ∧ x ∈ (L.Z j).upper

private theorem raw_overlap_upper (h : E1SelectionR2 w) (adj : H6ConsecutiveWindows w)
    (cut : SharedCutUpperLeaf L) {i j : ℕ} (hij : i < j) {x : W U}
    (ri : x ∈ w.whole i) (rj : x ∈ w.whole j)
    (zi : x ∈ (L.Z i).carrier) (zj : x ∈ (L.Z j).carrier)
    (hs : x ∉ (L.Z i).side ∩ (L.Z j).side) :
    i % 2 ≠ j % 2 ∧ x ∈ (L.Z i).upper ∧ x ∈ (L.Z j).upper := by
  have ha := adjacent_of_raw_overlap h adj hij ri rj
  subst j
  have hf : x ∈ frontier (tail w (w.finish i)) :=
    (raw_inter_of_adjacent h adj i) ▸ ⟨ri,rj⟩
  have hp : i % 2 ≠ (i+1) % 2 := by omega
  exact ⟨hp, cut i x hf zi zj hs⟩

theorem preIncidence_of_window_marks (h : E1SelectionR2 w) (adj : H6ConsecutiveWindows w)
    (a2 : A2TargetR2 L S push) (cut : SharedCutUpperLeaf L)
    (moving : MovingPieceIncidenceLeaf S push) :
    H7S.R3.ExchangedSeamIncidence L.Z := by
  intro i j x hij zi zj hs
  rcases Z_subset_raw_or_moving a2 i zi with ri | mi
  · rcases Z_subset_raw_or_moving a2 j zj with rj | mj
    · rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact raw_overlap_upper h adj cut hlt ri rj zi zj hs
      · have hs' : x ∉ (L.Z j).side ∩ (L.Z i).side := fun hx => hs ⟨hx.2,hx.1⟩
        obtain ⟨hp, hj, hi⟩ := raw_overlap_upper h adj cut hgt rj ri zj zi hs'
        exact ⟨Ne.symm hp, hi, hj⟩
    · exact moving i j x hij zi zj (Or.inr mj) hs
  · exact moving i j x hij zi zj (Or.inl mi) hs

variable {C : H2Read O labels}

theorem exchangeIncidence_of_h56 (I : H345CertificateR3 C)
    (top : ∀ i, ExchangeTopLeaf (C.blueprint.core.raw.z i))
    (charts : ∀ i, ExchangeChartLeaf I.live i (C.blueprint.core.raw.z i))
    (adj : H6ConsecutiveWindows C.frame.windows)
    (cut : SharedCutUpperLeaf C.frame.layout)
    (moving : MovingPieceIncidenceLeaf C.frame.carving C.frame.push) :
    H7S.R3.ExchangeIncidenceLeaf (exchangeFamily_of_h56 I top charts) := by
  change H7S.R3.ExchangedSeamIncidence C.frame.layout.Z
  exact preIncidence_of_window_marks C.checked.e1Selection adj C.checked.a2 cut moving

end Poincare4D.H67.R3
