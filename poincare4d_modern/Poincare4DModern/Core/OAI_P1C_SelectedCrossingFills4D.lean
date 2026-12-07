import Poincare4DModern.Core.OAI_P1C_TorusMeridianFills4D
import Poincare4DModern.Core.OAI_P1C_DualSphereSupports4D

/-! Precisely restricted remaining geometric support problem:
one chosen generic disk family and only its actual crossings.
Unlike the stronger disjoint-root-meridian route, it does not
demand inessential neighborhoods or arbitrarily many independent
root supports, including in cases without any crossings. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Function Filter Topology
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles

/-- Actual finite crossing charts and mutually separated short
segments at which a regular-sheet meridian can be filled. -/
theorem exists_crossingSegments_P1C
    {I : Type} [Finite I] {V : Set complexTwoSpace}
    {G : TowerFamily I V} {d : G.Terminal → ambientSelfMap}
    (m : G.TerminalDisks d) (o : IsOpen V) :
    ∃ (C : ∀ b : G.Crossing d, G.CrossingChart d b.val)
      (s : G.Crossing d → ℝ),
      (∀ b, (C b).AdmissibleShift (s b)) ∧
      Pairwise (Disjoint on fun b => (C b).segment (s b)) := by
  have instFiniteCrossing_OAI_P1C_SelectedCrossingFills4D :
      Finite (G.Crossing d) := m.fin.to_subtype
  let C (b : G.Crossing d) := Classical.choice (m.exists_crossingChart o b)
  obtain ⟨U,hU,hpw⟩ := exists_disjoint_neighborhoods
    (I := G.Crossing d) (K := fun b => {b.val})
    (fun _ => isCompact_singleton)
    (fun _ _ ne => disjoint_singleton.mpr (mt Subtype.ext ne))
  choose s hs hsub using fun b =>
    (C b).exists_short_segment ((hU b).1.mem_nhds ((hU b).2 rfl))
      (o.mem_nhds b.property.2.1)
  exact ⟨C,s,hs,fun _ _ ne => (hpw ne).mono (hsub _) (hsub _)⟩

/-- Remaining geometry after the generic filling and last-level
resolution theorems. The family is chosen before selecting its
finite actual crossing points; no arbitrary family of immersed
disks is asserted to admit this property. The support of a local
meridian may contain self-intersections. It need not have an
inessential neighborhood in V. -/
def P1CSelectedCrossingMeridianFills : Prop :=
  ∀ {I : Type} [Finite I] {V : Set complexTwoSpace}
    (G : TowerFamily I V),
    IsOpen V →
    G.PairwiseDisjoint →
    (∀ i, (G i).tower.HasLevels
      [.uncapped, .uncapped, .partiallyCapped]) →
    (∀ j, ∃ d, SpanningDisk V (G.terminalBoundary j).circle d) →
    (∀ i, ∃ x ∈ (G i).collar.interiorSupport,
      HasTrivialMeridian V G.support x) →
    ∃ d : G.Terminal → ambientSelfMap, G.TerminalDisks d ∧
      ∃ (C : ∀ b : G.Crossing d, G.CrossingChart d b.val)
        (s : G.Crossing d → ℝ) (K : G.Crossing d → Set complexTwoSpace),
        (∀ b, (C b).AdmissibleShift (s b)) ∧
        Pairwise (Disjoint on fun b => (C b).segment (s b)) ∧
        Pairwise (Disjoint on K) ∧
        ∀ b, IsCompact (K b) ∧ K b ⊆ V ∧
          K b ∩ G.cappedSupport d ⊆
            {(C b).chart (transversePoint (s b))} ∧
          KillsLocalMeridian (G.cappedSupport d) (K b)
            ((C b).chart (transversePoint (s b)))

theorem P1CSecondLayerSeparated_of_selectedCrossingMeridianFills
    (h : P1CSelectedCrossingMeridianFills) : P1CSecondLayerSeparated := by
  intro I _ V G o pw lev fills root
  obtain ⟨d,m,C,s,K,ha,hs,hpw,hK⟩ := h G o pw lev fills root
  exact exists_separated_lastLevel_of_compactCrossingFills_P1C m o C s ha K
    (fun b => (hK b).1)
    (fun b => (hK b).2.1)
    (fun b => (hK b).2.2.1)
    (fun b => (hK b).2.2.2)
    hpw hs

/-- For the last level one can also use disjoint actual transverse
tori at the chosen shifts. The two generators have relative fills
but no generator-disk separation is required. -/
theorem exists_separated_lastLevel_of_crossingTori_P1C
    {I : Type} [Finite I] {V : Set complexTwoSpace}
    {G : TowerFamily I V} {d : G.Terminal → ambientSelfMap}
    (m : G.TerminalDisks d) (o : IsOpen V)
    (C : ∀ b : G.Crossing d, G.CrossingChart d b.val)
    (s : G.Crossing d → ℝ)
    (adm : ∀ b, (C b).AdmissibleShift (s b))
    (seg : Pairwise (Disjoint on fun b => (C b).segment (s b)))
    (D : G.Crossing d → twoTorus → complexTwoSpace)
    (data : ∀ b, PuncturedSquareData V (G.cappedSupport d) (D b))
    (center : ∀ b, torusCenter (D b) = (C b).chart (transversePoint (s b)))
    (dis : Pairwise (Disjoint on fun b => torusImage (D b)))
    (gen : ∀ b (i : TorusFactor),
      TrivialBoundaryTransport
        (availableOpenSet (V \ G.cappedSupport d)
          (fun c => torusImage (D c)) b)
        (D b ∘ i.coordinateCircle)) :
    ∃ z : G.Terminal → Tower, G.CompatibleExtensions z ∧
      (∀ j, (z j).HasLevels [.partiallyCapped]) := by
  have instFiniteCrossing_OAI_P1C_CrossingTori4D :
      Finite (G.Crossing d) := m.fin.to_subtype
  obtain ⟨K,hpw,hK⟩ := exists_compactMeridianFills_of_tori_P1C
    o (m.proper o) D data dis gen
  exact exists_separated_lastLevel_of_compactCrossingFills_P1C
    m o C s adm K (fun b => (hK b).1) (fun b => (hK b).2.1)
    (fun b => center b ▸ (hK b).2.2.1)
    (fun b => center b ▸ (hK b).2.2.2) hpw seg

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.exists_crossingSegments_P1C
#print axioms Poincare4DModern.Core.P1CSecondLayerSeparated_of_selectedCrossingMeridianFills
#print axioms Poincare4DModern.Core.exists_separated_lastLevel_of_crossingTori_P1C
