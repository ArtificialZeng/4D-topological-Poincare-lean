import Poincare4DModern.Core.OAI_P1C_SecondLayer4D

/-! Relative geometric steps for the second layer. The mutual-crossing
resolution is carried out in a single available region and does not
ask the terminal layer to have inessential neighborhoods after it
has been attached. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Function Filter Topology
open OAI.DifferentialTopology.Handles
open OAI OAI.DifferentialTopology

/-- Construct genuine smooth generic framed second-layer disks in the
complement of every old support. The ambient continuous fillings alone
do not give this: propagation of a retained trivial root meridian
across the previous tower is used to lift the nullhomotopies. -/
theorem exists_terminalDisks_from_retainedMeridians_P1C
    {I : Type} [Finite I] {V : Set complexTwoSpace}
    (G : TowerFamily I V) (o : IsOpen V) (pw : G.PairwiseDisjoint)
    (fills : ∀ j, ∃ d, SpanningDisk V (G.terminalBoundary j).circle d)
    (root : ∀ i, ∃ x ∈ (G i).collar.interiorSupport,
      HasTrivialMeridian V G.support x) :
    ∃ d, G.TerminalDisks d := by
  have lift : LiftsMeridians (V \ G.support) V := by
    apply pw.propagates.pulls o (G.proper o) G.support_subset_ambient
    intro i
    obtain ⟨x, hx, hmer⟩ := root i
    exact ⟨x, hmer, hx⟩
  obtain ⟨d, hd, _⟩ := pw.complete (U := V \ G.support) Subset.rfl
    (G.proper o) (fun j => by
      obtain ⟨f, hf⟩ := fills j
      have hmodel : HasBoundaryModel (G.terminalBoundary j) (V \ (V \ G.support)) :=
        (pw.hasBoundaryModel j).mono (by
          intro x hx
          by_contra h
          exact hx.2 ⟨hx.1, h⟩)
      exact FramedCircle.close_fill hmodel (G.proper o) o lift hf.trivialBoundaryTransport)
  exact ⟨d, hd⟩

/-- A genuine transverse square and a null filling of its perimeter
inside a compact set, with just the center on the old support, give
an OAI meridian support. In particular, this proof does not assume a
trivial local meridian as a consequence of ambient nullhomotopy. -/
theorem meridianSupport_of_transverseSquare_fill_P1C
    {V W K : Set complexTwoSpace} {x : complexTwoSpace}
    {f : coordinatePlane → complexTwoSpace}
    (square : TransverseSquare W x f)
    (regular : RegularSheetPoint W x)
    (o : IsOpen V) (extOpen : IsOpen (V \ W))
    (maps : MapsTo f centeredSquare K)
    (compact : IsCompact K)
    (iness : HasInessentialNeighborhood V K)
    (contact : K ∩ W ⊆ {x})
    {a : unitCircle → complexTwoSpace} {D : ℂ → complexTwoSpace}
    (fill : SpanningDisk (K \ W) a D)
    (perimeter : circlePath a = f ∘ rectangleLoop halfInterval halfInterval) :
    MeridianSupport V W x K := by
  apply square.meridianSupport regular o extOpen maps compact iness
  · intro y hy
    have he : y = x := mem_singleton_iff.mp (contact hy)
    subst y
    exact ⟨0, zero_mem_square, square.center_eq⟩
  · apply square.finiteDisjointSupports_trivialTransport maps
    rw [← perimeter]
    exact fill.trivialBoundaryTransport.trivialTransport

/-- A family of actual transverse tori through the root collars of the
capped support, whose generators fill in the appropriate deleted
ambient regions, supplies the disjoint supports at *all* its regular
points by propagation. This is a geometric criterion, not a claim
that the V3 parallel immersed sphere slices are such tori. -/
theorem hasFiniteDisjointSupports_of_rootTori_P1C
    {I : Type} [Finite I] {V : Set complexTwoSpace}
    {G : TowerFamily I V} {d : G.Terminal → ambientSelfMap}
    (m : G.TerminalDisks d) (o : IsOpen V)
    (tori : ∀ {J : Type} [Finite J], ∀ i : J → I,
      ∃ D : J → twoTorus → complexTwoSpace,
        TorusFillings V (G.cappedSupport d) D ∧
        ∀ j, torusCenter (D j) ∈ (G (i j)).collar.interiorSupport) :
    HasFiniteDisjointSupports V (G.cappedSupport d) TowerFamily.emptyObstacles
      (regularLocus (G.cappedSupport d)) := by
  apply m.propagates.supports_of_distinct_representatives
    (m.supportConditions_cappedSupport o)
  intro J _ i
  obtain ⟨D, hD, hcenter⟩ := tori i
  obtain ⟨K, hpw, hK⟩ := hD.exists_disjoint_meridianSupports
  obtain ⟨hinj, hs⟩ := TowerFamily.exists_injective_supported hK hpw
    (show ∅ ∈ TowerFamily.emptyObstacles from rfl) (fun _ => disjoint_empty _)
  exact ⟨fun j => torusCenter (D j), hinj, hcenter, hs⟩

/-- Once the actual generic second-layer family has been constructed,
the remaining meridian geometry is at root collars only. Unlike the
full exterior condition of the tower-induction theorem, no
post-resolution meridian lift is required for a last level. -/
theorem exists_separated_lastLevel_of_rootSupports_P1C
    {I : Type} [Finite I] {V : Set complexTwoSpace}
    {G : TowerFamily I V} {d : G.Terminal → ambientSelfMap}
    (m : G.TerminalDisks d) (o : IsOpen V)
    (roots : ∀ {J : Type} [Finite J], ∀ i : J → I,
      ∃ (x : J → complexTwoSpace) (K : J → Set complexTwoSpace),
        (∀ j, x j ∈ (G (i j)).collar.interiorSupport) ∧
        (∀ j, MeridianSupport V (G.cappedSupport d) (x j) (K j)) ∧
        Pairwise (Disjoint on K)) :
    ∃ z : G.Terminal → Tower,
      G.CompatibleExtensions z ∧
      (∀ j, (z j).HasLevels [.partiallyCapped]) := by
  have h := m.supportConditions_cappedSupport o
  have p : HasFiniteDisjointSupports V (G.cappedSupport d)
      TowerFamily.emptyObstacles (regularLocus (G.cappedSupport d)) := by
    apply m.propagates.supports_of_distinct_representatives h
    intro J _ i
    obtain ⟨x, K, hx, hK, hpw⟩ := roots i
    obtain ⟨hi, hs⟩ := TowerFamily.exists_injective_supported hK hpw
      (show ∅ ∈ TowerFamily.emptyObstacles from rfl) (fun _ => disjoint_empty _)
    exact ⟨x, hi, hx, hs⟩
  obtain ⟨Y, _, ⟨g⟩⟩ := m.exists_meridian_family h p
  obtain ⟨r, T, e⟩ := g.exists_disjoint_cuts m .partiallyCapped
  choose t w f hn using e.exists_disjoint_towers m o
  let z j := Tower.singleStage (t j)
  have hi j : (z j).interiorSupport ⊆ g.availableRegion T j :=
    (Tower.singleStage_interiorSupport (t j)).symm ▸ f j
  have b : G.CompatibleExtensions z :=
    ⟨m.disjoint, fun _ => Tower.singleStage_ok _, w,
      fun j => (hi j).trans (g.subset_ambient m j),
      fun _ _ ne => (e.pairwise_disjoint m ne).mono (hi _) (hi _)⟩
  exact ⟨z, b, fun _ => Tower.singleStage_hasLevels _⟩

/-- In the same-level resolution route it is sufficient to produce
the generic family together with finite disjoint meridian supports
based on its root collars. The chosen family may be perturbed in
the relative exterior; this is NOT a statement over arbitrary
already-chosen generic disks. -/
def P1CSelectedDisjointRootMeridians : Prop :=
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
      ∀ {J : Type} [Finite J], ∀ i : J → I,
        ∃ (x : J → complexTwoSpace) (K : J → Set complexTwoSpace),
          (∀ j, x j ∈ (G (i j)).collar.interiorSupport) ∧
          (∀ j, MeridianSupport V (G.cappedSupport d) (x j) (K j)) ∧
          Pairwise (Disjoint on K)

theorem P1CSecondLayerSeparated_of_selectedDisjointRootMeridians
    (h : P1CSelectedDisjointRootMeridians) : P1CSecondLayerSeparated := by
  intro I _ V G o pw lev fills root
  obtain ⟨d, m, hs⟩ := h G o pw lev fills root
  exact exists_separated_lastLevel_of_rootSupports_P1C m o hs

/-- The fourth level is actually admissible on the original three
levels, not merely a collection of separately immersed surfaces. -/
theorem exists_fourLevelTower_of_secondLayer_P1C
    {I : Type} [Finite I] {V : Set complexTwoSpace}
    {G : TowerFamily I V}
    (lev : ∀ i, (G i).tower.HasLevels [.uncapped, .uncapped, .partiallyCapped])
    {z : G.Terminal → Tower} (b : G.CompatibleExtensions z)
    (last : ∀ j, (z j).HasLevels [.partiallyCapped]) :
    ∃ R : TowerFamily I V, R.PairwiseDisjoint ∧
      (∀ i, (R i).tower.HasLevels Tower.cappingPattern) ∧
      (∀ i, (R i).collar = (G i).collar) ∧
      R.support = G.support ∪ ⋃ j : G.Terminal, (z j).interiorSupport := by
  refine ⟨b.extend, b.fits, ?_, fun _ => rfl, b.wall_eq⟩
  intro i
  exact b.grade i (lev i) last

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.exists_terminalDisks_from_retainedMeridians_P1C
#print axioms Poincare4DModern.Core.meridianSupport_of_transverseSquare_fill_P1C
#print axioms Poincare4DModern.Core.hasFiniteDisjointSupports_of_rootTori_P1C
#print axioms Poincare4DModern.Core.exists_separated_lastLevel_of_rootSupports_P1C
#print axioms Poincare4DModern.Core.P1CSecondLayerSeparated_of_selectedDisjointRootMeridians
#print axioms Poincare4DModern.Core.exists_fourLevelTower_of_secondLayer_P1C
