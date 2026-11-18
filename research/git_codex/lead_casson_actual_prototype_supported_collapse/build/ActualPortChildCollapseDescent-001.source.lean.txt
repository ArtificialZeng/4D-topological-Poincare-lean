import ActualPortChildCollapse

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier

open Set Topology Function
open scoped Classical
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualSignedRamifiedDesignBridge (Parameters)
open ActualDepthDesign (stdPath stdTubes continuous_stdPath disjoint_stdPath)
open ActualDesignComplement (standardEnds)
open ActualDesignComponents (componentRel std_nested_tubes endRel_iff_componentRel)
open ActualDesignDatum (zeroTubeParam)

/-- All other tubes at the literal stage of the chosen child, including
children of other parents. -/
def otherPortStageTubes (T : LevelTree) (n : ℕ) (v : Vertex T n)
    (k : Fin (T.kinkCount n v)) : Set Parameters :=
  ⋃ w : {w : Vertex T (n+1) // w ≠ portChild T n v k}, range (stdPath T (n+1) w.val)

theorem otherPortStageTubes_closed (T : LevelTree) (n : ℕ) (v : Vertex T n)
    (k : Fin (T.kinkCount n v)) : IsClosed (otherPortStageTubes T n v k) :=
  isClosed_iUnion_of_finite fun w => (isCompact_range (continuous_stdPath T (n+1) w.val)).isClosed

theorem portChild_disjoint_otherStage (T : LevelTree) (n : ℕ) (v : Vertex T n)
    (k : Fin (T.kinkCount n v)) : Disjoint (portChildTube T n v k) (otherPortStageTubes T n v k) := by
  apply Set.disjoint_left.mpr
  intro p hp ho
  obtain ⟨w,hw⟩ := mem_iUnion.mp ho
  exact Set.disjoint_left.mp (disjoint_stdPath T (n+1) w.property) hw hp

theorem end_outside_portChild_mem_otherStage (T : LevelTree) (n : ℕ) (v : Vertex T n)
    (k : Fin (T.kinkCount n v)) {x : Parameters}
    (hx : x ∈ standardEnds T) (hn : x ∉ portChildTube T n v k) :
    x ∈ otherPortStageTubes T n v k := by
  obtain ⟨w,hw⟩ := mem_iUnion.mp (show x ∈ stdTubes T (n+1) from mem_iInter.mp hx (n+1))
  have hne : w ≠ portChild T n v k := by
    intro he
    apply hn
    change x ∈ range (stdPath T (n+1) (portChild T n v k))
    rwa [← he]
  exact mem_iUnion.mpr ⟨⟨w,hne⟩,hw⟩

/-- The actual quotient map for the original branched frontier. -/
abbrev portCollapseQuot (T : LevelTree) : Parameters → StandardFrontier T :=
  Quot.mk (componentRel (standardEnds T))

/-- Collapse the full selected child on the existing branched quotient.
All other stage tubes are fixed upstairs, and the diagram commutes on all
original parameters. The original parent interior contains changed outputs. -/
theorem exists_supported_portChild_collapse_descends (T : LevelTree) (n : ℕ)
    (v : Vertex T n) (k : Fin (T.kinkCount n v)) {U : Set Parameters}
    (hU : IsOpen U) (hchild : portChildTube T n v k ⊆ U) :
    ∃ (R : C(Parameters,Parameters)) (F : C(StandardFrontier T,StandardFrontier T))
      (K : Set Parameters),
      IsCompact K ∧ K ⊆ U ∧ portChildTube T n v k ⊆ K ∧
      EqOn R id Kᶜ ∧ EqOn R id (otherPortStageTubes T n v k) ∧
      EqOn R (fun _ => selectedHostPlacement T n v k (zeroTubeParam 0)) (portChildTube T n v k) ∧
      (∀ x, R x ≠ x → R x ∈ interior (range (stdPath T n v))) ∧
      (∀ x, F (portCollapseQuot T x) = portCollapseQuot T (R x)) ∧
      EqOn F (fun _ => portCollapseQuot T (selectedHostPlacement T n v k (zeroTubeParam 0)))
        (portCollapseQuot T '' portChildTube T n v k) ∧
      EqOn F id (portCollapseQuot T '' K)ᶜ ∧
      EqOn F id (portCollapseQuot T '' (standardEnds T \ portChildTube T n v k)) := by
  let B := otherPortStageTubes T n v k
  let V := U \ B
  have hV : IsOpen V := hU.sdiff (otherPortStageTubes_closed T n v k)
  have hP : portChildTube T n v k ⊆ V := fun _ hx =>
    ⟨hchild hx, Set.disjoint_left.mp (portChild_disjoint_otherStage T n v k) hx⟩
  obtain ⟨R,K,hK,hKV,hPK,hcore,hout,hi⟩ := exists_supported_portChild_collapse T n v k hV hP
  have hfix : EqOn R id B := fun _ hx => hout (fun h => (hKV h).1.2 hx)
  have hconst : ∀ a b, componentRel (standardEnds T) a b →
      portCollapseQuot T (R a) = portCollapseQuot T (R b) := by
    intro a b hab
    rcases (endRel_iff_componentRel (std_nested_tubes T) a b).mpr hab with rfl | ⟨ha,hb,h⟩
    · rfl
    · have hmem : a ∈ portChildTube T n v k ↔ b ∈ portChildTube T n v k :=
        h (n+1) (portChild T n v k)
      by_cases ha' : a ∈ portChildTube T n v k
      · rw [hcore ha',hcore (hmem.mp ha')]
      · have hb' : b ∉ portChildTube T n v k := fun hp => ha' (hmem.mpr hp)
        rw [hfix (end_outside_portChild_mem_otherStage T n v k ha ha'),
          hfix (end_outside_portChild_mem_otherStage T n v k hb hb')]
        exact Quot.sound hab
  let F : C(StandardFrontier T, StandardFrontier T) :=
    ⟨Quot.lift (portCollapseQuot T ∘ R) hconst,
      continuous_quot_lift hconst (continuous_quot_mk.comp R.continuous)⟩
  refine ⟨R,F,K,hK,fun _ hx => (hKV hx).1.1,hPK,hout,hfix,hcore,hi,fun _ => rfl,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    change portCollapseQuot T (R x) = _
    rw [hcore hx]
  · intro q hq
    revert hq
    refine Quot.inductionOn q ?_
    intro x hx
    change portCollapseQuot T (R x) = portCollapseQuot T x
    rw [hout (fun hm => hx (mem_image_of_mem _ hm))]
    rfl
  · rintro _ ⟨x,hx,rfl⟩
    change portCollapseQuot T (R x) = portCollapseQuot T x
    rw [hfix (end_outside_portChild_mem_otherStage T n v k hx.1 hx.2)]
    rfl

end Poincare4D.ActualFrontier
