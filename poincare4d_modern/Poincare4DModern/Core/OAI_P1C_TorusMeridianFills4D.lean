import Poincare4DModern.Core.OAI_P1C_LastCrossingSupports4D

/-! Disjoint torus-meridian fills for the FINAL tower level without
assuming that the ambient open region itself is inessential. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Function Filter Topology
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles

/-- Actual disjoint transverse tori with their two generator
nullhomotopies in the respective deleted regions give disjoint compact
supports which kill the chosen local meridians. The generator disks
are NOT assumed disjoint. This weak, last-level variant of the
TorusFillings mechanism does not require InessentialIn V V. -/
theorem exists_compactMeridianFills_of_tori_P1C
    {J : Type} [Finite J] {V W : Set complexTwoSpace}
    (o : IsOpen V) (extOpen : IsOpen (V \ W))
    (D : J → twoTorus → complexTwoSpace)
    (data : ∀ j, PuncturedSquareData V W (D j))
    (dis : Pairwise (Disjoint on fun j => torusImage (D j)))
    (gen : ∀ j (i : TorusFactor),
      TrivialBoundaryTransport
        (availableOpenSet (V \ W) (fun k => torusImage (D k)) j)
        (D j ∘ i.coordinateCircle)) :
    ∃ K : J → Set complexTwoSpace,
      Pairwise (Disjoint on K) ∧
      ∀ j, IsCompact (K j) ∧ K j ⊆ V ∧
        K j ∩ W ⊆ {torusCenter (D j)} ∧
        KillsLocalMeridian W (K j) (torusCenter (D j)) := by
  choose t eq c rel using fun j => (data j).boundary_relation_torusLoops
  have a : RelativeFillingData (V \ W) (fun j => torusImage (D j)) t
      (fun j => torusLoops (D j)) := by
    refine ⟨extOpen, (fun j => (data j).compact_torusImage),
      (fun j => (data j).parametrized_torusImage), dis, c, ?_, ?_, rel⟩
    · intro j f h
      obtain ⟨i,rfl⟩ := torusLoops_mem.mp h
      exact ⟨(gen j i).continuous, fun x => ⟨((gen j i).mapsInto x).1,
        PuncturedSquareData.coordinateCircle_mem_torusImage i x⟩⟩
    intro j f h
    obtain ⟨i,rfl⟩ := torusLoops_mem.mp h
    exact gen j i
  obtain ⟨g,K,_,_,_,hpw,hK⟩ :=
    a.realize_fillings (I := Empty) (d := Empty.elim)
      ⟨fun x => x.1.elim, fun {x _} => x.1.elim⟩
      (fun x => x.1.elim)
      (fun _ => disjoint_right.mpr (by rintro _ ⟨x,_,_⟩; exact x.1.elim))
  refine ⟨K,hpw,?_⟩
  intro j
  obtain ⟨hsub,hout,_,hc,htr⟩ := hK j
  have kv : K j ⊆ V := hout.trans (union_subset (data j).subset sdiff_subset)
  have mapSq : MapsTo (centeredTorusChart (D j)) centeredSquare (K j) :=
    (mapsTo_image ..).mono_right hsub
  refine ⟨hc,kv,?_,?_⟩
  · intro y h
    have ht : y ∈ torusImage (D j) :=
      (hout h.1).resolve_right (fun w => w.2 h.2)
    exact (data j).transverseSquare.edge ⟨ht,h.2⟩
  · apply killsLocalMeridian_of_squareFill_P1C (data j).transverseSquare
      (data j).regularPoint o extOpen kv mapSq
    rw [← eq j]
    exact (htr.mono (by
      intro y hy
      exact ⟨hy.1,hy.2.2⟩)).trivialTransport

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.exists_compactMeridianFills_of_tori_P1C
