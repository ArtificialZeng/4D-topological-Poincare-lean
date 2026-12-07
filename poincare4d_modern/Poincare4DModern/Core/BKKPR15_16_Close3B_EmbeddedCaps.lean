import Poincare4DModern.Core.BKKPR15_16_A3_Height2Model4D
import Poincare4DModern.Core.BKKPR15_16Stage4Prop16_2Gropes4D

/-!
# Stage-two attachment lemma for separated embedded basis caps

This is an exact local upgrade, using the already proved unit-handle
height-one grope. It does not turn an arbitrary immersed prepared cap
into an embedded cap, and does not assume clearance of deleted Whitney
punctures.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {K : Set M} {b : FramedDiskBoundary M K}

private theorem close3b_openCaps_subset_caps (G : SmoothModelGrope4D b 1) :
    G.openCapsCarrier ⊆ G.capsCarrier := by
  exact union_subset_union (iUnion_mono fun _ => image_subset_range _ _)
    (iUnion_mono fun _ => image_subset_range _ _)

private theorem close3b_openCaps_disjoint_own_body (G : SmoothModelGrope4D b 1) :
    Disjoint G.openCapsCarrier G.bodyCarrier := by
  apply Disjoint.union_left
  · exact disjoint_iUnion_left.mpr (fun j => G.child_openCaps_disj_body (.inl j))
  · exact disjoint_iUnion_left.mpr (fun j => G.child_openCaps_disj_body (.inr j))

private theorem close3b_boundary_subset_body (G : SmoothModelGrope4D b 1) :
    range b.map ⊆ G.bodyCarrier :=
  G.stage.toThickened.bdry_subset.trans (subset_union_left.trans subset_union_left)

-- A separated cap and an upgrade whose nonboundary body lies in its
-- open cap meet the parent exactly along the supplied framed seam.
private theorem close3b_upgrade_seam (C : SmoothCap4D b)
    (G : SmoothModelGrope4D b 1) {U : Set M}
    (hB : range b.map ⊆ U)
    (hG : G.bodyCarrier \ range b.map ⊆ C.disc.framing '' {p : StandardHandle |
      (p.1 : Euc2) ∈ OpenD2})
    (hC : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) U) :
    G.bodyCarrier ∩ U = range b.map := by
  refine subset_antisymm ?_ (subset_inter (close3b_boundary_subset_body G) hB)
  intro z hz
  by_contra hn
  exact Set.disjoint_left.mp hC (hG ⟨hz.1,hn⟩) hz.2

/-- Label the actual A and B framed basis regions by one finite sum. -/
def close3b_basisBoundary (S : SmoothModelSurfaceStage4D b)
    (i : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus) :
    FramedDiskBoundary M K :=
  Sum.elim S.toThickened.basisA S.toThickened.basisB i

/-- If the basis regions of an actual stage have embedded smooth caps
whose open parts miss the parent and whose full framings are pairwise
disjoint, the exact dependent Stage2BasisAttachments can be constructed
inside the original union of those caps. All four families of resulting
top cap double-point sets are empty. -/
theorem close3b_stage2_of_embedded_basis_caps (S : SmoothModelSurfaceStage4D b)
    (D : ∀ i, SmoothCap4D (close3b_basisBoundary S i))
    (hI : ∀ i, Injective (D i).disc.framing)
    (hOpen : ∀ i, Disjoint ((D i).disc.framing '' {p : StandardHandle |
      (p.1 : Euc2) ∈ OpenD2}) S.toThickened.thickening)
    (hPW : Pairwise (fun i j => Disjoint (range (D i).disc.framing)
      (range (D j).disc.framing))) :
    ∃ A : Stage2BasisAttachments S,
      A.grope.carrier ⊆ S.toThickened.thickening ∪ ⋃ i, range (D i).disc.framing ∧
      (∀ j l, ((A.A j).childA l).disc.doublePoints = ∅) ∧
      (∀ j l, ((A.A j).childB l).disc.doublePoints = ∅) ∧
      (∀ j l, ((A.B j).childA l).disc.doublePoints = ∅) ∧
      (∀ j l, ((A.B j).childB l).disc.doublePoints = ∅) := by
  classical
  choose G hg hcar hbody hcaps hinjA hinjB hdpA hdpB hdisj using
    fun i => upgrade_embedded_cap_to_height1_A3 (D i) (hI i)
  have hB (i : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus) :
      (G i).bodyCarrier ⊆ range (D i).disc.framing :=
    subset_union_left.trans (hcar i)
  have hO (i : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus) :
      (G i).openCapsCarrier ⊆ (D i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
    (close3b_openCaps_subset_caps (G i)).trans ((hcaps i).trans
      (image_mono fun _ hp => hp.1))
  have hOR (i : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus) :
      (G i).openCapsCarrier ⊆ range (D i).disc.framing :=
    (hO i).trans (image_subset_range _ _)
  have hsep (i j : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus) :
      Disjoint (G i).openCapsCarrier (G j).bodyCarrier := by
    by_cases he : i = j
    · subst j
      exact close3b_openCaps_disjoint_own_body (G i)
    · exact (hPW he).mono (hOR i) (hB j)
  have hsum (i : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus) :
      Sum.elim (fun j => (G (.inl j)).bodyCarrier) (fun j => (G (.inr j)).bodyCarrier) i =
        (G i).bodyCarrier := by cases i <;> rfl
  have hsumOpen (i : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus) :
      Sum.elim (fun j => (G (.inl j)).openCapsCarrier) (fun j => (G (.inr j)).openCapsCarrier) i =
        (G i).openCapsCarrier := by cases i <;> rfl
  let A : Stage2BasisAttachments S :=
    { A := fun j => G (.inl j)
      B := fun j => G (.inr j)
      seamA := fun j => close3b_upgrade_seam (D (.inl j)) (G (.inl j))
        (S.toThickened.basisA_subset j) (hbody _) (hOpen _)
      seamB := fun j => close3b_upgrade_seam (D (.inr j)) (G (.inr j))
        (S.toThickened.basisB_subset j) (hbody _) (hOpen _)
      branchBodiesDisjoint := by
        intro i j hij
        change Disjoint (Sum.elim (fun j => (G (.inl j)).bodyCarrier) (fun j => (G (.inr j)).bodyCarrier) i)
          (Sum.elim (fun j => (G (.inl j)).bodyCarrier) (fun j => (G (.inr j)).bodyCarrier) j)
        rw [hsum i, hsum j]
        exact (hPW hij).mono (hB i) (hB j)
      openCapsAvoidBody := by
        intro i
        change Disjoint (Sum.elim (fun j => (G (.inl j)).openCapsCarrier)
          (fun j => (G (.inr j)).openCapsCarrier) i) _
        rw [hsumOpen i]
        exact Disjoint.union_right
          (Disjoint.union_right ((hOpen i).mono_left (hO i))
            (disjoint_iUnion_right.mpr fun j => hsep i (.inl j)))
          (disjoint_iUnion_right.mpr fun j => hsep i (.inr j))
      finiteAA := fun j l => by rw [hdpA (.inl j) l]; exact finite_empty
      finiteAB := fun j l => by rw [hdpB (.inl j) l]; exact finite_empty
      finiteBA := fun j l => by rw [hdpA (.inr j) l]; exact finite_empty
      finiteBB := fun j l => by rw [hdpB (.inr j) l]; exact finite_empty }
  refine ⟨A,?_,fun j l => hdpA (.inl j) l,fun j l => hdpB (.inl j) l,
    fun j l => hdpA (.inr j) l,fun j l => hdpB (.inr j) l⟩
  change (S.toThickened.thickening ∪ (⋃ j, (G (.inl j)).bodyCarrier) ∪
    (⋃ j, (G (.inr j)).bodyCarrier)) ∪ ((⋃ j, (G (.inl j)).capsCarrier) ∪
    (⋃ j, (G (.inr j)).capsCarrier)) ⊆ _
  have hCap (i : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus) :
      (G i).capsCarrier ⊆ range (D i).disc.framing :=
    subset_union_right.trans (hcar i)
  have hBi (i : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus) :=
    (hB i).trans (subset_iUnion (fun i => range (D i).disc.framing) i)
  have hCi (i : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus) :=
    (hCap i).trans (subset_iUnion (fun i => range (D i).disc.framing) i)
  exact union_subset
    (union_subset (union_subset subset_union_left
      ((iUnion_subset fun j => hBi (.inl j)).trans subset_union_right))
      ((iUnion_subset fun j => hBi (.inr j)).trans subset_union_right))
    ((union_subset (iUnion_subset fun j => hCi (.inl j))
      (iUnion_subset fun j => hCi (.inr j))).trans subset_union_right)

#print axioms close3b_stage2_of_embedded_basis_caps
end Poincare4DModern.Core
