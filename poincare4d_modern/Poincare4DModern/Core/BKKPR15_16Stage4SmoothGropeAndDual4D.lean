import Poincare4DModern.Core.BKKPR15_16Stage4Prop16Assembly4D
import Poincare4DModern.Core.BKKPR17_18SmoothSurgeryOps4D

/-!
# Smooth height-two gropes and transverse dual spheres for Proposition 16.2

Carrier-preserving conversion, transverse meridian sphere construction from a smooth closing map,
and assembly of the hypotheses of the two-scale disc embedding interface.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section HeightTwoConversion

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
variable {K : Set M} {b : FramedDiskBoundary M K}

/-- The double-point pairs of a cap core, with the diagonal removed. -/
def SmoothCap4D.doublePointPairs (C : SmoothCap4D b) : Set (ClosedD2 × ClosedD2) :=
  {p | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}

/-- Finiteness of the four families of top-cap double-point sets of a height-two grope. -/
def SmoothModelGrope4D.HasFiniteTopCapDoublePoints (G : SmoothModelGrope4D b 2) : Prop :=
  (∀ j l, ((G.childA j).childA l).doublePointPairs.Finite) ∧
  (∀ j l, ((G.childA j).childB l).doublePointPairs.Finite) ∧
  (∀ j l, ((G.childB j).childA l).doublePointPairs.Finite) ∧
  (∀ j l, ((G.childB j).childB l).doublePointPairs.Finite)

private theorem SmoothCap4D.doublePoints_open (C : SmoothCap4D b) (x y : ClosedD2)
    (hne : x ≠ y) (heq : C.disc.core x = C.disc.core y) :
    (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2 := by
  suffices interior_point : ∀ a c : ClosedD2, a ≠ c → C.disc.core a = C.disc.core c →
      (a : Euc 2) ∈ OpenD2 from
    ⟨interior_point x y hne heq, interior_point y x hne.symm heq.symm⟩
  intro a c hac heac
  by_contra ha
  have boundary_of_not_open (z : ClosedD2) (hz : (z : Euc 2) ∉ OpenD2) :
      (z : Euc 2) ∈ Metric.sphere 0 1 :=
    mem_sphere_zero_iff_norm.mpr
      (le_antisymm (mem_closedBall_zero_iff.mp z.2) (not_lt.mp (fun h => hz (mem_ball_zero_iff.mpr h))))
  let zeroDisc : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  let pa : attachingRegion := ⟨(a, zeroDisc), boundary_of_not_open a ha⟩
  have hca : C.disc.core a = b.map pa := C.disc.agrees_boundary pa
  by_cases hc : (c : Euc 2) ∈ OpenD2
  · exact Set.disjoint_left.mp C.open_disj_bdy
      ⟨(c, zeroDisc), hc, rfl⟩ ⟨pa, hca.symm.trans heac⟩
  · let pc : attachingRegion := ⟨(c, zeroDisc), boundary_of_not_open c hc⟩
    have hcc : C.disc.core c = b.map pc := C.disc.agrees_boundary pc
    exact hac (congrArg (fun p : attachingRegion => p.1.1)
      (b.isEmbedding.injective (hca.symm.trans (heac.trans hcc))))

private theorem heightOne_bodyCarrier (G : SmoothModelGrope4D b 1) :
    G.bodyCarrier = G.stage.toThickened.thickening := by
  symm
  refine subset_antisymm (Set.subset_union_left.trans Set.subset_union_left) ?_
  exact union_subset
    (union_subset (Subset.rfl) (iUnion_subset G.stage.toThickened.basisA_subset))
    (iUnion_subset G.stage.toThickened.basisB_subset)

/-- Convert a recursive height-two grope with finite top-cap double-point sets to the Proposition
16.2 interface. Openness of each double point follows from the cap's boundary conditions. -/
def SmoothModelGrope4D.toSmoothModelHeight2Grope4D (G : SmoothModelGrope4D b 2)
    (hFinite : G.HasFiniteTopCapDoublePoints) : SmoothModelHeight2Grope4D b where
  stage1 := G.stage
  stage2A := fun j => (G.childA j).stage
  stage2B := fun j => (G.childB j).stage
  stage2A_inter_stage1 := fun j => (heightOne_bodyCarrier (G.childA j)) ▸ G.childA_inter_stage j
  stage2B_inter_stage1 := fun j => (heightOne_bodyCarrier (G.childB j)) ▸ G.childB_inter_stage j
  stage2_pw_disjoint := by
    have h (x : Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus) :
        Sum.elim (fun j => (G.childA j).bodyCarrier) (fun j => (G.childB j).bodyCarrier) x =
        Sum.elim (fun j => (G.childA j).stage.toThickened.thickening)
          (fun j => (G.childB j).stage.toThickened.thickening) x := by
      cases x with
      | inl j => exact heightOne_bodyCarrier (G.childA j)
      | inr j => exact heightOne_bodyCarrier (G.childB j)
    intro x y hxy
    rw [← h x, ← h y]
    exact G.child_body_pw hxy
  capAA := fun j l => ((G.childA j).childA l).disc
  capAB := fun j l => ((G.childA j).childB l).disc
  capBA := fun j l => ((G.childB j).childA l).disc
  capBB := fun j l => ((G.childB j).childB l).disc
  cap_open_disjoint_body := by
    have hBody :
        G.stage.toThickened.thickening ∪
          (⋃ j, (G.childA j).stage.toThickened.thickening) ∪
          (⋃ j, (G.childB j).stage.toThickened.thickening) = G.bodyCarrier := by
      simp only [← heightOne_bodyCarrier]
      rfl
    dsimp only
    rw [hBody]
    refine ⟨fun j l => ?_, fun j l => ?_, fun j l => ?_, fun j l => ?_⟩
    · exact (G.child_openCaps_disj_body (.inl j)).mono_left
        ((Set.subset_iUnion _ l).trans Set.subset_union_left)
    · exact (G.child_openCaps_disj_body (.inl j)).mono_left
        ((Set.subset_iUnion _ l).trans Set.subset_union_right)
    · exact (G.child_openCaps_disj_body (.inr j)).mono_left
        ((Set.subset_iUnion _ l).trans Set.subset_union_left)
    · exact (G.child_openCaps_disj_body (.inr j)).mono_left
        ((Set.subset_iUnion _ l).trans Set.subset_union_right)
  cap_bij_fderiv :=
    ⟨fun j l => ((G.childA j).childA l).bij_fderiv, fun j l => ((G.childA j).childB l).bij_fderiv,
     fun j l => ((G.childB j).childA l).bij_fderiv, fun j l => ((G.childB j).childB l).bij_fderiv⟩
  cap_dp_open :=
    ⟨fun j l => ((G.childA j).childA l).doublePoints_open,
     fun j l => ((G.childA j).childB l).doublePoints_open,
     fun j l => ((G.childB j).childA l).doublePoints_open,
     fun j l => ((G.childB j).childB l).doublePoints_open⟩
  cap_finite_dp := hFinite

@[simp] theorem SmoothModelGrope4D.toSmoothModelHeight2Grope4D_stage1
    (G : SmoothModelGrope4D b 2) (hFinite : G.HasFiniteTopCapDoublePoints) :
    (G.toSmoothModelHeight2Grope4D hFinite).stage1 = G.stage := rfl

@[simp] theorem SmoothModelGrope4D.toSmoothModelHeight2Grope4D_bodyCarrier
    (G : SmoothModelGrope4D b 2) (hFinite : G.HasFiniteTopCapDoublePoints) :
    (G.toSmoothModelHeight2Grope4D hFinite).toEmbeddedCappedGrope4D.bodyCarrier = G.bodyCarrier := by
  simp only [SmoothModelGrope4D.toSmoothModelHeight2Grope4D,
    SmoothModelHeight2Grope4D.toEmbeddedCappedGrope4D, EmbeddedCappedGrope4D.bodyCarrier,
    ← heightOne_bodyCarrier]
  rfl

@[simp] theorem SmoothModelGrope4D.toSmoothModelHeight2Grope4D_capsCarrier
    (G : SmoothModelGrope4D b 2) (hFinite : G.HasFiniteTopCapDoublePoints) :
    (G.toSmoothModelHeight2Grope4D hFinite).toEmbeddedCappedGrope4D.capsCarrier = G.capsCarrier := rfl

@[simp] theorem SmoothModelGrope4D.toSmoothModelHeight2Grope4D_carrier
    (G : SmoothModelGrope4D b 2) (hFinite : G.HasFiniteTopCapDoublePoints) :
    (G.toSmoothModelHeight2Grope4D hFinite).toEmbeddedCappedGrope4D.carrier = G.carrier := by
  simp only [SmoothModelGrope4D.toSmoothModelHeight2Grope4D,
    SmoothModelHeight2Grope4D.toEmbeddedCappedGrope4D, EmbeddedCappedGrope4D.carrier,
    EmbeddedCappedSurface4D.carrier, Set.iUnion_union_distrib, union_assoc, ← heightOne_bodyCarrier]
  ext x
  simp only [SmoothModelGrope4D.carrier, SmoothModelGrope4D.bodyCarrier,
    SmoothModelGrope4D.capsCarrier, smoothModelGropeLevel, Set.mem_union, Set.mem_iUnion]
  tauto

end HeightTwoConversion

end Poincare4DModern.Core
