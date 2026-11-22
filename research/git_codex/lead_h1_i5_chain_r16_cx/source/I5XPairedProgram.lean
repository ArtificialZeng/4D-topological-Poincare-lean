import I5XCompactProgram

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace CategoryTheory
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

private theorem reverse_changeBase {A : Type} [TopologicalSpace A] {x y : A}
    (p : Path x y) (g : FundamentalGroup A x) :
    fundamentalGroupChangeBasepoint p.symm g = transport p g := by
  apply CategoryTheory.End.ext
  let a : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := ⟦p⟧
  let b : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x := g.asHom
  change ((Groupoid.inv a ≫ b) ≫ Groupoid.inv (Groupoid.inv a)) = Groupoid.inv a ≫ b ≫ a
  simp [Category.assoc]

private theorem LoopFamily.generates_paired {A : Type} [TopologicalSpace A] (G : LoopFamily A) :
    I5C.GeneratesPi1Normal G.base G.loop := by
  intro x
  refine top_unique ((G.generates x).symm.le.trans (Subgroup.normalClosure_mono ?_))
  rintro _ ⟨i, p, rfl⟩
  exact ⟨i, p.symm, (reverse_changeBase p (.fromPath (.mk (G.loop i)))).symm⟩

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem diskFamily_of_paired_generators {B X : Set (W U)} {N : NeatFrontier U X} {r : ℕ}
    (D : Fin r → I5C.TransverseInteriorDisk X N B)
    (hD : Pairwise fun i j => Disjoint (D i).disk (D j).disk)
    (hgen : I5C.GeneratesPi1Normal (fun i => (D i).boundaryBase) (fun i => (D i).boundaryLoop)) :
    Nonempty (DiskFamily B X N) := by
  let E : Fin r → FrontierDisk B X N := fun i => canonicalDiskOfPaired (D i)
  refine ⟨{ count := r, disk := E, disjoint := hD, generates := ?_ }⟩
  intro x
  refine top_unique ((hgen x).symm.le.trans (Subgroup.normalClosure_mono ?_))
  rintro _ ⟨i, p, rfl⟩
  apply mem_iUnion.mpr
  let q := p.symm
  have hpq : q.symm = p := Path.symm_symm p
  let b := (E i).boundary
  let a := FundamentalGroup.fromPath (.mk I5C.circleLoop)
  have hloop : FundamentalGroup.map b I5C.circleBase a =
      (FundamentalGroup.fromPath (.mk (D i).boundaryLoop) :
        FundamentalGroup (frontier X) (D i).boundaryBase) := by
    apply CategoryTheory.End.ext
    apply congrArg Path.Homotopic.Quotient.mk
    apply Path.ext
    rfl
  refine ⟨i, I5C.circleBase, a, q, ?_⟩
  change transport q (FundamentalGroup.map b I5C.circleBase a) = _
  rw [hloop, ← reverse_changeBase, hpq]
  rfl

/-- Whole-program route using the actual generating disk family of the paired lane. -/
theorem i5GeometryW_of_paired_disk_leaves (R : OriginalRealization U)
    (hDisks : I5C.TransverseDiskApproximationLeaf U) (hSubdisk : I5C.InnermostSubdiskLeaf U) :
    i5GeometryW R := by
  refine ⟨1, ?_⟩
  intro m n _ X N hX hInv hdeep h htail
  have hc := H1I2.frontier_compact_of_upper_tail R h htail
  obtain ⟨b, hb, G, hG⟩ := actual_marked_frontier_input R m h X N hX hdeep htail
  let B := band R m b
  have hB : IsOpen B := isOpen_band R m b
  obtain ⟨D, hD, hg⟩ := hDisks X N hX B hB G.count G.base G.loop G.generates_paired
    (fun i => by obtain ⟨F, hf⟩ := hG i; exact ⟨F, fun z => (hf z).1⟩)
  obtain ⟨D'⟩ := diskFamily_of_paired_generators D hD hg
  exact ⟨b, hb, D'.cost, i5Program_of_compact_frontier
    (rankedTradeTarget_of_paired_subdisk hSubdisk)
    (frontierTradePi1Target_of_diskAdjunctions twoDiskAdjunctionTarget_holds threeDiskAdjunctionTarget_holds)
    (tailTradePi1Target_of_diskAdjunctions twoDiskAdjunctionTarget_holds threeDiskAdjunctionTarget_holds)
    inv123TradeTarget_holds n hB (isCompact_closure_band R m b) D'.cost X N D' hc le_rfl hInv⟩

end Poincare4D.H1.Handle.I5X
