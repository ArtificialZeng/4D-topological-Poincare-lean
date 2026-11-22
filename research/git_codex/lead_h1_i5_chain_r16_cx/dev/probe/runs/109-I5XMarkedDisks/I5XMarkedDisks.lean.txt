import I5XActualInputs
import I5XPairedDisk
import I5CDiskApproxReduce

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def embeddedCircleBoundary {B X : Set (W U)} (C : I5C.EmbeddedFrontierCircle X B) :
    C(CircleSource, frontier X) := diskBoundary C.map C.smooth.continuous C.in_frontier

variable (U) in
/-- Embed the original marks in the frontier, retaining each class and its band contraction. -/
def markedFrontierEmbeddedCirclesLeaf : Prop :=
  ∀ (B X : Set (W U)) (_ : IsOpen B) (_ : NeatFrontier U X)
    (G : LoopFamily (frontier X)),
    (∀ i, ∃ F : (G.ambient i).Homotopy (.refl (G.base i).val),
      ∀ z, F z ∈ B ∩ interiorStratum U) →
    ∃ C : Fin G.count → I5C.EmbeddedFrontierCircle X B,
      Pairwise (fun i j => Disjoint ((C i).map '' CircleSource) ((C j).map '' CircleSource)) ∧
      (∀ x, transportedLoops G.base (fun i => .fromPath (.mk (G.loop i))) x ⊆
        ⋃ i, boundaryLoops (embeddedCircleBoundary (C i)) x) ∧
      (∀ i, ∃ F : (((C i).loop).map continuous_subtype_val).Homotopy (Path.refl (C i).base.val),
        ∀ z, F z ∈ B)

/-- The frozen marked circle input is produced by the actual compact frontier and end bands. -/
theorem actual_marked_frontier_input (R : OriginalRealization U) (m h : ℕ)
    (X : Set (W U)) (N : NeatFrontier U X) (hX : IsClosed X)
    (hdeep : X ⊆ {w | R.inputs.level (m + 1) < R.function w})
    (hup : {w | R.inputs.level h ≤ R.function w} ⊆ X) :
    ∃ b, h ≤ b ∧ ∃ G : LoopFamily (frontier X),
      ∀ i, ∃ F : (G.ambient i).Homotopy (.refl (G.base i).val),
        ∀ z, F z ∈ band R m b ∩ interiorStratum U := by
  have hK := H1I2.frontier_compact_of_upper_tail R h hup
  obtain ⟨G, hG⟩ := interiorLoopFamilyTarget_holds X N hK (compactFrontierFGTarget_holds X N hK)
  obtain ⟨b, hb, F, hF⟩ := ambientContractionsTarget_holds R m h X hX hdeep G
  exact ⟨b, hb, G, fun i => exists_interior_nullhomotopy (isOpen_band R m b) (G.ambient i)
    (hG i) (F i) (hF i)⟩

theorem interiorInitialDiskFamilyTarget_of_marked_circles
    (hMarks : markedFrontierEmbeddedCirclesLeaf U)
    (hFill : I5C.SmoothEmbeddedDisksLeaf U)
    (hReg : I5C.DisjointInteriorTransversalityLeaf U) :
    interiorInitialDiskFamilyTarget U := by
  intro B X hB N G hnull
  have hX : IsClosed X := by
    rw [N.eq]
    exact isClosed_le continuous_const N.smooth.continuous
  obtain ⟨C, hCdisj, hCmark, hCnull⟩ := hMarks B X hB N G hnull
  obtain ⟨D, hDdisj, hDbdry⟩ := hFill X N hX B hB G.count C hCdisj hCnull
  obtain ⟨D', hD'disj, hD'bdry⟩ := hReg X N hX B hB G.count D hDdisj
  let E : Fin G.count → FrontierDisk B X N := fun i => canonicalDiskOfPaired (D' i)
  have heq (i : Fin G.count) : (E i).boundary = embeddedCircleBoundary (C i) := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    exact (hD'bdry i z.property).trans (hDbdry i z.property)
  have hmark (x : frontier X) :
      transportedLoops G.base (fun i => .fromPath (.mk (G.loop i))) x ⊆
        ⋃ i, boundaryLoops (E i).boundary x := by
    intro g hg
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hCmark x hg)
    exact mem_iUnion.mpr ⟨i, by simpa only [heq i] using hi⟩
  let F : DiskFamily B X N := {
    count := G.count
    disk := E
    disjoint := hD'disj
    generates := fun x => top_unique ((G.generates x).symm.le.trans
      (Subgroup.normalClosure_mono (hmark x))) }
  exact ⟨F, hmark⟩

end Poincare4D.H1.Handle.I5X
