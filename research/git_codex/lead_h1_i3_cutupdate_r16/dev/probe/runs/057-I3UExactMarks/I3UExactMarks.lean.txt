import I3ULowerPresentation
import I3UPresentationTransfer

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3U

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C I3DiskSource

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem mark_comparison_of_exact_lower {Y : Set (W U)} (A : Presentation Y)
    (i : Fin A.count) (f : Disk 2 → W U)
    (hex : ∀ t : unitInterval, A.ambientMark i t =
      f (Complex.orthonormalBasisOneI.repr (lowerSemicircle t).val)) :
    Nonempty (DiskMarkComparison A i f) := by
  let M := A.mark i
  let p := intoTail M.side Y M.left
  let q := intoTail M.side Y M.right
  let e : C(Y,W U) := ⟨Subtype.val,continuous_subtype_val⟩
  let γ := A.ambientMark i
  have h : (((Path.refl p).trans M.path).trans (Path.refl q)).Homotopic M.path :=
    ((Path.Homotopic.refl_trans M.path).hcomp (Path.Homotopic.refl (Path.refl q))).trans
      (Path.Homotopic.trans_refl M.path)
  obtain ⟨H⟩ := h
  have hStart : (((Path.refl p).trans M.path).trans (Path.refl q)).map e.continuous =
      (((Path.refl M.left.val).trans γ).trans (Path.refl M.right.val)) := by
    apply Path.ext
    simp only [Path.map_trans]
    rfl
  refine ⟨{
    p := M.left.val
    q := M.right.val
    left := Path.refl M.left.val
    right := Path.refl M.right.val
    left_mem := fun _ => M.left.property
    right_mem := fun _ => M.right.property
    lower := γ
    read_lower := hex
    compare := (H.map e).cast hStart rfl
    compare_mem := fun z => (H z).property }⟩

def restrictMark {Y X : Set (W U)} (M : MarkedPath X)
    (h : ∀ t, (M.path t).val ∈ Y) : MarkedPath Y where
  side := M.side
  left := ⟨M.left.val,(congrArg (Subtype.val : X → W U) M.path.source) ▸ h 0,M.left.property.2⟩
  right := ⟨M.right.val,(congrArg (Subtype.val : X → W U) M.path.target) ▸ h 1,M.right.property.2⟩
  path := ⟨⟨fun t => ⟨(M.path t).val,h t⟩,(continuous_subtype_val.comp M.path.continuous).subtype_mk _⟩,
    Subtype.ext (congrArg (Subtype.val : X → W U) M.path.source),
    Subtype.ext (congrArg (Subtype.val : X → W U) M.path.target)⟩

theorem map_restrictMark {Y X : Set (W U)} (h : Y ⊆ X) (M : MarkedPath X)
    (hM : ∀ t, (M.path t).val ∈ Y) : mapMark h (restrictMark M hM) = M := by
  cases M with
  | mk s p q γ =>
    change MarkedPath.mk s p q _ = MarkedPath.mk s p q γ
    congr 1

end Poincare4D.H1.Handle.I3U
