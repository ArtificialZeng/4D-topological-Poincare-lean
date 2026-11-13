import H3SanityR4
import H45Assembly
import OneChunkTarget
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.H3.RevH3R4Initial
open Poincare4D.H2R5 (BlueprintCore)
open Section10Skeleton H2R5Port H2R5PortBridge OriginalCountableMorseDecomposition
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E}
theorem selected_zero : Section10SkeletonR3.selectedTailR3 E 0 = univ := by
  simp [Section10SkeletonR3.selectedTailR3, E.selected.zero, E.raw.zero]
theorem normalized_tail (h0 : Bc.selectedIndex 0 = 0) :
    E.raw.tail (Bc.raw.tailIndex 0) = univ := by
  rw [Bc.index_eq, h0, E.selected.zero, E.raw.zero]
-- Strictness by itself permits dropping the initial whole region.
example : StrictMono (fun n : ℕ => n+1) ∧ (fun n : ℕ => n+1) 0 ≠ 0 := by
  constructor
  · intro a b h; change a+1 < b+1; omega
  · decide

theorem towers_empty (G : CellularExportR4 Bc) {T : RawMiddle Bc} (A : H3aCertificateR3 T) :
    IsEmpty (Fin (T.Bconstructed 0).count) := ⟨fun j => no_B0_towerR4 G A j⟩

section Port
variable {T : RawMiddleR3 Bc} {N : PassNormalizationR3 T}
  {J : RequestFamilyR3 T} {H : ReturnedFamilyR3 J} {M : PrescribedMotionR3 H}
theorem port_removed_empty (G : CellularExportR4 Bc) (I : WhitneyActionR3 N H M) :
    I.removed 0 = ∅ := port_removed_zeroR4 G I
end Port
end Poincare4D.H3.RevH3R4Initial

namespace Poincare4D.Section10H6.RevH3R4InitialLegacy
open Section10Skeleton Section10SkeletonR3 OriginalCountableMorseDecomposition
open Section10RequestBridge
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {B : BlueprintR3 E} {T : RawMiddle B} {N : PassNormalization T}
  {C : PostPassConfiguration N} {X : PostPassTowers N C} {J : RequestFamily N C X}
  {H : ReturnedFamilyR3 J.toLegacy} {M : PrescribedMotionR3 H}
theorem removed_empty (h0 : (B.raw.Bhandles 0).three = 0)
    (I : WhitneyActionR3 (N.toLegacy X) H M) : I.removed 0 = ∅ := by
  ext p
  simp only [WhitneyActionR3.removed, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false]
  rintro ⟨k, _⟩
  exact (Fin.cast h0 k).elim0
end Poincare4D.Section10H6.RevH3R4InitialLegacy
#print axioms Poincare4D.H3.RevH3R4Initial.normalized_tail
#print axioms Poincare4D.H3.RevH3R4Initial.towers_empty
#print axioms Poincare4D.H3.formula0_uniqueR4
#print axioms Poincare4D.H3.RevH3R4Initial.port_removed_empty
#print axioms Poincare4D.Section10H6.RevH3R4InitialLegacy.removed_empty
