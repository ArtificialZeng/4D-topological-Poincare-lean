import Submission.P4D.Port436
import Submission.P4D.SameOriginalHoleFamily
import Submission.P4D.OriginalPerforatedCarrierCompletion

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Original finite perforated compact extension: actual representatives,
exact coverage and the very same normalized hole family. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology Poincare4D
open scoped Simplicial ContinuousMap
open DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyCellSelection EdwardsKirbyDerivedHandlePair LashofOrderedManifoldCells
open LashofFormalSpatialGerms LashofPointRelativeRepresentatives
open LashofRegularGermSSet (Parameter)
open LashofFiniteOriginalShellAssembly
open DS057OriginalPerforatedCarrier (TopFaces)
namespace LashofActualPerforatedCompactExtension
variable {M : Type} [TopologicalSpace M] [T2Space M]
  {χ : OpenPartialHomeomorph Euclidean4 M} {D K : Set M} {B C : Set Euclidean4}

/-- Exact geometric properties of the constructed shell carrier and its
same normalized closed holes. This is proved below, not an assumed input. -/
def ExactPerforatedGeometry (g : BufferedShellData χ D K B C)
    (d : OriginalHoleFamily g) : Prop :=
  g.carrier = manifoldCarrier g.R g.S g.L g.order χ D g.n \
    (⋃ s : TopFaces g.S g.L, χ '' (g.charts s '' ball 0 (1/4 : ℝ))) ∧
  D ⊆ g.carrier ∧
  Disjoint (manifoldCarrier g.R g.S g.L g.order χ D g.m) d.closedHoles ∧
  Disjoint D d.closedHoles ∧
  (χ '' C) \ d.closedHoles ⊆ g.carrier

theorem exact_perforated_geometry (g : BufferedShellData χ D K B C)
    (d : OriginalHoleFamily g) : ExactPerforatedGeometry g d := by
  let : Finite g.R.faces := g.finiteR.to_subtype
  have hCell : ∀ t ∈ g.S.faces, cell g.R t ⊆ χ.source :=
    fun t ht => (g.selected t ht).1.trans inter_subset_left
  have hDisj : ∀ i : Fin g.n, Disjoint (χ '' cell g.R (g.order i).val) D :=
    fun i => g.avoids _ (g.order i).property.1 (g.order i).property.2
  obtain ⟨_htrace,hlow,hexact,hDholes,_hDdiff,hshell,hcover⟩ :=
    DS057OriginalPerforatedCarrier.original_perforated_carrier
      g.R g.S g.L g.subSR g.subLS g.order g.sorted
      (fun i => (g.selected _ (g.order i).property.1).2.2.2)
      g.m g.cut_le g.cut χ D hCell hDisj g.charts
      (fun s => (g.chartData s).1) (fun s => (g.chartData s).2.1)
      (fun s => (g.chartData s).2.2.1)
      (fun _ => (1/4 : ℝ)) (fun _ => by norm_num) (fun _ => by norm_num)
  have hShell : ∀ s : TopFaces g.S g.L,
      (χ '' cell g.R s.val) \ χ '' (g.charts s '' ball 0 (1/4 : ℝ)) =
        actualShell χ g.R s.val (g.charts s) := by
    intro s
    have h := hshell s
    rw [image_sdiff ((g.charts s).isOpenEmbedding (g.chartData s).1).injective,
      (g.chartData s).2.1] at h
    exact h
  have hHoles : d.closedHoles =
      ⋃ s : TopFaces g.S g.L, χ '' (g.charts s '' closedBall 0 (1/4 : ℝ)) :=
    iUnion_congr (fun s => d.same1 s)
  have hCarrier : g.carrier = manifoldCarrier g.R g.S g.L g.order χ D g.m ∪
      ⋃ s : TopFaces g.S g.L,
        (χ '' cell g.R s.val) \ χ '' (g.charts s '' ball 0 (1/4 : ℝ)) := by
    simp only [BufferedShellData.carrier,hShell]
  refine ⟨hCarrier.trans hexact,?_,?_,?_,?_⟩
  · exact (original_subset_manifoldCarrier g.R g.S g.L g.order χ D g.m).trans
      subset_union_left
  · simpa only [hHoles] using hlow
  · simpa only [hHoles] using hDholes
  · rw [hHoles,hCarrier]
    exact hcover C g.covers

variable [TopologicalSpace.MetrizableSpace M] [ChartedSpace Euclidean4 M]

/-- End-to-end finite extension of the original compact chart piece with
its actual holes removed, retaining the original D and entire hOld. -/
theorem exists_actual_perforated_compact_extension
    (χ : OpenPartialHomeomorph Euclidean4 M) (D K : Set M)
    (B C U : Set Euclidean4) (hD : IsClosed D)
    (hB : IsCompact B) (hBS : B ⊆ χ.source)
    (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U) (hUB : U ⊆ B)
    (hDK : D ⊆ K) (hBK : χ '' B ⊆ K)
    (fOld : LashofRegularGerms.Representative (Parameter ⦋0⦌) M Euclidean4 D)
    (φ : FormalRepresentative (E := Euclidean4) (Parameter ⦋0⦌) M Euclidean4 K)
    (hOld : FormalRepresentative (E := Euclidean4) unitInterval M Euclidean4 D)
    (h₀ : germ (hOld.reparam (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval))) =
      germ (regularDifferentialRepresentative (E := Euclidean4) fOld))
    (h₁ : germ (hOld.reparam (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval))) =
      germ (restrictRepresentative hDK φ)) :
    ∃ (g : BufferedShellData χ D K B C) (d : OriginalHoleFamily g),
      ExactPerforatedGeometry g d ∧
      IntervalRepresentativeComparison fOld (restrictRepresentative g.inside φ) hOld := by
  obtain ⟨g,hg⟩ := exists_buffered_shell_representatives
    χ D K B C U hD hB hBS hC hU hCU hUB hDK hBK fOld φ hOld h₀ h₁
  obtain ⟨d⟩ := exists_same_original_hole_family g
  exact ⟨g,d,exact_perforated_geometry g d,hg⟩

#print axioms exact_perforated_geometry
#print axioms exists_actual_perforated_compact_extension
end LashofActualPerforatedCompactExtension
