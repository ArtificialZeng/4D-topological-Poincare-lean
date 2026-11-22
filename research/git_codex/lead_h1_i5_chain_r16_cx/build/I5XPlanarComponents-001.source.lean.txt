import I5XPairedContour
import DifferentialGeometry.Topology.PlanarJordan.RegularCurve
import DifferentialGeometry.Topology.PlanarJordan.InnermostDisk

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open DifferentialGeometry.Topology.PlanarJordan

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem planar_component_smooth_circle {B X : Set (W U)} {N : NeatFrontier U X}
    (D : I5C.TransverseInteriorDisk X N B) (C : I5C.interiorMeetComps X D) :
    ∃ γ : AddCircle (1 : ℝ) → Disk 2,
      Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Disk 2) ∞ γ ∧ range γ = C.val := by
  let L := I5C.interiorMeet X D
  obtain ⟨z, hz, hC⟩ := C.property
  let z₀ : L := ⟨z,hz⟩
  let : LocallyConnectedSpace L := I5C.interiorMeet_locallyConnectedSpace D
  let : CompactSpace L := isCompact_iff_compactSpace.mp (I5C.interiorMeet_isCompact D)
  have hcc : C.val = Subtype.val '' connectedComponent z₀ :=
    hC.trans (connectedComponentIn_eq_image hz)
  have hcompact : IsCompact C.val := by
    rw [hcc]
    exact (isClosed_connectedComponent (x := z₀)).isCompact.image continuous_subtype_val
  have hconn : IsConnected C.val := by
    rw [hcc]
    exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  have hop : IsOpen (connectedComponent z₀) := isOpen_connectedComponent
  obtain ⟨V, hV, hv⟩ := (isOpen_induced_iff (f := (Subtype.val : L → Disk 2))).mp hop
  let O := V ∩ ball (0 : Disk 2) 1
  let g := N.ρ ∘ D.map
  have hO : IsOpen O := hV.inter isOpen_ball
  have heq : {w | w ∈ O ∧ g w = N.c} = C.val := by
    rw [hcc]
    ext w
    constructor
    · rintro ⟨⟨hwV, hwb⟩, hg⟩
      have hL : w ∈ L := ⟨hwb, (Set.ext_iff.mp (neat_frontier_eq N) (D.map w)).mpr hg⟩
      refine ⟨⟨w,hL⟩, ?_, rfl⟩
      rw [← hv]
      exact hwV
    · rintro ⟨v, hvC, rfl⟩
      have hvV : v.val ∈ V := show v ∈ Subtype.val ⁻¹' V from hv.symm ▸ hvC
      exact ⟨⟨hvV, v.property.1⟩, (Set.ext_iff.mp (neat_frontier_eq N) (D.map v.val)).mp v.property.2⟩
  have hg : ContDiff ℝ ∞ g := (N.smooth.comp D.smooth).contDiff
  have hreg (w : Disk 2) (hw : w ∈ O) (h : g w = N.c) : fderiv ℝ g w ≠ 0 :=
    D.transverse_level w (ball_subset_closedBall hw.2)
      ((Set.ext_iff.mp (neat_frontier_eq N) (D.map w)).mpr h)
  obtain ⟨γ, hγ, hrange⟩ := exists_circle_embedding_of_isCompact_isConnected_regular_level
    (by simp [Disk]) hO hg.contDiffOn (heq.symm ▸ hcompact) (heq.symm ▸ hconn) hreg
  exact ⟨γ, hγ, hrange.trans heq⟩

theorem planar_components_disjoint {B X : Set (W U)} {N : NeatFrontier U X}
    (D : I5C.TransverseInteriorDisk X N B) :
    Pairwise (fun C C' : I5C.interiorMeetComps X D => Disjoint C.val C'.val) := by
  intro C C' hne
  obtain ⟨x, hx, hc⟩ := C.property
  obtain ⟨y, hy, hc'⟩ := C'.property
  apply disjoint_left.mpr
  intro z hz hz'
  rw [hc, connectedComponentIn_eq_image hx] at hz
  rw [hc', connectedComponentIn_eq_image hy] at hz'
  obtain ⟨z₁, hz₁, he₁⟩ := hz
  obtain ⟨z₂, hz₂, he₂⟩ := hz'
  have hzz : z₁ = z₂ := Subtype.ext (he₁.trans he₂.symm)
  subst z₂
  apply hne
  apply Subtype.ext
  rw [hc, connectedComponentIn_eq_image hx, hc', connectedComponentIn_eq_image hy]
  exact congrArg (Set.image Subtype.val) ((connectedComponent_eq hz₁).trans (connectedComponent_eq hz₂).symm)

end Poincare4D.H1.Handle.I5X
