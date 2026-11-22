import ARCActualConnectorAxial
import ARCActualConnectorHeight

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric Filter
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2.ARCTransport
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {X : Set (W U)} {A : ArcRequest X} {N : NeatFrontier U X}

theorem connectorLine_contDiff :
    ContDiff ℝ ∞ (fun s : ℝ => (EuclideanSpace.single 0 s : Disk 1)) := by
  have he : (fun s : ℝ => (EuclideanSpace.single 0 s : Disk 1)) =
      fun s : ℝ => s • (EuclideanSpace.single 0 1 : Disk 1) := by
    funext s
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [EuclideanSpace.single]
  rw [he]
  exact contDiff_id.smul contDiff_const

theorem connector_seed_read_smooth (C : TargetCollar N A) (D : Prepared N A C) :
    ContDiffOn ℝ ∞ (fun t : ℝ => C.chart (seedTrace D.seed t))
      {t | seedTrace D.seed t ∈ C.chart.source} :=
  (C.smooth_coordinate D.seed.core D.seed.smooth).comp
    connectorLine_contDiff.contDiffOn (fun _ ht => ht)

theorem original_seed_graph_intersection (C : TargetCollar N A) (D : Prepared N A C)
    (K : ActualConnectorCutoff D) (v : EuclideanSpace ℝ (Fin C.dim))
    (hChart : ∀ s ∈ Icc 0 (3*C.ε), connectorPoint K.χ v s ∈ C.chart.target)
    (hAvoid : ∀ t : ℝ, seedTrace D.seed t ∈ C.chart.source → ∀ s : ℝ,
      K.χ s ≠ 0 → C.chart (seedTrace D.seed t) ≠ connectorPoint K.χ v s) :
    (D.seed.core '' coreDom A.placement 1) ∩
      ((fun s => C.chart.symm (connectorPoint K.χ v s)) '' Icc 0 (3*C.ε)) =
      {D.seed.tip} := by
  let L := 3*C.ε
  have hzeroL : K.χ L = 0 := K.zero_off L (fun h => (not_lt_of_ge K.hi_lt.le) h.2)
  have hgraphL : C.chart.symm (connectorPoint K.χ v L) = D.seed.tip := by
    simpa only [connectorPoint,hzeroL,zero_smul,TargetCollar.axis,L] using D.tip.symm
  ext x
  constructor
  · rintro ⟨⟨a,ha,hax⟩,⟨s,hs,hsx⟩⟩
    have hat : seedTrace D.seed (connectorCoord a) = x := by
      simpa only [seedTrace,single_connectorCoord] using hax
    by_cases hmid : s ∈ Ioo K.lo K.hi
    · have hxSource : x ∈ C.chart.source := hsx ▸ C.chart.map_target (hChart s hs)
      have hcoord : C.chart (seedTrace D.seed (connectorCoord a)) = connectorPoint K.χ v s :=
        (congrArg C.chart (hat.trans hsx.symm)).trans (C.chart.right_inv (hChart s hs))
      exact False.elim (hAvoid (connectorCoord a) (hat.symm ▸ hxSource) s
        (ne_of_gt (K.pos s hmid)) hcoord)
    · have haxis : C.axis s = x := by
        simpa only [connectorPoint,K.zero_off s hmid,zero_smul,TargetCollar.axis] using hsx
      have hseed : C.axis s ∈ D.seed.core '' coreDom A.placement 1 :=
        ⟨a,ha,hax.trans haxis.symm⟩
      by_cases hlow : s ≤ K.lo
      · exact False.elim (K.safe_lo s ⟨hs.1,hlow⟩ hseed)
      · have hhigh : K.hi ≤ s := le_of_not_gt (fun h => hmid ⟨lt_of_not_ge hlow,h⟩)
        have hsl : s = L := K.safe_hi s ⟨hhigh,hs.2⟩ hseed
        exact Set.mem_singleton_iff.mpr (haxis.symm.trans ((congrArg C.axis hsl).trans D.tip.symm))
  · intro hx
    have hx' : x = D.seed.tip := hx
    subst x
    exact ⟨⟨right,right_mem_seed_coreDom A,rfl⟩,
      ⟨L,⟨by dsimp [L]; linarith [C.positive],le_rfl⟩,hgraphL⟩⟩

theorem actual_connector_offset (C : TargetCollar N A) (D : Prepared N A C)
    (K : ActualConnectorCutoff D) :
    ∃ (v : EuclideanSpace ℝ (Fin C.dim)) (V : Set ℝ), IsOpen V ∧ Icc 0 (3*C.ε) ⊆ V ∧
      (∀ s ∈ V, connectorPoint K.χ v s ∈ C.chart.target ∧
        (C.chart.symm (connectorPoint K.χ v s)).val ∈ A.support ∧
        connectorSlope C K.χ v s < 0) ∧
      (D.seed.core '' coreDom A.placement 1) ∩
        ((fun s => C.chart.symm (connectorPoint K.χ v s)) '' Icc 0 (3*C.ε)) =
        {D.seed.tip} := by
  obtain ⟨r,hr,V,hV,hI,htube⟩ := connector_height_tube C K.smooth
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin C.dim)) := by
    simpa using (show 2 ≤ C.dim by have := C.three_le; omega)
  obtain ⟨v,hv,hAvoid⟩ :=
    ARC.connector_middle_avoidance_on hdim (connector_seed_read_smooth C D) K.smooth hr
  refine ⟨v,V,hV,hI,htube v hv,?_⟩
  exact original_seed_graph_intersection C D K v (fun s hs => (htube v hv s (hI hs)).1) hAvoid

end Poincare4D.H1.Handle.H1I2.ARCTransport
