import ActualSeamChartOverlap
import ActualRetainedStableBoundary

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualStableStage
open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CoreCassonTarget (NoTerminalVertices)
open PlacementContractR3 (SBDefiningData Stage stageMap)
open ActualSBDefining
open CorrectedPresentation
open CassonDesignRealization.ArbitraryTree (actualFiniteModel)
open DifferentialGeometry.Manifold.Homeomorph
  (pullbackChartedSpace instIsManifoldPullback contMDiff_pullback contMDiff_symm_pullback)

@[instance_reducible] def exteriorCharts (T : LevelTree) (n : ℕ) : ChartedSpace (EuclideanHalfSpace 4) (Exterior T n) :=
  letI := (ActualExplicitSeam.smoothStage T n).charts
  pullbackChartedSpace (actualFiniteModel T n).symm

/-- The original defining record with the explicit stage atlas and its literal exterior transport. -/
def definingData (T : LevelTree) (hT : NoTerminalVertices T) : SBDefiningData T :=
  { actualSBDefiningData T hT with
    smoothStage := ActualExplicitSeam.smoothStage T
    exteriorCharts := exteriorCharts T
    exteriorManifold := fun n => by
      let : ChartedSpace (EuclideanHalfSpace 4) (Stage T n) := (ActualExplicitSeam.smoothStage T n).charts
      let : IsManifold (𝓡∂ 4) ∞ (Stage T n) := (ActualExplicitSeam.smoothStage T n).manifold
      exact instIsManifoldPullback (I := 𝓡∂ 4) (n := ∞) (actualFiniteModel T n).symm
    finite_forward := fun n => by
      let : ChartedSpace (EuclideanHalfSpace 4) (Stage T n) := (ActualExplicitSeam.smoothStage T n).charts
      let : IsManifold (𝓡∂ 4) ∞ (Stage T n) := (ActualExplicitSeam.smoothStage T n).manifold
      let : ChartedSpace (EuclideanHalfSpace 4) (Exterior T n) := exteriorCharts T n
      have hs := contMDiff_symm_pullback (I := 𝓡∂ 4) (n := ∞) (actualFiniteModel T n).symm
      rw [Homeomorph.symm_symm] at hs
      exact hs
    finite_inverse := fun n => by
      let : ChartedSpace (EuclideanHalfSpace 4) (Stage T n) := (ActualExplicitSeam.smoothStage T n).charts
      let : IsManifold (𝓡∂ 4) ∞ (Stage T n) := (ActualExplicitSeam.smoothStage T n).manifold
      let : ChartedSpace (EuclideanHalfSpace 4) (Exterior T n) := exteriorCharts T n
      exact contMDiff_pullback (I := 𝓡∂ 4) (n := ∞) (actualFiniteModel T n).symm }

variable {T : LevelTree} (hT : NoTerminalVertices T)

theorem region_eq : (definingData T hT).region = definingRegion T := rfl

theorem finiteModel_eq (n : ℕ) : (definingData T hT).finiteModel n = actualFiniteModel T n := rfl

theorem smoothStage_eq (n : ℕ) :
    (definingData T hT).smoothStage n = ActualExplicitSeam.smoothStage T n := rfl

theorem finiteModel_val (n : ℕ) (x : Stage T n) :
    ((definingData T hT).finiteModel n x).val = x.val := rfl

theorem finitePoint_stageMap {n m : ℕ} (h : n ≤ m) (x : Stage T n) :
    (definingData T hT).finitePoint m (stageMap T h x) =
      (definingData T hT).finitePoint n x := rfl

/-- The actual open subset of the original root handle used by stage n. -/
def stableCarrier (n : ℕ) : Opens (PlacementContractR3.FullHandle T) :=
  ⟨rawRetained (definingData T hT) ∩ outsideLevel (definingData T hT) n,
    (isOpen_rawRetained _).inter (isOpen_outsideLevel _ _)⟩

/-- Pull that same open subset back to any finite stage. -/
def stableDomain (n m : ℕ) : Opens (Stage T m) :=
  ⟨(fun x => ((definingData T hT).finiteModel m x).val) ⁻¹' (stableCarrier hT n),
    (stableCarrier hT n).isOpen.preimage (continuous_subtype_val.comp (actualFiniteModel T m).continuous)⟩

theorem stable_iff (n : ℕ) (x : Stage T n) :
    (definingData T hT).stableFinitePoint n x ↔ x ∈ stableDomain hT n n :=
  actual_stableFinitePoint_iff _ (region_eq hT) n x

theorem mem_stableDomain_stageMap {n m k : ℕ} (h : m ≤ k) {x : Stage T m} :
    stageMap T h x ∈ stableDomain hT n k ↔ x ∈ stableDomain hT n m :=
  Iff.rfl

theorem stableDomain_mono (k : ℕ) {n m : ℕ} (h : n ≤ m) :
    (stableDomain hT n k : Set (Stage T k)) ⊆ stableDomain hT m k := by
  intro x hx
  refine ⟨hx.1, fun hm => hx.2 ?_⟩
  exact CassonDesignRealization.ArbitraryTree.InfiniteCorrected.antitone_levelSet T (Nat.succ_le_succ h) hm

theorem mem_range_stageMap_of_stableDomain {n m : ℕ} (h : n ≤ m)
    {x : Stage T m} (hx : x ∈ stableDomain hT n m) :
    x ∈ range (stageMap T h) := by
  let u : Exterior T n :=
    ⟨x.val, fun hu => hx.2 (by
      obtain ⟨v,hv⟩ := mem_iUnion.mp hu
      exact mem_iUnion.mpr ⟨v, interior_subset hv⟩)⟩
  refine ⟨(actualFiniteModel T n).symm u, Subtype.ext ?_⟩
  exact congrArg (fun p : Exterior T n => p.val) ((actualFiniteModel T n).apply_symm_apply u)

end Poincare4D.ActualStableStage
