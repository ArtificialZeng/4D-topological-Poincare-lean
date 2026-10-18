import FiniteAggregateComparison

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeFiniteCluster
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeCriticalAttachment ProperCobordism ProperJointHandles ProperMorseHandleCharts

/-- Finite original critical values isolate a whole value-fiber, never a point.
The closed band and its positive width are constructed. -/
theorem exists_finite_value_band {X : Type*} (g : X→ℝ) (A : Set X) (hA : A.Finite)
    {u v c : ℝ} (huc : u<c) (hcv : c<v) :
    ∃a : ℝ, 0<a ∧ Icc (c-a) (c+a)⊆Ioo u v ∧
      ∀x∈A,g x∈Icc (c-a) (c+a) → g x=c := by
  have hclosed : IsClosed ((g '' A) \ {c}) := (hA.image g).sdiff.isClosed
  have hc : c∈((g '' A) \ {c})ᶜ := by simp
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp (hclosed.isOpen_compl.mem_nhds hc)
  let a := min ((c-u)/2) (min ((v-c)/2) (d/2))
  have ha : 0<a := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hau : a≤(c-u)/2 := min_le_left _ _
  have hav : a≤(v-c)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have had : a≤d/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨a,ha,?_,?_⟩
  · intro t ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  · intro x hx hgx
    by_contra hne
    have habs : |g x-c|≤a := abs_le.mpr ⟨by linarith [hgx.1],by linarith [hgx.2]⟩
    have hm : g x∈Metric.ball c d := by
      rw [Metric.mem_ball,Real.dist_eq]
      linarith
    exact hball hm ⟨mem_image_of_mem g hx,by simpa using hne⟩

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P)

abbrev CriticalIndex (g : CappedCylinder (U:Set P)→ℝ) (u v : ℝ) :=
  {x | g x∈Icc u v ∧ IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x}

/-- All actual critical points at c in the old slab, not a chosen singleton. -/
abbrev LevelCluster (g : CappedCylinder (U:Set P)→ℝ) (u v c : ℝ) :=
  {p : CriticalIndex U g u v // g p.val=c}

variable {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
  {u v : ℝ} {N : Set (CappedCylinder (U:Set P))} (F : JointFamily U g f₀ f₁ u v N)

@[instance_reducible]
def clusterFintype (c : ℝ) : Fintype (LevelCluster U g u v c) := by
  letI := F.interior.finite.fintype
  exact Fintype.ofFinite _

/-- Merely rewrite the known value of the SAME original chart. Every geometric
field (point, chart, radii and original function) is definitionally retained. -/
def clusterChart (c : ℝ) (i : LevelCluster U g u v c) :
    MorseChart 5 (F.interior.k i.val) (F.interior.hk i.val) c fiveModel g :=
  { F.interior.D i.val with
    normalForm_on := fun y hy => by
      exact ((F.interior.D i.val).normalForm_on y hy).trans
        (congrArg (fun t=>morseNormalForm (F.interior.hk i.val) t y) i.property) }

theorem clusterChart_center (c : ℝ) (i : LevelCluster U g u v c) :
    (clusterChart U F c i).p=i.val.val := F.interior.center i.val

theorem clusterChart_separated (c a : ℝ)
    (q : ∀i : LevelCluster U g u v c,RoundingData (roundingChart (clusterChart U F c i)) a) :
    Pairwise fun i j=>Disjoint (roundingRegion (roundingChart (clusterChart U F c i)) (q i))
      (roundingRegion (roundingChart (clusterChart U F c j)) (q j)) := by
  intro i j hij
  exact (F.interior.separated (fun he=>hij (Subtype.ext he))).mono
    (roundingRegion_inside_original_handle (clusterChart U F c i) (q i))
    (roundingRegion_inside_original_handle (clusterChart U F c j) (q j))

theorem clusterChart_protected (c : ℝ) (i : LevelCluster U g u v c) :
    Disjoint (clusterChart U F c i).χ.target (protectedEnds U F) :=
  interior_chart_avoids_ends U F i.val

/-- Derive exact exhaustive original critical-point coverage for a positive
band from the actual finite critical set supplied by the old joint family. -/
theorem exists_actual_cluster_band {c : ℝ} (huc : u<c) (hcv : c<v) :
    ∃a : ℝ, 0<a ∧ Icc (c-a) (c+a)⊆Ioo u v ∧
      ∀x,g x∈Icc (c-a) (c+a) →
        IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x →
        ∃i : LevelCluster U g u v c,x=(clusterChart U F c i).p := by
  obtain ⟨a,ha,hab,hfiber⟩ := exists_finite_value_band g
    {x | g x∈Icc u v ∧ IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x}
    F.interior.finite huc hcv
  refine ⟨a,ha,hab,?_⟩
  intro x hx hc
  have hband : g x∈Icc u v := ⟨(hab hx).1.le,(hab hx).2.le⟩
  let i : LevelCluster U g u v c := ⟨⟨x,hband,hc⟩,hfiber x ⟨hband,hc⟩ hx⟩
  exact ⟨i,(clusterChart_center U F c i).symm⟩

end Poincare4D.NativeFiniteCluster
