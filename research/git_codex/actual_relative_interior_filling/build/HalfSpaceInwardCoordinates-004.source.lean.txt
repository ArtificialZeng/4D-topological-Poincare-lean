import RelativeInteriorTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualRelativeInteriorFilling
open ManifoldRelativeImmersion

abbrev HFour := EuclideanHalfSpace 4

/-- The native subtype metric, with its original subtype topology. -/
instance halfSpaceMetric : MetricSpace HFour :=
  inferInstanceAs (MetricSpace {x : EuclideanSpace ℝ (Fin 4) // 0≤x 0})
def inwardVector : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1

def inward (p : HFour) (s : NNReal) : HFour :=
  ⟨p.val+(s:ℝ) • inwardVector,by
    change 0≤(p.val+(s:ℝ) • inwardVector) 0
    simpa [inwardVector] using add_nonneg p.property s.property⟩

theorem inward_zero (p : HFour) : inward p 0=p := by
  apply Subtype.ext
  simp [inward]

theorem continuous_inward : Continuous (fun p : HFour×NNReal => inward p.1 p.2) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_fst).add
    ((continuous_subtype_val.comp continuous_snd).smul continuous_const)

theorem inward_dist (p : HFour) (s : NNReal) : dist (inward p s) p=(s:ℝ) := by
  change dist (p.val+(s:ℝ) • inwardVector) p.val=(s:ℝ)
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul]
  simp [inwardVector]

theorem halfspace_interior_iff (p : HFour) : JFour.IsInteriorPoint p ↔ 0<p.val 0 := by
  change p.val∈interior (range (𝓡∂ 4)) ↔ 0<p.val 0
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  rfl

theorem inward_interior (p : HFour) (s : NNReal) (hs : 0<(s:ℝ)) :
    JFour.IsInteriorPoint (inward p s) := by
  rw [halfspace_interior_iff]
  change 0<(p.val+(s:ℝ) • inwardVector) 0
  simpa [inwardVector] using add_pos_of_nonneg_of_pos p.property hs

theorem inward_preserves_interior (p : HFour) (s : NNReal)
    (hp : JFour.IsInteriorPoint p) : JFour.IsInteriorPoint (inward p s) := by
  rw [halfspace_interior_iff] at hp ⊢
  change 0<(p.val+(s:ℝ) • inwardVector) 0
  simpa [inwardVector] using add_pos_of_pos_of_nonneg hp s.property

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace HFour X] [IsManifold JFour ∞ X]

/-- Genuine boundary charts, rather than full Euclidean charts which would
already exclude the boundary points that this construction has to move. -/
def actualHalfspaceChart (x : X) : PartialDiffeomorph JFour JFour X HFour ∞ where
  toPartialEquiv := (chartAt HFour x).toPartialEquiv
  open_source := (chartAt HFour x).open_source
  open_target := (chartAt HFour x).open_target
  contMDiffOn_toFun := contMDiffOn_chart
  contMDiffOn_invFun := contMDiffOn_chart_symm

theorem mem_actualHalfspaceChart_source (x : X) : x∈(actualHalfspaceChart x).source :=
  mem_chart_source HFour x

theorem inverse_chart_interior (e : PartialDiffeomorph JFour JFour X HFour ∞)
    (y : HFour) (hy : y∈e.target) (hi : JFour.IsInteriorPoint y) :
    JFour.IsInteriorPoint (e.symm y) :=
  ((e.symm.isLocalDiffeomorphAt JFour JFour ∞ hy).isInteriorPoint_iff (by simp)).mp hi

end Poincare4D.ActualRelativeInteriorFilling
