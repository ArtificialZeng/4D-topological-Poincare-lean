import Mathlib.Geometry.Manifold.Instances.Sphere

/-! A closed cut disk in a prescribed open patch of a marked sphere.
The exact affine chart formula retains its center and boundary parametrization. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped ContinuousMap Manifold
namespace Poincare4D.H3X

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X]

structure ChartCutDisk (x : X) (G : Set X) where
  disk : C(Metric.closedBall (0 : E) 1,X)
  center : disk ⟨0,Metric.mem_closedBall_self (by norm_num)⟩ = x
  embedded : IsClosedEmbedding disk
  inside : range disk ⊆ G
  affine : ∃ r : ℝ, 0 < r ∧ ∀ p : Metric.closedBall (0 : E) 1,
    chartAt E x (disk p) = chartAt E x x + r • p.val

theorem chart_cut_disk [ProperSpace E] [T2Space X] {G : Set X} (hG : IsOpen G)
    {x : X} (hx : x ∈ G) : Nonempty (ChartCutDisk (E := E) x G) := by
  let χ := chartAt E x
  have hsrc : x ∈ χ.source := mem_chart_source E x
  let O := χ.target ∩ χ.symm ⁻¹' G
  have ho : IsOpen O := χ.isOpen_inter_preimage_symm hG
  have ho₀ : χ x ∈ O := ⟨χ.map_source hsrc,
    by change χ.symm (χ x) ∈ G; rwa [χ.left_inv hsrc]⟩
  obtain ⟨ε,hε,room⟩ := Metric.isOpen_iff.mp ho (χ x) ho₀
  let r : ℝ := ε/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrε : r < ε := by dsimp [r]; linarith
  let ball2 := Metric.closedBall (0 : E) 1
  let aff : C(ball2,E) :=
    ⟨fun p => χ x + r • p.val, continuous_const.add (continuous_const.smul continuous_subtype_val)⟩
  have hm (p : ball2) : aff p ∈ O := by
    apply room
    have hp : ‖p.val‖ ≤ 1 := by simpa only [dist_zero_right] using Metric.mem_closedBall.mp p.property
    change dist (χ x + r • p.val) (χ x) < ε
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le hp).trans_lt hrε
  let disk : C(ball2,X) :=
    ⟨fun p => χ.symm (aff p), χ.symm.continuousOn.comp_continuous aff.continuous (fun p => (hm p).1)⟩
  have hi : Injective disk := by
    intro p q hpq
    have he := χ.symm.injOn (hm p).1 (hm q).1 hpq
    change χ x + r • p.val = χ x + r • q.val at he
    have hs := add_left_cancel he
    apply Subtype.ext
    simpa [smul_smul, hr.ne'] using congrArg (fun v : E => r⁻¹ • v) hs
  letI : CompactSpace ball2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  refine ⟨⟨disk,?_,disk.continuous.isClosedEmbedding hi,?_,r,hr,?_⟩⟩
  · change χ.symm (χ x + r • (0 : E)) = x
    simpa using χ.left_inv hsrc
  · rintro _ ⟨p,rfl⟩
    exact (hm p).2
  · intro p
    exact χ.right_inv (hm p).1

abbrev LocalSphere2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

theorem clean_disk_in_sphere_patch (G : Set LocalSphere2) (hG : IsOpen G)
    (x : LocalSphere2) (hx : x ∈ G) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]⟩
    Nonempty (ChartCutDisk (E := EuclideanSpace ℝ (Fin 2)) x G) := by
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]⟩
  exact chart_cut_disk hG hx

#print axioms chart_cut_disk
#print axioms clean_disk_in_sphere_patch
end Poincare4D.H3X
