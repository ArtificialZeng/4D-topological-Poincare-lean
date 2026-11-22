import H3XBandTopology

/-! A nonzero parallel sheet in the actual normal tube. At a clean belt
point, the normal segment to a sufficiently small translate stays in
the specified open region. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H3X
open OriginalCountableMorseDecomposition Section10Skeleton
open DifferentialGeometry.Topology (Disk)
open CompactTriadInterface (zeroDisk)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {Z : RelTriad U}

def Relative23.parallelSphere (Q : Relative23 Z) (k : Fin Q.three) (z : Disk 2) :
    C(Sphere2, Q.middle) :=
  (Q.descending_tube k).comp ⟨fun x => (x,z), continuous_id.prodMk continuous_const⟩

theorem Relative23.parallelSphere_embedding (Q : Relative23 Z) (k : Fin Q.three) (z : Disk 2) :
    IsClosedEmbedding (Relative23.parallelSphere Q k z) := by
  refine Continuous.isClosedEmbedding (Relative23.parallelSphere Q k z).continuous ?_
  intro x y he
  exact congrArg Prod.fst ((Q.descending_tube_emb k).injective he)

structure CleanParallelSegment (Q : Relative23 Z) (k : Fin Q.three)
    (x : Sphere2) (G : Set Q.middle) where
  offset : Disk 2
  nonzero : offset.val ≠ 0
  segment : Path (Q.descending k x) (Relative23.parallelSphere Q k offset x)
  clean : ∀ t, segment t ∈ G

theorem clean_parallel_segment (Q : Relative23 Z) (k : Fin Q.three)
    (x : Sphere2) {G : Set Q.middle} (hG : IsOpen G) (hx : Q.descending k x ∈ G) :
    Nonempty (CleanParallelSegment Q k x G) := by
  let f : C(Disk 2,Q.middle) :=
    (Q.descending_tube k).comp ⟨fun z => (x,z), continuous_const.prodMk continuous_id⟩
  have h0 : zeroDisk 2 ∈ f ⁻¹' G := by
    change Q.descending_tube k (x,zeroDisk 2) ∈ G
    rwa [Q.descending_core k x (zeroDisk 2) rfl]
  obtain ⟨ε,hε,room⟩ := Metric.isOpen_iff.mp (hG.preimage f.continuous) _ h0
  obtain ⟨u,hu⟩ := (unitSphere_pathConnected (n := 2) (by decide)).nonempty
  have hunit : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
  let r : ℝ := min (ε/2) (1/2)
  have hr : 0 < r := lt_min (by linarith) (by norm_num)
  have hrε : r < ε := (min_le_left _ _).trans_lt (by linarith)
  have hr1 : r ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let v := r • u
  have hv : ‖v‖ = r := by simp [v, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hunit]
  have hv0 : v ≠ 0 := by
    intro he
    rw [he, norm_zero] at hv
    exact hr.ne hv
  have hzMem : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,hv]
    exact hr1
  let z : Disk 2 := ⟨v,hzMem⟩
  have hn (t : unitInterval) : ‖t.val • v‖ ≤ r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1, hv]
    exact mul_le_of_le_one_left hr.le t.property.2
  have axisMem (t : unitInterval) :
      t.val • v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (hn t).trans hr1
  let axis : C(unitInterval,Disk 2) :=
    ⟨fun t => ⟨t.val • v,axisMem t⟩,
      (continuous_subtype_val.smul continuous_const).subtype_mk axisMem⟩
  have hAxis0 : axis 0 = zeroDisk 2 := Subtype.ext (by simp [axis,zeroDisk])
  have hAxis1 : axis 1 = z := Subtype.ext (by simp [axis,z])
  have hAxis {t : unitInterval} : axis t ∈ Metric.ball (zeroDisk 2) ε := by
    change dist (t.val • v) 0 < ε
    rw [dist_zero_right]
    exact (hn t).trans_lt hrε
  let γ : Path (Q.descending k x) (Relative23.parallelSphere Q k z x) :=
    ⟨f.comp axis, by
        change Q.descending_tube k (x,axis 0) = Q.descending k x
        rw [hAxis0, Q.descending_core k x (zeroDisk 2) rfl],
      by
        change Q.descending_tube k (x,axis 1) = Q.descending_tube k (x,z)
        rw [hAxis1]⟩
  exact ⟨⟨z,hv0,γ,fun _ => room hAxis⟩⟩

#print axioms Relative23.parallelSphere_embedding
#print axioms clean_parallel_segment
end Poincare4D.H3X
