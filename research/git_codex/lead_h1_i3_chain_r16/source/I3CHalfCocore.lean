import I3CPaired
import I3AInv2Preservation

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport H1I2
open I3A (interiorStratum_disjoint_side sideSet_disjoint_of_ne)
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {k : ℕ} {s : Side}

theorem halfCocoreDom_eq :
    cocoreDom (.half s) k = closedBall (0 : CD k) 1 ∩ {x | 0 ≤ x.2} := rfl

theorem halfCocoreDom_convex : Convex ℝ (cocoreDom (.half s) k) :=
  (convex_closedBall _ _).inter
    ((convex_Ici 0).linear_preimage (LinearMap.snd ℝ (Disk (4-k)) ℝ))

theorem halfCocoreDom_zero : (0 : CD k) ∈ cocoreDom (.half s) k := by
  simp [cocoreDom]

theorem halfCocoreDom_boundary_pathConnected :
    IsPathConnected (sphere (0 : CD k) 1 ∩ cocoreDom (.half s) k) := by
  let S := sphere (0 : CD k) 1 ∩ cocoreDom (.half s) k
  let c : CD k := (0,1)
  have hTop (v : Disk (4-k)) (hv : ‖v‖ ≤ 1) : (v,1) ∈ S := by
    have hh : ‖(v, (1 : ℝ))‖ = 1 := by
      rw [Prod.norm_def, norm_one,max_eq_right hv]
    exact ⟨mem_sphere_zero_iff_norm.mpr hh,mem_closedBall_zero_iff.mpr hh.le,(show 0 ≤ (1 : ℝ) from zero_le_one)⟩
  have hc : c ∈ S := hTop 0 (by simp)
  refine ⟨c,hc,?_⟩
  intro q hq
  have hqN : max ‖q.1‖ |q.2| = 1 := by
    simpa [Prod.norm_def,Real.norm_eq_abs] using mem_sphere_zero_iff_norm.mp hq.1
  have hq₀ : 0 ≤ q.2 := hq.2.2
  have hq₁ : q.2 ≤ 1 := (le_abs_self _).trans ((le_max_right _ _).trans hqN.le)
  have hqB : ‖q.1‖ ≤ 1 := (le_max_left _ _).trans hqN.le
  have hJoinTop : JoinedIn S c (q.1,1) := by
    have hball : IsPathConnected (closedBall (0 : Disk (4-k)) 1) :=
      (convex_closedBall _ _).isPathConnected ⟨0, by simp⟩
    obtain ⟨p,hp⟩ := hball.joinedIn 0 (by simp) q.1 (mem_closedBall_zero_iff.mpr hqB)
    exact ⟨p.map (continuous_id.prodMk continuous_const),
      fun t => hTop _ (mem_closedBall_zero_iff.mp (hp t))⟩
  suffices JoinedIn S (q.1,1) q from hJoinTop.trans this
  by_cases he : q.2 = 1
  · have eq : (q.1, (1 : ℝ)) = q := Prod.ext rfl he.symm
    exact eq ▸ JoinedIn.refl (hTop _ hqB)
  · have hqB' : ‖q.1‖ = 1 := by
      rw [abs_of_nonneg hq₀] at hqN
      rcases max_choice ‖q.1‖ q.2 with h | h
      · exact h.symm.trans hqN
      · exact False.elim (he (h.symm.trans hqN))
    have hseg : IsPathConnected (Icc q.2 1) :=
      (convex_Icc _ _).isPathConnected ⟨q.2,le_rfl,hq₁⟩
    obtain ⟨p,hp⟩ := hseg.joinedIn 1 ⟨hq₁,le_rfl⟩ q.2 ⟨le_rfl,hq₁⟩
    refine ⟨p.map (continuous_const.prodMk continuous_id),?_⟩
    intro t
    have ht₀ : 0 ≤ p t := hq₀.trans (hp t).1
    have hn : ‖(q.1,p t)‖ = 1 := by
      rw [Prod.norm_def,Real.norm_eq_abs,hqB',abs_of_nonneg ht₀,max_eq_left (hp t).2]
    exact ⟨mem_sphere_zero_iff_norm.mpr hn,mem_closedBall_zero_iff.mpr hn.le,ht₀⟩

theorem halfCocoreDom_rim_pathConnected (hk : k ≤ 2) :
    IsPathConnected ((sphere (0 : CD k) 1 ∩ cocoreDom (.half s) k) ∩ {q | q.2 = 0}) := by
  have he : ((fun x : Disk (4-k) => (x,(0 : ℝ))) '' sphere 0 1) =
      ((sphere (0 : CD k) 1 ∩ cocoreDom (.half s) k) ∩ {q | q.2 = 0}) := by
    ext q
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hn : ‖(x,(0 : ℝ))‖ = 1 := by simp [Prod.norm_def,mem_sphere_zero_iff_norm.mp hx]
      exact ⟨⟨mem_sphere_zero_iff_norm.mpr hn,mem_closedBall_zero_iff.mpr hn.le,(show (0 : ℝ) ≤ 0 from le_rfl)⟩,rfl⟩
    · rintro ⟨hq,hz⟩
      have hz' : q.2 = 0 := hz
      have hn : ‖q‖ = 1 := mem_sphere_zero_iff_norm.mp hq.1
      rw [Prod.norm_def,hz',norm_zero,max_eq_left (norm_nonneg q.1)] at hn
      exact ⟨q.1,mem_sphere_zero_iff_norm.mpr hn,Prod.ext rfl hz'.symm⟩
  rw [← he]
  apply IsPathConnected.image _ (continuous_id.prodMk continuous_const)
  apply isPathConnected_sphere _ _ zero_le_one
  rw [← Module.finrank_eq_rank]
  simpa using (show 1 < 4 - k by omega)

theorem halfCocore_side_read {Y T O : Set (W U)}
    (C : CocoreR2 Y T O (.half s) k) {q : CD k} (hq : q ∈ cocoreDom (.half s) k)
    {t : Side} (hSide : C.map q ∈ sideSet U t) : s = t ∧ q.2 = 0 := by
  have hq' : 0 ≤ q.2 := hq.2
  rcases eq_or_lt_of_le hq' with he | hp
  · have hS := C.in_stratum.1 ⟨q,⟨hq,he.symm⟩,rfl⟩
    exact ⟨by by_contra h; exact Set.disjoint_left.mp (sideSet_disjoint_of_ne h) hS hSide,he.symm⟩
  · have hI := C.in_stratum.2 ⟨q,⟨hq,hp⟩,rfl⟩
    exact False.elim (Set.disjoint_left.mp (interiorStratum_disjoint_side t) hI hSide)

end Poincare4D.H1.Handle.I3C
