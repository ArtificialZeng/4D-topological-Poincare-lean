import LocalModelPairEquivalences
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RadialHomotopy
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.EuclideanLocalVanishing

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace ContinuousMap
open scoped Classical
namespace Poincare4D.ActualAllStrataLocalTwoPair
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle

abbrev NegativePlane (k : ℕ) := EuclideanSpace ℝ (Fin k)

def diskValue (k : ℕ) : C(ClosedCell k,NegativePlane k) := ⟨Subtype.val,continuous_subtype_val⟩

theorem diskValue_maps (k : ℕ) : MapsTo (diskValue k) (negativeBoundary k)
    ({0}ᶜ : Set (NegativePlane k)) := by
  intro q hq hzero
  have hn : ‖q.val‖=1 := hq
  change q.val=0 at hzero
  rw [hzero,norm_zero] at hn
  norm_num at hn

def diskValueHomotopyEquiv (k : ℕ) : ClosedCell k ≃ₕ NegativePlane k where
  toFun := diskValue k
  invFun := ContinuousMap.const _ (diskZero k)
  left_inv := ⟨{
    toFun := fun p => contractPositiveDisk k p.1 p.2
    continuous_toFun := continuous_contractPositiveDisk k
    map_zero_left := fun q => by
      apply Subtype.ext
      change (0 : ℝ) • q.val=0
      exact zero_smul ℝ _
    map_one_left := fun q => by
      apply Subtype.ext
      change (1 : ℝ) • q.val=q.val
      exact one_smul ℝ _ }⟩
  right_inv := ⟨{
    toFun := fun p => p.1.val • p.2
    continuous_toFun := (continuous_subtype_val.comp continuous_fst).smul continuous_snd
    map_zero_left := fun x => by
      change (0 : ℝ) • x=0
      exact zero_smul ℝ _
    map_one_left := fun x => by
      change (1 : ℝ) • x=x
      exact one_smul ℝ _ }⟩

def negativeBoundarySphereHomeomorph (k : ℕ) :
    negativeBoundary k ≃ₜ Metric.sphere (0 : NegativePlane k) 1 where
  toFun q := ⟨q.val.val,by
    change dist q.val.val 0=1
    rw [dist_zero_right]
    exact q.property⟩
  invFun q := ⟨⟨q.val,by
      have h : ‖q.val‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using q.property
      exact h.le⟩,by
        change ‖q.val‖=1
        simpa only [Metric.mem_sphere,dist_zero_right] using q.property⟩
  left_inv q := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv q := by apply Subtype.ext; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The ACTUAL boundary inclusion is the same unit-radius radial inverse,
including the empty negative sphere in dimension zero. -/
theorem diskValue_boundary_homology_bijective (k n : ℕ) :
    Bijective (integralSingularHomologyMap n
      (singularPairRestriction (diskValue k) (diskValue_maps k))) := by
  let E := (negativeBoundarySphereHomeomorph k).toHomotopyEquiv.trans
    (puncturedSpaceSphereHomotopyEquiv (NegativePlane k)).symm
  have he : E.toFun=singularPairRestriction (diskValue k) (diskValue_maps k) := by
    apply ContinuousMap.ext
    intro q
    apply Subtype.ext
    exact puncturedSpaceSphereHomotopyEquiv_inv_apply (NegativePlane k)
      (negativeBoundarySphereHomeomorph k q)
  rw [←he]
  exact (integralSingularHomologyHomotopyEquiv n E).bijective

/-- Actual closed-disk boundary pair to the actual Euclidean point-complement
pair, induced by the literal vector inclusion. -/
theorem diskValue_relative_bijective (k n : ℕ) :
    Bijective (integralRelativeHomologyMap n (diskValue k) (diskValue_maps k)) := by
  apply integralRelativeHomologyMap_bijective_of_absolute_and_subspace
  · intro d
    exact (integralSingularHomologyHomotopyEquiv d (diskValueHomotopyEquiv k)).bijective
  · intro d
    exact diskValue_boundary_homology_bijective k d

/-- ALL negative dimensions off degree two. Dimensions zero and one use the
actual low-dimensional local vanishing theorem; no empty/nonempty exception. -/
theorem closedDisk_relative_two_subsingleton (k : ℕ) (hk : k≠2) :
    Subsingleton (integralRelativeHomology 2 (negativeBoundary k)) := by
  have hlocal : Subsingleton (integralLocalHomology 2 (0 : NegativePlane k)) := by
    by_cases hsmall : k<2
    · exact integralLocalHomology_subsingleton_of_finrank_lt 2 (by simpa using hsmall) 0
    · exact integralEuclideanLocalZero_subsingleton (NegativePlane k) (k-2) 2
        (by
          have hd : Module.finrank ℝ (NegativePlane k)=k := by simp [NegativePlane]
          rw [hd]
          omega)
        (by omega)
  let := hlocal
  refine ⟨fun a b => (diskValue_relative_bijective k 2).injective ?_⟩
  exact Subsingleton.elim _ _

#print axioms diskValue_relative_bijective
#print axioms closedDisk_relative_two_subsingleton
end Poincare4D.ActualAllStrataLocalTwoPair
