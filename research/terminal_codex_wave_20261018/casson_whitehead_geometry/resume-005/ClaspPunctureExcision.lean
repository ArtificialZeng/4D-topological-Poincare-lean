import ClaspComplementHomology
import ClaspFourIntersections
import DifferentialGeometry.Topology.Homology.Relative.DisjointExcision
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeMaps
import Mathlib.Analysis.Convex.Contractible

/-! Actual finite excision for the frozen spanning disk and parallel.
The disk map is not assumed embedded. Its EXACT preimage of the parallel
is removed; the four relative groups are actual singular homology groups.
No local degree or linking formula is assumed here. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.ClaspHomology
open Set Metric Topology ContinuousMap CategoryTheory CategoryTheory.Limits Function
open IndependentSignedClasp ClaspSpanning DifferentialGeometry.Topology

/-- The four actual punctures, in the original parameter disk. -/
def puncturedDisk : Set UnitDisk := (range axisP)ᶜ

def parallelComplementSet (negative : Bool) : Set ClaspSpanning.SphereThree :=
  (range (sphereParallel negative))ᶜ

abbrev ParallelComplement (negative : Bool) := parallelComplementSet negative

/-- Exact preimage theorem; it uses the complete frozen intersection proof,
not a hypothesized intersection list or an integer assigned to a diagram. -/
theorem disk_hits_parallel_iff (negative : Bool) (p : UnitDisk) :
    spanningDisk negative p∈range (sphereParallel negative) ↔ p∈range axisP := by
  constructor
  · rintro ⟨q,hq⟩
    have he : (spanningDisk negative p).val=(parallel negative q).val :=
      (congrArg Subtype.val hq).symm
    obtain ⟨k,hk⟩ := (intersectionEquiv negative).surjective (⟨(p,q),he⟩ : Intersections negative)
    exact ⟨k,congrArg (fun a : Intersections negative => a.val.1) hk⟩
  · rintro ⟨k,rfl⟩
    exact ⟨axisQ k,Subtype.ext (axis_intersection negative k).symm⟩

theorem spanningDisk_mapsTo (negative : Bool) :
    MapsTo (spanningDisk negative) puncturedDisk (parallelComplementSet negative) := by
  intro p hp
  exact fun h => hp ((disk_hits_parallel_iff negative p).mp h)

/-- Actual restricted disk map into the complement of the frozen parallel. -/
def puncturedSpanningDisk (negative : Bool) : C(puncturedDisk,ParallelComplement negative) :=
  singularPairRestriction (spanningDisk negative) (spanningDisk_mapsTo negative)

theorem boundary_avoids_punctures (q : Circle) : boundaryPoint q∈puncturedDisk := by
  rintro ⟨k,hk⟩
  have hi := axisP_interior k
  rw [hk] at hi
  rw [mem_ball_zero_iff] at hi
  simp [boundaryPoint] at hi

/-- The original circle boundary, with the four interior punctures removed. -/
def puncturedBoundary : C(Circle,puncturedDisk) :=
  ⟨fun q => ⟨boundaryPoint q,boundary_avoids_punctures q⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩

/-- The original core, now viewed in the complement of the original parallel. -/
def coreInParallelComplement (negative : Bool) : C(Circle,ParallelComplement negative) :=
  ⟨fun q => ⟨sphereCurve negative q,by
      have h := spanningDisk_mapsTo negative (boundary_avoids_punctures q)
      have he : spanningDisk negative (boundaryPoint q)=sphereCurve negative q :=
        Subtype.ext (spanningDisk_boundary negative q)
      rwa [he] at h⟩,
    (sphereCurve negative).continuous.subtype_mk _⟩

theorem frozen_boundary_factorization (negative : Bool) :
    (puncturedSpanningDisk negative).comp puncturedBoundary=coreInParallelComplement negative := by
  apply ContinuousMap.ext
  intro q
  apply Subtype.ext
  exact Subtype.ext (spanningDisk_boundary negative q)

/-- Fixed disjoint neighborhoods of the actual four disk intersections. -/
def punctureBall (k : Fin 4) : Set UnitDisk := ball (axisP k) (1/1000)

theorem puncture_separation {i j : Fin 4} (hij : i≠j) :
    (1/2:ℝ)≤dist (axisP i) (axisP j) := by
  have hc : (1/2:ℝ)≤|((axisP i:ℂ)-(axisP j:ℂ)).re| ∨
      (1/2:ℝ)≤|((axisP i:ℂ)-(axisP j:ℂ)).im| := by
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | norm_num [axisP]
  change (1/2:ℝ)≤dist (axisP i:ℂ) (axisP j:ℂ)
  rw [dist_eq_norm]
  rcases hc with hr|hi
  · exact hr.trans (Complex.abs_re_le_norm _)
  · exact hi.trans (Complex.abs_im_le_norm _)

theorem punctureBall_open (k : Fin 4) : IsOpen (punctureBall k) := isOpen_ball

theorem punctureBall_disjoint : Pairwise (Disjoint on punctureBall) := by
  intro i j hij
  apply disjoint_left.mpr
  intro p hi hj
  have hi' : dist p (axisP i)<1/1000 := hi
  have hj' : dist p (axisP j)<1/1000 := hj
  have ht := dist_triangle (axisP i) p (axisP j)
  rw [dist_comm (axisP i) p] at ht
  linarith [puncture_separation hij]

theorem puncturedDisk_open : IsOpen puncturedDisk :=
  (finite_range axisP).isClosed.isOpen_compl

theorem punctureBall_cover : (⋃ k, punctureBall k) ∪ puncturedDisk=univ := by
  apply eq_univ_of_forall
  intro p
  by_cases hp : p∈range axisP
  · obtain ⟨k,rfl⟩ := hp
    exact Or.inl (mem_iUnion.mpr ⟨k,by change dist (axisP k) (axisP k)<1/1000; simp⟩)
  · exact Or.inr hp

/-- Actual local relative groups, with the actual punctured subspace. -/
abbrev LocalRelative (k : Fin 4) : ModuleCat ℤ :=
  integralRelativeHomology 2 {p : punctureBall k | p.val∈puncturedDisk}

/-- Excision is instantiated on the original disk and its actual four
punctures. All openness, disjointness, and covering premises are proved. -/
def fourPunctureExcision : (∐ LocalRelative) ≅ integralRelativeHomology 2 puncturedDisk :=
  DifferentialGeometry.Homology.disjointRelativeHomologyIso
    (TopCat.of UnitDisk) punctureBall puncturedDisk integralSingularCoefficients
    punctureBall_open punctureBall_disjoint puncturedDisk_open punctureBall_cover 2

instance unitDisk_contractible : ContractibleSpace UnitDisk :=
  (convex_closedBall (0:ℂ) 1).contractibleSpace ⟨0,by simp⟩

/-- The actual disk relative class associated to an actual circle class.
It is specified by the proved boundary isomorphism of the contractible disk,
not by an assumed value in the knot complement. -/
def diskRelativeClass (c : H1 Circle) : integralRelativeHomology 2 puncturedDisk :=
  (integralRelativeConnectingEquivOfContractible 1 (by decide) puncturedDisk).symm
    (Hmap puncturedBoundary c)

theorem diskRelativeClass_boundary (c : H1 Circle) :
    integralRelativeConnecting 1 puncturedDisk (diskRelativeClass c)=Hmap puncturedBoundary c :=
  (integralRelativeConnectingEquivOfContractible 1 (by decide) puncturedDisk).apply_symm_apply _

/-- Four local classes obtained by actual excision of the actual disk class.
Their integer degrees have NOT been computed by this definition. -/
def localDiskClasses (c : H1 Circle) : (∐ LocalRelative : ModuleCat ℤ) :=
  fourPunctureExcision.inv (diskRelativeClass c)

theorem localDiskClasses_reassemble (c : H1 Circle) :
    fourPunctureExcision.hom (localDiskClasses c)=diskRelativeClass c := by
  exact ConcreteCategory.congr_hom fourPunctureExcision.inv_hom_id (diskRelativeClass c)

/-- The concrete consumer: push the four excised disk classes by the FROZEN
disk map and take the actual relative connecting map. Its output is the
homology of the ORIGINAL core in the ORIGINAL parallel complement.
No intersection-sign-to-homology theorem is an input. -/
theorem frozen_core_from_excised_disk (negative : Bool) (c : H1 Circle) :
    Hmap (coreInParallelComplement negative) c=
      integralRelativeConnecting 1 (parallelComplementSet negative)
        (integralRelativeHomologyMap 2 (spanningDisk negative) (spanningDisk_mapsTo negative)
          (fourPunctureExcision.hom (localDiskClasses c))) := by
  rw [localDiskClasses_reassemble]
  have hn := LinearMap.congr_fun
    (integralRelativeConnecting_natural 1 (spanningDisk negative) (spanningDisk_mapsTo negative))
    (diskRelativeClass c)
  change Hmap (puncturedSpanningDisk negative)
    (integralRelativeConnecting 1 puncturedDisk (diskRelativeClass c))=_ at hn
  rw [diskRelativeClass_boundary,←Hmap_comp,frozen_boundary_factorization] at hn
  exact hn

/-- Actual pair inclusions of each fixed puncture neighborhood. -/
abbrev localInclusion (k : Fin 4) : C(punctureBall k,UnitDisk) :=
  ⟨Subtype.val,continuous_subtype_val⟩

def localRelativeInclusion (k : Fin 4) :
    LocalRelative k →ₗ[ℤ] integralRelativeHomology 2 puncturedDisk :=
  integralRelativeHomologyMap 2 (localInclusion k)
    (A := {p : punctureBall k | p.val∈puncturedDisk}) (fun _ hp => hp)

theorem excision_component (k : Fin 4) :
    Sigma.ι LocalRelative k ≫ fourPunctureExcision.hom=
      ModuleCat.ofHom (localRelativeInclusion k) :=
  DifferentialGeometry.Homology.disjointRelativeHomologyIso_ι_hom
    (TopCat.of UnitDisk) punctureBall puncturedDisk integralSingularCoefficients
    punctureBall_open punctureBall_disjoint puncturedDisk_open punctureBall_cover 2 k

/-- The k-th local RELATIVE HOMOLOGY class, not an assigned local integer. -/
def localDiskClass (c : H1 Circle) (k : Fin 4) : LocalRelative k :=
  ((ModuleCat.coprodIsoDirectSum LocalRelative).hom (localDiskClasses c)) k

theorem localDiskClasses_sum (c : H1 Circle) :
    localDiskClasses c=∑ k, (Sigma.ι LocalRelative k) (localDiskClass c k) := by
  let e := ModuleCat.coprodIsoDirectSum LocalRelative
  have he := DirectSum.sum_univ_of (e.hom (localDiskClasses c))
  have hh := congrArg e.inv he
  rw [map_sum] at hh
  have hi (k : Fin 4) (a : LocalRelative k) :
      e.inv (DirectSum.of (fun i => LocalRelative i) k a)=(Sigma.ι LocalRelative k) a :=
    ConcreteCategory.congr_hom (ModuleCat.lof_coprodIsoDirectSum_inv LocalRelative k) a
  simp only [hi] at hh
  have hc : e.inv (e.hom (localDiskClasses c))=localDiskClasses c :=
    ConcreteCategory.congr_hom e.hom_inv_id _
  rw [hc] at hh
  exact hh.symm

theorem diskRelativeClass_sum (c : H1 Circle) :
    diskRelativeClass c=∑ k, localRelativeInclusion k (localDiskClass c k) := by
  rw [←localDiskClasses_reassemble c,localDiskClasses_sum,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact ConcreteCategory.congr_hom (excision_component k) (localDiskClass c k)

/-- A local contribution, computed by actual pair inclusions, actual push
through the frozen spanning disk, and the singular connecting map. -/
def localContribution (negative : Bool) (k : Fin 4) :
    LocalRelative k →ₗ[ℤ] H1 (ParallelComplement negative) :=
  (integralRelativeConnecting 1 (parallelComplementSet negative)).comp
    ((integralRelativeHomologyMap 2 (spanningDisk negative) (spanningDisk_mapsTo negative)).comp
      (localRelativeInclusion k))

/-- Concrete global-to-local homology formula for the original objects.
This ELIMINATES the excision/assembly hypothesis. It does not equate the
actual local classes with the four determinant signs, nor assert vanishing. -/
theorem frozen_core_homology_sum (negative : Bool) (c : H1 Circle) :
    Hmap (coreInParallelComplement negative) c=
      ∑ k, localContribution negative k (localDiskClass c k) := by
  rw [frozen_core_from_excised_disk,localDiskClasses_reassemble,diskRelativeClass_sum,
    map_sum,map_sum]
  rfl

end Poincare4D.ClaspHomology
