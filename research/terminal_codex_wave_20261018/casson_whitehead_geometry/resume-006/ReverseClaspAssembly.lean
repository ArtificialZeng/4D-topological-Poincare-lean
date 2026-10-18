import ReverseClaspIntersections

/-! The target-oriented actual homology assembly for the frozen ZeroFraming
proposition. This reuses the proved finite excision argument on the NEW disk
map, with target exactly the unchanged original core complement. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ReverseClasp
open Set Metric Topology ContinuousMap CategoryTheory CategoryTheory.Limits Function
open IndependentSignedClasp ClaspSpanning ClaspHomology DifferentialGeometry.Topology

def puncturedDisk : Set UnitDisk := (range puncture)ᶜ

def coreComplementSet (negative : Bool) : Set ClaspSpanning.SphereThree :=
  (range (sphereCurve negative))ᶜ

theorem reverseDisk_mapsTo (negative : Bool) :
    MapsTo (reverseDisk negative) puncturedDisk (coreComplementSet negative) := by
  intro p hp
  exact fun h => hp ((disk_hits_core_iff negative p).mp h)

def puncturedReverseDisk (negative : Bool) : C(puncturedDisk,CurveComplement negative) :=
  singularPairRestriction (reverseDisk negative) (reverseDisk_mapsTo negative)

theorem boundary_avoids_punctures (q : Circle) : boundaryPoint q∈puncturedDisk := by
  rintro ⟨k,hk⟩
  have hi := puncture_interior k
  rw [hk,mem_ball_zero_iff] at hi
  simp [boundaryPoint] at hi

def puncturedBoundary : C(Circle,puncturedDisk) :=
  ⟨fun q => ⟨boundaryPoint q,boundary_avoids_punctures q⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩

theorem frozen_boundary_factorization (negative : Bool) :
    (puncturedReverseDisk negative).comp puncturedBoundary=parallelInComplement negative := by
  apply ContinuousMap.ext
  intro q
  apply Subtype.ext
  exact reverseDisk_boundary negative q

/-- Fixed disjoint neighborhoods of the actual four disk intersections. -/
def punctureBall (k : Fin 4) : Set UnitDisk := ball (puncture k) (1/1000)

theorem root_tight_bounds (k : Fin 4) :
    ![9/10,-1,-1/3,3/10] k < root k ∧ root k < ![1,-9/10,-3/10,1/3] k := by
  constructor <;> apply cubic_strictMono.lt_iff_lt.mp
  · rw [cubic_root]; fin_cases k <;> norm_num [cubic,level]
  · rw [cubic_root]; fin_cases k <;> norm_num [cubic,level]

theorem puncture_separation {i j : Fin 4} (hij : i≠j) :
    (1/2:ℝ)≤dist (puncture i) (puncture j) := by
  change (1/2:ℝ)≤dist (root i:ℂ) (root j:ℂ)
  rw [dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have hi := root_tight_bounds i
  have hj := root_tight_bounds j
  have hab := le_abs_self (root i-root j)
  have hba := neg_le_abs (root i-root j)
  fin_cases i <;> fin_cases j
  all_goals first | exact (hij rfl).elim | (norm_num at hi hj hab hba ⊢; linarith [hi.1,hi.2,hj.1,hj.2])

theorem punctureBall_open (k : Fin 4) : IsOpen (punctureBall k) := isOpen_ball

theorem punctureBall_disjoint : Pairwise (Disjoint on punctureBall) := by
  intro i j hij
  apply disjoint_left.mpr
  intro p hi hj
  have hi' : dist p (puncture i)<1/1000 := hi
  have hj' : dist p (puncture j)<1/1000 := hj
  have ht := dist_triangle (puncture i) p (puncture j)
  rw [dist_comm (puncture i) p] at ht
  linarith [puncture_separation hij]

theorem puncturedDisk_open : IsOpen puncturedDisk :=
  (finite_range puncture).isClosed.isOpen_compl

theorem punctureBall_cover : (⋃ k, punctureBall k) ∪ puncturedDisk=univ := by
  apply eq_univ_of_forall
  intro p
  by_cases hp : p∈range puncture
  · obtain ⟨k,rfl⟩ := hp
    exact Or.inl (mem_iUnion.mpr ⟨k,by change dist (puncture k) (puncture k)<1/1000; simp⟩)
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
homology of the ORIGINAL parallel in the ORIGINAL core complement.
No intersection-sign-to-homology theorem is an input. -/
theorem frozen_parallel_from_excised_disk (negative : Bool) (c : H1 Circle) :
    Hmap (parallelInComplement negative) c=
      integralRelativeConnecting 1 (coreComplementSet negative)
        (integralRelativeHomologyMap 2 (reverseDisk negative) (reverseDisk_mapsTo negative)
          (fourPunctureExcision.hom (localDiskClasses c))) := by
  rw [localDiskClasses_reassemble]
  have hn := LinearMap.congr_fun
    (integralRelativeConnecting_natural 1 (reverseDisk negative) (reverseDisk_mapsTo negative))
    (diskRelativeClass c)
  change Hmap (puncturedReverseDisk negative)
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
    LocalRelative k →ₗ[ℤ] H1 (CurveComplement negative) :=
  (integralRelativeConnecting 1 (coreComplementSet negative)).comp
    ((integralRelativeHomologyMap 2 (reverseDisk negative) (reverseDisk_mapsTo negative)).comp
      (localRelativeInclusion k))

/-- Concrete global-to-local homology formula for the original objects.
This ELIMINATES the excision/assembly hypothesis. It does not equate the
actual local classes with the four determinant signs, nor assert vanishing. -/
theorem frozen_parallel_homology_sum (negative : Bool) (c : H1 Circle) :
    Hmap (parallelInComplement negative) c=
      ∑ k, localContribution negative k (localDiskClass c k) := by
  rw [frozen_parallel_from_excised_disk,localDiskClasses_reassemble,diskRelativeClass_sum,
    map_sum,map_sum]
  rfl

end Poincare4D.ReverseClasp
