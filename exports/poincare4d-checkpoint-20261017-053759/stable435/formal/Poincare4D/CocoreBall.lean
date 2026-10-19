import Poincare4D.GeneratorCocore
import Mathlib.Analysis.Convex.GaugeRescale

/-! The actual complete co-core product is a Euclidean closed three-ball.
Its entire product boundary, including the height endpoints and the normal
disk edge, corresponds exactly to the two-sphere. No ambient standard-foot
or framing identification is asserted. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.CocoreBall
open Set Metric Topology
open GlobalSelfPlumbing ActualParentKirbyBridge

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Actual ordered real coordinates, with the Euclidean target norm. -/
def linearCoordinates : (ℝ × Plane) ≃ₜ E3 where
  toFun p := WithLp.toLp 2 ![p.1,p.2.re,p.2.im]
  invFun x := (x 0,⟨x 1,x 2⟩)
  left_inv _ := rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  continuous_toFun := by
    apply (PiLp.continuous_toLp 2 (fun _:Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> fun_prop
  continuous_invFun := by
    have h : Continuous (fun x:E3 => (x 0,(x 1:ℂ)+Complex.I*(x 2:ℂ))) := by fun_prop
    convert h using 1
    funext x
    apply Prod.ext
    · rfl
    · apply Complex.ext <;> simp

def coordinatesLinearMap : (ℝ × Plane) →ₗ[ℝ] E3 where
  toFun := linearCoordinates
  map_add' p q := by ext i; fin_cases i <;> rfl
  map_smul' a p := by
    ext i
    fin_cases i
    · rfl
    · change (a • p.2).re=a*p.2.re
      simp
    · change (a • p.2).im=a*p.2.im
      simp

theorem norm_linearCoordinates_sq (p:ℝ × Plane) :
    ‖linearCoordinates p‖^2=p.1^2+‖p.2‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ i:Fin 3, (![p.1,p.2.re,p.2.im] i)^2)=_
  simp [Fin.sum_univ_succ,←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

def cylinderSet : Set (ℝ × Plane) := Icc (-3:ℝ) 3 ×ˢ closedBall (0:Plane) normalRadius

def cylinderHomeomorph : Cocore ≃ₜ cylinderSet :=
  (Homeomorph.Set.prod (Icc (-3:ℝ) 3) (closedBall (0:Plane) normalRadius)).symm

def euclideanCylinder : Set E3 := linearCoordinates '' cylinderSet

theorem convex_cylinderSet : Convex ℝ cylinderSet :=
  (convex_Icc (-3:ℝ) 3).prod (convex_closedBall (0:Plane) normalRadius)

theorem isCompact_cylinderSet : IsCompact cylinderSet :=
  isCompact_Icc.prod (isCompact_closedBall (0:Plane) normalRadius)

theorem isClosed_cylinderSet : IsClosed cylinderSet := isCompact_cylinderSet.isClosed

theorem convex_euclideanCylinder : Convex ℝ euclideanCylinder :=
  convex_cylinderSet.linear_image coordinatesLinearMap

theorem isCompact_euclideanCylinder : IsCompact euclideanCylinder :=
  isCompact_cylinderSet.image linearCoordinates.continuous

theorem interior_cylinderSet_nonempty : (interior cylinderSet).Nonempty := by
  refine ⟨(0,0),?_⟩
  rw [cylinderSet,interior_prod_eq,interior_Icc,
    interior_closedBall (0:Plane) (by norm_num : normalRadius ≠ 0)]
  norm_num [normalRadius]

theorem interior_euclideanCylinder_nonempty : (interior euclideanCylinder).Nonempty := by
  obtain ⟨p,hp⟩ := interior_cylinderSet_nonempty
  exact ⟨linearCoordinates p,(linearCoordinates.image_interior cylinderSet).subset ⟨p,hp,rfl⟩⟩

/-- The ambient comparison is obtained from the actual convex compact cylinder. -/
theorem exists_ambientHomeomorph : ∃ e:E3 ≃ₜ E3,
    e '' interior euclideanCylinder=ball 0 1 ∧
    e '' closure euclideanCylinder=closedBall 0 1 ∧
    e '' frontier euclideanCylinder=sphere 0 1 :=
  exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    convex_euclideanCylinder interior_euclideanCylinder_nonempty
    isCompact_euclideanCylinder.isBounded

def ambientHomeomorph : E3 ≃ₜ E3 := Classical.choose exists_ambientHomeomorph

theorem ambientHomeomorph_spec :
    ambientHomeomorph '' interior euclideanCylinder=ball 0 1 ∧
    ambientHomeomorph '' closure euclideanCylinder=closedBall 0 1 ∧
    ambientHomeomorph '' frontier euclideanCylinder=sphere 0 1 :=
  Classical.choose_spec exists_ambientHomeomorph

theorem ambientHomeomorph_image_cylinder :
    ambientHomeomorph '' euclideanCylinder=closedBall 0 1 := by
  simpa only [isCompact_euclideanCylinder.isClosed.closure_eq] using ambientHomeomorph_spec.2.1

/-- Parameterization of the actual entire co-core by a genuine Euclidean ball. -/
def homeomorph : Cocore ≃ₜ closedBall (0:E3) 1 :=
  cylinderHomeomorph.trans ((linearCoordinates.image cylinderSet).trans
    ((ambientHomeomorph.image euclideanCylinder).trans
      (Homeomorph.setCongr ambientHomeomorph_image_cylinder)))

theorem homeomorph_apply (p:Cocore) :
    (homeomorph p:E3)=ambientHomeomorph (linearCoordinates ((p.1:ℝ),(p.2:Plane))) := rfl

def parameterization : closedBall (0:E3) 1 ≃ₜ Cocore := homeomorph.symm

@[simp] theorem homeomorph_parameterization (x:closedBall (0:E3) 1) :
    homeomorph (parameterization x)=x := homeomorph.apply_symm_apply x

@[simp] theorem parameterization_homeomorph (p:Cocore) :
    parameterization (homeomorph p)=p := homeomorph.symm_apply_apply p

def boundaryPredicate (p:Cocore) : Prop :=
  (p.1:ℝ)=(-3:ℝ) ∨ (p.1:ℝ)=3 ∨ ‖(p.2:Plane)‖=normalRadius

theorem mem_frontier_cylinderSet_iff (p:Cocore) :
    ((p.1:ℝ),(p.2:Plane))∈frontier cylinderSet ↔ boundaryPredicate p := by
  rw [cylinderSet,frontier_prod_eq,isClosed_Icc.closure_eq,
    isClosed_closedBall.closure_eq,frontier_Icc (by norm_num : (-3:ℝ)≤3),
    frontier_closedBall (0:Plane) (by norm_num : normalRadius ≠ 0)]
  have hp:=p.1.property
  have hw:=p.2.property
  simp only [mem_union,mem_prod,mem_insert_iff,mem_singleton_iff,
    mem_sphere_zero_iff_norm]
  simp only [boundaryPredicate]
  tauto

theorem coordinates_mem_frontier_iff (p:Cocore) :
    linearCoordinates ((p.1:ℝ),(p.2:Plane))∈frontier euclideanCylinder ↔ boundaryPredicate p := by
  change linearCoordinates ((p.1:ℝ),(p.2:Plane))∈frontier (linearCoordinates '' cylinderSet) ↔ _
  rw [←linearCoordinates.image_frontier cylinderSet,linearCoordinates.injective.mem_set_image]
  exact mem_frontier_cylinderSet_iff p

/-- This is a whole-source boundary equivalence, not just a central-point formula. -/
theorem homeomorph_mem_sphere_iff (p:Cocore) :
    (homeomorph p:E3)∈sphere (0:E3) 1 ↔ boundaryPredicate p := by
  rw [homeomorph_apply,←ambientHomeomorph_spec.2.2,
    ambientHomeomorph.injective.mem_set_image]
  exact coordinates_mem_frontier_iff p

theorem parameterization_boundary_iff (x:closedBall (0:E3) 1) :
    boundaryPredicate (parameterization x) ↔ (x:E3)∈sphere (0:E3) 1 := by
  rw [←homeomorph_mem_sphere_iff,homeomorph_parameterization]

def boundarySet : Set Cocore := {p | boundaryPredicate p}

theorem image_boundarySet :
    homeomorph '' boundarySet = {x:closedBall (0:E3) 1 | (x:E3)∈sphere (0:E3) 1} := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact (homeomorph_mem_sphere_iff p).mpr hp
  · intro hx
    exact ⟨parameterization x,(parameterization_boundary_iff x).mpr hx,
      homeomorph_parameterization x⟩

theorem tubeCutDisk_boundary (negative:Bool)
    (w:closedBall (0:Plane) (ExplicitPeriodicTube.radius negative)) :
    boundaryPredicate (tubeCutDisk negative w) := by
  apply Or.inr
  apply Or.inr
  rw [tubeCutDisk_normal,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : 0<normalRadius)]
  simp

theorem tubeCutDisk_mem_sphere (negative:Bool)
    (w:closedBall (0:Plane) (ExplicitPeriodicTube.radius negative)) :
    (homeomorph (tubeCutDisk negative w):E3)∈sphere (0:E3) 1 :=
  (homeomorph_mem_sphere_iff _).mpr (tubeCutDisk_boundary negative w)

theorem range_tubeCutDisk_subset_boundary (negative:Bool) :
    range (tubeCutDisk negative)⊆boundarySet := by
  rintro _ ⟨w,rfl⟩
  exact tubeCutDisk_boundary negative w

end Poincare4D.CocoreBall
