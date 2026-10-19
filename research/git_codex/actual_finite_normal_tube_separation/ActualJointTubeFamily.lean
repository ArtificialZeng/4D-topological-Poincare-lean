import FiniteTubeRadii
import ActualJointHandleObstacles

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.FiniteNormalTubeSeparation
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ActualMorseLevelSpheres ProperJointHandles ProperCobordism
open ActualNormalTubeObstacleAvoidance

variable {P : Type*} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
  {a b : ℝ} {N : Set (CappedCylinder (U:Set P))}

abbrev Critical (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (a b : ℝ) :=
  {x : CappedCylinder (U:Set P) | g x∈Icc a b ∧
    IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x}

variable (F : JointFamily U g f₀ f₁ a b N)
abbrev TubeIndex := Critical U g a b ⊕ Critical U g a b

abbrev tubePoint (i : TubeIndex (U:=U) (g:=g) (a:=a) (b:=b)) : Critical U g a b :=
  i.elim id id

abbrev NormalSpace (i : TubeIndex (U:=U) (g:=g) (a:=a) (b:=b)) : Type :=
  match i with
  | .inl p => EuclideanSpace ℝ (Fin (F.interior.k p))
  | .inr p => EuclideanSpace ℝ (Fin (5-F.interior.k p))

instance normalSpaceNormed (i : TubeIndex (U:=U) (g:=g) (a:=a) (b:=b)) :
    NormedAddCommGroup (NormalSpace F i) := by
  cases i <;> dsimp [NormalSpace] <;> infer_instance

abbrev TubeSphere (i : TubeIndex (U:=U) (g:=g) (a:=a) (b:=b)) : Type :=
  match i with
  | .inl p => CellBoundary (5-F.interior.k p)
  | .inr p => CellBoundary (F.interior.k p)

instance tubeSphereTopology (i : TubeIndex (U:=U) (g:=g) (a:=a) (b:=b)) :
    TopologicalSpace (TubeSphere F i) := by
  cases i <;> dsimp [TubeSphere] <;> infer_instance
instance tubeSphereCompact (i : TubeIndex (U:=U) (g:=g) (a:=a) (b:=b)) :
    CompactSpace (TubeSphere F i) := by
  cases i <;> dsimp [TubeSphere] <;> infer_instance

abbrev tubeRadius (i : TubeIndex (U:=U) (g:=g) (a:=a) (b:=b)) : ℝ :=
  handleRadius (F.interior.D (tubePoint i))

theorem tubeRadius_pos (i : TubeIndex (U:=U) (g:=g) (a:=a) (b:=b)) : 0<tubeRadius F i :=
  beltNormalRadius_pos _

/-- Both ORIGINAL tube formulas, indexed together, without changing any
sphere, chart, function or normal coordinate. -/
def originalTube : ∀i : TubeIndex (U:=U) (g:=g) (a:=a) (b:=b),
    ({x : NormalSpace F i // ‖x‖<tubeRadius F i} × TubeSphere F i) →
      CappedCylinder (U:Set P)
  | .inl p,w => (beltTubeMap (F.interior.D p) w).val
  | .inr p,w => (attachingTubeMap (F.interior.D p) w).val

theorem originalTube_continuous (i : TubeIndex (U:=U) (g:=g) (a:=a) (b:=b)) :
    Continuous (originalTube F i) := by
  cases i with
  | inl p =>
    exact continuous_subtype_val.comp
      (continuous_subtype_val.comp (beltTubeHomeomorph (F.interior.D p)).continuous)
  | inr p =>
    exact continuous_subtype_val.comp
      (continuous_subtype_val.comp (attachingTubeHomeomorph (F.interior.D p)).continuous)

def originalZero (i : TubeIndex (U:=U) (g:=g) (a:=a) (b:=b)) (s : TubeSphere F i) :
    CappedCylinder (U:Set P) :=
  originalTube F i (⟨0,by simpa using tubeRadius_pos F i⟩,s)

/-- Explicit old sphere formula retained by the mixed-family indexing. -/
theorem originalZero_belt (p : Critical U g a b)
    (s : CellBoundary (5-F.interior.k p)) :
    originalZero F (.inl p) s=(beltSphereAt (F.interior.D p) s).val :=
  congrArg Subtype.val (beltTube_zero_section (F.interior.D p) s)

theorem originalZero_attaching (p : Critical U g a b)
    (s : CellBoundary (F.interior.k p)) :
    originalZero F (.inr p) s=(attachingSphereAt (F.interior.D p) s).val :=
  congrArg Subtype.val (attachingTube_zero_section (F.interior.D p) s)

theorem originalZero_in_closedHandle
    (i : TubeIndex (U:=U) (g:=g) (a:=a) (b:=b)) (s : TubeSphere F i) :
    originalZero F i s∈range (closedHandle (F.interior.D (tubePoint i))) := by
  cases i with
  | inl p =>
    refine ⟨beltSphereInclusion _ _ s,?_⟩
    change closedHandle (F.interior.D p) (beltSphereInclusion _ _ s)=
      (beltTubeMap (F.interior.D p) (⟨0,_⟩,s)).val
    rw [beltTube_zero_section]
    rfl
  | inr p =>
    refine ⟨attachingSphereInclusion _ _ s,?_⟩
    change closedHandle (F.interior.D p) (attachingSphereInclusion _ _ s)=
      (attachingTubeMap (F.interior.D p) (⟨0,_⟩,s)).val
    rw [attachingTube_zero_section]
    rfl

theorem originalZero_in_chart
    (i : TubeIndex (U:=U) (g:=g) (a:=a) (b:=b)) (s : TubeSphere F i) :
    originalZero F i s∈(F.interior.D (tubePoint i)).χ.target := by
  cases i with
  | inl p =>
    change (beltTubeMap (F.interior.D p) (⟨0,_⟩,s)).val∈_
    rw [beltTube_zero_section]
    exact beltSphere_mem_chart _ s
  | inr p =>
    change (attachingTubeMap (F.interior.D p) (⟨0,_⟩,s)).val∈_
    rw [attachingTube_zero_section]
    exact attachingSphere_mem_chart _ s

theorem same_point_mixed_zero_ne (p : Critical U g a b)
    (s : TubeSphere F (.inl p)) (t : TubeSphere F (.inr p)) :
    originalZero F (.inl p) s≠originalZero F (.inr p) t := by
  intro heq
  have h := congrArg g heq
  change g (beltTubeMap (F.interior.D p) (⟨0,_⟩,s)).val=
    g (attachingTubeMap (F.interior.D p) (⟨0,_⟩,t)).val at h
  rw [beltTube_zero_section,attachingTube_zero_section] at h
  rw [(beltSphereAt (F.interior.D p) s).property,
    (attachingSphereAt (F.interior.D p) t).property] at h
  have hp := attachingHeight_pos (F.interior.D p)
  nlinarith [sq_nonneg (handleRadius (F.interior.D p))]

/-- Different original handles give zero-section separation. For the same
critical point, upper/lower sphere energies are strictly different. Thus
BELT/ATTACHING MIXED separation is really supplied, not a new premise. -/
theorem originalZero_pairwise : Pairwise (fun i j => Disjoint
    (range (originalZero F i)) (range (originalZero F j))) := by
  intro i j hij
  apply disjoint_left.mpr
  rintro z ⟨s,hs⟩ ⟨t,ht⟩
  have heq : originalZero F i s=originalZero F j t := hs.trans ht.symm
  by_cases hp : tubePoint i=tubePoint j
  · cases i with
    | inl p => cases j with
      | inl q => exact hij (congrArg Sum.inl hp)
      | inr q =>
        change p=q at hp
        subst q
        exact same_point_mixed_zero_ne F p s t heq
    | inr p => cases j with
      | inl q =>
        change p=q at hp
        subst q
        exact same_point_mixed_zero_ne F p t s heq.symm
      | inr q => exact hij (congrArg Sum.inr hp)
  · apply disjoint_left.mp (F.interior.separated hp) (originalZero_in_closedHandle F i s)
    rw [heq]
    exact originalZero_in_closedHandle F j t

theorem originalZero_avoids_ends
    (i : TubeIndex (U:=U) (g:=g) (a:=a) (b:=b)) (s : TubeSphere F i) :
    originalZero F i s∉endRegion U F.bottom F.top := by
  exact fun hz => disjoint_left.mp (F.interior.avoids (tubePoint i))
    (originalZero_in_chart F i s) hz

end Poincare4D.FiniteNormalTubeSeparation
