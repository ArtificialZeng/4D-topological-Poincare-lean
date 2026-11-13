import R34Row4
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! Local oriented smooth immersion and intersection data, built from Mathlib charts,
real derivatives, paths and the integral monoid algebra of the actual fundamental group.
The regular locus permits boundary parametrizations. No intersection theorem is assumed. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Topology
open scoped ContinuousMap ContDiff
namespace Poincare4D.Thm51Rows34.R2

abbrev Plane := ℂ
abbrev FourSpace := ℂ × ℂ

/-- An oriented smooth chart system on an open regular locus. Positive real transition
Jacobians fix the orientation used in every local intersection sign. -/
structure OrientedCharts (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] where
  regular : Set X
  open_regular : IsOpen regular
  chart : X → OpenPartialHomeomorph X E
  source_subset : ∀ x, (chart x).source ⊆ regular
  mem_source : ∀ x ∈ regular, x ∈ (chart x).source
  smooth_transition : ∀ x y, ContDiffOn ℝ ∞ ((chart y) ∘ (chart x).symm)
    ((chart x).target ∩ (chart x).symm ⁻¹' (chart y).source)
  positive_transition : ∀ x y z, z ∈ (chart x).source → z ∈ (chart y).source →
    0 < LinearMap.det (fderiv ℝ ((chart y) ∘ (chart x).symm) (chart x z)).toLinearMap

/-- Intersections may use a containing manifold across the boundary of a finite stage.
The carrier inclusion is fixed and topologically embedded. Group labels remain in X. -/
structure IntersectionAmbient (X : Type*) [TopologicalSpace X] where
  Space : Type
  topology : TopologicalSpace Space
  into : letI := topology; C(X,Space)
  embedding : letI := topology; IsEmbedding into
  charts : letI := topology; OrientedCharts FourSpace Space

attribute [instance] IntersectionAmbient.topology

/-- Coordinates of a parametrized sheet in one specified ambient chart. -/
def sheetCoordinates {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
    (M : IntersectionAmbient X) (S : OrientedCharts Plane A)
    (f : C(A,X)) (a : A) (x : X) : Plane → FourSpace :=
  (M.charts.chart (M.into x)) ∘ M.into ∘ f ∘ (S.chart a).symm

/-- Smooth real rank-two immersion on the regular locus of a surface parametrization. -/
structure ImmersedSurface {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
    (M : IntersectionAmbient X) (f : C(A,X)) where
  source : OrientedCharts Plane A
  image_regular : ∀ a ∈ source.regular, M.into (f a) ∈ M.charts.regular
  smooth : ∀ a ∈ source.regular,
    ContDiffAt ℝ ∞ (sheetCoordinates M source f a (f a)) (source.chart a a)
  rank_two : ∀ a ∈ source.regular,
    Function.Injective (fderiv ℝ (sheetCoordinates M source f a (f a)) (source.chart a a))

/-- Ordered tangent planes in the SAME oriented ambient chart. -/
def intersectionDerivative {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace B] {M : IntersectionAmbient X} {f : C(A,X)} {g : C(B,X)}
    (F : ImmersedSurface M f) (G : ImmersedSurface M g) (a : A) (b : B) :
    FourSpace →L[ℝ] FourSpace :=
  (fderiv ℝ (sheetCoordinates M F.source f a (f a)) (F.source.chart a a)).coprod
    (fderiv ℝ (sheetCoordinates M G.source g b (f a)) (G.source.chart b b))

/-- Transverse oriented incidence of two immersed sheets. The sign is derived from
this nonzero determinant, with the first surface ordered before the second. -/
structure TransverseAt {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace B] {M : IntersectionAmbient X} {f : C(A,X)} {g : C(B,X)}
    (F : ImmersedSurface M f) (G : ImmersedSurface M g) (a : A) (b : B) : Prop where
  first_regular : a ∈ F.source.regular
  second_regular : b ∈ G.source.regular
  incidence : f a = g b
  determinant_ne : LinearMap.det (intersectionDerivative F G a b).toLinearMap ≠ 0

def intersectionSign {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace B] {M : IntersectionAmbient X} {f : C(A,X)} {g : C(B,X)}
    (F : ImmersedSurface M f) (G : ImmersedSurface M g) (a : A) (b : B) : ℤ :=
  if 0 < LinearMap.det (intersectionDerivative F G a b).toLinearMap then 1 else -1

/-- A transverse single intersection counts sheet parameters on both surfaces. -/
structure TransverseSingle {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace B] {M : IntersectionAmbient X} {f : C(A,X)} {g : C(B,X)}
    (F : ImmersedSurface M f) (G : ImmersedSurface M g) where
  first : A
  second : B
  transverse : TransverseAt F G first second
  unique : ∀ a b, f a = g b ↔ a = first ∧ b = second

/-- Single transverse incidence on specified parameter subsets. This permits a
closed annulus to use a smooth extension across its boundary circles. -/
structure TransverseSingleOn {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace B] {M : IntersectionAmbient X} {f : C(A,X)} {g : C(B,X)}
    (F : ImmersedSurface M f) (G : ImmersedSurface M g) (s : Set A) (t : Set B) where
  first : A
  second : B
  first_mem : first ∈ s
  second_mem : second ∈ t
  transverse : TransverseAt F G first second
  unique : ∀ a ∈ s, ∀ b ∈ t, f a = g b ↔ a = first ∧ b = second

/-- Finite enumeration of ALL intersection sheet pairs, with no repetitions. -/
structure FiniteIntersections {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace B] {M : IntersectionAmbient X} {f : C(A,X)} {g : C(B,X)}
    (F : ImmersedSurface M f) (G : ImmersedSurface M g) where
  count : ℕ
  first : Fin count → A
  second : Fin count → B
  transverse : ∀ i, TransverseAt F G (first i) (second i)
  complete : ∀ a b, f a = g b ↔ ∃! i, first i = a ∧ second i = b

/-- One whisker and source access paths fixed for a whole surface. Labels cannot be
selected separately at individual intersections. -/
structure BasedSurface {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
    (f : C(A,X)) (base : X) where
  point : A
  whisker : Path base (f point)
  access : ∀ a, Path point a

def BasedSurface.toPoint {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
    {f : C(A,X)} {base : X} (W : BasedSurface f base) (a : A) : Path base (f a) :=
  W.whisker.trans ((W.access a).map f.continuous)

/-- The actual based loop used by the group-ring coefficient. -/
def intersectionLabel {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace B] {f : C(A,X)} {g : C(B,X)} {base : X}
    (W : BasedSurface f base) (V : BasedSurface g base) (a : A) (b : B)
    (h : f a = g b) : FundamentalGroup X base :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((W.toPoint a).trans (((V.toPoint b).cast rfl h).symm)))

/-- Integral group-ring intersection pairing, with the ordered tangent sign and
actual path-derived fundamental-group label at each enumerated sheet intersection. -/
def groupRingPairing {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace B] {M : IntersectionAmbient X} {f : C(A,X)} {g : C(B,X)}
    {F : ImmersedSurface M f} {G : ImmersedSurface M g} (P : FiniteIntersections F G)
    {base : X} (W : BasedSurface f base) (V : BasedSurface g base) :
    MonoidAlgebra ℤ (FundamentalGroup X base) :=
  ∑ i : Fin P.count, MonoidAlgebra.single
    (intersectionLabel W V (P.first i) (P.second i) (P.transverse i).incidence)
    (intersectionSign F G (P.first i) (P.second i))

/-- Standard oriented coordinates, used to test genuine transverse coordinate planes. -/
def standardCharts (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : OrientedCharts E E where
  regular := univ
  open_regular := isOpen_univ
  chart _ := OpenPartialHomeomorph.refl E
  source_subset _ := subset_univ _
  mem_source _ _ := mem_univ _
  smooth_transition _ _ := contDiff_id.contDiffOn
  positive_transition _ _ _ _ _ := by
    change 0 < LinearMap.det (fderiv ℝ id _).toLinearMap
    rw [fderiv_id]
    norm_num

def identityAmbient {X : Type} [TopologicalSpace X]
    (charts : OrientedCharts FourSpace X) : IntersectionAmbient X where
  Space := X
  topology := inferInstance
  into := ContinuousMap.id _
  embedding := IsEmbedding.id
  charts := charts

def standardAmbient : IntersectionAmbient FourSpace where
  Space := FourSpace
  topology := inferInstance
  into := ContinuousMap.id _
  embedding := IsEmbedding.id
  charts := standardCharts FourSpace

def firstPlane : C(Plane,FourSpace) :=
  ⟨ContinuousLinearMap.inl ℝ Plane Plane, (ContinuousLinearMap.inl ℝ Plane Plane).continuous⟩
def secondPlane : C(Plane,FourSpace) :=
  ⟨ContinuousLinearMap.inr ℝ Plane Plane, (ContinuousLinearMap.inr ℝ Plane Plane).continuous⟩

def firstPlaneImmersion : ImmersedSurface standardAmbient firstPlane where
  source := standardCharts Plane
  image_regular _ _ := mem_univ _
  smooth _ _ := (ContinuousLinearMap.inl ℝ Plane Plane).contDiff.contDiffAt
  rank_two _ _ := by
    change Function.Injective (fderiv ℝ (ContinuousLinearMap.inl ℝ Plane Plane) _)
    rw [(ContinuousLinearMap.inl ℝ Plane Plane).hasFDerivAt.fderiv]
    exact fun _ _ h => congrArg Prod.fst h

def secondPlaneImmersion : ImmersedSurface standardAmbient secondPlane where
  source := standardCharts Plane
  image_regular _ _ := mem_univ _
  smooth _ _ := (ContinuousLinearMap.inr ℝ Plane Plane).contDiff.contDiffAt
  rank_two _ _ := by
    change Function.Injective (fderiv ℝ (ContinuousLinearMap.inr ℝ Plane Plane) _)
    rw [(ContinuousLinearMap.inr ℝ Plane Plane).hasFDerivAt.fderiv]
    exact fun _ _ h => congrArg Prod.snd h

/-- Nonconstant planes, real rank two, one positive transverse crossing. -/
def coordinatePlaneSingle : TransverseSingle firstPlaneImmersion secondPlaneImmersion where
  first := 0
  second := 0
  transverse := by
    refine ⟨mem_univ _,mem_univ _,rfl,?_⟩
    have h : intersectionDerivative firstPlaneImmersion secondPlaneImmersion 0 0 =
        ContinuousLinearMap.id ℝ FourSpace := by
      unfold intersectionDerivative
      change (fderiv ℝ (ContinuousLinearMap.inl ℝ Plane Plane) 0).coprod
        (fderiv ℝ (ContinuousLinearMap.inr ℝ Plane Plane) 0) = _
      rw [(ContinuousLinearMap.inl ℝ Plane Plane).hasFDerivAt.fderiv,
        (ContinuousLinearMap.inr ℝ Plane Plane).hasFDerivAt.fderiv]
      ext z <;> simp
    rw [h]
    norm_num
  unique a b := by
    change (a, (0 : ℂ)) = (0,b) ↔ a = 0 ∧ b = 0
    simp only [Prod.mk.injEq, eq_comm (a := (0 : ℂ)) (b := b)]

theorem coordinatePlaneDerivative :
    intersectionDerivative firstPlaneImmersion secondPlaneImmersion 0 0 =
      ContinuousLinearMap.id ℝ FourSpace := by
  unfold intersectionDerivative
  change (fderiv ℝ (ContinuousLinearMap.inl ℝ Plane Plane) 0).coprod
    (fderiv ℝ (ContinuousLinearMap.inr ℝ Plane Plane) 0) = _
  rw [(ContinuousLinearMap.inl ℝ Plane Plane).hasFDerivAt.fderiv,
    (ContinuousLinearMap.inr ℝ Plane Plane).hasFDerivAt.fderiv]
  ext z <;> simp

theorem coordinatePlaneSign : intersectionSign firstPlaneImmersion secondPlaneImmersion 0 0 = 1 := by
  simp [intersectionSign, coordinatePlaneDerivative]

def coordinatePlaneIntersections : FiniteIntersections firstPlaneImmersion secondPlaneImmersion where
  count := 1
  first _ := 0
  second _ := 0
  transverse _ := coordinatePlaneSingle.transverse
  complete a b := by
    rw [coordinatePlaneSingle.unique a b]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨0,⟨rfl,rfl⟩,fun i _ => Subsingleton.elim i 0⟩
    · rintro ⟨i,hi,_⟩
      exact ⟨hi.1.symm,hi.2.symm⟩

/-- Canonical containing root handle for a finite-stage complement. -/
def complementAmbient {T : FiniteBranchingPlumbingTower.LevelTree} {m : ℕ}
    (D : PlacementContractR3.Spines T m) (j : Fin (m+1))
    (charts : OrientedCharts FourSpace (PlacementContractR3.Handle T)) :
    IntersectionAmbient (SpineComplement D j) where
  Space := PlacementContractR3.Handle T
  topology := inferInstance
  into := ⟨fun x => x.val.val, continuous_subtype_val.comp continuous_subtype_val⟩
  embedding := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  charts := charts

/-- Canonical containing root handle for finite-stage collar calculations. -/
def stageAmbient (T : FiniteBranchingPlumbingTower.LevelTree) (m : ℕ)
    (charts : OrientedCharts FourSpace (PlacementContractR3.Handle T)) :
    IntersectionAmbient (PlacementContractR3.Stage T m) where
  Space := PlacementContractR3.Handle T
  topology := inferInstance
  into := ⟨Subtype.val, continuous_subtype_val⟩
  embedding := IsEmbedding.subtypeVal
  charts := charts

end Poincare4D.Thm51Rows34.R2
