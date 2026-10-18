import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorCompression
import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorFilledRadiusChange
import Poincare4D.PlumbingBoundaryCompatibleAtlas
import DifferentialGeometry.Topology.FixedPoint.Brouwer

/-! Boundary location of the actual capped compression. The proof uses
invariance of domain, not an assumed boundary-preservation property of the
previously constructed cancellation. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorCompressionBoundary
open Set Metric Topology
open scoped Manifold
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open GeneratorRadiusChange GeneratorCompression

abbrev E4 := StandardKirbyReference.E4

/-- An actual zero-normal half-space chart obstructs ambient interior
under any embedding of the whole source in Euclidean four-space. -/
theorem not_mem_interior_range_of_zero_chart
    {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X (EuclideanHalfSpace 4))
    {x : X} (hx : x∈e.source) (hz : (e x).val 0=0)
    {f : X→E4} (hf : IsEmbedding f) : f x∉interior (range f) := by
  intro hfx
  obtain ⟨W,hW,hpre⟩ := hf.isInducing.isOpen_iff.mp e.open_source
  let V := interior (range f) ∩ W
  have hV : IsOpen V := isOpen_interior.inter hW
  let inverse : V→X := fun y => hf.toHomeomorph.symm ⟨y.val,interior_subset y.property.1⟩
  have hinv : Continuous inverse := hf.toHomeomorph.symm.continuous.comp
    (continuous_subtype_val.subtype_mk _)
  have hfinv (y : V) : f (inverse y)=y.val :=
    congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply _)
  have hinvsource (y : V) : inverse y∈e.source := by
    rw [←hpre]
    change f (inverse y)∈W
    rw [hfinv]
    exact y.property.2
  let g : V→E4 := fun y => (e (inverse y)).val
  have hg : Continuous g := continuous_subtype_val.comp
    (e.continuousOn.comp_continuous hinv hinvsource)
  have hgi : Function.Injective g := by
    intro p q hpq
    have he : e (inverse p)=e (inverse q) := Subtype.ext hpq
    have hi := e.injOn (hinvsource p) (hinvsource q) he
    apply Subtype.ext
    rw [←hfinv p,←hfinv q,hi]
  have hopen : IsOpen (range g) :=
    isOpen_range_of_isOpen_of_continuous_injective (𝓡 4) hV g hg hgi
  have hxV : f x∈V := ⟨hfx,by change x∈f ⁻¹' W; rwa [hpre]⟩
  let p : V := ⟨f x,hxV⟩
  have hip : inverse p=x := hf.injective (hfinv p)
  have hpoint : (e x).val∈range g := ⟨p,by dsimp [g]; rw [hip]⟩
  have hsub : range g⊆range (𝓡∂ 4) := by
    rintro y ⟨p,rfl⟩
    exact ⟨e (inverse p),rfl⟩
  have hint : (e x).val∈interior (range (𝓡∂ 4)) :=
    interior_maximal hsub hopen hpoint
  have hfront : (e x).val∈frontier (range (𝓡∂ 4)) := by
    rw [frontier_range_modelWithCornersEuclideanHalfSpace]
    exact hz.symm
  exact disjoint_left.mp disjoint_interior_frontier hint hfront

theorem physical_boundary_not_interior (negative : Bool)
    {f : Space negative→E4} (hf : IsEmbedding f) {x : Space negative}
    (hx : x∈boundarySet negative) : f x∉interior (range f) := by
  obtain ⟨e,he,hcompat⟩ := BoundaryCompatibleAtlas.exists_chart negative x
  exact not_mem_interior_range_of_zero_chart e he ((hcompat x he).mpr hx) hf

variable {r : ℝ}

def parentCoordinates (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) :
    Space negative ≃ₜ ReferenceCancellation.Annulus × ReferenceCancellation.NormalDisk r :=
  (SingleKinkCancellation.parentComparison negative).trans
    (ReferenceCancellation.parentCoordinates (by norm_num : (0:ℝ)<1/2) (by norm_num)
      hr0 (SingleKinkCancellation.restricted_reference_margin negative hr0
        (hr.trans (ExplicitProtectedTube.radius_lt negative)).le))

def annularValue (p : ReferenceCancellation.Annulus × ReferenceCancellation.NormalDisk r) : Plane × Plane :=
  (((2-(p.1.2:ℝ):ℝ):Plane)*(p.1.1:Plane),(p.2:Plane))

theorem annular_norm (p : ReferenceCancellation.Annulus × ReferenceCancellation.NormalDisk r) :
    ‖(annularValue p).1‖=2-(p.1.2:ℝ) := by
  have ht : (p.1.2:ℝ)≤1 := p.1.2.property.2
  simp only [annularValue,norm_mul,Complex.norm_real,Real.norm_eq_abs,Circle.norm_coe,mul_one]
  exact abs_of_nonneg (by linarith)

private theorem continuous_annularValue : Continuous (annularValue (r:=r)) := by
  unfold annularValue
  fun_prop

private theorem injective_annularValue : Function.Injective (annularValue (r:=r)) := by
  intro p q h
  have he := congrArg Prod.fst h
  have hn := congrArg norm he
  rw [annular_norm,annular_norm] at hn
  have ht : p.1.2=q.1.2 := Subtype.ext (by linarith)
  have ht0 : (((2-(q.1.2:ℝ):ℝ):Plane))≠0 := Complex.ofReal_ne_zero.mpr (by
    have := q.1.2.property.2
    linarith)
  have hθ : p.1.1=q.1.1 := by
    apply Subtype.ext
    change (((2-(p.1.2:ℝ):ℝ):Plane))*(p.1.1:Plane)=_ at he
    rw [ht] at he
    exact mul_left_cancel₀ ht0 he
  exact Prod.ext (Prod.ext hθ ht) (Subtype.ext (congrArg Prod.snd h))

def parentEuclidean (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) : C(Space negative,E4) :=
  ⟨fun x => StandardKirbyReference.realCoordinates (annularValue (parentCoordinates negative hr0 hr x)),
    StandardKirbyReference.realCoordinates.continuous.comp
      (continuous_annularValue.comp (parentCoordinates negative hr0 hr).continuous)⟩

theorem isClosedEmbedding_parentEuclidean (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) :
    IsClosedEmbedding (parentEuclidean negative hr0 hr) :=
  (parentEuclidean negative hr0 hr).continuous.isClosedEmbedding
    (StandardKirbyReference.realCoordinates.injective.comp
      (injective_annularValue.comp (parentCoordinates negative hr0 hr).injective))

theorem parentCoordinates_tube (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (p : loopCircle × closedBall (0:Plane) r) :
    parentCoordinates negative hr0 hr (restrictedTube negative hr p) =
      ((FiniteOuterTorusTwist.phaseCoordinate (SingleKinkCancellation.angleShift p.1),1),p.2) := by
  change ReferenceCancellation.parentCoordinates _ _ _ _
    (SingleKinkCancellation.parentComparison negative
      (SingleKinkCancellation.restrictedTube negative
        (hr.trans (ExplicitProtectedTube.radius_lt negative)).le p)) = _
  rw [SingleKinkCancellation.parentComparison_restrictedTube negative hr0
    (hr.trans (ExplicitProtectedTube.radius_lt negative)).le]
  exact ReferenceCancellation.parentCoordinates_referenceTube (by norm_num : (0:ℝ)<1/2) (by norm_num) hr0
    ((hr.trans (ExplicitProtectedTube.radius_lt negative)).trans
      (SingleKinkCancellation.radius_lt_one negative))
    (SingleKinkCancellation.restricted_reference_margin negative hr0
      (hr.trans (ExplicitProtectedTube.radius_lt negative)).le)
    (SingleKinkCancellation.angleShift p.1,p.2)

private theorem mem_interior_parentEuclidean (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (p : ReferenceCancellation.Annulus × ReferenceCancellation.NormalDisk r)
    (ht0 : 0<(p.1.2:ℝ)) (ht1 : (p.1.2:ℝ)<1) (hw : ‖(p.2:Plane)‖<r) :
    StandardKirbyReference.realCoordinates (annularValue p)∈interior (range (parentEuclidean negative hr0 hr)) := by
  let O : Set (Plane × Plane) := {z | 1<‖z.1‖ ∧ ‖z.1‖<2 ∧ ‖z.2‖<r}
  have hO : IsOpen O :=
    (isOpen_lt continuous_const continuous_fst.norm).inter
      ((isOpen_lt continuous_fst.norm continuous_const).inter
        (isOpen_lt continuous_snd.norm continuous_const))
  have hsub : StandardKirbyReference.realCoordinates '' O ⊆ range (parentEuclidean negative hr0 hr) := by
    rintro y ⟨z,hz,rfl⟩
    have hz0 : 0<‖z.1‖ := zero_lt_one.trans hz.1
    let θ : Circle := FramingInvariant.phase z.1 (norm_pos_iff.mp hz0)
    let t : unitInterval := ⟨2-‖z.1‖,by constructor <;> linarith [hz.1,hz.2.1]⟩
    let w : ReferenceCancellation.NormalDisk r := ⟨z.2,mem_closedBall_zero_iff.mpr hz.2.2.le⟩
    refine ⟨(parentCoordinates negative hr0 hr).symm ((θ,t),w),?_⟩
    change StandardKirbyReference.realCoordinates
      (annularValue (parentCoordinates negative hr0 hr ((parentCoordinates negative hr0 hr).symm _))) = _
    rw [Homeomorph.apply_symm_apply]
    apply congrArg StandardKirbyReference.realCoordinates
    change ((((2-(2-‖z.1‖):ℝ):Plane))*(z.1/(‖z.1‖:Plane)),z.2)=(z.1,z.2)
    refine Prod.ext ?_ rfl
    rw [show (2-(2-‖z.1‖):ℝ)=‖z.1‖ by ring]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hz0.ne')
  apply interior_maximal hsub (StandardKirbyReference.realCoordinates.isOpenMap _ hO)
  refine ⟨annularValue p,?_,rfl⟩
  change 1<‖(annularValue p).1‖ ∧ ‖(annularValue p).1‖<2 ∧ ‖(p.2:Plane)‖<r
  rw [annular_norm]
  exact ⟨by linarith,by linarith,hw⟩

theorem parentCoordinates_kept_boundary (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (p : KeptSurface negative hr) :
    let q := parentCoordinates negative hr0 hr p.val.val
    (q.1.2:ℝ)=0 ∨ ‖(q.2:Plane)‖=r := by
  dsimp only
  let q := parentCoordinates negative hr0 hr p.val.val
  change (q.1.2:ℝ)=0 ∨ ‖(q.2:Plane)‖=r
  by_cases hw : ‖(q.2:Plane)‖=r
  · exact Or.inr hw
  have hwlt : ‖(q.2:Plane)‖<r := lt_of_le_of_ne (mem_closedBall_zero_iff.mp q.2.property) hw
  by_cases ht : (q.1.2:ℝ)=0
  · exact Or.inl ht
  have ht0 : 0<(q.1.2:ℝ) := lt_of_le_of_ne q.1.2.property.1 (Ne.symm ht)
  have ht1 : (q.1.2:ℝ)<1 := by
    by_contra h
    have he : q.1.2=1 := Subtype.ext (le_antisymm q.1.2.property.2 (le_of_not_gt h))
    let θ := SingleKinkCancellation.angleShift.symm
      (FiniteOuterTorusTwist.phaseCoordinate.symm q.1.1)
    have hx : restrictedTube negative hr (θ,q.2)=p.val.val := by
      apply (parentCoordinates negative hr0 hr).injective
      rw [parentCoordinates_tube]
      dsimp only [θ]
      rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]
      exact Prod.ext (Prod.ext rfl he.symm) rfl
    exact p.property.2 ⟨(θ,⟨q.2,mem_ball_zero_iff.mpr hwlt⟩),Subtype.ext hx⟩
  have hnot := physical_boundary_not_interior negative
    (isClosedEmbedding_parentEuclidean negative hr0 hr).isEmbedding p.val.property
  exact (hnot (mem_interior_parentEuclidean negative hr0 hr q ht0 ht1 hwlt)).elim

end Poincare4D.CoreFramedTubeBridge.GeneratorCompressionBoundary
