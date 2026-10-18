import Poincare4D.DumbbellInnerCollar
import Poincare4D.DumbbellExteriorGlobalCollar
import Poincare4D.TwoSidedCollarGlue
import Mathlib.Topology.UnitInterval

/-! The actual whole marked dumbbell bicollar. Interior radial parameters
are first normalized to the unit interval, without changing the marking. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.DumbbellBicollar
open Set Metric Topology unitInterval
abbrev S3 := CocoreSphereChart.S3
abbrev Boundary := DumbbellInnerCollar.Boundary
abbrev Ball (negative:Bool) := range (CutDumbbell.sphereBall negative)

def halfTime : I ≃ₜ DumbbellInnerCollar.Time where
  toFun t:=⟨(t:ℝ)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
  invFun t:=⟨2*(t:ℝ),by constructor <;> linarith [t.property.1,t.property.2]⟩
  left_inv t:=by apply Subtype.ext; dsimp; ring
  right_inv t:=by apply Subtype.ext; dsimp; ring
  continuous_toFun:=by fun_prop
  continuous_invFun:=by fun_prop

@[simp] theorem halfTime_zero : halfTime 0=⟨0,by norm_num⟩:=by
  apply Subtype.ext
  norm_num [halfTime]

def innerParameters : Boundary×I ≃ₜ Boundary×DumbbellInnerCollar.Time :=
  (Homeomorph.refl Boundary).prodCongr halfTime

def innerTubeInBall (negative:Bool) : C(Boundary×I,Ball negative) :=
  ⟨fun p=>DumbbellInnerCollar.tubeInBall negative (innerParameters p),
    ((DumbbellInnerCollar.ballHomeomorph negative).continuous.comp
      DumbbellInnerCollar.continuous_ballParameters).comp innerParameters.continuous⟩

theorem innerTubeInBall_value (negative:Bool) (p:Boundary×I) :
    (innerTubeInBall negative p:S3)=DumbbellInnerCollar.tube negative (innerParameters p) := rfl

theorem innerTubeInBall_zero (negative:Bool) (b:Boundary) :
    (innerTubeInBall negative (b,0):S3)=CutDumbbell.sphereBoundary negative b := by
  rw [innerTubeInBall_value]
  change DumbbellInnerCollar.tube negative (b,halfTime 0)=_
  rw [halfTime_zero,DumbbellInnerCollar.tube_zero]

theorem isClosedEmbedding_innerTubeInBall (negative:Bool) :
    IsClosedEmbedding (innerTubeInBall negative) := by
  apply (innerTubeInBall negative).continuous.isClosedEmbedding
  intro p q he
  apply innerParameters.injective
  apply (DumbbellInnerCollar.isClosedEmbedding_tube negative).injective
  exact congrArg (fun x:Ball negative=>(x:S3)) he

theorem innerTubeInBall_not_interior_iff (negative:Bool) (p:Boundary×I) :
    (innerTubeInBall negative p:S3)∉interior (Ball negative) ↔ p.2=0 := by
  rw [innerTubeInBall_value,DumbbellInnerCollar.tube_mem_interior_iff]
  change (¬0<(p.2:ℝ)/2) ↔ p.2=0
  constructor
  · intro h
    apply Subtype.ext
    change (p.2:ℝ)=0
    have ht:=p.2.property.1
    push Not at h
    linarith
  · intro h
    rw [h]
    norm_num

theorem image_innerParameters_initial :
    innerParameters '' {p:Boundary×I | (p.2:ℝ)<1}=DumbbellInnerCollar.initialTimes := by
  ext q
  constructor
  · rintro ⟨p,hp,rfl⟩
    change (p.2:ℝ)/2<1/2
    change (p.2:ℝ)<1 at hp
    linarith
  · intro hq
    refine ⟨innerParameters.symm q,?_,innerParameters.apply_symm_apply q⟩
    change 2*(q.2:ℝ)<1
    change (q.2:ℝ)<1/2 at hq
    linarith

theorem isOpen_innerTube_initial (negative:Bool) :
    IsOpen (innerTubeInBall negative '' {p:Boundary×I | (p.2:ℝ)<1}) := by
  change IsOpen ((DumbbellInnerCollar.tubeInBall negative ∘ innerParameters) '' _)
  rw [image_comp,image_innerParameters_initial]
  exact DumbbellInnerCollar.isOpen_initialStrip negative

private theorem same_zero (negative:Bool) (b:Boundary) :
    (innerTubeInBall negative (b,0):S3)=
      (DumbbellExteriorGlobalCollar.exteriorTubeInExterior negative (b,0):S3) :=
  (innerTubeInBall_zero negative b).trans
    (DumbbellExteriorGlobalCollar.exteriorTube_zero negative b).symm

/-- The actual same-marked whole closed bicollar, with positive time
inside the original ball and negative time outside the entire ball. -/
def bicollar (negative:Bool) : C(Boundary×TwoSidedCollarGlue.Time,S3) :=
  TwoSidedCollarGlue.glue (innerTubeInBall negative)
    (DumbbellExteriorGlobalCollar.exteriorTubeInExterior negative) (same_zero negative)

theorem isClosedEmbedding_bicollar (negative:Bool) : IsClosedEmbedding (bicollar negative) :=
  TwoSidedCollarGlue.isClosedEmbedding_glue (innerTubeInBall negative)
    (DumbbellExteriorGlobalCollar.exteriorTubeInExterior negative) (same_zero negative)
    (isClosedEmbedding_innerTubeInBall negative).injective
    (DumbbellExteriorGlobalCollar.isClosedEmbedding_exteriorTubeInExterior negative).injective
    (DumbbellExteriorGlobalCollar.exteriorTube_mem_ball_iff negative)

theorem bicollar_zero (negative:Bool) (b:Boundary) :
    bicollar negative (b,⟨0,by norm_num⟩)=CutDumbbell.sphereBoundary negative b :=
  (TwoSidedCollarGlue.glue_zero _ _ (same_zero negative) b).trans
    (innerTubeInBall_zero negative b)

theorem bicollar_mem_ball_iff (negative:Bool) (p:Boundary×TwoSidedCollarGlue.Time) :
    bicollar negative p∈Ball negative ↔ 0≤(p.2:ℝ) :=
  TwoSidedCollarGlue.glue_mem_left_iff _ _ (same_zero negative)
    (DumbbellExteriorGlobalCollar.exteriorTube_mem_ball_iff negative) p

theorem bicollar_not_interior_iff (negative:Bool) (p:Boundary×TwoSidedCollarGlue.Time) :
    bicollar negative p∉interior (Ball negative) ↔ (p.2:ℝ)≤0 :=
  TwoSidedCollarGlue.glue_mem_right_iff _ _ (same_zero negative)
    (innerTubeInBall_not_interior_iff negative) p

theorem bicollar_mem_interior_iff (negative:Bool) (p:Boundary×TwoSidedCollarGlue.Time) :
    bicollar negative p∈interior (Ball negative) ↔ 0<(p.2:ℝ) := by
  have h:=not_congr (bicollar_not_interior_iff negative p)
  simpa only [not_not,not_le] using h

theorem bicollar_mem_frontier_iff (negative:Bool) (p:Boundary×TwoSidedCollarGlue.Time) :
    bicollar negative p∈frontier (Ball negative) ↔ (p.2:ℝ)=0 := by
  rw [(CutDumbbell.isClosedEmbedding_sphereBall negative).isClosed_range.frontier_eq]
  change (bicollar negative p∈Ball negative ∧ bicollar negative p∉interior (Ball negative)) ↔ _
  rw [bicollar_mem_ball_iff,bicollar_not_interior_iff]
  constructor
  · exact fun h=>le_antisymm h.2 h.1
  · intro h
    rw [h]
    exact ⟨le_rfl,le_rfl⟩

theorem bicollar_mem_marked_iff (negative:Bool) (p:Boundary×TwoSidedCollarGlue.Time) :
    bicollar negative p∈range (CutDumbbell.sphereBoundary negative) ↔ (p.2:ℝ)=0 := by
  rw [CutDumbbell.range_sphereBoundary]
  exact bicollar_mem_frontier_iff negative p

private theorem ball_exterior_cover (negative:Bool) :
    Ball negative ∪ (interior (Ball negative))ᶜ = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases hx:x∈Ball negative
  · exact Or.inl hx
  · exact Or.inr (fun hi=>hx (interior_subset hi))

/-- Openness in the entire original S3, proved from the actual two
relative strips and their complete closed ambient cover. -/
theorem isOpen_bicollar_middle (negative:Bool) :
    IsOpen (bicollar negative '' TwoSidedCollarGlue.middle Boundary) :=
  TwoSidedCollarGlue.isOpen_image_middle
    (CutDumbbell.isClosedEmbedding_sphereBall negative).isClosed_range
    isOpen_interior.isClosed_compl (ball_exterior_cover negative)
    (innerTubeInBall negative)
    (DumbbellExteriorGlobalCollar.exteriorTubeInExterior negative) (same_zero negative)
    (innerTubeInBall_not_interior_iff negative)
    (DumbbellExteriorGlobalCollar.exteriorTube_mem_ball_iff negative)
    (isOpen_innerTube_initial negative)
    (DumbbellExteriorGlobalCollar.isOpen_exteriorTube_initial negative)

theorem marked_mem_bicollar_middle (negative:Bool) (b:Boundary) :
    CutDumbbell.sphereBoundary negative b∈bicollar negative '' TwoSidedCollarGlue.middle Boundary :=
  ⟨(b,⟨0,by norm_num⟩),by constructor <;> norm_num,bicollar_zero negative b⟩

/-- Actual bicollar existence for the complete original marked S2.
Every collar input has been discharged by the geometric construction. -/
theorem exists_marked_bicollar (negative:Bool) :
    ∃c:C(Boundary×TwoSidedCollarGlue.Time,S3),IsClosedEmbedding c ∧
      (∀b:Boundary,c (b,⟨0,by norm_num⟩)=CutDumbbell.sphereBoundary negative b) ∧
      (∀p,c p∈Ball negative↔0≤(p.2:ℝ)) ∧
      (∀p,c p∈range (CutDumbbell.sphereBoundary negative)↔(p.2:ℝ)=0) ∧
      IsOpen (c '' TwoSidedCollarGlue.middle Boundary) :=
  ⟨bicollar negative,isClosedEmbedding_bicollar negative,bicollar_zero negative,
    bicollar_mem_ball_iff negative,bicollar_mem_marked_iff negative,
    isOpen_bicollar_middle negative⟩

end Poincare4D.DumbbellBicollar
