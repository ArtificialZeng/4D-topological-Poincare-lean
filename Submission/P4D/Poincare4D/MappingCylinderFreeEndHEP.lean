import Submission.P4D.Port436
import Submission.P4D.Poincare4D.ChildOuterCollarAbsorption
import Submission.P4D.DifferentialGeometry.Topology.Homotopy.BallPrism
import Submission.P4D.DifferentialGeometry.Topology.ClosedCover

noncomputable section

/-! Explicit prism retraction and homotopy extension at the free end of an
actual mapping cylinder. The actual child outer marking inherits this HEP
through its already constructed relative collar-absorption homeomorphism. -/

noncomputable section

namespace Poincare4D.MappingCylinderFreeEndHEP

open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology

def intervalPoint (u : I) : closedBall (0:ℝ) 1 :=
  ⟨2*(u:ℝ)-1,by
    rw [mem_closedBall_zero_iff,Real.norm_eq_abs,abs_le]
    constructor <;> linarith [u.2.1,u.2.2]⟩

theorem continuous_intervalPoint : Continuous intervalPoint := by
  apply Continuous.subtype_mk
  fun_prop

def ballInput (p : I × I) : I × closedBall (0:ℝ) 1 := (p.1,intervalPoint p.2)

theorem continuous_ballInput : Continuous ballInput :=
  continuous_fst.prodMk (continuous_intervalPoint.comp continuous_snd)

def prismPosition (p : I × I) : I :=
  ⟨(((ballPrismRetract (ballInput p)).2:ℝ)+1)/2,by
    have h := abs_le.mp (show |((ballPrismRetract (ballInput p)).2:ℝ)| ≤ 1 from
      by simpa only [mem_closedBall_zero_iff,Real.norm_eq_abs] using (ballPrismRetract (ballInput p)).2.2)
    constructor <;> linarith [h.1,h.2]⟩

theorem continuous_prismPosition : Continuous prismPosition := by
  apply Continuous.subtype_mk
  exact (((continuous_subtype_val.comp continuous_snd).comp
    (continuous_ballPrismRetract.comp continuous_ballInput)).add continuous_const).div_const 2

def prismTime (p : I × I) : I :=
  ⟨((ballPrismRetract (ballInput p)).1:ℝ)*(prismPosition p:ℝ),
    mul_nonneg (ballPrismRetract (ballInput p)).1.2.1 (prismPosition p).2.1,
    (mul_le_mul_of_nonneg_right (ballPrismRetract (ballInput p)).1.2.2
      (prismPosition p).2.1).trans (by simpa using (prismPosition p).2.2)⟩

theorem continuous_prismTime : Continuous prismTime :=
  ((((continuous_subtype_val.comp continuous_fst).comp
    (continuous_ballPrismRetract.comp continuous_ballInput)).mul
      (continuous_subtype_val.comp continuous_prismPosition)).subtype_mk _)

def prism (p : I × I) : I × I := (prismTime p,prismPosition p)

theorem continuous_prism : Continuous prism := continuous_prismTime.prodMk continuous_prismPosition

theorem prism_bottom (u : I) : prism (0,u) = (0,u) := by
  have h := ballPrismRetract_bottom (intervalPoint u)
  apply Prod.ext <;> apply Subtype.ext
  · change ((ballPrismRetract (0,intervalPoint u)).1:ℝ)*
      ((((ballPrismRetract (0,intervalPoint u)).2:ℝ)+1)/2) = 0
    rw [h]
    simp
  · change (((ballPrismRetract (0,intervalPoint u)).2:ℝ)+1)/2 = (u:ℝ)
    rw [h]
    change ((2*(u:ℝ)-1)+1)/2 = (u:ℝ)
    ring

theorem prism_left (t : I) : prism (t,0) = (0,0) := by
  have hi : intervalPoint 0 = (⟨-1,by norm_num⟩ : closedBall (0:ℝ) 1) := Subtype.ext (by norm_num [intervalPoint])
  have h := ballPrismRetract_side t (intervalPoint 0) (by rw [hi]; norm_num)
  apply Prod.ext <;> apply Subtype.ext
  · change ((ballPrismRetract (t,intervalPoint 0)).1:ℝ)*
      ((((ballPrismRetract (t,intervalPoint 0)).2:ℝ)+1)/2) = 0
    rw [h,hi]
    norm_num
  · change (((ballPrismRetract (t,intervalPoint 0)).2:ℝ)+1)/2 = 0
    rw [h,hi]
    norm_num

theorem prism_right (t : I) : prism (t,1) = (t,1) := by
  have hi : intervalPoint 1 = (⟨1,by norm_num⟩ : closedBall (0:ℝ) 1) := Subtype.ext (by norm_num [intervalPoint])
  have h := ballPrismRetract_side t (intervalPoint 1) (by rw [hi]; norm_num)
  apply Prod.ext <;> apply Subtype.ext
  · change ((ballPrismRetract (t,intervalPoint 1)).1:ℝ)*
      ((((ballPrismRetract (t,intervalPoint 1)).2:ℝ)+1)/2) = (t:ℝ)
    rw [h,hi]
    norm_num
  · change (((ballPrismRetract (t,intervalPoint 1)).2:ℝ)+1)/2 = 1
    rw [h,hi]
    norm_num

theorem prism_image (p : I × I) : prismTime p = 0 ∨ prismPosition p = 1 := by
  rcases ballPrismRetract_image (ballInput p) with ht | hx
  · left
    apply Subtype.ext
    change ((ballPrismRetract (ballInput p)).1:ℝ)*(prismPosition p:ℝ) = 0
    rw [ht]
    simp
  · have hn : |((ballPrismRetract (ballInput p)).2:ℝ)| = 1 :=
      by simpa only [mem_sphere_zero_iff_norm,Real.norm_eq_abs] using hx
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hn with h | h
    · right
      apply Subtype.ext
      change (((ballPrismRetract (ballInput p)).2:ℝ)+1)/2 = 1
      rw [h]
      norm_num
    · left
      apply Subtype.ext
      change ((ballPrismRetract (ballInput p)).1:ℝ)*
        ((((ballPrismRetract (ballInput p)).2:ℝ)+1)/2) = 0
      rw [h]
      ring

variable {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]

def freeEnd (f : C(A,X)) : C(A,MappingCylinder f) :=
  (mappingCylinderProduct f).comp ⟨fun a => (a,1),continuous_id.prodMk continuous_const⟩

theorem isClosedEmbedding_freeEnd (f : C(A,X)) (hf : IsClosedEmbedding f) : IsClosedEmbedding (freeEnd f) := by
  have hi : IsClosedEmbedding (fun a : A => (a,(1:I))) :=
    ⟨isEmbedding_prodMkLeft _,by
      have he : range (fun a : A => (a,(1:I))) = Prod.snd ⁻¹' ({1}:Set I) := by
        ext ⟨a,t⟩
        simp [eq_comm]
      rw [he]
      exact isClosed_singleton.preimage continuous_snd⟩
  exact (isClosedEmbedding_mappingCylinderProduct f hf).comp hi

def prismRep (f : C(A,X)) (t : I) : (A × I) ⊕ X → I × MappingCylinder f :=
  Sum.elim (fun p => (prismTime (t,p.2),mappingCylinderProduct f (p.1,prismPosition (t,p.2))))
    (fun x => (0,mappingCylinderOriginal f x))

theorem prismRep_rel (f : C(A,X)) (t : I) (x y : (A × I) ⊕ X)
    (h : adjunctionRel (fun a : A => (a,(0:I))) f x y) : prismRep f t x = prismRep f t y := by
  have hseam (a : A) : prismRep f t (Sum.inl (a,0)) = prismRep f t (Sum.inr (f a)) := by
    have hp := prism_left t
    change ((prism (t,0)).1,mappingCylinderProduct f (a,(prism (t,0)).2)) = _
    rw [hp,mappingCylinder_seam]
    rfl
  rcases h with ⟨a,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact hseam a
  · exact (hseam a).symm

def prismRetract (f : C(A,X)) (p : I × MappingCylinder f) : I × MappingCylinder f :=
  Quot.lift (prismRep f p.1) (prismRep_rel f p.1) p.2

theorem continuous_prismRetract (f : C(A,X)) : Continuous (prismRetract f) := by
  apply (isQuotientMap_adjunctionMk (fun a : A => (a,(0:I))) f).continuous_lift_prod_right
  have he : (fun p : I × ((A × I) ⊕ X) => prismRetract f
      (p.1,adjunctionMk (fun a : A => (a,(0:I))) f p.2)) =
      (Sum.elim (fun p : I × (A × I) =>
        (prismTime (p.1,p.2.2),mappingCylinderProduct f (p.2.1,prismPosition (p.1,p.2.2))))
        (fun p : I × X => (0,mappingCylinderOriginal f p.2))) ∘
        Homeomorph.prodSumDistrib := by
    funext p
    rcases p with ⟨t,p|x⟩ <;> rfl
  rw [he]
  apply Continuous.comp _ Homeomorph.prodSumDistrib.continuous
  apply Continuous.sumElim
  · exact (continuous_prismTime.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).prodMk
      ((mappingCylinderProduct f).continuous.comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_prismPosition.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))))
  · exact continuous_const.prodMk ((mappingCylinderOriginal f).continuous.comp continuous_snd)

@[simp] theorem prismRetract_original (f : C(A,X)) (t : I) (x : X) :
    prismRetract f (t,mappingCylinderOriginal f x) = (0,mappingCylinderOriginal f x) := rfl

@[simp] theorem prismRetract_product (f : C(A,X)) (t : I) (p : A × I) :
    prismRetract f (t,mappingCylinderProduct f p) =
      (prismTime (t,p.2),mappingCylinderProduct f (p.1,prismPosition (t,p.2))) := rfl

theorem prismRetract_bottom (f : C(A,X)) (x : MappingCylinder f) : prismRetract f (0,x) = (0,x) := by
  induction x using Quot.ind with
  | mk x =>
    cases x with
    | inl p =>
      change ((prism (0,p.2)).1,mappingCylinderProduct f (p.1,(prism (0,p.2)).2)) = _
      rw [prism_bottom]
      rfl
    | inr x => rfl

theorem prismRetract_side (f : C(A,X)) (t : I) (a : A) :
    prismRetract f (t,freeEnd f a) = (t,freeEnd f a) := by
  change ((prism (t,1)).1,mappingCylinderProduct f (a,(prism (t,1)).2)) = _
  rw [prism_right]
  rfl

def prismLocus (f : C(A,X)) : Set (I × MappingCylinder f) :=
  {p | p.1 = 0 ∨ p.2 ∈ range (freeEnd f)}

theorem prismRetract_mem (f : C(A,X)) (p : I × MappingCylinder f) : prismRetract f p ∈ prismLocus f := by
  rcases p with ⟨t,x⟩
  induction x using Quot.ind with
  | mk x =>
    cases x with
    | inl p =>
      rcases prism_image (t,p.2) with h | h
      · exact Or.inl h
      · right
        exact ⟨p.1,by change _ = mappingCylinderProduct f (p.1,prismPosition (t,p.2)); rw [h]; rfl⟩
    | inr x => exact Or.inl rfl

def prismRetraction (f : C(A,X)) : C(I × MappingCylinder f,prismLocus f) :=
  ⟨fun p => ⟨prismRetract f p,prismRetract_mem f p⟩,(continuous_prismRetract f).subtype_mk _⟩

theorem prismRetract_fixed (f : C(A,X)) (p : I × MappingCylinder f) (hp : p ∈ prismLocus f) :
    prismRetract f p = p := by
  rcases hp with h | ⟨a,h⟩
  · have he : p = (0,p.2) := Prod.ext h rfl
    rw [he]
    exact prismRetract_bottom f p.2
  · have he : p = (p.1,freeEnd f a) := Prod.ext rfl h.symm
    rw [he]
    exact prismRetract_side f p.1 a

theorem prismRetraction_fixed (f : C(A,X)) (p : prismLocus f) :
    prismRetraction f p = p := Subtype.ext (prismRetract_fixed f p p.2)

theorem prismRetract_idempotent (f : C(A,X)) (p : I × MappingCylinder f) :
    prismRetract f (prismRetract f p) = prismRetract f p :=
  prismRetract_fixed f _ (prismRetract_mem f p)

/-- An actual full homotopy extension for the mapping cylinder's free end.
The closed embedding hypothesis concerns the given attaching map, rather
than an assumed homotopy-extension or cofibration property. -/
theorem exists_homotopy_extension (f : C(A,X)) (hf : IsClosedEmbedding f)
    (k : C(MappingCylinder f,Y)) (H : C(I × A,Y))
    (h₀ : ∀ a, H (0,a) = k (freeEnd f a)) :
    ∃ F : C(I × MappingCylinder f,Y), (∀ x, F (0,x) = k x) ∧
      ∀ t a, F (t,freeEnd f a) = H (t,a) := by
  let L := prismLocus f
  let e : A ≃ₜ range (freeEnd f) := (isClosedEmbedding_freeEnd f hf).isEmbedding.toHomeomorph
  let S : Bool → Set L := fun b => if b then {p | p.1.2 ∈ range (freeEnd f)} else {p | p.1.1 = 0}
  let φ : ∀ b, C(S b,Y) := fun b => by
    cases b
    · exact ⟨fun p => k p.1.1.2,k.continuous.comp
        ((continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val)⟩
    · exact ⟨fun p => H (p.1.1.1,e.symm ⟨p.1.1.2,p.2⟩),H.continuous.comp
        (((continuous_fst.comp continuous_subtype_val).comp continuous_subtype_val).prodMk
          (e.symm.continuous.comp
            (((continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val).subtype_mk _)))⟩
  have hφ : ∀ (i j : Bool) (p : L) (hi : p ∈ S i) (hj : p ∈ S j),
      φ i ⟨p,hi⟩ = φ j ⟨p,hj⟩ := by
    intro i j p hi hj
    cases i <;> cases j
    · rfl
    · change k p.1.2 = H (p.1.1,e.symm ⟨p.1.2,hj⟩)
      change p.1.1 = 0 at hi
      rw [hi,h₀]
      exact congrArg k (congrArg Subtype.val (e.apply_symm_apply ⟨p.1.2,hj⟩)).symm
    · change H (p.1.1,e.symm ⟨p.1.2,hi⟩) = k p.1.2
      change p.1.1 = 0 at hj
      rw [hj,h₀]
      exact congrArg k (congrArg Subtype.val (e.apply_symm_apply ⟨p.1.2,hi⟩))
    · rfl
  have hcov : ⋃ b, S b = univ := by
    apply eq_univ_of_forall
    intro p
    rcases p.2 with h | h
    · exact mem_iUnion.mpr ⟨false,h⟩
    · exact mem_iUnion.mpr ⟨true,h⟩
  have hclosed : ∀ b, IsClosed (S b) := by
    intro b
    cases b
    · exact isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
    · exact (isClosedEmbedding_freeEnd f hf).isClosed_range.preimage
        (continuous_snd.comp continuous_subtype_val)
  let g : C(L,Y) := ContinuousMap.liftClosedCover S φ hφ hcov hclosed (locallyFinite_of_finite _)
  let F : C(I × MappingCylinder f,Y) := g.comp (prismRetraction f)
  refine ⟨F,?_,?_⟩
  · intro x
    let p : L := ⟨(0,x),Or.inl rfl⟩
    have hp : prismRetraction f (0,x) = p := Subtype.ext (prismRetract_bottom f x)
    change g (prismRetraction f (0,x)) = k x
    rw [hp]
    exact ContinuousMap.liftClosedCover_coe (S:=S) (φ:=φ) (hφ:=hφ) (hcov:=hcov)
      (hclosed:=hclosed) (hfinite:=locallyFinite_of_finite _) (i:=false) ⟨p,rfl⟩
  · intro t a
    let p : L := ⟨(t,freeEnd f a),Or.inr ⟨a,rfl⟩⟩
    have hp : prismRetraction f (t,freeEnd f a) = p := Subtype.ext (prismRetract_side f t a)
    change g (prismRetraction f (t,freeEnd f a)) = H (t,a)
    rw [hp]
    have he := ContinuousMap.liftClosedCover_coe (S:=S) (φ:=φ) (hφ:=hφ) (hcov:=hcov)
      (hclosed:=hclosed) (hfinite:=locallyFinite_of_finite _) (i:=true) ⟨p,⟨a,rfl⟩⟩
    apply he.trans
    change H (t,e.symm ⟨freeEnd f a,_⟩) = H (t,a)
    have hea : (⟨freeEnd f a,mem_range_self a⟩ : range (freeEnd f)) = e a := rfl
    rw [hea,Homeomorph.symm_apply_apply]

/-- The actual retained outer solid torus has HEP in the actual child
plumbing space; its proof transports the explicit free-end extension through
the actual relative absorption homeomorphism. -/
theorem exists_child_outer_homotopy_extension (negative : Bool)
    (k : C(GlobalSelfPlumbing.Space negative,Y))
    (H : C(I × GlobalSelfPlumbing.OuterTorus,Y))
    (h₀ : ∀ a, H (0,a) = k (GlobalSelfPlumbing.outerMark negative a)) :
    ∃ F : C(I × GlobalSelfPlumbing.Space negative,Y), (∀ x, F (0,x) = k x) ∧
      ∀ t a, F (t,GlobalSelfPlumbing.outerMark negative a) = H (t,a) := by
  let e := ChildOuterCollarAbsorption.absorption negative
  let f := ChildOuterCollarAbsorption.outerMap negative
  let k' : C(MappingCylinder f,Y) := k.comp ⟨e,e.continuous⟩
  have hfree (a : GlobalSelfPlumbing.OuterTorus) : e (freeEnd f a) = GlobalSelfPlumbing.outerMark negative a :=
    ChildOuterCollarAbsorption.absorption_free_end negative a
  obtain ⟨F,hbottom,hside⟩ := exists_homotopy_extension f
    (GlobalSelfPlumbing.isClosedEmbedding_outerMark negative) k' H (by
      intro a
      change H (0,a) = k (e (freeEnd f a))
      rw [hfree]
      exact h₀ a)
  let G : C(I × GlobalSelfPlumbing.Space negative,Y) := F.comp
    ⟨fun p => (p.1,e.symm p.2),continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)⟩
  refine ⟨G,?_,?_⟩
  · intro x
    change F (0,e.symm x) = k x
    rw [hbottom]
    change k (e (e.symm x)) = k x
    rw [Homeomorph.apply_symm_apply]
  · intro t a
    have he : e.symm (GlobalSelfPlumbing.outerMark negative a) = freeEnd f a := by
      apply e.injective
      rw [Homeomorph.apply_symm_apply,hfree]
    change F (t,e.symm (GlobalSelfPlumbing.outerMark negative a)) = H (t,a)
    rw [he]
    exact hside t a

end Poincare4D.MappingCylinderFreeEndHEP
