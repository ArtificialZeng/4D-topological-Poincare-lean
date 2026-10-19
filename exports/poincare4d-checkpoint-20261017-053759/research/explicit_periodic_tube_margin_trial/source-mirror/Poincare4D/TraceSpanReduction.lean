import Poincare4D.ParametricAdjunction

/-! Explicit trace reduction of double mapping cylinders. The trace homotopy
is supplied as genuine continuous data over a strict section/projection pair;
the quotient maps and the jointly continuous inverse homotopy are constructed.
No homotopy-pushout invariance theorem is assumed. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.TraceSpanReduction
open Set Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology MappingCylinderHomotopy DoubleCylinderHomotopyEquiv
variable {A A' B P : Type*}
  [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace B] [TopologicalSpace P]

def cylinderMap (i : C(A,B)) (j : C(A',B)) (q : C(A,A'))
    (hi : ∀ a, j (q a) = i a) : C(MappingCylinder i,MappingCylinder j) :=
  mappingCylinderDesc i
    ⟨fun p => mappingCylinderProduct j (q p.1,p.2),
      (mappingCylinderProduct j).continuous.comp
        ((q.continuous.comp continuous_fst).prodMk continuous_snd)⟩
    (mappingCylinderOriginal j) (fun a => by
      change mappingCylinderProduct j (q a,0)=mappingCylinderOriginal j (i a)
      rw [mappingCylinder_seam,hi])

def map (i : C(A,B)) (f : C(A,P)) (j : C(A',B)) (g : C(A',P)) (q : C(A,A'))
    (hi : ∀ a,j (q a)=i a) (hf : ∀ a,g (q a)=f a) : C(Span i f,Span j g) :=
  ⟨Quot.lift (Sum.elim ((cell j g).comp (cylinderMap i j q hi)) (lower j g)) (by
      rintro _ _ ⟨a,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
      · change cell j g (mappingCylinderProduct j (q a,1))=lower j g (f a)
        exact (seam j g (q a)).trans (congrArg (lower j g) (hf a))
      · change lower j g (f a)=cell j g (mappingCylinderProduct j (q a,1))
        exact ((seam j g (q a)).trans (congrArg (lower j g) (hf a))).symm),
    continuous_adjunction_lift (freeEnd i) f _
      (((cell j g).comp (cylinderMap i j q hi)).continuous.sumElim (lower j g).continuous)⟩

theorem map_product (i : C(A,B)) (f : C(A,P)) (j : C(A',B)) (g : C(A',P)) (q : C(A,A'))
    (hi : ∀ a,j (q a)=i a) (hf : ∀ a,g (q a)=f a) (a : A) (t : I) :
    map i f j g q hi hf (cell i f (mappingCylinderProduct i (a,t)))=
      cell j g (mappingCylinderProduct j (q a,t)) := rfl

theorem map_child (i : C(A,B)) (f : C(A,P)) (j : C(A',B)) (g : C(A',P)) (q : C(A,A'))
    (hi : ∀ a,j (q a)=i a) (hf : ∀ a,g (q a)=f a) (b : B) :
    map i f j g q hi hf (cell i f (mappingCylinderOriginal i b))=
      cell j g (mappingCylinderOriginal j b) := rfl

theorem map_parent (i : C(A,B)) (f : C(A,P)) (j : C(A',B)) (g : C(A',P)) (q : C(A,A'))
    (hi : ∀ a,j (q a)=i a) (hf : ∀ a,g (q a)=f a) (p : P) :
    map i f j g q hi hf (lower i f p)=lower j g p := rfl

theorem map_roundtrip (i : C(A,B)) (f : C(A,P)) (j : C(A',B)) (g : C(A',P))
    (q : C(A,A')) (s : C(A',A))
    (hi : ∀ a,j (q a)=i a) (hf : ∀ a,g (q a)=f a)
    (hj : ∀ a,i (s a)=j a) (hg : ∀ a,f (s a)=g a)
    (hsq : ∀ a,s (q a)=a) (z : Span i f) :
    map j g i f s hj hg (map i f j g q hi hf z)=z := by
  induction z using Quot.ind with
  | mk z =>
    cases z with
    | inr p => rfl
    | inl z =>
      induction z using Quot.ind with
      | mk z =>
        cases z with
        | inr b => rfl
        | inl a =>
          change cell i f (mappingCylinderProduct i (s (q a.1),a.2))=
            cell i f (mappingCylinderProduct i a)
          rw [hsq]

variable (j : C(A',B)) (g : C(A',P)) (q : C(A,A')) (s : C(A',A))
    (hqs : ∀ a,q (s a)=a)

def forward : C(Span (j.comp q) (g.comp q),Span j g) :=
  map (j.comp q) (g.comp q) j g q (fun _=>rfl) (fun _=>rfl)

def backward : C(Span j g,Span (j.comp q) (g.comp q)) :=
  map j g (j.comp q) (g.comp q) s
    (fun a=>congrArg j (hqs a)) (fun a=>congrArg g (hqs a))

theorem forward_backward (z : Span j g) :
    forward j g q (backward j g q s hqs z)=z :=
  map_roundtrip j g (j.comp q) (g.comp q) s q
    (fun a=>congrArg j (hqs a)) (fun a=>congrArg g (hqs a))
    (fun _=>rfl) (fun _=>rfl) hqs z

variable (H : (ContinuousMap.id A).Homotopy (s.comp q))
    (hH : ∀ t a,q (H (t,a))=q a)

def productHomotopy : C(I × (A × I),Span (j.comp q) (g.comp q)) :=
  ⟨fun p=>cell (j.comp q) (g.comp q)
      (mappingCylinderProduct (j.comp q) (H (p.1,p.2.1),p.2.2)),
    (cell (j.comp q) (g.comp q)).continuous.comp
      ((mappingCylinderProduct (j.comp q)).continuous.comp
        ((H.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd)))⟩

def childHomotopy : C(I × B,Span (j.comp q) (g.comp q)) :=
  ⟨fun p=>cell (j.comp q) (g.comp q) (mappingCylinderOriginal (j.comp q) p.2),
    (cell (j.comp q) (g.comp q)).continuous.comp
      ((mappingCylinderOriginal (j.comp q)).continuous.comp continuous_snd)⟩

include hH in
theorem product_zero (u : I) (a : A) :
    productHomotopy j g q s H (u,(a,0))=childHomotopy j g q (u,(j.comp q) a) := by
  change cell (j.comp q) (g.comp q) (mappingCylinderProduct (j.comp q) (H (u,a),0))=_
  rw [mappingCylinder_seam]
  exact congrArg (fun b=>cell (j.comp q) (g.comp q) (mappingCylinderOriginal (j.comp q) b))
    (congrArg j (hH u a))

def cylinderHomotopy : C(I × MappingCylinder (j.comp q),Span (j.comp q) (g.comp q)) :=
  ParametricAdjunction.desc (fun a : A=>(a,(0:I))) (j.comp q)
    (productHomotopy j g q s H) (childHomotopy j g q) (product_zero j g q s H hH)

theorem cylinder_product (u : I) (a : A) (t : I) :
    cylinderHomotopy j g q s H hH (u,mappingCylinderProduct (j.comp q) (a,t))=
      cell (j.comp q) (g.comp q) (mappingCylinderProduct (j.comp q) (H (u,a),t)) := rfl

theorem cylinder_child (u : I) (b : B) :
    cylinderHomotopy j g q s H hH (u,mappingCylinderOriginal (j.comp q) b)=
      cell (j.comp q) (g.comp q) (mappingCylinderOriginal (j.comp q) b) := rfl

theorem cylinder_freeEnd (u : I) (a : A) :
    cylinderHomotopy j g q s H hH (u,freeEnd (j.comp q) a)=
      lower (j.comp q) (g.comp q) ((g.comp q) a) := by
  change cell (j.comp q) (g.comp q) (freeEnd (j.comp q) (H (u,a)))=_
  rw [seam]
  exact congrArg (lower (j.comp q) (g.comp q)) (congrArg g (hH u a))

def parentHomotopy : C(I × P,Span (j.comp q) (g.comp q)) :=
  ⟨fun p=>lower (j.comp q) (g.comp q) p.2,
    (lower (j.comp q) (g.comp q)).continuous.comp continuous_snd⟩

def deformationMap : C(I × Span (j.comp q) (g.comp q),Span (j.comp q) (g.comp q)) :=
  ParametricAdjunction.desc (freeEnd (j.comp q)) (g.comp q)
    (cylinderHomotopy j g q s H hH) (parentHomotopy j g q)
      (cylinder_freeEnd j g q s H hH)

theorem deformation_product (u : I) (a : A) (t : I) :
    deformationMap j g q s H hH (u,cell (j.comp q) (g.comp q)
      (mappingCylinderProduct (j.comp q) (a,t)))=
        cell (j.comp q) (g.comp q) (mappingCylinderProduct (j.comp q) (H (u,a),t)) := rfl

theorem deformation_child (u : I) (b : B) :
    deformationMap j g q s H hH (u,cell (j.comp q) (g.comp q)
      (mappingCylinderOriginal (j.comp q) b))=
        cell (j.comp q) (g.comp q) (mappingCylinderOriginal (j.comp q) b) := rfl

theorem deformation_parent (u : I) (p : P) :
    deformationMap j g q s H hH (u,lower (j.comp q) (g.comp q) p)=
      lower (j.comp q) (g.comp q) p := rfl

theorem deformation_zero (z : Span (j.comp q) (g.comp q)) :
    deformationMap j g q s H hH (0,z)=z := by
  induction z using Quot.ind with
  | mk z =>
    cases z with
    | inr p => rfl
    | inl z =>
      induction z using Quot.ind with
      | mk z =>
        cases z with
        | inr b => rfl
        | inl a =>
          change cell (j.comp q) (g.comp q)
            (mappingCylinderProduct (j.comp q) (H (0,a.1),a.2))=_
          rw [H.apply_zero]
          rfl

theorem deformation_one (z : Span (j.comp q) (g.comp q)) :
    deformationMap j g q s H hH (1,z)=
      backward j g q s hqs (forward j g q z) := by
  induction z using Quot.ind with
  | mk z =>
    cases z with
    | inr p => rfl
    | inl z =>
      induction z using Quot.ind with
      | mk z =>
        cases z with
        | inr b => rfl
        | inl a =>
          change cell (j.comp q) (g.comp q)
            (mappingCylinderProduct (j.comp q) (H (1,a.1),a.2))=_
          rw [H.apply_one]
          rfl

/-- The actual descended homotopy fixes both original spaces and preserves
cylinder time on every trace representative. -/
def deformation :
    (ContinuousMap.id (Span (j.comp q) (g.comp q))).HomotopyRel
      ((backward j g q s hqs).comp (forward j g q))
      (range (fun b=>cell (j.comp q) (g.comp q) (mappingCylinderOriginal (j.comp q) b)) ∪
        range (lower (j.comp q) (g.comp q))) where
  toContinuousMap:=deformationMap j g q s H hH
  map_zero_left:=deformation_zero j g q s H hH
  map_one_left:=deformation_one j g q s hqs H hH
  prop' u z hz:=by
    rcases hz with ⟨b,rfl⟩ | ⟨p,rfl⟩ <;> rfl

def spanEquiv : Span (j.comp q) (g.comp q) ≃ₕ Span j g where
  toFun:=forward j g q
  invFun:=backward j g q s hqs
  left_inv:=⟨(deformation j g q s hqs H hH).toHomotopy.symm⟩
  right_inv:=by
    have he:(forward j g q).comp (backward j g q s hqs)=ContinuousMap.id _ := by
      ext z
      exact forward_backward j g q s hqs z
    exact ⟨(Homotopy.refl (ContinuousMap.id _)).cast he.symm rfl⟩

end Poincare4D.TraceSpanReduction
