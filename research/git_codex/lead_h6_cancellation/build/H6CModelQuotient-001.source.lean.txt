import H6CModelPair
noncomputable section
set_option autoImplicit false
open Set Function Topology Metric TopologicalSpace
open DifferentialGeometry.Topology (Disk)
namespace Poincare4D.Section10H6
open Section10Skeleton ProperCobordism
open CompactTriadInterface (Handle sphereDisk zeroDisk)
open RefGeometry

theorem reference_overlap (p : Handle 2) (q : Handle 3)
    (h : (reference3 q).val = (reference2 p).val) :
    ∃ c a : Disk 2, p = (c,sphereDisk (referenceAlong.first a)) ∧
      q = (sphereDisk (referenceAcross.first c),a) := by
  let y := (reference3 q).val
  have h3 : y ∈ H3 := (reference3 q).property
  have h2 : y ∈ H2 := by
    dsimp [y]
    rw [h]
    exact (reference2 p).property
  have ht : y.2 = 1-‖y.1.1‖ := by linarith [h2.2.1,h3.2.1]
  let c : Disk 2 := ⟨y.1.1,by
    change dist _ 0 ≤ 1
    rw [dist_zero_right]
    linarith [h3.1,h3.2.1]⟩
  let a : Disk 2 := ⟨(inv3 y).2,by
    change dist _ 0 ≤ 1
    rw [dist_zero_right]
    exact (inv3_mem h3).2⟩
  have hi : ((c.val,1-‖c.val‖),a.val) = inv3 y := Prod.ext (Prod.ext rfl ht.symm) rfl
  have he3 : (reference3 (sphereDisk (referenceAcross.first c),a)).val = y := by
    rw [reference3_cross,hi]
    exact chart3_inv3 h3
  have he2 : (reference2 (c,sphereDisk (referenceAlong.first a))).val = y :=
    (reference_cross c a).symm.trans he3
  refine ⟨c,a,(reference2.injective (Subtype.ext (h.symm.trans he2.symm))),?_⟩
  exact reference3.injective (Subtype.ext he3.symm)

variable {P : Type} [TopologicalSpace P] {U : Opens P} {Z : RelTriad U}
variable (D : CancellingPresentation Z) (k : Fin D.three)

def normalize2 : Handle 2 ≃ₜ Handle 2 := (Homeomorph.refl (Disk 2)).prodCongr
  (coneSphereHomeomorph ((D.alongPair k).change referenceAlong) (D.along k (zeroDisk 2)))
def normalize3 : Handle 3 ≃ₜ Handle 3 :=
  (coneSphereHomeomorph ((D.acrossPair k).change referenceAcross) (D.across k (zeroDisk 2))).prodCongr
    (Homeomorph.refl (Disk 2))

theorem normalize2_cross (c a : Disk 2) : normalize2 D k (c,sphereDisk (D.along k a)) =
    (c,sphereDisk (referenceAlong.first a)) := by
  apply Prod.ext
  · rfl
  · change coneSphereHomeomorph _ _ (sphereDisk (D.along k a)) = _
    rw [coneSphereHomeomorph_boundary]
    exact congrArg sphereDisk ((D.alongPair k).change_first referenceAlong a)
theorem normalize3_cross (c a : Disk 2) : normalize3 D k (sphereDisk (D.across k c),a) =
    (sphereDisk (referenceAcross.first c),a) := by
  apply Prod.ext
  · change coneSphereHomeomorph _ _ (sphereDisk (D.across k c)) = _
    rw [coneSphereHomeomorph_boundary]
    exact congrArg sphereDisk ((D.acrossPair k).change_first referenceAcross c)
  · rfl

def model2 : Handle 2 ≃ₜ H2 := (normalize2 D k).trans reference2
def model3 : Handle 3 ≃ₜ H3 := (normalize3 D k).trans reference3

theorem model_cross (c a : Disk 2) :
    (model3 D k (sphereDisk (D.across k c),a)).val =
      (model2 D k (c,sphereDisk (D.along k a))).val := by
  change (reference3 (normalize3 D k _)).val = (reference2 (normalize2 D k _)).val
  rw [normalize2_cross,normalize3_cross]
  exact reference_cross c a

theorem model_cross_only (p : Handle 2) (q : Handle 3)
    (h : (model3 D k q).val = (model2 D k p).val) :
    ∃ c a : Disk 2, p = (c,sphereDisk (D.along k a)) ∧ q = (sphereDisk (D.across k c),a) := by
  obtain ⟨c,a,hp,hq⟩ := reference_overlap (normalize2 D k p) (normalize3 D k q) h
  exact ⟨c,a,(normalize2 D k).injective (hp.trans (normalize2_cross D k c a).symm),
    (normalize3 D k).injective (hq.trans (normalize3_cross D k c a).symm)⟩

abbrev ReferenceBody := (H2 ∪ H3 : Set Pt)

def modelInto : Handle 2 ⊕ Handle 3 → ReferenceBody
  | .inl p => ⟨(model2 D k p).val,Or.inl (model2 D k p).property⟩
  | .inr q => ⟨(model3 D k q).val,Or.inr (model3 D k q).property⟩

theorem modelInto_continuous : Continuous (modelInto D k) := by
  apply continuous_sum_dom.2
  exact ⟨(continuous_subtype_val.comp (model2 D k).continuous).subtype_mk _,
    (continuous_subtype_val.comp (model3 D k).continuous).subtype_mk _⟩

theorem modelInto_kernel (x y : Handle 2 ⊕ Handle 3) :
    pairRelation D k x y ↔ modelInto D k x = modelInto D k y := by
  cases x with
  | inl p =>
    cases y with
    | inl q =>
      constructor
      · intro h; change p = q at h; rw [h]
      · intro h; exact (model2 D k).injective (Subtype.ext (congrArg (fun z : ReferenceBody => z.val) h))
    | inr q =>
      constructor
      · rintro ⟨c,a,rfl,rfl⟩; exact Subtype.ext (model_cross D k c a).symm
      · intro h; exact model_cross_only D k p q (congrArg (fun z : ReferenceBody => z.val) h).symm
  | inr q =>
    cases y with
    | inl p =>
      constructor
      · rintro ⟨c,a,rfl,rfl⟩; exact Subtype.ext (model_cross D k c a)
      · intro h; exact model_cross_only D k p q (congrArg (fun z : ReferenceBody => z.val) h)
    | inr p =>
      constructor
      · intro h; change q = p at h; rw [h]
      · intro h; exact (model3 D k).injective (Subtype.ext (congrArg (fun z : ReferenceBody => z.val) h))

def modelQuotient : Quotient (pairSetoid D k) → ReferenceBody :=
  Quotient.lift (modelInto D k) (fun x y h => (modelInto_kernel D k x y).1 h)

theorem modelQuotient_bijective : Bijective (modelQuotient D k) := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with | h x =>
      induction y using Quotient.inductionOn with | h y =>
        intro h; exact Quotient.sound ((modelInto_kernel D k x y).2 h)
  · rintro ⟨y,hy⟩
    rcases hy with h2 | h3
    · refine ⟨Quotient.mk _ (.inl ((model2 D k).symm ⟨y,h2⟩)),Subtype.ext ?_⟩
      exact congrArg (fun z : H2 => z.val) ((model2 D k).apply_symm_apply ⟨y,h2⟩)
    · refine ⟨Quotient.mk _ (.inr ((model3 D k).symm ⟨y,h3⟩)),Subtype.ext ?_⟩
      exact congrArg (fun z : H3 => z.val) ((model3 D k).apply_symm_apply ⟨y,h3⟩)

/-- The explicit crossing quotient is the literal reference pair union. -/
def referencePairHomeomorph : Quotient (pairSetoid D k) ≃ₜ ReferenceBody :=
  ((modelInto_continuous D k).quotient_lift _).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (modelQuotient D k) (modelQuotient_bijective D k))

@[simp] theorem referencePairHomeomorph_inl (p : Handle 2) :
    (referencePairHomeomorph D k (Quotient.mk _ (.inl p))).val = (model2 D k p).val := rfl
@[simp] theorem referencePairHomeomorph_inr (q : Handle 3) :
    (referencePairHomeomorph D k (Quotient.mk _ (.inr q))).val = (model3 D k q).val := rfl
end Poincare4D.Section10H6
