import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.HornSpatialDeformation
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.FormalImmersionReverse

noncomputable section

/-! Actual representatives on a horn and a spatial neighbourhood are glued
on the closed endpoint region, then pulled back by the explicit same-spatial
endpoint. No global representative on that region is input. -/

noncomputable section
set_option autoImplicit false

namespace PunctureSmoothing.Microbundle
namespace HornSpatial

open Set Topology TopologicalSpace Function
open scoped ContinuousMap

variable {E M Q T T' P A B : Type*} [TopologicalSpace E] [Zero E]
  [TopologicalSpace M] [TopologicalSpace Q] [TopologicalSpace T] [TopologicalSpace T']
  [TopologicalSpace P] [TopologicalSpace A] [TopologicalSpace B]

/-- The original spatial coordinate on a parameterized neighbourhood. -/
def neighbourhoodProjection (P : Type*) [TopologicalSpace P] (U : Set M) : C(P × U,M) :=
  ⟨fun p ↦ p.2.val, continuous_subtype_val.comp continuous_snd⟩

/-- The original horn-family source point with the same physical fibre point. -/
def hornPoint {n : ℕ} (ξ : Microbundle E M T)
    (k : Fin (n+1)) (p : horn k) (x : T) :
    PullbackTotal ξ (ContinuousMap.snd : C(horn k × M,M)) :=
  ⟨((p,ξ.projection x),x),rfl⟩

/-- The original spatial-family point with the same physical fibre point. -/
def spatialPoint (ξ : Microbundle E M T) (U : Set M) (p : P) (x : T)
    (hx : ξ.projection x ∈ U) : PullbackTotal ξ (neighbourhoodProjection P U) :=
  ⟨((p,⟨ξ.projection x,hx⟩),x),rfl⟩

/-- The literal overlap point, retaining both original parameter tags. -/
def overlapPoint {n : ℕ} (ξ : Microbundle E M T) (k : Fin (n+1))
    (U : Set M) (p : horn k) (x : T) (hx : ξ.projection x ∈ U) :
    PullbackTotal ξ (neighbourhoodProjection (horn k) U) :=
  ⟨((p,⟨ξ.projection x,hx⟩),x),rfl⟩

/-- Forget only the neighbourhood subtype in an actual overlap source. -/
def overlapToHorn {n : ℕ} (ξ : Microbundle E M T) (k : Fin (n+1)) (U : Set M) :
    C(PullbackTotal ξ (neighbourhoodProjection (horn k) U),
      PullbackTotal ξ (ContinuousMap.snd : C(horn k × M,M))) :=
  ⟨fun z ↦ ⟨((z.val.1.1,z.val.1.2.val),z.val.2),z.property⟩,
    ((((continuous_fst.comp (continuous_fst.comp continuous_subtype_val))).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp
        (continuous_fst.comp continuous_subtype_val)))).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩

/-- Forget only the horn subtype in an actual overlap source. -/
def overlapToSpatial {n : ℕ} (ξ : Microbundle E M T) (k : Fin (n+1)) (U : Set M) :
    C(PullbackTotal ξ (neighbourhoodProjection (horn k) U),
      PullbackTotal ξ (neighbourhoodProjection (Simplex n) U)) :=
  ⟨fun z ↦ ⟨((z.val.1.1.val,z.val.1.2),z.val.2),z.property⟩,
    (((continuous_subtype_val.comp (continuous_fst.comp
      (continuous_fst.comp continuous_subtype_val))).prodMk
      (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩

private def overlapTotalHomeomorph {n : ℕ} (ξ : Microbundle E M T)
    (k : Fin (n+1)) (U : Set M) :
    PullbackTotal ξ (neighbourhoodProjection (horn k) U) ≃ₜ
      {z : Simplex n × T | z.1 ∈ horn k ∧ ξ.projection z.2 ∈ U} := by
  let f : PullbackTotal ξ (neighbourhoodProjection (horn k) U) →
      {z : Simplex n × T | z.1 ∈ horn k ∧ ξ.projection z.2 ∈ U} := fun z ↦
    ⟨(z.val.1.1.val,z.val.2),z.val.1.1.property,z.property ▸ z.val.1.2.property⟩
  let g : {z : Simplex n × T | z.1 ∈ horn k ∧ ξ.projection z.2 ∈ U} →
      PullbackTotal ξ (neighbourhoodProjection (horn k) U) :=
    fun z ↦ overlapPoint ξ k U ⟨z.val.1,z.property.1⟩ z.val.2 z.property.2
  have hf : Continuous f :=
    (((continuous_subtype_val.comp (continuous_fst.comp
      (continuous_fst.comp continuous_subtype_val))).prodMk
      (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  have hg : Continuous g :=
    ((((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      ((ξ.projection.continuous.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  refine { toFun := f
           invFun := g
           continuous_toFun := hf
           continuous_invFun := hg
           left_inv := ?_
           right_inv := fun _ ↦ rfl }
  intro z
  apply Subtype.ext
  exact Prod.ext (Prod.ext rfl (Subtype.ext z.property.symm)) rfl

/-- A genuinely open overlap germ in the actual pullback subtype is precisely
an ambient open set after retaining the original parameter and physical point.
Thus using such an ambient compatibility set adds no global-domain assumption. -/
theorem exists_ambient_overlap_germ {n : ℕ} (ξ : Microbundle E M T)
    (k : Fin (n+1)) (U : Set M)
    (O₀ : Set (PullbackTotal ξ (neighbourhoodProjection (horn k) U))) (hO₀ : IsOpen O₀) :
    ∃ O : Set (Simplex n × T), IsOpen O ∧
      ∀ (p : horn k) (x : T) (hx : ξ.projection x ∈ U),
        (p.val,x) ∈ O ↔ overlapPoint ξ k U p x hx ∈ O₀ := by
  let e := overlapTotalHomeomorph ξ k U
  obtain ⟨O,hO,hEq⟩ := isOpen_induced_iff.mp (hO₀.preimage e.symm.continuous)
  refine ⟨O,hO,?_⟩
  intro p x hx
  change (⟨(p.val,x),p.property,hx⟩ :
    {z : Simplex n × T | z.1 ∈ horn k ∧ ξ.projection z.2 ∈ U}) ∈
      Subtype.val ⁻¹' O ↔ _
  rw [hEq]
  rfl

private def rebasePoint (ξ : Microbundle E M T) (q : C(A,M)) (q' : C(B,M))
    (j : C(B,A)) (hj : ∀ b, q (j b) = q' b) :
    C(PullbackTotal ξ q', PullbackTotal ξ q) :=
  ⟨fun z ↦ ⟨(j z.val.1,z.val.2),(hj z.val.1).trans z.property⟩,
    ((j.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩

private def rebaseRepresentative (ξ : Microbundle E M T) (η : Microbundle E Q T')
    (q : C(A,M)) (q' : C(B,M)) (j : C(B,A)) (hj : ∀ b, q (j b) = q' b)
    (f : C(A,Q)) (F : BundleMapRepresentative (pullback ξ q) η f) :
    BundleMapRepresentative (pullback ξ q') η (f.comp j) := by
  let L := rebasePoint ξ q q' j hj
  refine
    { source := L ⁻¹' F.source
      open_source := F.open_source.preimage L.continuous
      section_mem_source := ?_
      toFun := F.toFun ∘ L
      continuousOn_toFun := F.continuousOn_toFun.comp L.continuous.continuousOn (fun _ hz ↦ hz)
      map_section := ?_
      projection_eq := ?_
      fibre_injective := ?_ }
  · intro b
    have hL : L ((pullback ξ q').sectionMap b) = (pullback ξ q).sectionMap (j b) := by
      apply Subtype.ext
      exact Prod.ext rfl (congrArg ξ.sectionMap (hj b).symm)
    change L ((pullback ξ q').sectionMap b) ∈ F.source
    rw [hL]
    exact F.section_mem_source _
  · intro b
    change F.toFun (L ((pullback ξ q').sectionMap b)) = η.sectionMap (f (j b))
    have hL : L ((pullback ξ q').sectionMap b) = (pullback ξ q).sectionMap (j b) := by
      apply Subtype.ext
      exact Prod.ext rfl (congrArg ξ.sectionMap (hj b).symm)
    rw [hL,F.map_section]
  · intro z hz
    exact F.projection_eq (L z) hz
  · intro b x hx y hy heq
    have hxy := F.fibre_injective (j b) ⟨hx.1,congrArg j hx.2⟩
      ⟨hy.1,congrArg j hy.2⟩ heq
    apply Subtype.ext
    exact Prod.ext (hx.2.trans hy.2.symm)
      (congrArg (fun z : PullbackTotal ξ q ↦ z.val.2) hxy)

private def restrictedTotalHomeomorph (ξ : Microbundle E A T) (C : Set A) :
    PullbackTotal ξ (⟨Subtype.val,continuous_subtype_val⟩ : C(C,A)) ≃ₜ
      (ξ.projection ⁻¹' C) := by
  let f : PullbackTotal ξ (⟨Subtype.val,continuous_subtype_val⟩ : C(C,A)) →
      (ξ.projection ⁻¹' C) := fun z ↦ ⟨z.val.2, by
    change ξ.projection z.val.2 ∈ C
    rw [←z.property]
    exact z.val.1.property⟩
  let g : (ξ.projection ⁻¹' C) →
      PullbackTotal ξ (⟨Subtype.val,continuous_subtype_val⟩ : C(C,A)) :=
    fun z ↦ ⟨(⟨ξ.projection z.val,z.property⟩,z.val),rfl⟩
  refine { toFun := f
           invFun := g
           continuous_toFun := (continuous_snd.comp continuous_subtype_val).subtype_mk _
           continuous_invFun := (((ξ.projection.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
             continuous_subtype_val).subtype_mk _
           left_inv := ?_
           right_inv := fun _ ↦ rfl }
  intro z
  apply Subtype.ext
  exact Prod.ext (Subtype.ext z.property.symm) rfl

/-- Pull a true representative on a closed-base restriction back to an actual
ambient open domain, continuous only on the appropriate closed piece. -/
private theorem exists_closed_piece_values (ξ : Microbundle E A T)
    (η : Microbundle E Q T') (f : C(A,Q)) (C : Set A)
    (R : BundleMapRepresentative
      (pullback ξ (⟨Subtype.val,continuous_subtype_val⟩ : C(C,A))) η
      (f.comp ⟨Subtype.val,continuous_subtype_val⟩)) :
    ∃ (O : Set T) (G : T → T'), IsOpen O ∧
      (∀ a ∈ C, ξ.sectionMap a ∈ O) ∧
      ContinuousOn G (ξ.projection ⁻¹' C ∩ O) ∧
      (∀ a ∈ C, G (ξ.sectionMap a) = η.sectionMap (f a)) ∧
      (∀ x, ∀ hx : ξ.projection x ∈ C, x ∈ O →
        (⟨(⟨ξ.projection x,hx⟩,x),rfl⟩ : PullbackTotal ξ
          (⟨Subtype.val,continuous_subtype_val⟩ : C(C,A))) ∈ R.source ∧
        G x = R.toFun ⟨(⟨ξ.projection x,hx⟩,x),rfl⟩) ∧
      (∀ x, ξ.projection x ∈ C → x ∈ O → η.projection (G x) = f (ξ.projection x)) ∧
      ∀ a ∈ C, InjOn G (O ∩ ξ.projection ⁻¹' {a}) := by
  classical
  let e := restrictedTotalHomeomorph ξ C
  have ho : IsOpen (e.symm ⁻¹' R.source) := R.open_source.preimage e.symm.continuous
  obtain ⟨O,hO,hEq⟩ := isOpen_induced_iff.mp ho
  have hm (z : ξ.projection ⁻¹' C) : z.val ∈ O ↔ e.symm z ∈ R.source := by
    change z ∈ Subtype.val ⁻¹' O ↔ z ∈ e.symm ⁻¹' R.source
    rw [hEq]
  let G : T → T' := fun x ↦ if hx : ξ.projection x ∈ C then
    R.toFun (e.symm ⟨x,hx⟩) else η.sectionMap (f (ξ.projection x))
  have hG (x : T) (hx : ξ.projection x ∈ C) :
      G x = R.toFun (e.symm ⟨x,hx⟩) := by simp only [G,dite_eq_left hx]
  have hsection (a : A) (ha : a ∈ C) :
      e.symm ⟨ξ.sectionMap a,by change ξ.projection (ξ.sectionMap a) ∈ C; rw [ξ.projection_section]; exact ha⟩ =
      (pullback ξ (⟨Subtype.val,continuous_subtype_val⟩ : C(C,A))).sectionMap ⟨a,ha⟩ := by
    apply Subtype.ext
    exact Prod.ext (Subtype.ext (ξ.projection_section a)) rfl
  have hs (a : A) (ha : a ∈ C) : ξ.sectionMap a ∈ O := by
    apply (hm ⟨ξ.sectionMap a,by change ξ.projection (ξ.sectionMap a) ∈ C; rw [ξ.projection_section]; exact ha⟩).mpr
    rw [hsection a ha]
    exact R.section_mem_source _
  refine ⟨O,G,hO,hs,?_,?_,?_,?_,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    let S : Set T := ξ.projection ⁻¹' C ∩ O
    let j : S → PullbackTotal ξ (⟨Subtype.val,continuous_subtype_val⟩ : C(C,A)) :=
      fun z ↦ e.symm ⟨z.val,z.property.1⟩
    have hj : Continuous j := e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
    exact (R.continuousOn_toFun.domRestrict.comp
      (hj.subtype_mk fun z ↦ (hm ⟨z.val,z.property.1⟩).mp z.property.2)).congr
        (fun z ↦ (hG z.val z.property.1).symm)
  · intro a ha
    rw [hG _ (by rw [ξ.projection_section];exact ha),hsection a ha,R.map_section]
    rfl
  · intro x hx hxO
    exact ⟨(hm ⟨x,hx⟩).mp hxO,hG x hx⟩
  · intro x hx hxO
    rw [hG x hx]
    exact R.projection_eq _ ((hm ⟨x,hx⟩).mp hxO)
  · intro a ha x hx y hy hxy
    have hCx : ξ.projection x ∈ C := hx.2 ▸ ha
    have hCy : ξ.projection y ∈ C := hy.2 ▸ ha
    have heq : R.toFun (e.symm ⟨x,hCx⟩) = R.toFun (e.symm ⟨y,hCy⟩) :=
      (hG x hCx).symm.trans (hxy.trans (hG y hCy))
    have hpoints := R.fibre_injective ⟨a,ha⟩
      ⟨(hm ⟨x,hCx⟩).mp hx.1,Subtype.ext hx.2⟩
      ⟨(hm ⟨y,hCy⟩).mp hy.1,Subtype.ext hy.2⟩ heq
    exact congrArg (fun z : PullbackTotal ξ
      (⟨Subtype.val,continuous_subtype_val⟩ : C(C,A)) ↦ z.val.2) hpoints

private def restrictionPoint (ξ : Microbundle E A T) (C : Set A)
    (x : T) (hx : ξ.projection x ∈ C) :
    PullbackTotal ξ (⟨Subtype.val,continuous_subtype_val⟩ : C(C,A)) :=
  ⟨(⟨ξ.projection x,hx⟩,x),rfl⟩

private theorem restrictionPoint_section (ξ : Microbundle E A T) (C : Set A)
    (a : A) (ha : a ∈ C) :
    restrictionPoint ξ C (ξ.sectionMap a) (by rw [ξ.projection_section];exact ha) =
      (pullback ξ (⟨Subtype.val,continuous_subtype_val⟩ : C(C,A))).sectionMap ⟨a,ha⟩ := by
  apply Subtype.ext
  exact Prod.ext (Subtype.ext (ξ.projection_section a)) rfl

private def retargetBase {ξ : Microbundle E A T} {η : Microbundle E Q T'}
    {f : C(A,Q)} (R : BundleMapRepresentative ξ η f) (f' : C(A,Q))
    (heq : ∀ a, f a = f' a) : BundleMapRepresentative ξ η f' where
  source := R.source
  open_source := R.open_source
  section_mem_source := R.section_mem_source
  toFun := R.toFun
  continuousOn_toFun := R.continuousOn_toFun
  map_section a := (R.map_section a).trans (congrArg η.sectionMap (heq a))
  projection_eq x hx := (R.projection_eq x hx).trans (heq (ξ.projection x))
  fibre_injective := R.fibre_injective

private theorem glue_closed_representatives (ξ : Microbundle E A T)
    (η : Microbundle E Q T') (C₀ C₁ : Set A)
    (hC₀ : IsClosed C₀) (hC₁ : IsClosed C₁) (hcover : C₀ ∪ C₁ = univ)
    (f₀ : C(C₀,Q)) (f₁ : C(C₁,Q))
    (R₀ : BundleMapRepresentative
      (pullback ξ (⟨Subtype.val,continuous_subtype_val⟩ : C(C₀,A))) η f₀)
    (R₁ : BundleMapRepresentative
      (pullback ξ (⟨Subtype.val,continuous_subtype_val⟩ : C(C₁,A))) η f₁)
    (O : Set T) (hO : IsOpen O)
    (hsO : ∀ a ∈ C₀, a ∈ C₁ → ξ.sectionMap a ∈ O)
    (hcompat : ∀ x (h₀ : ξ.projection x ∈ C₀) (h₁ : ξ.projection x ∈ C₁),
      x ∈ O → R₀.toFun (restrictionPoint ξ C₀ x h₀) =
        R₁.toFun (restrictionPoint ξ C₁ x h₁)) :
    ∃ (f : C(A,Q)) (R : BundleMapRepresentative ξ η f),
      (∀ x ∈ R.source, ∀ h₀ : ξ.projection x ∈ C₀,
        restrictionPoint ξ C₀ x h₀ ∈ R₀.source ∧
        R.toFun x = R₀.toFun (restrictionPoint ξ C₀ x h₀)) ∧
      ∀ x ∈ R.source, ∀ h₁ : ξ.projection x ∈ C₁,
        restrictionPoint ξ C₁ x h₁ ∈ R₁.source ∧
        R.toFun x = R₁.toFun (restrictionPoint ξ C₁ x h₁) := by
  classical
  have hbase (a : A) (ha₀ : a ∈ C₀) (ha₁ : a ∈ C₁) :
      f₀ ⟨a,ha₀⟩ = f₁ ⟨a,ha₁⟩ := by
    have he := hcompat (ξ.sectionMap a)
      (by rw [ξ.projection_section];exact ha₀)
      (by rw [ξ.projection_section];exact ha₁) (hsO a ha₀ ha₁)
    rw [restrictionPoint_section ξ C₀ a ha₀,restrictionPoint_section ξ C₁ a ha₁,
      R₀.map_section,R₁.map_section] at he
    simpa only [η.projection_section] using congrArg η.projection he
  let C : Bool → Set A := fun i ↦ cond i C₁ C₀
  have hCc : ∀ i, IsClosed (C i) := by intro i;cases i;exact hC₀;exact hC₁
  have hcov : ⋃ i, C i = univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro a
    have ha : a ∈ C₀ ∪ C₁ := by rw [hcover];exact mem_univ _
    rcases ha with ha | ha
    · exact mem_iUnion.mpr ⟨false,ha⟩
    · exact mem_iUnion.mpr ⟨true,ha⟩
  let b : ∀ i, C i → Q := fun i ↦ by cases i;exact fun x ↦ f₀ x;exact fun x ↦ f₁ x
  have hb : ∀ i j (a : A) (hi : a ∈ C i) (hj : a ∈ C j),
      b i ⟨a,hi⟩ = b j ⟨a,hj⟩ := by
    intro i j a hi hj
    cases i <;> cases j
    · rfl
    · exact hbase a hi hj
    · exact (hbase a hj hi).symm
    · rfl
  let f : A → Q := Set.liftCover C b hb hcov
  have hfval (i : Bool) (a : A) (ha : a ∈ C i) : f a = b i ⟨a,ha⟩ :=
    Set.liftCover_of_mem (S := C) (f := b) (hf := hb) (hS := hcov) ha
  have hfc : Continuous f := (locallyFinite_of_finite C).continuous hcov hCc (fun i ↦ by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (b i) := by cases i;exact f₀.continuous;exact f₁.continuous
    exact hc.congr (fun a ↦ (hfval i a.val a.property).symm))
  let fC : C(A,Q) := ⟨f,hfc⟩
  let S₀ := retargetBase R₀ (fC.comp ⟨Subtype.val,continuous_subtype_val⟩)
    (fun a ↦ (hfval false a.val a.property).symm)
  let S₁ := retargetBase R₁ (fC.comp ⟨Subtype.val,continuous_subtype_val⟩)
    (fun a ↦ (hfval true a.val a.property).symm)
  obtain ⟨V₀,G₀,hV₀,hs₀,hG₀,hsec₀,hval₀,hproj₀,hinj₀⟩ :=
    exists_closed_piece_values ξ η fC C₀ S₀
  obtain ⟨V₁,G₁,hV₁,hs₁,hG₁,hsec₁,hval₁,hproj₁,hinj₁⟩ :=
    exists_closed_piece_values ξ η fC C₁ S₁
  let V : Bool → Set T := fun i ↦ cond i V₁ V₀
  let F : Bool → T → T' := fun i ↦ cond i G₁ G₀
  let W : Bool → Bool → Set T := fun i j ↦ if i=j then univ else O
  have hV : ∀ i, IsOpen (V i) := by intro i;cases i;exact hV₀;exact hV₁
  have hsV : ∀ i a, a ∈ C i → ξ.sectionMap a ∈ V i := by
    intro i;cases i;exact hs₀;exact hs₁
  have hW : ∀ i j, IsOpen (W i j) := by intro i j;unfold W;split_ifs;exact isOpen_univ;exact hO
  have hsW : ∀ i j a, a ∈ C i → a ∈ C j → ξ.sectionMap a ∈ W i j := by
    intro i j a hi hj
    cases i <;> cases j
    · exact mem_univ _
    · exact hsO a hi hj
    · exact hsO a hj hi
    · exact mem_univ _
  have hF : ∀ i, ContinuousOn (F i) (ξ.projection ⁻¹' C i ∩ V i) := by
    intro i;cases i;exact hG₀;exact hG₁
  have hFs : ∀ i a, a ∈ C i → F i (ξ.sectionMap a) = η.sectionMap (fC a) := by
    intro i;cases i;exact hsec₀;exact hsec₁
  have hFp : ∀ i x, ξ.projection x ∈ C i → x ∈ V i →
      η.projection (F i x) = fC (ξ.projection x) := by
    intro i;cases i;exact hproj₀;exact hproj₁
  have hFi : ∀ i a, a ∈ C i → InjOn (F i) (V i ∩ ξ.projection ⁻¹' {a}) := by
    intro i;cases i;exact hinj₀;exact hinj₁
  have heq : ∀ i j x, ξ.projection x ∈ C i → ξ.projection x ∈ C j →
      x ∈ V i → x ∈ V j → x ∈ W i j → F i x = F j x := by
    intro i j x hi hj hvi hvj hwij
    cases i <;> cases j
    · rfl
    · exact (hval₀ x hi hvi).2.trans ((hcompat x hi hj hwij).trans (hval₁ x hj hvj).2.symm)
    · exact (hval₁ x hi hvi).2.trans ((hcompat x hj hi hwij).symm.trans (hval₀ x hj hvj).2.symm)
    · rfl
  obtain ⟨R,hR⟩ := BundleMapRepresentative.exists_pasting ξ η fC C hCc
    (locallyFinite_of_finite C) hcov V hV hsV W hW hsW F hF hFs hFp hFi heq
  obtain ⟨J,hJ,hsJ,hJV,_⟩ := MicrobundleHomotopy.exists_common_section_neighborhood
    ξ.projection ξ.sectionMap ξ.projection.continuous ξ.projection_section C hCc
    (locallyFinite_of_finite C) V hV hsV (fun _ _ ↦ univ)
    (fun _ _ ↦ isOpen_univ) (fun _ _ _ _ _ ↦ mem_univ _)
  let R' := R.restrict (R.source ∩ J) (R.open_source.inter hJ) inter_subset_left
    (fun a ↦ ⟨R.section_mem_source a,hsJ a⟩)
  refine ⟨fC,R',?_,?_⟩
  · intro x hx hx₀
    obtain ⟨hmem,hvalue⟩ := hval₀ x hx₀ (hJV false x hx.2 hx₀)
    exact ⟨hmem,(hR false x hx.1 hx₀).trans hvalue⟩
  · intro x hx hx₁
    obtain ⟨hmem,hvalue⟩ := hval₁ x hx₁ (hJV true x hx.2 hx₁)
    exact ⟨hmem,(hR true x hx.1 hx₁).trans hvalue⟩

private def restrictedParameterMap (ξ : Microbundle E M T)
    (q : C(A,M)) (q' : C(B,M)) (C : Set A) (j : C(C,B))
    (hj : ∀ a, q' (j a) = q a.val) :
    C(PullbackTotal (pullback ξ q) (⟨Subtype.val,continuous_subtype_val⟩ : C(C,A)),
      PullbackTotal ξ q') :=
  (rebasePoint ξ q' (q.comp ⟨Subtype.val,continuous_subtype_val⟩) j hj).comp
    ⟨pullbackCompositionHomeomorph ξ q ⟨Subtype.val,continuous_subtype_val⟩,
      (pullbackCompositionHomeomorph ξ q ⟨Subtype.val,continuous_subtype_val⟩).continuous⟩

private def restrictedParameterRepresentative (ξ : Microbundle E M T)
    (η : Microbundle E Q T') (q : C(A,M)) (q' : C(B,M))
    (C : Set A) (j : C(C,B)) (hj : ∀ a, q' (j a) = q a.val)
    (f : C(B,Q)) (R : BundleMapRepresentative (pullback ξ q') η f) :
    BundleMapRepresentative
      (pullback (pullback ξ q) (⟨Subtype.val,continuous_subtype_val⟩ : C(C,A))) η
      (f.comp j) := by
  let L := restrictedParameterMap ξ q q' C j hj
  refine
    { source := L ⁻¹' R.source
      open_source := R.open_source.preimage L.continuous
      section_mem_source := ?_
      toFun := R.toFun ∘ L
      continuousOn_toFun := R.continuousOn_toFun.comp L.continuous.continuousOn (fun _ hx ↦ hx)
      map_section := ?_
      projection_eq := ?_
      fibre_injective := ?_ }
  · intro a
    have he : L ((pullback (pullback ξ q)
        (⟨Subtype.val,continuous_subtype_val⟩ : C(C,A))).sectionMap a) =
        (pullback ξ q').sectionMap (j a) := by
      apply Subtype.ext
      exact Prod.ext rfl (congrArg ξ.sectionMap (hj a).symm)
    change L _ ∈ R.source
    rw [he]
    exact R.section_mem_source _
  · intro a
    have he : L ((pullback (pullback ξ q)
        (⟨Subtype.val,continuous_subtype_val⟩ : C(C,A))).sectionMap a) =
        (pullback ξ q').sectionMap (j a) := by
      apply Subtype.ext
      exact Prod.ext rfl (congrArg ξ.sectionMap (hj a).symm)
    change R.toFun (L _) = _
    rw [he,R.map_section]
    rfl
  · intro x hx
    exact R.projection_eq (L x) hx
  · intro a x hx y hy heq
    have hxy := R.fibre_injective (j a) ⟨hx.1,congrArg j hx.2⟩
      ⟨hy.1,congrArg j hy.2⟩ heq
    apply Subtype.ext
    refine Prod.ext (hx.2.trans hy.2.symm) ?_
    apply Subtype.ext
    exact Prod.ext
      (x.property.symm.trans ((congrArg Subtype.val (hx.2.trans hy.2.symm)).trans y.property))
      (congrArg (fun z : PullbackTotal ξ q' ↦ z.val.2) hxy)

private theorem overlapPoint_section {n : ℕ} (ξ : Microbundle E M T)
    (k : Fin (n+1)) (U : Set M) (p : horn k) (m : U) :
    overlapPoint ξ k U p (ξ.sectionMap m.val)
      (by rw [ξ.projection_section];exact m.property) =
      (pullback ξ (neighbourhoodProjection (horn k) U)).sectionMap (p,m) := by
  apply Subtype.ext
  exact Prod.ext (Prod.ext rfl (Subtype.ext (ξ.projection_section m.val))) rfl

/-- Actual representative-level extension from the given horn and open
spatial families. Compatibility is supplied only on an open germ of the real
overlap pullback. The closed union map, its common open section domain and the
whole parameter-space extension are all constructed, not assumed. -/
theorem exists_horn_representative_extension {n : ℕ} (k : Fin (n+2))
    [NormalSpace M] (ξ : Microbundle E M T) (η : Microbundle E Q T')
    (C U : Set M) (hC : IsClosed C) (hU : IsOpen U) (hCU : C ⊆ U)
    (fH : C(horn k × M,Q)) (fU : C(Simplex (n+1) × U,Q))
    (Ψ : BundleMapRepresentative
      (pullback ξ (ContinuousMap.snd : C(horn k × M,M))) η fH)
    (Φ : BundleMapRepresentative
      (pullback ξ (neighbourhoodProjection (Simplex (n+1)) U)) η fU)
    (O₀ : Set (PullbackTotal ξ (neighbourhoodProjection (horn k) U)))
    (hO₀ : IsOpen O₀)
    (hsO₀ : ∀ b, (pullback ξ (neighbourhoodProjection (horn k) U)).sectionMap b ∈ O₀)
    (hcompat : ∀ z ∈ O₀,
      overlapToHorn ξ k U z ∈ Ψ.source ∧ overlapToSpatial ξ k U z ∈ Φ.source ∧
      Ψ.toFun (overlapToHorn ξ k U z) = Φ.toFun (overlapToSpatial ξ k U z)) :
    ∃ V : Set M, IsOpen V ∧ C ⊆ V ∧ ∃ hVU : V ⊆ U,
      ∃ (f : C(Simplex (n+1) × M,Q))
        (R : BundleMapRepresentative
          (pullback ξ (ContinuousMap.snd : C(Simplex (n+1) × M,M))) η f),
        (∀ z ∈ R.source, ∀ hp : z.val.1.1 ∈ horn k,
          hornPoint ξ k ⟨z.val.1.1,hp⟩ z.val.2 ∈ Ψ.source ∧
          R.toFun z = Ψ.toFun (hornPoint ξ k ⟨z.val.1.1,hp⟩ z.val.2)) ∧
        ∀ z ∈ R.source, ∀ hx : ξ.projection z.val.2 ∈ V,
          spatialPoint ξ U z.val.1.1 z.val.2 (hVU hx) ∈ Φ.source ∧
          R.toFun z = Φ.toFun (spatialPoint ξ U z.val.1.1 z.val.2 (hVU hx)) := by
  classical
  obtain ⟨V,F,D,hV,hCV,hF,hVF,hFU,_,_,hphysical,hend,hhorn,hfixed⟩ :=
    exists_closed_horn_spatial_deformation k C U hC hU hCU
  let S : Set (Simplex (n+1) × M) := (horn k ×ˢ univ) ∪ (univ ×ˢ F)
  let q : C(S,M) := ⟨fun a ↦ a.val.2,continuous_snd.comp continuous_subtype_val⟩
  let Ξ := pullback ξ q
  let C₀ : Set S := {a | a.val.1 ∈ horn k}
  let C₁ : Set S := {a | a.val.2 ∈ F}
  have hC₀ : IsClosed C₀ := (isClosed_horn k).preimage (continuous_fst.comp continuous_subtype_val)
  have hC₁ : IsClosed C₁ := hF.preimage (continuous_snd.comp continuous_subtype_val)
  have hcov : C₀ ∪ C₁ = univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro a
    exact a.property.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.2)
  let j₀ : C(C₀,horn k × M) :=
    ⟨fun a ↦ (⟨a.val.val.1,a.property⟩,a.val.val.2),
      (((continuous_fst.comp continuous_subtype_val).comp continuous_subtype_val).subtype_mk _).prodMk
        ((continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val)⟩
  let j₁ : C(C₁,Simplex (n+1) × U) :=
    ⟨fun a ↦ (a.val.val.1,⟨a.val.val.2,hFU a.property⟩),
      ((continuous_fst.comp continuous_subtype_val).comp continuous_subtype_val).prodMk
        (((continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val).subtype_mk _)⟩
  let L₀ := restrictedParameterMap ξ q ContinuousMap.snd C₀ j₀ (fun _ ↦ rfl)
  let L₁ := restrictedParameterMap ξ q (neighbourhoodProjection (Simplex (n+1)) U) C₁ j₁
    (fun _ ↦ rfl)
  let R₀ := restrictedParameterRepresentative ξ η q ContinuousMap.snd C₀ j₀
    (fun _ ↦ rfl) fH Ψ
  let R₁ := restrictedParameterRepresentative ξ η q
    (neighbourhoodProjection (Simplex (n+1)) U) C₁ j₁ (fun _ ↦ rfl) fU Φ
  have hpoint₀ (z : PullbackTotal ξ q) (hp : z.val.1.val.1 ∈ horn k) :
      L₀ (restrictionPoint Ξ C₀ z hp) = hornPoint ξ k ⟨z.val.1.val.1,hp⟩ z.val.2 := by
    apply Subtype.ext
    exact Prod.ext (Prod.ext rfl z.property) rfl
  have hpoint₁ (z : PullbackTotal ξ q) (hx : z.val.1.val.2 ∈ F) :
      L₁ (restrictionPoint Ξ C₁ z hx) = spatialPoint ξ U z.val.1.val.1 z.val.2
        (z.property ▸ hFU hx) := by
    apply Subtype.ext
    exact Prod.ext (Prod.ext rfl (Subtype.ext z.property)) rfl
  obtain ⟨O,hO,hOO⟩ := exists_ambient_overlap_germ ξ k U O₀ hO₀
  let Ot : Set (PullbackTotal ξ q) := {z | (z.val.1.val.1,z.val.2) ∈ O}
  have hOt : IsOpen Ot := hO.preimage
    (((continuous_fst.comp continuous_subtype_val).comp
      (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val))
  have hsOt (a : S) (ha₀ : a ∈ C₀) (ha₁ : a ∈ C₁) : Ξ.sectionMap a ∈ Ot := by
    let p : horn k := ⟨a.val.1,ha₀⟩
    let m : U := ⟨a.val.2,hFU ha₁⟩
    change (p.val,ξ.sectionMap m.val) ∈ O
    apply (hOO p (ξ.sectionMap m.val)
      (by rw [ξ.projection_section];exact m.property)).mpr
    rw [overlapPoint_section ξ k U p m]
    exact hsO₀ (p,m)
  have hagree (z : PullbackTotal ξ q) (hp : Ξ.projection z ∈ C₀)
      (hx : Ξ.projection z ∈ C₁) (hz : z ∈ Ot) :
      R₀.toFun (restrictionPoint Ξ C₀ z hp) =
        R₁.toFun (restrictionPoint Ξ C₁ z hx) := by
    have hm : ξ.projection z.val.2 ∈ U := z.property ▸ hFU hx
    let p : horn k := ⟨z.val.1.val.1,hp⟩
    have hOmem := (hOO p z.val.2 hm).mp hz
    have he := (hcompat (overlapPoint ξ k U p z.val.2 hm) hOmem).2.2
    change Ψ.toFun (L₀ (restrictionPoint Ξ C₀ z hp)) =
      Φ.toFun (L₁ (restrictionPoint Ξ C₁ z hx))
    exact (congrArg Ψ.toFun (hpoint₀ z hp)).trans
      (he.trans (congrArg Φ.toFun (hpoint₁ z hx)).symm)
  obtain ⟨fS,GS,hGS₀,hGS₁⟩ := glue_closed_representatives Ξ η C₀ C₁ hC₀ hC₁ hcov
    (fH.comp j₀) (fU.comp j₁) R₀ R₁ Ot hOt hsOt hagree
  have hPsi (z : PullbackTotal ξ q) (hz : z ∈ GS.source) (hp : z.val.1.val.1 ∈ horn k) :
      hornPoint ξ k ⟨z.val.1.val.1,hp⟩ z.val.2 ∈ Ψ.source ∧
      GS.toFun z = Ψ.toFun (hornPoint ξ k ⟨z.val.1.val.1,hp⟩ z.val.2) := by
    obtain ⟨hm,hv⟩ := hGS₀ z hz hp
    change L₀ (restrictionPoint Ξ C₀ z hp) ∈ Ψ.source at hm
    change GS.toFun z = Ψ.toFun (L₀ (restrictionPoint Ξ C₀ z hp)) at hv
    rw [hpoint₀] at hm hv
    exact ⟨hm,hv⟩
  have hPhi (z : PullbackTotal ξ q) (hz : z ∈ GS.source) (hx : z.val.1.val.2 ∈ F) :
      spatialPoint ξ U z.val.1.val.1 z.val.2 (z.property ▸ hFU hx) ∈ Φ.source ∧
      GS.toFun z = Φ.toFun (spatialPoint ξ U z.val.1.val.1 z.val.2 (z.property ▸ hFU hx)) := by
    obtain ⟨hm,hv⟩ := hGS₁ z hz hx
    change L₁ (restrictionPoint Ξ C₁ z hx) ∈ Φ.source at hm
    change GS.toFun z = Φ.toFun (L₁ (restrictionPoint Ξ C₁ z hx)) at hv
    rw [hpoint₁] at hm hv
    exact ⟨hm,hv⟩
  let r : C(Simplex (n+1) × M,S) :=
    ⟨fun a ↦ ⟨D (1,a),hend a.1 a.2⟩,
      (D.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have hr (a : Simplex (n+1) × M) : q (r a) = a.2 := hphysical 1 a.1 a.2
  let R := rebaseRepresentative ξ η q ContinuousMap.snd r hr fS GS
  let L := rebasePoint ξ q ContinuousMap.snd r hr
  have hVU : V ⊆ U := subset_closure.trans (hVF.trans (interior_subset.trans hFU))
  refine ⟨V,hV,hCV,hVU,fS.comp r,R,?_,?_⟩
  · intro z hz hp
    have he : (r z.val.1).val = z.val.1 := hhorn 1 _ _ hp
    have hpn : (L z).val.1.val.1 ∈ horn k := by
      change (r z.val.1).val.1 ∈ horn k
      rw [he]
      exact hp
    obtain ⟨hm,hv⟩ := hPsi (L z) hz hpn
    have hpoint : hornPoint ξ k ⟨(L z).val.1.val.1,hpn⟩ (L z).val.2 =
        hornPoint ξ k ⟨z.val.1.1,hp⟩ z.val.2 := by
      apply Subtype.ext
      exact Prod.ext (Prod.ext (Subtype.ext (congrArg Prod.fst he)) rfl) rfl
    rw [hpoint] at hm hv
    exact ⟨hm,hv⟩
  · intro z hz hx
    have hxV : z.val.1.2 ∈ V := by
      have hb : z.val.1.2 = ξ.projection z.val.2 := z.property
      exact hb.symm ▸ hx
    have he : (r z.val.1).val = z.val.1 := hfixed 1 _ _ (subset_closure hxV)
    have hfn : (L z).val.1.val.2 ∈ F := by
      change (r z.val.1).val.2 ∈ F
      rw [he]
      exact interior_subset (hVF (subset_closure hxV))
    obtain ⟨hm,hv⟩ := hPhi (L z) hz hfn
    have hpoint : spatialPoint ξ U (L z).val.1.val.1 (L z).val.2
        ((L z).property ▸ hFU hfn) = spatialPoint ξ U z.val.1.1 z.val.2 (hVU hx) := by
      apply Subtype.ext
      apply Prod.ext
      · apply Prod.ext
        · exact congrArg (fun a : Simplex (n+1) × M ↦ a.1) he
        · exact Subtype.ext rfl
      · rfl
    rw [hpoint] at hm hv
    exact ⟨hm,hv⟩

end HornSpatial
end PunctureSmoothing.Microbundle

/-! Public reuse of the already proved closed-restriction primitives.
The original private proofs and constants remain unchanged. -/
namespace PunctureSmoothing.Microbundle.HornSpatial
open Set Topology
open scoped ContinuousMap
variable {E A Q T T' : Type*} [TopologicalSpace E] [Zero E]
  [TopologicalSpace A] [TopologicalSpace Q] [TopologicalSpace T] [TopologicalSpace T']

def closedRestrictionPoint (ξ : Microbundle E A T) (C : Set A)
    (x : T) (hx : ξ.projection x ∈ C) :
    PullbackTotal ξ (⟨Subtype.val,continuous_subtype_val⟩ : C(C,A)) :=
  restrictionPoint ξ C x hx

theorem closedRestrictionPoint_section (ξ : Microbundle E A T) (C : Set A)
    (a : A) (ha : a ∈ C) :
    closedRestrictionPoint ξ C (ξ.sectionMap a) (by rw [ξ.projection_section];exact ha) =
      (pullback ξ (⟨Subtype.val,continuous_subtype_val⟩ : C(C,A))).sectionMap ⟨a,ha⟩ :=
  restrictionPoint_section ξ C a ha

abbrev closedRestrictionTotalHomeomorph (ξ : Microbundle E A T) (C : Set A) :
    PullbackTotal ξ (⟨Subtype.val,continuous_subtype_val⟩ : C(C,A)) ≃ₜ
      (ξ.projection ⁻¹' C) := restrictedTotalHomeomorph ξ C

def retargetRepresentativeBase {ξ : Microbundle E A T} {η : Microbundle E Q T'}
    {f : C(A,Q)} (R : BundleMapRepresentative ξ η f) (f' : C(A,Q))
    (heq : ∀ a, f a = f' a) : BundleMapRepresentative ξ η f' :=
  retargetBase R f' heq

theorem exists_closed_restriction_values (ξ : Microbundle E A T)
    (η : Microbundle E Q T') (f : C(A,Q)) (C : Set A)
    (R : BundleMapRepresentative
      (pullback ξ (⟨Subtype.val,continuous_subtype_val⟩ : C(C,A))) η
      (f.comp ⟨Subtype.val,continuous_subtype_val⟩)) :
    ∃ (O : Set T) (G : T → T'), IsOpen O ∧
      (∀ a ∈ C, ξ.sectionMap a ∈ O) ∧
      ContinuousOn G (ξ.projection ⁻¹' C ∩ O) ∧
      (∀ a ∈ C, G (ξ.sectionMap a) = η.sectionMap (f a)) ∧
      (∀ x, ∀ hx : ξ.projection x ∈ C, x ∈ O →
        (⟨(⟨ξ.projection x,hx⟩,x),rfl⟩ : PullbackTotal ξ
          (⟨Subtype.val,continuous_subtype_val⟩ : C(C,A))) ∈ R.source ∧
        G x = R.toFun ⟨(⟨ξ.projection x,hx⟩,x),rfl⟩) ∧
      (∀ x, ξ.projection x ∈ C → x ∈ O → η.projection (G x) = f (ξ.projection x)) ∧
      ∀ a ∈ C, InjOn G (O ∩ ξ.projection ⁻¹' {a}) := exists_closed_piece_values ξ η f C R

end PunctureSmoothing.Microbundle.HornSpatial
