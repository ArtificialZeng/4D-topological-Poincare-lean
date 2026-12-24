import Submission.P4D.Port436
import Submission.P4D.PointInverseUniqueness

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open LashofFormalSpatialGerms LashofFormalPointLocalInverse
open LashofFormalPointInverseUniqueness

namespace LashofFormalCanonicalPointInverse

variable {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace A] [CompactSpace A] [T2Space A]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- One actual uniform origin source for the FINAL ambient differential of
any original-domain regular representative. No globally defined family is used. -/
theorem exists_uniform_differential_origin_source
    (g : LashofRegularGerms.Representative A E E ({0} : Set E)) :
    ∃ (W : TopologicalSpace.Opens E) (_h0 : (0:E) ∈ W) (_hWg : W ≤ g.domain),
      ∀ (a : A) (y : W),
        originFibrePoint g.domain (g.contains (mem_singleton 0)) a y.val ∈
          (ambientDifferential (E := E) g.domain g.family).source := by
  let h0 := g.contains (mem_singleton 0)
  let D := ambientDifferential (E := E) g.domain g.family
  let J : C(A × g.domain,FamilyTotal (E := E) A E g.domain) :=
    ⟨fun z => originFibrePoint g.domain h0 z.1 z.2.val,by unfold originFibrePoint; fun_prop⟩
  have hJS : IsOpen (J ⁻¹' D.source) := D.open_source.preimage J.continuous
  have hs : (univ : Set A) ×ˢ ({⟨0,h0⟩} : Set g.domain) ⊆ J ⁻¹' D.source := by
    rintro ⟨a,y⟩ ⟨_,hy⟩
    have hy' : y = ⟨0,h0⟩ := hy
    subst y
    exact D.section_mem_source (a,⟨0,h0⟩)
  obtain ⟨B,T,_hB,hT,hAB,h0T,hBT⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hJS hs
  let W : TopologicalSpace.Opens E :=
    ⟨Subtype.val '' T,g.domain.isOpen.isOpenMap_subtype_val _ hT⟩
  have h0W : (0:E) ∈ W := ⟨⟨0,h0⟩,h0T (mem_singleton _),rfl⟩
  have hWg : W ≤ g.domain := by rintro x ⟨y,_hy,rfl⟩; exact y.property
  refine ⟨W,h0W,hWg,?_⟩
  intro a y
  obtain ⟨x,hx,hxy⟩ := y.property
  have h := hBT (show (a,x) ∈ B ×ˢ T from ⟨hAB (mem_univ a),hx⟩)
  change originFibrePoint g.domain h0 a x.val ∈ D.source at h
  rwa [hxy] at h

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The original g is an actual point inverse for its own actual differential.
This proves its two source memberships on a produced common neighborhood. -/
theorem point_inverse_differential_representative
    (g : LashofRegularGerms.Representative A E E ({0} : Set E)) :
    PointInverse (regularDifferentialRepresentative (E := E) g) g := by
  obtain ⟨W,h0,hWg,hmem⟩ := exists_uniform_differential_origin_source g
  exact ⟨W,h0,hWg,hWg,fun a y => ⟨hmem a y,hmem a y,rfl⟩⟩

/-- Selection only of an actual previously proved local inverse. Its germ
is independent of the selection by point_inverse_unique. -/
def representativeInverse
    (F : FormalRepresentative (E := E) A E E ({0} : Set E)) :
    LashofRegularGerms.Germ A E E ({0} : Set E) :=
  LashofRegularGerms.germ (Classical.choose (exists_point_inverse F))

theorem representativeInverse_agrees
    {F1 F2 : FormalRepresentative (E := E) A E E ({0} : Set E)}
    (hF : UniformlyAgree F1 F2) : representativeInverse F1 = representativeInverse F2 :=
  point_inverse_unique hF (Classical.choose_spec (exists_point_inverse F1))
    (Classical.choose_spec (exists_point_inverse F2))

/-- A genuine function on the ORIGINAL formal germ quotient. -/
def pointInverse (F : FormalGerm (E := E) A E E ({0} : Set E)) :
    LashofRegularGerms.Germ A E E ({0} : Set E) :=
  Quotient.lift representativeInverse (fun _ _ h => representativeInverse_agrees h) F

@[simp] theorem pointInverse_germ
    (F : FormalRepresentative (E := E) A E E ({0} : Set E)) :
    pointInverse (germ F) = representativeInverse F := rfl

/-- ANY actual point inverse gives exactly the canonical original regular germ. -/
theorem pointInverse_eq_of_point_inverse
    (F : FormalRepresentative (E := E) A E E ({0} : Set E))
    (g : LashofRegularGerms.Representative A E E ({0} : Set E)) (hg : PointInverse F g) :
    pointInverse (germ F) = LashofRegularGerms.germ g :=
  point_inverse_unique (UniformlyAgree.refl F)
    (Classical.choose_spec (exists_point_inverse F)) hg

/-- Actual retraction of the given differential on the ORIGINAL regular
germ carrier, with arbitrary original representative domains. -/
theorem pointInverse_regularDifferential
    (g : LashofRegularGerms.Germ A E E ({0} : Set E)) :
    pointInverse (regularDifferential (E := E) g) = g := by
  induction g using Quotient.inductionOn with
  | h g =>
    exact pointInverse_eq_of_point_inverse (regularDifferentialRepresentative (E := E) g)
      g (point_inverse_differential_representative g)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Pullback preserves the actual zero-fibre inverse relation after producing
a fresh uniform neighborhood for the newly selected ambient differential. -/
theorem pointInverse_relation_reparam {B : Type*} [TopologicalSpace B]
    [CompactSpace B] [T2Space B]
    {F : FormalRepresentative (E := E) A E E ({0} : Set E)}
    {g : LashofRegularGerms.Representative A E E ({0} : Set E)}
    (hg : PointInverse F g) (q : C(B,A)) : PointInverse (F.reparam q) (g.reparam q) := by
  obtain ⟨W,h0,hWF,hWg,hv⟩ := hg
  obtain ⟨V,h0V,hVg,hmem⟩ := exists_uniform_differential_origin_source (g.reparam q)
  let O := W ⊓ V
  have hOW : O ≤ W := inf_le_left
  have hOV : O ≤ V := inf_le_right
  refine ⟨O,⟨h0,h0V⟩,hOW.trans hWF,hOW.trans hWg,?_⟩
  intro b y
  have h := hv (q b) ⟨y.val,hOW y.property⟩
  refine ⟨?_,hmem b ⟨y.val,hOV y.property⟩,?_⟩
  · exact h.1
  · rw [ambientDifferential_apply (E := E) (g.reparam q).domain (g.reparam q).family _
      (hWg (hOW y.property))]
    have he := h.2.2
    rw [ambientDifferential_apply (E := E) g.domain g.family _ (hWg (hOW y.property))] at he
    exact he

/-- Naturality for arbitrary continuous maps of compact Hausdorff parameters,
including every simplex face and degeneracy. No choice-naturality is assumed. -/
theorem pointInverse_reparam {B : Type*} [TopologicalSpace B] [CompactSpace B] [T2Space B]
    (F : FormalGerm (E := E) A E E ({0} : Set E)) (q : C(B,A)) :
    pointInverse (reparam F q) = LashofRegularGerms.reparam (pointInverse F) q := by
  induction F using Quotient.inductionOn with
  | h F =>
    let g := Classical.choose (exists_point_inverse F)
    have hg : PointInverse F g := Classical.choose_spec (exists_point_inverse F)
    exact pointInverse_eq_of_point_inverse (F.reparam q) (g.reparam q)
      (pointInverse_relation_reparam hg q)

#print axioms pointInverse
#print axioms pointInverse_regularDifferential
#print axioms pointInverse_reparam

end LashofFormalCanonicalPointInverse
