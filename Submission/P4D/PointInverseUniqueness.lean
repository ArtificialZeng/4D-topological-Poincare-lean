import Submission.P4D.Port436
import Submission.P4D.LocalPointInverse

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle
open LashofFormalSpatialGerms LashofFormalPointLocalInverse

namespace LashofFormalPointInverseUniqueness

variable {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace A]

/-- Only the actual uniform zero-fibre source and value conditions. It
contains no equality-of-germs or moving-base agreement assertion. -/
def PointInverse (F : FormalRepresentative (E := E) A E E ({0} : Set E))
    (g : LashofRegularGerms.Representative A E E ({0} : Set E))
    [CompactSpace A] [T2Space A] : Prop :=
  ∃ (W : TopologicalSpace.Opens E) (_h0 : (0:E) ∈ W)
    (_hWF : W ≤ F.domain) (_hWg : W ≤ g.domain),
    ∀ (a : A) (y : W),
      originFibrePoint F.domain (F.contains (mem_singleton 0)) a y.val ∈ F.map.source ∧
      originFibrePoint g.domain (g.contains (mem_singleton 0)) a y.val ∈
        (ambientDifferential g.domain g.family).source ∧
      (ambientDifferential g.domain g.family).toFun
        (originFibrePoint g.domain (g.contains (mem_singleton 0)) a y.val) =
        F.map.toFun (originFibrePoint F.domain (F.contains (mem_singleton 0)) a y.val)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Literal paired evaluation agreement on ONE original spatial open set
already implies equality in the original regular spatial germ quotient. -/
theorem regular_germ_eq_of_paired_values
    (g1 g2 : LashofRegularGerms.Representative A E E ({0} : Set E))
    (W : TopologicalSpace.Opens E) (h0 : (0:E) ∈ W)
    (hW1 : W ≤ g1.domain) (hW2 : W ≤ g2.domain)
    (heq : ∀ (a : A) (y : W),
      (g1.family.eval (a,⟨0,g1.contains (mem_singleton 0)⟩),
        g1.family.eval (a,⟨y.val,hW1 y.property⟩)) =
      (g2.family.eval (a,⟨0,g2.contains (mem_singleton 0)⟩),
        g2.family.eval (a,⟨y.val,hW2 y.property⟩))) :
    LashofRegularGerms.germ g1 = LashofRegularGerms.germ g2 := by
  apply (LashofRegularGerms.germ_eq_iff _ _).mpr
  refine ⟨W,(by intro x hx; rw [mem_singleton_iff] at hx; exact hx ▸ h0),hW1,hW2,?_⟩
  intro a y
  exact congrArg Prod.snd (heq a y)

variable [CompactSpace A] [T2Space A]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [T2Space A] in
/-- The actual WHOLE-section agreement source gives a common zero-fibre
neighbourhood, uniformly for every original parameter. -/
theorem exists_uniform_origin_agreement
    {F1 F2 : FormalRepresentative (E := E) A E E ({0} : Set E)}
    (hF : UniformlyAgree F1 F2) :
    ∃ (V : TopologicalSpace.Opens E) (_h0 : (0:E) ∈ V)
      (_hV1 : V ≤ F1.domain) (_hV2 : V ≤ F2.domain),
      ∀ (a : A) (y : V),
        originFibrePoint F1.domain (F1.contains (mem_singleton 0)) a y.val ∈ F1.map.source ∧
        originFibrePoint F2.domain (F2.contains (mem_singleton 0)) a y.val ∈ F2.map.source ∧
        F1.map.toFun (originFibrePoint F1.domain (F1.contains (mem_singleton 0)) a y.val) =
        F2.map.toFun (originFibrePoint F2.domain (F2.contains (mem_singleton 0)) a y.val) := by
  obtain ⟨W,hXW,hW1,hW2,S,hS,hs,he⟩ := hF
  have h0W : (0:E) ∈ W := hXW (mem_singleton 0)
  let J : C(A × W,FamilyTotal (E := E) A E W) :=
    ⟨fun z => originFibrePoint W h0W z.1 z.2.val,by unfold originFibrePoint; fun_prop⟩
  have hJS : IsOpen (J ⁻¹' S) := hS.preimage J.continuous
  have hsection : (univ : Set A) ×ˢ ({⟨0,h0W⟩} : Set W) ⊆ J ⁻¹' S := by
    rintro ⟨a,y⟩ ⟨_,hy⟩
    have hy' : y = ⟨0,h0W⟩ := hy
    subst y
    exact hs (a,⟨0,h0W⟩)
  obtain ⟨B,T,_hB,hT,hAB,h0T,hBT⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hJS hsection
  let V : TopologicalSpace.Opens E := ⟨Subtype.val '' T,W.isOpen.isOpenMap_subtype_val _ hT⟩
  have h0V : (0:E) ∈ V := ⟨⟨0,h0W⟩,h0T (mem_singleton _),rfl⟩
  have hVW : V ≤ W := by rintro x ⟨y,_hy,rfl⟩; exact y.property
  refine ⟨V,h0V,hVW.trans hW1,hVW.trans hW2,?_⟩
  intro a y
  obtain ⟨z,hz,hzy⟩ := y.property
  have hmem : J (a,z) ∈ S := hBT ⟨hAB (mem_univ a),hz⟩
  have h := he (J (a,z)) hmem
  change originFibrePoint F1.domain (F1.contains (mem_singleton 0)) a z.val ∈ F1.map.source ∧
    originFibrePoint F2.domain (F2.contains (mem_singleton 0)) a z.val ∈ F2.map.source ∧
    F1.map.toFun (originFibrePoint F1.domain (F1.contains (mem_singleton 0)) a z.val) =
    F2.map.toFun (originFibrePoint F2.domain (F2.contains (mem_singleton 0)) a z.val) at h
  simpa only [hzy] using h

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Independence of BOTH choices: formal representative and actual local
regular realization. Only actual source/value conditions are assumed. -/
theorem point_inverse_unique
    {F1 F2 : FormalRepresentative (E := E) A E E ({0} : Set E)}
    (hF : UniformlyAgree F1 F2)
    {g1 g2 : LashofRegularGerms.Representative A E E ({0} : Set E)}
    (h1 : PointInverse F1 g1) (h2 : PointInverse F2 g2) :
    LashofRegularGerms.germ g1 = LashofRegularGerms.germ g2 := by
  obtain ⟨V,h0V,_hVF1,_hVF2,hVF⟩ := exists_uniform_origin_agreement hF
  obtain ⟨W1,h01,_hW1F,hW1g,hvalue1⟩ := h1
  obtain ⟨W2,h02,_hW2F,hW2g,hvalue2⟩ := h2
  let W := V ⊓ W1 ⊓ W2
  have hWV : W ≤ V := inf_le_left.trans inf_le_left
  have hWW1 : W ≤ W1 := inf_le_left.trans inf_le_right
  have hWW2 : W ≤ W2 := inf_le_right
  apply regular_germ_eq_of_paired_values g1 g2 W ⟨⟨h0V,h01⟩,h02⟩
    (hWW1.trans hW1g) (hWW2.trans hW2g)
  intro a y
  have hv1 := (hvalue1 a ⟨y.val,hWW1 y.property⟩).2.2
  have hv2 := (hvalue2 a ⟨y.val,hWW2 y.property⟩).2.2
  have hvF := (hVF a ⟨y.val,hWV y.property⟩).2.2
  rw [ambientDifferential_apply (E := E) g1.domain g1.family _ (hW1g (hWW1 y.property))] at hv1
  rw [ambientDifferential_apply (E := E) g2.domain g2.family _ (hW2g (hWW2 y.property))] at hv2
  exact hv1.trans (hvF.trans hv2.symm)

/-- The previous actual local producer supplies this precise noncircular
relation; no extra uniqueness or equality hypothesis is required. -/
theorem exists_point_inverse (F : FormalRepresentative (E := E) A E E ({0} : Set E)) :
    ∃ g : LashofRegularGerms.Representative A E E ({0} : Set E), PointInverse F g := by
  obtain ⟨g,W,h0,hWF,hWg,_hc,hv⟩ := exists_regular_point_inverse F
  exact ⟨g,W,h0,hWF,hWg,hv⟩

#print axioms exists_uniform_origin_agreement
#print axioms point_inverse_unique
#print axioms exists_point_inverse

end LashofFormalPointInverseUniqueness
