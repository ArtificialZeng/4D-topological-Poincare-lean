import ManifoldLocalPointInverse

/-! The actual quotient point inverse for a general same-model target manifold.
The former Euclidean-target uniqueness and descent proofs are extended using
actual Q×Q values; no common target chart or local realization is assumed. -/

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle
open LashofFormalSpatialGerms LashofFormalPointLocalInverse

namespace LashofFormalManifoldPointInverse

variable {E A Q : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace A]
  [TopologicalSpace Q] [ChartedSpace E Q]

/-- Only the actual uniform zero-fibre source and value conditions. It
contains no equality-of-germs or moving-base agreement assertion. -/
def PointInverse (F : FormalRepresentative (E := E) A E Q ({0} : Set E))
    (g : LashofRegularGerms.Representative A E Q ({0} : Set E))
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

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E Q] in
/-- Literal paired evaluation agreement on ONE original spatial open set
already implies equality in the original regular spatial germ quotient. -/
theorem regular_germ_eq_of_paired_values
    (g1 g2 : LashofRegularGerms.Representative A E Q ({0} : Set E))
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
    {F1 F2 : FormalRepresentative (E := E) A E Q ({0} : Set E)}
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
    {F1 F2 : FormalRepresentative (E := E) A E Q ({0} : Set E)}
    (hF : UniformlyAgree F1 F2)
    {g1 g2 : LashofRegularGerms.Representative A E Q ({0} : Set E)}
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
theorem exists_point_inverse (F : FormalRepresentative (E := E) A E Q ({0} : Set E)) :
    ∃ g : LashofRegularGerms.Representative A E Q ({0} : Set E), PointInverse F g := by
  obtain ⟨g,W,h0,hWF,hWg,_hc,hv⟩ := LashofFormalPointManifoldLocalInverse.exists_regular_point_inverse F
  exact ⟨g,W,h0,hWF,hWg,hv⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- One actual uniform origin source for the FINAL ambient differential of
any original-domain regular representative. No globally defined family is used. -/
theorem exists_uniform_differential_origin_source
    (g : LashofRegularGerms.Representative A E Q ({0} : Set E)) :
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
    (g : LashofRegularGerms.Representative A E Q ({0} : Set E)) :
    PointInverse (regularDifferentialRepresentative (E := E) g) g := by
  obtain ⟨W,h0,hWg,hmem⟩ := exists_uniform_differential_origin_source g
  exact ⟨W,h0,hWg,hWg,fun a y => ⟨hmem a y,hmem a y,rfl⟩⟩

/-- Selection only of an actual previously proved local inverse. Its germ
is independent of the selection by point_inverse_unique. -/
def representativeInverse
    (F : FormalRepresentative (E := E) A E Q ({0} : Set E)) :
    LashofRegularGerms.Germ A E Q ({0} : Set E) :=
  LashofRegularGerms.germ (Classical.choose (exists_point_inverse F))

theorem representativeInverse_agrees
    {F1 F2 : FormalRepresentative (E := E) A E Q ({0} : Set E)}
    (hF : UniformlyAgree F1 F2) : representativeInverse F1 = representativeInverse F2 :=
  point_inverse_unique hF (Classical.choose_spec (exists_point_inverse F1))
    (Classical.choose_spec (exists_point_inverse F2))

/-- A genuine function on the ORIGINAL formal germ quotient. -/
def pointInverse (F : FormalGerm (E := E) A E Q ({0} : Set E)) :
    LashofRegularGerms.Germ A E Q ({0} : Set E) :=
  Quotient.lift representativeInverse (fun _ _ h => representativeInverse_agrees h) F

@[simp] theorem pointInverse_germ
    (F : FormalRepresentative (E := E) A E Q ({0} : Set E)) :
    pointInverse (germ F) = representativeInverse F := rfl

/-- ANY actual point inverse gives exactly the canonical original regular germ. -/
theorem pointInverse_eq_of_point_inverse
    (F : FormalRepresentative (E := E) A E Q ({0} : Set E))
    (g : LashofRegularGerms.Representative A E Q ({0} : Set E)) (hg : PointInverse F g) :
    pointInverse (germ F) = LashofRegularGerms.germ g :=
  point_inverse_unique (UniformlyAgree.refl F)
    (Classical.choose_spec (exists_point_inverse F)) hg

/-- Actual retraction of the given differential on the ORIGINAL regular
germ carrier, with arbitrary original representative domains. -/
theorem pointInverse_regularDifferential
    (g : LashofRegularGerms.Germ A E Q ({0} : Set E)) :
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
    {F : FormalRepresentative (E := E) A E Q ({0} : Set E)}
    {g : LashofRegularGerms.Representative A E Q ({0} : Set E)}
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
    (F : FormalGerm (E := E) A E Q ({0} : Set E)) (q : C(B,A)) :
    pointInverse (reparam F q) = LashofRegularGerms.reparam (pointInverse F) q := by
  induction F using Quotient.inductionOn with
  | h F =>
    let g := Classical.choose (exists_point_inverse F)
    have hg : PointInverse F g := Classical.choose_spec (exists_point_inverse F)
    exact pointInverse_eq_of_point_inverse (F.reparam q) (g.reparam q)
      (pointInverse_relation_reparam hg q)

#print axioms exists_uniform_origin_agreement
#print axioms point_inverse_unique
#print axioms exists_point_inverse
#print axioms pointInverse
#print axioms pointInverse_regularDifferential
#print axioms pointInverse_reparam

end LashofFormalManifoldPointInverse
