import LocalPointInverse
import ParametricManifoldEmbedding

/-! A true local inverse for a formal representative with arbitrary
same-model manifold target. Both source conditions refer to the original
ambient tangent microbundles, not tangent bundles of substituted domains. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle
open LashofHandleContract (RegularFamily)
open LashofFormalSpatialGerms LashofFormalPointLocalInverse

namespace LashofFormalPointManifoldLocalInverse

variable {E A Q : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace A] [CompactSpace A] [T2Space A]
  [TopologicalSpace Q] [ChartedSpace E Q]

/-- Produce a true local regular family from the original formal data.
The output has one uniform zero-fibre neighborhood with BOTH genuine source
memberships and exact original physical-pair equality. There is no supplied
target chart, global base extension, or regularity assumption. -/
theorem exists_regular_point_inverse
    (F : FormalRepresentative (E := E) A E Q ({0} : Set E)) :
    ∃ (g : LashofRegularGerms.Representative A E Q ({0} : Set E))
      (W : TopologicalSpace.Opens E) (_h0W : (0:E) ∈ W)
      (_hWF : W ≤ F.domain) (_hWg : W ≤ g.domain),
      (∀ a, g.family.eval (a,⟨0,g.contains (mem_singleton 0)⟩) =
        F.base (a,⟨0,F.contains (mem_singleton 0)⟩)) ∧
      ∀ (a : A) (y : W),
        originFibrePoint F.domain (F.contains (mem_singleton 0)) a y.val ∈ F.map.source ∧
        originFibrePoint g.domain (g.contains (mem_singleton 0)) a y.val ∈
          (ambientDifferential g.domain g.family).source ∧
        (ambientDifferential g.domain g.family).toFun
          (originFibrePoint g.domain (g.contains (mem_singleton 0)) a y.val) =
          F.map.toFun (originFibrePoint F.domain (F.contains (mem_singleton 0)) a y.val) := by
  classical
  let p : F.domain := ⟨0,F.contains (mem_singleton 0)⟩
  let J : C(A × F.domain,FamilyTotal (E := E) A E F.domain) :=
    ⟨fun z => originFibrePoint F.domain p.property z.1 z.2.val,
      by unfold originFibrePoint; fun_prop⟩
  have hJS : IsOpen (J ⁻¹' F.map.source) := F.map.open_source.preimage J.continuous
  have hsection : (univ : Set A) ×ˢ ({p} : Set F.domain) ⊆ J ⁻¹' F.map.source := by
    rintro ⟨a,y⟩ ⟨_,hy⟩
    have hy' : y = p := hy
    subst y
    exact F.map.section_mem_source (a,p)
  obtain ⟨B,T,_hB,hT,hAB,h0T,hBT⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hJS hsection
  let O : TopologicalSpace.Opens E := ⟨Subtype.val '' T,
    F.domain.isOpen.isOpenMap_subtype_val _ hT⟩
  have h0O : (0:E) ∈ O := ⟨p,h0T (mem_singleton _),rfl⟩
  have hOF : O ≤ F.domain := by rintro x ⟨y,_hy,rfl⟩; exact y.property
  have hmemF (a : A) (y : O) :
      originFibrePoint F.domain p.property a y.val ∈ F.map.source := by
    obtain ⟨x,hx,hxy⟩ := y.property
    have h := hBT (show (a,x) ∈ B ×ˢ T from ⟨hAB (mem_univ a),hx⟩)
    change originFibrePoint F.domain p.property a x.val ∈ F.map.source at h
    rwa [hxy] at h
  let K : C(A × O,FamilyTotal (E := E) A E F.domain) :=
    ⟨fun z => originFibrePoint F.domain p.property z.1 z.2.val,
      by unfold originFibrePoint; fun_prop⟩
  have hK (z : A × O) : K z ∈ F.map.source := hmemF z.1 z.2
  let v : C(A × O,Q) :=
    ⟨fun z => (F.map.toFun (K z)).2,
      continuous_snd.comp (F.map.continuousOn_toFun.comp_continuous K.continuous hK)⟩
  have hv (a : A) : Function.Injective (fun y : O => v (a,y)) := by
    intro y z he
    have hpair : F.map.toFun (K (a,y)) = F.map.toFun (K (a,z)) :=
      Prod.ext ((F.map.projection_eq _ (hK (a,y))).trans
        (F.map.projection_eq _ (hK (a,z))).symm) he
    have hpoint := F.map.fibre_injective (a,p)
      ⟨hK (a,y),rfl⟩ ⟨hK (a,z),rfl⟩ hpair
    apply Subtype.ext
    exact congrArg (fun z : FamilyTotal (E := E) A E F.domain => z.val.2.2) hpoint
  let G : RegularFamily A O Q := ParametricManifoldEmbedding.regularFamily (E := E) v hv
  let g : LashofRegularGerms.Representative A E Q ({0} : Set E) :=
    ⟨O,(by rintro x rfl; exact h0O),G⟩
  have hc (a : A) : G.eval (a,⟨0,h0O⟩) = F.base (a,p) :=
    congrArg Prod.snd (F.map.map_section (a,p))
  have hvalue (a : A) (y : O) :
      F.map.toFun (originFibrePoint F.domain p.property a y.val) =
        (F.base (a,p),G.eval (a,y)) := by
    exact Prod.ext (F.map.projection_eq _ (hmemF a y)) rfl
  let D := ambientDifferential (E := E) O G
  let L : C(A × O,FamilyTotal (E := E) A E O) :=
    ⟨fun z => originFibrePoint O h0O z.1 z.2.val,by unfold originFibrePoint; fun_prop⟩
  have hLS : IsOpen (L ⁻¹' D.source) := D.open_source.preimage L.continuous
  have hsectionD : (univ : Set A) ×ˢ ({⟨0,h0O⟩} : Set O) ⊆ L ⁻¹' D.source := by
    rintro ⟨a,y⟩ ⟨_,hy⟩
    have hy' : y = ⟨0,h0O⟩ := hy
    subst y
    exact D.section_mem_source (a,⟨0,h0O⟩)
  obtain ⟨B',T',_hB',hT',hAB',h0T',hBT'⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hLS hsectionD
  let W : TopologicalSpace.Opens E := ⟨Subtype.val '' T',
    O.isOpen.isOpenMap_subtype_val _ hT'⟩
  have h0W : (0:E) ∈ W := ⟨⟨0,h0O⟩,h0T' (mem_singleton _),rfl⟩
  have hWO : W ≤ O := by rintro x ⟨y,_hy,rfl⟩; exact y.property
  have hmemD (a : A) (y : W) : originFibrePoint O h0O a y.val ∈ D.source := by
    obtain ⟨x,hx,hxy⟩ := y.property
    have h := hBT' (show (a,x) ∈ B' ×ˢ T' from ⟨hAB' (mem_univ a),hx⟩)
    change originFibrePoint O h0O a x.val ∈ D.source at h
    rwa [hxy] at h
  refine ⟨g,W,h0W,hWO.trans hOF,hWO,hc,?_⟩
  intro a y
  refine ⟨hmemF a ⟨y.val,hWO y.property⟩,hmemD a y,?_⟩
  change D.toFun (originFibrePoint O h0O a y.val) = _
  rw [ambientDifferential_apply (E := E) O G _ (hWO y.property)]
  change (G.eval (a,⟨0,h0O⟩),G.eval (a,⟨y.val,hWO y.property⟩)) = _
  rw [hc a]
  exact (hvalue a ⟨y.val,hWO y.property⟩).symm

#print axioms exists_regular_point_inverse

end LashofFormalPointManifoldLocalInverse
