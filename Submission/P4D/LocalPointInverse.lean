import Submission.P4D.Port436
import Submission.P4D.RegularDifferential
import Submission.P4D.ActualPointGermInverse

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! An actual local inverse on the original uniform ZERO fibre. The input
has only its original open domain; no global base map over E is assumed. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle
open LashofHandleContract (RegularFamily)
open LashofFormalSpatialGerms

namespace LashofFormalPointLocalInverse

variable {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace A]

/-- A point of the ORIGINAL ambient τE over the fixed original zero. -/
def originFibrePoint (U : TopologicalSpace.Opens E) (h0 : (0:E) ∈ U)
    (a : A) (y : E) : FamilyTotal (E := E) A E U :=
  ⟨((a,⟨0,h0⟩),(0,y)),rfl⟩

/-- The intrinsic U×U physical point is inserted into the ORIGINAL E×E.
There is no inverse or identification outside this actual open-domain pair. -/
def internalTotal (U : TopologicalSpace.Opens E) :
    C(LashofActualDifferential.FamilyTangent E A U,FamilyTotal (E := E) A E U) :=
  ⟨fun z => ⟨(z.val.1,(z.val.2.1.val,z.val.2.2.val)),
      congrArg Subtype.val z.property⟩,by fun_prop⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem internalTotal_injective (U : TopologicalSpace.Opens E) :
    Function.Injective (internalTotal (A := A) U) := by
  intro z w he
  have hb := congrArg (fun z : FamilyTotal (E := E) A E U => z.val.1) he
  have hp := congrArg (fun z : FamilyTotal (E := E) A E U => z.val.2) he
  apply Subtype.ext
  exact Prod.ext hb (Prod.ext (Subtype.ext (congrArg Prod.fst hp))
    (Subtype.ext (congrArg Prod.snd hp)))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem internalTotal_section (U : TopologicalSpace.Opens E) (b : A × U) :
    internalTotal U ((pullback (tangentMicrobundle (E := E) (M := U))
      (ContinuousMap.snd : C(A × U,U))).sectionMap b) =
    (FamilyBundle (E := E) A E U).sectionMap b := by apply Subtype.ext; rfl

/-- The exact inverse-image source adapts the supplied ambient map to τU.
This is an actual constructed representative, not a realization premise. -/
def intrinsicRepresentative (U : TopologicalSpace.Opens E) (f : C(A × U,E))
    (F : BundleMapRepresentative (FamilyBundle (E := E) A E U)
      (tangentMicrobundle (E := E) (M := E)) f) :
    BundleMapRepresentative
      (pullback (tangentMicrobundle (E := E) (M := U)) ContinuousMap.snd)
      (tangentMicrobundle (E := E) (M := E)) f where
  source := internalTotal U ⁻¹' F.source
  open_source := F.open_source.preimage (internalTotal U).continuous
  section_mem_source b := by change internalTotal U _ ∈ F.source; rw [internalTotal_section]; exact F.section_mem_source b
  toFun := F.toFun ∘ internalTotal U
  continuousOn_toFun := F.continuousOn_toFun.comp (internalTotal U).continuous.continuousOn (fun _ hz => hz)
  map_section b := by change F.toFun (internalTotal U _) = _; rw [internalTotal_section,F.map_section]
  projection_eq z hz := F.projection_eq (internalTotal U z) hz
  fibre_injective b := by
    intro z hz w hw he
    apply internalTotal_injective U
    exact F.fibre_injective b ⟨hz.1,hz.2⟩ ⟨hw.1,hw.2⟩ he

/-- The original open subdomain of an open subtype, restored to E with its
original topology. -/
def openImage {U : TopologicalSpace.Opens E} (V : TopologicalSpace.Opens U) :
    TopologicalSpace.Opens E :=
  ⟨Subtype.val '' (V : Set U),U.isOpen.isOpenMap_subtype_val _ V.isOpen⟩

def openImageHomeomorph {U : TopologicalSpace.Opens E} (V : TopologicalSpace.Opens U) :
    openImage V ≃ₜ V := by
  have hU (x : openImage V) : x.val ∈ U := by
    obtain ⟨y,_hy,he⟩ := x.property
    exact he ▸ y.property
  have hV (x : openImage V) : (⟨x.val,hU x⟩ : U) ∈ V := by
    obtain ⟨y,hy,he⟩ := x.property
    have he' : y = (⟨x.val,hU x⟩ : U) := Subtype.ext he
    exact he' ▸ hy
  exact
    { toFun := fun x => ⟨⟨x.val,hU x⟩,hV x⟩
      invFun := fun x => ⟨x.val.val,⟨x.val,x.property,rfl⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

variable [CompactSpace A] [T2Space A]

/-- From an ARBITRARY original formal representative, produce an actual
regular representative and one common zero-fibre agreement neighbourhood.
This is not equality of the moving-base formal germs. -/
theorem exists_regular_point_inverse
    (F : FormalRepresentative (E := E) A E E ({0} : Set E)) :
    ∃ (g : LashofRegularGerms.Representative A E E ({0} : Set E))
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
  let FI := intrinsicRepresentative F.domain F.base F.map
  obtain ⟨U,hp,G,htotal,hslice,hcenter,V,hpV,hVU,hvalue⟩ :=
    LashofActualPointGerm.exists_fixed_point_derivative_inverse p F.base FI
  let O := openImage U
  let e := openImageHomeomorph U
  have h0O : (0:E) ∈ O := ⟨p,hp,rfl⟩
  let G' : RegularFamily A O E :=
    { eval := G.eval.comp ⟨fun z => (z.1,e z.2),by fun_prop⟩
      regular := G.regular.comp ((Homeomorph.refl A).prodCongr e).isLocalHomeomorph }
  let g : LashofRegularGerms.Representative A E E ({0} : Set E) :=
    ⟨O,(by intro x hx; rw [mem_singleton_iff] at hx; exact hx ▸ h0O),G'⟩
  have he0 : e (⟨0,h0O⟩ : O) = (⟨p,hp⟩ : U) := by apply Subtype.ext; apply Subtype.ext; rfl
  have hc (a : A) : G'.eval (a,⟨0,h0O⟩) = F.base (a,p) := by
    change G.eval (a,e ⟨0,h0O⟩) = _
    rw [he0]
    exact hcenter a
  let W0 := openImage V
  have h0W0 : (0:E) ∈ W0 := ⟨p,hpV,rfl⟩
  have hW0O : W0 ≤ O := by
    rintro x ⟨y,hy,rfl⟩
    exact ⟨y,hVU hy,rfl⟩
  have hW0F : W0 ≤ F.domain := by
    rintro x ⟨y,_hy,rfl⟩
    exact y.property
  have hval (a : A) (y : W0) :
      originFibrePoint F.domain (F.contains (mem_singleton 0)) a y.val ∈ F.map.source ∧
      F.map.toFun (originFibrePoint F.domain (F.contains (mem_singleton 0)) a y.val) =
        (F.base (a,p),G'.eval (a,⟨y.val,hW0O y.property⟩)) := by
    obtain ⟨x,hx,hxy⟩ := y.property
    have hv := hvalue a ⟨x,hx⟩
    have hpoint : internalTotal F.domain (tangentFibrePoint (E := E) p a x) =
        originFibrePoint F.domain (F.contains (mem_singleton 0)) a y.val := by
      apply Subtype.ext
      exact Prod.ext rfl (Prod.ext rfl hxy)
    have hyG : e (⟨y.val,hW0O y.property⟩ : O) = (⟨x,hVU hx⟩ : U) := by
      apply Subtype.ext
      exact Subtype.ext hxy.symm
    have hv0 : internalTotal F.domain (tangentFibrePoint (E := E) p a x) ∈ F.map.source := hv.1
    rw [hpoint] at hv0
    refine ⟨hv0,?_⟩
    have heq := hv.2.2
    rw [LashofActualDifferential.differential_apply] at heq
    change (G.eval (a,⟨p,hp⟩),G.eval (a,⟨x,hVU hx⟩)) = _ at heq
    rw [hcenter a] at heq
    change (F.base (a,p),G.eval (a,⟨x,hVU hx⟩)) =
      F.map.toFun (internalTotal F.domain (tangentFibrePoint (E := E) p a x)) at heq
    rw [hpoint] at heq
    change _ = (F.base (a,p),G.eval (a,e ⟨y.val,hW0O y.property⟩))
    rw [hyG]
    exact heq.symm
  let D := ambientDifferential (E := E) O G'
  let J : C(A × O,FamilyTotal (E := E) A E O) :=
    ⟨fun z => originFibrePoint O h0O z.1 z.2.val,by unfold originFibrePoint; fun_prop⟩
  have hJS : IsOpen (J ⁻¹' D.source) := D.open_source.preimage J.continuous
  have hsection : (univ : Set A) ×ˢ ({⟨0,h0O⟩} : Set O) ⊆ J ⁻¹' D.source := by
    rintro ⟨a,y⟩ ⟨_,hy⟩
    have hy' : y = ⟨0,h0O⟩ := hy
    subst y
    exact D.section_mem_source (a,⟨0,h0O⟩)
  obtain ⟨B,T,_hB,hT,hAB,h0T,hBT⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hJS hsection
  let W1 : TopologicalSpace.Opens E := ⟨Subtype.val '' T,O.isOpen.isOpenMap_subtype_val _ hT⟩
  have h0W1 : (0:E) ∈ W1 := ⟨⟨0,h0O⟩,h0T (mem_singleton _),rfl⟩
  have hW1O : W1 ≤ O := by rintro x ⟨y,_hy,rfl⟩; exact y.property
  have hmem (a : A) (y : W1) : originFibrePoint O h0O a y.val ∈ D.source := by
    obtain ⟨x,hx,hxy⟩ := y.property
    have h := hBT (show (a,x) ∈ B ×ˢ T from ⟨hAB (mem_univ a),hx⟩)
    change originFibrePoint O h0O a x.val ∈ D.source at h
    rwa [hxy] at h
  let W := W0 ⊓ W1
  have h0W : (0:E) ∈ W := ⟨h0W0,h0W1⟩
  refine ⟨g,W,h0W,(inf_le_left.trans hW0F),(inf_le_left.trans hW0O),hc,?_⟩
  intro a y
  have hv := hval a ⟨y.val,y.property.1⟩
  refine ⟨hv.1,hmem a ⟨y.val,y.property.2⟩,?_⟩
  change D.toFun (originFibrePoint O h0O a y.val) = _
  rw [ambientDifferential_apply (E := E) O G' _ (hW0O y.property.1)]
  change (G'.eval (a,⟨0,h0O⟩),G'.eval (a,⟨y.val,hW0O y.property.1⟩)) = _
  rw [hc a]
  exact hv.2.symm

#print axioms exists_regular_point_inverse

end LashofFormalPointLocalInverse
