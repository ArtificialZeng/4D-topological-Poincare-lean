import Submission.P4D.Port436
import Submission.P4D.FormalGermSSet

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Normalized extension of the actual formal zero germ to an arbitrary
spatial subset of the original model. There is no compact-parameter premise. -/
noncomputable section
set_option autoImplicit false
open Set Topology CategoryTheory
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle
open LashofFormalSpatialGerms

namespace LashofNormalizedFormalExtension

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  {P P' Q : Type*} [TopologicalSpace P] [TopologicalSpace P'] [TopologicalSpace Q]
  [ChartedSpace E Q]

/-- The original ambient displacement from the moving source point. -/
def displacement : C(FamilyTotal (E := E) P E (⊤ : TopologicalSpace.Opens E),E) :=
  ⟨fun z => z.val.2.2 - z.val.1.2.val,by fun_prop⟩

/-- Shift an actual moving ambient pair to the original zero fibre.
The second point is not replaced by a point of a new tangent bundle. -/
def zeroTotal (U : TopologicalSpace.Opens E) (h0 : (0:E) ∈ U) :
    C(FamilyTotal (E := E) P E (⊤ : TopologicalSpace.Opens E),FamilyTotal (E := E) P E U) :=
  ⟨fun z => ⟨((z.val.1.1,⟨0,h0⟩),(0,displacement z)),rfl⟩,by fun_prop⟩

theorem zeroTotal_section (U : TopologicalSpace.Opens E) (h0 : (0:E) ∈ U)
    (b : P × (⊤ : TopologicalSpace.Opens E)) :
    zeroTotal (E := E) U h0 ((FamilyBundle (E := E) P E (⊤ : TopologicalSpace.Opens E)).sectionMap b) =
      (FamilyBundle (E := E) P E U).sectionMap (b.1,⟨0,h0⟩) := by
  apply Subtype.ext
  change ((b.1,(⟨0,h0⟩ : U)),(0,b.2.val-b.2.val)) = ((b.1,(⟨0,h0⟩ : U)),(0,0))
  rw [sub_self]

/-- A genuine formal representative on the whole original space, with its
true source tested against the original domain and the original map source. -/
def extensionRepresentative (K : Set E)
    (F : FormalRepresentative (E := E) P E Q ({0} : Set E)) :
    FormalRepresentative (E := E) P E Q K where
  domain := ⊤
  contains := fun _ _ => mem_univ _
  base := ⟨fun z => F.base (z.1,⟨0,F.contains (mem_singleton 0)⟩),by fun_prop⟩
  map :=
    { source := (displacement ⁻¹' (F.domain : Set E)) ∩
        (zeroTotal F.domain (F.contains (mem_singleton 0)) ⁻¹' F.map.source)
      open_source := (F.domain.isOpen.preimage displacement.continuous).inter
        (F.map.open_source.preimage (zeroTotal F.domain (F.contains (mem_singleton 0))).continuous)
      section_mem_source := by
        intro b
        constructor
        · change b.2.val-b.2.val ∈ (F.domain : Set E)
          rw [sub_self]
          exact F.contains (mem_singleton 0)
        · change zeroTotal F.domain _ _ ∈ F.map.source
          rw [zeroTotal_section]
          exact F.map.section_mem_source _
      toFun := F.map.toFun ∘ zeroTotal F.domain (F.contains (mem_singleton 0))
      continuousOn_toFun := F.map.continuousOn_toFun.comp
        (zeroTotal F.domain (F.contains (mem_singleton 0))).continuous.continuousOn
        (fun _ hz => hz.2)
      map_section := by
        intro b
        change F.map.toFun (zeroTotal F.domain _ _) = _
        rw [zeroTotal_section,F.map.map_section]
        rfl
      projection_eq := fun z hz => F.map.projection_eq _ hz.2
      fibre_injective := by
        intro b z hz w hw he
        have hpair := F.map.fibre_injective
          (b.1,⟨0,F.contains (mem_singleton 0)⟩)
          ⟨hz.1.2,congrArg (fun b : P × (⊤ : TopologicalSpace.Opens E) =>
            (b.1,(⟨0,F.contains (mem_singleton 0)⟩ : F.domain))) hz.2⟩
          ⟨hw.1.2,congrArg (fun b : P × (⊤ : TopologicalSpace.Opens E) =>
            (b.1,(⟨0,F.contains (mem_singleton 0)⟩ : F.domain))) hw.2⟩ he
        have hb : z.val.1 = w.val.1 := hz.2.trans hw.2.symm
        have hx := congrArg (fun b : P × (⊤ : TopologicalSpace.Opens E) => b.2.val) hb
        have hd := congrArg (fun z : FamilyTotal (E := E) P E F.domain => z.val.2.2) hpair
        change z.val.2.2-z.val.1.2.val = w.val.2.2-w.val.1.2.val at hd
        rw [hx] at hd
        have hy : z.val.2.2 = w.val.2.2 := sub_left_inj.mp hd
        apply Subtype.ext
        exact Prod.ext hb (Prod.ext (z.property.symm.trans (hx.trans w.property)) hy) }

/-- Point-germ agreement gives a whole-space moving-base agreement source
for the normalized extensions, without compactness of the parameter. -/
theorem extensionRepresentative_agrees (K : Set E)
    {F G : FormalRepresentative (E := E) P E Q ({0} : Set E)}
    (h : UniformlyAgree F G) :
    UniformlyAgree (extensionRepresentative K F) (extensionRepresentative K G) := by
  obtain ⟨W,h0W,hWF,hWG,S,hS,hs,he⟩ := h
  let h0 := h0W (mem_singleton 0)
  let J := zeroTotal (P := P) W h0
  let T : Set (FamilyTotal (E := E) P E (⊤ : TopologicalSpace.Opens E)) :=
    displacement ⁻¹' (W : Set E) ∩ J ⁻¹' S
  have hT : IsOpen T := (W.isOpen.preimage displacement.continuous).inter
    (hS.preimage J.continuous)
  have ht (b : P × (⊤ : TopologicalSpace.Opens E)) :
      (FamilyBundle (E := E) P E (⊤ : TopologicalSpace.Opens E)).sectionMap b ∈ T := by
    constructor
    · change b.2.val-b.2.val ∈ (W : Set E)
      rw [sub_self]
      exact h0
    · change zeroTotal W h0 _ ∈ S
      rw [zeroTotal_section]
      exact hs _
  refine ⟨⊤,(fun _ _ => mem_univ _),le_rfl,le_rfl,T,hT,ht,?_⟩
  intro z hz
  have hv := he (J z) hz.2
  have hJF : totalInclusion (E := E) hWF (J z) =
      zeroTotal F.domain (F.contains (mem_singleton 0)) z := by apply Subtype.ext; rfl
  have hJG : totalInclusion (E := E) hWG (J z) =
      zeroTotal G.domain (G.contains (mem_singleton 0)) z := by apply Subtype.ext; rfl
  rw [hJF,hJG] at hv
  change (displacement z ∈ (F.domain : Set E) ∧
      zeroTotal F.domain (F.contains (mem_singleton 0)) z ∈ F.map.source) ∧
    (displacement z ∈ (G.domain : Set E) ∧
      zeroTotal G.domain (G.contains (mem_singleton 0)) z ∈ G.map.source) ∧
    F.map.toFun (zeroTotal F.domain (F.contains (mem_singleton 0)) z) =
      G.map.toFun (zeroTotal G.domain (G.contains (mem_singleton 0)) z)
  exact ⟨⟨hWF hz.1,hv.1⟩,⟨hWG hz.1,hv.2.1⟩,hv.2.2⟩

/-- Actual normalized extension on the unchanged uniform formal germ quotient. -/
def extension (K : Set E) (F : FormalGerm (E := E) P E Q ({0} : Set E)) :
    FormalGerm (E := E) P E Q K :=
  Quotient.map (extensionRepresentative K) (fun _ _ h => extensionRepresentative_agrees K h) F

@[simp] theorem extension_germ (K : Set E)
    (F : FormalRepresentative (E := E) P E Q ({0} : Set E)) :
    extension K (germ F) = germ (extensionRepresentative K F) := rfl

theorem extension_reparam (K : Set E)
    (F : FormalGerm (E := E) P E Q ({0} : Set E)) (a : C(P',P)) :
    extension K (reparam F a) = reparam (extension K F) a := by
  induction F using Quotient.inductionOn with
  | h F =>
    apply Quotient.sound
    let R := extensionRepresentative K (F.reparam a)
    refine ⟨⊤,R.contains,le_rfl,le_rfl,R.map.source,
      R.map.open_source,R.map.section_mem_source,?_⟩
    intro z hz
    exact ⟨hz,hz,rfl⟩

theorem restrict_extension {K L : Set E} (hLK : L ⊆ K)
    (F : FormalGerm (E := E) P E Q ({0} : Set E)) :
    restrict hLK (extension K F) = extension L F := by
  induction F using Quotient.inductionOn with
  | h F => rfl

/-- The actual inverse candidate for spatial restriction, before its
homotopies are established, on the existing formal simplicial sets. -/
def extensionMap (K : Set E) :
    LashofFormalGermSSet.formal (E := E) E Q ({0} : Set E) ⟶
      LashofFormalGermSSet.formal (E := E) E Q K where
  app _ := ↾fun F => extension K F
  naturality _ _ f := by
    ext F
    exact extension_reparam K F (LashofRegularGermSSet.parameterMap f.unop)

#print axioms extensionRepresentative
#print axioms extensionRepresentative_agrees
#print axioms extension
#print axioms extension_reparam
#print axioms extensionMap

end LashofNormalizedFormalExtension
