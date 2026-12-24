import Submission.P4D.Port436
import Submission.P4D.RegularBoundaryPasting
import Submission.P4D.LocalStandardFaceLifting

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Ordinary compatible boundary classes produce one actual regular boundary
representative and its uniform agreement with the original bottom simplex. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open LashofHandleContract (RegularFamily AgreeNear)
open LashofRegularGerms LashofSimplexHornPair LashofHornFaceCoordinates
open LashofHornGermRepresentatives LashofLocalGermRestriction
open LashofRegularBoundaryPasting

namespace LashofRegularDiskBoundary

variable {M Q : Type*} [TopologicalSpace M] [TopologicalSpace Q] {K X : Set M}

private def restrictFamily {P : Type*} [TopologicalSpace P]
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) (f : RegularFamily P U Q) :
    RegularFamily P V Q where
  eval := f.eval.comp ⟨fun z => (z.1,⟨z.2.val,hVU z.2.property⟩),
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)⟩
  regular := by
    have hi : IsOpenEmbedding (fun x : V => (⟨x.val,hVU x.property⟩ : U)) :=
      IsOpenEmbedding.of_comp _ U.isOpen.isOpenEmbedding_subtypeVal
        V.isOpen.isOpenEmbedding_subtypeVal
    exact f.regular.comp ((Homeomorph.refl P).isOpenEmbedding.prodMap hi).isLocalHomeomorph

/-- All faces, including the last one, are retained on one constructed open
spatial neighborhood. Only ordinary double-face equality is assumed. -/
theorem exists_boundary_representative (m : ℕ)
    (f : Fin (m+2) → Germ (Face m) M Q K)
    (hcompat : ∀ (a : Fin (m+2)) (b : Fin (m+1)),
      reparam (f a) (cofaceMap b) =
        reparam (f (a.succAbove b)) (cofaceMap (b.predAbove a))) :
    ∃ (V : TopologicalSpace.Opens M) (hKV : K ⊆ V)
      (F : RegularFamily (Boundary m) V Q),
      ∀ j : Fin (m+2),
        reparam (germ (ofFamily V hKV F)) (faceInBoundary j) = f j := by
  classical
  choose R hR using fun j => exists_representative (f j)
  let T := Fin (m+2) × Fin (m+1)
  have hw (p : T) :
      ∃ (W : TopologicalSpace.Opens M) (_hK : K ⊆ W)
        (hWa : W ≤ (R p.1).domain) (hWb : W ≤ (R (p.1.succAbove p.2)).domain),
        ∀ (u : DoubleFace m) (x : W),
          (R p.1).family.eval (coface p.2 u,⟨x.val,hWa x.property⟩) =
          (R (p.1.succAbove p.2)).family.eval
            (coface (p.2.predAbove p.1) u,⟨x.val,hWb x.property⟩) := by
    have h := hcompat p.1 p.2
    rw [← hR p.1,← hR (p.1.succAbove p.2)] at h
    exact exists_common_neighborhood_of_eq h
  choose W hKW hWa hWb he using hw
  let V : TopologicalSpace.Opens M :=
    ⟨(⋂ j, ((R j).domain : Set M)) ∩ ⋂ p : T, (W p : Set M),
      (isOpen_iInter_of_finite fun j => (R j).domain.isOpen).inter
        (isOpen_iInter_of_finite fun p => (W p).isOpen)⟩
  have hKV : K ⊆ V := by
    intro x hx
    exact ⟨mem_iInter.mpr (fun j => (R j).contains hx),
      mem_iInter.mpr (fun p => hKW p hx)⟩
  have hVR (j : Fin (m+2)) : V ≤ (R j).domain := fun _ hx => mem_iInter.mp hx.1 j
  let r (j : Fin (m+2)) := restrictFamily (hVR j) (R j).family
  have hr (a : Fin (m+2)) (b : Fin (m+1)) (u : DoubleFace m) (x : V) :
      (r a).eval (coface b u,x) =
        (r (a.succAbove b)).eval (coface (b.predAbove a) u,x) :=
    he (a,b) u ⟨x.val,mem_iInter.mp x.property.2 (a,b)⟩
  obtain ⟨F,hF⟩ := exists_regular_boundary_of_double_faces m r hr
  refine ⟨V,hKV,F,?_⟩
  intro j
  rw [← hR j]
  apply (germ_eq_iff _ _).mpr
  exact ⟨V,hKV,le_rfl,hVR j,fun z x => hF j z x⟩

/-- Equality of all original faces implies uniform equality on the entire
boundary, using a finite intersection of the actual germ witnesses. -/
theorem boundary_germ_eq_of_faces (m : ℕ) (f g : Germ (Boundary m) M Q K)
    (heq : ∀ j : Fin (m+2),
      reparam f (faceInBoundary j) = reparam g (faceInBoundary j)) : f = g := by
  classical
  obtain ⟨fr,rfl⟩ := exists_representative f
  obtain ⟨gr,rfl⟩ := exists_representative g
  choose W hKW hWf hWg hW using fun j => exists_common_neighborhood_of_eq (heq j)
  let V : TopologicalSpace.Opens M :=
    ⟨(fr.domain : Set M) ∩ gr.domain ∩ ⋂ j, (W j : Set M),
      (fr.domain.isOpen.inter gr.domain.isOpen).inter
        (isOpen_iInter_of_finite fun j => (W j).isOpen)⟩
  have hKV : K ⊆ V := fun x hx =>
    ⟨⟨fr.contains hx,gr.contains hx⟩,mem_iInter.mpr (fun j => hKW j hx)⟩
  apply (germ_eq_iff _ _).mpr
  refine ⟨V,hKV,(fun _ hx => hx.1.1),(fun _ hx => hx.1.2),?_⟩
  intro p x
  obtain ⟨j,hz⟩ := p.property
  obtain ⟨z,he⟩ := (coface_range_iff j p.val).mpr hz
  have hp : faceInBoundary j z = p := Subtype.ext he
  have h := hW j z ⟨x.val,mem_iInter.mp x.property.2 j⟩
  change fr.family.eval (faceInBoundary j z,_) = gr.family.eval (faceInBoundary j z,_) at h
  rw [hp] at h
  convert h using 1 <;> congr 2

/-- The bottom compatibility is produced from the original face equalities.
The conclusion contains actual families and an actual common open witness;
there is no whole-boundary compatibility premise. -/
theorem exists_boundary_comparison_representatives (m : ℕ) (hXK : X ⊆ K)
    (f : Fin (m+2) → Germ (Face m) M Q K)
    (hcompat : ∀ (a : Fin (m+2)) (b : Fin (m+1)),
      reparam (f a) (cofaceMap b) =
        reparam (f (a.succAbove b)) (cofaceMap (b.predAbove a)))
    (g : Germ (Simplex m) M Q X)
    (hbase : ∀ j : Fin (m+2), restrict hXK (f j) = reparam g (cofaceMap j)) :
    ∃ (V : TopologicalSpace.Opens M) (hKV : K ⊆ V)
      (F : RegularFamily (Boundary m) V Q)
      (U : TopologicalSpace.Opens M) (hXU : X ⊆ U)
      (H : RegularFamily (Simplex m) U Q),
      (∀ j, reparam (germ (ofFamily V hKV F)) (faceInBoundary j) = f j) ∧
      germ (ofFamily U hXU H) = g ∧
      AgreeNear X F.eval (H.along (boundaryInclusion m)) := by
  obtain ⟨V,hKV,F,hF⟩ := exists_boundary_representative m f hcompat
  obtain ⟨gr,rfl⟩ := exists_representative g
  have hwhole : restrict hXK (germ (ofFamily V hKV F)) =
      reparam (germ gr) (boundaryInclusion m) := by
    apply boundary_germ_eq_of_faces m
    intro j
    rw [← LashofLocalStandardFaces.restrict_reparam,hF j,reparam_comp]
    exact hbase j
  exact ⟨V,hKV,F,gr.domain,gr.contains,gr.family,hF,rfl,(germ_eq_iff _ _).mp hwhole⟩

end LashofRegularDiskBoundary

#print axioms LashofRegularDiskBoundary.exists_boundary_representative
#print axioms LashofRegularDiskBoundary.boundary_germ_eq_of_faces
#print axioms LashofRegularDiskBoundary.exists_boundary_comparison_representatives
