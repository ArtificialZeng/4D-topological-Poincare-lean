import Submission.P4D.Port436
import Submission.P4D.RegularFamilyGerms
import Submission.P4D.RegularHornFacePasting

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Compatible ordinary standard-face germs have one actual regular horn
representative on a common spatial neighborhood (Lashof printed pp292,294). -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open LashofHandleContract (RegularFamily AgreeNear)
open LashofRegularGerms LashofSimplexHornPair LashofHornFaceCoordinates
open Convexity.StdSimplex

namespace LashofHornGermRepresentatives

variable {M Q : Type*} [TopologicalSpace M] [TopologicalSpace Q] {K : Set M}

/-- The ordinary continuous simplicial coface, including the empty domain. -/
def cofaceMap {n : ℕ} (j : Fin (n+1)) :
    C(VertexSimplex n, VertexSimplex (n+1)) :=
  ⟨coface j, continuous_coordinateMap j.succAbove⟩

private def restrictFamily {P : Type*} [TopologicalSpace P]
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) (f : RegularFamily P U Q) :
    RegularFamily P V Q where
  eval := f.eval.comp ⟨fun z => (z.1, ⟨z.2.val, hVU z.2.property⟩),
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)⟩
  regular := by
    have hi : IsOpenEmbedding (fun x : V => (⟨x.val,hVU x.property⟩ : U)) :=
      IsOpenEmbedding.of_comp _ U.isOpen.isOpenEmbedding_subtypeVal
        V.isOpen.isOpenEmbedding_subtypeVal
    exact f.regular.comp ((Homeomorph.refl P).isOpenEmbedding.prodMap hi).isLocalHomeomorph

/-- Ordinary double-face equality in the actual germ quotient suffices.
Representatives and all equality witnesses may initially have different sources. -/
theorem exists_representative_horn_of_double_faces (m : ℕ) (i : Fin (m+2))
    (f : {j : Fin (m+2) // j ≠ i} → Germ (Face m) M Q K)
    (hcompat : ∀ (a : Fin (m+2)) (b : Fin (m+1))
      (ha : a ≠ i) (hb : a.succAbove b ≠ i),
      reparam (f ⟨a,ha⟩) (cofaceMap b) =
        reparam (f ⟨a.succAbove b,hb⟩) (cofaceMap (b.predAbove a))) :
    ∃ (V : TopologicalSpace.Opens M) (hKV : K ⊆ V)
      (F : RegularFamily (horn m i) V Q),
      ∀ j : {j : Fin (m+2) // j ≠ i},
        reparam (germ (ofFamily V hKV F)) (faceInHorn j.val j.property) = f j := by
  classical
  let J := {j : Fin (m+2) // j ≠ i}
  choose R hR using fun j : J => exists_representative (f j)
  let T := {p : Fin (m+2) × Fin (m+1) // p.1 ≠ i ∧ p.1.succAbove p.2 ≠ i}
  have hw (p : T) :
      ∃ (W : TopologicalSpace.Opens M) (_hK : K ⊆ W)
        (hWa : W ≤ (R ⟨p.val.1,p.property.1⟩).domain)
        (hWb : W ≤ (R ⟨p.val.1.succAbove p.val.2,p.property.2⟩).domain),
        ∀ (u : DoubleFace m) (x : W),
          (R ⟨p.val.1,p.property.1⟩).family.eval
              (coface p.val.2 u,⟨x.val,hWa x.property⟩) =
          (R ⟨p.val.1.succAbove p.val.2,p.property.2⟩).family.eval
              (coface (p.val.2.predAbove p.val.1) u,⟨x.val,hWb x.property⟩) := by
    have h := hcompat p.val.1 p.val.2 p.property.1 p.property.2
    rw [← hR ⟨p.val.1,p.property.1⟩,
      ← hR ⟨p.val.1.succAbove p.val.2,p.property.2⟩] at h
    exact exists_common_neighborhood_of_eq h
  choose W hKW hWa hWb he using hw
  let V : TopologicalSpace.Opens M :=
    ⟨(⋂ j : J, ((R j).domain : Set M)) ∩ ⋂ p : T, (W p : Set M),
      (isOpen_iInter_of_finite fun j => (R j).domain.isOpen).inter
        (isOpen_iInter_of_finite fun p => (W p).isOpen)⟩
  have hKV : K ⊆ V := by
    intro x hx
    exact ⟨mem_iInter.mpr (fun j => (R j).contains hx),
      mem_iInter.mpr (fun p => hKW p hx)⟩
  have hVR (j : J) : V ≤ (R j).domain := fun _ hx => mem_iInter.mp hx.1 j
  let r (j : J) := restrictFamily (hVR j) (R j).family
  have hr : ∀ (a : Fin (m+2)) (b : Fin (m+1))
      (ha : a ≠ i) (hb : a.succAbove b ≠ i) (u : DoubleFace m) (x : V),
      (r ⟨a,ha⟩).eval (coface b u,x) =
        (r ⟨a.succAbove b,hb⟩).eval (coface (b.predAbove a) u,x) := by
    intro a b ha hb u x
    exact he ⟨(a,b),ha,hb⟩ u ⟨x.val,mem_iInter.mp x.property.2 _⟩
  obtain ⟨F,hF⟩ := LashofRegularHornFacePasting.exists_regular_horn_of_double_faces
    m i (fun j hj => r ⟨j,hj⟩) hr
  refine ⟨V,hKV,F,?_⟩
  intro j
  rw [← hR j]
  apply (germ_eq_iff _ _).mpr
  exact ⟨V,hKV,le_rfl,hVR j,fun z x => hF j.val j.property z x⟩

/-- The actual whole-horn class exists in the original spatial germ quotient. -/
theorem exists_horn_germ_of_double_faces (m : ℕ) (i : Fin (m+2))
    (f : {j : Fin (m+2) // j ≠ i} → Germ (Face m) M Q K)
    (hcompat : ∀ (a : Fin (m+2)) (b : Fin (m+1))
      (ha : a ≠ i) (hb : a.succAbove b ≠ i),
      reparam (f ⟨a,ha⟩) (cofaceMap b) =
        reparam (f ⟨a.succAbove b,hb⟩) (cofaceMap (b.predAbove a))) :
    ∃ G : Germ (horn m i) M Q K,
      ∀ j : {j : Fin (m+2) // j ≠ i}, reparam G (faceInHorn j.val j.property) = f j := by
  obtain ⟨V,hKV,F,hF⟩ := exists_representative_horn_of_double_faces m i f hcompat
  exact ⟨germ (ofFamily V hKV F),hF⟩

/-- Genuine inclusion germs give a compatible, inhabited example in every
dimension, on any open neighborhood of K (for example M=ℝ, K={0}, U=⊤). -/
theorem exists_inclusion_horn_germ (m : ℕ) (i : Fin (m+2))
    (U : TopologicalSpace.Opens M) (hKU : K ⊆ U) :
    ∃ G : Germ (horn m i) M M K,
      ∀ j : {j : Fin (m+2) // j ≠ i},
        reparam G (faceInHorn j.val j.property) =
          germ (inclusion (P := Face m) U hKU) := by
  apply exists_horn_germ_of_double_faces m i
    (fun _ => germ (inclusion (P := Face m) U hKU))
  intro a b ha hb
  apply (germ_eq_iff _ _).mpr
  exact ⟨U,hKU,le_rfl,le_rfl,fun _ _ => rfl⟩

end LashofHornGermRepresentatives
