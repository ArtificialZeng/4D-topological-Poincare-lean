import Submission.P4D.Port436
import Submission.P4D.FormalReparam
import Submission.P4D.HornGermRepresentatives

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Ordinary double-face equality of formal germs yields a single spatial
neighborhood and actual open source/value agreement for every double face. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle
open LashofFormalSpatialGerms LashofHornGermRepresentatives
open LashofSimplexHornPair LashofHornFaceCoordinates

namespace LashofFormalHornAssembly

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  {P P' M Q : Type*} [TopologicalSpace P] [TopologicalSpace P']
  [TopologicalSpace M] [TopologicalSpace Q] [ChartedSpace E M] [ChartedSpace E Q]
  {K : Set M}

/-- Change the parameter and include the smaller spatial base, keeping the
same original physical tangent point. -/
def faceTotal (a : C(P',P)) {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    C(FamilyTotal (E := E) P' M V, FamilyTotal (E := E) P M U) :=
  (totalInclusion hVU).comp (parameterTotal a V)

theorem faceTotal_inclusion (a : C(P',P)) {U V W : TopologicalSpace.Opens M}
    (hVU : V ≤ U) (hWV : W ≤ V) (z : FamilyTotal (E := E) P' M W) :
    faceTotal a hVU (totalInclusion hWV z) = faceTotal a (hWV.trans hVU) z := by
  simp only [faceTotal, ContinuousMap.comp_apply, parameterTotal_totalInclusion,
    totalInclusion_comp]

/-- No common source or compatible representative is assumed: they are
extracted from the literal formal quotient equalities. -/
theorem exists_common_face_representatives (m : ℕ) (i : Fin (m+2))
    (f : {j : Fin (m+2) // j ≠ i} → FormalGerm (E := E) (Face m) M Q K)
    (hcompat : ∀ (a : Fin (m+2)) (b : Fin (m+1))
      (ha : a ≠ i) (hb : a.succAbove b ≠ i),
      reparam (f ⟨a,ha⟩) (cofaceMap b) =
        reparam (f ⟨a.succAbove b,hb⟩) (cofaceMap (b.predAbove a))) :
    ∃ (V : TopologicalSpace.Opens M) (hKV : K ⊆ V)
      (R : {j : Fin (m+2) // j ≠ i} →
        FormalRepresentative (E := E) (Face m) M Q K)
      (hVR : ∀ j, V ≤ (R j).domain),
      (∀ j, germ (R j) = f j) ∧
      ∀ (a : Fin (m+2)) (b : Fin (m+1))
        (ha : a ≠ i) (hb : a.succAbove b ≠ i),
      ∃ S : Set (FamilyTotal (E := E) (DoubleFace m) M V),
        IsOpen S ∧
        (∀ u, (FamilyBundle (E := E) (DoubleFace m) M V).sectionMap u ∈ S) ∧
        ∀ z ∈ S,
          faceTotal (cofaceMap b) (hVR ⟨a,ha⟩) z ∈ (R ⟨a,ha⟩).map.source ∧
          faceTotal (cofaceMap (b.predAbove a)) (hVR ⟨a.succAbove b,hb⟩) z ∈
            (R ⟨a.succAbove b,hb⟩).map.source ∧
          (R ⟨a,ha⟩).map.toFun (faceTotal (cofaceMap b) (hVR ⟨a,ha⟩) z) =
            (R ⟨a.succAbove b,hb⟩).map.toFun
              (faceTotal (cofaceMap (b.predAbove a)) (hVR ⟨a.succAbove b,hb⟩) z) := by
  classical
  let J := {j : Fin (m+2) // j ≠ i}
  choose R hR using fun j : J => exists_representative (f j)
  let T := {p : Fin (m+2) × Fin (m+1) // p.1 ≠ i ∧ p.1.succAbove p.2 ≠ i}
  have hw (p : T) : UniformlyAgree
      ((R ⟨p.val.1,p.property.1⟩).reparam (cofaceMap p.val.2))
      ((R ⟨p.val.1.succAbove p.val.2,p.property.2⟩).reparam
        (cofaceMap (p.val.2.predAbove p.val.1))) := by
    apply (germ_eq_iff _ _).mp
    rw [← reparam_germ, ← reparam_germ, hR, hR]
    exact hcompat _ _ _ _
  choose W hKW hWa hWb S hS hs he using hw
  let V : TopologicalSpace.Opens M :=
    ⟨(⋂ j : J, ((R j).domain : Set M)) ∩ ⋂ p : T, (W p : Set M),
      (isOpen_iInter_of_finite fun j => (R j).domain.isOpen).inter
        (isOpen_iInter_of_finite fun p => (W p).isOpen)⟩
  have hKV : K ⊆ V := fun x hx =>
    ⟨mem_iInter.mpr (fun j => (R j).contains hx), mem_iInter.mpr (fun p => hKW p hx)⟩
  have hVR (j : J) : V ≤ (R j).domain := fun _ hx => mem_iInter.mp hx.1 j
  have hVW (p : T) : V ≤ W p := fun _ hx => mem_iInter.mp hx.2 p
  refine ⟨V,hKV,R,hVR,hR,?_⟩
  intro a b ha hb
  let p : T := ⟨(a,b),ha,hb⟩
  let L := totalInclusion (E := E) (P := DoubleFace m) (hVW p)
  refine ⟨L ⁻¹' S p,(hS p).preimage L.continuous,?_,?_⟩
  · intro u
    change totalInclusion (hVW p) ((FamilyBundle (E := E) (DoubleFace m) M V).sectionMap u) ∈ S p
    rw [totalInclusion_section]
    exact hs p _
  · intro z hz
    have hh := he p (L z) hz
    change
      parameterTotal (cofaceMap b) (R ⟨a,ha⟩).domain
        (totalInclusion (hWa p) (L z)) ∈ (R ⟨a,ha⟩).map.source ∧
      parameterTotal (cofaceMap (b.predAbove a)) (R ⟨a.succAbove b,hb⟩).domain
        (totalInclusion (hWb p) (L z)) ∈ (R ⟨a.succAbove b,hb⟩).map.source ∧
      (R ⟨a,ha⟩).map.toFun (parameterTotal (cofaceMap b) (R ⟨a,ha⟩).domain
        (totalInclusion (hWa p) (L z))) =
      (R ⟨a.succAbove b,hb⟩).map.toFun
        (parameterTotal (cofaceMap (b.predAbove a)) (R ⟨a.succAbove b,hb⟩).domain
        (totalInclusion (hWb p) (L z))) at hh
    exact hh

end LashofFormalHornAssembly
