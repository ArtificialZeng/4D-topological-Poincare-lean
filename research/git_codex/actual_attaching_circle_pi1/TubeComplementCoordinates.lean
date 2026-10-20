import CanonicalCellSphere
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Instances.ENNReal.Lemmas

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Topology TopologicalSpace Function
namespace Poincare4D.CodimThreeCircleComplement

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev Ball3 (r : ℝ) := {x : E3 // ‖x‖ < r}
abbrev PuncturedBall3 (r : ℝ) := {x : E3 // 0 < ‖x‖ ∧ ‖x‖ < r}

variable {X : Type} [TopologicalSpace X] [T2Space X]
  {r : ℝ} (hr : 0 < r) (O : Opens X) (T : (Ball3 r × Circle) ≃ₜ O)

def normalZero : Ball3 r := ⟨0, by simpa using hr⟩

def zeroSection (z : Circle) : X := (T (normalZero hr,z)).val

theorem zeroSection_continuous : Continuous (zeroSection hr O T) := by
  exact continuous_subtype_val.comp
    (T.continuous.comp (continuous_const.prodMk continuous_id))

def circleSet : Set X := range (zeroSection hr O T)

theorem circleSet_closed : IsClosed (circleSet hr O T) :=
  (isCompact_range (zeroSection_continuous hr O T)).isClosed

theorem tube_mem_circle_iff (w : Ball3 r × Circle) :
    (T w).val ∈ circleSet hr O T ↔ w.1.val = 0 := by
  constructor
  · rintro ⟨z,hz⟩
    have h : (normalZero hr,z)=w := T.injective (Subtype.ext hz)
    exact (congrArg (fun p : Ball3 r × Circle=>p.1.val) h).symm
  · intro hz
    refine ⟨w.2,?_⟩
    have h : (normalZero hr,w.2)=w := Prod.ext (Subtype.ext hz.symm) rfl
    change (T (normalZero hr,w.2)).val=(T w).val
    rw [h]

def circleComplement : Opens X := ⟨(circleSet hr O T)ᶜ,(circleSet_closed hr O T).isOpen_compl⟩

def tubeIntersection : Opens X := O ⊓ circleComplement hr O T

theorem complement_union_tube :
    (circleComplement hr O T : Set X) ∪ O = univ := by
  ext x
  simp only [mem_union,mem_univ,iff_true]
  by_cases hx : x∈circleSet hr O T
  · right
    obtain ⟨z,rfl⟩ := hx
    exact (T (normalZero hr,z)).property
  · exact Or.inl hx

def puncturedToTube (w : PuncturedBall3 r × Circle) : tubeIntersection hr O T :=
  ⟨(T (⟨w.1.val,w.1.property.2⟩,w.2)).val,
    ⟨(T (⟨w.1.val,w.1.property.2⟩,w.2)).property,
      fun h=> (norm_pos_iff.mp w.1.property.1)
        ((tube_mem_circle_iff hr O T _).mp h)⟩⟩

def tubeToPunctured (x : tubeIntersection hr O T) : PuncturedBall3 r × Circle :=
  let y := T.symm ⟨x.val,x.property.1⟩
  (⟨y.1.val,⟨norm_pos_iff.mpr (by
      intro hz
      have hmem := (tube_mem_circle_iff hr O T y).mpr hz
      have he : (T y).val=x.val := congrArg Subtype.val (T.apply_symm_apply _)
      rw [he] at hmem
      exact x.property.2 hmem),y.1.property⟩⟩,y.2)

theorem puncturedToTube_continuous : Continuous (puncturedToTube hr O T) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp
    (T.continuous.comp (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
      continuous_snd))

theorem tubeToPunctured_continuous : Continuous (tubeToPunctured hr O T) := by
  have h : Continuous (fun x : tubeIntersection hr O T=>T.symm ⟨x.val,x.property.1⟩) :=
    T.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  exact ((continuous_subtype_val.comp (continuous_fst.comp h)).subtype_mk _).prodMk
    (continuous_snd.comp h)

/-- This is the literal full tube/complement intersection, not a locally
chosen replacement of the original normal product or its zero section. -/
def puncturedTubeHomeomorph : (PuncturedBall3 r × Circle) ≃ₜ tubeIntersection hr O T where
  toFun := puncturedToTube hr O T
  invFun := tubeToPunctured hr O T
  left_inv w := by
    apply Prod.ext
    · apply Subtype.ext
      change (T.symm ⟨(T (⟨w.1.val,w.1.property.2⟩,w.2)).val,_⟩).1.val=w.1.val
      rw [T.symm_apply_apply]
    · change (T.symm ⟨(T (⟨w.1.val,w.1.property.2⟩,w.2)).val,_⟩).2=w.2
      rw [T.symm_apply_apply]
  right_inv x := by
    apply Subtype.ext
    change (T (T.symm ⟨x.val,x.property.1⟩)).val=x.val
    exact congrArg Subtype.val (T.apply_symm_apply _)
  continuous_toFun := puncturedToTube_continuous hr O T
  continuous_invFun := tubeToPunctured_continuous hr O T

/-- The actual intersection inclusion becomes precisely the original normal
inclusion times the unchanged circle parameter. -/
theorem puncturedTube_inclusion (w : PuncturedBall3 r × Circle) :
    (puncturedTubeHomeomorph hr O T w).val =
      (T (⟨w.1.val,w.1.property.2⟩,w.2)).val := rfl

end Poincare4D.CodimThreeCircleComplement
