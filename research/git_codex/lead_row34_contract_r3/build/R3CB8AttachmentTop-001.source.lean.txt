import R3CB8TopCoordinates
import GPLRow3FaceRim
import Poincare4D.FiniteTubeCoreCoordinates

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open Set Metric Topology
open scoped ContinuousMap

namespace Poincare4D.Row34R31
open DifferentialGeometry.Topology (loopCircle)
open Thm51Rows34 Thm51Rows34.R2
open GlobalSelfPlumbing (normalRadius portRadius)
open FiniteKinkGeneratorTubes

private theorem circle_two_halves (x : loopCircle) :
    (∃ t : unitInterval, x = ((((t : ℝ) / 2 : ℝ)) : loopCircle)) ∨
    (∃ t : unitInterval, x = ((((1 + (t : ℝ)) / 2 : ℝ)) : loopCircle)) := by
  let e := AddCircle.equivIco (1 : ℝ) 0
  let u := e x
  have hu₀ : 0 ≤ u.val := u.property.1
  have hu₁ : u.val < 1 := by simpa only [zero_add] using u.property.2
  have hu : (u.val : loopCircle) = x := e.symm_apply_apply x
  by_cases h : u.val ≤ 1 / 2
  · let t : unitInterval := ⟨2*u.val,by constructor <;> linarith⟩
    have ht : (t : ℝ) / 2 = u.val := by dsimp [t]; ring
    exact Or.inl ⟨t,by rw [ht,hu]⟩
  · let t : unitInterval := ⟨2*u.val - 1,by constructor <;> linarith⟩
    have ht : (1 + (t : ℝ)) / 2 = u.val := by dsimp [t]; ring
    exact Or.inr ⟨t,by rw [ht,hu]⟩

private theorem attachCenter_eq_core {n : ℕ} (s : Fin n → Bool) (c : Fin n → ℕ)
    (k : Fin n) (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (c k))) :
    CoreFramedTubeBridge.explicitAttachMap s c k (z,GlobalPlumbingCore.normalZero) =
      coreCircle s k (FiniteOuterCoordinates.circleCoordinate (c k) z) := by
  change ExplicitFiniteGeneratorTubes.tube s k (FiniteOuterCoordinates.torusCoordinates
    (c k) _ _ (z,GlobalPlumbingCore.normalZero)) = _
  rw [FiniteOuterCoordinates.torusCoordinates_core,← ExplicitFiniteGeneratorTubes.coreCircle_eq_original]
  rfl

private theorem localCore_read (b : Bool) (t : unitInterval) :
    KinkyPlumbing.closedRealization b (by norm_num : normalRadius ≤ portRadius)
      (TwoKinkGeneratorTubes.oldLocalCore b t) = topGeneratorCoordinates b t := by
  exact congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph b _).apply_symm_apply _)

def topGeneratorMark {n : ℕ} (s : Fin n → Bool) (c : Fin n → ℕ) (k : Fin n) :
    sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (c k)) :=
  (FiniteOuterCoordinates.circleCoordinate (c k)).symm
    ((((topContactTime (s k) : ℝ) / 2 : ℝ)) : loopCircle)

/-- Pointwise upper incidence computed in the literal closed block. -/
theorem center_torus_hit_iff {n : ℕ} (s : Fin n → Bool) (c : Fin n → ℕ)
    (k l : Fin n) (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (c k))) (p : S1 × S1) :
    CoreFramedTubeBridge.explicitAttachMap s c k (z,GlobalPlumbingCore.normalZero) =
      FiniteKinkPlumbing.localInclusion s l (torusPatch (s l) p) ↔
      k = l ∧ z = topGeneratorMark s c k ∧ p = topContactAngle (s k) := by
  rw [attachCenter_eq_core]
  constructor
  · intro h
    obtain ⟨t,ht⟩ | ⟨t,ht⟩ := circle_two_halves (FiniteOuterCoordinates.circleCoordinate (c k) z)
    · rw [ht,coreCircle_first_half] at h
      have he : (⟨k,TwoKinkGeneratorTubes.oldLocalCore (s k) t⟩ :
          Σ j, GlobalSelfPlumbing.LocalPatch (s j)) = ⟨l,torusPatch (s l) p⟩ :=
        (FiniteKinkPlumbing.isClosedEmbedding_localsInclusion s).injective h
      have hkl : k = l := congrArg Sigma.fst he
      subst l
      have he' := eq_of_heq (Sigma.mk.inj he).2
      have hread := congrArg (KinkyPlumbing.closedRealization (s k) (by norm_num :
        normalRadius ≤ portRadius)) he'
      rw [localCore_read,torusPatch_realization] at hread
      obtain ⟨hT,hP⟩ := (topGenerator_coordinates_unique (s k) t p).mp hread
      subst t
      exact ⟨rfl,(FiniteOuterCoordinates.circleCoordinate (c k)).injective
        (ht.trans ((FiniteOuterCoordinates.circleCoordinate (c k)).apply_symm_apply _).symm),hP⟩
    · rw [ht,coreCircle_second_half] at h
      exact False.elim (row3Rim_not_blockOutside s l p.1 p.2 ⟨_,h⟩)
  · rintro ⟨rfl,rfl,rfl⟩
    rw [show FiniteOuterCoordinates.circleCoordinate (c k) (topGeneratorMark s c k) =
      ((((topContactTime (s k) : ℝ) / 2 : ℝ)) : loopCircle) from
        (FiniteOuterCoordinates.circleCoordinate (c k)).apply_symm_apply _,coreCircle_first_half]
    apply congrArg (FiniteKinkPlumbing.localInclusion s k)
    apply (KinkyPlumbing.closedPlumbingHomeomorph (s k) (by norm_num :
      normalRadius ≤ portRadius)).injective
    apply Subtype.ext
    change KinkyPlumbing.closedRealization _ _ _ = KinkyPlumbing.closedRealization _ _ _
    rw [localCore_read,torusPatch_realization]
    exact (topGenerator_coordinates_unique _ _ _).2 ⟨rfl,rfl⟩

end Poincare4D.Row34R31
