import IdealOneStepAdapterTarget
import IdealTreeAdapterTarget
import IdealDecompositionAdapterTarget
import DesignDecomposition

noncomputable section
set_option autoImplicit false
namespace IndependentReview
open Set Function
open Poincare4D.IdealAdapter
open Poincare4D.ActualDesignOpenCharts
open Poincare4D.IdealDesign
open Poincare4D.BingShrinking.Whitehead (tubeChart stageT)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex)
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters BoundarySphere)
open Poincare4D.ActualDepthDesign (rootN)
open Poincare4D.ActualDesignComplement
open Poincare4D.ActualDesignDecomposition

-- Computational checks only: the raw phase correction has no cutoff or real lift.
def commonPart {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (x : TorusAmbient) :=
  conjH (sign k ^^ true) (tubeChart (twistH (gaugeH (sign k) x)))

example {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (x : TorusAmbient) :
    idealStep sign k x = ((commonPart sign k x).1 + (idealShift : Real.Angle),
      childA k + childC (n := n) • (commonPart sign k x).2) := rfl

example {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (x : TorusAmbient) :
    stepChart sign k x =
      (angleH.symm (childPhase sign k (commonPart sign k x).2 * angleH (commonPart sign k x).1),
      childA k + childC (n := n) • (commonPart sign k x).2) := rfl

def rawCorrection {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (x : TorusAmbient) : TorusAmbient :=
  (angleH.symm (correctionPhase sign k x.2 * angleH x.1), x.2)

theorem raw_factor {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (x : TorusAmbient) :
    stepChart sign k x = rawCorrection sign k (idealStep sign k x) := by
  change (angleH.symm (childPhase sign k (commonPart sign k x).2 * angleH (commonPart sign k x).1),
    childA k + childC (n := n) • (commonPart sign k x).2) =
    (angleH.symm (correctionPhase sign k (childA k + childC (n := n) • (commonPart sign k x).2) *
      angleH ((commonPart sign k x).1 + (idealShift : Real.Angle))),
      childA k + childC (n := n) • (commonPart sign k x).2)
  simp only [correctionPhase, add_sub_cancel_left, smul_smul,
    inv_mul_cancel₀ (childC_ne (n := n)), one_smul, angleH_apply, Real.Angle.toCircle_add]
  congr 2
  simp [mul_assoc, mul_left_comm, mul_comm]

-- Sibling signs cannot affect the IDEAL chart except through sign k.
example {n : ℕ} (s t : Fin n → Bool) (k : Fin n) (h : s k = t k) :
    idealStep s k = idealStep t k := by
  simp only [idealStep, h]

-- Empty path/root sanity; these are not the global bridge target.
example (T : LevelTree) (w : Vertex T 0) : vertexPath T 0 w = [] := rfl
theorem idealTube_zero (T : LevelTree) (w : Vertex T 0) : idealTube T 0 w = univ := by
  ext a
  change toPair a ∈ id '' stageT ↔ a ∈ univ
  rw [image_id]
  exact iff_of_true (show toPair a ∈ stageT from ⟨Set.mem_univ _, a.2.property⟩) (mem_univ a)

example (T : LevelTree) : rootStandardTube T 0 (rootVertex T) = range (rootCoface T) := by
  rfl
example (T : LevelTree) (w : Vertex T 0) : rootIdealTube T 0 w = range (rootCoface T) := by
  rw [rootIdealTube, idealTube_zero, image_univ]

-- Type-level application to the actual generic S3 theorem; no adapter is assumed to exist.
example (T : LevelTree)
    (F : SupportedFamily (BoundarySphere (rootN T)) (BoundarySphere (rootN T)))
    (hF : IsRootAdapter T F) :
    ∃ h : Quot (endRel F.endsA (rootStandardTube T)) ≃ₜ
          Quot (endRel F.endsS (rootIdealTube T)),
      ∀ x : F.extA, h (Quot.mk _ x.val) = Quot.mk _ (F.exteriorHomeomorph x).val := by
  obtain ⟨h, hext, _⟩ := decompositionHomeomorph_holds F (parent T)
    (rootStandardTube T) (rootIdealTube T) hF.tubes
  exact ⟨h, hext⟩

example (T : LevelTree) (F : SupportedFamily Parameters Parameters) (hF : IsParameterAdapter T F) :
    ∃ h : Quot (endRel F.endsA (standardTube T)) ≃ₜ Quot (endRel F.endsS (idealTube T)),
      ∀ x : F.extA, h (Quot.mk _ x.val) = Quot.mk _ (F.exteriorHomeomorph x).val := by
  obtain ⟨h, hext, _⟩ := decompositionHomeomorph_holds F (parent T)
    (standardTube T) (idealTube T) hF.tubes
  exact ⟨h, hext⟩

-- The extra relative quotient clause uses this elementary exterior calculation.
example (T : LevelTree)
    (F : SupportedFamily (BoundarySphere (rootN T)) (BoundarySphere (rootN T)))
    (hF : IsRootAdapter T F) (x : F.extA) (hx : x.val ∉ rootSupport T) :
    (F.exteriorHomeomorph x).val = x.val := by
  obtain ⟨D, hD⟩ := F.exists_escape x
  rw [F.exteriorHomeomorph_apply x D hD]
  exact hF.off_support D x.val hx

example (T : LevelTree)
    (F : SupportedFamily (BoundarySphere (rootN T)) (BoundarySphere (rootN T)))
    (hF : IsRootAdapter T F) : F.endsA = rootStdEnds T := by
  simp only [SupportedFamily.endsA, hF.source_stages, rootStdEnds]
example (T : LevelTree)
    (F : SupportedFamily (BoundarySphere (rootN T)) (BoundarySphere (rootN T)))
    (hF : IsRootAdapter T F) : F.endsS = rootIdealEnds T := by
  simp only [SupportedFamily.endsS, hF.target_stages, rootIdealEnds]

end IndependentReview
