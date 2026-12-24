import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.AlphaConjugatedFamily
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.CylinderCentralAgreement

noncomputable section

/-! The actual whole-torus family produced from the original small four-cube
embeddings, retaining literal central agreement after the native covering. -/

noncomputable section
set_option autoImplicit false

namespace EdwardsKirbyPeriodization
open Set Topology Function
open scoped ContinuousMap

local instance : Fact (0 < (8 : ℝ)) := ⟨by norm_num⟩

/-- The original period-eight covering in first-coordinate/tail coordinates. -/
def originalProductCover : C(AlphaFourSpace, FullTorus 3) :=
  ⟨fun x => ((x 0 : PeriodCircle), fun i => (x i.succ : PeriodCircle)),
    ((AddCircle.continuous_mk' (8 : ℝ)).comp (continuous_apply 0)).prodMk
      (continuous_pi fun i => (AddCircle.continuous_mk' (8 : ℝ)).comp
        (continuous_apply i.succ))⟩

private def originalCentralShort (x : alphaCube 2) :
    CylinderOrbitFibers.Short × TorusBase 3 :=
  (⟨x.1 0, by
    have hx := abs_le.mp (x.property 0)
    constructor <;> linarith⟩, fun i => (x.1 i.succ : PeriodCircle))

private def originalCentralInThree (x : alphaCube 2) : alphaCube 3 :=
  ⟨x.1, fun i => (x.property i).trans (by norm_num)⟩

private theorem originalCentralCylinder_eq (x : alphaCube 2) :
    alphaCylinderCube (CylinderOrbitFibers.toLong (originalCentralShort x)) =
      alphaCubeTwoInFour x := by
  apply Subtype.ext
  change alphaFour (alphaFourCentralInput (originalCentralInThree x)) = x.1
  exact alphaFour_central (originalCentralInThree x)

private def originalCentralImage (h : alphaEmbeddingNeighborhood)
    (x : alphaCube 2) : alphaCube 3 :=
  ⟨h.1.1 (alphaCubeTwoInFour x),
    fun i => (alphaEmbeddingNeighborhood_central_image h x i).le⟩

/-- The actual inverse-alpha coordinate of the central original image is
the native coordinate itself, using the independently produced cube margin. -/
theorem alphaConjugatedSource_central (h : alphaEmbeddingNeighborhood)
    (x : alphaCube 2) :
    alphaConjugatedSource
        (h, CylinderOrbitFibers.toLong (originalCentralShort x)) =
      alphaFourCentralInput (originalCentralImage h x) := by
  apply injective_alphaFour
  rw [alphaConjugatedSource_formula, originalCentralCylinder_eq, alphaFour_central]
  rfl

/-- No torus family is an input: this is the homeomorphism produced from
the original embedding through the actual alpha-conjugate and cylinder paste. -/
def originalTorusHomeomorph (h : alphaEmbeddingNeighborhood) :
    FullTorus 3 ≃ₜ FullTorus 3 :=
  cylinderTorusHomeomorph 3 alphaConjugatedFamily injective_alphaConjugatedFamily
    (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num)
    alphaConjugatedFamily_height_bound h

theorem continuous_originalTorusHomeomorph :
    Continuous (fun p : alphaEmbeddingNeighborhood × FullTorus 3 =>
      originalTorusHomeomorph p.1 p.2) :=
  (cylinderTorusMap 3 alphaConjugatedFamily injective_alphaConjugatedFamily
    (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num)
    alphaConjugatedFamily_height_bound).continuous

theorem continuous_originalTorusHomeomorph_symm :
    Continuous (fun p : alphaEmbeddingNeighborhood × FullTorus 3 =>
      (originalTorusHomeomorph p.1).symm p.2) := by
  have hc := (cylinderTorusInverse 3 alphaConjugatedFamily injective_alphaConjugatedFamily
    (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num)
    alphaConjugatedFamily_height_bound).continuous
  apply hc.congr
  intro p
  exact cylinderTorusInverse_eq_symm 3 alphaConjugatedFamily
    injective_alphaConjugatedFamily (by norm_num : (0 : ℝ) < 1 / 100)
    (by norm_num) alphaConjugatedFamily_height_bound p.1 p.2

@[simp] theorem originalTorusHomeomorph_inclusion :
    originalTorusHomeomorph alphaInclusionParameter = Homeomorph.refl (FullTorus 3) :=
  cylinderTorusHomeomorph_eq_refl_at 3 alphaConjugatedFamily
    injective_alphaConjugatedFamily (by norm_num : (0 : ℝ) < 1 / 100)
    (by norm_num) alphaConjugatedFamily_height_bound alphaInclusionParameter
    alphaConjugatedFamily_inclusion

/-- Literal agreement on the whole original two-cube, after the actual native
covering. There is no assumed lifted map or assumed central-agreement input. -/
theorem originalTorusHomeomorph_central (h : alphaEmbeddingNeighborhood)
    (x : alphaCube 2) :
    originalTorusHomeomorph h (originalProductCover x.1) =
      originalProductCover (h.1.1 (alphaCubeTwoInFour x)) := by
  have he := cylinderTorusHomeomorph_central 3 alphaConjugatedFamily
    injective_alphaConjugatedFamily (by norm_num : (0 : ℝ) < 1 / 100)
    (by norm_num) alphaConjugatedFamily_height_bound h (originalCentralShort x)
    (abs_le.mp (x.property 0)).1
  change originalTorusHomeomorph h (originalProductCover x.1) = _ at he
  rw [he]
  change circleProjection
    (((alphaConjugatedSource (h, CylinderOrbitFibers.toLong (originalCentralShort x))).1 : ℝ),
      (alphaConjugatedSource (h, CylinderOrbitFibers.toLong (originalCentralShort x))).2) = _
  rw [alphaConjugatedSource_central]
  rfl

end EdwardsKirbyPeriodization
