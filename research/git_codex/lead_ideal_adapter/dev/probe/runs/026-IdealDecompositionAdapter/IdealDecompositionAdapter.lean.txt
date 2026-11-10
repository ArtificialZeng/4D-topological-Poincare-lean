import IdealRootAdapter
import IdealDecompositionAdapterTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealAdapter
open Set Function
open Poincare4D.ActualSignedRamifiedDesignBridge (BoundarySphere)
open Poincare4D.ActualDepthDesign (rootN)
open Poincare4D.ActualDesignComplement
open Poincare4D.ActualDesignDecomposition
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree)

variable {T : LevelTree}
variable (F : SupportedFamily (BoundarySphere (rootN T)) (BoundarySphere (rootN T)))

theorem adapter_endsA (hF : IsRootAdapter T F) : F.endsA = rootStdEnds T := by
  simp only [SupportedFamily.endsA, hF.source_stages, rootStdEnds]

theorem adapter_endsS (hF : IsRootAdapter T F) : F.endsS = rootIdealEnds T := by
  simp only [SupportedFamily.endsS, hF.target_stages, rootIdealEnds]

theorem root_standard_one_support (T : LevelTree) : rootStdTubes T 1 ⊆ rootSupport T := by
  rw [rootStdTubes_eq]
  exact image_mono (standard_one_support T)

theorem root_ideal_one_support (hF : IsRootAdapter T F) : rootIdealTubes T 1 ⊆ rootSupport T := by
  intro y hy
  by_contra hoff
  have hfix := hF.off_support 1 y hoff
  have hmem : y ∈ F.S 1 := by rw [hF.target_stages]; exact hy
  rw [← F.image 1] at hmem
  obtain ⟨x, hx, he⟩ := hmem
  have hxy : x = y := (F.G 1).injective (he.trans hfix.symm)
  subst x
  rw [hF.source_stages] at hx
  exact hoff (root_standard_one_support T hx)

theorem adapter_exterior_off (hF : IsRootAdapter T F) (x : F.extA) (hx : x.val ∉ rootSupport T) :
    (F.exteriorHomeomorph x).val = x.val := by
  have hesc : x.val ∉ F.A 1 := by
    rw [hF.source_stages]
    exact fun h => hx (root_standard_one_support T h)
  rw [F.exteriorHomeomorph_apply x 1 hesc]
  exact hF.off_support 1 x.val hx

/-- S3 on the literal canonical root relations, with the extra relative clause. -/
theorem decompositionAdapter_holds : decompositionAdapterTarget := by
  intro T
  obtain ⟨_, _, F, hF, _⟩ := treeTubeAdapter_holds T
  have hA := adapter_endsA F hF
  have hS := adapter_endsS F hF
  have h := decompositionHomeomorph_holds F (parent T) (rootStandardTube T) (rootIdealTube T) hF.tubes
  rw [hA, hS] at h
  obtain ⟨h, hext, hp, hp', hpath⟩ := h
  refine ⟨F, hF, h, hext, hp, hp', hpath, ?_⟩
  intro x hx
  have hxA : x ∈ F.extA := by
    intro hm
    have hm1 : x ∈ F.A 1 := mem_iInter.mp hm 1
    rw [hF.source_stages] at hm1
    exact hx (root_standard_one_support T hm1)
  have he := hext ⟨x, hxA⟩
  rw [adapter_exterior_off F hF ⟨x, hxA⟩ hx] at he
  exact he

end Poincare4D.IdealAdapter
