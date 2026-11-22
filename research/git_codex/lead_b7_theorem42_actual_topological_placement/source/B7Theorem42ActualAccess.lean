import B7Theorem42ActualPlacement
import B7ActualUpperAccess

/-! Based upper access on the identical actual topological placement. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7Theorem42Actual
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (Stage GeometricTower lowerSpine)
open Thm51Rows34 (upperPart SpineComplement)
open Thm51Rows34.R2 (BlockPin ComponentAccess basedUpperImage upperInternalInclusion)
open Row4Design
open B7GraftSource (theorem42Tree)

private def pullbackAccess {A Y X : Type} [TopologicalSpace A] [TopologicalSpace Y] [TopologicalSpace X]
    {f : C(Y,X)} {b : X} (e : A ≃ₜ Y) (W : ComponentAccess f b) :
    ComponentAccess (f.comp ⟨e, e.continuous⟩) b where
  Components := W.Components
  component a := W.component (e a)
  anchor c := e.symm (W.anchor c)
  anchor_component c := by simp [W.anchor_component]
  access a := ((W.access (e a)).map e.symm.continuous).cast rfl (e.symm_apply_apply a).symm
  whisker c := (W.whisker c).cast rfl (congrArg f (e.apply_symm_apply _))
  path_component a d h := W.path_component (e a) (e d) (h.map fun p => p.map e.continuous)

private theorem basedUpperImage_pullback_le {A Y X : Type} [TopologicalSpace A] [TopologicalSpace Y]
    [TopologicalSpace X] {f : C(Y,X)} {b : X} (e : A ≃ₜ Y) (W : ComponentAccess f b) :
    basedUpperImage (pullbackAccess e W) ≤ basedUpperImage W := by
  unfold basedUpperImage
  apply Subgroup.closure_mono
  rintro _ ⟨c, γ, rfl⟩
  let he := (e.apply_symm_apply (W.anchor c)).symm
  let δ := (γ.map e.continuous).cast he he
  refine ⟨c, δ, ?_⟩
  unfold ComponentAccess.loopClass
  congr 2

variable {Q : LevelTree}
variable (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)

/-- The actual upper access uses the same selected charts and half-scale children as the paste. -/
def upperInput : B7UpperAccess.Input Q :=
  ⟨h41, G, pin, (certifiedCollars Q).base, (certifiedCollars Q).seam,
    half Q, half_pos Q, half_lt_one Q⟩

def upperWitness : B7UpperAccess.Witness (upperInput h41 G pin) :=
  B7UpperAccess.actualWitness (upperInput h41 G pin)

theorem actual_upper_image : (actualPlacement h41 G pin).I.into '' upperPart (theorem42Tree h41 G pin) 3 =
    B7UpperAccess.newUpper (upperInput h41 G pin) :=
  (actualPlacement h41 G pin).upper_image

/-- Restriction of the actual placed tower onto its true upper image. -/
def upperHomeomorph : (upperPart (theorem42Tree h41 G pin) 3 : Set (Stage (theorem42Tree h41 G pin) 3)) ≃ₜ
    B7UpperAccess.newUpper (upperInput h41 G pin) := by
  let I := (actualPlacement h41 G pin).I
  let f := fun x : ↥(upperPart (theorem42Tree h41 G pin) 3) => I.into x.val
  have hf : IsEmbedding f := I.embedding.comp IsEmbedding.subtypeVal
  have h : range f = B7UpperAccess.newUpper (upperInput h41 G pin) := by
    rw [← actual_upper_image h41 G pin]
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z.val,z.property,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z,hz⟩,rfl⟩
  exact hf.toHomeomorph.trans (Homeomorph.setCongr h)

theorem upperHomeomorph_apply (x : ↥(upperPart (theorem42Tree h41 G pin) 3)) :
    (upperHomeomorph h41 G pin x).val = (actualPlacement h41 G pin).I.into x.val := rfl

theorem actual_upper_off :
    (actualPlacement h41 G pin).I.into '' upperPart (theorem42Tree h41 G pin) 3 ⊆
      (lowerSpine G.spines 0)ᶜ :=
  (actual_upper_image h41 G pin).symm ▸ (upperWitness h41 G pin).new_off

/-- The based access on the original source upper part, in the original host root-spine complement. -/
def sourceUpperAccess : ComponentAccess
    (upperInternalInclusion (actualPlacement h41 G pin).I G.spines (actual_upper_off h41 G pin))
    (upperWitness h41 G pin).base := by
  have hf : (upperWitness h41 G pin).newMap.comp ⟨upperHomeomorph h41 G pin, (upperHomeomorph h41 G pin).continuous⟩ =
      upperInternalInclusion (actualPlacement h41 G pin).I G.spines (actual_upper_off h41 G pin) := rfl
  exact hf ▸ pullbackAccess (upperHomeomorph h41 G pin) (upperWitness h41 G pin).newAccess

/-- The placed source upper subgroup is contained in the original old upper subgroup. -/
theorem sourceBasedUpperImage_le : basedUpperImage (sourceUpperAccess h41 G pin) ≤
    basedUpperImage (upperWitness h41 G pin).oldAccess := by
  exact (basedUpperImage_pullback_le (upperHomeomorph h41 G pin) (upperWitness h41 G pin).newAccess).trans
    (upperWitness h41 G pin).basedUpperImage_le

end Poincare4D.B7Theorem42Actual
