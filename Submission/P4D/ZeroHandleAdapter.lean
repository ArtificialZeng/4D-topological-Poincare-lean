import Submission.P4D.Port436
import Submission.P4D.LocalHandleContract
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.OriginalCubeDeformation

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The actual k0 adapter consumes the accepted original cube deformation.
No absolute extension or Alexander construction is repeated. -/
noncomputable section
set_option autoImplicit false
namespace EdwardsKirbyUniformHandle
open Set Topology Function EdwardsKirbyPeriodization
open scoped ContinuousMap

def zeroSourceCoordinates : alphaCube 4 ≃ₜ Source 0 :=
  Homeomorph.setCongr (by ext v; simp only [alphaCube,sourceSet,radius,side]; simp)

def zeroTargetCoordinates : E4 ≃ₜ Target 0 where
  toFun v := ⟨v,by intro i hi; exact (Nat.not_lt_zero i.val hi).elim⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_id.subtype_mk
    (fun v => by intro i hi; exact (Nat.not_lt_zero i.val hi).elim)
  continuous_invFun := continuous_subtype_val

private def zeroOriginalEmbeddingCoordinates : Emb4 ≃ₜ
    {f : C(alphaCube 4,E4) // embeddingProperty
      (ContinuousMap.subtypeVal (alphaCube 4)) (fun _ => False) (fun _ => False) f} :=
  Homeomorph.subtype (.refl _) (by
    intro f
    change Injective f ↔ Injective f ∧ (∀x,False ↔ False) ∧ (∀x,False → f x = _)
    exact ⟨fun h => ⟨h,fun _ => Iff.rfl,fun _ h => h.elim⟩,And.left⟩)

def zeroEmbeddingCoordinates : Emb4 ≃ₜ Emb 0 :=
  zeroOriginalEmbeddingCoordinates.trans (embeddingCoordinates 0
    zeroSourceCoordinates zeroTargetCoordinates (ContinuousMap.subtypeVal (alphaCube 4))
      (fun _ => False) (fun _ => False)
      (by intro x; simp [attaching,side]) (by intro y; simp [attaching,side])
      (by intro x; apply Subtype.ext; rfl))

theorem zeroEmbeddingCoordinates_inclusion :
    zeroEmbeddingCoordinates alphaEmbeddingInclusion = inclusionEmbedding 0 := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  rfl

/-- Concrete k0 production of the common actual contract. -/
theorem exists_zero_localDeformation : Nonempty (LocalDeformation 0) := by
  obtain ⟨P,hi,_,Ψ,_,hz,hc,hr,hb,_,_⟩ :=
    exists_original_cube_deformation ⊤ (by trivial)
  apply localDeformation_of_native 0 zeroEmbeddingCoordinates alphaEmbeddingInclusion
    zeroEmbeddingCoordinates_inclusion P hi Ψ hz
  · intro e x hx
    apply Subtype.ext
    change (Ψ (e,1)).val (zeroSourceCoordinates.symm x) = x.val
    let y : alphaCube 1 := ⟨x.val,fun i => hx i (by simp [side])⟩
    exact hc e y
  · intro e t x hx
    apply Subtype.ext
    change (Ψ (e,t)).val (zeroSourceCoordinates.symm x) = e.val.val (zeroSourceCoordinates.symm x)
    apply hb e t
    rw [mem_cubeFourSourceBoundary_iff_coordinate]
    change ∃i,|x.val i| = 4
    obtain ⟨i,hi⟩ := hx
    exact ⟨i,by simpa [radius,side] using hi⟩
  · exact hr

end EdwardsKirbyUniformHandle
