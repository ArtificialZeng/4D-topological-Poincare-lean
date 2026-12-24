import Submission.P4D.Port436
import Submission.P4D.RectangularHandleGeometry

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Coordinate transport of ORIGINAL embedding spaces. This contains no
existence assumption about a deformation. The concrete index adapters supply
these coordinate maps and consume the already proved local theorems. -/
noncomputable section
set_option autoImplicit false
namespace EdwardsKirbyUniformHandle
open Set Topology Function
open scoped ContinuousMap

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]

def embeddingProperty (j : C(S,T)) (aS : S → Prop) (aT : T → Prop) (f : C(S,T)) : Prop :=
  Injective f ∧ (∀x,aT (f x) ↔ aS x) ∧ (∀x,aS x → f x = j x)

theorem embeddingProperty_coordinates (k : Index)
    (s : S ≃ₜ Source k) (t : T ≃ₜ Target k)
    (j : C(S,T)) (aS : S → Prop) (aT : T → Prop)
    (hsa : ∀x,aS x ↔ attaching k (s x).val)
    (hta : ∀y,aT y ↔ attaching k (t y).val)
    (hj : ∀x,t (j x) = inclusion k (s x)) (f : C(S,T)) :
    embeddingProperty j aS aT f ↔
      embeddingProperty (inclusion k) (fun x => attaching k x.val)
        (fun y => attaching k y.val) ((s.arrowCongr t) f) := by
  constructor
  · rintro ⟨hinj,hpre,hfix⟩
    refine ⟨t.injective.comp (hinj.comp s.symm.injective),?_,?_⟩
    · intro x
      change attaching k (t (f (s.symm x))).val ↔ attaching k x.val
      have he := (hta (f (s.symm x))).symm.trans ((hpre (s.symm x)).trans (hsa (s.symm x)))
      simpa only [s.apply_symm_apply] using he
    · intro x hx
      have hs : aS (s.symm x) := (hsa _).mpr (by simpa only [s.apply_symm_apply] using hx)
      change t (f (s.symm x)) = inclusion k x
      rw [hfix _ hs,hj,s.apply_symm_apply]
  · rintro ⟨hinj,hpre,hfix⟩
    refine ⟨?_,?_,?_⟩
    · intro x y he
      apply s.injective
      apply hinj
      change t (f (s.symm (s x))) = t (f (s.symm (s y)))
      simpa only [s.symm_apply_apply] using congrArg t he
    · intro x
      have he := hpre (s x)
      change attaching k (t (f (s.symm (s x)))).val ↔ attaching k (s x).val at he
      rw [s.symm_apply_apply] at he
      exact (hta _).trans (he.trans (hsa x).symm)
    · intro x hx
      apply t.injective
      have he := hfix (s x) ((hsa _).mp hx)
      change t (f (s.symm (s x))) = inclusion k (s x) at he
      rw [s.symm_apply_apply] at he
      exact he.trans (hj x).symm

/-- The actual compact-open homeomorphism of original embedding spaces. -/
def embeddingCoordinates (k : Index)
    (s : S ≃ₜ Source k) (t : T ≃ₜ Target k)
    (j : C(S,T)) (aS : S → Prop) (aT : T → Prop)
    (hsa : ∀x,aS x ↔ attaching k (s x).val)
    (hta : ∀y,aT y ↔ attaching k (t y).val)
    (hj : ∀x,t (j x) = inclusion k (s x)) :
    {f : C(S,T) // embeddingProperty j aS aT f} ≃ₜ Emb k :=
  (s.arrowCongr t).subtype (embeddingProperty_coordinates k s t j aS aT hsa hta hj)

theorem embeddingCoordinates_apply (k : Index)
    (s : S ≃ₜ Source k) (t : T ≃ₜ Target k)
    (j : C(S,T)) (aS : S → Prop) (aT : T → Prop)
    (hsa : ∀x,aS x ↔ attaching k (s x).val)
    (hta : ∀y,aT y ↔ attaching k (t y).val)
    (hj : ∀x,t (j x) = inclusion k (s x))
    (f : {f : C(S,T) // embeddingProperty j aS aT f}) (x : S) :
    (embeddingCoordinates k s t j aS aT hsa hta hj f).val (s x) = t (f.val x) := by
  change t (f.val (s.symm (s x))) = _
  rw [s.symm_apply_apply]

theorem embeddingCoordinates_inclusion (k : Index)
    (s : S ≃ₜ Source k) (t : T ≃ₜ Target k)
    (j : C(S,T)) (aS : S → Prop) (aT : T → Prop)
    (hsa : ∀x,aS x ↔ attaching k (s x).val)
    (hta : ∀y,aT y ↔ attaching k (t y).val)
    (hj : ∀x,t (j x) = inclusion k (s x))
    (hjprop : embeddingProperty j aS aT j) :
    embeddingCoordinates k s t j aS aT hsa hta hj ⟨j,hjprop⟩ = inclusionEmbedding k := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  change t (j (s.symm x)) = inclusion k x
  rw [hj,s.apply_symm_apply]

end EdwardsKirbyUniformHandle
