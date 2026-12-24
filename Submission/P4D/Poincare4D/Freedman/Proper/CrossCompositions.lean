import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Proper.CrossSpaceMaps

noncomputable section

/-! Exact compositions on the real core and on both full closed tails. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ProperRecognition
open Set Metric Topology DifferentialGeometry.Topology
open ProperCoreExtension
open scoped ContinuousMap
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace Euclidean4 M]

/-- All four composition formulas follow from the exact core/tail gluing
formulas and native radial-inversion involutivity. -/
theorem cross_compositions (d : Disk 4 → M) (hd : isChartDisk d)
    (f : C(Core d, Disk 4)) (g : C(Disk 4, Core d))
    (F : C(Puncture d, Euclidean4)) (G : C(Euclidean4, Puncture d))
    (hFc : ∀ x : Core d, F (coreInPuncture d x) = (f x : Euclidean4))
    (hFt : ∀ x : Tail d, F x.val = (tailEquiv d hd x : Euclidean4))
    (hGc : ∀ x : Disk 4, G (x : Euclidean4) = coreInPuncture d (g x))
    (hGt : ∀ x : Exterior, G x.val = ((tailEquiv d hd).symm x).val) :
    (∀ x : Core d, G (F (coreInPuncture d x)) = coreInPuncture d (g (f x))) ∧
    (∀ x : Tail d, G (F x.val) = x.val) ∧
    (∀ x : Disk 4, F (G (x : Euclidean4)) = (f (g x) : Euclidean4)) ∧
    (∀ x : Exterior, F (G x.val) = x.val) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    rw [hFc, hGc]
  · intro x
    rw [hFt, hGt]
    exact congrArg Subtype.val ((tailEquiv d hd).symm_apply_apply x)
  · intro x
    rw [hGc, hFc]
  · intro x
    rw [hGt, hFt]
    exact congrArg Subtype.val ((tailEquiv d hd).apply_symm_apply x)

/-- Construct both genuine proper maps, with the prescribed formulas and
all exact composition identities, from the already proved core maps. -/
theorem exists_proper_cross_maps (h : M ≃ₕ Sphere4) (d : Disk 4 → M)
    (hd : isChartDisk d) (f : C(Core d, Disk 4)) (g : C(Disk 4, Core d))
    (hf : ∀ b, f (PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding b) =
      sphereInDisk b)
    (hg : ∀ b, g (sphereInDisk b) =
      PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding b) :
    ∃ (F : C(Puncture d, Euclidean4)) (G : C(Euclidean4, Puncture d)),
      IsProperMap F ∧ IsProperMap G ∧
      (∀ x : Core d, F (coreInPuncture d x) = (f x : Euclidean4)) ∧
      (∀ x : Tail d, F x.val = (tailEquiv d hd x : Euclidean4)) ∧
      (∀ x : Disk 4, G (x : Euclidean4) = coreInPuncture d (g x)) ∧
      (∀ x : Exterior, G x.val = ((tailEquiv d hd).symm x).val) ∧
      (∀ x : Core d, G (F (coreInPuncture d x)) = coreInPuncture d (g (f x))) ∧
      (∀ x : Tail d, G (F x.val) = x.val) ∧
      (∀ x : Disk 4, F (G (x : Euclidean4)) = (f (g x) : Euclidean4)) ∧
      (∀ x : Exterior, F (G x.val) = x.val) := by
  obtain ⟨F, hFc, hFt⟩ := exists_puncture_to_euclidean d hd f hf
  obtain ⟨G, hGc, hGt⟩ := exists_euclidean_to_puncture d hd g hg
  obtain ⟨hc, ht, hb, he⟩ := cross_compositions d hd f g F G hFc hFt hGc hGt
  exact ⟨F, G, proper_puncture_to_euclidean h d hd F hFt,
    proper_euclidean_to_puncture d hd G hGt, hFc, hFt, hGc, hGt, hc, ht, hb, he⟩

end Poincare4D.ProperRecognition
