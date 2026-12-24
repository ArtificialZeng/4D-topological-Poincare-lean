import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Proper.EuclideanHomotopyExtension

noncomputable section

/-! Actual proper equivalence assembly. The sole geometric input in the
conditional assembly is the boundary-relative core inverse homotopy; a
separate final consumer obtains it from the checked actual collar argument. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ProperRecognition
open Set Metric Topology DifferentialGeometry.Topology
open ProperCoreExtension
open scoped ContinuousMap
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace Euclidean4 M]

/-- Extend the genuine relative core inverse to the exact puncture-side
composition G ∘ F. Properness covers all of I × P. -/
theorem exists_puncture_inverse_homotopy (h : M ≃ₕ Sphere4)
    (d : Disk 4 → M) (hd : isChartDisk d)
    (f : C(Core d, Disk 4)) (g : C(Disk 4, Core d))
    (L : (g.comp f).HomotopyRel (ContinuousMap.id (Core d))
      (range (PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding)))
    (F : C(Puncture d, Euclidean4)) (G : C(Euclidean4, Puncture d))
    (hcore : ∀ x : Core d, G (F (coreInPuncture d x)) = coreInPuncture d (g (f x)))
    (htail : ∀ x : Tail d, G (F x.val) = x.val) :
    ∃ H : (G.comp F).Homotopy (ContinuousMap.id (Puncture d)), IsProperMap H ∧
      ∀ t (x : Tail d), H (t, x.val) = x.val := by
  have hb : ∀ t b, L (t, PunctureCoreRetraction.diskSphereInOutside d
      hd.isClosedEmbedding b) =
        PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding b :=
    fun t b => L.eq_snd t (mem_range_self b)
  obtain ⟨E, hp, hc, ht⟩ := exists_proper_extension_family h d hd L.toContinuousMap hb
  refine ⟨{ toContinuousMap := E, map_zero_left := ?_, map_one_left := ?_ }, hp, ?_⟩
  · intro x
    by_cases hx : x.val ∈ Core d
    · let c : Core d := ⟨x.val, hx⟩
      have he : coreInPuncture d c = x := Subtype.ext rfl
      calc E (0, x) = E (0, coreInPuncture d c) := congrArg (fun y => E (0, y)) he.symm
           _ = coreInPuncture d (L (0, c)) := hc 0 c
           _ = coreInPuncture d (g (f c)) := congrArg (coreInPuncture d) (L.apply_zero c)
           _ = G (F x) := (hcore c).symm.trans (congrArg (fun y => G (F y)) he)
    · have ha : x.val ∈ range d := image_subset_range _ _ (not_not.mp hx)
      exact (ht 0 x ha).trans (htail ⟨x, ha⟩).symm
  · intro x
    by_cases hx : x.val ∈ Core d
    · let c : Core d := ⟨x.val, hx⟩
      have he : coreInPuncture d c = x := Subtype.ext rfl
      calc E (1, x) = E (1, coreInPuncture d c) := congrArg (fun y => E (1, y)) he.symm
           _ = coreInPuncture d (L (1, c)) := hc 1 c
           _ = coreInPuncture d c := congrArg (coreInPuncture d) (L.apply_one c)
           _ = x := he
    · exact ht 1 x (image_subset_range _ _ (not_not.mp hx))
  · intro t x
    exact ht t x.val x.property

/-- Conditional assembly with exactly the remaining relative core homotopy
as input. All cross-space maps, properness proofs and whole-cylinder inverse
homotopies are constructed here; no proper-equivalence field is assumed. -/
theorem exists_proper_equivalence_of_relative_core (h : M ≃ₕ Sphere4)
    (d : Disk 4 → M) (hd : isChartDisk d)
    (f : C(Core d, Disk 4)) (g : C(Disk 4, Core d))
    (hf : ∀ b, f (PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding b) =
      sphereInDisk b)
    (hg : ∀ b, g (sphereInDisk b) =
      PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding b)
    (L : (g.comp f).HomotopyRel (ContinuousMap.id (Core d))
      (range (PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding))) :
    ∃ (F : C(Puncture d, Euclidean4)) (G : C(Euclidean4, Puncture d)),
      IsProperMap F ∧ IsProperMap G ∧
      ∃ (H : (G.comp F).Homotopy (ContinuousMap.id (Puncture d)))
        (K : (F.comp G).Homotopy (ContinuousMap.id Euclidean4)),
        IsProperMap H ∧ IsProperMap K := by
  obtain ⟨F, G, hF, hG, _, _, _, _, hc, ht, hb, he⟩ :=
    exists_proper_cross_maps h d hd f g hf hg
  obtain ⟨H, hH, _⟩ := exists_puncture_inverse_homotopy h d hd f g L F G hc ht
  obtain ⟨K, hK, _⟩ := exists_euclidean_inverse_homotopy d hd f g hf hg F G hb he
  exact ⟨F, G, hF, hG, H, K, hH, hK⟩

end Poincare4D.ProperRecognition
