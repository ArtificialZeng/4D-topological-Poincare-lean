import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Proper.ProperCoreExtension
import Mathlib.Topology.TietzeExtension
import Submission.P4D.DifferentialGeometry.Topology.ClosedBall.Retraction
import Mathlib.Topology.Homotopy.Affine

noncomputable section

/-!
TARGET: proper homotopy equivalence of the original puncture with Euclidean4.
This file constructs the two actual compact-core maps with their prescribed
S3 boundary, using Tietze and the already proved exact chart-sphere filling.
The core inverse homotopy relative to S3 is not silently inferred from
ordinary contractibility.
-/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ProperCoreExtension
open Set Metric Topology DifferentialGeometry.Topology
open scoped ContinuousMap
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace Euclidean4 M]

/-- The standard boundary sphere as a map to the standard four-disk. -/
def sphereInDisk : C(sphere (0 : Euclidean4) 1, Disk 4) :=
  ⟨fun b => ⟨b, sphere_subset_closedBall b.property⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The actual chart sphere is a closed embedding into the actual core. -/
theorem isClosedEmbedding_sphereInCore (d : Disk 4 → M) (hd : isChartDisk d) :
    IsClosedEmbedding (PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding) := by
  apply (PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding).continuous.isClosedEmbedding
  intro x y he
  apply Subtype.ext
  have hdxy := hd.injective (congrArg Subtype.val he)
  exact congrArg (fun z : Disk 4 => (z : Euclidean4)) hdxy

/-- A map from the actual compact core to the standard disk which is exactly
the specified coordinate identification on its boundary sphere. -/
theorem exists_core_to_disk (h : M ≃ₕ Sphere4) (d : Disk 4 → M)
    (hd : isChartDisk d) :
    ∃ f : C(Core d, Disk 4), ∀ b,
      f (PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding b) =
        sphereInDisk b := by
  let : CompactSpace (Core d) := isCompact_iff_compactSpace.mp (isCompact_core h d hd)
  let : TietzeExtension.{u, 0} Euclidean4 :=
    TietzeExtension.of_homeo (PiLp.homeomorph 2 (fun _ : Fin 4 => ℝ))
  let j : C(sphere (0 : Euclidean4) 1, Core d) :=
    PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding
  let v : C(sphere (0 : Euclidean4) 1, Euclidean4) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨g, hg⟩ := v.exists_extension (show IsClosedEmbedding j from isClosedEmbedding_sphereInCore d hd)
  let f := (ClosedBall.retraction (0 : Euclidean4) (by norm_num : (0 : ℝ) ≤ 1)).comp g
  refine ⟨f, ?_⟩
  intro b
  have he : g (j b) = (b : Euclidean4) := congrArg (fun k => k b) hg
  change ClosedBall.retraction (0 : Euclidean4) (by norm_num : (0 : ℝ) ≤ 1) (g (j b)) = sphereInDisk b
  rw [he]
  exact ClosedBall.retraction_coe (0 : Euclidean4) (by norm_num) (sphereInDisk b)

/-- Both actual core maps have the same prescribed boundary. This theorem
does not claim that their inverse homotopies fix that boundary. -/
theorem exists_core_boundary_maps (h : M ≃ₕ Sphere4) (d : Disk 4 → M)
    (hd : isChartDisk d) :
    ∃ (f : C(Core d, Disk 4)) (g : C(Disk 4, Core d)),
      (∀ b, f (PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding b) =
        sphereInDisk b) ∧
      (∀ b, g (sphereInDisk b) =
        PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding b) := by
  obtain ⟨f, hf⟩ := exists_core_to_disk h d hd
  obtain ⟨g, hg⟩ := PunctureCoreRetraction.exists_chartDisk_extension h d hd
  exact ⟨f, g, hf, hg⟩

/-- The disk-side inverse homotopy really is relative to the common sphere.
It uses the affine homotopy in Euclidean space followed by the proved disk
retraction, and fixes the boundary at every time. -/
theorem disk_inverse_homotopicRel (d : Disk 4 → M) (hd : isChartDisk d)
    (f : C(Core d, Disk 4)) (g : C(Disk 4, Core d))
    (hf : ∀ b, f (PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding b) =
      sphereInDisk b)
    (hg : ∀ b, g (sphereInDisk b) =
      PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding b) :
    (f.comp g).HomotopicRel (ContinuousMap.id (Disk 4)) (range sphereInDisk) := by
  let v : C(Disk 4, Euclidean4) := ⟨Subtype.val, continuous_subtype_val⟩
  let A := ContinuousMap.Homotopy.affine (v.comp (f.comp g)) v
  let R := ClosedBall.retraction (0 : Euclidean4) (by norm_num : (0 : ℝ) ≤ 1)
  refine ⟨{ toFun := fun z => R (A z)
            continuous_toFun := R.continuous.comp A.continuous
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro x
    rw [A.apply_zero]
    exact ClosedBall.retraction_coe (0 : Euclidean4) _ (f (g x))
  · intro x
    rw [A.apply_one]
    exact ClosedBall.retraction_coe (0 : Euclidean4) _ x
  · rintro t x ⟨b, rfl⟩
    have hfg : f (g (sphereInDisk b)) = sphereInDisk b := by rw [hg, hf]
    change R (AffineMap.lineMap (f (g (sphereInDisk b)) : Euclidean4)
      (sphereInDisk b : Euclidean4) (t : ℝ)) = f (g (sphereInDisk b))
    rw [hfg]
    simpa only [AffineMap.lineMap_same, AffineMap.const_apply] using
      (ClosedBall.retraction_coe (0 : Euclidean4) (by norm_num) (sphereInDisk b))

/-- Ordinary core-side inverse homotopy follows from the derived contraction.
The stronger boundary-relative version is deliberately not claimed. -/
theorem core_inverse_homotopic (h : M ≃ₕ Sphere4) (d : Disk 4 → M)
    (hd : isChartDisk d) (f : C(Core d, Disk 4)) (g : C(Disk 4, Core d)) :
    (g.comp f).Homotopic (ContinuousMap.id (Core d)) := by
  let : ContractibleSpace (Core d) :=
    contractibleSpace_compl_chartDisk_of_homotopyEquiv_sphere4 h d hd
  obtain ⟨c, hc⟩ := id_nullhomotopic (Core d)
  have hgf : (g.comp f).Homotopic (ContinuousMap.const _ c) := by
    simpa only [ContinuousMap.id_comp, ContinuousMap.const_comp] using
      hc.comp (ContinuousMap.Homotopic.refl (g.comp f))
  exact hgf.trans hc.symm

/-- A checkpoint under exactly the original manifold hypotheses, for any
specified puncture. All objects, compactness, contractions, maps and stated
homotopies are constructed; no proper equivalence is an input field. -/
theorem actual_core_checkpoint (h : M ≃ₕ Sphere4) (p : M) :
    ∃ (d : Disk 4 → M) (hd : isChartDisk d), d (diskCenter 4) = p ∧
      IsCompact (Core d : Set M) ∧ ContractibleSpace (Core d) ∧
      ∃ (f : C(Core d, Disk 4)) (g : C(Disk 4, Core d)),
        (∀ b, f (PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding b) =
          sphereInDisk b) ∧
        (∀ b, g (sphereInDisk b) =
          PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding b) ∧
        (f.comp g).HomotopicRel (ContinuousMap.id (Disk 4)) (range sphereInDisk) ∧
        (g.comp f).Homotopic (ContinuousMap.id (Core d)) := by
  obtain ⟨d, hd, hdp⟩ := exists_chartDisk_centered p
  obtain ⟨f, g, hf, hg⟩ := exists_core_boundary_maps h d hd
  exact ⟨d, hd, hdp, isCompact_core h d hd,
    contractibleSpace_compl_chartDisk_of_homotopyEquiv_sphere4 h d hd,
    f, g, hf, hg, disk_inverse_homotopicRel d hd f g hf hg,
    core_inverse_homotopic h d hd f g⟩

end Poincare4D.ProperCoreExtension
