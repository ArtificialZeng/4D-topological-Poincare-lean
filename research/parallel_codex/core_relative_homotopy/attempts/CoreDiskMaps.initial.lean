import Poincare4D.PunctureContractibility
import DifferentialGeometry.Topology.ClosedBall.Retraction
import Mathlib.Topology.TietzeExtension

/-!
Actual maps of the compact chart-disk exterior and the standard disk, preserving
the complete specified boundary. The standard-disk inverse homotopy is relative
to that boundary. The core inverse homotopy is NOT yet claimed relative: that
separate obligation is needed before attaching the infinite collar.
Consumer: the original-puncture proper-homotopy construction in the sibling
proper_recognition worker. No recognition or relative extension is assumed.
-/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CoreRelativeHomotopy
open Set Metric Topology ContinuousMap DifferentialGeometry.Topology
open PunctureCoreRetraction PunctureRadialCore
universe u

def sphereToDisk : C(sphere (0 : Euclidean4) 1, Disk 4) :=
  ⟨fun a => ⟨a.val, sphere_subset_closedBall a.property⟩,
    continuous_subtype_val.subtype_mk _⟩

variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]

/-- Tietze extension followed by the actual closed-ball retraction gives the
reverse core map with every boundary parameter fixed. -/
theorem exists_core_to_disk (h : M ≃ₕ Sphere4) (d : Disk 4 → M)
    (hd : isChartDisk d) :
    ∃ f : C(Core d, Disk 4),
      ∀ a, f (diskSphereInOutside d hd.isClosedEmbedding a) = sphereToDisk a := by
  letI : CompactSpace M := compactSpace_of_homotopyEquiv_sphere4 h
  have hc : IsClosed (Core d) := hd.isOpen_image_diskInterior.isClosed_compl
  letI : CompactSpace (Core d) := isCompact_iff_compactSpace.mp hc.isCompact
  letI : TietzeExtension.{u, 0} Euclidean4 :=
    TietzeExtension.of_homeo (PiLp.homeomorph 2 (fun _ : Fin 4 => ℝ))
  let j := diskSphereInOutside d hd.isClosedEmbedding
  have hj : Function.Injective j := by
    intro a b hab
    apply Subtype.ext
    exact congrArg Subtype.val (hd.injective (congrArg Subtype.val hab))
  let v : C(sphere (0 : Euclidean4) 1, Euclidean4) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨F, hF⟩ := v.exists_extension' (j.continuous.isClosedEmbedding hj)
  let r : C(Euclidean4, Disk 4) := ClosedBall.retraction 0 (by norm_num : (0 : ℝ) ≤ 1)
  refine ⟨r.comp F, ?_⟩
  intro a
  change r (F (j a)) = sphereToDisk a
  rw [show F (j a) = a.val from congrFun hF a]
  exact ClosedBall.retraction_coe 0 (by norm_num) (sphereToDisk a)

/-- Straight interpolation in the convex standard disk fixes every point
where its two endpoints agree. This is used immediately by the core maps. -/
def diskHomotopyRel {X : Type*} [TopologicalSpace X]
    (f g : C(X, Disk 4)) (A : Set X) (hfg : EqOn f g A) : f.HomotopyRel g A where
  toFun p := ⟨(1 - (p.1 : ℝ)) • (f p.2 : Euclidean4) +
      (p.1 : ℝ) • (g p.2 : Euclidean4),
    (convex_closedBall (0 : Euclidean4) 1) (f p.2).property (g p.2).property
      (sub_nonneg.mpr p.1.property.2) p.1.property.1 (by ring)⟩
  continuous_toFun := by fun_prop
  map_zero_left x := by apply Subtype.ext; simp
  map_one_left x := by apply Subtype.ext; simp
  prop' t x hx := by
    apply Subtype.ext
    change (1 - (t : ℝ)) • (f x : Euclidean4) + (t : ℝ) • (g x : Euclidean4) = _
    rw [hfg hx, ← add_smul]
    simp

/-- Both maps are constructed under exactly the original manifold/homotopy
sphere assumptions. Only the disk-side inverse homotopy is boundary-relative.
The missing core-side RELATIVE homotopy is not hidden in this result. -/
theorem exists_boundary_preserving_core_disk_maps (h : M ≃ₕ Sphere4)
    (d : Disk 4 → M) (hd : isChartDisk d) :
    ∃ (f : C(Core d, Disk 4)) (g : C(Disk 4, Core d)),
      (∀ a, f (diskSphereInOutside d hd.isClosedEmbedding a) = sphereToDisk a) ∧
      (∀ a, g (sphereToDisk a) = diskSphereInOutside d hd.isClosedEmbedding a) ∧
      (f.comp g).HomotopicRel (ContinuousMap.id (Disk 4)) (range sphereToDisk) ∧
      (g.comp f).Homotopic (ContinuousMap.id (Core d)) := by
  obtain ⟨f, hf⟩ := exists_core_to_disk h d hd
  obtain ⟨g, hg⟩ := exists_chartDisk_extension h d hd
  refine ⟨f, g, hf, hg, ⟨diskHomotopyRel _ _ _ ?_⟩, ?_⟩
  · rintro _ ⟨a, rfl⟩
    change f (g (sphereToDisk a)) = sphereToDisk a
    rw [hg, hf]
  · letI : ContractibleSpace (Core d) :=
      contractibleSpace_compl_chartDisk_of_homotopyEquiv_sphere4 h d hd
    obtain ⟨p, ⟨H⟩⟩ := id_nullhomotopic (Core d)
    exact (H.toHomotopic.comp (Homotopic.refl (g.comp f))).trans H.toHomotopic.symm

end Poincare4D.CoreRelativeHomotopy
