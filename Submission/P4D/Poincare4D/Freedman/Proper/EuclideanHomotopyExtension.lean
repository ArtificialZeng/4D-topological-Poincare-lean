import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Proper.CrossCompositions

noncomputable section

/-! Uniform proper extension of the proved disk-side relative homotopy
across the full Euclidean exterior. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ProperRecognition
open Set Metric Topology DifferentialGeometry.Topology
open ProperCoreExtension
open scoped ContinuousMap

/-- Extend a disk family fixed on the entire sphere by the identity outside
the disk. Properness is of I × Euclidean4 → Euclidean4, uniformly in time. -/
theorem exists_proper_euclidean_extension
    (H : C(unitInterval × Disk 4, Disk 4))
    (hb : ∀ t b, H (t, sphereInDisk b) = sphereInDisk b) :
    ∃ E : C(unitInterval × Euclidean4, Euclidean4), IsProperMap E ∧
      (∀ t (x : Disk 4), E (t, x.val) = (H (t, x) : Euclidean4)) ∧
      (∀ t (x : Exterior), E (t, x.val) = x.val) := by
  let A : Set (unitInterval × Euclidean4) := {z | z.2 ∈ closedBall (0 : Euclidean4) 1}
  let B : Set (unitInterval × Euclidean4) := {z | z.2 ∈ Exterior}
  let hc : C(A, Euclidean4) :=
    ⟨fun z => (H (z.val.1, ⟨z.val.2, z.property⟩) : Euclidean4), by fun_prop⟩
  let ht : C(B, Euclidean4) := ⟨fun z => z.val.2, by fun_prop⟩
  have hmeet (z : unitInterval × Euclidean4) (ha : z ∈ A) (hb' : z ∈ B) :
      hc ⟨z, ha⟩ = ht ⟨z, hb'⟩ := by
    have hn : ‖z.2‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp ha) hb'
    let b : sphere (0 : Euclidean4) 1 := ⟨z.2, mem_sphere_zero_iff_norm.mpr hn⟩
    exact congrArg Subtype.val (hb z.1 b)
  have hcov : A ∪ B = univ := by
    apply eq_univ_of_forall
    intro z
    rcases le_total ‖z.2‖ 1 with hz | hz
    · exact Or.inl (mem_closedBall_zero_iff.mpr hz)
    · exact Or.inr hz
  obtain ⟨E, hEc, hEt⟩ := exists_paste_closed A B
    (isClosed_closedBall.preimage continuous_snd)
    (isClosed_exterior.preimage continuous_snd) hcov hc ht hmeet
  have hc' : ∀ t (x : Disk 4), E (t, x.val) = (H (t, x) : Euclidean4) :=
    fun t x => hEc ⟨(t, x.val), x.property⟩
  have ht' : ∀ t (x : Exterior), E (t, x.val) = x.val :=
    fun t x => hEt ⟨(t, x.val), x.property⟩
  refine ⟨E, ?_, hc', ht'⟩
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨E.continuous, ?_⟩
  intro K hK
  apply (isCompact_univ.prod (hK.union (isCompact_closedBall (0 : Euclidean4) 1))).of_isClosed_subset
    (hK.isClosed.preimage E.continuous)
  intro z hz
  refine ⟨mem_univ _, ?_⟩
  by_cases hx : z.2 ∈ closedBall (0 : Euclidean4) 1
  · exact Or.inr hx
  · have he : z.2 ∈ Exterior := le_of_lt (lt_of_not_ge
      (fun hnorm => hx (mem_closedBall_zero_iff.mpr hnorm)))
    apply Or.inl
    change E (z.1, z.2) ∈ K at hz
    rw [ht' z.1 ⟨z.2, he⟩] at hz
    exact hz

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace Euclidean4 M]

/-- The disk-side relative inverse homotopy extends to the exact composition
F ∘ G, with full-cylinder properness and the full exterior fixed. -/
theorem exists_euclidean_inverse_homotopy (d : Disk 4 → M) (hd : isChartDisk d)
    (f : C(Core d, Disk 4)) (g : C(Disk 4, Core d))
    (hf : ∀ b, f (PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding b) =
      sphereInDisk b)
    (hg : ∀ b, g (sphereInDisk b) =
      PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding b)
    (F : C(Puncture d, Euclidean4)) (G : C(Euclidean4, Puncture d))
    (hball : ∀ x : Disk 4, F (G x.val) = (f (g x) : Euclidean4))
    (hext : ∀ x : Exterior, F (G x.val) = x.val) :
    ∃ H : (F.comp G).Homotopy (ContinuousMap.id Euclidean4), IsProperMap H ∧
      ∀ t (x : Exterior), H (t, x.val) = x.val := by
  obtain ⟨D⟩ := disk_inverse_homotopicRel d hd f g hf hg
  have hb : ∀ t b, D (t, sphereInDisk b) = sphereInDisk b :=
    fun t b => D.eq_snd t (mem_range_self b)
  obtain ⟨E, hp, hc, ht⟩ := exists_proper_euclidean_extension D.toContinuousMap hb
  refine ⟨{ toContinuousMap := E, map_zero_left := ?_, map_one_left := ?_ }, hp, ht⟩
  · intro x
    by_cases hx : x ∈ closedBall (0 : Euclidean4) 1
    · exact ((hc 0 ⟨x, hx⟩).trans (congrArg Subtype.val (D.apply_zero ⟨x, hx⟩))).trans
        (hball ⟨x, hx⟩).symm
    · have he : x ∈ Exterior := le_of_lt (lt_of_not_ge
        (fun hn => hx (mem_closedBall_zero_iff.mpr hn)))
      exact (ht 0 ⟨x, he⟩).trans (hext ⟨x, he⟩).symm
  · intro x
    by_cases hx : x ∈ closedBall (0 : Euclidean4) 1
    · exact (hc 1 ⟨x, hx⟩).trans (congrArg Subtype.val (D.apply_one ⟨x, hx⟩))
    · have he : x ∈ Exterior := le_of_lt (lt_of_not_ge
        (fun hn => hx (mem_closedBall_zero_iff.mpr hn)))
      exact ht 1 ⟨x, he⟩

end Poincare4D.ProperRecognition
