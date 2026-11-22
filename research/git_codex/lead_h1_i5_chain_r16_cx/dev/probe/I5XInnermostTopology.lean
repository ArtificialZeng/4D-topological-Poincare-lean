import I5XPlanarComponents

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport PlanarJordan

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Choose the actual innermost contour and an open neighborhood of its closed Jordan disk
that meets the original interior level in precisely that contour. -/
theorem planar_innermost_topological_disk {B X : Set (W U)} {N : NeatFrontier U X}
    (D : I5C.TransverseInteriorDisk X N B) (hL : (I5C.interiorMeet X D).Nonempty) :
    ∃ (γ : AddCircle (1 : ℝ) → Disk 2) (F : Disk 2 ≃ₜ Disk 2) (V : Set (Disk 2)),
      Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Disk 2) ∞ γ ∧
      F '' sphere 0 1 = range γ ∧
      IsOpen V ∧ V ⊆ ball 0 1 ∧ F '' closedBall 0 1 ⊆ V ∧
      V ∩ I5C.interiorMeet X D = range γ := by
  classical
  let L := I5C.interiorMeet X D
  let J := (I5C.interiorMeetComps X D : Type)
  let : Finite J := I5C.interiorMeetComps_finite D
  let : Fintype J := Fintype.ofFinite J
  obtain ⟨z, hz⟩ := hL
  let j₀ : J := ⟨connectedComponentIn L z, ⟨z, hz, rfl⟩⟩
  have hFin : (Finset.univ : Finset J).Nonempty := ⟨j₀, Finset.mem_univ _⟩
  choose g hg hr using planar_component_smooth_circle D
  let r := Complex.orthonormalBasisOneI.repr
  let a : Circle ≃ₜ sphere (0 : Disk 2) 1 :=
    r.toHomeomorph.subtype (fun z => by
      change z ∈ sphere (0 : ℂ) 1 ↔ r z ∈ sphere 0 1
      rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, r.norm_map])
  let q : sphere (0 : Disk 2) 1 ≃ₜ AddCircle (1 : ℝ) :=
    a.symm.trans (AddCircle.homeomorphCircle one_ne_zero).symm
  let f : J → sphere (0 : Disk 2) 1 → Disk 2 := fun i => g i ∘ q
  have hf (i : J) (_ : i ∈ (Finset.univ : Finset J)) : Topology.IsEmbedding (f i) :=
    (hg i).isEmbedding.comp q.isEmbedding
  have hRange (i : J) : range (f i) = i.val := by
    dsimp only [f]
    rw [range_comp, q.surjective.range_eq, image_univ, hr]
  have hd : ((Finset.univ : Finset J) : Set J).Pairwise
      (fun i j => Disjoint (range (f i)) (range (f j))) := by
    intro i _ j _ hij
    rw [hRange, hRange]
    exact planar_components_disjoint D hij
  obtain ⟨i, -, F, hF, hball, hclosed, δ, hδ, hclear⟩ :=
    exists_innermost_circle_disk (Finset.univ : Finset J) hFin f hf hd
  have hbdry : F '' sphere (0 : Disk 2) 1 = i.val := by
    rw [← hRange i]
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v,hv⟩, (hF ⟨v,hv⟩).symm⟩
    · rintro ⟨v, rfl⟩
      exact ⟨v.val, v.property, hF v⟩
  have hiL : i.val ⊆ L := by
    obtain ⟨v, hv, hi⟩ := i.property
    rw [hi]
    exact connectedComponentIn_subset L v
  have hCtop : Schoenflies.IsJordanCurve i.val := by
    rw [← hbdry]
    exact isJordanCurve_image_sphere F 0 zero_lt_one
  let id := Homeomorph.refl (Disk 2)
  have hSphere : Schoenflies.IsJordanCurve (sphere (0 : Disk 2) 1) := by
    simpa [id] using isJordanCurve_image_sphere id 0 zero_lt_one
  have hInsideSphere : Schoenflies.inside (sphere (0 : Disk 2) 1) = ball 0 1 := by
    simpa [id] using (image_ball_eq_inside_image_sphere id 0 zero_lt_one).symm
  have hInside : Schoenflies.inside i.val ⊆ ball (0 : Disk 2) 1 := by
    rw [← hInsideSphere]
    apply inside_subset_of_subset_closure_inside (Schoenflies.jordan_curve_theorem hSphere)
      (Schoenflies.jordan_curve_theorem hCtop)
    rw [hInsideSphere]
    exact hiL.trans (inter_subset_left.trans subset_closure)
  have hbox : F '' closedBall (0 : Disk 2) 1 ⊆ ball 0 1 := by
    have hsplit : closedBall (0 : Disk 2) 1 = ball 0 1 ∪ sphere 0 1 := by
      ext w
      simp [mem_sphere_zero_iff_norm, mem_ball_zero_iff, mem_closedBall_zero_iff, le_iff_lt_or_eq]
    rw [hsplit, image_union, hbdry, hball, hRange]
    exact union_subset hInside (hiL.trans inter_subset_left)
  let K := F '' closedBall (0 : Disk 2) 1
  let V := ball (0 : Disk 2) 1 ∩ thickening δ K
  refine ⟨g i, F, V, hg i, hbdry.trans (hr i).symm,
    isOpen_ball.inter isOpen_thickening, inter_subset_left,
    subset_inter hbox (self_subset_thickening hδ _), ?_⟩
  rw [hr i]
  ext w
  constructor
  · rintro ⟨hwV, hwL⟩
    let j : J := ⟨connectedComponentIn L w, ⟨w, hwL, rfl⟩⟩
    have hwj : w ∈ j.val := mem_connectedComponentIn hwL
    by_cases hj : j = i
    · exact hj ▸ hwj
    · have hn := hclear j (Finset.mem_univ _) hj
      exact (disjoint_left.mp hn (thickening_subset_cthickening _ _ hwV.2)
        ((hRange j).symm ▸ hwj)).elim
  · intro hw
    have hwK : w ∈ K := by
      have hwF : w ∈ F '' sphere 0 1 := hbdry.symm ▸ hw
      exact image_mono sphere_subset_closedBall hwF
    exact ⟨⟨hbox hwK, self_subset_thickening hδ _ hwK⟩, hiL hw⟩

end Poincare4D.H1.Handle.I5X
