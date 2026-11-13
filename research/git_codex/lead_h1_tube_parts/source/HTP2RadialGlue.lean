import HTP2RadialSection
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap Classical
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Finite radial assembly. The only input is the precise local-section supplier. -/
theorem htp2_radialField_of_local {X : Set (W U)} {N : NeatFrontier U X}
    (S : HandleSiteR2 X N .attach) (H : HTP2LocalRadial S)
    (G : Set (W U)) (hG : IsOpen G) (hSG : S.disk ⊆ G) : Nonempty (HARadialField S G) := by
  classical
  let K := S.disk
  have hK : IsCompact K := htp2_disk_compact S
  choose O hO hx V hV ht hc using (fun x : K => H x.val x.property)
  have hbump (x : K) : ∃ φ : SmoothBumpFunction nativeModel x.val,
      tsupport (φ : W U → ℝ) ⊆ G ∩ O x := by
    obtain ⟨φ,_,hφ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := nativeModel) x.val).mem_iff.mp
      ((hG.inter (hO x)).mem_nhds ⟨hSG x.property,hx x⟩)
    exact ⟨φ,hφ⟩
  choose φ hφ using hbump
  let B : K → Set (W U) := fun x => interior {y | φ x y = 1}
  have hxB (x : K) : x.val ∈ B x := mem_interior_iff_mem_nhds.mpr (φ x).eventuallyEq_one
  obtain ⟨s,hcover⟩ := hK.elim_finite_subcover B (fun _ => isOpen_interior) (by
    intro y hy
    exact mem_iUnion_of_mem (⟨y,hy⟩ : K) (hxB ⟨y,hy⟩))
  let D : W U → ℝ := fun y => ∑ i ∈ s, φ i y
  have hD : ContMDiff nativeModel 𝓘(ℝ) ∞ D := ContMDiff.sum (fun i _ => (φ i).contMDiff)
  have hD0 (y : W U) : 0 ≤ D y := Finset.sum_nonneg (fun i _ => (φ i).nonneg)
  have hKD : ∀ y ∈ K, 1 ≤ D y := by
    intro y hy
    obtain ⟨i,hi,hiy⟩ := mem_iUnion₂.mp (hcover hy)
    have hφiy : φ i y = 1 :=
      (interior_subset : interior {z : W U | φ i z = 1} ⊆ {z | φ i z = 1}) hiy
    have hle : φ i y ≤ D y := Finset.single_le_sum (fun j _ => (φ j).nonneg) hi
    rwa [hφiy] at hle
  obtain ⟨g,hg,hgD⟩ := hlf_scalar_normalization D hD hD0
  let F : K → (y : W U) → TangentSpace nativeModel y := fun i y => φ i y • V i y
  have hF (i : K) : ContMDiff nativeModel nativeModel.tangent ∞
      (fun y => (⟨y,F i y⟩ : TangentBundle nativeModel (W U))) :=
    (φ i).contMDiff.contMDiffOn.smul_section_of_tsupport (hO i)
      (fun _ hy => (hφ i hy).2) (hV i)
  let Z : (y : W U) → TangentSpace nativeModel y := fun y => g y • ∑ i ∈ s, F i y
  have hZ : ContMDiff nativeModel nativeModel.tangent ∞
      (fun y => (⟨y,Z y⟩ : TangentBundle nativeModel (W U))) :=
    hg.smul_section (ContMDiff.sum_section (fun i _ => hF i))
  have hFh (i : K) (y : W U)
      (hy : y ∈ range (bottom (U : Set P)) ∪ range (top (U : Set P))) :
      haD (haHeight U) y (F i y) = 0 := by
    change mfderiv nativeModel 𝓘(ℝ) (haHeight U) y (φ i y • V i y) = 0
    rw [map_smul]
    change φ i y * haD (haHeight U) y (V i y) = 0
    by_cases hz : φ i y = 0
    · rw [hz,zero_mul]
    · rw [ht i y (hφ i (subset_tsupport _ hz)).2 hy,mul_zero]
  have hZt : NativeFlow.TangentToEnds U Z := by
    intro y hy
    change mfderiv nativeModel 𝓘(ℝ) (haHeight U) y (g y • ∑ i ∈ s, F i y) = 0
    rw [map_smul,map_sum]
    change g y • (∑ i ∈ s, haD (haHeight U) y (F i y)) = 0
    simp only [hFh _ y hy,Finset.sum_const_zero,smul_zero]
  let C : Set (W U) := ⋃ i ∈ s, tsupport (φ i : W U → ℝ)
  have hC : IsCompact C := s.isCompact_biUnion (fun i _ => (φ i).hasCompactSupport)
  have hZC : tsupport Z ⊆ C := by
    apply closure_minimal _ hC.isClosed
    intro y hy
    by_contra hn
    have hz (i : K) (hi : i ∈ s) : φ i y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hn (mem_iUnion₂.mpr ⟨i,hi,h⟩))
    apply hy
    change g y • ∑ i ∈ s, φ i y • V i y = 0
    rw [Finset.sum_eq_zero (fun i hi => by rw [hz i hi,zero_smul]),smul_zero]
  have hCG : C ⊆ G := by
    intro y hy
    obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hy
    exact (hφ i hi).1
  refine ⟨{
    R := Z
    smooth := hZ
    tangent := hZt
    compact := hC.of_isClosed_subset (isClosed_tsupport Z) hZC
    support := hZC.trans hCG
    core := ?_ }⟩
  intro x hx
  have hxK : S.core x ∈ K := ⟨x, by rw [htp2_coreDom S]; exact hx, rfl⟩
  have hFc (i : K) : F i (S.core x) = φ i (S.core x) •
      mfderiv 𝓘(ℝ,Disk S.k) nativeModel S.core x (-x) := by
    by_cases hz : φ i (S.core x) = 0
    · simp [F,hz]
    · change φ i (S.core x) • V i (S.core x) = _
      rw [hc i x hx (hφ i (subset_tsupport _ hz)).2]
  change g (S.core x) • ∑ i ∈ s, F i (S.core x) = _
  simp_rw [hFc]
  rw [← Finset.sum_smul,smul_smul]
  rw [hgD _ (lt_of_lt_of_le (by norm_num) (hKD _ hxK)),one_smul]
end Poincare4D.H1.Handle
