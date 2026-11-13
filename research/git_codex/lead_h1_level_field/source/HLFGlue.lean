import HLFGlueScalar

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

theorem ha_glueLevelFieldTarget_holds : ha_glueLevelFieldTarget U := by
  intro H X N K hK hlev
  choose O hO hx V hV hr hs using (fun x : K => H X N x.val (hlev x.property))
  have hbump (x : K) : ∃ φ : SmoothBumpFunction nativeModel x.val, tsupport (φ : W U → ℝ) ⊆ O x := by
    obtain ⟨φ,_,hφ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := nativeModel) x.val).mem_iff.mp
      ((hO x).mem_nhds (hx x))
    exact ⟨φ,hφ⟩
  choose φ hφ using hbump
  let B : K → Set (W U) := fun x => interior {y | φ x y = 1}
  have hxB (x : K) : x.val ∈ B x :=
    mem_interior_iff_mem_nhds.mpr (φ x).eventuallyEq_one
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
    (φ i).contMDiff.contMDiffOn.smul_section_of_tsupport (hO i) (hφ i) (hV i)
  let Z : (y : W U) → TangentSpace nativeModel y := fun y => g y • ∑ i ∈ s, F i y
  have hZ : ContMDiff nativeModel nativeModel.tangent ∞
      (fun y => (⟨y,Z y⟩ : TangentBundle nativeModel (W U))) :=
    hg.smul_section (ContMDiff.sum_section (fun i _ => hF i))
  have hFr (i : K) (y : W U) : haD N.ρ y (F i y) = φ i y := by
    change mfderiv nativeModel 𝓘(ℝ) N.ρ y (φ i y • V i y) = φ i y
    rw [map_smul]
    change φ i y * haD N.ρ y (V i y) = φ i y
    by_cases hz : φ i y = 0
    · rw [hz,zero_mul]
    · have hy : y ∈ O i := hφ i (subset_tsupport _ hz)
      rw [hr i y hy,mul_one]
  have hFh (i : K) (y : W U)
      (hy : y ∈ range (bottom (U : Set P)) ∪ range (top (U : Set P))) :
      haD (haHeight U) y (F i y) = 0 := by
    change mfderiv nativeModel 𝓘(ℝ) (haHeight U) y (φ i y • V i y) = 0
    rw [map_smul]
    change φ i y * haD (haHeight U) y (V i y) = 0
    by_cases hz : φ i y = 0
    · rw [hz,zero_mul]
    · have hyo : y ∈ O i := hφ i (subset_tsupport _ hz)
      rcases hs i with hi | hb | ht
      · exact (hi hyo hy).elim
      · rw [(hb.2 y hyo).1,mul_zero]
      · rw [(ht.2 y hyo).1,mul_zero]
  have hZt : NativeFlow.TangentToEnds U Z := by
    intro y hy
    change haD (haHeight U) y (Z y) = 0
    change mfderiv nativeModel 𝓘(ℝ) (haHeight U) y (g y • ∑ i ∈ s, F i y) = 0
    rw [map_smul,map_sum]
    change g y * (∑ i ∈ s, haD (haHeight U) y (F i y)) = 0
    simp only [hFh _ y hy,Finset.sum_const_zero,mul_zero]
  let C : Set (W U) := ⋃ i ∈ s, tsupport (φ i : W U → ℝ)
  have hC : IsCompact C := s.isCompact_biUnion (fun i _ => (φ i).hasCompactSupport)
  have hZC : tsupport Z ⊆ C := by
    apply closure_minimal _ hC.isClosed
    intro y hy
    by_contra hn
    have hz (i : K) (hi : i ∈ s) : φ i y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hn (mem_iUnion₂.mpr ⟨i,hi,h⟩))
    have hzero : Z y = 0 := by
      change g y • ∑ i ∈ s, φ i y • V i y = 0
      rw [Finset.sum_eq_zero (fun i hi => by rw [hz i hi,zero_smul]),smul_zero]
    exact hy hzero
  have hZc : IsCompact (tsupport Z) := hC.of_isClosed_subset (isClosed_tsupport Z) hZC
  let A : Set (W U) := {y | 1 / 2 < D y}
  have hA : IsOpen A := isOpen_Ioi.preimage hD.continuous
  have hKA : K ⊆ A := fun y hy => lt_of_lt_of_le (by norm_num) (hKD y hy)
  apply hlf_finish_field N K Z hZ hZt hZc A hA hKA
  intro y hy
  change mfderiv nativeModel 𝓘(ℝ) N.ρ y (g y • ∑ i ∈ s, F i y) = 1
  rw [map_smul,map_sum]
  change g y * (∑ i ∈ s, haD N.ρ y (F i y)) = 1
  simp only [hFr]
  exact hgD y hy
end Poincare4D.H1.Handle
