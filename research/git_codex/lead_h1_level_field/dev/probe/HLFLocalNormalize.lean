import HLFLocalBase
import RegularSlabFields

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

theorem hlf_top_rate {X : Set (W U)} (N : NeatFrontier U X) (p : U)
    (v : TangentSpace nativeModel (top (U : Set P) p))
    (hv : haD (haHeight U) _ v = 0) :
    haD N.ρ _ v = haD (haQt N) _ v := by
  obtain ⟨u,hu⟩ := ha_top_range p _ rfl v hv
  unfold haD
  rw [← hu]
  have h1 := mfderiv_comp p (N.smooth.mdifferentiableAt (by simp))
    (ha_top_smooth.mdifferentiableAt (by simp))
  have h2 := mfderiv_comp p (haQt_mdifferentiableAt N (top (U : Set P) p) p.property)
    (ha_top_smooth.mdifferentiableAt (by simp))
  have he : N.ρ ∘ top (U : Set P) = haQt N ∘ top (U : Set P) := by
    funext q
    change N.ρ (top (U : Set P) q) =
      if h : (q : P) ∈ U then N.ρ (top (U : Set P) ⟨(q : P),h⟩) else 0
    split_ifs with h
    · rfl
    · exact (h q.property).elim
  rw [he] at h1
  exact DFunLike.congr_fun (h1.symm.trans h2) u

theorem hlf_normalize {X : Set (W U)} (N : NeatFrontier U X)
    {O : Set (W U)} (hO : IsOpen O) {w : W U} (hw : w ∈ O)
    (V : (y : W U) → TangentSpace nativeModel y)
    (hV : ContMDiffOn nativeModel nativeModel.tangent ∞
      (fun y => (⟨y,V y⟩ : TangentBundle nativeModel (W U))) O)
    (hr : haD N.ρ w (V w) = -1) (q : W U → ℝ)
    (hq : ∀ y ∈ O, haD q y (V y) = -1)
    (hh : ∀ y ∈ O, haD (haHeight U) y (V y) = 0) :
    ∃ A : Set (W U), IsOpen A ∧ w ∈ A ∧ A ⊆ O ∧
      ∃ Z : (y : W U) → TangentSpace nativeModel y,
        ContMDiffOn nativeModel nativeModel.tangent ∞
          (fun y => (⟨y,Z y⟩ : TangentBundle nativeModel (W U))) A ∧
        (∀ y ∈ A, haD N.ρ y (Z y) = 1) ∧
        ∀ y ∈ A, haD (haHeight U) y (Z y) = 0 ∧ 0 < haD q y (Z y) := by
  let d : W U → ℝ := fun y => haD N.ρ y (V y)
  have hd := hlf_rate_smooth N.smooth hV
  let A := O ∩ d ⁻¹' Iio 0
  have hA : IsOpen A := hd.continuousOn.isOpen_inter_preimage hO isOpen_Iio
  have hwA : w ∈ A := ⟨hw,by change haD N.ρ w (V w) < 0; rw [hr]; norm_num⟩
  have hn : ∀ y ∈ A, d y ≠ 0 := fun y hy => ne_of_lt hy.2
  have hi : ContMDiffOn nativeModel 𝓘(ℝ) ∞ (fun y => (d y)⁻¹) A :=
    (hd.mono inter_subset_left).inv₀ hn
  refine ⟨A,hA,hwA,inter_subset_left,fun y => (d y)⁻¹ • V y,
    hi.smul_section (hV.mono inter_subset_left),?_,?_⟩
  · intro y hy
    change mfderiv nativeModel 𝓘(ℝ) N.ρ y ((d y)⁻¹ • V y) = 1
    rw [map_smul]
    change (d y)⁻¹ * d y = 1
    exact inv_mul_cancel₀ (hn y hy)
  · intro y hy
    constructor
    · change mfderiv nativeModel 𝓘(ℝ) (haHeight U) y ((d y)⁻¹ • V y) = 0
      rw [map_smul]
      change (d y)⁻¹ * haD (haHeight U) y (V y) = 0
      rw [hh y hy.1,mul_zero]
    · change (0 : ℝ) < (mfderiv nativeModel 𝓘(ℝ) q y ((d y)⁻¹ • V y) : ℝ)
      rw [map_smul]
      change 0 < (d y)⁻¹ * haD q y (V y)
      rw [hq y hy.1]
      exact mul_pos_of_neg_of_neg (inv_lt_zero.mpr hy.2) (by norm_num)
end Poincare4D.H1.Handle
