import H1I3OriginalMarkedNormalField
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
open Set Filter Function Topology TopologicalSpace Bundle
open scoped Manifold ContDiff BigOperators
namespace Poincare4D.H1.Handle.I3MarkedAmbient

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

private def denominator (s : ℝ) : ℝ := s + (1-Real.smoothTransition (2*s-1))

private theorem denominator_smooth : ContDiff ℝ ∞ denominator := by
  have h₁ : ContDiff ℝ ∞ (fun t : ℝ => 2*t-1) :=
    (contDiff_const.mul contDiff_id).sub contDiff_const
  exact contDiff_id.add (contDiff_const.sub (Real.smoothTransition.contDiff.comp h₁))

private theorem denominator_pos {s : ℝ} (hs : 0 ≤ s) : 0 < denominator s := by
  rcases eq_or_lt_of_le hs with hs | hs
  · rw [← hs,denominator,Real.smoothTransition.zero_of_nonpos (by norm_num)]
    norm_num
  · exact add_pos_of_pos_of_nonneg hs (sub_nonneg.mpr (Real.smoothTransition.le_one _))

private theorem denominator_eq {s : ℝ} (hs : 1 ≤ s) : denominator s = s := by
  rw [denominator,Real.smoothTransition.one_of_one_le (by linarith),sub_self,add_zero]

/-- A finite family of native smooth bumps turns local exact fields on a
compact trace into one global compactly supported field. -/
theorem finite_ambient_field_extension {B : Type*} {c : B → M} (hK : IsCompact (range c))
    (w : ∀ z, TangentSpace I (c z)) {O : Set M} (hO : IsOpen O) (hKO : range c ⊆ O)
    (localField : ∀ z, ∃ (U : Set M) (v : ∀ y, TangentSpace I y),
      IsOpen U ∧ c z ∈ U ∧
      ContMDiffOn I I.tangent ∞ (fun y => (⟨y,v y⟩ : TangentBundle I M)) U ∧
      ∀ a, c a ∈ U → v (c a) = w a) :
    ∃ (V : ∀ y, TangentSpace I y) (K : Set M),
      ContMDiff I I.tangent ∞ (fun y => (⟨y,V y⟩ : TangentBundle I M)) ∧
      IsCompact K ∧ K ⊆ O ∧ (∀ y ∉ K, V y = 0) ∧
      ∀ z, V (c z) = w z := by
  classical
  choose U v hU hc hsm hm using localField
  have hbump (z : B) : ∃ b : SmoothBumpFunction I (c z), tsupport b ⊆ U z ∩ O := by
    have h := ((hU z).inter hO).mem_nhds ⟨hc z,hKO (mem_range_self z)⟩
    obtain ⟨b,_,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) (c z)).mem_iff.mp h
    exact ⟨b,hb⟩
  choose b hb using hbump
  let P (z : B) := interior {y : M | b z y = 1}
  have hPc (z : B) : c z ∈ P z :=
    mem_interior_iff_mem_nhds.mpr (b z).eventuallyEq_one
  have hcover : range c ⊆ ⋃ z, P z := by
    rintro _ ⟨z,rfl⟩
    exact mem_iUnion.mpr ⟨z,hPc z⟩
  obtain ⟨J,hJ⟩ := hK.elim_finite_subcover P (fun _ => isOpen_interior) hcover
  let K := ⋃ i ∈ J, tsupport (b i)
  have hkc : IsCompact K :=
    J.finite_toSet.isCompact_biUnion (fun i hi => (b i).hasCompactSupport)
  have hko : K ⊆ O := by
    intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    obtain ⟨_,hy'⟩ := mem_iUnion.mp hi
    exact (hb i hy').2
  let s (y : M) : ℝ := ∑ i ∈ J, b i y
  let W (y : M) : TangentSpace I y := ∑ i ∈ J, b i y • v i y
  have hSum (L : Finset B) : ContMDiff I 𝓘(ℝ) ∞ (fun y : M => ∑ i ∈ L, b i y) := by
    induction L using Finset.induction_on with
    | empty => simpa using (contMDiff_const (c := (0:ℝ)))
    | @insert i L hi ih =>
      apply ((b i).contMDiff.add ih).congr
      intro y
      exact Finset.sum_insert hi
  have hs : ContMDiff I 𝓘(ℝ) ∞ s := hSum J
  have ht : ContMDiff I I.tangent ∞ (fun y => (⟨y,W y⟩ : TangentBundle I M)) := by
    apply ContMDiff.sum_section
    intro i hi
    exact ContMDiffOn.smul_section_of_tsupport ((b i).contMDiff.contMDiffOn)
      (hU i) ((hb i).trans inter_subset_left) (hsm i)
  have hd : ContMDiff I 𝓘(ℝ) ∞ (fun y => (denominator (s y))⁻¹) :=
    (denominator_smooth.contMDiff.comp hs).inv₀ (fun y =>
      (denominator_pos (show 0 ≤ s y from Finset.sum_nonneg fun i _ => (b i).nonneg)).ne')
  let V (y : M) := (denominator (s y))⁻¹ • W y
  refine ⟨V,K,hd.smul_section ht,hkc,hko,?_,?_⟩
  · intro y hy
    have h0 (i : B) (hi : i ∈ J) : b i y = 0 :=
      image_eq_zero_of_notMem_tsupport fun he => hy (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,he⟩⟩)
    have hW₀ : W y = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [h0 i hi,zero_smul]
    change ((denominator (s y))⁻¹) • W y = 0
    rw [hW₀,smul_zero]
  · intro z
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hJ (mem_range_self z))
    obtain ⟨hmem,hP⟩ := mem_iUnion.mp hj
    have h1 : b j (c z) = 1 :=
      (interior_subset : P j ⊆ {y : M | b j y = 1}) hP
    have hs1 : 1 ≤ s (c z) :=
      h1 ▸ Finset.single_le_sum (fun i _ => (b i).nonneg) hmem
    have hW : W (c z) = s (c z) • w z := by
      change (∑ i ∈ J, b i (c z) • v i (c z)) = (∑ i ∈ J, b i (c z)) • w z
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hz : c z ∈ tsupport (b i)
      · rw [hm i z (hb i hz).1]
      · simp [image_eq_zero_of_notMem_tsupport hz]
    change (denominator (s (c z)))⁻¹ • W (c z) = w z
    rw [denominator_eq hs1,hW,smul_smul,inv_mul_cancel₀ (by linarith : s (c z) ≠ 0),one_smul]

end Poincare4D.H1.Handle.I3MarkedAmbient
