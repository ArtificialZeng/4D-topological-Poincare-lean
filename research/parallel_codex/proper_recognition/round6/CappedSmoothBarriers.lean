import ActualControlledEnds
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! Actual smooth-level barriers in the literal capped cobordism. All smooth
structures below are conditional on the explicitly supplied smooth atlas of P.
No simultaneous regular-value choice is assumed or claimed in this precursor. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.RegularProperEnds
open Set Topology Filter Manifold MeasureTheory ProperCobordism
open scoped Manifold ContDiff ContinuousMap
universe u
variable {P : Type u} [TopologicalSpace P]

/-- The literal inclusion into the boundaryless ambient space. -/
def ambientInclusion (U : TopologicalSpace.Opens P) : C(CappedCylinder (U : Set P),P × ℝ) :=
  ⟨fun z => (z.val.1,(z.val.2 : ℝ)),by fun_prop⟩

private def cylinderInclusion : P × unitInterval → P × ℝ :=
  fun z => (z.1,(z.2 : ℝ))

private theorem cylinder_embedding : IsClosedEmbedding (cylinderInclusion (P := P)) :=
  IsClosedEmbedding.id.prodMap isClosed_Icc.isClosedEmbedding_subtypeVal

/-- The actual inclusion is an embedding; it is not asserted closed or proper. -/
theorem ambientInclusion_embedding (U : TopologicalSpace.Opens P) :
    IsEmbedding (ambientInclusion U) :=
  cylinder_embedding.isEmbedding.comp IsEmbedding.subtypeVal

variable [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]

-- This finite-bump argument is reused from the reference RegularNeighborhood
-- private helper, without changing or accessing that private declaration.
private theorem ambient_bump {K V : Set (P × ℝ)}
    (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ f : P × ℝ → ℝ,
      ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,ℝ) ∞ f ∧
      HasCompactSupport f ∧ tsupport f ⊆ V ∧
      (∀ x, 0 ≤ f x) ∧ ∀ x ∈ K, 1 ≤ f x := by
  classical
  let I := (𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))
  have hb (x : K) : ∃ b : SmoothBumpFunction I (x : P × ℝ), tsupport b ⊆ V := by
    obtain ⟨b,_,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) (x : P × ℝ)).mem_iff.mp
      (hV.mem_nhds (hKV x.property))
    exact ⟨b,hb⟩
  choose b hb using hb
  let A (x : K) := interior {y : P × ℝ | b x y = 1}
  have hcover : K ⊆ ⋃ x : K, A x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (b ⟨x,hx⟩).eventuallyEq_one⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover A (fun _ => isOpen_interior) hcover
  let f : P × ℝ → ℝ := fun y => ∑ x ∈ s, b x y
  have hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f := contMDiff_finsetSum fun x _ => (b x).contMDiff
  have hfs : tsupport f ⊆ ⋃ x ∈ s, tsupport (b x : P × ℝ → ℝ) := by
    apply closure_minimal _ (isClosed_biUnion_finset fun _ _ => isClosed_tsupport _)
    intro y hy
    by_contra hnot
    have hz (x : K) (hx : x ∈ s) : b x y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hnot (mem_iUnion₂.mpr ⟨x,hx,h⟩))
    exact hy (Finset.sum_eq_zero hz)
  refine ⟨f,hf,?_,hfs.trans (iUnion₂_subset fun x _ => hb x),?_,?_⟩
  · exact (s.isCompact_biUnion fun x _ => (b x).hasCompactSupport).of_isClosed_subset
      (isClosed_tsupport f) hfs
  · intro y
    exact Finset.sum_nonneg fun x _ => (b x).nonneg
  · intro y hy
    obtain ⟨x,hx,hyx⟩ := mem_iUnion₂.mp (hs hy)
    have hone : b x y = 1 :=
      (interior_subset : interior {z : P × ℝ | b x z = 1} ⊆ {z : P × ℝ | b x z = 1}) hyx
    rw [← hone]
    exact Finset.single_le_sum (fun x _ => (b x).nonneg) hx

omit [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] in
private theorem face_hasCompactSupport (f : P × ℝ → ℝ)
    (hc : HasCompactSupport f) (t : ℝ) : HasCompactSupport (fun x : P => f (x,t)) := by
  have he : IsClosedEmbedding (fun x : P => (x,t)) := by
    refine ⟨isEmbedding_prodMkLeft t,?_⟩
    have hr : range (fun x : P => (x,t)) = {z : P × ℝ | z.2 = t} := by
      ext z
      exact ⟨fun ⟨_,h⟩ => (congrArg Prod.snd h).symm,
        fun hz => ⟨z.1,Prod.ext rfl hz.symm⟩⟩
    rw [hr]
    exact isClosed_eq continuous_snd continuous_const
  exact (he.isCompact_preimage hc).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_comp_subset_preimage f (by fun_prop))

/-- A genuinely constructed ambient smooth function gives compact superlevels
between arbitrary K and O on literal W. Every positive level below one works
for containment and compactness; no regularity of a level is asserted. -/
theorem exists_capped_smooth_barrier (U : TopologicalSpace.Opens P)
    {K O : Set (CappedCylinder (U : Set P))}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ f : P × ℝ → ℝ,
      ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,ℝ) ∞ f ∧
      HasCompactSupport f ∧ (∀ z, 0 ≤ f z) ∧
      (∀ z ∈ K, 1 ≤ f (ambientInclusion U z)) ∧
      (∀ t : ℝ, ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ (fun x => f (x,t)) ∧
        HasCompactSupport (fun x => f (x,t))) ∧
      ∀ r ∈ Ioo (0 : ℝ) 1,
        IsCompact {z | r ≤ f (ambientInclusion U z)} ∧
        K ⊆ interior {z | r ≤ f (ambientInclusion U z)} ∧
        {z | r ≤ f (ambientInclusion U z)} ⊆ O ∧
        frontier {z | r ≤ f (ambientInclusion U z)} ⊆ {z | f (ambientInclusion U z) = r} ∧
        (bottom (U : Set P)) ⁻¹' {z | r ≤ f (ambientInclusion U z)} = {x | r ≤ f (x,0)} ∧
        (top (U : Set P)) ⁻¹' {z | r ≤ f (ambientInclusion U z)} = {x : U | r ≤ f (x.val,1)} := by
  let B : Set (P × unitInterval) := Subtype.val '' O
  have hB : IsOpen B := (isOpen_capped U.isOpen).isOpenMap_subtype_val _ hO
  obtain ⟨V,hV,hVB⟩ := cylinder_embedding.isEmbedding.isInducing.isOpen_iff.mp hB
  have hKV : ambientInclusion U '' K ⊆ V := by
    rintro _ ⟨z,hz,rfl⟩
    change cylinderInclusion z.val ∈ V
    rw [← mem_preimage, hVB]
    exact ⟨z,hKO hz,rfl⟩
  obtain ⟨f,hf,hc,hs,hn,hkf⟩ := ambient_bump (hK.image (ambientInclusion U).continuous) hV hKV
  refine ⟨f,hf,hc,hn,fun z hz => hkf _ ⟨z,hz,rfl⟩,
    fun t => ⟨hf.comp (contMDiff_id.prodMk contMDiff_const),face_hasCompactSupport f hc t⟩,?_⟩
  intro r hr
  let D : Set (CappedCylinder (U : Set P)) := {z | r ≤ f (ambientInclusion U z)}
  let A : Set (P × ℝ) := {z | r ≤ f z}
  have hAs : A ⊆ tsupport f := fun z hz => subset_tsupport f (hr.1.trans_le hz).ne'
  have hAc : IsCompact A := hc.of_isClosed_subset (isClosed_le continuous_const hf.continuous) hAs
  have himage : ambientInclusion U '' D = A ∩ {z : P × ℝ | z.2 ∈ Icc (0 : ℝ) 1} := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨hw,w.val.2.property⟩
    · rintro ⟨hz,ht⟩
      let y : P × unitInterval := (z.1,⟨z.2,ht⟩)
      have hy : y ∈ B := by
        rw [← hVB]
        exact hs (hAs hz)
      obtain ⟨w,hw,he⟩ := hy
      refine ⟨w,?_,?_⟩
      · change r ≤ f (ambientInclusion U w)
        have hwe : ambientInclusion U w = z := congrArg cylinderInclusion he
        rw [hwe]
        exact hz
      · exact congrArg cylinderInclusion he
  have hDc : IsCompact D := (ambientInclusion_embedding U).isCompact_iff.mpr (by
    rw [himage]
    exact hAc.inter_right (isClosed_Icc.preimage continuous_snd))
  have hDO : D ⊆ O := by
    intro z hz
    have hzV : cylinderInclusion z.val ∈ V := hs (hAs hz)
    have hzB : z.val ∈ B := by rwa [← mem_preimage,hVB] at hzV
    obtain ⟨w,hw,he⟩ := hzB
    exact (Subtype.val_injective he) ▸ hw
  have hcont : Continuous (fun z => f (ambientInclusion U z)) :=
    hf.continuous.comp (ambientInclusion U).continuous
  have hopen : IsOpen {z : CappedCylinder (U : Set P) | r < f (ambientInclusion U z)} :=
    isOpen_lt continuous_const hcont
  have hstrict : {z : CappedCylinder (U : Set P) | r < f (ambientInclusion U z)} ⊆ interior D :=
    interior_maximal (fun _ (h : r < f _) => h.le) hopen
  refine ⟨hDc,fun z hz => hstrict (hr.2.trans_le (hkf _ ⟨z,hz,rfl⟩)),hDO,?_,?_,?_⟩
  · intro z hz
    have hclosed : IsClosed D := isClosed_le continuous_const hcont
    have hzD : z ∈ D := hclosed.closure_eq ▸ hz.1
    have hle : r ≤ f (ambientInclusion U z) := hzD
    exact (le_of_not_gt (fun h => hz.2 (hstrict h))).antisymm hle
  · ext x
    rfl
  · ext x
    rfl

end Poincare4D.RegularProperEnds
