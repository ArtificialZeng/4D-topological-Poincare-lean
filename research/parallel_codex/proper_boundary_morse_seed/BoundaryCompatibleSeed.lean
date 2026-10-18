import CappedBoundary
import Poincare4D.BasicTopology
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! Install prescribed close smooth end functions on the SAME literal capped
cylinder. All cutoffs and extensions are constructed; no collar, extension or
boundaryless assumption on the capped space is supplied. -/
noncomputable section
set_option autoImplicit false
open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff
open scoped Classical
namespace Poincare4D.BoundaryCompatibleSeed
open DifferentialGeometry.Topology

private theorem exists_end_cutoff
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace X]
    [ChartedSpace H X] (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X]
    [T2Space X] [NormalSpace X] [SigmaCompactSpace X]
    {A V : Set X} (hA : IsClosed A) (hV : IsOpen V) (hAV : A ⊆ V) :
    ∃ χ : C^∞⟮I,X;𝓘(ℝ),ℝ⟯,
      (∀ x, χ x ∈ Icc (0:ℝ) 1) ∧ tsupport χ ⊆ V ∧
      ∃ N : Set X, IsOpen N ∧ A ⊆ N ∧ N ⊆ V ∧ EqOn χ 1 N := by
  obtain ⟨χ,hzero,hone,hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) I
    hV.isClosed_compl hA (disjoint_left.mpr (fun x hx hxA => hx (hAV hxA)))
  obtain ⟨Z,hZ,hVZ,hZzero⟩ := mem_nhdsSet_iff_exists.mp hzero
  obtain ⟨N,hN,hAN,hNone⟩ := mem_nhdsSet_iff_exists.mp hone
  have hs : tsupport χ ⊆ Zᶜ := by
    apply closure_minimal _ hZ.isClosed_compl
    intro x hx hxZ
    exact hx (hZzero hxZ)
  refine ⟨χ,hχ,fun x hx => ?_,N ∩ V,hN.inter hV,fun x hx => ⟨hAN hx,hAV hx⟩,
    inter_subset_right,fun x hx => hNone hx.1⟩
  by_contra hxV
  exact hs hx (hVZ hxV)

universe u
variable {P : Type u} [TopologicalSpace P] [T2Space P]
  [ChartedSpace Euclidean4 P] [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
  (U : Opens P)
local instance : ChartedSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1))
    (ProperCobordism.CappedCylinder (U : Set P)) := CappedBoundary.cappedChartedSpace U
local instance : IsManifold ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) ∞
    (ProperCobordism.CappedCylinder (U : Set P)) := CappedBoundary.isManifold_capped U

abbrev W := ProperCobordism.CappedCylinder (U : Set P)

def height (z : W U) : ℝ := z.val.2

def bottomForm (fBottom : P → ℝ) (z : W U) : ℝ := fBottom z.val.1 + height U z

def topForm (fTop : U → ℝ) (z : W U) : ℝ :=
  if hp : z.val.1 ∈ U then fTop ⟨z.val.1,hp⟩ + (1-height U z) else 0

omit [T2Space P] [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] in
private theorem smooth_base :
    ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) (𝓘(ℝ,Euclidean4)) ∞
      (fun z : W U => z.val.1) :=
  contMDiff_fst.comp (contMDiff_subtype_val (U := CappedBoundary.cappedOpen U))

omit [T2Space P] [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] in
private theorem smooth_height :
    ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ (height U) :=
  contMDiff_subtypeVal_Icc.comp
    (contMDiff_snd.comp (contMDiff_subtype_val (U := CappedBoundary.cappedOpen U)))

omit [T2Space P] [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] in
private theorem smooth_bottomForm {fBottom : P → ℝ}
    (hf : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ fBottom) :
    ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ (bottomForm U fBottom) :=
  (hf.comp (smooth_base U)).add (smooth_height U)

omit [T2Space P] [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] in
private theorem smooth_topForm {fTop : U → ℝ}
    (hf : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ fTop) :
    ContMDiffOn ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ (topForm U fTop)
      {z : W U | z.val.1 ∈ U} := by
  let V : Opens (W U) := ⟨{z | z.val.1 ∈ U},U.isOpen.preimage (smooth_base U).continuous⟩
  let π : V → U := fun z => ⟨z.val.val.1,z.property⟩
  have hπ : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) (𝓘(ℝ,Euclidean4)) ∞ π := by
    apply (ContMDiff.subtypeVal_comp_iff U π).mp
    exact (smooth_base U).comp (contMDiff_subtype_val (U := V))
  have hh : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞
      (fun z : V => topForm U fTop z) := by
    convert (hf.comp hπ).add (show ContMDiff
      ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞
      (fun z : V => (1:ℝ)-height U z) from
      contMDiff_const.sub ((smooth_height U).comp (contMDiff_subtype_val (U := V)))) using 1
    funext z
    dsimp only [topForm]
    rw [dite_eq_left (show z.val.val.1 ∈ U from z.property)]
    rfl
  intro z hz
  exact ((contMDiffAt_subtype_iff (U := V) (f := topForm U fTop)
    (x := ⟨z,hz⟩)).mp (hh ⟨z,hz⟩)).contMDiffWithinAt

variable [SecondCountableTopology P]

/-- Install prescribed close end functions on genuine open neighborhoods of
both complete ends, with uniform global error and actual global properness.
The top correction is extended by zero from its true open base-U domain. -/
theorem exists_boundary_compatible_seed
    {f : W U → ℝ}
    (hf : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ f)
    (hp : IsProperMap f) (fBottom : P → ℝ) (fTop : U → ℝ)
    (hfBottom : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ fBottom)
    (hfTop : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ fTop)
    (hBottom : ∀ x, dist (fBottom x) (f (ProperCobordism.bottom (U : Set P) x)) < 1)
    (hTop : ∀ x, dist (fTop x) (f (ProperCobordism.top (U : Set P) x)) < 1) :
    ∃ g : W U → ℝ,
      ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g ∧
      IsProperMap g ∧ (∀ z, dist (g z) (f z) < 2) ∧
      ∃ NBottom NTop : Set (W U), IsOpen NBottom ∧ IsOpen NTop ∧
        range (ProperCobordism.bottom (U : Set P)) ⊆ NBottom ∧
        range (ProperCobordism.top (U : Set P)) ⊆ NTop ∧
        Disjoint NBottom NTop ∧
        EqOn g (bottomForm U fBottom) NBottom ∧
        (∀ z ∈ NTop, z.val.1 ∈ U) ∧ EqOn g (topForm U fTop) NTop ∧
        g ∘ ProperCobordism.bottom (U : Set P) = fBottom ∧
        g ∘ ProperCobordism.top (U : Set P) = fTop := by
  let I := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  let : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace Euclidean4 P
  let : LocallyCompactSpace (W U) := (ProperCobordism.isOpen_capped U.isOpen).locallyCompactSpace
  let : SigmaCompactSpace (W U) := inferInstance
  let : NormalSpace (W U) := inferInstance
  let B := range (ProperCobordism.bottom (U : Set P))
  let T := range (ProperCobordism.top (U : Set P))
  have hB : B = {z : W U | height U z = 0} := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩; rfl
    · intro hz
      have hh : (z.val.2 : ℝ) = (0:ℝ) := hz
      exact ⟨z.val.1,Subtype.ext (Prod.ext rfl
        (show (0:unitInterval)=z.val.2 from (Subtype.ext hh).symm))⟩
  have hT : T = {z : W U | height U z = 1} := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩; rfl
    · intro hz
      have hzI : z.val.2 = (1 : unitInterval) := Subtype.ext hz
      have hzU : z.val.1 ∈ U := z.property.resolve_left (by rw [hzI]; exact lt_irrefl _)
      exact ⟨⟨z.val.1,hzU⟩,Subtype.ext (Prod.ext rfl hzI.symm)⟩
  have hBclosed : IsClosed B := by rw [hB]; exact isClosed_eq (smooth_height U).continuous continuous_const
  have hTclosed : IsClosed T := by rw [hT]; exact isClosed_eq (smooth_height U).continuous continuous_const
  let VBottom : Set (W U) := {z | height U z < 1/4 ∧ dist (bottomForm U fBottom z) (f z) < 2}
  let ATop : Set (W U) := {z | z.val.1 ∈ U}
  let VTop : Set (W U) := (ATop ∩ {z | dist (topForm U fTop z) (f z) < 2}) ∩
    {z | 3/4 < height U z}
  have hVB : IsOpen VBottom :=
    (isOpen_lt (smooth_height U).continuous continuous_const).inter
      (isOpen_lt (((smooth_bottomForm U hfBottom).continuous).dist hf.continuous) continuous_const)
  have hA : IsOpen ATop := U.isOpen.preimage (smooth_base U).continuous
  have hTopDist : ContinuousOn (fun z : W U => dist (topForm U fTop z) (f z)) ATop :=
    continuous_dist.comp_continuousOn
      ((smooth_topForm U hfTop).continuousOn.prodMk hf.continuous.continuousOn)
  have hVT : IsOpen VTop :=
    (hTopDist.isOpen_inter_preimage hA isOpen_Iio).inter
      (isOpen_lt continuous_const (smooth_height U).continuous)
  have hBVB : B ⊆ VBottom := by
    rintro z ⟨x,rfl⟩
    refine ⟨by norm_num [height,ProperCobordism.bottom],?_⟩
    simpa [bottomForm,height,ProperCobordism.bottom] using (hBottom x).trans (by norm_num : (1:ℝ)<2)
  have hTVT : T ⊆ VTop := by
    rintro z ⟨x,rfl⟩
    refine ⟨⟨x.property,?_⟩,by norm_num [height,ProperCobordism.top]⟩
    simpa [topForm,height,ProperCobordism.top,x.property] using (hTop x).trans (by norm_num : (1:ℝ)<2)
  have hdis : Disjoint VBottom VTop := disjoint_left.mpr (by
    intro z hzB hzT
    have h0 : height U z < 1/4 := hzB.1
    have h1 : 3/4 < height U z := hzT.2
    linarith)
  obtain ⟨χB,hχB,hsB,NB,hNB,hBNB,hNBV,hNoneB⟩ := exists_end_cutoff I hBclosed hVB hBVB
  obtain ⟨χT,hχT,hsT,NT,hNT,hTNT,hNTV,hNoneT⟩ := exists_end_cutoff I hTclosed hVT hTVT
  let qB : W U → ℝ := fun z => χB z * (bottomForm U fBottom z - f z)
  let qT : W U → ℝ := fun z => χT z * (topForm U fTop z - f z)
  have hqB : ContMDiff I 𝓘(ℝ,ℝ) ∞ qB :=
    χB.contMDiff.mul ((smooth_bottomForm U hfBottom).sub hf)
  have hqT : ContMDiff I 𝓘(ℝ,ℝ) ∞ qT := by
    apply contMDiff_of_tsupport
    intro z hz
    have hzV : z ∈ VTop := hsT (tsupport_mul_subset_left (f := fun z => χT z)
      (g := fun z => topForm U fTop z-f z) hz)
    have hh : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (topForm U fTop) z :=
      ((smooth_topForm U hfTop) z hzV.1.1).contMDiffAt (hA.mem_nhds hzV.1.1)
    exact χT.contMDiff.contMDiffAt.mul (hh.sub hf.contMDiffAt)
  have hzB (z : W U) (hz : z ∉ VBottom) : χB z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hz (hsB h))
  have hzT (z : W U) (hz : z ∉ VTop) : χT z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hz (hsT h))
  have hbndB (z : W U) : |qB z| < 2 := by
    by_cases hz : z ∈ VBottom
    · have hn : |bottomForm U fBottom z-f z| < 2 := by simpa only [Real.dist_eq] using hz.2
      dsimp [qB]
      rw [abs_mul,abs_of_nonneg (hχB z).1]
      exact (mul_le_mul_of_nonneg_right (hχB z).2 (abs_nonneg _)).trans_lt (by simpa using hn)
    · simp [qB,hzB z hz]
  have hbndT (z : W U) : |qT z| < 2 := by
    by_cases hz : z ∈ VTop
    · have hh : dist (topForm U fTop z) (f z) < 2 := hz.1.2
      have hn : |topForm U fTop z-f z| < 2 := by simpa only [Real.dist_eq] using hh
      dsimp [qT]
      rw [abs_mul,abs_of_nonneg (hχT z).1]
      exact (mul_le_mul_of_nonneg_right (hχT z).2 (abs_nonneg _)).trans_lt (by simpa using hn)
    · simp [qT,hzT z hz]
  let g : W U → ℝ := fun z => f z + qB z + qT z
  have hg : ContMDiff I 𝓘(ℝ,ℝ) ∞ g := (hf.add hqB).add hqT
  have hclose (z : W U) : dist (g z) (f z) < 2 := by
    rw [Real.dist_eq]
    by_cases hz : z ∈ VBottom
    · have ht := hzT z (fun h => disjoint_left.mp hdis hz h)
      simpa [g,qT,ht] using hbndB z
    · simpa [g,qB,hzB z hz] using hbndT z
  have hproper : IsProperMap g := by
    apply isProperMap_iff_isCompact_preimage.mpr
    refine ⟨hg.continuous,fun L hL => ?_⟩
    obtain ⟨r,hr⟩ := hL.isBounded.subset_closedBall (0:ℝ)
    apply (hp.isCompact_preimage (isCompact_closedBall (0:ℝ) (2+r))).of_isClosed_subset
      (hL.isClosed.preimage hg.continuous)
    intro x hx
    exact (dist_triangle (f x) (g x) 0).trans
      (add_le_add (by rw [dist_comm];exact (hclose x).le) (hr hx))
  have heB : EqOn g (bottomForm U fBottom) NB := by
    intro z hz
    have ht := hzT z (fun h => disjoint_left.mp hdis (hNBV hz) h)
    have hb : χB z = 1 := hNoneB hz
    simp [g,qB,qT,hb,ht]
  have heT : EqOn g (topForm U fTop) NT := by
    intro z hz
    have hb := hzB z (fun h => disjoint_left.mp hdis h (hNTV hz))
    have ht : χT z = 1 := hNoneT hz
    simp [g,qB,qT,hb,ht]
  refine ⟨g,hg,hproper,hclose,NB,NT,hNB,hNT,hBNB,hTNT,hdis.mono hNBV hNTV,
    heB,fun z hz => (hNTV hz).1.1,heT,?_,?_⟩
  · funext x
    simpa [bottomForm,height,ProperCobordism.bottom] using heB (hBNB (mem_range_self x))
  · funext x
    simpa [topForm,height,ProperCobordism.top,x.property] using heT (hTNT (mem_range_self x))

end Poincare4D.BoundaryCompatibleSeed
