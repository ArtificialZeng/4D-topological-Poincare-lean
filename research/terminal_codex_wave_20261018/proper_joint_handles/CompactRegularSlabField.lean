import ActualRegularSlabField
import InteriorRegularSlabField

noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace Function Manifold
open scoped Manifold ContDiff Classical
namespace Poincare4D.RegularSlabFields
open DifferentialGeometry.Topology.Morse

/- The partition-of-unity construction follows RegularLevel/VectorField.lean,
with native boundary models allowed and a preserved second linear equation. -/
private theorem glue_compact_native_fields
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (f height : M→ℝ) (B K : Set M) (hcompact : IsCompact K)
    (hlocal : ∀x:K,∃O:Set M,x.val∈O ∧ IsOpen O ∧
      ∃W:(y:M)→TangentSpace I y,
        (∀y∈O,NormedSpace.fromTangentSpace (f y) (mfderiv I 𝓘(ℝ,ℝ) f y (W y))=-1) ∧
        ContMDiffOn I I.tangent ∞ (fun y=>(⟨y,W y⟩ : TangentBundle I M)) O ∧
        ∀y∈O,y∈B→NormedSpace.fromTangentSpace (height y)
          (mfderiv I 𝓘(ℝ,ℝ) height y (W y))=0) :
    ∃V:(y:M)→TangentSpace I y,
      ContMDiff I I.tangent ∞ (fun y=>(⟨y,V y⟩ : TangentBundle I M)) ∧
      IsCompact (tsupport V) ∧
      (∀y∈K,NormedSpace.fromTangentSpace (f y) (mfderiv I 𝓘(ℝ,ℝ) f y (V y))=-1) ∧
      (∀y,-1≤NormedSpace.fromTangentSpace (f y) (mfderiv I 𝓘(ℝ,ℝ) f y (V y)) ∧
        NormedSpace.fromTangentSpace (f y) (mfderiv I 𝓘(ℝ,ℝ) f y (V y))≤0) ∧
      ∀y∈B,NormedSpace.fromTangentSpace (height y) (mfderiv I 𝓘(ℝ,ℝ) height y (V y))=0 := by
  choose U hUmem hUopen W hWdf hWsec hWheight using hlocal
  have hKclosed : IsClosed K := hcompact.isClosed
  have _ : LocallyCompactSpace H := I.locallyCompactSpace
  have _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  rcases exists_open_between_and_isCompact_closure hcompact isOpen_univ (subset_univ K)
    with ⟨W₀, hW₀open, hKW₀, hW₀cl, hW₀compact⟩
  let U' : K → Set M := fun x => U x ∩ W₀
  have hU'mem : ∀ x : K, x.1 ∈ U' x := fun x => ⟨hUmem x, hKW₀ x.2⟩
  have hU'open : ∀ x : K, IsOpen (U' x) := fun x => (hUopen x).inter hW₀open
  have hcov : K ⊆ ⋃ x : K, U' x := by
    intro y hy
    exact Set.mem_iUnion_of_mem ⟨y, hy⟩ (hU'mem ⟨y, hy⟩)
  rcases SmoothPartitionOfUnity.exists_isSubordinate (I := I) (s := K) (U := U')
    (hs := hKclosed) (ho := hU'open) (hU := hcov) with ⟨ρ, hρsub⟩
  let V : (x : M) → TangentSpace I x := fun y => ∑ᶠ x : K, (ρ x y : ℝ) • (W x y : TangentSpace I y)
  have hdfsum : ∀ y : M,
      (NormedSpace.fromTangentSpace (f y)) ((mfderiv I 𝓘(ℝ, ℝ) f y) (V y)) =
        -(∑ᶠ x : K, (ρ x y : ℝ)) := by
    intro y
    let L : TangentSpace I y →L[ℝ] ℝ :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f y) : TangentSpace 𝓘(ℝ, ℝ) (f y) →L[ℝ] ℝ).comp
        (mfderiv I 𝓘(ℝ, ℝ) f y)
    have hVdef : (NormedSpace.fromTangentSpace (f y)) ((mfderiv I 𝓘(ℝ, ℝ) f y) (V y)) = L (V y) := by
      simp [L]
    rw [hVdef]
    have hfinSupportρ : Function.HasFiniteSupport (fun x : K => ρ x y) := by
      have hlf : LocallyFinite (fun x : K => {z : M | ρ x z ≠ 0}) := ρ.locallyFinite
      have hlfy := hlf y
      rcases hlfy with ⟨N, hN, hfinN⟩
      have hsub : (Function.support fun x : K => ρ x y) ⊆
          {x : K | ((fun x : K => {z : M | ρ x z ≠ 0}) x ∩ N).Nonempty} := by
        intro x hx
        rw [Function.support] at hx
        exact ⟨y, ⟨hx, mem_of_mem_nhds hN⟩⟩
      exact Set.Finite.subset hfinN hsub
    have hfinSupport : Function.HasFiniteSupport (fun x : K => ρ x y • W x y) := by
      exact Set.Finite.subset hfinSupportρ (by intro x hx; exact fun hρ0 => hx (by simp [hρ0]))
    have hlin : L (V y) = ∑ᶠ x : K, L (ρ x y • W x y) := by
      dsimp [V]
      have hmap := (AddMonoidHom.map_finsum (g := (L : TangentSpace I y →+ ℝ)) (hf := hfinSupport))
      simpa using hmap
    rw [hlin]
    have hterm : ∀ x : K, L (ρ x y • W x y) = ρ x y • L (W x y) := by
      intro x
      rw [map_smul]
    have hrew : (∑ᶠ x : K, L (ρ x y • W x y)) = ∑ᶠ x : K, ρ x y • (-1 : ℝ) := by
      apply finsum_congr
      intro x
      rw [hterm x]
      by_cases hyU : y ∈ U' x
      · have hdf := hWdf x y hyU.1
        have hLval : L (W x y) = -1 := by
          dsimp [L]
          simpa using hdf
        rw [hLval]
      · have hρ0 : ρ x y = 0 := by
          have hts' : y ∉ tsupport (ρ x) := fun h => hyU (hρsub x h)
          have hnot : y ∉ Function.support (ρ x) := fun hs => hts' (subset_closure hs)
          by_contra h
          exact hnot (by simpa [Function.support] using h)
        simp [hρ0]
    rw [hrew]
    have hsum : (∑ᶠ x : K, ρ x y • (-1 : ℝ)) = -(∑ᶠ x : K, (ρ x y : ℝ)) := by
      have hsmul' : (∑ᶠ x : K, ρ x y • (-1 : ℝ)) = (∑ᶠ x : K, ρ x y) • (-1 : ℝ) := by
        exact (finsum_smul' hfinSupportρ (-1 : ℝ)).symm
      rw [hsmul']
      simp
    exact hsum
  refine ⟨V, ?_, ?_, ?_, ?_, ?_⟩
  · have hsummand : ∀ x : K, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun y : M => (⟨y, ρ x y • W x y⟩ : TangentBundle I M)) := by
      intro x
      have hcoerce : (ρ x : M → ℝ) = (ρ x).1 := rfl
      have hρOn : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (ρ x : M → ℝ) (U' x) := by
        have hc' : ContMDiffOn I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) (ρ x : M → ℝ) Set.univ := by
          simpa [hcoerce] using (ρ x).property.contMDiffOn
        exact (hc'.mono (subset_univ _)).of_le le_rfl
      exact (ContMDiffOn.smul_section_of_tsupport (u := U' x) hρOn (hU'open x) (hρsub x)
        ((hWsec x).mono (by intro y hy; exact hy.1)))
    have hfin : LocallyFinite (fun x : K => {y : M | ρ x y • W x y ≠ 0}) := by
      exact ρ.locallyFinite.subset (fun x => by
        intro y hy
        have hρy : ρ x y ≠ 0 := by
          intro hρ0
          apply hy
          simp [hρ0]
        exact hρy)
    simpa [V] using (ContMDiff.finsum_section_of_locallyFinite hfin hsummand)
  · have hmem : ∀ y, y ∈ Function.support V → y ∈ ⋃ x : K, tsupport (ρ x) := by
      intro y hy
      by_contra hnot
      have hy' : V y ≠ 0 := hy
      apply hy'
      have hall : ∀ x : K, (ρ x y : ℝ) • (W x y : TangentSpace I y) = 0 := by
        intro x
        by_contra hx
        apply hnot
        exact Set.mem_iUnion.mpr ⟨x, subset_closure (by
          intro hρ0
          apply hx
          simp [hρ0])⟩
      have hV0 : (∑ᶠ x : K, (ρ x y : ℝ) • (W x y : TangentSpace I y)) = 0 :=
        finsum_eq_zero_of_forall_eq_zero hall
      simpa [V] using hV0
    have hsupp₀ : Function.support V ⊆ W₀ := by
      intro y hy
      rcases Set.mem_iUnion.mp (hmem y hy) with ⟨x, hx⟩
      exact (hρsub x hx).2
    have hts : tsupport V ⊆ closure W₀ := closure_mono hsupp₀
    exact hW₀compact.of_isClosed_subset (isClosed_tsupport V) hts
  · intro y hy
    rw [hdfsum y]
    have hs1 : (∑ᶠ x : K, ρ x y) = 1 := ρ.sum_eq_one hy
    rw [hs1]
  · intro y
    rw [hdfsum y]
    have hnonneg : 0 ≤ ∑ᶠ x : K, (ρ x y : ℝ) := finsum_nonneg (fun x => ρ.nonneg x y)
    have hle1 : (∑ᶠ x : K, (ρ x y : ℝ)) ≤ 1 := ρ.sum_le_one y
    constructor <;> linarith
  · intro y hy
    let L : TangentSpace I y →L[ℝ] ℝ :=
      (NormedSpace.fromTangentSpace (𝕜:=ℝ) (height y) :
        TangentSpace 𝓘(ℝ,ℝ) (height y) →L[ℝ] ℝ).comp (mfderiv I 𝓘(ℝ,ℝ) height y)
    change L (V y)=0
    have hfinSupportρ : Function.HasFiniteSupport (fun x : K => ρ x y) := by
      have hlf : LocallyFinite (fun x : K => {z : M | ρ x z ≠ 0}) := ρ.locallyFinite
      obtain ⟨N,hN,hfinN⟩ := hlf y
      apply Set.Finite.subset hfinN
      intro x hx
      exact ⟨y,⟨hx,mem_of_mem_nhds hN⟩⟩
    have hfinSupport : Function.HasFiniteSupport (fun x : K => ρ x y • W x y) :=
      Set.Finite.subset hfinSupportρ (by intro x hx; exact fun hρ0 => hx (by simp [hρ0]))
    have hlin : L (V y)=∑ᶠx:K,L (ρ x y • W x y) := by
      exact AddMonoidHom.map_finsum (g:=(L:TangentSpace I y→+ℝ)) (hf:=hfinSupport)
    rw [hlin]
    apply finsum_eq_zero_of_forall_eq_zero
    intro x
    rw [map_smul]
    by_cases hyU : y∈U' x
    · have hL : L (W x y)=0 := hWheight x y hyU.1 hy
      rw [hL,smul_zero]
    · have hρ0 : ρ x y=0 := by
        by_contra h
        exact hyU (hρsub x (subset_closure h))
      rw [hρ0,zero_smul]

open ProperCobordism BoundaryCompatibleSeed
variable {P : Type*} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P)
private local instance chartedCap : ChartedSpace Euclidean4 U :=
  TopologicalSpace.Opens.instChartedSpace (s:=U)

/-- The actual compact-slab geometric input for boundary-preserving flow:
a smooth compactly supported field on the unchanged W, normalized on the
ENTIRE original slab and tangent to both original ends. -/
def HasNativeRegularSlabField (g : CappedCylinder (U:Set P)→ℝ) (a b : ℝ) : Prop :=
  ∃V:(z:CappedCylinder (U:Set P))→TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) z,
    ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).tangent) ∞
      (fun z=>(⟨z,V z⟩ : TangentBundle ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
        (CappedCylinder (U:Set P)))) ∧
    IsCompact (tsupport V) ∧
    (∀z,g z∈Icc a b→NormedSpace.fromTangentSpace (g z)
      (mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) g z (V z))=-1) ∧
    (∀z,-1≤NormedSpace.fromTangentSpace (g z)
      (mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) g z (V z)) ∧
      NormedSpace.fromTangentSpace (g z)
      (mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) g z (V z))≤0) ∧
    (∀z∈range (bottom (U:Set P)) ∪ range (top (U:Set P)),
      NormedSpace.fromTangentSpace (height U z)
        (mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) (height U) z (V z))=0) ∧
    (∀z,g z∈Icc a b→V z≠0)

/-- Construct the native regular-slab field solely from the original smooth
data, original compact exhaustion, actual product germs, and three-stratum
noncriticality. No field, flow, slab product, or boundaryless W is assumed. -/
theorem exists_compact_native_regular_slab_field
    (g : CappedCylinder (U:Set P)→ℝ)
    (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g)
    (K : CompactExhaustion (CappedCylinder (U:Set P)))
    (f₀ : P→ℝ) (f₁ : U→ℝ)
    (hf₀ : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ f₀)
    (hf₁ : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ f₁)
    (hg₀ : g ∘ bottom (U:Set P)=f₀) (hg₁ : g ∘ top (U:Set P)=f₁)
    (NB NT : Set (CappedCylinder (U:Set P))) (hNB:IsOpen NB) (hNT:IsOpen NT)
    (hBN:range (bottom (U:Set P))⊆NB) (hTN:range (top (U:Set P))⊆NT)
    (hBform:EqOn g (bottomForm U f₀) NB) (hTform:EqOn g (topForm U f₁) NT)
    (a b:ℝ) (hcompact:IsCompact (g ⁻¹' Icc a b))
    (hgreg:∀z,g z∈Icc a b→¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g z)
    (hreg₀:∀p,f₀ p∈Icc a b→¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₀ p)
    (hreg₁:∀p,f₁ p∈Icc a b→¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₁ p) :
    HasNativeRegularSlabField U g a b := by
  let J := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  let : SigmaCompactSpace (CappedCylinder (U:Set P)) :=
    SigmaCompactSpace_iff_exists_compact_covering.mpr ⟨K,K.isCompact,K.iUnion_eq⟩
  have hbdy : J.boundary (CappedCylinder (U:Set P)) =
      range (bottom (U:Set P)) ∪ range (top (U:Set P)) := CappedBoundary.boundary_eq_ends U
  have hlocal (x:g ⁻¹' Icc a b) :
      ∃O:Set (CappedCylinder (U:Set P)),x.val∈O ∧ IsOpen O ∧
        ∃W:(z:CappedCylinder (U:Set P))→TangentSpace J z,
          (∀z∈O,NormedSpace.fromTangentSpace (g z) (mfderiv J 𝓘(ℝ,ℝ) g z (W z))=-1) ∧
          ContMDiffOn J J.tangent ∞ (fun z=>(⟨z,W z⟩ : TangentBundle J _)) O ∧
          ∀z∈O,z∈range (bottom (U:Set P)) ∪ range (top (U:Set P))→
            NormedSpace.fromTangentSpace (height U z) (mfderiv J 𝓘(ℝ,ℝ) (height U) z (W z))=0 := by
    by_cases hB : x.val∈range (bottom (U:Set P))
    · obtain ⟨p,hp⟩ := hB
      have hpband : f₀ p∈Icc a b := by
        rw [←hg₀]
        change g (bottom (U:Set P) p)∈Icc a b
        rw [hp]
        exact x.property
      have hpreg : ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₀ x.val.val.1 := by
        rw [←hp]
        exact hreg₀ p hpband
      obtain ⟨O,hxO,hO,_hON,V,hV,hVr,hVh⟩ :=
        exists_bottom_local_field U g f₀ hf₀ NB hNB hBform x.val (hBN ⟨p,hp⟩) hpreg
      exact ⟨O,hxO,hO,V,hVr,hV,fun z hz _=>hVh z hz⟩
    by_cases hT : x.val∈range (top (U:Set P))
    · obtain ⟨p,hp⟩ := hT
      have hpband : f₁ p∈Icc a b := by
        rw [←hg₁]
        change g (top (U:Set P) p)∈Icc a b
        rw [hp]
        exact x.property
      have hxU : x.val.val.1∈U := by rw [←hp]; exact p.property
      have hpreg : ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₁ ⟨x.val.val.1,hxU⟩ := by
        have he : (⟨x.val.val.1,hxU⟩:U)=p := Subtype.ext (congrArg (fun z=>z.val.1) hp).symm
        rw [he]
        exact hreg₁ p hpband
      obtain ⟨O,hxO,hO,_hON,V,hV,hVr,hVh⟩ :=
        exists_top_local_field U g f₁ hf₁ NT hNT hTform x.val (hTN ⟨p,hp⟩) hxU hpreg
      exact ⟨O,hxO,hO,V,hVr,hV,fun z hz _=>hVh z hz⟩
    have hxint : J.IsInteriorPoint x.val :=
      (J.isInteriorPoint_iff_not_isBoundaryPoint x.val).mpr (by
        intro hx
        have he : x.val∈range (bottom (U:Set P)) ∪ range (top (U:Set P)) := hbdy ▸ hx
        exact he.elim hB hT)
    obtain ⟨O,hxO,hO,hOint,V,hV,hVr⟩ :=
      exists_interior_local_field J g hg x.val hxint (hgreg x.val x.property)
    refine ⟨O,hxO,hO,V,hVr,hV,?_⟩
    intro z hz hzb
    exact False.elim (Set.disjoint_left.mp J.disjoint_interior_boundary (hOint hz) (hbdy.symm ▸ hzb))
  obtain ⟨V,hV,hcompactV,hVr,hbounds,hheight⟩ :=
    glue_compact_native_fields J g (height U)
      (range (bottom (U:Set P)) ∪ range (top (U:Set P))) (g ⁻¹' Icc a b) hcompact hlocal
  refine ⟨V,hV,hcompactV,hVr,hbounds,hheight,?_⟩
  intro z hz hzero
  have hrate := hVr z hz
  rw [hzero,map_zero,map_zero] at hrate
  norm_num at hrate

end Poincare4D.RegularSlabFields
