import NativeClusterGeometry

noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace Function Manifold
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeFiniteCluster
open NativeComparisonTransport ProperJointHandles
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism BoundaryCompatibleSeed RegularSlabFields
open NativeCriticalAttachment ProperMorseHandleCharts

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P)
private local instance chartedCap : ChartedSpace Euclidean4 U :=
  TopologicalSpace.Opens.instChartedSpace (s:=U)

/-- Actual local normalized spatial fields for the finite aggregate. All
comparison regularity and collar formulas are proved by NativeClusterGeometry. -/
theorem exists_cluster_local_fields
    (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hf₀ : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ f₀)
    (hf₁ : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ f₁)
    {u v c : ℝ} {N : Set (CappedCylinder (U:Set P))}
    {F : JointFamily U g f₀ f₁ u v N} (C : ClusterScales U F c)
    (hg₀ : g∘bottom (U:Set P)=f₀) (hg₁ : g∘top (U:Set P)=f₁)
    (hforms : ∃NB NT : Set (CappedCylinder (U:Set P)), IsOpen NB ∧ IsOpen NT ∧
      range (bottom (U:Set P))⊆NB ∧ range (top (U:Set P))⊆NT ∧
      EqOn g (bottomForm U f₀) NB ∧ (∀z∈NT,z.val.1∈U) ∧ EqOn g (topForm U f₁) NT)
    (z : CappedCylinder (U:Set P)×ℝ)
    (hz : |C.family z.2 z.1|≤2*(C.b/200) ∧ z.2∈Icc 0 1) :
    ∃O : Set (CappedCylinder (U:Set P)×ℝ),z∈O ∧ IsOpen O ∧
      ∃Z : (y:CappedCylinder (U:Set P)×ℝ)→TangentSpace (nativeModel.prod 𝓘(ℝ,ℝ)) y,
        ContMDiffOn (nativeModel.prod 𝓘(ℝ,ℝ)) (nativeModel.prod 𝓘(ℝ,ℝ)).tangent ∞
          (fun y=>(⟨y,Z y⟩ : TangentBundle (nativeModel.prod 𝓘(ℝ,ℝ)) _)) O ∧
        (∀y∈O,(Z y).2=0) ∧
        (∀y∈O,(mfderiv nativeModel 𝓘(ℝ,ℝ) (C.family y.2)
          y.1 (Z y).1 : ℝ)=-1) ∧
        ∀y∈O,y.1∈range (bottom (U:Set P)) ∪ range (top (U:Set P)) →
          (mfderiv nativeModel 𝓘(ℝ,ℝ) (height U) y.1 (Z y).1 : ℝ)=0 := by
  let F : CappedCylinder (U:Set P)×ℝ→ℝ :=
    fun y=>C.family y.2 y.1
  obtain ⟨NB,NT,hNB,hNT,hBN,hTN,hB,_hTU,hTop,hshiftB,hshiftT⟩ := C.product_germs hforms
  obtain ⟨hbottom,htop⟩ := C.end_values hg₀ hg₁
  by_cases hb : z.1∈range (bottom (U:Set P))
  · obtain ⟨p,hp⟩ := hb
    have hpstrip : |f₀ p-c+(C.b/4)*(1-2*z.2)|≤2*(C.b/200) := by
      rw [←hbottom z.2 p,hp]
      exact hz.1
    have hpreg : ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₀ z.1.val.1 := by
      rw [←hp]
      exact C.bottom_regular p (original_band_of_shifted_strip _ _ _ _ _ _
        (by have hb:=C.b_pos; positivity : 0≤C.b/4) C.width hz.2 hpstrip)
    obtain ⟨O,hzO,hO,hON,V,hV,hVr,hVh⟩ :=
      exists_bottom_local_field U g f₀ hf₀ NB hNB hB z.1 (hBN ⟨p,hp⟩) hpreg
    obtain ⟨Z,hZ,hZt,hZr,hZh⟩ := lift_local_shift_field nativeModel F g (height U) hg NB hNB
      (fun s=>-c+(C.b/4)*(1-2*s)) hshiftB O hO hON V hV hVr hVh
    exact ⟨O ×ˢ univ,⟨hzO,mem_univ _⟩,hO.prod isOpen_univ,
      Z,hZ,hZt,hZr,fun y hy _=>hZh y hy⟩
  by_cases ht : z.1∈range (top (U:Set P))
  · obtain ⟨p,hp⟩ := ht
    have hpstrip : |f₁ p-c+(C.b/4)*(1-2*z.2)|≤2*(C.b/200) := by
      rw [←htop z.2 p,hp]
      exact hz.1
    have hxU : z.1.val.1∈U := by rw [←hp]; exact p.property
    have hpreg : ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₁ ⟨z.1.val.1,hxU⟩ := by
      have he : (⟨z.1.val.1,hxU⟩:U)=p := Subtype.ext (congrArg (fun y=>y.val.1) hp).symm
      rw [he]
      exact C.top_regular p (original_band_of_shifted_strip _ _ _ _ _ _
        (by have hb:=C.b_pos; positivity : 0≤C.b/4) C.width hz.2 hpstrip)
    obtain ⟨O,hzO,hO,hON,V,hV,hVr,hVh⟩ :=
      exists_top_local_field U g f₁ hf₁ NT hNT hTop z.1 (hTN ⟨p,hp⟩) hxU hpreg
    obtain ⟨Z,hZ,hZt,hZr,hZh⟩ := lift_local_shift_field nativeModel F g (height U) hg NT hNT
      (fun s=>-c+(C.b/4)*(1-2*s)) hshiftT O hO hON V hV hVr hVh
    exact ⟨O ×ˢ univ,⟨hzO,mem_univ _⟩,hO.prod isOpen_univ,
      Z,hZ,hZt,hZr,fun y hy _=>hZh y hy⟩
  have hbdy : nativeModel.boundary (CappedCylinder (U:Set P))=
      range (bottom (U:Set P)) ∪ range (top (U:Set P)) := CappedBoundary.boundary_eq_ends U
  have hxint : nativeModel.IsInteriorPoint z.1 :=
    (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint z.1).mpr (by
      intro hx
      have he : z.1∈range (bottom (U:Set P)) ∪ range (top (U:Set P)) := hbdy ▸ hx
      exact he.elim hb ht)
  obtain ⟨O,hzO,hO,hOint,Z,hZ,hZt,hZr⟩ := exists_interior_family_field nativeModel F
    (C.smooth_family hg) z.1 z.2 hxint (C.family_regular hg hz.2 hz.1)
  refine ⟨O,hzO,hO,Z,hZ,hZt,hZr,?_⟩
  intro y hy hyb
  exact False.elim (Set.disjoint_left.mp nativeModel.disjoint_interior_boundary
    (hOint hy).1 (hbdy.symm ▸ hyb))

/-- Construct the actual compact normalized family, tangent to both old ends,
by constrained partition-of-unity gluing on the entire aggregate thin strip. -/
theorem exists_native_cluster_family_field
    (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hf₀ : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ f₀)
    (hf₁ : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ f₁)
    (exhaustion : CompactExhaustion (CappedCylinder (U:Set P)))
    {u v c : ℝ} {N : Set (CappedCylinder (U:Set P))}
    {F : JointFamily U g f₀ f₁ u v N} (C : ClusterScales U F c)
    (p : LevelCluster U g u v c) (hpg : IsProperMap g)
    (hg₀ : g∘bottom (U:Set P)=f₀) (hg₁ : g∘top (U:Set P)=f₁)
    (hforms : ∃NB NT : Set (CappedCylinder (U:Set P)), IsOpen NB ∧ IsOpen NT ∧
      range (bottom (U:Set P))⊆NB ∧ range (top (U:Set P))⊆NT ∧
      EqOn g (bottomForm U f₀) NB ∧ (∀z∈NT,z.val.1∈U) ∧ EqOn g (topForm U f₁) NT) :
    Nonempty (SpatialFamilyField U
      (fun z=>C.family z.2 z.1)
      {z | |C.family z.2 z.1|≤2*(C.b/200) ∧ z.2∈Icc 0 1}) := by
  let W := CappedCylinder (U:Set P)
  let F : W×ℝ→ℝ := fun z=>C.family z.2 z.1
  let K : Set (W×ℝ) := {z | |F z|≤2*(C.b/200) ∧ z.2∈Icc 0 1}
  let : SigmaCompactSpace W :=
    SigmaCompactSpace_iff_exists_compact_covering.mpr
      ⟨exhaustion,exhaustion.isCompact,exhaustion.iUnion_eq⟩
  let rate : (z:W×ℝ)→TangentSpace (nativeModel.prod 𝓘(ℝ,ℝ)) z→L[ℝ]ℝ := fun z=>
    (mfderiv nativeModel 𝓘(ℝ,ℝ) (fun x=>F (x,z.2)) z.1 : TangentSpace nativeModel z.1→L[ℝ]ℝ).comp
      (ContinuousLinearMap.fst ℝ (TangentSpace nativeModel z.1) ℝ)
  let L : Bool→(z:W×ℝ)→TangentSpace (nativeModel.prod 𝓘(ℝ,ℝ)) z→L[ℝ]ℝ := fun b z=>
    if b then (mfderiv nativeModel 𝓘(ℝ,ℝ) (height U) z.1 : TangentSpace nativeModel z.1→L[ℝ]ℝ).comp
      (ContinuousLinearMap.fst ℝ (TangentSpace nativeModel z.1) ℝ)
    else ContinuousLinearMap.snd ℝ (TangentSpace nativeModel z.1) ℝ
  let B : Bool→Set (W×ℝ) := fun b=>if b then
    (range (bottom (U:Set P)) ∪ range (top (U:Set P))) ×ˢ univ else univ
  have hlocal : ∀z:K,∃O:Set (W×ℝ),z.val∈O ∧ IsOpen O ∧
      ∃Z:(y:W×ℝ)→TangentSpace (nativeModel.prod 𝓘(ℝ,ℝ)) y,
        (∀y∈O,rate y (Z y)=-1) ∧
        ContMDiffOn (nativeModel.prod 𝓘(ℝ,ℝ)) (nativeModel.prod 𝓘(ℝ,ℝ)).tangent ∞
          (fun y=>(⟨y,Z y⟩ : TangentBundle (nativeModel.prod 𝓘(ℝ,ℝ)) _)) O ∧
        ∀i y,y∈O→y∈B i→L i y (Z y)=0 := by
    intro z
    obtain ⟨O,hzO,hO,Z,hZ,hZt,hZr,hZh⟩ :=
      exists_cluster_local_fields U g f₀ f₁ hg hf₀ hf₁ C hg₀ hg₁ hforms z.val z.property
    refine ⟨O,hzO,hO,Z,hZr,hZ,?_⟩
    intro i y hy hyB
    cases i with
    | false => exact hZt y hy
    | true => exact hZh y hy hyB.1
  obtain ⟨Z,hZ,hZcompact,hZrate,hZbounds,hZconstraints⟩ :=
    glue_compact_fields_with_constraints (nativeModel.prod 𝓘(ℝ,ℝ)) rate Bool L B K (C.compact_strip p hg hpg) hlocal
  let V : (z:W×ℝ)→TangentSpace nativeModel z.1 := fun z=>(Z z).1
  have hZtime : ∀z,(Z z).2=0 := fun z=>hZconstraints false z (mem_univ _)
  have hlift : (fun z=>(⟨z,(V z,0)⟩ : TangentBundle (nativeModel.prod 𝓘(ℝ,ℝ)) (W×ℝ))) =
      (fun z=>(⟨z,Z z⟩ : TangentBundle (nativeModel.prod 𝓘(ℝ,ℝ)) (W×ℝ))) := by
    funext z
    exact congrArg (fun v:TangentSpace (nativeModel.prod 𝓘(ℝ,ℝ)) z=>
      (⟨z,v⟩ : TangentBundle (nativeModel.prod 𝓘(ℝ,ℝ)) (W×ℝ))) (Prod.ext rfl (hZtime z).symm)
  refine ⟨{ V := V
            smooth := ?_
            lift_smooth := hlift.symm ▸ hZ
            compact_support := ?_
            rate := hZrate
            rate_bounds := hZbounds
            tangent_ends := fun z hz=>hZconstraints true z ⟨hz,mem_univ _⟩
            nonzero := ?_ }⟩
  · exact ((contMDiff_equivTangentBundleProd (I:=nativeModel) (I':=𝓘(ℝ,ℝ)) (n:=∞)).comp hZ).fst
  · apply hZcompact.of_isClosed_subset (isClosed_tsupport V)
    apply closure_mono
    intro z hz hzero
    exact hz (congrArg Prod.fst hzero)
  · intro z hz hzero
    have hr := hZrate z hz
    change NormedSpace.fromTangentSpace (F z)
      (mfderiv nativeModel 𝓘(ℝ,ℝ) (fun x=>F (x,z.2)) z.1 (V z))=-1 at hr
    rw [hzero,map_zero,map_zero] at hr
    norm_num at hr

end Poincare4D.NativeFiniteCluster
