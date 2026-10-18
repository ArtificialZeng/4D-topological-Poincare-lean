import CappedComparisonLocalFields
import NativeConstrainedFieldGluing

noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace Function Manifold
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeComparisonTransport
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism BoundaryCompatibleSeed RegularSlabFields
open NativeCriticalAttachment ProperMorseHandleCharts

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P)
private local instance chartedCap : ChartedSpace Euclidean4 U :=
  TopologicalSpace.Opens.instChartedSpace (s:=U)


variable [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]

/-- Output of the actual native construction. This is a family of spatial
fields on the unchanged W, not a flow or an assumed crossing map. -/
structure SpatialFamilyField
    (F : CappedCylinder (U:Set P)×ℝ→ℝ) (K : Set (CappedCylinder (U:Set P)×ℝ)) where
  V : (z:CappedCylinder (U:Set P)×ℝ)→TangentSpace nativeModel z.1
  smooth : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) nativeModel.tangent ∞
    (fun z=>(⟨z.1,V z⟩ : TangentBundle nativeModel _))
  lift_smooth : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) (nativeModel.prod 𝓘(ℝ,ℝ)).tangent ∞
    (fun z=>(⟨z,(V z,0)⟩ : TangentBundle (nativeModel.prod 𝓘(ℝ,ℝ)) _))
  compact_support : IsCompact (tsupport V)
  rate : ∀z∈K,(mfderiv nativeModel 𝓘(ℝ,ℝ) (fun x=>F (x,z.2)) z.1 (V z) : ℝ)=-1
  rate_bounds : ∀z,-1≤NormedSpace.fromTangentSpace (F z)
      (mfderiv nativeModel 𝓘(ℝ,ℝ) (fun x=>F (x,z.2)) z.1 (V z)) ∧
    NormedSpace.fromTangentSpace (F z)
      (mfderiv nativeModel 𝓘(ℝ,ℝ) (fun x=>F (x,z.2)) z.1 (V z))≤0
  tangent_ends : ∀z,z.1∈range (bottom (U:Set P)) ∪ range (top (U:Set P)) →
    (mfderiv nativeModel 𝓘(ℝ,ℝ) (height U) z.1 (V z) : ℝ)=0
  nonzero : ∀z∈K,V z≠0


/-- Construct the missing normalized native comparison family from the
original smooth data, the actual rounded attachment, and genuine original
three-stratum regularity conditions. Neither a field nor a flow is an input. -/
theorem exists_native_comparison_family_field
    (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hf₀ : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ f₀)
    (hf₁ : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ f₁)
    (exhaustion : CompactExhaustion (CappedCylinder (U:Set P)))
    {k : ℕ} {hk : k≤5} {c a : ℝ} {D : MorseChart 5 k hk c fiveModel g}
    {S : Set (CappedCylinder (U:Set P))} (T : InteriorRounding U g f₀ f₁ D S a)
    (hreg : ∀x,g x∈Icc (c-a) (c+a) → x=D.p ∨ ¬IsCriticalPointAt nativeModel g x)
    (hr₀ : ∀x,f₀ x∈Icc (c-a) (c+a) → ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₀ x)
    (hr₁ : ∀x,f₁ x∈Icc (c-a) (c+a) → ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₁ x) :
    Nonempty (SpatialFamilyField U
      (fun z=>comparisonFamily (roundingChart D) T.q z.2 z.1)
      {z | |comparisonFamily (roundingChart D) T.q z.2 z.1|≤2*T.q.τ ∧ z.2∈Icc 0 1}) := by
  let W := CappedCylinder (U:Set P)
  let F : W×ℝ→ℝ := fun z=>comparisonFamily (roundingChart D) T.q z.2 z.1
  let K : Set (W×ℝ) := {z | |F z|≤2*T.q.τ ∧ z.2∈Icc 0 1}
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
      exists_comparison_local_fields U g f₀ f₁ hg hf₀ hf₁ T hreg hr₀ hr₁ z.val z.property
    refine ⟨O,hzO,hO,Z,hZr,hZ,?_⟩
    intro i y hy hyB
    cases i with
    | false => exact hZt y hy
    | true => exact hZh y hy hyB.1
  obtain ⟨Z,hZ,hZcompact,hZrate,hZbounds,hZconstraints⟩ :=
    glue_compact_fields_with_constraints (nativeModel.prod 𝓘(ℝ,ℝ)) rate Bool L B K T.compact_family_strip hlocal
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
end Poincare4D.NativeComparisonTransport
