import LocalSpatialFieldContract

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualGlobalSpatialFamilyField
open ProperCobordism NativeComparisonTransport DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P)

omit [T2Space P] in
/-- At actual native interior points, existing interior coordinates produce
exactly the local contract needed by the original partition, without a
boundaryless atlas on W or an assumed field. -/
theorem interior_local_spatial_field
    (H : CappedCylinder (U : Set P) × ℝ → ℝ)
    (hH : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ H)
    (z : CappedCylinder (U : Set P) × ℝ)
    (hint : nativeModel.IsInteriorPoint z.1)
    (hreg : mfderiv nativeModel 𝓘(ℝ,ℝ) (fun y => H (y,z.2)) z.1 ≠ 0) :
    LocalSpatialFieldAt U H z := by
  obtain ⟨O,hz,hO,hOi,Z,hZ,hZt,hZr⟩ :=
    exists_interior_family_field nativeModel H hH z.1 z.2 hint hreg
  refine ⟨O,hz,hO,fun y => (Z y).1,?_,hZr,?_⟩
  · exact contMDiff_fst.comp_contMDiffOn
      ((contMDiff_equivTangentBundleProd (I:=nativeModel) (I':=𝓘(ℝ,ℝ))
        (n:=∞)).comp_contMDiffOn hZ)
  · intro y hy hyb
    have hbdy : nativeModel.boundary (CappedCylinder (U : Set P)) =
        range (bottom (U : Set P)) ∪ range (top (U : Set P)) :=
      CappedBoundary.boundary_eq_ends U
    exact False.elim (Set.disjoint_left.mp nativeModel.disjoint_interior_boundary
      (hOi hy).1 (hbdy.symm ▸ hyb))

omit [T2Space P] in
/-- Actual end/interior classification. Only the two missing local boundary
producers remain explicit parameters. They are not an assumption that a
complete field, flow, or desired homeomorphism already exists. -/
theorem local_spatial_fields_of_boundary_inputs
    (H : CappedCylinder (U : Set P) × ℝ → ℝ)
    (hH : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ H)
    (K : Set (CappedCylinder (U : Set P) × ℝ))
    (hreg : ∀ z ∈ K, mfderiv nativeModel 𝓘(ℝ,ℝ) (fun y => H (y,z.2)) z.1 ≠ 0)
    (hBreg : ∀ s (x : P), (bottom (U : Set P) x,s) ∈ K →
      mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) (fun y : P => H (bottom (U : Set P) y,s)) x ≠ 0)
    (hTreg : ∀ s (x : U), (top (U : Set P) x,s) ∈ K →
      mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) (fun y : U => H (top (U : Set P) y,s)) x ≠ 0)
    (bottomLocal : ∀ s (x : P),
      mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) (fun y : P => H (bottom (U : Set P) y,s)) x ≠ 0 →
      LocalSpatialFieldAt U H (bottom (U : Set P) x,s))
    (topLocal : ∀ s (x : U),
      mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) (fun y : U => H (top (U : Set P) y,s)) x ≠ 0 →
      LocalSpatialFieldAt U H (top (U : Set P) x,s)) :
    ∀ z ∈ K, LocalSpatialFieldAt U H z := by
  intro z hz
  by_cases hb : z.1 ∈ range (bottom (U : Set P))
  · obtain ⟨x,hx⟩ := hb
    have he : (bottom (U : Set P) x,z.2) = z := Prod.ext hx rfl
    simpa only [he] using bottomLocal z.2 x (hBreg z.2 x (he.symm ▸ hz))
  by_cases ht : z.1 ∈ range (top (U : Set P))
  · obtain ⟨x,hx⟩ := ht
    have he : (top (U : Set P) x,z.2) = z := Prod.ext hx rfl
    simpa only [he] using topLocal z.2 x (hTreg z.2 x (he.symm ▸ hz))
  have hbdy : nativeModel.boundary (CappedCylinder (U : Set P)) =
      range (bottom (U : Set P)) ∪ range (top (U : Set P)) :=
    CappedBoundary.boundary_eq_ends U
  have hint : nativeModel.IsInteriorPoint z.1 :=
    (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint z.1).mpr (by
      intro h
      have he : z.1 ∈ range (bottom (U : Set P)) ∪ range (top (U : Set P)) :=
        hbdy ▸ h
      exact he.elim hb ht)
  exact interior_local_spatial_field U H hH z hint (hreg z hz)

/-- Reuse the original native constrained partition to construct the existing
SpatialFamilyField once local data on a compact joint set are proved. The
whole field, compact support and global rate bounds are outputs. -/
theorem spatial_family_field_of_local_inputs
    (H : CappedCylinder (U : Set P) × ℝ → ℝ)
    (K : Set (CappedCylinder (U : Set P) × ℝ)) (hK : IsCompact K)
    [SigmaCompactSpace (CappedCylinder (U : Set P))]
    (hlocal : ∀ z ∈ K, LocalSpatialFieldAt U H z) :
    Nonempty (SpatialFamilyField U H K) := by
  let W := CappedCylinder (U : Set P)
  let rate : (z : W×ℝ) → TangentSpace (nativeModel.prod 𝓘(ℝ,ℝ)) z →L[ℝ] ℝ := fun z =>
    (mfderiv nativeModel 𝓘(ℝ,ℝ) (fun x => H (x,z.2)) z.1 : TangentSpace nativeModel z.1 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ (TangentSpace nativeModel z.1) ℝ)
  let L : Bool → (z : W×ℝ) → TangentSpace (nativeModel.prod 𝓘(ℝ,ℝ)) z →L[ℝ] ℝ := fun b z =>
    if b then (mfderiv nativeModel 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U) z.1 :
      TangentSpace nativeModel z.1 →L[ℝ] ℝ).comp
        (ContinuousLinearMap.fst ℝ (TangentSpace nativeModel z.1) ℝ)
    else ContinuousLinearMap.snd ℝ (TangentSpace nativeModel z.1) ℝ
  let B : Bool → Set (W×ℝ) := fun b => if b then
    (range (bottom (U : Set P)) ∪ range (top (U : Set P))) ×ˢ univ else univ
  have hpartition : ∀ z : K, ∃ O : Set (W×ℝ), z.val ∈ O ∧ IsOpen O ∧
      ∃ Z : (y : W×ℝ) → TangentSpace (nativeModel.prod 𝓘(ℝ,ℝ)) y,
        (∀ y ∈ O, rate y (Z y) = -1) ∧
        ContMDiffOn (nativeModel.prod 𝓘(ℝ,ℝ)) (nativeModel.prod 𝓘(ℝ,ℝ)).tangent ∞
          (fun y => (⟨y,Z y⟩ : TangentBundle (nativeModel.prod 𝓘(ℝ,ℝ)) _)) O ∧
        ∀ i y, y ∈ O → y ∈ B i → L i y (Z y) = 0 := by
    intro z
    obtain ⟨O,hz,hO,Z,hZ,hZt,hZr,hZh⟩ := (hlocal z.val z.property).suspension U
    refine ⟨O,hz,hO,Z,hZr,hZ,?_⟩
    intro i y hy hyB
    cases i with
    | false => exact hZt y hy
    | true => exact hZh y hy hyB.1
  obtain ⟨Z,hZ,hZcompact,hZrate,hZbounds,hZconstraints⟩ :=
    glue_compact_fields_with_constraints (nativeModel.prod 𝓘(ℝ,ℝ)) rate Bool L B K hK hpartition
  let V : (z : W×ℝ) → TangentSpace nativeModel z.1 := fun z => (Z z).1
  have hZtime : ∀ z, (Z z).2 = 0 := fun z => hZconstraints false z (mem_univ _)
  have hlift : (fun z => (⟨z,(V z,0)⟩ : TangentBundle (nativeModel.prod 𝓘(ℝ,ℝ)) (W×ℝ))) =
      (fun z => (⟨z,Z z⟩ : TangentBundle (nativeModel.prod 𝓘(ℝ,ℝ)) (W×ℝ))) := by
    funext z
    exact congrArg (fun v : TangentSpace (nativeModel.prod 𝓘(ℝ,ℝ)) z =>
      (⟨z,v⟩ : TangentBundle (nativeModel.prod 𝓘(ℝ,ℝ)) (W×ℝ))) (Prod.ext rfl (hZtime z).symm)
  refine ⟨{ V := V
            smooth := ?_
            lift_smooth := hlift.symm ▸ hZ
            compact_support := ?_
            rate := hZrate
            rate_bounds := hZbounds
            tangent_ends := fun z hz => hZconstraints true z ⟨hz,mem_univ _⟩
            nonzero := ?_ }⟩
  · exact ((contMDiff_equivTangentBundleProd (I:=nativeModel) (I':=𝓘(ℝ,ℝ)) (n:=∞)).comp hZ).fst
  · apply hZcompact.of_isClosed_subset (isClosed_tsupport V)
    apply closure_mono
    intro z hz hzero
    exact hz (congrArg Prod.fst hzero)
  · intro z hz hzero
    have hr := hZrate z hz
    change (mfderiv nativeModel 𝓘(ℝ,ℝ) (fun x => H (x,z.2)) z.1 (V z) : ℝ) = -1 at hr
    rw [hzero,map_zero] at hr
    have hbad : (0 : ℝ) = -1 := hr
    norm_num at hbad

end Poincare4D.ActualGlobalSpatialFamilyField
