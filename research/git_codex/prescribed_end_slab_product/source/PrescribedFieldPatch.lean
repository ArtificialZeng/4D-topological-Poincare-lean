import PrescribedEndNeighborhood

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.PrescribedFieldPatch
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open NativeFiniteDisjointCancelTargets PrescribedEndSlabTargets PrescribedEndNeighborhood
open NativeFlow NativeBoundaryFlow BoundaryCompatibleSeed
open DifferentialGeometry.Analysis.ODE
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Original F's genuine native curves and end invariance imply tangency of
its OLD field; this does not add tangency to the raw pair's assumptions. -/
theorem old_tangent_ends {a b : ℝ} (data : RawCancelPair (U:=U) g a b) :
    TangentToEnds U (toNativeField data.D.V) := by
  have hh : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ (height U) :=
    contMDiff_subtypeVal_Icc.comp
      (contMDiff_snd.comp (contMDiff_subtype_val (U:=CappedBoundary.cappedOpen U)))
  intro x hx
  have heq : (fun t : ℝ=>height U (data.F.flow t x))=(fun _ : ℝ=>height U x) := by
    funext t
    rcases hx with ⟨y,rfl⟩ | ⟨y,rfl⟩
    · obtain ⟨z,hz⟩ := (data.F.ends (bottom (U:Set P) y) t).1.mpr ⟨y,rfl⟩
      rw [←hz]
      rfl
    · obtain ⟨z,hz⟩ := (data.F.ends (top (U:Set P) y) t).2.mpr ⟨y,rfl⟩
      rw [←hz]
      rfl
  have hd := hasDerivAt_df_comp_integralCurve (height U) hh
    (toNativeField data.D.V) (data.F.native_integral x) 0
  have hz : HasDerivAt (fun t : ℝ=>height U (data.F.flow t x)) 0 0 := by
    rw [heq]
    exact hasDerivAt_const 0 _
  change (mfderiv nativeModel 𝓘(ℝ,ℝ) (height U) x (toNativeField data.D.V x) : ℝ)=0
  have hdd := hd.unique hz
  change (mfderiv nativeModel 𝓘(ℝ,ℝ) (height U) (data.F.flow 0 x)
    (toNativeField data.D.V (data.F.flow 0 x)) : ℝ)=0 at hdd
  rw [data.F.initial] at hdd
  exact hdd

/-- A genuine compact smooth cutoff, equal to one near the compact end-band
and with CLOSED support inside the constructed nonzero-rate neighborhood. -/
theorem exists_end_cutoff {a b : ℝ} {h : CappedCylinder (U:Set P)→ℝ}
    (hh : Continuous h) (hsub : ∀ c : ℝ, IsCompact {x : CappedCylinder (U:Set P) | h x≤c})
    {N : Set (CappedCylinder (U:Set P))} (hN : IsOpen N)
    (hKN : ((range (bottom (U:Set P))∪range (top (U:Set P))) ∩ h ⁻¹' Icc a b)⊆N) :
    ∃ χ : C^∞⟮nativeModel, CappedCylinder (U:Set P); 𝓘(ℝ,ℝ), ℝ⟯,
      IsCompact (tsupport χ) ∧ tsupport χ⊆N ∧
      (∀ x, x∈range (bottom (U:Set P))∪range (top (U:Set P)) → h x∈Icc a b → χ x=1) ∧
      (∀ x, χ x∈Icc (0:ℝ) 1) ∧
      ∃ G : Set (CappedCylinder (U:Set P)), IsOpen G ∧
        ((range (bottom (U:Set P))∪range (top (U:Set P))) ∩ h ⁻¹' Icc a b)⊆G ∧ EqOn χ 1 G := by
  let K := ((range (bottom (U:Set P))∪range (top (U:Set P))) ∩ h ⁻¹' Icc a b)
  have hK : IsCompact K := compact_end_band hh hsub
  let : SigmaCompactSpace (CappedCylinder (U:Set P)) :=
    ActualGlobalSpatialFamilyField.sigmaCompactSpace_of_compact_sublevels hsub
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) :=
    nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (CappedCylinder (U:Set P)) := ChartedSpace.locallyCompactSpace
    (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (CappedCylinder (U:Set P))
  obtain ⟨L,hL,hKL,hLN⟩ := exists_compact_between hK hN hKN
  obtain ⟨χ,hχ1,hχ0,hχ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    nativeModel hK.isClosed hKL (n:=(⊤:ℕ∞))
  have hsupport : tsupport χ⊆L := by
    apply closure_minimal ?_ hL.isClosed
    intro x hx
    by_contra hn
    exact hx (hχ0 x hn)
  refine ⟨χ,hL.of_isClosed_subset (isClosed_tsupport χ) hsupport,
    hsupport.trans hLN,?_,hχ,?_⟩
  · intro x hx hxb
    exact hχ1.self_of_nhdsSet x ⟨hx,hxb⟩
  · exact eventually_nhdsSet_iff_exists.mp hχ1

/-- Patch the actual whole-slab field by the normalized OLD field. Convex
linearity keeps GLOBAL rate bounds; χ=1 makes the actual end-band field DV.
Compact native completeness is supplied by the existing genuine producer. -/
theorem exists_prescribed_field_near (D₀ : OriginalMorseData U g f₀ f₁)
    {a b : ℝ} (data : RawCancelPair (U:=U) g a b)
    {h : CappedCylinder (U:Set P)→ℝ}
    (hd : RelativeCancelledHeight (g:=g) (f₀:=f₀) (f₁:=f₁) a b h) :
    ∃ S : PrescribedField data h, ∃ G : Set (CappedCylinder (U:Set P)),
      IsOpen G ∧ ((range (bottom (U:Set P))∪range (top (U:Set P))) ∩ h ⁻¹' Icc a b)⊆G ∧
      (∀ x∈G, h x∈Icc a b → S.V x=toNativeField data.D.V x) := by
  obtain ⟨hBreg,hTreg⟩ := CancelledEndRegularity.nativeOriginalEndBandRegularTarget_holds D₀ a b data
  obtain ⟨B,hB,hBc,hBr,hBb,hBt,_⟩ :=
    ActualNativeRegularSlabProducts.exists_actual_native_regular_slab_field
      U h f₀ f₁ hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2.1 hd.2.2.2.2.2.2.1
      a b hd.2.2.2.2.2.2.2.1 hBreg hTreg
  change ∀ x, h x∈Icc a b → nativeRate h B x = -1 at hBr
  change ∀ x, -1≤nativeRate h B x ∧ nativeRate h B x≤0 at hBb
  change ∀ x, x∈range (bottom (U:Set P))∪range (top (U:Set P)) →
    (mfderiv nativeModel 𝓘(ℝ,ℝ) (height U) x (B x) : ℝ)=0 at hBt
  obtain ⟨N,hN,hKN,hA,hAr,hAe⟩ := normalized_old_neighborhood D₀ data hd
  obtain ⟨M,hM,hEM,_,hMr⟩ := old_unit_open_neighborhood D₀ data hd
  obtain ⟨χ,hχc,hχN,hχ1,hχ,G,hG,hKG,hχG⟩ :=
    exists_end_cutoff hd.2.2.2.1.continuous hd.2.2.2.2.1
      (hN.inter hM) (fun x hx=>⟨hKN hx,hEM hx.1⟩)
  let A := normalizedOld data h
  let V : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x :=
    fun x=>χ x • A x + (1-χ x) • B x
  have hsA : ContMDiff nativeModel nativeModel.tangent ∞
      (fun x=>(⟨x,χ x • A x⟩ : TangentBundle nativeModel _)) :=
    ContMDiffOn.smul_section_of_tsupport (I:=nativeModel)
      (V:=fun x : CappedCylinder (U:Set P)=>TangentSpace nativeModel x)
      χ.contMDiff.contMDiffOn (hN.inter hM) hχN (hA.mono inter_subset_left)
  have hsB : ContMDiff nativeModel nativeModel.tangent ∞
      (fun x=>(⟨x,(1-χ x) • B x⟩ : TangentBundle nativeModel _)) :=
    ContMDiff.smul_section (I:=nativeModel)
      (V:=fun x : CappedCylinder (U:Set P)=>TangentSpace nativeModel x)
      (contMDiff_const.sub χ.contMDiff) hB
  have hs : ContMDiff nativeModel nativeModel.tangent ∞
      (fun x=>(⟨x,V x⟩ : TangentBundle nativeModel _)) :=
    ContMDiff.add_section (I:=nativeModel)
      (V:=fun x : CappedCylinder (U:Set P)=>TangentSpace nativeModel x) hsA hsB
  have hc : IsCompact (tsupport V) := by
    apply (hχc.union hBc).of_isClosed_subset (isClosed_tsupport V)
    apply closure_minimal ?_ (isClosed_tsupport χ |>.union (isClosed_tsupport B))
    intro x hx
    by_contra hn
    have hχ0 : χ x=0 := image_eq_zero_of_notMem_tsupport (fun hm=>hn (Or.inl hm))
    have hB0 : B x=0 := by
      by_contra hB0
      exact hn (Or.inr (subset_closure hB0))
    exact hx (by simp [V,hχ0,hB0])
  have hrate (x : CappedCylinder (U:Set P)) :
      nativeRate h V x=χ x*nativeRate h A x+(1-χ x)*nativeRate h B x := by
    change (mfderiv nativeModel 𝓘(ℝ,ℝ) h x (χ x • A x+(1-χ x) • B x) : ℝ)=_
    rw [map_add,map_smul,map_smul]
    rfl
  have hr : ∀ x, h x∈Icc a b → nativeRate h V x = -1 := by
    intro x hx
    rw [hrate]
    by_cases hc0 : χ x=0
    · simpa only [hc0,zero_mul,sub_zero,one_mul,zero_add] using hBr x hx
    · have hxN := hχN (subset_closure hc0)
      rw [hAr x hxN.1,hBr x hx]
      ring
  have hb : ∀ x, -1≤nativeRate h V x ∧ nativeRate h V x≤0 := by
    intro x
    rw [hrate]
    by_cases hc0 : χ x=0
    · simpa only [hc0,zero_mul,sub_zero,one_mul,zero_add] using hBb x
    · have hxN := hχN (subset_closure hc0)
      rw [hAr x hxN.1]
      have ht := hχ x
      have hbt := hBb x
      constructor <;> nlinarith [ht.1,mul_nonneg (sub_nonneg.mpr ht.2) (show 0≤nativeRate h B x+1 by linarith [hbt.1]),
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hbt.2]
  have ht : TangentToEnds U V := by
    intro x hx
    change (mfderiv nativeModel 𝓘(ℝ,ℝ) (height U) x (χ x • A x+(1-χ x) • B x) : ℝ)=0
    rw [map_add,map_smul,map_smul]
    have hAt : (mfderiv nativeModel 𝓘(ℝ,ℝ) (height U) x (A x) : ℝ)=0 := by
      change (mfderiv nativeModel 𝓘(ℝ,ℝ) (height U) x
        (-(nativeRate h (toNativeField data.D.V) x)⁻¹ • toNativeField data.D.V x) : ℝ)=0
      have ha0 : (mfderiv nativeModel 𝓘(ℝ,ℝ) (height U) x (toNativeField data.D.V x) : ℝ)=0 :=
        old_tangent_ends data x hx
      rw [map_smul,ha0,smul_zero]
    rw [hAt,hBt x hx]
    simp
  let S : PrescribedField data h :=
          { V := V
            smooth := hs
            compact := hc
            rate := hr
            bounds := hb
            tangent := ht
            complete := exists_capped_complete_solution_family U V hs ht hc
            prescribed := by
              intro x hx hxb
              dsimp [V]
              rw [hχ1 x hx hxb]
              simpa using hAe x hx hxb }
  refine ⟨S,G∩M,hG.inter hM,fun x hx=>⟨hKG hx,hEM hx.1⟩,?_⟩
  intro x hx hxb
  change χ x • A x+(1-χ x) • B x=toNativeField data.D.V x
  rw [hχG hx.1]
  have hAx : A x=toNativeField data.D.V x := by
    dsimp [A,normalizedOld]
    rw [hMr x hx.2 hxb]
    simp
  simpa using hAx

theorem exists_prescribed_field (D₀ : OriginalMorseData U g f₀ f₁)
    {a b : ℝ} (data : RawCancelPair (U:=U) g a b)
    {h : CappedCylinder (U:Set P)→ℝ}
    (hd : RelativeCancelledHeight (g:=g) (f₀:=f₀) (f₁:=f₁) a b h) :
    Nonempty (PrescribedField data h) := by
  obtain ⟨S,_⟩ := exists_prescribed_field_near D₀ data hd
  exact ⟨S⟩

theorem nativePrescribedUnitFieldTarget_holds :
    nativePrescribedUnitFieldTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) := by
  intro D₀ a b data
  obtain ⟨h,hd⟩ := exists_relative_cancelled_height D₀ data
  exact ⟨h,hd,exists_prescribed_field D₀ data hd⟩

end Poincare4D.NativeRelativeCriticalSwap.PrescribedFieldPatch
