import B2CIntrinsicPairWindowR3b
import B2CCompactWindowBackgroundR3
import B2CNormalizeReferenceR3

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S.StandaloneR3b
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism Section10Skeleton NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open DifferentialGeometry.Topology.Morse.CellAttachment
open ActualGlobalSpatialFamilyField ActualUnconditionalSpatialFamilyField

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}

omit [T2Space P] in
/-- A true original critical point has the precise normal chart required
by gradient-strip constructions, entirely inside a prescribed ORIGINAL
open neighborhood, while the whole native W retains its physical boundary. -/
private theorem intrinsic_chart_at_interior_point
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (p : CappedCylinder (U : Set P)) (hpint : nativeModel.IsInteriorPoint p)
    (hnd : IsNondegenerateCriticalPointAt nativeModel g p)
    (O : Set (CappedCylinder (U:Set P))) (hO : IsOpen O) (hpO : p∈O)
    (R₀ : ℝ) (hR₀ : 0<R₀) :
    ∃d : MorseNormalChart fiveModel g p,
      d.R≤R₀ ∧ 8*d.r₀<d.R ∧
      d.χ '' Metric.ball 0 d.R' ⊆ O ∧
      ∀x∈d.χ '' Metric.ball 0 d.R', nativeModel.IsInteriorPoint x := by
  let W := CappedCylinder (U:Set P)
  let : IsManifold fiveModel ∞ W := by
    change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ W
    infer_instance
  let e : W ≃ₘ^∞⟮nativeModel,fiveModel⟯ W :=
    ContinuousLinearEquiv.toTransContinuousLinearEquiv nativeModel W fiveCoordinates
  have hInt (x:W) : nativeModel.IsInteriorPoint x ↔ fiveModel.IsInteriorPoint x :=
    (e.isLocalDiffeomorph x).isInteriorPoint_iff (by simp)
  have hg5 : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g :=
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
      (I:=nativeModel) fiveCoordinates).mpr hg
  have hnd5 : IsNondegenerateCriticalPointAt fiveModel g p :=
    (DifferentialGeometry.Morse.isNondegenerateCriticalPointAt_transContinuousLinearEquiv_iff nativeModel
      fiveCoordinates hg hpint).mpr hnd
  obtain ⟨D,hDp,h0,hpt,hDO,hDI,hnorm⟩ := exists_morse_chart_in fiveModel hg5 p
    ((hInt p).mp hpint) (morseIndex fiveModel g p) (morseIndex_le p) hnd5 rfl O hO hpO
  obtain ⟨d,hdχ,hdk,hdR,hdr⟩ := exists_normal_chart_of_handle_chart D hDp rfl R₀ hR₀
  refine ⟨d,hdR,hdr,?_,?_⟩
  · rintro x ⟨y,hy,rfl⟩
    apply hDO
    rw [←hdχ]
    exact d.χ.map_source (d.hball hy)
  · intro x hx
    apply (hInt x).mpr
    apply hDI
    obtain ⟨y,hy,rfl⟩ := hx
    rw [←hdχ]
    exact d.χ.map_source (d.hball hy)

/-- The regular background is assembled on one compact subset. The only
end tests are for points of that subset, and all regularity tests are local. -/
theorem intrinsic_regular_backgroundR3b [SigmaCompactSpace (W U)]
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (K : Set (W U)) (hK : IsCompact K)
    (hreg : ∀ x ∈ K, ¬ IsCriticalPointAt nativeModel g x)
    (hLower : ∀ x : P, bottom (U : Set P) x ∈ K →
      ¬ IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun y : P => g (bottom (U:Set P) y)) x)
    (hUpper : ∀ x : U, top (U : Set P) x ∈ K →
      ¬ IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun y : U => g (top (U:Set P) y)) x) :
    Nonempty (NativeRegularBackground U g K) := by
  let H : W U × ℝ → ℝ := fun z => g z.1
  let J : Set (W U × ℝ) := K ×ˢ ({0} : Set ℝ)
  have hH : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ H :=
    hg.comp contMDiff_fst
  have hJ : IsCompact J := hK.prod isCompact_singleton
  have hlocal : ∀ z ∈ J, LocalSpatialFieldAt U H z :=
    local_spatial_fields_of_boundary_inputs U H hH J (fun z hz => hreg z.1 hz.1)
      (fun _ x hx => hLower x hx.1) (fun _ x hx => hUpper x hx.1)
      (bottom_local_spatial_field U H hH) (top_local_spatial_field U H hH)
  obtain ⟨F⟩ := spatial_family_field_of_local_inputs U H J hJ hlocal
  let V : (x : W U) → TangentSpace nativeModel x := fun x => F.V (x,0)
  have hsupp : Function.support V ⊆ Prod.fst '' tsupport F.V :=
    fun x hx => ⟨(x,0),subset_tsupport F.V hx,rfl⟩
  have hcompact : IsCompact (tsupport V) :=
    (F.compact_support.image continuous_fst).of_isClosed_subset (isClosed_tsupport V)
      (closure_minimal hsupp (F.compact_support.image continuous_fst).isClosed)
  exact ⟨{ V := V
           smooth := F.smooth.comp (contMDiff_id.prodMk contMDiff_const)
           compact := hcompact
           rate := fun x hx => F.rate (x,0) ⟨hx,mem_singleton 0⟩
           bounds := fun x => F.rate_bounds (x,0)
           tangent_ends := fun x hx => F.tangent_ends (x,0) hx }⟩

variable {Z : RelTriad U} {D : BoundaryData Z} {A : AdmissibleInputR3 D}
  {S : AdmissibleState A} {p q : W U}

private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

def B2CIntrinsicPairWindowR3b.activeProtected (J : B2CIntrinsicPairWindowR3b S p q) :
    Set (W U) := J.carrierBand ∩ closure D.N

/-- Local physical-end data asked of the A3 adapter on the active carrier.
The tangent field is the reference field on a neighborhood of the
protected active part. -/
structure B2CIntrinsicPhysicalEndsR3b (J : B2CIntrinsicPairWindowR3b S p q) where
  lower_regular : ∀ x : P, bottom (U : Set P) x ∈ J.carrierBand →
    ¬ IsCriticalPointAt 𝓘(ℝ,Euclidean4)
      (fun y : P => S.val.f (bottom (U:Set P) y)) x
  upper_regular : ∀ x : U, top (U : Set P) x ∈ J.carrierBand →
    ¬ IsCriticalPointAt 𝓘(ℝ,Euclidean4)
      (fun y : U => S.val.f (top (U:Set P) y)) x
  neighborhood : Set (W U)
  open_neighborhood : IsOpen neighborhood
  active_in : J.activeProtected ⊆ neighborhood
  tangent : ∀ x ∈ neighborhood,
    x ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)) →
    (mfderiv nativeModel 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U) x
      (toNativeField D.Vref x) : ℝ) = 0

/-- If the active carrier misses both physical ends, every requested
end datum follows internally. -/
def intrinsicPhysicalEnds_of_interiorR3b (J : B2CIntrinsicPairWindowR3b S p q)
    (h : ∀ x ∈ J.carrierBand, nativeModel.IsInteriorPoint x) :
    B2CIntrinsicPhysicalEndsR3b J where
  lower_regular := by
    intro x hx
    have hno := (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint _).mp (h _ hx)
    apply (hno _).elim
    change bottom (U : Set P) x ∈ nativeModel.boundary (W U)
    rw [CappedBoundary.boundary_eq_ends (E := Euclidean4) U]
    exact Or.inl (mem_range_self x)
  upper_regular := by
    intro x hx
    have hno := (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint _).mp (h _ hx)
    apply (hno _).elim
    change top (U : Set P) x ∈ nativeModel.boundary (W U)
    rw [CappedBoundary.boundary_eq_ends (E := Euclidean4) U]
    exact Or.inr (mem_range_self x)
  neighborhood := nativeModel.interior (W U)
  open_neighborhood := nativeModel.isOpen_interior (n := ∞) (by simp)
  active_in := fun x hx => h x hx.1
  tangent := by
    intro x hx he
    have he' : x ∈ nativeModel.boundary (W U) := by
      rw [CappedBoundary.boundary_eq_ends (E := Euclidean4) U]
      exact he
    exact ((nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp hx he').elim

/-- The two native Morse charts and a normalized background on the
carrier's actual regular complement. The chart images miss the collar. -/
structure B2CIntrinsicChartBackgroundR3b (J : B2CIntrinsicPairWindowR3b S p q) where
  crit : Finset (W U)
  critical : ∀ x, x ∈ crit ↔ x ∈ Crit S.val ∧ S.val.f x ∈ Icc J.a J.b
  chart : ∀ x ∈ crit, MorseNormalChart fiveModel S.val.f x
  radius : ∀ x hx, 8*(chart x hx).r₀ < (chart x hx).R
  disjoint : ∀ x hx y hy, x ≠ y →
    Disjoint ((chart x hx).χ '' Metric.ball 0 (chart x hx).R')
      ((chart y hy).χ '' Metric.ball 0 (chart y hy).R')
  in_room : ∀ x hx, (chart x hx).χ '' Metric.ball 0 (chart x hx).R' ⊆
    originalCancellationRoom D ∩ S.val.f ⁻¹' Ioo J.a J.b
  interior : ∀ x hx z, z ∈ (chart x hx).χ '' Metric.ball 0 (chart x hx).R' →
    nativeModel.IsInteriorPoint z
  background : NativeRegularBackground U S.val.f (J.carrierBand \ normalSmallBalls chart)
  fixed : ∀ x ∈ J.activeProtected, background.V x = toNativeField S.val.V x

theorem exists_intrinsic_chart_backgroundR3b [SigmaCompactSpace (W U)]
    (J : B2CIntrinsicPairWindowR3b S p q) (H : B2CIntrinsicPhysicalEndsR3b J) :
    Nonempty (B2CIntrinsicChartBackgroundR3b J) := by
  let K := J.carrierBand
  let M : Set (W U) := {x | x ∈ Crit S.val ∧ S.val.f x ∈ Icc J.a J.b}
  have hM : M.Finite := S.val.critical.subset (fun _ hx => hx.1)
  let C := hM.toFinset
  have hC (x : W U) : x ∈ C ↔ x ∈ M := Set.Finite.mem_toFinset _
  have hCWin (x : W U) (hx : x ∈ C) : S.val.f x ∈ Ioo J.a J.b := by
    rcases (J.critical_closed x ((hC x).mp hx).1).mp ((hC x).mp hx).2 with rfl | rfl
    · exact J.p_in
    · exact J.q_in
  obtain ⟨O,hO,hDis⟩ := hM.t2_separation
  let R := originalCancellationRoom D ∩ S.val.f ⁻¹' Ioo J.a J.b
  have hR : IsOpen R :=
    (isOpen_interior.sdiff isClosed_closure).inter (isOpen_Ioo.preimage S.val.smooth.continuous)
  have hCharts (x : W U) (hx : x ∈ C) : ∃ d : MorseNormalChart fiveModel S.val.f x,
      8*d.r₀ < d.R ∧ d.χ '' Metric.ball 0 d.R' ⊆ O x ∩ R ∧
      ∀ z ∈ d.χ '' Metric.ball 0 d.R', nativeModel.IsInteriorPoint z := by
    have hX := ((hC x).mp hx).1
    have hRoom : x ∈ originalCancellationRoom D :=
      ⟨(S.val.critical_interior x hX.1 hX.2).1,
        disjoint_left.mp (critical_disjoint_closed_collarR2 A.toAdmissibleInput S.val) hX⟩
    obtain ⟨d,_,hRad,hSub,hInt⟩ := intrinsic_chart_at_interior_point S.val.smooth x
      (state_critical_native_interior S.val hX) (S.val.nondegenerate x hX.1 hX.2)
      (O x ∩ R) ((hO x).2.inter hR) ⟨(hO x).1,hRoom,hCWin x hx⟩ 1 zero_lt_one
    exact ⟨d,hRad,hSub,hInt⟩
  choose chart hChart using hCharts
  let T := K \ normalSmallBalls chart
  have hT : IsCompact T := by
    apply J.carrierBand_compact.diff
    apply isOpen_iUnion
    intro x
    apply (chart x.1 x.2).isOpen_image_of_lt
    linarith [(chart x.1 x.2).hr₀R,(chart x.1 x.2).hRR',(chart x.1 x.2).hr₀]
  have hRegular (x : W U) (hx : x ∈ T) : ¬ IsCriticalPointAt nativeModel S.val.f x := by
    intro hc
    have hxC : x ∈ C := (hC x).mpr ⟨⟨hx.1.1,hc⟩,hx.1.2⟩
    exact hx.2 (mem_iUnion.mpr ⟨⟨x,hxC⟩,(chart x hxC).p_mem_image_lt (chart x hxC).hr₀⟩)
  obtain ⟨F⟩ := intrinsic_regular_backgroundR3b S.val.smooth T hT hRegular
    (fun x hx => H.lower_regular x hx.1) (fun x hx => H.upper_regular x hx.1)
  have hPK : IsCompact J.activeProtected :=
    J.carrierBand_compact.inter_right isClosed_closure
  have hEq (x : W U) (hx : x ∈ J.activeProtected) : S.val.V x = D.Vref x :=
    b2c_field_eq_on_closed D.N S.val.V_smooth D.Vref_smooth (fun _ hy => S.val.V_fixed _ hy) x hx.2
  have hUnit (x : W U) (hx : x ∈ J.activeProtected) :
      (mfderiv nativeModel 𝓘(ℝ,ℝ) S.val.f x) (toNativeField D.Vref x) = (-1 : ℝ) := by
    have hSide := J.protected_active_side hx.1 hx.2
    have hr := A.side_unit x hSide
    have he : toFiveField (toNativeField D.Vref) = D.Vref :=
      funext (toFiveField_toNativeField D.Vref)
    rw [← he,toFiveField_rate D.base D.smooth] at hr
    rw [state_base_mfderiv_on_closed_collar S.val hx.2]
    exact hr
  obtain ⟨F',hF'⟩ := native_background_fixed_at_tangent_unit_field S.val.smooth F hPK
    (toNativeField D.Vref) (toNativeField_smooth _ D.Vref_smooth)
    H.neighborhood H.open_neighborhood H.active_in H.tangent hUnit
  refine ⟨⟨C,hC,chart,fun x hx => (hChart x hx).1,?_,
    fun x hx => ((hChart x hx).2.1.trans inter_subset_right),
    fun x hx => (hChart x hx).2.2,F',?_⟩⟩
  · intro x hx y hy hxy
    exact (hDis ((hC x).mp hx) ((hC y).mp hy) hxy).mono
      ((hChart x hx).2.1.trans inter_subset_left) ((hChart y hy).2.1.trans inter_subset_left)
  · intro x hx
    rw [hF' x hx]
    unfold toNativeField
    rw [hEq x hx]

end Poincare4D.B2S.StandaloneR3b
