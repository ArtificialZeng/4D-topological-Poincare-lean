import B2SBornOldOutlet
import B2SNativeBirthState
import B2SNativeBirthAtRegularPoint

noncomputable section
set_option autoImplicit false

open Set Metric Filter Function Topology TopologicalSpace Manifold Bundle
open scoped Manifold ContDiff
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Analysis.ODE

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open NativeRelativeCriticalSwap NativeFlow NativeBoundaryFlow RegularLevelSmoothTransport

attribute [local instance] finrank_real_complex_fact'
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

local notation "IR" => 𝓘(ℝ,ℝ)

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {Z : RelTriad U} {D : BoundaryData Z}

def oldBirthClear (S : MorseState D) : Set (W U) :=
  (interior Z.carrier \ closure D.N) \ oldMorseChartRegions S

def oldBirthRegular (S : MorseState D) : Set (W U) :=
  nativeModel.interior (W U) ∩ (oldBirthClear S ∩ {x | dfV fiveModel S.f S.V x < 0})

def originalOldUnit (S : MorseState D) (x : W U) : TangentSpace fiveModel x :=
  (-dfV fiveModel S.f S.V x)⁻¹ • S.V x

omit [T2Space P] in
theorem oldBirthRate_smooth (S : MorseState D) :
    ContMDiff fiveModel IR ∞ (dfV fiveModel S.f S.V) := by
  have hB : ContMDiff fiveModel IR ∞ S.f := S.smooth.comp (modelChange U).symm.contMDiff
  have hD : ContMDiff fiveModel.tangent (𝓘(ℝ,ℝ)).tangent ∞ (tangentMap fiveModel IR S.f) :=
    hB.contMDiff_tangentMap (by simp)
  have hT := (tangentBundleModelSpaceDiffeomorph IR (⊤ : ℕ∞)).contMDiff
  let : ChartedSpace (ModelProd ℝ ℝ) (ModelProd ℝ ℝ) := chartedSpaceSelf _
  have hproj : ContMDiff (ModelWithCorners.prod IR IR) IR ∞ (fun v : ModelProd ℝ ℝ => v.2) := by
    rw [← modelWithCornersSelf_prod]
    exact (contDiff_snd : ContDiff ℝ ∞ (fun v : ℝ × ℝ => v.2)).contMDiff
  exact hproj.comp (hT.comp (hD.comp S.V_smooth))

theorem isOpen_oldBirthRegular (S : MorseState D) : IsOpen (oldBirthRegular S) :=
  (nativeModel.isOpen_interior (n := ∞) (by simp)).inter
    (((isOpen_interior.sdiff isClosed_closure).sdiff (isCompact_oldMorseChartRegions S).isClosed).inter
      (isOpen_lt (oldBirthRate_smooth S).continuous continuous_const))

omit [T2Space P] in
theorem originalOldUnit_rate (S : MorseState D) {x : W U}
    (hx : dfV fiveModel S.f S.V x < 0) : dfV fiveModel S.f (originalOldUnit S) x = -1 := by
  unfold dfV originalOldUnit
  rw [map_smul, map_smul, smul_eq_mul]
  change (-dfV fiveModel S.f S.V x)⁻¹ * dfV fiveModel S.f S.V x = -1
  rw [inv_neg, neg_mul, inv_mul_cancel₀ hx.ne]

/-- The old normalized field on an open neighborhood, realized by an actual
compactly supported smooth flow on the capped manifold. -/
structure OriginalOldLocalFlow (S : MorseState D) (p : W U) where
  region : Set (W U)
  open_region : IsOpen region
  center_in : p ∈ region
  region_in : region ⊆ oldBirthRegular S
  field : (x : W U) → TangentSpace fiveModel x
  field_smooth : ContMDiff fiveModel fiveModel.tangent ∞
    (fun x => (⟨x,field x⟩ : TangentBundle fiveModel (W U)))
  field_eq : ∀ x ∈ region, field x = originalOldUnit S x
  compact_support : IsCompact (tsupport field)
  support_in : tsupport field ⊆ oldBirthRegular S
  flow : (W U) → ℝ → W U
  zero : ∀ x, flow x 0 = x
  integral : ∀ x, IsMIntegralCurve (flow x) field
  add : ∀ x s t, flow x (t+s) = flow (flow x s) t
  smooth : ContMDiff (ModelWithCorners.prod IR nativeModel) nativeModel ∞
    (fun q : ℝ × W U => flow q.2 q.1)

theorem exists_originalOldLocalFlow (S : MorseState D) {p : W U}
    (hint : nativeModel.IsInteriorPoint p) (hclear : p ∈ oldBirthClear S)
    (hreg : ¬ IsCriticalPointAt nativeModel S.f p) : Nonempty (OriginalOldLocalFlow S p) := by
  let R := oldBirthRegular S
  have hp : p ∈ R := ⟨hint,hclear,S.negative p (interior_subset hclear.1.1) hreg⟩
  obtain ⟨χ,_,hχR⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := fiveModel) p).mem_iff.mp
    ((isOpen_oldBirthRegular S).mem_nhds hp)
  let Q := interior {x | χ x = 1}
  have hpQ : p ∈ Q := mem_interior_iff_mem_nhds.mpr χ.eventuallyEq_one
  have hχ1 : ∀ x ∈ Q, χ x = 1 := fun _ hx => interior_subset (s := {x | χ x = 1}) hx
  have hQR : Q ⊆ R := by
    intro x hx
    apply hχR
    apply subset_closure
    change χ x ≠ 0
    rw [hχ1 x hx]
    exact one_ne_zero
  let α : W U → ℝ := fun x => χ x * (-dfV fiveModel S.f S.V x)⁻¹
  have hα : ContMDiff fiveModel IR ∞ α := by
    intro x
    by_cases hx : x ∈ R
    · have hn : -dfV fiveModel S.f S.V x ≠ 0 := (neg_pos.mpr hx.2.2).ne'
      exact (χ.contMDiff x).mul ((oldBirthRate_smooth S x).neg.inv₀ hn)
    · apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [isClosed_tsupport (⇑χ) |>.isOpen_compl.mem_nhds
        (show x ∉ tsupport χ from fun h => hx (hχR h))] with y hy
      simp [α, image_eq_zero_of_notMem_tsupport hy]
  let X : (x : W U) → TangentSpace fiveModel x := fun x => α x • S.V x
  have hX : ContMDiff fiveModel fiveModel.tangent ∞
      (fun x => (⟨x,X x⟩ : TangentBundle fiveModel (W U))) := hα.smul_section S.V_smooth
  have hXs : tsupport X ⊆ tsupport χ := by
    apply closure_mono
    intro x hx hχ0
    exact hx (by simp only [X, α, hχ0, zero_mul, zero_smul]; rfl)
  have hXR := hXs.trans hχR
  have hXc : IsCompact (tsupport X) := χ.hasCompactSupport.isCompact.of_isClosed_subset isClosed_closure hXs
  have hQX (x : W U) (hx : x ∈ Q) : X x = originalOldUnit S x := by
    simp [X, α, originalOldUnit, hχ1 x hx]
  have htan : TangentToEnds U (toNativeField X) := by
    intro x hx
    have hb : nativeModel.IsBoundaryPoint x := by
      change x ∈ nativeModel.boundary (W U)
      rw [CappedBoundary.boundary_eq_ends (E := Euclidean4)]
      exact hx
    have hn : x ∉ tsupport X := fun hs =>
      ((nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp (hXR hs).1) hb
    have hz : X x = 0 := by
      by_contra h
      exact hn (subset_closure h)
    have h0 : toNativeField X x = 0 := by
      unfold toNativeField
      rw [hz]
      exact (mfderiv fiveModel nativeModel (modelChange U).symm x).map_zero
    rw [h0]
    change (mfderiv nativeModel IR (BoundaryCompatibleSeed.height U) x) 0 = 0
    exact (mfderiv nativeModel IR (BoundaryCompatibleSeed.height U) x).map_zero
  have hc := toNativeField_compact X hXc
  have hf := exists_capped_complete_solution_family U (toNativeField X)
    (toNativeField_smooth X hX) htan hc
  obtain ⟨Φ,hzero,hcurve,hadd,hsm,_,_⟩ :=
    exists_smooth_native_complete_family U (toNativeField X) hc hf
  exact ⟨⟨Q,isOpen_interior,hpQ,hQR,X,hX,hQX,hXc,hXR,Φ,hzero,
    fun x => integralCurve_five_of_native X (Φ x) (hcurve x),hadd,hsm⟩⟩

omit [T2Space P] in
theorem OriginalOldLocalFlow.level (S : MorseState D) {p : W U}
    (G : OriginalOldLocalFlow S p) {x : W U} {t : ℝ}
    (hstays : ∀ s ∈ uIcc 0 t, G.flow x s ∈ G.region) : S.f (G.flow x t) = S.f x - t := by
  have hfive : ContMDiff fiveModel IR ∞ S.f := S.smooth.comp (modelChange U).symm.contMDiff
  have hr (y : W U) (hy : y ∈ G.region) : dfV fiveModel S.f G.field y = -1 := by
    unfold dfV
    rw [G.field_eq y hy]
    exact originalOldUnit_rate S (G.region_in hy).2.2
  by_cases ht : 0 ≤ t
  · rw [uIcc_of_le ht] at hstays
    simpa only [G.zero] using
      f_eq_sub_of_integralCurve_on_set S.f hfive G.field G.region hr (G.integral x) ht hstays
  · have ht' : t ≤ 0 := (lt_of_not_ge ht).le
    rw [uIcc_comm, uIcc_of_le ht'] at hstays
    have hst (s : ℝ) (hs : s ∈ Icc 0 (-t)) : G.flow (G.flow x t) s ∈ G.region := by
      rw [← G.add]
      exact hstays _ ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have h := f_eq_sub_of_integralCurve_on_set S.f hfive G.field G.region hr
      (G.integral (G.flow x t)) (neg_nonneg.mpr ht') hst
    rw [G.zero, ← G.add, neg_add_cancel, G.zero] at h
    linarith

end Poincare4D.B2S
