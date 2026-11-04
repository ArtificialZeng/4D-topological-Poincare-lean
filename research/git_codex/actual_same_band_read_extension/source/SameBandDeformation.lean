import SameBandReadExtensionTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSameBandReadExtension
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport
open RegularLevelSmoothTransport ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ActualNativeStageInclusionPi1 ActualOriginalTwoHandleCollapse
open NativeFlow NativeBoundaryFlow NativeRegularSlabProduct OrderedInteriorSlabs
open ActualNativeRegularSlabProducts
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {lo hi : ℝ} {R : RegularBand U g lo hi}

omit [T2Space P] in
/-- Genuine rate calculation only where the old point is above alpha and
therefore in the actual band. Below alpha the time is zero, using B.zero. -/
theorem sameBand_flow_value
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (α β : ℝ) (hα : α∈Icc lo hi) (hβ : β∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi R)
    (s : unitInterval) (x : SublevelSpace g β) :
    g (B.dynamics.flow x.val ((s:ℝ)*max 0 (g x.val-α)))=
      g x.val-(s:ℝ)*max 0 (g x.val-α) := by
  by_cases hx : g x.val≤α
  · rw [max_eq_left (sub_nonpos.mpr hx),mul_zero,B.dynamics.zero,sub_zero]
  · have hxa : α≤g x.val := (lt_of_not_ge hx).le
    have hτ : max 0 (g x.val-α)=g x.val-α := max_eq_right (sub_nonneg.mpr hxa)
    rw [hτ]
    have hbetween : α≤g x.val-(s:ℝ)*(g x.val-α) ∧
        g x.val-(s:ℝ)*(g x.val-α)≤g x.val := by
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr s.property.2) (sub_nonneg.mpr hxa)]
      · exact sub_le_self _ (mul_nonneg s.property.1 (sub_nonneg.mpr hxa))
    exact B.dynamics.value x.val ((s:ℝ)*(g x.val-α))
      ⟨hα.1.trans hxa,x.property.trans hβ.2⟩
      ⟨hα.1.trans hbetween.1,hbetween.2.trans (x.property.trans hβ.2)⟩

omit [T2Space P] in
theorem sameBand_retract_level
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (α β : ℝ) (hα : α∈Icc lo hi) (hβ : β∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi R) (x : SublevelSpace g β) :
    g (B.dynamics.flow x.val (max 0 (g x.val-α)))=min (g x.val) α := by
  have h := sameBand_flow_value hg α β hα hβ B 1 x
  simp only [Set.Icc.coe_one,one_mul] at h
  rw [h]
  by_cases hx : g x.val≤α
  · rw [max_eq_left (sub_nonpos.mpr hx),sub_zero,min_eq_left hx]
  · have hxa := (lt_of_not_ge hx).le
    rw [max_eq_right (sub_nonneg.mpr hxa),sub_sub_cancel,min_eq_right hxa]

/-- The SAME B flow at the actual variable stopping time on the entire source. -/
def sameBandRetract
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (α β : ℝ) (hα : α∈Icc lo hi) (hβ : β∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi R) : C(SublevelSpace g β,SublevelSpace g α) := by
  have hmem : ∀x : SublevelSpace g β,g (B.dynamics.flow x.val (max 0 (g x.val-α)))≤α :=
    fun x => (sameBand_retract_level hg α β hα hβ B x).le.trans (min_le_right _ _)
  have htime : Continuous (fun x : SublevelSpace g β=>max 0 (g x.val-α)) :=
    continuous_const.max ((hg.continuous.comp continuous_subtype_val).sub continuous_const)
  exact ⟨fun x=>⟨B.dynamics.flow x.val (max 0 (g x.val-α)),hmem x⟩,
    (B.dynamics.smooth.continuous.comp (htime.prodMk continuous_subtype_val)).subtype_mk hmem⟩

/-- Actual all-time SAME-B deformation, staying in beta by its exact value. -/
def sameBandDeformation
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (α β : ℝ) (hα : α∈Icc lo hi) (hβ : β∈Icc lo hi) (hαβ : α≤β)
    (B : SmoothTransportFamily U g hg lo hi R) :
    (ContinuousMap.id (SublevelSpace g β)).Homotopy
      ((ActualNativeStageInclusionPi1.sublevelInclusion hαβ).comp (sameBandRetract hg α β hα hβ B)) := by
  have hmem : ∀q : unitInterval×SublevelSpace g β,
      g (B.dynamics.flow q.2.val ((q.1:ℝ)*max 0 (g q.2.val-α)))≤β := by
    intro q
    rw [sameBand_flow_value hg α β hα hβ B]
    exact (sub_le_self _ (mul_nonneg q.1.property.1 (le_max_left _ _))).trans q.2.property
  have htime : Continuous (fun q : unitInterval×SublevelSpace g β=>
      (q.1:ℝ)*max 0 (g q.2.val-α)) :=
    (continuous_subtype_val.comp continuous_fst).mul
      (continuous_const.max ((hg.continuous.comp
        (continuous_subtype_val.comp continuous_snd)).sub continuous_const))
  let H : C(unitInterval×SublevelSpace g β,SublevelSpace g β) :=
    ⟨fun q=>⟨B.dynamics.flow q.2.val ((q.1:ℝ)*max 0 (g q.2.val-α)),hmem q⟩,
      (B.dynamics.smooth.continuous.comp
        (htime.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk hmem⟩
  refine {toContinuousMap:=H,map_zero_left:=?_,map_one_left:=?_}
  · intro x
    apply Subtype.ext
    change B.dynamics.flow x.val ((0:ℝ)*max 0 (g x.val-α))=x.val
    rw [zero_mul,B.dynamics.zero]
  · intro x
    apply Subtype.ext
    change B.dynamics.flow x.val ((1:ℝ)*max 0 (g x.val-α))=_
    rw [one_mul]
    rfl

/-- New genuine strong deformation from SAME B, with every old point fixed.
It does not consume the old unrelated HasNativeRegularSlabProduct producer. -/
def actualSameBandRetraction
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (α β : ℝ) (hα : α∈Icc lo hi) (hβ : β∈Icc lo hi) (hαβ : α≤β)
    (B : SmoothTransportFamily U g hg lo hi R) : StrongSublevelRetraction g α β hαβ := by
  let r := sameBandRetract hg α β hα hβ B
  have hleft : r.comp (ActualNativeStageInclusionPi1.sublevelInclusion hαβ)=ContinuousMap.id _ := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    change B.dynamics.flow x.val (max 0 (g x.val-α))=x.val
    rw [max_eq_left (sub_nonpos.mpr x.property),B.dynamics.zero]
  refine { retract := r
           left_inverse := hleft
           deformation := sameBandDeformation hg α β hα hβ hαβ B
           fixes_lower := ?_ }
  intro s x
  apply Subtype.ext
  change B.dynamics.flow x.val ((s:ℝ)*max 0 (g x.val-α))=x.val
  rw [max_eq_left (sub_nonpos.mpr x.property),mul_zero,B.dynamics.zero]

omit [T2Space P] in
theorem actualSameBandRetraction_specification
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (α β : ℝ) (hα : α∈Icc lo hi) (hβ : β∈Icc lo hi) (hαβ : α≤β)
    (B : SmoothTransportFamily U g hg lo hi R) :
    sameBandRetractionSpecification hg α β hα hβ hαβ B
      (actualSameBandRetraction hg α β hα hβ hαβ B) := by
  let _ := bandLevelChartedSpace R hg α hα
  let _ := bandLevelChartedSpace R hg β hβ
  let S := actualSameBandRetraction hg α β hα hβ hαβ B
  refine ⟨(fun _=>rfl),(fun _ _=>rfl),sameBand_flow_value hg α β hα hβ B,
    sameBand_retract_level hg α β hα hβ B,S.fixes_lower,?_,?_,?_,?_,?_⟩
  · intro x
    exact congrArg (fun f : C(SublevelSpace g α,SublevelSpace g α)=>f x) S.left_inverse
  · intro s x
    exact B.dynamics.ends x.val ((s:ℝ)*max 0 (g x.val-α))
  · intro x
    exact B.dynamics.ends x.val (max 0 (g x.val-α))
  · intro x
    apply Subtype.ext
    change B.dynamics.flow (B.maps α hα β hβ x).val
      (max 0 (g (B.maps α hα β hβ x).val-α))=x.val
    rw [(B.maps α hα β hβ x).property,max_eq_right (sub_nonneg.mpr hαβ),B.apply_flow]
    have h := B.dynamics.add x.val (α-β) (β-α)
    rw [show (β-α)+(α-β)=0 by ring,B.dynamics.zero] at h
    exact h.symm
  · intro x
    apply Subtype.ext
    change B.dynamics.flow x.val (max 0 (g x.val-α))=((B.maps α hα β hβ).symm x).val
    rw [x.property,max_eq_right (sub_nonneg.mpr hαβ),B.inverse_flow]

#print axioms sameBand_flow_value
#print axioms sameBand_retract_level
#print axioms sameBandRetract
#print axioms sameBandDeformation
#print axioms actualSameBandRetraction
#print axioms actualSameBandRetraction_specification
end Poincare4D.ActualSameBandReadExtension
