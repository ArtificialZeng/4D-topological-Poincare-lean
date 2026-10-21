import NativePAnnulusMiddleEntryTarget

/-! Actual open-annulus chart geometry and normalized-defect monotonicity.
These are only the local inputs to the time/barrier proof. No successful
stay, first-hit, outer-face or middle-entry premise enters the raw target. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.PAnnulusMiddleEntry
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
open NativePFirstAxialEntryTargets PAnnulusMiddleEntryTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {p q : CappedCylinder (U:Set P)}
  {D : GradientLikeStrip fiveModel g a b {p,q}} {F : RelativeGradientFlow D}
  {hp : p∈({p,q}:Finset (CappedCylinder (U:Set P)))}
  {hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))} {ε : ℝ}

/-- A literal open chart annulus, with the original 3ε chart bound. -/
def pOpenAnnulus (_C : CanonicalBufferCone D F hp hq ε) (r : ℝ) : Set (CappedCylinder (U:Set P)) :=
  (D.chart p hp).χ '' {y | r<morseNorm 5 y ∧ morseNorm 5 y^2<3*ε}

omit [T2Space P] in
theorem coordinate_source_of_sq_lt
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    {y : Fin 5→ℝ} (hy : morseNorm 5 y^2<3*ε) : y∈(D.chart p hp).χ.source := by
  have hrm := D.rm_pos p hp
  have hyrm : morseNorm 5 y<D.rm p hp := by
    by_contra h
    push Not at h
    have hs := pow_le_pow_left₀ hrm.le h 2
    nlinarith [(hchart p hp).2]
  exact (D.chart p hp).hball (mem_ball_of_morseNorm_lt (hyrm.trans (D.rm_lt_R' p hp)))

omit [T2Space P] in
theorem isOpen_pOpenAnnulus (C : CanonicalBufferCone D F hp hq ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2) (r : ℝ) :
    IsOpen (pOpenAnnulus C r) := by
  apply (OpenPartialHomeomorph.isOpen_image_iff_of_subset_source (D.chart p hp).χ
    (fun y hy=>coordinate_source_of_sq_lt hchart hy.2)).2
  exact (isOpen_lt continuous_const continuous_morseNorm).inter
    (isOpen_lt (continuous_morseNorm.pow 2) continuous_const)

omit [T2Space P] in
theorem inverse_mem_openAnnulus (C : CanonicalBufferCone D F hp hq ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    {r : ℝ} {x : CappedCylinder (U:Set P)} (hx : x∈pOpenAnnulus C r) :
    r<morseNorm 5 ((D.chart p hp).χ.symm x) ∧
      morseNorm 5 ((D.chart p hp).χ.symm x)^2<3*ε := by
  obtain ⟨y,hy,rfl⟩ := hx
  rw [(D.chart p hp).χ.left_inv (coordinate_source_of_sq_lt hchart hy.2)]
  exact hy

omit [T2Space P] in
theorem openAnnulus_subset_ball (C : CanonicalBufferCone D F hp hq ε) (r : ℝ) :
    pOpenAnnulus C r⊆(D.chart p hp).χ '' {y | morseNorm 5 y^2<3*ε} := by
  rintro x ⟨y,hy,rfl⟩
  exact ⟨y,hy.2,rfl⟩

omit [T2Space P] in
theorem inverse_mem_annulus (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε) {ρs : ℝ} {x : CappedCylinder (U:Set P)}
    (hx : x∈pAxialAnnulus C K ρs) :
    ρs≤morseNorm 5 ((D.chart p hp).χ.symm x) ∧
      morseNorm 5 ((D.chart p hp).χ.symm x)≤C.data.ρB ∧
      CancelModel.axialDefect C.e₁ ((D.chart p hp).χ.symm x)≤K.τ^2/4 := by
  obtain ⟨y,hy,rfl⟩ := hx
  rw [(D.chart p hp).χ.left_inv (PFirstAxialEntry.closed_coordinate_source C hy.2.1)]
  exact hy

theorem annulus_subset_openAnnulus (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε) (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    {ρs : ℝ} (hAs : C.data.ρA≤ρs) : pAxialAnnulus C K ρs⊆pOpenAnnulus C (ρs/2) := by
  rintro x ⟨y,hy,rfl⟩
  have hs0 : 0<ρs := C.data.rhoA_pos.trans_le hAs
  refine ⟨y,⟨by linarith [hy.1],?_⟩,rfl⟩
  exact (pow_le_pow_left₀ (ModelField.morseNorm_nonneg y) hy.2.1 2).trans_lt
    (PInnerAngularExit.rhoB_sq_lt_three C hε hchart)

/-- The literal local continuity step used in reference CancelFlow. -/
theorem exists_Icc_curve_mem_open {X : Type*} [TopologicalSpace X]
    {γ : ℝ→X} (hγ : Continuous γ) {O : Set X} (hO : IsOpen O) {s : ℝ} (hs : γ s∈O) :
    ∃ d : ℝ, 0<d ∧ ∀ u∈Icc s (s+d),γ u∈O := by
  obtain ⟨d,hd,hsub⟩ := Metric.mem_nhds_iff.1
    (hγ.continuousAt.preimage_mem_nhds (hO.mem_nhds hs))
  refine ⟨d/2,by linarith,fun u hu=>hsub ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.2 hu.1)]
  linarith [hu.2]

variable (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hε : 0<ε)
  (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
  (hlt : g p+2*ε<g q)

/-- The actual normalized defect is nonincreasing on any actual same-field
orbit segment inside this open annulus. Its derivative/sign are supplied by
the fixed Claude normalized-defect theorem, not assumed as certificates. -/
theorem axialDefect_antitone_on (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε)
    (Φ : Flow ℝ (CappedCylinder (U:Set P)))
    (hΦ : ∀ z, IsMIntegralCurve (fun t=>Φ t z) (parameters C K hg hε hchart hlt).field)
    (x : CappedCylinder (U:Set P)) {r s u : ℝ} (hr : 0≤r)
    (hseg : ∀ v∈Icc s u, Φ v x∈pOpenAnnulus C r) :
    AntitoneOn (fun v=>CancelModel.axialDefect C.e₁ ((D.chart p hp).χ.symm (Φ v x))) (Icc s u) := by
  obtain ⟨hrate,hderiv⟩ := PNormalizedDefect.nativePNormalizedDefectTarget_holds
    D F hg hp hq hε hchart hlt C K
  have hdata : ∀ v∈Icc s u,
      Φ v x∈(D.chart p hp).χ '' {y | morseNorm 5 y^2<3*ε} ∧
      (D.chart p hp).χ.symm (Φ v x)≠0 := by
    intro v hv
    have hN := (inverse_mem_openAnnulus C hchart (hseg v hv)).1
    refine ⟨openAnnulus_subset_ball C r (hseg v hv),?_⟩
    intro hz
    rw [hz,morseNorm_zero] at hN
    linarith
  refine antitoneOn_of_deriv_nonpos (convex_Icc s u) ?_ ?_ ?_
  · intro v hv
    exact (hderiv Φ hΦ x v (hdata v hv).1 (hdata v hv).2).continuousAt.continuousWithinAt
  · intro v hv
    have hv' := interior_subset hv
    exact (hderiv Φ hΦ x v (hdata v hv').1 (hdata v hv').2).differentiableAt.differentiableWithinAt
  · intro v hv
    have hv' := interior_subset hv
    rw [(hderiv Φ hΦ x v (hdata v hv').1 (hdata v hv').2).deriv]
    exact (hrate ((D.chart p hp).χ.symm (Φ v x))
      (inverse_mem_openAnnulus C hchart (hseg v hv')).2 (hdata v hv').2).1

end Poincare4D.NativeRelativeCriticalSwap.PAnnulusMiddleEntry
