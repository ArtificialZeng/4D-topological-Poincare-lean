import NativePFirstAxialEntryTarget

/-! Necessary actual chart-region geometry and the literal first-hit/barrier
helpers. First-time proof credited to Isolate975--985; the one-sided strict
rate step to CancelFlow53--75. Existing closed-set step continuation is reused.
No desired stay, first-hit or transport conclusion is an input to the raw target. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.PFirstAxialEntry
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
open NativePFirstAxialEntryTargets NativePInnerAngularExitTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {p q : CappedCylinder (U:Set P)}
  {D : GradientLikeStrip fiveModel g a b {p,q}} {F : RelativeGradientFlow D}
  {hp : p∈({p,q}:Finset (CappedCylinder (U:Set P)))}
  {hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))} {ε : ℝ}
  (C : CanonicalBufferCone D F hp hq ε)
  (K : NativeFullCancelConsts C.data C.σ ε)

theorem closed_coordinate_source {y : Fin 5→ℝ} (hy : morseNorm 5 y≤C.data.ρB) :
    y∈(D.chart p hp).χ.source :=
  (D.chart p hp).hball (mem_ball_of_morseNorm_lt
    (hy.trans_lt (C.data.right.trans (D.rm_lt_R' p hp))))

theorem isCompact_closedBall : IsCompact (pClosedBall C) :=
  (isCompact_morseNorm_le C.data.ρB).image_of_continuousOn
    ((D.chart p hp).χ.continuousOn.mono (fun _ hy=>closed_coordinate_source C hy))

theorem closedBall_target {x : CappedCylinder (U:Set P)} (hx : x∈pClosedBall C) :
    x∈(D.chart p hp).χ.target := by
  obtain ⟨y,hy,rfl⟩ := hx
  exact (D.chart p hp).χ.map_source (closed_coordinate_source C hy)

theorem closedBall_inverse_norm {x : CappedCylinder (U:Set P)} (hx : x∈pClosedBall C) :
    morseNorm 5 ((D.chart p hp).χ.symm x)≤C.data.ρB := by
  obtain ⟨y,hy,rfl⟩ := hx
  rw [(D.chart p hp).χ.left_inv (closed_coordinate_source C hy)]
  exact hy

theorem mem_closedBall_of_target {x : CappedCylinder (U:Set P)} (hx : x∈(D.chart p hp).χ.target)
    (hN : morseNorm 5 ((D.chart p hp).χ.symm x)≤C.data.ρB) : x∈pClosedBall C :=
  ⟨(D.chart p hp).χ.symm x,hN,(D.chart p hp).χ.right_inv hx⟩

theorem inner_subset_closedBall {ρs : ℝ} (hsB : ρs≤C.data.ρB) :
    pInnerAngularRegion C K ρs⊆pClosedBall C :=
  image_mono (fun _ hy=>PInnerAngularExit.coordinate_norm_le C K hsB hy)

theorem annulus_subset_closedBall (ρs : ℝ) : pAxialAnnulus C K ρs⊆pClosedBall C :=
  image_mono (fun _ hy=>hy.2.1)

theorem closedBall_eq_union {ρs : ℝ} (hsB : ρs≤C.data.ρB) :
    pClosedBall C=pInnerAngularRegion C K ρs∪pAxialAnnulus C K ρs := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    rcases le_or_gt (morseNorm 5 y) ρs with h | h
    · exact Or.inl ⟨y,Or.inl h,rfl⟩
    · rcases le_or_gt (K.τ^2/4) (CancelModel.axialDefect C.e₁ y) with hb | hb
      · exact Or.inl ⟨y,Or.inr ⟨h.le,hy,hb⟩,rfl⟩
      · exact Or.inr ⟨y,⟨h.le,hy,hb.le⟩,rfl⟩
  · rintro (hx | hx)
    · exact inner_subset_closedBall C K hsB hx
    · exact annulus_subset_closedBall C K ρs hx

theorem isCompact_annulus {ρs : ℝ} (hAs : C.data.ρA≤ρs) :
    IsCompact (pAxialAnnulus C K ρs) := by
  have hs0 : 0<ρs := ((D.chart p hp).hr₀.trans C.data.left).trans_le hAs
  have hc : ContinuousOn (CancelModel.axialDefect C.e₁) {y : Fin 5→ℝ | ρs≤morseNorm 5 y} := by
    intro y hy
    have hy0 : y≠0 := by
      rintro rfl
      change ρs≤morseNorm 5 (0 : Fin 5→ℝ) at hy
      rw [morseNorm_zero] at hy
      exact (hs0.trans_le hy).false
    exact (CancelModel.contDiffAt_axialDefect C.e₁ hy0).continuousAt.continuousWithinAt
  have hclosed : IsClosed {y : Fin 5→ℝ | ρs≤morseNorm 5 y ∧ morseNorm 5 y≤C.data.ρB ∧
      CancelModel.axialDefect C.e₁ y≤K.τ^2/4} := by
    have hpre := hc.preimage_isClosed_of_isClosed
      (isClosed_le continuous_const continuous_morseNorm) (isClosed_Iic (a:=K.τ^2/4))
    have heq : {y : Fin 5→ℝ | ρs≤morseNorm 5 y ∧ morseNorm 5 y≤C.data.ρB ∧
        CancelModel.axialDefect C.e₁ y≤K.τ^2/4} =
        ({y : Fin 5→ℝ | ρs≤morseNorm 5 y}∩
          (CancelModel.axialDefect C.e₁)⁻¹' Iic (K.τ^2/4))∩
            {y : Fin 5→ℝ | morseNorm 5 y≤C.data.ρB} := by
      ext y
      simp only [mem_ofPred_eq,mem_inter_iff,mem_preimage,mem_Iic]
      tauto
    rw [heq]
    exact hpre.inter (isClosed_le continuous_morseNorm continuous_const)
  have hcoord := (isCompact_morseNorm_le C.data.ρB).of_isClosed_subset hclosed
    (fun _ hy=>hy.2.1)
  exact hcoord.image_of_continuousOn ((D.chart p hp).χ.continuousOn.mono
    (fun _ hy=>closed_coordinate_source C hy.2.1))

theorem isOpen_innerBall : IsOpen ((D.chart p hp).χ '' {y | morseNorm 5 y<C.data.ρB}) := by
  refine (OpenPartialHomeomorph.isOpen_image_iff_of_subset_source (D.chart p hp).χ
    (fun y hy=>closed_coordinate_source C hy.le)).2 ?_
  exact isOpen_lt continuous_morseNorm continuous_const

/-- Literal same-field norm-square derivative, consuming coordinate_rate. -/
theorem morseNormSq_rate [T2Space P] (k : NativeCancelFieldAssembly.Parameters D F hp hq)
    (Φ : Flow ℝ (CappedCylinder (U:Set P)))
    (hΦ : ∀ z, IsMIntegralCurve (fun t=>Φ t z) k.field)
    (x : CappedCylinder (U:Set P)) (s : ℝ)
    (hball : Φ s x∈(D.chart p hp).χ '' {y | morseNorm 5 y^2<3*k.ε}) :
    HasDerivAt (fun t=>morseNorm 5 ((D.chart p hp).χ.symm (Φ t x))^2)
      (2*CancelModel.dot ((D.chart p hp).χ.symm (Φ s x))
        (PChartFlowRates.actualPVelocity k ((D.chart p hp).χ.symm (Φ s x)))) s := by
  have hc := PChartFlowRates.coordinate_rate k Φ hΦ x s hball
  have hd := (CancelModel.hasFDerivAt_morseNorm_sq ((D.chart p hp).χ.symm (Φ s x))).comp_hasDerivAt s hc
  refine hd.congr_deriv ?_
  simp [CancelModel.dotL_apply]

/-- Existing reference first-time proof, restricted to its actual topological data. -/
theorem exists_first_time {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsClosed A)
    {γ : ℝ→X} (hγ : Continuous γ) {t : ℝ} (h : ∃ s∈Icc 0 t,γ s∈A) :
    ∃ s₀∈Icc 0 t, γ s₀∈A ∧ ∀ s∈Ico 0 s₀,γ s∉A := by
  have hc : IsCompact {s | s∈Icc 0 t ∧ γ s∈A} :=
    isCompact_Icc.inter_right (hA.preimage hγ)
  obtain ⟨s₀,⟨hs₀I,hs₀A⟩,hmin⟩ := hc.exists_isLeast h
  refine ⟨s₀,hs₀I,hs₀A,fun s hs hsA=>?_⟩
  have := hmin ⟨⟨hs.1,hs.2.le.trans hs₀I.2⟩,hsA⟩
  linarith [hs.2]

/-- One-sided strict derivative step, source port of CancelFlow53--75. -/
theorem eventually_gt_of_hasDerivAt_pos {f : ℝ→ℝ} {r t : ℝ} (hr : 0<r)
    (hf : HasDerivAt f r t) : ∀ᶠ s in 𝓝[>] t, f t<f s := by
  have hslope := hasDerivAt_iff_tendsto_slope.1 hf
  have hev : ∀ᶠ s in 𝓝[>] t, 0<slope f t s :=
    ((tendsto_order.1 (hslope.mono_left (nhdsWithin_mono _ fun s (hs:t<s)=>hs.ne'))).1 0 hr)
  filter_upwards [hev,self_mem_nhdsWithin] with s hs hts
  have hts' : t<s := hts
  rw [slope_def_field] at hs
  have := (div_pos_iff_of_pos_right (by linarith)).1 hs
  linarith

theorem eventually_lt_of_hasDerivAt_neg {f : ℝ→ℝ} {r t : ℝ} (hr : r<0)
    (hf : HasDerivAt f r t) : ∀ᶠ s in 𝓝[>] t, f s<f t := by
  have h := eventually_gt_of_hasDerivAt_pos (f:=fun s=>-f s) (r:=-r) (by linarith) hf.neg
  filter_upwards [h] with s hs
  linarith


end Poincare4D.NativeRelativeCriticalSwap.PFirstAxialEntry
