import B2SOriginalCompactAscent

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}

/-- The bad Lyapunov locus of the literal original complete strip field. -/
def originalLyapunovBad (C : NativePair S) (K : Set (W U)) (L : W U → ℝ) : Set (W U) :=
  K ∩ {x | dfV fiveModel L C.strip.V x ≤ 0}

/-- The finite-supported field modification on the original carrier. A
subsequent flow can use the exact compact support and uniform positive rate. -/
structure OriginalSupportedAscentField (C : NativePair S) (K O : Set (W U)) (L : W U → ℝ) where
  field : (x : W U) → TangentSpace fiveModel x
  smooth : ContMDiff fiveModel (fiveModel.prod 𝓘(ℝ,Fin 5 → ℝ)) ∞
    (fun x => (⟨x,field x⟩ : TangentBundle fiveModel (W U)))
  compact : IsCompact (tsupport field)
  changeSupport : Set (W U)
  support_in : changeSupport ⊆ O
  bad_interior : originalLyapunovBad C K L ⊆ interior changeSupport
  relative_support : InteriorSupport Z D changeSupport
  agreement : ∀ x ∉ changeSupport, field x = C.strip.V x
  protected_agreement : ∀ x ∈ closure D.N ∪ (S.f ⁻¹' Ioo C.a C.b)ᶜ,
    ∀ᶠ y in 𝓝 x, field y = C.strip.V y
  rate_monotone : ∀ x, dfV fiveModel L C.strip.V x ≤ dfV fiveModel L field x
  uniform_rate : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, δ ≤ dfV fiveModel L field x

/-- Actual smooth modification of the old complete field. The exact bad
locus must have a nonzero Lyapunov differential and fit the original
admissible change room. No completeness or boundarylessness assumption on
the carrier is used for the field construction. -/
theorem exists_originalSupportedAscentField (C : NativePair S)
    {K O : Set (W U)} {L : W U → ℝ} (hK : IsCompact K) (hO : IsOpen O)
    (hRoom : O ⊆ originalCancellationRoom D ∩ (S.f ⁻¹' Ioo C.a C.b))
    (hL : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ L)
    (hBadO : originalLyapunovBad C K L ⊆ O)
    (hregular : ∀ x ∈ originalLyapunovBad C K L, mfderiv fiveModel 𝓘(ℝ,ℝ) L x ≠ 0) :
    Nonempty (OriginalSupportedAscentField C K O L) := by
  have hL5 : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ L :=
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
      (I := nativeModel) fiveCoordinates).mpr hL
  have hOld : Continuous (dfV fiveModel L C.strip.V) :=
    continuousOn_univ.mp (original_rate_continuousOn hL5 C.strip.smooth.continuous.continuousOn)
  have hBad : IsCompact (originalLyapunovBad C K L) :=
    hK.inter_right (isClosed_le hOld continuous_const)
  obtain ⟨Y,T,hYs,hTc,hTO,hYsup,hY0,hY1⟩ := exists_original_compact_ascent hL5 hBad hO hBadO hregular
  obtain ⟨b,hb⟩ := hK.exists_bound_of_continuousOn hOld.continuousOn
  let c : ℝ := 1 + max b 0
  have hc : 0 < c := by
    dsimp [c]
    linarith [le_max_right b (0 : ℝ)]
  let V' : (x : W U) → TangentSpace fiveModel x := fun x => C.strip.V x + c • Y x
  have hVs : ContMDiff fiveModel (fiveModel.prod 𝓘(ℝ,Fin 5 → ℝ)) ∞
      (fun x => (⟨x,V' x⟩ : TangentBundle fiveModel (W U))) :=
    C.strip.smooth.add_section (hYs.const_smul_section (a := c))
  have hEq : ∀ x ∉ T, V' x = C.strip.V x := by
    intro x hx
    have hn : x ∉ tsupport Y := fun h => hx (hYsup h)
    have hy : Y x = 0 := image_eq_zero_of_notMem_tsupport hn
    change C.strip.V x + c • Y x = C.strip.V x
    rw [hy,smul_zero,add_zero]
  have hVc : IsCompact (tsupport V') := by
    refine (C.strip.compact.union hTc).of_isClosed_subset isClosed_closure ?_
    apply closure_minimal ?_ (C.strip.compact.isClosed.union hTc.isClosed)
    intro x hx
    by_contra hn
    have hv : C.strip.V x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hn (Or.inl h))
    have heq := hEq x (fun h => hn (Or.inr h))
    exact hx (heq.trans hv)
  have hrate (x : W U) : dfV fiveModel L V' x =
      dfV fiveModel L C.strip.V x + c * dfV fiveModel L Y x := by
    change mfderiv fiveModel 𝓘(ℝ,ℝ) L x (C.strip.V x + c • Y x) = _
    rw [map_add,map_smul]
    rfl
  have hmono (x : W U) : dfV fiveModel L C.strip.V x ≤ dfV fiveModel L V' x := by
    rw [hrate]
    exact le_add_of_nonneg_right (mul_nonneg hc.le (hY0 x))
  have hpos (x : W U) (hx : x ∈ K) : 0 < dfV fiveModel L V' x := by
    by_cases hx' : dfV fiveModel L C.strip.V x ≤ 0
    · have hb' := hb x hx
      rw [Real.norm_eq_abs] at hb'
      have hl : -b ≤ dfV fiveModel L C.strip.V x := (abs_le.mp hb').1
      have hY := hY1 x ⟨hx,hx'⟩
      rw [hrate]
      have hBound : c ≤ c * dfV fiveModel L Y x := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hY hc.le
      dsimp [c] at hBound
      linarith [le_max_left b (0 : ℝ)]
    · exact (lt_of_not_ge hx').trans_le (hmono x)
  have huniform : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, δ ≤ dfV fiveModel L V' x := by
    by_cases h : K.Nonempty
    · have hCont : ContinuousOn (dfV fiveModel L V') K :=
        original_rate_continuousOn hL5 hVs.continuous.continuousOn
      obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn h hCont
      exact ⟨dfV fiveModel L V' x, hpos x hx, fun y hy => hmin hy⟩
    · exact ⟨1,by norm_num, fun x hx => False.elim (h ⟨x,hx⟩)⟩
  have hBadInt : originalLyapunovBad C K L ⊆ interior T := by
    intro x hx
    have hC : Continuous (dfV fiveModel L Y) :=
      continuousOn_univ.mp (original_rate_continuousOn hL5 hYs.continuous.continuousOn)
    let V := (dfV fiveModel L Y) ⁻¹' Ioi (0 : ℝ)
    have hVo : IsOpen V := isOpen_Ioi.preimage hC
    have hVT : V ⊆ T := by
      intro y hy
      apply hYsup
      apply subset_closure
      intro hzero
      change Y y = 0 at hzero
      change 0 < dfV fiveModel L Y y at hy
      let a : TangentSpace fiveModel y →L[ℝ] ℝ := mfderiv fiveModel 𝓘(ℝ,ℝ) L y
      change 0 < a (Y y) at hy
      rw [hzero,map_zero] at hy
      exact lt_irrefl _ hy
    exact interior_maximal hVT hVo (lt_of_lt_of_le zero_lt_one (hY1 x hx))
  refine ⟨{
    field := V'
    smooth := hVs
    compact := hVc
    changeSupport := T
    support_in := hTO
    bad_interior := hBadInt
    relative_support := ⟨hTc,fun x hx => ?_⟩
    agreement := hEq
    protected_agreement := ?_
    rate_monotone := hmono
    uniform_rate := huniform }⟩
  · have h := (hRoom (hTO hx)).1
    exact ⟨h.1,fun hn => h.2 (subset_closure hn)⟩
  · intro x hx
    have hxT : x ∉ T := by
      intro hxT
      have hh := hRoom (hTO hxT)
      exact hx.elim hh.1.2 (fun h => h hh.2)
    have hN : Tᶜ ∈ 𝓝 x := hTc.isClosed.isOpen_compl.mem_nhds hxT
    filter_upwards [hN] with y hy
    exact hEq y hy

end Poincare4D.B2S
