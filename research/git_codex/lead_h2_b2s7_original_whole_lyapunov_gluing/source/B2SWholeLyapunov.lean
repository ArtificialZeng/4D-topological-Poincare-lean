import B2SWholeLyapunovGlue

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}

variable {X : OneCrossing C} {B : OriginalCommonRegularTube X}
  {A : OriginalCommonBlendCutoffs B} {R : OriginalCommonCalibratedPatch A}

namespace WholeLyapunov

omit [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- Choose one coefficient for the entire compact complement. Only where
the axial rate is nonpositive does it require control by the quadratic rate. -/
theorem uniform_positive_sum {K O : Set (W U)} {a q : W U → ℝ} (hK : IsCompact K)
    (hO : IsOpen O) (ha : Continuous a) (hq : ContinuousOn q K)
    (hn : ∀ x ∈ K, 0 ≤ q x)
    (hpos : ∀ x ∈ K \ O, 0 < q x ∨ (q x = 0 ∧ 0 < a x))
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) :
    ∃ μ ∈ Ioc 0 μ₀, ∀ x ∈ K \ O, 0 < q x + μ * a x := by
  let J := (K \ O) ∩ {x | a x ≤ 0}
  have hJ : IsCompact J := (hK.diff hO).inter_right (isClosed_le ha continuous_const)
  have hqp (x : W U) (hx : x ∈ J) : 0 < q x :=
    (hpos x hx.1).resolve_right (fun h => hx.2.not_gt h.2)
  obtain ⟨ε,hε,hmin⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ J, ε ≤ q x := by
    by_cases h : J.Nonempty
    · obtain ⟨x,hx,hm⟩ := hJ.exists_isMinOn h (hq.mono (fun _ hx => hx.1.1))
      exact ⟨q x,hqp x hx,fun y hy => hm hy⟩
    · exact ⟨1,one_pos,fun x hx => (h ⟨x,hx⟩).elim⟩
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  let b := max 1 M
  have hb : 0 < b := one_pos.trans_le (le_max_left _ _)
  let μ := min μ₀ (ε / (2 * b))
  have hμ : 0 < μ := lt_min hμ₀ (div_pos hε (by positivity))
  refine ⟨μ,⟨hμ,min_le_left _ _⟩,?_⟩
  intro x hx
  by_cases hax : 0 < a x
  · exact add_pos_of_nonneg_of_pos (hn x hx.1) (mul_pos hμ hax)
  have hJx : x ∈ J := ⟨hx,le_of_not_gt hax⟩
  have ha' : -b ≤ a x := by
    have ham : |a x| ≤ M := by simpa only [Real.norm_eq_abs] using hM x hx.1
    have hamb : |a x| ≤ b := ham.trans (le_max_right _ _)
    linarith [neg_abs_le (a x)]
  have hmul := mul_le_mul_of_nonneg_left ha' hμ.le
  have hsmall : μ * (2 * b) ≤ ε :=
    (le_div_iff₀ (mul_pos (by norm_num) hb)).mp (min_le_right _ _)
  nlinarith only [hmul,hsmall,hmin x hJx,hε]

variable (G : GluedProfiles X)

omit [T2Space P] in
theorem GluedProfiles.choose_supported (O : Set (W U)) (hO : IsOpen O) (hΓ : closure (range X.gamma) ⊆ O) :
    ∃ F : W U → ℝ, ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ F ∧ HasCompactSupport F ∧
      tsupport F ⊆ originalCancellationRoom D ∧ originalLyapunovBad C G.K F ⊆ O ∧
      ∀ x ∈ originalLyapunovBad C G.K F, mfderiv fiveModel 𝓘(ℝ,ℝ) F x ≠ 0 := by
  have hcont := C.strip.smooth.continuous.continuousOn (s := G.K)
  obtain ⟨μ,hμ,hpos⟩ := uniform_positive_sum G.compact_K hO
    (continuousOn_univ.mp (original_rate_continuousOn G.smoothA C.strip.smooth.continuous.continuousOn))
    (original_rate_continuousOn G.smoothQ hcont)
    G.quad_nonnegative (fun x hx => G.off_crossing x hx.1 (fun h => hx.2 (hΓ h))) G.μ₀_pos
  let F : W U → ℝ := fun x => G.quadratic x + μ * G.axial x
  have hsm : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ F :=
    G.smoothQ.add (contMDiff_const.mul G.smoothA)
  have hsup : tsupport F ⊆ tsupport G.quadratic ∪ tsupport G.axial := by
    apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
    intro x hx
    by_contra h
    have hq := image_eq_zero_of_notMem_tsupport (f := G.quadratic) (fun hy => h (Or.inl hy))
    have ha := image_eq_zero_of_notMem_tsupport (f := G.axial) (fun hy => h (Or.inr hy))
    exact hx (by simp [F,hq,ha])
  refine ⟨F,(fiveCoordinates.contMDiff_transContinuousLinearEquiv_left (I := nativeModel)).mp hsm,
    (G.compactQ.union G.compactA).of_isClosed_subset (isClosed_tsupport _) hsup,
    hsup.trans G.support_safe,?_,fun x hx => G.differential μ hμ x hx.1⟩
  intro x hx
  by_contra ho
  have h := hpos x ⟨hx.1,ho⟩
  have he := sum_rate (C := C) (G.smoothQ.contMDiffAt.mdifferentiableAt (x := x) (by simp))
    (G.smoothA.contMDiffAt.mdifferentiableAt (x := x) (by simp)) μ
  have hb : dfV fiveModel (fun y => G.quadratic y + μ * G.axial y) C.strip.V x ≤ 0 := hx.2
  rw [he] at hb
  exact (not_le_of_gt h) hb

end WholeLyapunov

theorem exists_originalWholeLyapunov (L : OriginalCentralLyapunovPatch R)
    (hclear : closure (range X.gamma) ⊆ originalCancellationRoom D) :
    Nonempty (OriginalWholeLyapunov X) := by
  obtain ⟨G⟩ := WholeLyapunov.exists_gluedProfiles L hclear
  exact ⟨⟨G.K,G.compact_K,G.covers,G.safe,G.physical,G.strip,G.choose_supported⟩⟩

namespace OriginalWholeLyapunov

variable (J : OriginalWholeLyapunov X)

omit [T2Space P] in
theorem exact_supplier (O : Set (W U)) (hO : IsOpen O) (hΓ : closure (range X.gamma) ⊆ O) :
    ∃ F : W U → ℝ, ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ F ∧
      originalLyapunovBad C J.K F ⊆ O ∧
      ∀ x ∈ originalLyapunovBad C J.K F, mfderiv fiveModel 𝓘(ℝ,ℝ) F x ≠ 0 := by
  obtain ⟨F,hsm,_,_,hbad,hnz⟩ := J.supplier O hO hΓ
  exact ⟨F,hsm,hbad,hnz⟩

omit [T2Space P] in
theorem rate_outside {O : Set (W U)} {F : W U → ℝ}
    (hbad : originalLyapunovBad C J.K F ⊆ O) {x : W U} (hx : x ∈ J.K \ O) :
    0 < dfV fiveModel F C.strip.V x :=
  lt_of_not_ge (fun h => hx.2 (hbad ⟨hx.1,h⟩))

/-- Apply the exact original transit theorem to the glued scalar supplier. -/
theorem modified_flow_passage :
    ∃ (O : Set (W U)) (L : W U → ℝ) (A : OriginalSupportedAscentField C J.K O L)
      (Φ : W U → ℝ → W U), IsOpen O ∧ closure (range X.gamma) ⊆ O ∧
      OriginalNoReturn C J.K O ∧ (∀ x, Φ x 0 = x) ∧
      (∀ x, IsMIntegralCurve (Φ x) (toNativeField A.field)) ∧
      (∀ x s t, Φ x (t+s) = Φ (Φ x s) t) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod nativeModel) nativeModel ∞ (fun q : ℝ × W U => Φ q.2 q.1) ∧
      (∀ x t, (Φ x t ∈ range (bottom (U : Set P)) ↔ x ∈ range (bottom (U : Set P))) ∧
        (Φ x t ∈ range (top (U : Set P)) ↔ x ∈ range (top (U : Set P)))) ∧
      (∃ η : ℝ, 0 < η ∧ 2*η < C.b-C.a ∧
        ∀ x, S.f x ∈ Icc C.a (C.a+η) ∪ Icc (C.b-η) C.b →
          x ∉ A.changeSupport ∧ dfV fiveModel S.f A.field x = -1) ∧
      ∃ B : ℝ, 0 < B ∧ ∀ x, S.f x ∈ Icc C.a C.b →
        ∃ t ∈ Icc 0 B, S.f (Φ x t) = C.a ∧
          (∀ u ∈ Icc 0 t, S.f (Φ x u) ∈ Icc C.a C.b) ∧
          ∀ u ∈ Ico 0 t, C.a < S.f (Φ x u) :=
  exists_original_modified_flow_passage X J.compact_K J.covers J.safe J.exact_supplier

end OriginalWholeLyapunov
end Poincare4D.B2S
