import B2SLowerLyapunovConsumer
import B2SSweptCalibrationConsumer
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Lean

noncomputable section
open Set Function Filter Topology TopologicalSpace Bundle
open scoped ContDiff Manifold Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}

abbrev OriginalNativeField (U : Opens P) := (x : W U) → TangentSpace fiveModel x

abbrev originalFieldSmooth (V : OriginalNativeField U) : Prop :=
  ContMDiff fiveModel (fiveModel.prod 𝓘(ℝ,Fin 5 → ℝ)) ∞
    (fun x => (⟨x,V x⟩ : TangentBundle fiveModel (W U)))

/-- One finite supported cutoff with an open plateau containing the specified
inner set in the actual allowed room. -/
structure OriginalFieldSplice (U : Opens P) (E O : Set (W U)) where
  χ : W U → ℝ
  smooth : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ χ
  compact : HasCompactSupport χ
  support_in : tsupport χ ⊆ O
  values : ∀ x, χ x ∈ Icc 0 1
  plateau : Set (W U)
  plateau_open : IsOpen plateau
  inner_in : E ⊆ plateau
  plateau_one : EqOn χ 1 plateau

private theorem pinned_alignment_cutoff {E O : Set (W U)} (hE : IsCompact E)
    (hO : IsOpen O) (hEO : E ⊆ O) :
    ∃ (χ : W U → ℝ) (N : Set (W U)), IsOpen N ∧ E ⊆ N ∧ N ⊆ O ∧
      ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
      EqOn χ 1 N ∧ ∀ x, χ x ∈ Icc (0 : ℝ) 1 := by
  run_tac
    let n := (Lean.Name.num `_private.B2SCommonRegularCutoff 0) ++ `Poincare4D.B2S.exists_commonSpatialCutoff
    let e ← Lean.Meta.mkConstWithFreshMVarLevels n
    let goal ← Lean.Elab.Tactic.getMainGoal
    Lean.Elab.Tactic.replaceMainGoal (← goal.apply e)
  exacts [hE,hO,hEO]

theorem exists_originalFieldSplice {E O : Set (W U)} (hE : IsCompact E)
    (hO : IsOpen O) (hEO : E ⊆ O) :
    Nonempty (OriginalFieldSplice U E O) := by
  obtain ⟨χ,N,hN,hen,_,hs,hc,hto,h1,hv⟩ := pinned_alignment_cutoff hE hO hEO
  exact ⟨⟨χ,hs,hc,hto,hv,N,hN,hen,h1⟩⟩

namespace OriginalFieldSplice

variable {E O : Set (W U)} (J : OriginalFieldSplice U E O)
  (V₀ V₁ : OriginalNativeField U)

abbrev changeSupport : Set (W U) := tsupport J.χ

def field : OriginalNativeField U :=
  fun x => (1 - J.χ x) • V₀ x + J.χ x • V₁ x

omit [T2Space P] in
theorem field_smooth (h₀ : originalFieldSmooth V₀) (h₁ : originalFieldSmooth V₁) :
    originalFieldSmooth (J.field V₀ V₁) :=
  ((contMDiff_const.sub J.smooth).smul_section h₀).add_section (J.smooth.smul_section h₁)

omit [T2Space P] in
theorem field_outer {x : W U} (hx : x ∉ J.changeSupport) :
    J.field V₀ V₁ x = V₀ x := by
  have he : J.χ x = 0 := image_eq_zero_of_notMem_tsupport hx
  simp [field,he]

omit [T2Space P] in
theorem field_inner {x : W U} (hx : x ∈ J.plateau) :
    J.field V₀ V₁ x = V₁ x := by
  have he : J.χ x = 1 := J.plateau_one hx
  simp [field,he]

omit [T2Space P] in
theorem outer_germ {x : W U} (hx : x ∉ J.changeSupport) :
    ∀ᶠ y in 𝓝 x, J.field V₀ V₁ y = V₀ y := by
  filter_upwards [((isClosed_tsupport J.χ).isOpen_compl).mem_nhds hx] with y hy
  exact J.field_outer V₀ V₁ hy

omit [T2Space P] in
theorem inner_germ {x : W U} (hx : x ∈ E) :
    ∀ᶠ y in 𝓝 x, J.field V₀ V₁ y = V₁ y := by
  filter_upwards [J.plateau_open.mem_nhds (J.inner_in hx)] with y hy
  exact J.field_inner V₀ V₁ hy

omit [T2Space P] in
theorem rate (f : W U → ℝ) (x : W U) :
    dfV fiveModel f (J.field V₀ V₁) x =
      (1 - J.χ x) * dfV fiveModel f V₀ x + J.χ x * dfV fiveModel f V₁ x := by
  change (show ℝ from mfderiv fiveModel 𝓘(ℝ,ℝ) f x
    ((1 - J.χ x) • V₀ x + J.χ x • V₁ x)) = _
  rw [map_add, map_smul, map_smul]
  rfl

omit [T2Space P] in
theorem rate_negative {f : W U → ℝ} {x : W U}
    (h₀ : dfV fiveModel f V₀ x < 0) (h₁ : dfV fiveModel f V₁ x < 0) :
    dfV fiveModel f (J.field V₀ V₁) x < 0 := by
  rw [J.rate]
  obtain ⟨hχ0,hχ1⟩ := J.values x
  by_cases h : J.χ x = 1
  · simpa only [h,sub_self,zero_mul,one_mul,zero_add] using h₁
  · have h0 := mul_neg_of_pos_of_neg (sub_pos.mpr (lt_of_le_of_ne hχ1 h)) h₀
    exact add_neg_of_neg_of_nonpos h0 (mul_nonpos_of_nonneg_of_nonpos hχ0 h₁.le)

omit [T2Space P] in
theorem relative_support (hsafe : O ⊆ originalCancellationRoom D) :
    InteriorSupport Z D J.changeSupport :=
  ⟨J.compact, fun _ hx => ⟨(hsafe (J.support_in hx)).1,
    fun hn => (hsafe (J.support_in hx)).2 (subset_closure hn)⟩⟩

omit [T2Space P] in
theorem protected_germ (hsafe : O ⊆ originalCancellationRoom D)
    {x : W U} (hx : x ∈ closure D.N ∪ (interior Z.carrier)ᶜ) :
    ∀ᶠ y in 𝓝 x, J.field S.V V₁ y = S.V y :=
  J.outer_germ S.V V₁ (fun hh => hx.elim (hsafe (J.support_in hh)).2
    (fun hn => hn (hsafe (J.support_in hh)).1))

omit [T2Space P] in
theorem collar_value (hsafe : O ⊆ originalCancellationRoom D)
    {x : W U} (hx : x ∈ D.N) :
    J.field S.V V₁ x = D.Vref x :=
  ((J.protected_germ V₁ hsafe (Or.inl (subset_closure hx))).self_of_nhds).trans (S.V_fixed x hx)

end OriginalFieldSplice

end Poincare4D.B2S
