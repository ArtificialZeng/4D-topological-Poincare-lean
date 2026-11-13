import HCCollar
import CappedNativeCompleteness
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
/-- A compact set has one common smooth flow neighbourhood and time interval,
provided a smooth compactly supported field tangent to the ends is supplied.
This reuses the original capped-cylinder boundary flow, not a boundaryless atlas. -/
theorem hc_uniform_capped_flow
    (V : (w : W U) → TangentSpace nativeModel w)
    (hV : ContMDiff nativeModel nativeModel.tangent ∞
      (fun w => (⟨w, V w⟩ : TangentBundle nativeModel (W U))))
    (htan : NativeFlow.TangentToEnds U V) (hc : IsCompact (tsupport V))
    (K : Set (W U)) (hK : IsCompact K) :
    ∃ R : Set (W U), IsOpen R ∧ K ⊆ R ∧ ∃ ε : ℝ, 0 < ε ∧
      ∃ F : W U × ℝ → W U,
        ContMDiffOn (nativeModel.prod 𝓘(ℝ)) nativeModel ∞ F (R ×ˢ Ioo (-ε) ε) ∧
        (∀ w, F (w, 0) = w) ∧
        (∀ w t (e : Side), F (w,t) ∈ sideSet U e ↔ w ∈ sideSet U e) ∧
        (∀ w, IsMIntegralCurve (fun t => F (w,t)) V) ∧
        (∀ w s t, F (w,t+s) = F (F (w,s),t)) := by
  classical
  obtain ⟨Φ, hzero, hcurve, hgroup, hstrata, _hstationary, hlocal⟩ :=
    NativeBoundaryFlow.exists_capped_complete_solution_family U V hV htan hc
  choose O hO hp T hT hsm using hlocal
  obtain ⟨a, ha⟩ := hK.elim_finite_subcover O hO
    (fun w _ => mem_iUnion.mpr ⟨w, hp w⟩)
  have hmin : ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ a, ε ≤ T p := by
    clear ha
    induction a using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert p a hpa ih =>
        obtain ⟨ε, hε, hle⟩ := ih
        refine ⟨min ε (T p), lt_min hε (hT p), ?_⟩
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hle q hq)
  obtain ⟨ε, hε, hle⟩ := hmin
  let R := ⋃ p ∈ a, O p
  refine ⟨R, isOpen_iUnion (fun p => isOpen_iUnion (fun _ => hO p)), ha, ε, hε,
    (fun q => Φ q.1 q.2), ?_, hzero, ?_, hcurve, hgroup⟩
  · have hswap : ContMDiff (nativeModel.prod 𝓘(ℝ)) (𝓘(ℝ).prod nativeModel) ∞
        (fun q : W U × ℝ => (q.2, q.1)) := contMDiff_snd.prodMk contMDiff_fst
    intro q hq
    obtain ⟨p, hpa, hqp⟩ := mem_iUnion₂.mp hq.1
    have hqt : q.2 ∈ Ioo (-(T p)) (T p) :=
      ⟨lt_of_le_of_lt (neg_le_neg (hle p hpa)) hq.2.1,
        lt_of_lt_of_le hq.2.2 (hle p hpa)⟩
    have hat : ContMDiffAt (𝓘(ℝ).prod nativeModel) nativeModel ∞
        (fun z : ℝ × W U => Φ z.2 z.1) (q.2, q.1) :=
      (hsm p).contMDiffAt ((isOpen_Ioo.prod (hO p)).mem_nhds ⟨hqt, hqp⟩)
    exact (hat.comp q hswap.contMDiffAt).contMDiffWithinAt
  · intro w t e
    cases e with
    | bottom => exact (hstrata w t).1
    | top => exact (hstrata w t).2.1


/-- Pointwise normalization of a nonzero scalar derivative. This does not assert
smooth dependence of the chosen direction. -/
lemma hc_normalized_direction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (hL : L ≠ 0) : ∃ v : E, L v = 1 := by
  classical
  have hex : ∃ x, L x ≠ 0 := by
    by_contra h
    push_neg at h
    apply hL
    ext x
    exact h x
  obtain ⟨x, hx⟩ := hex
  refine ⟨(L x)⁻¹ • x, ?_⟩
  simp [hx]

lemma hc_neat_level_direction {X : Set (W U)} (N : NeatFrontier U X)
    (w : W U) (hw : N.ρ w = N.c) :
    ∃ v : TangentSpace nativeModel w, mfderiv nativeModel 𝓘(ℝ) N.ρ w v = 1 :=
  hc_normalized_direction _ (N.regular w hw)

lemma hc_neat_bottom_direction {X : Set (W U)} (N : NeatFrontier U X)
    (p : P) (hp : N.ρ (bottom (U : Set P) p) = N.c) :
    ∃ v : Euclidean4, mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ)
      (fun q : P => N.ρ (bottom (U : Set P) q)) p v = 1 :=
  hc_normalized_direction _ (N.bottom_regular p hp)

lemma hc_neat_top_direction {X : Set (W U)} (N : NeatFrontier U X)
    (u : U) (hu : N.ρ (top (U : Set P) u) = N.c) :
    ∃ v : Euclidean4, mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ)
      (fun q : U => N.ρ (top (U : Set P) q)) u v = 1 :=
  hc_normalized_direction _ (N.top_regular u hu)

end Poincare4D.H1.Handle
