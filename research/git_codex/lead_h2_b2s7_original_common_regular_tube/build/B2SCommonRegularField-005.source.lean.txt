import B2SCommonRegularRead
noncomputable section
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap LowerModel

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}

variable {X : OneCrossing C}

namespace OriginalCommonRegularTube

variable (B : OriginalCommonRegularTube X)

/-- One compact swept set including both section faces. -/
def closedTube : Set (W U) :=
  (fun z : ℝ × W U => commonRegularMove C B.cp z.1 z.2) ''
    (Icc B.cp B.cq ×ˢ (closure B.V ∩ S.f ⁻¹' {B.cp}))

omit [T2Space P] in
theorem closedTube_compact_safe :
    IsCompact B.closedTube ∧ B.closedTube ⊆ commonRegularRoom C := by
  have hlevel : IsClosed (S.f ⁻¹' {B.cp}) := isClosed_singleton.preimage S.smooth.continuous
  have hc : IsCompact (Icc B.cp B.cq ×ˢ (closure B.V ∩ S.f ⁻¹' {B.cp})) :=
    isCompact_Icc.prod (B.compact_V.inter_right hlevel)
  have hf : Continuous (fun z : ℝ × W U => commonRegularMove C B.cp z.1 z.2) :=
    (originalFlow_joint_continuous C).comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)
  refine ⟨hc.image hf,?_⟩
  rintro _ ⟨⟨s,y⟩,⟨hs,hy⟩,rfl⟩
  exact B.stays y hy.1 s hs

omit [T2Space P] in
theorem domain_in_closedTube : B.domain ⊆ B.closedTube := by
  intro x hx
  exact ⟨(S.f x,C.flow.π B.cp x),⟨Ioo_subset_Icc_self (B.height_mem hx),
    subset_closure (B.project_p x hx).1,(B.project_p x hx).2⟩,B.inverse_p x hx⟩

omit [T2Space P] in
private theorem roundtrip (C : NativePair S) (a b : ℝ) (y : W U) :
    commonRegularMove C b a (commonRegularMove C a b y) = y := by
  unfold commonRegularMove
  rw [C.flow.add, show a - b + (b - a) = 0 by ring, C.flow.flow_zero]

omit [T2Space P] in
private theorem back_mem {z : W U} (hz : z ∈ B.sectionQ) :
    commonRegularMove C B.cq B.cp z ∈ B.sectionP := by
  rcases hz with ⟨y,hy,rfl⟩
  rwa [roundtrip]

/-- The section transition is the original fixed-time flow restricted to
the two section patches, with the opposite time as inverse. -/
def sectionTransition : B.sectionP ≃ₜ B.sectionQ where
  toFun y := ⟨commonRegularMove C B.cp B.cq y, mem_image_of_mem _ y.2⟩
  invFun z := ⟨commonRegularMove C B.cq B.cp z, B.back_mem z.2⟩
  left_inv y := Subtype.ext (roundtrip C B.cp B.cq y)
  right_inv z := Subtype.ext (roundtrip C B.cq B.cp z)
  continuous_toFun := ((C.flow.continuous_flow (B.cp - B.cq)).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((C.flow.continuous_flow (B.cq - B.cp)).comp continuous_subtype_val).subtype_mk _

omit [T2Space P] in
theorem project_q_mem {x : W U} (hx : x ∈ B.domain) :
    C.flow.π B.cq x ∈ B.sectionQ := by
  refine ⟨C.flow.π B.cp x, B.project_p x hx, ?_⟩
  exact (B.project_commutes hx).1.symm

/-- In the upper model the squared block-norm product is constant on the
lift. Below the upper cut the difference of the squared norms increases,
so the model norm stays above the radius read at the true section. -/
theorem upper_read_above_radius {x : W U} (hx : x ∈ B.domain) :
    (upperNativeChart C).r₀ < morseNorm 5 (upperExtendedModelChart C B.cq x) := by
  let d := upperNativeChart C
  have hq : C.q ∈ ({C.p,C.q} : Finset (W U)) := by simp
  have hxQ : x ∈ upperModelDomain C B.cq B.upper.ρ := hx.1.2
  obtain ⟨y,hy,hey⟩ := hxQ.2
  have hyR : morseNorm 5 y ≤ d.R := hy.1.le.trans B.upper.radius_le
  have hys : d.χ.symm (C.flow.π B.cq x) = y := by
    rw [← hey, d.χ.left_inv (d.hsrc y hyR)]
  have hlarge : d.r₀ < morseNorm 5 y := by
    by_contra! hb
    exact C.flow.π_notMem_closedSmallBall hxQ.1.2 C.q hq ⟨y,hb,hey⟩
  let z := upperModelLift C B.cq x
  have hcut := upperModelProjection_height C B.upper.radius_le
    (Ioo_subset_Icc_self B.upper.cut_mem) hxQ
  rw [hys] at hcut
  have hz : z = UpperModel.modelLift d.hk (S.f C.q) (S.f x) y := by
    unfold z upperModelLift
    rw [hys]
  have hspec := UpperModel.modelLift_spec d.hk (hxQ.1.1.trans B.upper.cut_lt) hy.2
  rw [← hz] at hspec
  have hprod := congrArg (fun v => ‖v‖ ^ 2) hspec.2.2.1
  simp only [norm_smul, norm_norm, mul_pow] at hprod
  have hzheight := hspec.1
  rw [morseNormalForm_split] at hzheight hcut
  have hbelow : S.f x < B.upper.cq := hxQ.1.1
  have hdiff :
      ‖negPart d.hk y‖ ^ 2 - ‖posPart d.hk y‖ ^ 2 ≤
        ‖negPart d.hk z‖ ^ 2 - ‖posPart d.hk z‖ ^ 2 := by
    linarith
  have hdiff0 : 0 ≤ ‖negPart d.hk y‖ ^ 2 - ‖posPart d.hk y‖ ^ 2 := by
    linarith [B.upper.cut_lt]
  have hsq := pow_le_pow_left₀ hdiff0 hdiff (2 : ℕ)
  have hpoly (w : Fin 5 → ℝ) :
      (‖negPart d.hk w‖ ^ 2 + ‖posPart d.hk w‖ ^ 2) ^ 2 =
        (‖negPart d.hk w‖ ^ 2 - ‖posPart d.hk w‖ ^ 2) ^ 2 +
          4 * (‖negPart d.hk w‖ ^ 2 * ‖posPart d.hk w‖ ^ 2) := by ring
  have hsum : (‖negPart d.hk y‖ ^ 2 + ‖posPart d.hk y‖ ^ 2) ^ 2 ≤
      (‖negPart d.hk z‖ ^ 2 + ‖posPart d.hk z‖ ^ 2) ^ 2 := by
    rw [hpoly, hpoly, hprod]
    exact add_le_add hsq le_rfl
  rw [← morseNorm_sq_eq_negPart_add_posPart d.hk y,
    ← morseNorm_sq_eq_negPart_add_posPart d.hk z] at hsum
  have hle : morseNorm 5 y ≤ morseNorm 5 z := by
    by_contra! hlt
    have hz0 : 0 ≤ morseNorm 5 z := by unfold morseNorm; positivity
    have hs := pow_lt_pow_left₀ hlt hz0 (by decide : (4 : ℕ) ≠ 0)
    exact (not_lt_of_ge hsum) (by simpa only [← pow_mul] using hs)
  rw [upperExtendedModelChart_on_tube C B.upper.radius_le
    (Ioo_subset_Icc_self B.upper.cut_mem) B.upper.cut_lt hxQ]
  exact hlarge.trans_le hle

theorem both_reads_field {x : W U} (hx : x ∈ B.domain) :
    mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) (lowerExtendedModelChart C B.cp) x (C.strip.V x) =
      ModelField.modelField (lowerChart C).k (lowerChart C).r₀ (lowerExtendedModelChart C B.cp x) ∧
    mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) (upperExtendedModelChart C B.cq) x (C.strip.V x) =
      ModelField.modelField (upperNativeChart C).k (upperNativeChart C).r₀ (upperExtendedModelChart C B.cq x) := by
  refine ⟨B.lower.extension_field x (Or.inr hx.1.1), B.upper.extension_field x (Or.inr hx.1.2) ?_⟩
  intro _
  linarith [(upperNativeChart C).hr₀, B.upper_read_above_radius hx]

end OriginalCommonRegularTube

end Poincare4D.B2S
