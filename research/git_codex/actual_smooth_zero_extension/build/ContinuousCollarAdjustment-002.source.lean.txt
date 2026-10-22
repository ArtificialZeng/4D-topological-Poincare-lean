import ActualIntegerFraming
import ActualSmoothBoundaryGerm
import WholeBoundaryParameter
import Mathlib.Topology.UrysohnsLemma

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualSmoothZeroExtension
open DifferentialGeometry.Topology ManifoldRelativeImmersion ActualImmersionNormalFrame
open ActualNormalQuotientBundle ActualSmoothNormalQuotientBundle ActualSmoothNormalTrivialization
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle
open ActualIntegerFramingObstruction ActualWholeWhitneyBoundarySection ActualWholeBoundaryInteger
open ActualSmoothPrescribedBoundaryGerm WholeWhitneyCollar
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Actual complex Tietze extension through real and imaginary parts. -/
theorem complex_closed_extension (K : Set ℂ) (hK : IsClosed K) (f : C(K,ℂ)) :
    ∃ F : C(ℂ,ℂ), ∀ z : K, F z=f z := by
  let a : C(K,ℝ) := ⟨fun z => (f z).re,Complex.continuous_re.comp f.continuous⟩
  let b : C(K,ℝ) := ⟨fun z => (f z).im,Complex.continuous_im.comp f.continuous⟩
  obtain ⟨fr,hr⟩ := a.exists_extension hK.isClosedEmbedding_subtypeVal
  obtain ⟨fi,hi⟩ := b.exists_extension hK.isClosedEmbedding_subtypeVal
  let F : C(ℂ,ℂ) := ⟨fun z => (fr z:ℂ)+(fi z:ℂ)*Complex.I,
    (Complex.continuous_ofReal.comp fr.continuous).add
      ((Complex.continuous_ofReal.comp fi.continuous).mul continuous_const)⟩
  refine ⟨F,?_⟩
  intro z
  have hrz : fr z=(f z).re := ContinuousMap.congr_fun hr z
  have hiz : fi z=(f z).im := ContinuousMap.congr_fun hi z
  apply Complex.ext <;> simp [F,hrz,hiz]

/-- Compact nonzero coefficients supply the margin; it is not an extra success input. -/
theorem compact_coefficient_margin (K : Set ℂ) (hK : IsCompact K) (hne : K.Nonempty)
    (F : C(ℂ,ℂ)) (hn : ∀ z∈K,F z≠0) :
    ∃ δ : ℝ,0<δ ∧ ∀ z∈K,2*δ≤‖F z‖ := by
  obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn hne F.continuous.norm.continuousOn
  refine ⟨‖F z‖/2,half_pos (norm_pos_iff.mpr (hn z hz)),?_⟩
  intro y hy
  have hm : ‖F z‖≤‖F y‖ := hmin hy
  linarith

/-- Extend a continuous actual germ from a smaller CLOSED neighborhood of a
compact boundary; no smoothness or retraction of a disk homeomorphism is used. -/
theorem continuous_germ_ambient_extension (B U : Set ℂ) (hB : IsCompact B)
    (hU : IsOpen U) (hBU : B⊆U) (g : ℂ→ℂ) (hg : ContinuousOn g U) :
    ∃ V : Set ℂ,IsOpen V ∧ B⊆V ∧ closure V⊆U ∧
      ∃ G : C(ℂ,ℂ),EqOn G g (closure V) := by
  obtain ⟨V,hV,hBV,hVU,_hVc⟩ := exists_open_between_and_isCompact_closure hB hU hBU
  let gc : C(closure V,ℂ) := ⟨fun z => g z,(hg.mono hVU).domRestrict⟩
  obtain ⟨G,hG⟩ := complex_closed_extension (closure V) isClosed_closure gc
  refine ⟨V,hV,hBV,hVU,G,?_⟩
  intro z hz
  exact hG ⟨z,hz⟩

/-- The missing genuine continuous collar adjustment. A continuous nonzero disk
extension is ALTERED to agree with the given germ on the closure of an OPEN
whole-boundary room. The convex splice is nonzero by an actual compact margin.
This is a proved internal leaf, not an additional final-target premise. -/
theorem continuous_collar_adjustment
    (K B U : Set ℂ) (hK : IsCompact K) (hne : K.Nonempty)
    (hB : IsCompact B) (hBK : B⊆K) (hU : IsOpen U) (hBU : B⊆U)
    (f : C(K,ℂ)) (hn : ∀ z : K,f z≠0)
    (g : ℂ→ℂ) (hg : ContinuousOn g U)
    (hb : ∀ z, ∀ hz : z∈B, f ⟨z,hBK hz⟩=g z) :
    ∃ F : C(ℂ,ℂ),(∀ z∈K,F z≠0) ∧
      ∃ V : Set ℂ,IsOpen V ∧ B⊆V ∧ closure V⊆U ∧ EqOn F g (closure V) := by
  obtain ⟨F,hF⟩ := complex_closed_extension K hK.isClosed f
  have hFn : ∀ z∈K,F z≠0 := fun z hz => by rw [hF ⟨z,hz⟩];exact hn ⟨z,hz⟩
  obtain ⟨δ,hδ,hmargin⟩ := compact_coefficient_margin K hK hne F hFn
  obtain ⟨V₁,hV₁,hBV₁,hV₁U,G,hG⟩ := continuous_germ_ambient_extension B U hB hU hBU g hg
  let W : Set ℂ := V₁ ∩ {z | dist (G z) (F z)<δ}
  have hW : IsOpen W := hV₁.inter (isOpen_lt (G.continuous.dist F.continuous) continuous_const)
  have hBW : B⊆W := by
    intro z hz
    refine ⟨hBV₁ hz,?_⟩
    have hGe : G z=g z := hG (subset_closure (hBV₁ hz))
    have hFe : F z=g z := (hF ⟨z,hBK hz⟩).trans (hb z hz)
    change dist (G z) (F z)<δ
    simpa only [hGe,hFe,dist_self] using hδ
  obtain ⟨V,hV,hBV,hVW,_hVc⟩ := exists_open_between_and_isCompact_closure hB hW hBW
  obtain ⟨a,ha0,ha1,harange⟩ := exists_continuous_zero_one_of_isClosed
    hW.isClosed_compl isClosed_closure (Set.disjoint_left.mpr (fun z hz hzV => hz (hVW hzV)))
  let H : C(ℂ,ℂ) := ⟨fun z => (1-a z) • F z+a z • G z,
    (continuous_const.sub a.continuous).smul F.continuous |>.add (a.continuous.smul G.continuous)⟩
  refine ⟨H,?_,V,hV,hBV,?_,?_⟩
  · intro z hz
    by_cases hw : z∈W
    · exact coefficient_segment_nonzero (F z) (G z) δ hδ (hmargin z hz) hw.2 ⟨a z,harange z⟩
    · have ha : a z=0 := ha0 hw
      simpa only [H,ContinuousMap.coe_mk,ha,sub_zero,one_smul,zero_smul,add_zero] using hFn z hz
  · exact fun z hz => hV₁U (subset_closure (hVW hz).1)
  · intro z hz
    have ha : a z=1 := ha1 hz
    change (1-a z) • F z+a z • G z=g z
    rw [ha,sub_self,zero_smul,one_smul,zero_add]
    exact hG (subset_closure (hVW hz).1)

end Poincare4D.ActualSmoothZeroExtension
