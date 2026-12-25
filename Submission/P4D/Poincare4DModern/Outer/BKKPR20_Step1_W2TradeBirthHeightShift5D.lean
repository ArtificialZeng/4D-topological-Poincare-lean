import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2TradeBirthBoundedRaw5D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! A local Milnor height shift with no strict wall signs. When the
trajectory-invariant bump has been produced, the vector field itself
is preserved, and hence any bounded-spread estimate survives unchanged. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

open private isCriticalPt_add_const_iff isNondegenerateCrit_add_const_iff from
  Submission.P4D.Poincare4DModern.DiffTop.MorseRearrangement5D

/-- The actual local height normalization of one selected critical point
of a raw Morse field. The sole geometric input is the compact invariant
trajectory bump, not a new field or any critical-value conclusion. -/
theorem w2_raw_trade_shift_height_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ f)
    (hMorse : IsMorse 5 f)
    (X : SmoothVectorField 5 M)
    (hXnn : ∀ w, 0≤X.lieDeriv f w)
    (hXpos : ∀ w, 0<X.lieDeriv f w ↔ ¬ IsCriticalPt 5 f w)
    (p : M) (hp : IsCriticalPt 5 f p)
    {a b c : ℝ} (hfp : f p ∈ Set.Ioo a b) (hc : c ∈ Set.Ioo a b)
    {T : Set M} (hT : IsCompact T) (hpT : p∈T)
    (hcritT : ∀ w∈T, IsCriticalPt 5 f w → w=p)
    (ρ : M → ℝ) (hρ : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ ρ)
    (hρmem : ∀ w, ρ w∈ Set.Icc 0 1)
    (hρvan : ∀ w∉T, ρ w=0)
    (hρone : ρ =ᶠ[𝓝 p] fun _ => 1)
    (hρinv : ∀ w∈T, f w ∈ Set.Ioo a b → X.lieDeriv ρ w=0) :
    ∃ g : M → ℝ,
      ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ g ∧ IsMorse 5 g ∧
      (∀ w∉T, g w=f w) ∧
      g p=c ∧
      (g =ᶠ[𝓝 p] fun w => f w+(c-f p)) ∧
      (∀ w, IsCriticalPt 5 g w ↔ IsCriticalPt 5 f w) ∧
      (∀ w, IsCriticalPt 5 f w → w≠p → g=ᶠ[𝓝 w] f) ∧
      (∀ w, 0≤X.lieDeriv g w) ∧
      (∀ w, 0<X.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w) ∧
      (∀ w, f w∉Set.Ioo a b → g w=f w) := by
  obtain ⟨φ,a',b',η,ha',hb',hη,hφ,hφpos,hφlo,hφhi,hφmid,hφp⟩ :=
    exists_smooth_value_shift_1d_in_Ioo hfp hc
  let g : M → ℝ := fun w => (1-ρ w)*f w+ρ w*φ (f w)
  have hg : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ g :=
    ((contMDiff_const.sub hρ).mul hf).add (hρ.mul (hφ.contMDiff.comp hf))
  have hout (w : M) (hw : w∉T) : g w=f w := by simp [g,hρvan w hw]
  have hevo (w : M) (hw : w∉T) : g =ᶠ[𝓝 w] f :=
    Filter.eventually_of_mem (hT.isClosed.isOpen_compl.mem_nhds hw) fun y hy => hout y hy
  have hevp : g=ᶠ[𝓝 p] fun w => f w+(c-f p) := by
    have hn : ∀ᶠ w in 𝓝 p, f w∈Set.Ioo (f p-η) (f p+η) :=
      hf.continuous.continuousAt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [hρone,hn] with w hw₁ hw₂
    simp only [g,hw₁,sub_self,zero_mul,zero_add,one_mul]
    exact hφmid (f w) ⟨hw₂.1.le,hw₂.2.le⟩
  have hgp : g p=c := by have hh := hevp.eq_of_nhds;linarith
  have hφout (w : M) (hw : f w∉Set.Ioo a b) : φ (f w)=f w := by
    by_cases hl : f w≤a
    · exact hφlo _ (hl.trans ha'.le)
    · have hh : b≤ f w := le_of_not_gt fun h => hw ⟨lt_of_not_ge hl,h⟩
      exact hφhi _ (hb'.le.trans hh)
  have hcoeff (w : M) : 0<(1-ρ w)+ρ w*deriv φ (f w) := by
    rcases eq_or_lt_of_le (hρmem w).1 with h|h
    · rw [←h];norm_num
    · have := mul_pos h (hφpos (f w))
      linarith [(hρmem w).2]
  have hLie (w : M) :
      X.lieDeriv g w = ((1-ρ w)+ρ w*deriv φ (f w))*X.lieDeriv f w := by
    change mfderivReal 5 g w (X.toFun w) = _ * mfderivReal 5 f w (X.toFun w)
    rw [mfderivReal_milnor_mod hf hρ hφ]
    have hzero : (φ (f w)-f w)*mfderivReal 5 ρ w (X.toFun w)=0 := by
      by_cases hw : w∈T
      · by_cases hb : f w∈Set.Ioo a b
        · rw [show mfderivReal 5 ρ w (X.toFun w)=0 from hρinv w hw hb,mul_zero]
        · rw [hφout w hb,sub_self,zero_mul]
      · have hev : ρ=ᶠ[𝓝 w] (fun _ : M => (0:ℝ)) :=
          Filter.eventually_of_mem (hT.isClosed.isOpen_compl.mem_nhds hw) (fun y hy => hρvan y hy)
        rw [mfderivReal_congr_of_eventuallyEq hev]
        simp [mfderivReal]
    rw [hzero,zero_add]
  have hnn (w : M) : 0≤X.lieDeriv g w := by rw [hLie];exact mul_nonneg (hcoeff w).le (hXnn w)
  have hpos (w : M) : 0<X.lieDeriv g w ↔ ¬ IsCriticalPt 5 f w := by
    rw [hLie,mul_pos_iff_of_pos_left (hcoeff w),hXpos]
  have hcrit (w : M) : IsCriticalPt 5 g w ↔ IsCriticalPt 5 f w := by
    constructor
    · intro hh
      by_contra hf'
      have h := (hpos w).mpr hf'
      unfold SmoothVectorField.lieDeriv at h
      rw [(mfderivReal_eq_zero_iff 5 _ _).mpr hh] at h
      simp at h
    · intro hh
      by_cases hw : w=p
      · subst w
        rw [isCriticalPt_congr_of_eventuallyEq hevp,
          isCriticalPt_add_const_iff (c-f p) ((hf p).mdifferentiableAt (by simp))]
        exact hp
      · have hnot : w∉T := fun h => hw (hcritT w h hh)
        exact (isCriticalPt_congr_of_eventuallyEq (hevo w hnot)).mpr hh
  have hM : IsMorse 5 g := by
    intro w _ hw
    have hf' := (hcrit w).mp hw
    by_cases h : w=p
    · subst w
      rw [isNondegenerateCrit_congr_of_eventuallyEq hevp,
        isNondegenerateCrit_add_const_iff (c-f p) ((hf p).mdifferentiableAt (by simp))]
      exact hMorse p (Set.mem_univ _) hp
    · have hnot : w∉T := fun hh => h (hcritT w hh hf')
      exact (isNondegenerateCrit_congr_of_eventuallyEq (hevo w hnot)).mpr (hMorse w (Set.mem_univ _) hf')
  refine ⟨g,hg,hM,hout,hgp,hevp,hcrit,
    fun w hw hne => hevo w (fun hh => hne (hcritT w hh hw)),hnn,
    fun w => (hpos w).trans (not_congr (hcrit w).symm),?_⟩
  intro w hw
  dsimp only [g]
  rw [hφout w hw]
  ring

#print axioms w2_raw_trade_shift_height_5d
end Poincare4DModern.Outer
