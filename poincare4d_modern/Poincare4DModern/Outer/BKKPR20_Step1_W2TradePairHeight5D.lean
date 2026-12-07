import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeBirthHeightShift5D
import Batteries.Tactic.OpenPrivate

/-! Exact two-value normalization on a regular tube carrying a local
birth, fixing the original Morse data away from that tube. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5
open private isCriticalPt_add_const_iff isNondegenerateCrit_add_const_iff from
  Poincare4DModern.DiffTop.MorseRearrangement5D

private theorem w2_value_shift_exact_in_interval {a b x y : ℝ}
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t, t ≤ a ∨ b ≤ t → φ t=t) ∧
      (∀ z, z ≤ a ∨ b ≤ z → φ =ᶠ[𝓝 z] id) ∧
      φ x = y ∧ φ =ᶠ[𝓝 x] fun t => t+(y-x) := by
  obtain ⟨φ,a',b',η,ha,hb,hη,hφ,hφd,hlo,hhi,hmid,hxy⟩ :=
    exists_smooth_value_shift_1d_in_Ioo hx hy
  refine ⟨φ,hφ,hφd,?_,?_,hxy,?_⟩
  · intro t ht; rcases ht with h | h
    · exact hlo _ (h.trans ha.le)
    · exact hhi _ (hb.le.trans h)
  · intro z hz
    rcases hz with h | h
    · exact Filter.eventually_of_mem (Iic_mem_nhds (h.trans_lt ha)) fun t ht => hlo _ ht
    · exact Filter.eventually_of_mem (Ici_mem_nhds (hb.trans_le h)) fun t ht => hhi _ ht
  · filter_upwards [Icc_mem_nhds (by linarith : x-η<x) (by linarith : x<x+η)] with t ht
    exact hmid t ht

/-- Smooth increasing real normalization of any ordered pair inside a
common open interval, identity near both caps, exact translations near
both shifted values. This is not restricted to the small-birth regime. -/
theorem w2_exists_general_pair_height_normalization
    {a b x y u v : ℝ} (hax : a < x) (hxy : x < y) (hyb : y < b)
    (hau : a < u) (huv : u < v) (hvb : v < b) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t, t ≤ a ∨ b ≤ t → φ t=t) ∧
      φ x = u ∧ φ y = v ∧
      φ =ᶠ[𝓝 x] (fun t => t+(u-x)) ∧ φ =ᶠ[𝓝 y] (fun t => t+(v-y)) := by
  have comp_aux : ∀ (x₀ y₀ u₀ v₀ : ℝ) (f g : ℝ → ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      (∀ t,0<deriv f t) → (∀ t,0<deriv g t) →
      (∀ t,t≤a ∨ b≤t → f t=t) → (∀ t,t≤a ∨ b≤t → g t=t) →
      f x₀=u₀ → g y₀=v₀ → f =ᶠ[𝓝 y₀] id → g =ᶠ[𝓝 u₀] id →
      f =ᶠ[𝓝 x₀] (fun t => t+(u₀-x₀)) → g =ᶠ[𝓝 y₀] (fun t => t+(v₀-y₀)) →
      ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t,0<deriv φ t) ∧
        (∀ t,t≤a ∨ b≤t → φ t=t) ∧ φ x₀=u₀ ∧ φ y₀=v₀ ∧
        φ =ᶠ[𝓝 x₀] (fun t => t+(u₀-x₀)) ∧ φ =ᶠ[𝓝 y₀] (fun t => t+(v₀-y₀)) := by
    intro x₀ y₀ u₀ v₀ f g hf hg hfd hgd hfo hgo hfx hgy hfy hgu hfxE hgyE
    let φ := g ∘ f
    have hfy_eq : f y₀ = y₀ := hfy.eq_of_nhds
    have hgu_eq : g u₀ = u₀ := hgu.eq_of_nhds
    refine ⟨φ,hg.comp hf,?_,?_,?_,?_,?_,?_⟩
    · intro t
      rw [show deriv φ t = deriv g (f t)*deriv f t from
        (((hg.differentiable (by simp) (f t)).hasDerivAt).comp t
          ((hf.differentiable (by simp) t).hasDerivAt)).deriv]
      exact mul_pos (hgd _) (hfd _)
    · intro t ht
      change g (f t)=t
      rw [hfo t ht,hgo t ht]
    · change g (f x₀)=u₀; rw [hfx,hgu_eq]
    · change g (f y₀)=v₀; rw [hfy_eq,hgy]
    · have hguf : ∀ᶠ t in 𝓝 x₀, g (f t) = f t := by
        have hh : Tendsto f (𝓝 x₀) (𝓝 u₀) := by rw [←hfx];exact hf.continuous.continuousAt
        exact hh.eventually hgu
      filter_upwards [hguf,hfxE] with t ht ht'
      change g (f t)=t+(u₀-x₀)
      rw [ht,ht']
    · filter_upwards [hfy,hgyE] with t ht ht'
      change g (f t)=t+(v₀-y₀)
      change f t=t at ht
      rw [ht,ht']
  by_cases huy : u < y
  · obtain ⟨f,hf,hfd,hfo,hfE,hfx,hfxE⟩ := w2_value_shift_exact_in_interval
      (show x ∈ Ioo a y from ⟨hax,hxy⟩) (show u ∈ Ioo a y from ⟨hau,huy⟩)
    obtain ⟨g,hg,hgd,hgo,hgE,hgy,hgyE⟩ := w2_value_shift_exact_in_interval
      (show y ∈ Ioo u b from ⟨huy,hyb⟩) (show v ∈ Ioo u b from ⟨huv,hvb⟩)
    exact comp_aux x y u v f g hf hg hfd hgd
      (fun t ht => hfo t (ht.imp id fun h => hyb.le.trans h))
      (fun t ht => hgo t (ht.imp (fun h => h.trans hau.le) id)) hfx hgy
      (hfE y (Or.inr le_rfl)) (hgE u (Or.inl le_rfl)) hfxE hgyE
  · have hyu : y ≤ u := le_of_not_gt huy
    obtain ⟨f,hf,hfd,hfo,hfE,hfy,hfyE⟩ := w2_value_shift_exact_in_interval
      (show y ∈ Ioo x b from ⟨hxy,hyb⟩) (show v ∈ Ioo x b from ⟨hxy.trans_le hyu |>.trans huv,hvb⟩)
    obtain ⟨g,hg,hgd,hgo,hgE,hgx,hgxE⟩ := w2_value_shift_exact_in_interval
      (show x ∈ Ioo a v from ⟨hax,(hxy.trans_le hyu).trans huv⟩) (show u ∈ Ioo a v from ⟨hau,huv⟩)
    obtain ⟨φ,hφ,hφd,hφo,hφy,hφx,hφyE,hφxE⟩ := comp_aux y x v u f g hf hg hfd hgd
      (fun t ht => hfo t (ht.imp (fun h => h.trans hax.le) id))
      (fun t ht => hgo t (ht.imp id fun h => hvb.le.trans h)) hfy hgx
      (hfE x (Or.inl le_rfl)) (hgE v (Or.inr le_rfl)) hfyE hgxE
    exact ⟨φ,hφ,hφd,hφo,hφx,hφy,hφxE,hφyE⟩

/-- A compact invariant tube carrying a birth pair permits exact two-value
normalization with the vector field literally unchanged. No wall assumption;
all remaining critical germs are unchanged and both moved germs are translations. -/
theorem w2_raw_trade_reparam_pair_in_tube_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ f)
    (hMorse : IsMorse 5 f) (X : SmoothVectorField 5 M)
    (hXnn : ∀ w, 0 ≤ X.lieDeriv f w)
    (hXpos : ∀ w, 0 < X.lieDeriv f w ↔ ¬ IsCriticalPt 5 f w)
    (p q : M) (hp : IsCriticalPt 5 f p) (hq : IsCriticalPt 5 f q)
    {a b u v : ℝ} (hap : a < f p) (hpq : f p < f q) (hqb : f q < b)
    (hau : a < u) (huv : u < v) (hvb : v < b)
    {K : Set M} (hK : IsCompact K)
    (hcritK : ∀ w ∈ K, IsCriticalPt 5 f w → w=p ∨ w=q)
    (ρ : M → ℝ) (hρ : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ ρ)
    (hρmem : ∀ w, ρ w ∈ Icc 0 1) (hρvan : ∀ w ∉ K, ρ w=0)
    (hρp : ρ =ᶠ[𝓝 p] fun _ => 1) (hρq : ρ =ᶠ[𝓝 q] fun _ => 1)
    (hρinv : ∀ w ∈ K, f w ∈ Ioo a b → X.lieDeriv ρ w=0) :
    ∃ g : M → ℝ, ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ g ∧ IsMorse 5 g ∧
      (∀ w ∉ K, g w=f w) ∧ g p=u ∧ g q=v ∧
      (g =ᶠ[𝓝 p] fun w => f w+(u-f p)) ∧
      (g =ᶠ[𝓝 q] fun w => f w+(v-f q)) ∧
      (∀ w, IsCriticalPt 5 g w ↔ IsCriticalPt 5 f w) ∧
      (∀ w, IsCriticalPt 5 f w → w≠p → w≠q → g=ᶠ[𝓝 w] f) ∧
      (∀ w,0≤X.lieDeriv g w) ∧
      (∀ w,0<X.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w) ∧
      (∀ w,f w∉Ioo a b → g w=f w) := by
  obtain ⟨φ,hφ,hφpos,hφout,hφp,hφq,hφpE,hφqE⟩ :=
    w2_exists_general_pair_height_normalization hap hpq hqb hau huv hvb
  let g : M → ℝ := fun w => (1-ρ w)*f w+ρ w*φ (f w)
  have hg : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ g :=
    ((contMDiff_const.sub hρ).mul hf).add (hρ.mul (hφ.contMDiff.comp hf))
  have hout (w : M) (hw : w∉K) : g w=f w := by simp [g,hρvan w hw]
  have hevo (w : M) (hw : w∉K) : g =ᶠ[𝓝 w] f :=
    Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hw) fun y hy => hout y hy
  have hevp : g=ᶠ[𝓝 p] fun w => f w+(u-f p) := by
    have h := hf.continuous.continuousAt (x:=p)
    filter_upwards [hρp,h.eventually hφpE] with w hw₁ hw₂
    simp only [g,hw₁,sub_self,zero_mul,zero_add,one_mul]
    exact hw₂
  have hevq : g=ᶠ[𝓝 q] fun w => f w+(v-f q) := by
    have h := hf.continuous.continuousAt (x:=q)
    filter_upwards [hρq,h.eventually hφqE] with w hw₁ hw₂
    simp only [g,hw₁,sub_self,zero_mul,zero_add,one_mul]
    exact hw₂
  have hgp : g p=u := by have hh := hevp.eq_of_nhds;linarith
  have hgq : g q=v := by have hh := hevq.eq_of_nhds;linarith
  have hφout' (w : M) (hw : f w∉Ioo a b) : φ (f w)=f w := by
    apply hφout
    rcases le_or_gt (f w) a with h|h
    · exact Or.inl h
    · exact Or.inr (le_of_not_gt fun hh => hw ⟨h,hh⟩)
  have hcoeff (w : M) : 0<(1-ρ w)+ρ w*deriv φ (f w) := by
    rcases eq_or_lt_of_le (hρmem w).1 with h|h
    · rw [←h];norm_num
    · have := mul_pos h (hφpos (f w));linarith [(hρmem w).2]
  have hLie (w : M) : X.lieDeriv g w = ((1-ρ w)+ρ w*deriv φ (f w))*X.lieDeriv f w := by
    change mfderivReal 5 g w (X.toFun w) = _ * mfderivReal 5 f w (X.toFun w)
    rw [mfderivReal_milnor_mod hf hρ hφ]
    have hzero : (φ (f w)-f w)*mfderivReal 5 ρ w (X.toFun w)=0 := by
      by_cases hw : w∈K
      · by_cases hb : f w∈Ioo a b
        · rw [show mfderivReal 5 ρ w (X.toFun w)=0 from hρinv w hw hb,mul_zero]
        · rw [hφout' w hb,sub_self,zero_mul]
      · have hev : ρ=ᶠ[𝓝 w] (fun _ : M => (0:ℝ)) :=
          Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hw) (fun y hy => hρvan y hy)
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
          isCriticalPt_add_const_iff (u-f p) ((hf p).mdifferentiableAt (by simp))]
        exact hp
      · by_cases hq' : w=q
        · subst w
          rw [isCriticalPt_congr_of_eventuallyEq hevq,
            isCriticalPt_add_const_iff (v-f q) ((hf q).mdifferentiableAt (by simp))]
          exact hq
        · have hnot : w∉K := fun h => (hcritK w h hh).elim hw hq'
          exact (isCriticalPt_congr_of_eventuallyEq (hevo w hnot)).mpr hh
  have hM : IsMorse 5 g := by
    intro w _ hw
    have hf' := (hcrit w).mp hw
    by_cases h : w=p
    · subst w
      rw [isNondegenerateCrit_congr_of_eventuallyEq hevp,
        isNondegenerateCrit_add_const_iff (u-f p) ((hf p).mdifferentiableAt (by simp))]
      exact hMorse p (Set.mem_univ _) hp
    · by_cases hq' : w=q
      · subst w
        rw [isNondegenerateCrit_congr_of_eventuallyEq hevq,
          isNondegenerateCrit_add_const_iff (v-f q) ((hf q).mdifferentiableAt (by simp))]
        exact hMorse q (Set.mem_univ _) hq
      · have hnot : w∉K := fun hh => (hcritK w hh hf').elim h hq'
        exact (isNondegenerateCrit_congr_of_eventuallyEq (hevo w hnot)).mpr (hMorse w (Set.mem_univ _) hf')
  refine ⟨g,hg,hM,hout,hgp,hgq,hevp,hevq,hcrit,
    fun w hw hne hne' => hevo w (fun hh => (hcritK w hh hw).elim hne hne'),hnn,
    fun w => (hpos w).trans (not_congr (hcrit w).symm),?_⟩
  intro w hw
  simp [g,hφout' w hw]
  ring

#print axioms w2_exists_general_pair_height_normalization
#print axioms w2_raw_trade_reparam_pair_in_tube_5d
end Poincare4DModern.Outer
