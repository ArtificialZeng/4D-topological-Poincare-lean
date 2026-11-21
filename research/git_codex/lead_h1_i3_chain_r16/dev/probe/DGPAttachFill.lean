import DGPBasic

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.DGP

/-- Insert a prescribed annular read into a continuous filling of its unit
circle. A radial fold travels from the unit circle down to the seam and
then keeps the prescribed annular read literally unchanged. -/
theorem attach_shell_to_filling {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] {V : Set M} {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    {f a : E → M} (hf : ContinuousOn f (closedBall 0 1)) (hfV : MapsTo f (closedBall 0 1) V)
    (ha : ContinuousOn a (shell E r)) (haV : MapsTo a (shell E r) V)
    (he : EqOn f a (sphere 0 1)) :
    ∃ (s : ℝ) (g : E → M), r < s ∧ s < 1 ∧
      ContinuousOn g (closedBall 0 1) ∧ MapsTo g (closedBall 0 1) V ∧
      EqOn g a {z | s ≤ ‖z‖} := by
  classical
  let s := (r+1)/2
  have hs : r < s := by dsimp [s]; linarith
  have hs' : s < 1 := by dsimp [s]; linarith
  have hh : 1/2 < s := by dsimp [s]; linarith
  let p := (1-s)/(s-1/2)
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hs'.le) (sub_nonneg.mpr hh.le)
  have hp' : p*(s-1/2) = 1-s := div_mul_cancel₀ _ (sub_ne_zero.mpr hh.ne')
  let q (t : ℝ) := 1 - p*(t-1/2)
  have hq : q s = s := by dsimp [q]; linarith
  have hqAnti : Antitone q := fun a b hab => by
    dsimp [q]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub_right hab _) hp) _
  let t (n : ℝ) := max n (q n)
  have htHalf : t (1/2) = 1 := by
    dsimp [t,q]
    norm_num
  have htId (n : ℝ) (hn : s ≤ n) : t n = n :=
    max_eq_left (((hqAnti hn).trans_eq hq).trans hn)
  have htMin (n : ℝ) : s ≤ t n := by
    rcases le_total s n with h | h
    · exact h.trans (le_max_left _ _)
    · exact (hq ▸ hqAnti h).trans (le_max_right _ _)
  have htMax (n : ℝ) (hn : 1/2 ≤ n) (hn' : n ≤ 1) : t n ≤ 1 := by
    refine max_le hn' ((hqAnti hn).trans_eq ?_)
    simp [q]
  let C : Set E := {z | ‖z‖ ≤ 1/2}
  let T : Set E := {z | 1/2 ≤ ‖z‖}
  have hC : IsClosed C := isClosed_le continuous_norm continuous_const
  have hT : IsClosed T := isClosed_le continuous_const continuous_norm
  have hCT : closure Cᶜ ⊆ T := closure_minimal (fun z h => le_of_not_ge (show ¬ ‖z‖ ≤ 1/2 from h)) hT
  let u (z : E) := (2 : ℝ) • z
  let v (z : E) := (t ‖z‖ / ‖z‖) • z
  have hUn (z : E) : ‖u z‖ = 2*‖z‖ := by
    simp [u,norm_smul]
  have hVz (z : E) (hz : z ∈ T) : ‖z‖ ≠ 0 := by
    have h : 1/2 ≤ ‖z‖ := hz
    exact ne_of_gt (by linarith)
  have hVn (z : E) (hz : z ∈ T) : ‖v z‖ = t ‖z‖ := by
    change ‖(t ‖z‖ / ‖z‖) • z‖ = t ‖z‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg
      ((hr.trans hs).le.trans (htMin _)) (norm_nonneg _)),div_mul_cancel₀ _ (hVz z hz)]
  have hu : MapsTo u (closedBall 0 1 ∩ C) (closedBall 0 1) := by
    intro z hz
    rw [mem_closedBall_zero_iff,hUn]
    have h : ‖z‖ ≤ 1/2 := hz.2
    linarith
  have hv : MapsTo v (closedBall 0 1 ∩ T) (shell E r) := by
    intro z hz
    refine ⟨?_,?_⟩
    · rw [mem_closedBall_zero_iff,hVn z hz.2]
      exact htMax _ hz.2 (mem_closedBall_zero_iff.mp hz.1)
    · change r ≤ ‖v z‖
      rw [hVn z hz.2]
      exact hs.le.trans (htMin _)
  have hvC : ContinuousOn v T := by
    have hc : Continuous (fun z : E => t ‖z‖) :=
      continuous_norm.max (continuous_const.sub (continuous_const.mul (continuous_norm.sub continuous_const)))
    exact (hc.continuousOn.div continuous_norm.continuousOn hVz).smul continuous_id.continuousOn
  let g := C.piecewise (f ∘ u) (a ∘ v)
  refine ⟨s,g,hs,hs',?_,?_,?_⟩
  · apply ContinuousOn.piecewise
    · intro z hz
      have hfront : z ∈ closure C ∩ closure Cᶜ := by
        simpa only [← frontier_eq_closure_inter_closure] using hz.2
      have hc : z ∈ C := hC.closure_eq ▸ hfront.1
      have hTz : z ∈ T := hCT hfront.2
      have hn : ‖z‖ = 1/2 := le_antisymm hc hTz
      have hUV : v z = u z := by
        change (t ‖z‖ / ‖z‖) • z = (2 : ℝ) • z
        rw [hn,htHalf]
        norm_num
      change f (u z) = a (v z)
      rw [hUV]
      apply he
      rw [mem_sphere_zero_iff_norm,hUn,hn]
      norm_num
    · rw [hC.closure_eq]
      exact hf.comp ((continuous_const.smul continuous_id).continuousOn) hu
    · have hsub : closedBall (0 : E) 1 ∩ closure Cᶜ ⊆ closedBall 0 1 ∩ T :=
        fun _ hz => ⟨hz.1,hCT hz.2⟩
      exact (ha.comp (hvC.mono inter_subset_right) hv).mono hsub
  · intro z hz
    by_cases h : z ∈ C
    · rw [show g z = f (u z) from C.piecewise_eq_of_mem _ _ h]
      exact hfV (hu ⟨hz,h⟩)
    · rw [show g z = a (v z) from C.piecewise_eq_of_notMem _ _ h]
      have hTz : z ∈ T := le_of_not_ge (show ¬ ‖z‖ ≤ 1/2 from h)
      exact haV (hv ⟨hz,hTz⟩)
  · intro z hz
    have hn : s ≤ ‖z‖ := hz
    have hb : 1/2 < ‖z‖ := hh.trans_le hn
    have hc : z ∉ C := not_le_of_gt hb
    have hid : v z = z := by
      change (t ‖z‖ / ‖z‖) • z = z
      rw [htId _ hn,div_self (hVz z hb.le),one_smul]
    rw [show g z = a (v z) from C.piecewise_eq_of_notMem _ _ hc,hid]

end Poincare4D.H1.Handle.DGP
