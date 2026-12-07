import Poincare4DModern.Outer.BKKPR20_Step1_Close6_Lv3a_StableSphere
import Poincare4DModern.DiffTop.SardTransversality

/-!
# Close6 Lv3b — the bad set of a survivor is null

Let `(Y, Φ)` be a complete smooth flow, `F` a smooth function, `c` a level with smooth regular
hitting time `τ` on its open hit domain `G`, and `φ` a chart.  For an obstacle `z` (index `2` or
`3`, exact linear-model field chart) the points of the level `{F = c}` inside the chart whose
forward trajectory converges to `z` are mapped by the invariant `close6LvPi ∘ φ` into the image
of an open subset of `Euc 2` under a `C^∞` map (`close6LvBadMap`).  Hence for countably many
obstacles the union of these images is `volume`-null in `Euc 3` (`close6Lv_bad_null`), and every
converging point lands in it (`close6Lv_bad_mem`).
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function MeasureTheory
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold

section Close6LvBad

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (Euc 5) M]
  [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]

/-- An obstacle: a point with an exact linear-model field chart of index `2` or `3`. -/
structure Close6LvObstacle (Y : SmoothVectorField 5 M) where
  k : ℕ
  hk : k = 2 ∨ k = 3
  φz : OpenPartialHomeomorph M (Euc 5)
  hφz : φz ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ M
  rz : ℝ
  hrz : 0 < rz
  hcb : Metric.closedBall (0 : Euc 5) rz ⊆ φz.target
  hmodel : ∀ y ∈ Metric.closedBall (0 : Euc 5) rz, chartVec φz Y.toFun y = morseGrad2 k y

variable {Y : SmoothVectorField 5 M}

/-- The centre of an obstacle. -/
def Close6LvObstacle.z (o : Close6LvObstacle Y) : M := o.φz.symm 0

/-- The parametrized half-radius descending sphere of an obstacle. -/
def Close6LvObstacle.sph (o : Close6LvObstacle Y) (u : Euc 2) : M :=
  o.φz.symm (close6LvSph o.k (o.rz / 2) u)

omit [T2Space M] in
lemma Close6LvObstacle.sph_mem (o : Close6LvObstacle Y) (u : Euc 2) :
    close6LvSph o.k (o.rz / 2) u ∈ Metric.closedBall (0 : Euc 5) o.rz := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hn : ‖close6LvSph o.k (o.rz / 2) u‖ = o.rz / 2 := by
    have hρ : (0 : ℝ) ≤ o.rz / 2 := by linarith [o.hrz]
    rw [← sq_eq_sq₀ (norm_nonneg _) hρ, norm_sq_euc5]
    unfold close6LvSph
    split_ifs
    · simp only [mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
      have h1 := Real.cos_sq_add_sin_sq (u 0)
      have h2 := Real.cos_sq_add_sin_sq (u 1)
      calc (o.rz / 2 * Real.cos (u 0) * Real.cos (u 1)) ^ 2 + (o.rz / 2 * Real.cos (u 0) * Real.sin (u 1)) ^ 2 +
            (o.rz / 2 * Real.sin (u 0)) ^ 2 + 0 ^ 2 + 0 ^ 2
          = (o.rz / 2) ^ 2 * (Real.cos (u 0) ^ 2 * (Real.cos (u 1) ^ 2 + Real.sin (u 1) ^ 2) +
              Real.sin (u 0) ^ 2) := by ring
        _ = (o.rz / 2) ^ 2 := by rw [h2, mul_one, h1, mul_one]
    · simp only [mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
      have h1 := Real.cos_sq_add_sin_sq (u 0)
      calc (o.rz / 2 * Real.cos (u 0)) ^ 2 + (o.rz / 2 * Real.sin (u 0)) ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2
          = (o.rz / 2) ^ 2 * (Real.cos (u 0) ^ 2 + Real.sin (u 0) ^ 2) := by ring
        _ = (o.rz / 2) ^ 2 := by rw [h1, mul_one]
  rw [hn]; linarith [o.hrz]

omit [T2Space M] in
lemma Close6LvObstacle.contMDiff_sph (o : Close6LvObstacle Y) :
    ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc 5)) ∞ o.sph := by
  have hs : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ o.φz.symm o.φz.target :=
    contMDiffOn_symm_of_mem_maximalAtlas o.hφz
  intro u
  exact (hs.contMDiffAt (o.φz.open_target.mem_nhds (o.hcb (o.sph_mem u)))).comp u
    (close6Lv_contDiff_sph o.k (o.rz / 2)).contMDiff.contMDiffAt

/-- The bad map of an obstacle: flow the descending sphere back to the level, read the invariant
in the survivor's chart. -/
def close6LvBadMap (Φ : ℝ → M → M) (τ : M → ℝ) (φ : OpenPartialHomeomorph M (Euc 5))
    (o : Close6LvObstacle Y) (u : Euc 2) : Euc 3 :=
  close6LvPi (φ (Φ (τ (o.sph u)) (o.sph u)))

/-- Its domain of definition. -/
def close6LvBadDom (Φ : ℝ → M → M) (τ : M → ℝ) (G : Set M) (φ : OpenPartialHomeomorph M (Euc 5))
    (o : Close6LvObstacle Y) : Set (Euc 2) :=
  {u | o.sph u ∈ G ∧ Φ (τ (o.sph u)) (o.sph u) ∈ φ.source ∧
    0 < close6LvA2 (φ (Φ (τ (o.sph u)) (o.sph u)))}

omit [T2Space M] in
/-- **Nullity.** -/
theorem close6Lv_bad_null {ι : Type*} [Countable ι]
    (Φ : ℝ → M → M)
    (hΦsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc 5))) (𝓘(ℝ, Euc 5)) ∞ (Function.uncurry Φ))
    {τ : M → ℝ} {G : Set M} (hτsm : ContMDiffOn (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ τ G)
    {φ : OpenPartialHomeomorph M (Euc 5)} (hφ : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ M)
    (o : ι → Close6LvObstacle Y) :
    volume (⋃ i, close6LvBadMap Φ τ φ (o i) '' close6LvBadDom Φ τ G φ (o i)) = 0 := by
  refine measure_iUnion_null fun i => ?_
  apply volume_image_eq_zero_of_lt (by norm_num : 2 < 3)
  -- smoothness of `u ↦ Φ (τ (sph u)) (sph u)` on the domain
  set s := close6LvBadDom Φ τ G φ (o i) with hs
  have hσ := (o i).contMDiff_sph
  have hτσ : ContMDiffOn (𝓘(ℝ, Euc 2)) 𝓘(ℝ, ℝ) ∞ (fun u => τ ((o i).sph u)) s :=
    hτsm.comp hσ.contMDiffOn (fun u hu => hu.1)
  have hH : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc 5)) ∞
      (fun u => Φ (τ ((o i).sph u)) ((o i).sph u)) s :=
    hΦsm.comp_contMDiffOn (hτσ.prodMk hσ.contMDiffOn)
  have hφsm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source :=
    contMDiffOn_of_mem_maximalAtlas hφ
  have hφH : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc 5)) ∞
      (fun u => φ (Φ (τ ((o i).sph u)) ((o i).sph u))) s :=
    hφsm.comp hH (fun u hu => hu.2.1)
  have hφH' : ContDiffOn ℝ ∞ (fun u => φ (Φ (τ ((o i).sph u)) ((o i).sph u))) s :=
    contMDiffOn_iff_contDiffOn.mp hφH
  have hPi := close6Lv_contDiffOn_Pi.comp hφH' (fun u hu => hu.2.2)
  exact hPi.differentiableOn (by simp)

/-- The centre of an obstacle is fixed by the flow: the constant curve solves the chart ODE. -/
lemma Close6LvObstacle.flow_fixed (o : Close6LvObstacle Y) (Φ : ℝ → M → M)
    (hΦ0 : ∀ p, Φ 0 p = p) (hΦcurve : ∀ p, Y.IsIntegralCurve (fun t => Φ t p) Set.univ) (t : ℝ) :
    Φ t o.z = o.z := by
  have h0t : (0 : Euc 5) ∈ o.φz.target := o.hcb (Metric.mem_closedBall_self o.hrz.le)
  have hzs : o.z ∈ o.φz.source := o.φz.map_target h0t
  have hz0 : o.φz o.z = 0 := o.φz.right_inv h0t
  have hcv : chartVec o.φz Y.toFun (o.φz o.z) = 0 := by
    rw [hz0, o.hmodel 0 (Metric.mem_closedBall_self o.hrz.le)]
    ext i; simp [morseGrad2, morseGradVec]
  let p := o.z
  let l : ℝ := min 0 t - 1
  let q : ℝ := max 0 t + 1
  have h0 : (0 : ℝ) ∈ Set.Ioo l q := ⟨by dsimp [l]; linarith [min_le_left (0 : ℝ) t],
    by dsimp [q]; linarith [le_max_left (0 : ℝ) t]⟩
  have ht : t ∈ Set.Ioo l q := ⟨by dsimp [l]; linarith [min_le_right (0 : ℝ) t],
    by dsimp [q]; linarith [le_max_right (0 : ℝ) t]⟩
  have hc : Y.IsIntegralCurve (fun _ => p) (Set.Ioo l q) := by
    refine ⟨continuousOn_const, fun v _ e he hs => ?_⟩
    have hd₁ : HasDerivAt (fun _ : ℝ => o.φz p) (chartVec o.φz Y.toFun (o.φz p)) v := by
      rw [hcv]; exact hasDerivAt_const v _
    exact Y.hasDerivAt_chart_of_chart o.hφz he continuousAt_const hzs hs hd₁
  have hf : Y.IsIntegralCurve (fun v => Φ v p) (Set.Ioo l q) :=
    ⟨(hΦcurve p).1.mono (Set.subset_univ _), fun v _ => (hΦcurve p).2 v (Set.mem_univ v)⟩
  exact Y.integralCurve_unique_of_Ioo h0 hf hc (hΦ0 p) t ht

omit [T2Space M] in
/-- The field derivative of a smooth function vanishes at the centre of an obstacle. -/
lemma Close6LvObstacle.lieDeriv_z_eq_zero (o : Close6LvObstacle Y) {F : M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ F) : Y.lieDeriv F o.z = 0 := by
  have h0t : (0 : Euc 5) ∈ o.φz.target := o.hcb (Metric.mem_closedBall_self o.hrz.le)
  change Y.lieDeriv F (o.φz.symm 0) = 0
  rw [Y.lieDeriv_chart hF o.hφz h0t, o.hmodel 0 (Metric.mem_closedBall_self o.hrz.le)]
  have : morseGrad2 o.k (0 : Euc 5) = 0 := by ext i; simp [morseGrad2, morseGradVec]
  rw [this, map_zero]

/-- **Membership.** A point of the level, inside the chart, with positive ascent, whose forward
trajectory converges to the obstacle, has its invariant in the obstacle's bad image. -/
theorem close6Lv_bad_mem
    (Φ : ℝ → M → M) (hΦ0 : ∀ p, Φ 0 p = p) (hΦadd : ∀ s t p, Φ s (Φ t p) = Φ (s + t) p)
    (hΦcurve : ∀ p, Y.IsIntegralCurve (fun t => Φ t p) Set.univ)
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ F) {c : ℝ} {τ : M → ℝ} {G : Set M}
    (hGdef : ∀ p, p ∈ G ↔ ∃ t : ℝ, F (Φ t p) = c ∧ 0 < Y.lieDeriv F (Φ t p))
    (hτuniq : ∀ p ∈ G, ∀ t : ℝ, F (Φ t p) = c → t = τ p)
    {φ : OpenPartialHomeomorph M (Euc 5)}
    (o : Close6LvObstacle Y) {h : M} (hFh : F h = c) (hpos : 0 < Y.lieDeriv F h)
    (hsrc : h ∈ φ.source) (hA : 0 < close6LvA2 (φ h))
    (hlim : Tendsto (fun t : ℝ => Φ t h) atTop (𝓝 o.z)) :
    close6LvPi (φ h) ∈ close6LvBadMap Φ τ φ o '' close6LvBadDom Φ τ G φ o := by
  obtain ⟨T₀, _, hT⟩ := w2_convergent_flow_enters_stable_axis_5d Y Φ hΦcurve hlim o.hφz o.hrz
    o.hcb rfl o.k o.hmodel
  obtain ⟨hqs, hqball, hqstab⟩ := hT T₀ le_rfl
  set q := Φ T₀ h with hq
  set u₀ := o.φz q with hu₀
  have hu₀r : ‖u₀‖ < o.rz := by
    have := hqball; rwa [Metric.mem_ball, dist_zero_right] at this
  -- `u₀ ≠ 0`, otherwise `h` would be the (fixed) centre, where the field vanishes
  have hu₀pos : 0 < ‖u₀‖ := by
    rcases (norm_nonneg u₀).lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have hu0 : u₀ = 0 := norm_eq_zero.mp heq.symm
      have hqz : q = o.z := by
        change q = o.φz.symm 0
        rw [← hu0, hu₀, o.φz.left_inv hqs]
      have hhz : h = o.z := by
        have hfix := o.flow_fixed Φ hΦ0 hΦcurve (-T₀)
        have hb : Φ (-T₀) q = h := by rw [hq, hΦadd, neg_add_cancel, hΦ0]
        rw [← hb, hqz, hfix]
      have hlie0 : Y.lieDeriv F o.z = 0 := o.lieDeriv_z_eq_zero hF
      rw [hhz] at hpos
      linarith
  have hqback : o.φz.symm u₀ = q := o.φz.left_inv hqs
  obtain ⟨t', u, hu⟩ := close6Lv_flow_reaches_stable_sphere isOpen_univ Φ hΦ0 hΦcurve o.hk o.hφz
    o.hcb (Set.subset_univ _) o.hmodel hu₀pos hu₀r hqstab (by linarith [o.hrz] : 0 < o.rz / 2)
    (by linarith [o.hrz])
  rw [hqback] at hu
  -- `s := sph u` is reached from `h` at time `T₀ + t'`
  have hs : Φ (t' + T₀) h = o.sph u := by rw [← hΦadd, ← hq, hu]; rfl
  have hback : Φ (-(t' + T₀)) (o.sph u) = h := by rw [← hs, hΦadd, neg_add_cancel, hΦ0]
  have hsG : o.sph u ∈ G := (hGdef _).mpr ⟨-(t' + T₀), by rw [hback, hFh], by rw [hback]; exact hpos⟩
  have hτ : τ (o.sph u) = -(t' + T₀) := (hτuniq _ hsG _ (by rw [hback, hFh])).symm
  have hhit : Φ (τ (o.sph u)) (o.sph u) = h := by rw [hτ, hback]
  refine ⟨u, ⟨hsG, by rw [hhit]; exact hsrc, by rw [hhit]; exact hA⟩, ?_⟩
  unfold close6LvBadMap
  rw [hhit]

end Close6LvBad

end Poincare4DModern.Outer

#print axioms Poincare4DModern.Outer.close6Lv_bad_null
#print axioms Poincare4DModern.Outer.close6Lv_bad_mem
