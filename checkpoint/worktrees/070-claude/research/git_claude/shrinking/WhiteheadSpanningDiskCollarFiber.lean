import WhiteheadSpanningDiskCollarTrunc

/-!
# Regions under a continuous profile are closed disks, with exact interior and frontier

For `ℓ < r` and a continuous profile `h ≥ 0` vanishing exactly at `ℓ` and `r` (positive in between), the planar region
`fiberRegion ℓ r h = {ℓ ≤ s ≤ r, |t| ≤ h s}` is the image of the closed unit disk of `ℂ` under the fiberwise linear map
`fiberParam ℓ r h z = (S (Re z), Im z · h (S (Re z)) / √(1 - Re z²))`, `S` affine onto `[ℓ, r]`; this is a homeomorphism
(`exists_fiberHomeo`), the unit circle goes onto `fiberEdge` and the open disk onto `fiberInner`; moreover
`interior (fiberRegion ℓ r h) = fiberInner ℓ r h` and `frontier (fiberRegion ℓ r h) = fiberEdge ℓ r h`. Used for the
truncated clasp disk and for the original capsule `spanDomain` (CL-WHITEHEAD-COLLAR-TRUNCATION). Generic planar
topology only; nothing here concerns the Whitehead geometry.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Real Topology Filter

section Fiber

variable (ℓ r : ℝ) (h : ℝ → ℝ)

/-- The region under the profile `h` over `[ℓ, r]`. -/
def fiberRegion : Set (ℝ × ℝ) := {p | ℓ ≤ p.1 ∧ p.1 ≤ r ∧ |p.2| ≤ h p.1}
/-- Its edge `{|t| = h s}`. -/
def fiberEdge : Set (ℝ × ℝ) := {p | ℓ ≤ p.1 ∧ p.1 ≤ r ∧ |p.2| = h p.1}
/-- Its inside `{|t| < h s}` over `(ℓ, r)`. -/
def fiberInner : Set (ℝ × ℝ) := {p | ℓ < p.1 ∧ p.1 < r ∧ |p.2| < h p.1}

/-- The affine coordinate `[-1, 1] → [ℓ, r]`. -/
def fiberS (x : ℝ) : ℝ := (ℓ + r) / 2 + x * ((r - ℓ) / 2)

/-- The fiberwise linear parametrization by the closed unit disk. -/
def fiberParam (z : ℂ) : ℝ × ℝ := (fiberS ℓ r z.re, z.im * (h (fiberS ℓ r z.re) / Real.sqrt (1 - z.re ^ 2)))

/-- The hypotheses on the profile. -/
structure FiberProfile : Prop where
  lt : ℓ < r
  cont : Continuous h
  nonneg : ∀ s, 0 ≤ h s
  left : h ℓ = 0
  right : h r = 0
  pos : ∀ s, ℓ < s → s < r → 0 < h s

variable {ℓ r h}

theorem fiberS_neg_one : fiberS ℓ r (-1) = ℓ := by unfold fiberS; ring
theorem fiberS_one : fiberS ℓ r 1 = r := by unfold fiberS; ring

theorem fiberS_mem (H : FiberProfile ℓ r h) {x : ℝ} (hx : |x| ≤ 1) : ℓ ≤ fiberS ℓ r x ∧ fiberS ℓ r x ≤ r := by
  have hL : 0 < (r - ℓ) / 2 := by linarith [H.lt]
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  constructor
  · rw [← fiberS_neg_one (ℓ := ℓ) (r := r)]; unfold fiberS; nlinarith
  · rw [← fiberS_one (ℓ := ℓ) (r := r)]; unfold fiberS; nlinarith

theorem fiberS_mem_strict (H : FiberProfile ℓ r h) {x : ℝ} (hx : |x| < 1) :
    ℓ < fiberS ℓ r x ∧ fiberS ℓ r x < r := by
  have hL : 0 < (r - ℓ) / 2 := by linarith [H.lt]
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  constructor
  · rw [← fiberS_neg_one (ℓ := ℓ) (r := r)]; unfold fiberS; nlinarith
  · rw [← fiberS_one (ℓ := ℓ) (r := r)]; unfold fiberS; nlinarith

theorem fiberS_injective (H : FiberProfile ℓ r h) : Function.Injective (fiberS ℓ r) := by
  intro x y hxy
  unfold fiberS at hxy
  have hL : 0 < (r - ℓ) / 2 := by linarith [H.lt]
  have h' : (x - y) * ((r - ℓ) / 2) = 0 := by linarith
  rcases mul_eq_zero.1 h' with h'' | h''
  · linarith
  · linarith

theorem fiber_end (H : FiberProfile ℓ r h) {x : ℝ} (hx : |x| = 1) : h (fiberS ℓ r x) = 0 := by
  rcases abs_eq zero_le_one |>.1 hx with e | e
  · rw [e, fiberS_one, H.right]
  · rw [e, fiberS_neg_one, H.left]

theorem fiberParam_snd_abs (H : FiberProfile ℓ r h) {z : ℂ} (hz : |z.re| < 1) :
    |(fiberParam ℓ r h z).2| = |z.im| * h (fiberS ℓ r z.re) / Real.sqrt (1 - z.re ^ 2) := by
  show |z.im * (h (fiberS ℓ r z.re) / Real.sqrt (1 - z.re ^ 2))| = _
  rw [abs_mul, abs_div, abs_of_pos (sqrt_one_sub_pos hz), abs_of_nonneg (H.nonneg _), mul_div_assoc]

theorem abs_fiberParam_snd_le (H : FiberProfile ℓ r h) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    |(fiberParam ℓ r h z).2| ≤ h (fiberS ℓ r z.re) := by
  have hh := H.nonneg (fiberS ℓ r z.re)
  rcases abs_re_lt_one_or hz with hre | ⟨-, h0⟩
  · rw [fiberParam_snd_abs H hre, div_le_iff₀ (sqrt_one_sub_pos hre), mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_im_le_sqrt hz) hh
  · show |z.im * _| ≤ _
    rw [h0, zero_mul, abs_zero]; exact hh

theorem fiberParam_mem (H : FiberProfile ℓ r h) {z : ℂ} (hz : ‖z‖ ≤ 1) : fiberParam ℓ r h z ∈ fiberRegion ℓ r h := by
  obtain ⟨h1, h2⟩ := fiberS_mem H ((Complex.abs_re_le_norm z).trans hz)
  exact ⟨h1, h2, abs_fiberParam_snd_le H hz⟩

theorem fiberParam_injOn (H : FiberProfile ℓ r h) : InjOn (fiberParam ℓ r h) (closedBall (0 : ℂ) 1) := by
  intro z hz w hw hzw
  rw [mem_closedBall_zero_iff] at hz hw
  have hre : z.re = w.re := fiberS_injective H (congrArg Prod.fst hzw)
  have him : z.im * (h (fiberS ℓ r z.re) / Real.sqrt (1 - z.re ^ 2)) =
      w.im * (h (fiberS ℓ r w.re) / Real.sqrt (1 - w.re ^ 2)) := congrArg Prod.snd hzw
  rw [← hre] at him
  refine Complex.ext hre ?_
  rcases abs_re_lt_one_or hz with h1 | ⟨h1, h2⟩
  · obtain ⟨hs1, hs2⟩ := fiberS_mem_strict H h1
    exact mul_right_cancel₀ (div_pos (H.pos _ hs1 hs2) (sqrt_one_sub_pos h1)).ne' him
  · rcases abs_re_lt_one_or hw with h3 | ⟨-, h4⟩
    · rw [← hre] at h3; linarith
    · rw [h2, h4]

theorem fiberParam_surjOn (H : FiberProfile ℓ r h) :
    SurjOn (fiberParam ℓ r h) (closedBall (0 : ℂ) 1) (fiberRegion ℓ r h) := by
  intro p hp
  obtain ⟨h1, h2, h3⟩ := hp
  have hL : 0 < (r - ℓ) / 2 := by linarith [H.lt]
  set x := (p.1 - (ℓ + r) / 2) / ((r - ℓ) / 2) with hxdef
  have hSx : fiberS ℓ r x = p.1 := by
    rw [hxdef]; unfold fiberS; rw [div_mul_cancel₀ _ hL.ne']; ring
  have hx : |x| ≤ 1 := by
    rw [abs_le, hxdef, le_div_iff₀ hL, div_le_iff₀ hL]; constructor <;> linarith
  rcases lt_or_eq_of_le hx with hx' | hx'
  · have hpos := sqrt_one_sub_pos hx'
    obtain ⟨hs1, hs2⟩ := fiberS_mem_strict H hx'
    have hh := H.pos _ hs1 hs2
    rw [hSx] at hh
    set y := p.2 * Real.sqrt (1 - x ^ 2) / h p.1 with hydef
    refine ⟨⟨x, y⟩, mem_closedBall_zero_iff.2 ?_, ?_⟩
    · rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_le_one]
      have hsq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith [abs_lt.1 hx'])
      have hy2 : y ^ 2 ≤ 1 - x ^ 2 := by
        rw [hydef, div_pow, mul_pow, hsq, div_le_iff₀ (by positivity)]
        have : p.2 ^ 2 ≤ h p.1 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
        nlinarith [sq_nonneg x]
      nlinarith
    · show (fiberS ℓ r x, y * (h (fiberS ℓ r x) / Real.sqrt (1 - x ^ 2))) = p
      refine Prod.ext hSx ?_
      show y * (h (fiberS ℓ r x) / Real.sqrt (1 - x ^ 2)) = p.2
      rw [hydef, hSx]
      field_simp
  · have hend : h p.1 = 0 := by rw [← hSx]; exact fiber_end H hx'
    have ht : p.2 = 0 := by rw [hend] at h3; exact abs_nonpos_iff.1 h3
    refine ⟨⟨x, 0⟩, mem_closedBall_zero_iff.2 ?_, ?_⟩
    · rw [Complex.norm_def, Complex.normSq_mk, mul_zero, add_zero, Real.sqrt_mul_self_eq_abs]; exact hx
    · show (fiberS ℓ r x, 0 * _) = p
      rw [zero_mul, hSx, ← ht]

theorem continuousOn_fiberParam (H : FiberProfile ℓ r h) :
    ContinuousOn (fiberParam ℓ r h) (closedBall (0 : ℂ) 1) := by
  have hS : Continuous (fiberS ℓ r) := continuous_const.add (continuous_id.mul continuous_const)
  have hhS : Continuous fun z : ℂ => h (fiberS ℓ r z.re) := H.cont.comp (hS.comp Complex.continuous_re)
  refine ContinuousOn.prodMk (hS.comp Complex.continuous_re).continuousOn ?_
  intro z hz
  have hz' := mem_closedBall_zero_iff.1 hz
  rcases abs_re_lt_one_or hz' with hre | ⟨hre, h0⟩
  · have hpos : Real.sqrt (1 - z.re ^ 2) ≠ 0 := (sqrt_one_sub_pos hre).ne'
    have hsq : Continuous fun w : ℂ => Real.sqrt (1 - w.re ^ 2) :=
      Real.continuous_sqrt.comp (continuous_const.sub (Complex.continuous_re.pow 2))
    exact (Complex.continuous_im.continuousAt.mul (hhS.continuousAt.div hsq.continuousAt hpos)).continuousWithinAt
  · have hval : h (fiberS ℓ r z.re) = 0 := fiber_end H hre
    show Tendsto (fun w : ℂ => w.im * (h (fiberS ℓ r w.re) / Real.sqrt (1 - w.re ^ 2))) (𝓝[closedBall 0 1] z)
      (𝓝 (z.im * (h (fiberS ℓ r z.re) / Real.sqrt (1 - z.re ^ 2))))
    rw [h0, zero_mul]
    refine squeeze_zero_norm' (a := fun w : ℂ => h (fiberS ℓ r w.re)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with w hw
      rw [Real.norm_eq_abs]
      exact abs_fiberParam_snd_le H (mem_closedBall_zero_iff.1 hw)
    · have := hhS.continuousAt (x := z)
      rw [ContinuousAt, hval] at this
      exact this.mono_left nhdsWithin_le_nhds

/-- **The region under the profile is a closed disk.** -/
theorem exists_fiberHomeo (H : FiberProfile ℓ r h) :
    ∃ e : Metric.closedBall (0 : ℂ) 1 ≃ₜ fiberRegion ℓ r h, ∀ z, (e z : ℝ × ℝ) = fiberParam ℓ r h z := by
  let f : Metric.closedBall (0 : ℂ) 1 → fiberRegion ℓ r h :=
    fun z => ⟨fiberParam ℓ r h z, fiberParam_mem H (mem_closedBall_zero_iff.1 z.2)⟩
  have hf : Continuous f :=
    ((continuousOn_fiberParam H).comp_continuous continuous_subtype_val (fun z => z.2)).subtype_mk _
  have hinj : Function.Injective f := fun z w hzw =>
    Subtype.ext (fiberParam_injOn H z.2 w.2 (congrArg Subtype.val hzw))
  have hsurj : Function.Surjective f := by
    rintro ⟨p, hp⟩
    obtain ⟨z, hz, rfl⟩ := fiberParam_surjOn H hp
    exact ⟨⟨z, hz⟩, rfl⟩
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  exact ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩), fun z => rfl⟩

theorem fiberParam_image_closedBall (H : FiberProfile ℓ r h) :
    fiberParam ℓ r h '' closedBall (0 : ℂ) 1 = fiberRegion ℓ r h :=
  Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact fiberParam_mem H (mem_closedBall_zero_iff.1 hz))
    (fiberParam_surjOn H)

theorem isCompact_fiberRegion (H : FiberProfile ℓ r h) : IsCompact (fiberRegion ℓ r h) := by
  rw [← fiberParam_image_closedBall H]
  exact (isCompact_closedBall 0 1).image_of_continuousOn (continuousOn_fiberParam H)

theorem isOpen_fiberInner (H : FiberProfile ℓ r h) : IsOpen (fiberInner ℓ r h) :=
  (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_fst continuous_const).inter
    (isOpen_lt (continuous_abs.comp continuous_snd) (H.cont.comp continuous_fst)))

theorem fiberInner_subset (_H : FiberProfile ℓ r h) : fiberInner ℓ r h ⊆ fiberRegion ℓ r h :=
  fun _ hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩

theorem fiberEdge_subset : fiberEdge ℓ r h ⊆ fiberRegion ℓ r h := fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.le⟩

theorem disjoint_fiberInner_fiberEdge : Disjoint (fiberInner ℓ r h) (fiberEdge ℓ r h) :=
  Set.disjoint_left.2 fun _ h1 h2 => absurd h2.2.2 (ne_of_lt h1.2.2)

/-- The region is its inside together with its edge. -/
theorem fiberRegion_diff_inner (H : FiberProfile ℓ r h) :
    fiberRegion ℓ r h \ fiberInner ℓ r h = fiberEdge ℓ r h := by
  ext p
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, hni⟩
    refine ⟨h1, h2, ?_⟩
    by_contra hne
    have hlt : |p.2| < h p.1 := lt_of_le_of_ne h3 hne
    have hpos : 0 < h p.1 := lt_of_le_of_lt (abs_nonneg _) hlt
    have hs1 : ℓ < p.1 := by
      rcases eq_or_lt_of_le h1 with e | e
      · rw [← e, H.left] at hpos; exact absurd hpos (lt_irrefl _)
      · exact e
    have hs2 : p.1 < r := by
      rcases eq_or_lt_of_le h2 with e | e
      · rw [e, H.right] at hpos; exact absurd hpos (lt_irrefl _)
      · exact e
    exact hni ⟨hs1, hs2, hlt⟩
  · intro hp
    exact ⟨fiberEdge_subset hp, fun hi => Set.disjoint_left.1 disjoint_fiberInner_fiberEdge hi hp⟩

/-- No edge point is interior: arbitrarily close to it lies a point outside the region. -/
theorem fiberEdge_not_mem_interior (H : FiberProfile ℓ r h) {p : ℝ × ℝ} (hp : p ∈ fiberEdge ℓ r h) :
    p ∉ interior (fiberRegion ℓ r h) := by
  obtain ⟨s, t⟩ := p
  intro hint
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
  obtain ⟨h1, h2, h3⟩ := hp
  simp only at h1 h2 h3
  have hq : ∀ q : ℝ × ℝ, dist q (s, t) < ε → q ∈ fiberRegion ℓ r h := fun q hq => hball (mem_ball.2 hq)
  have hv : ∀ c : ℝ, |c| < ε → (s, t + c) ∈ fiberRegion ℓ r h := fun c hc => hq _ (by
    rw [Prod.dist_eq]; simp only [dist_self, Real.dist_eq, add_sub_cancel_left]; exact max_lt hε hc)
  have hw : ∀ c : ℝ, |c| < ε → (s + c, t) ∈ fiberRegion ℓ r h := fun c hc => hq _ (by
    rw [Prod.dist_eq]; simp only [dist_self, Real.dist_eq, add_sub_cancel_left]; exact max_lt hc hε)
  have hc1 : |ε / 2| < ε := by rw [abs_of_pos (by linarith)]; linarith
  have hc2 : |-(ε / 2)| < ε := by rw [abs_neg, abs_of_pos (by linarith)]; linarith
  rcases lt_trichotomy t 0 with hneg | hzero | hpos
  · have h4 := (hv _ hc2).2.2
    simp only at h4
    rw [← h3, abs_of_neg (by linarith), abs_of_neg hneg] at h4
    linarith
  · have hh0 : h s = 0 := by rw [← h3, hzero, abs_zero]
    rcases eq_or_lt_of_le h1 with e | e
    · have h5 := (hw _ hc2).1
      simp only at h5
      linarith
    · rcases eq_or_lt_of_le h2 with e' | e'
      · have h5 := (hw _ hc1).2.1
        simp only at h5
        linarith
      · have := H.pos s e e'
        linarith
  · have h4 := (hv _ hc1).2.2
    simp only at h4
    rw [← h3, abs_of_pos (by linarith), abs_of_pos hpos] at h4
    linarith

/-- **The interior of the region is its inside.** -/
theorem interior_fiberRegion (H : FiberProfile ℓ r h) : interior (fiberRegion ℓ r h) = fiberInner ℓ r h := by
  apply Subset.antisymm
  · intro p hp
    by_contra hni
    have hpe : p ∈ fiberEdge ℓ r h := by
      rw [← fiberRegion_diff_inner H]; exact ⟨interior_subset hp, hni⟩
    exact fiberEdge_not_mem_interior H hpe hp
  · exact interior_maximal (fiberInner_subset H) (isOpen_fiberInner H)

/-- **The frontier of the region is its edge.** -/
theorem frontier_fiberRegion (H : FiberProfile ℓ r h) : frontier (fiberRegion ℓ r h) = fiberEdge ℓ r h := by
  rw [frontier, (isCompact_fiberRegion H).isClosed.closure_eq, interior_fiberRegion H, fiberRegion_diff_inner H]

/-- Two regions under profiles are homeomorphic. -/
theorem nonempty_fiberRegion_homeomorph {ℓ' r' : ℝ} {h' : ℝ → ℝ} (H : FiberProfile ℓ r h)
    (H' : FiberProfile ℓ' r' h') : Nonempty (fiberRegion ℓ r h ≃ₜ fiberRegion ℓ' r' h') := by
  obtain ⟨e, -⟩ := exists_fiberHomeo H
  obtain ⟨e', -⟩ := exists_fiberHomeo H'
  exact ⟨e.symm.trans e'⟩

end Fiber

end Poincare4D.BingShrinking.Whitehead
