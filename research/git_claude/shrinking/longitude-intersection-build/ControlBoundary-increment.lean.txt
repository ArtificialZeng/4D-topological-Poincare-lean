import WhiteheadLongitudeIntersection

/-!
# The exact original capsule boundary and its global clockwise winding

Packet `claude-boundary-parametrization` (integration `ff18a400`), with the frozen specification
`codex/research/git_codex/longitude_next_contract/NEXT_PACKET.md`. All objects are the ORIGINAL ones of
`WhiteheadTube` / `WhiteheadSpanningDisk`.

* **CP1** (`coreBoundaryParam`, `spanMap_coreBoundaryParam`, `coreBoundaryParam_arcI/hookA/arcIII/hookB`). An actual
  homeomorphism `Real.Angle ≃ₜ spanEdge` carries every source angle to the unique edge point over the original core.
  Its inverse is the chart angle `p ↦ (tubeChart.symm (spanMap p)).1`, a continuous bijection from the compact literal
  edge; this uses `injOn_spanEdge` and both directions of the boundary image law. The four piece formulas follow by
  injectivity from the original core formulas.
* **CP2** (`exists_clockwise_boundary_lift`). For the literal `radial (x, y) = (x - π) + y·i`, the function
  `β s = -s + cA + arg (radial (edge s) · e^{i(s - cA)})` is a continuous real lift of `arg (radial (edge s))` with
  `β (s + 2π) = β s - 2π`.

  Continuity holds because the rotated coordinate never meets the slit. That is proved from the actual pieces: on arc I
  `Im = 1`, on hook A `Re > 0`, on arc III `Im = -1`, and on hook B `Re < 0`, with the sign of `Im` splitting it. The
  centre `(π, 0)` lies inside the capsule, so `radial ≠ 0` on the edge (seed copied below with attribution). The
  decrement is NOT an input: it is periodicity of the actual boundary loop together with the slit-plane bound.

Not claimed: singular-chain degree, the classical linking/intersection theorem, any framing integer, nonexistence of the
frozen CP2, or a corrected coface identification.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead.BoundaryParam

open Set Metric Real Topology

/-! ### Seed (copied with attribution from root's `longitude_next_contract/BoundaryRadialSeed.lean`) -/

def center : ℝ × ℝ := (Real.pi, 0)

theorem center_mem_spanInner : center ∈ spanInner := by
  apply mem_spanInner.2
  rw [show center.2 = 0 from rfl, show center.1 = Real.pi from rfl, spanCap_zero]
  constructor
  · norm_num
  · constructor <;> simp only [spanA, spanB, spanD] <;> linarith [Real.pi_pos]

theorem center_not_mem_spanEdge : center ∉ spanEdge :=
  fun h => (mem_spanEdge.1 h).2 center_mem_spanInner

/-- The literal radial coordinate around the capsule centre `(π, 0)`. -/
def radial (p : ℝ × ℝ) : ℂ := ((p.1 - Real.pi : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I

theorem radial_ne_zero {p : ℝ × ℝ} (hp : p ∈ spanEdge) : radial p ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [radial] at hre him
  have he : p = center := by
    apply Prod.ext
    · change p.1 = Real.pi
      linarith
    · exact him
  exact center_not_mem_spanEdge (he ▸ hp)

theorem continuous_radial : Continuous radial := by
  unfold radial
  exact (Complex.continuous_ofReal.comp (continuous_fst.sub continuous_const)).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)

theorem radial_re (p : ℝ × ℝ) : (radial p).re = p.1 - Real.pi := by simp [radial]
theorem radial_im (p : ℝ × ℝ) : (radial p).im = p.2 := by simp [radial]

/-! ### The literal edge is compact -/

theorem continuous_spanCap : Continuous spanCap := by
  unfold spanCap
  exact continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))

theorem isClosed_spanDomain : IsClosed spanDomain := by
  have h1 : IsClosed {p : ℝ × ℝ | |p.2| ≤ 1} :=
    isClosed_le (continuous_abs.comp continuous_snd) continuous_const
  have h2 : IsClosed {p : ℝ × ℝ | spanA - spanCap p.2 ≤ p.1} :=
    isClosed_le (continuous_const.sub (continuous_spanCap.comp continuous_snd)) continuous_fst
  have h3 : IsClosed {p : ℝ × ℝ | p.1 ≤ spanB + spanCap p.2} :=
    isClosed_le continuous_fst (continuous_const.add (continuous_spanCap.comp continuous_snd))
  exact h1.inter (h2.inter h3)

theorem isOpen_spanInner : IsOpen spanInner := by
  have h1 : IsOpen {p : ℝ × ℝ | |p.2| < 1} := isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
  have h2 : IsOpen {p : ℝ × ℝ | spanA - spanCap p.2 < p.1} :=
    isOpen_lt (continuous_const.sub (continuous_spanCap.comp continuous_snd)) continuous_fst
  have h3 : IsOpen {p : ℝ × ℝ | p.1 < spanB + spanCap p.2} :=
    isOpen_lt continuous_fst (continuous_const.add (continuous_spanCap.comp continuous_snd))
  exact h1.inter (h2.inter h3)

theorem isCompact_spanEdge : IsCompact spanEdge := by
  have hK : IsCompact (Icc (-(1 / 8) : ℝ) (2 * π + 1 / 8) ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  refine hK.of_isClosed_subset (isClosed_spanDomain.sdiff isOpen_spanInner) ?_
  intro p hp
  have hd := (mem_spanEdge.1 hp).1
  obtain ⟨h1, h2⟩ := spanDomain_bounds hd
  have h3 := abs_le.1 (mem_spanDomain.1 hd).1
  exact ⟨⟨h1, h2⟩, ⟨h3.1, h3.2⟩⟩

instance : CompactSpace spanEdge := isCompact_iff_compactSpace.mp isCompact_spanEdge

/-! ### CP1: the actual boundary parametrization -/

theorem tubeChart_symm_core (u : Real.Angle) : tubeChart.symm (tubeChart (u, 0)) = (u, 0) :=
  tubeChart.left_inv (mem_tubeChart_source (by norm_num [wtR]))

theorem spanMap_mem_target {p : ℝ × ℝ} (hp : p ∈ spanEdge) : spanMap p ∈ tubeChart.target := by
  obtain ⟨u, hu⟩ := exists_tubeChart_zero_eq hp
  rw [← hu]
  exact tubeChart.map_source (mem_tubeChart_source (by norm_num [wtR]))

/-- The source angle of an edge point, read through the original chart inverse. -/
def edgeAngle (p : spanEdge) : Real.Angle := (tubeChart.symm (spanMap p.1)).1

theorem edgeAngle_spec (p : spanEdge) : tubeChart (edgeAngle p, 0) = spanMap p.1 := by
  obtain ⟨u, hu⟩ := exists_tubeChart_zero_eq p.2
  have h : tubeChart.symm (spanMap p.1) = (u, 0) := by
    rw [← hu]
    exact tubeChart_symm_core u
  unfold edgeAngle
  rw [h]
  exact hu

theorem continuous_edgeAngle : Continuous edgeAngle := by
  have h : Continuous (fun p : spanEdge => tubeChart.symm (spanMap p.1)) :=
    tubeChart.continuousOn_symm.comp_continuous (continuous_spanMap.comp continuous_subtype_val)
      (fun p => spanMap_mem_target p.2)
  exact continuous_fst.comp h

theorem edgeAngle_injective : Function.Injective edgeAngle := by
  intro p q h
  have he : spanMap p.1 = spanMap q.1 := by
    rw [← edgeAngle_spec p, ← edgeAngle_spec q, h]
  exact Subtype.ext (injOn_spanEdge p.2 q.2 he)

theorem edgeAngle_surjective : Function.Surjective edgeAngle := by
  intro u
  obtain ⟨p, hp, hpu⟩ := tubeChart_zero_mem_image u
  refine ⟨⟨p, hp⟩, ?_⟩
  show (tubeChart.symm (spanMap p)).1 = u
  rw [hpu, tubeChart_symm_core]

/-- The compact edge is homeomorphic to the circle, by the chart angle. -/
def edgeHomeomorph : spanEdge ≃ₜ Real.Angle :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective edgeAngle ⟨edgeAngle_injective, edgeAngle_surjective⟩) continuous_edgeAngle

/-- **CP1.** The actual parametrization of the literal capsule boundary by the original core angle. -/
def coreBoundaryParam : Real.Angle ≃ₜ {p : ℝ × ℝ // p ∈ spanEdge} := edgeHomeomorph.symm

theorem edgeAngle_coreBoundaryParam (u : Real.Angle) : edgeAngle (coreBoundaryParam u) = u :=
  edgeHomeomorph.apply_symm_apply u

/-- **CP1.** The parametrized boundary lies over the original core. -/
theorem spanMap_coreBoundaryParam (u : Real.Angle) :
    spanMap (coreBoundaryParam u).val = tubeChart (u, 0) := by
  have h := edgeAngle_spec (coreBoundaryParam u)
  rw [edgeAngle_coreBoundaryParam] at h
  exact h.symm

theorem coreBoundaryParam_eq_of {u : Real.Angle} {p : ℝ × ℝ} (hp : p ∈ spanEdge)
    (h : tubeChart (u, 0) = spanMap p) : (coreBoundaryParam u).val = p :=
  injOn_spanEdge (coreBoundaryParam u).2 hp ((spanMap_coreBoundaryParam u).trans h)

theorem spanCap_sin {φ : ℝ} (h1 : -(π / 2) ≤ φ) (h2 : φ ≤ π / 2) : spanCap (Real.sin φ) = spanD * Real.cos φ := by
  rw [spanCap, ← Real.cos_eq_sqrt_one_sub_sin_sq h1 h2]

theorem arcI_mem_spanEdge {s : ℝ} (h1 : sW4 < s) (h2 : s < sW1) : (ΘI s, (1 : ℝ)) ∈ spanEdge := by
  obtain ⟨hθ1, hθ2⟩ := ΘI_bounds h1 h2
  have hc1 : spanCap 1 = 0 := spanCap_of_abs_eq_one (by norm_num)
  refine mem_spanEdge.2 ⟨mem_spanDomain.2 ⟨by norm_num, ?_, ?_⟩, fun h => ?_⟩
  · change spanA - spanCap 1 ≤ ΘI s
    rw [hc1]
    unfold spanA
    linarith
  · change ΘI s ≤ spanB + spanCap 1
    rw [hc1]
    unfold spanB
    linarith
  · have := (mem_spanInner.1 h).1
    change |(1 : ℝ)| < 1 at this
    norm_num at this

theorem arcIII_mem_spanEdge {s : ℝ} (h1 : sW2 < s) (h2 : s < sW3) : (ΘIII s, (-1 : ℝ)) ∈ spanEdge := by
  obtain ⟨hθ1, hθ2⟩ := ΘIII_bounds h1 h2
  have hc1 : spanCap (-1) = 0 := spanCap_of_abs_eq_one (by norm_num)
  refine mem_spanEdge.2 ⟨mem_spanDomain.2 ⟨by norm_num, ?_, ?_⟩, fun h => ?_⟩
  · change spanA - spanCap (-1) ≤ ΘIII s
    rw [hc1]
    unfold spanA
    linarith
  · change ΘIII s ≤ spanB + spanCap (-1)
    rw [hc1]
    unfold spanB
    linarith
  · have := (mem_spanInner.1 h).1
    change |(-1 : ℝ)| < 1 at this
    norm_num at this

theorem coreQA_mem_spanEdge {s : ℝ} (h1 : sW1 ≤ s) (h2 : s ≤ sW2) : coreQA s ∈ spanEdge := by
  obtain ⟨hφ1, hφ2⟩ := φA_mem h1 h2
  have hcos : 0 ≤ Real.cos (φA s) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hφ1 hφ2
  have hcap := spanCap_sin hφ1 hφ2
  have hD := spanD_pos
  refine mem_spanEdge.2 ⟨mem_spanDomain.2 ⟨abs_le.2 ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩, ?_, ?_⟩,
    fun h => ?_⟩
  · change spanA - spanCap (Real.sin (φA s)) ≤ spanB + spanD * Real.cos (φA s)
    rw [hcap]
    have hp := pi_gt'
    unfold spanA spanB
    nlinarith
  · change spanB + spanD * Real.cos (φA s) ≤ spanB + spanCap (Real.sin (φA s))
    rw [hcap]
  · have := (mem_spanInner.1 h).2.2
    change spanB + spanD * Real.cos (φA s) < spanB + spanCap (Real.sin (φA s)) at this
    rw [hcap] at this
    exact lt_irrefl _ this

theorem coreQB_mem_spanEdge {s : ℝ} (h1 : sW3 ≤ s) (h2 : s ≤ sW4 + 2 * π) : coreQB s ∈ spanEdge := by
  obtain ⟨hφ1, hφ2⟩ := φB_mem h1 h2
  have hcos : 0 ≤ Real.cos (φB s) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hφ1 hφ2
  have hcap := spanCap_sin hφ1 hφ2
  have hD := spanD_pos
  refine mem_spanEdge.2 ⟨mem_spanDomain.2 ⟨abs_le.2 ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩, ?_, ?_⟩,
    fun h => ?_⟩
  · change spanA - spanCap (Real.sin (φB s)) ≤ spanA - spanD * Real.cos (φB s)
    rw [hcap]
  · change spanA - spanD * Real.cos (φB s) ≤ spanB + spanCap (Real.sin (φB s))
    rw [hcap]
    have hp := pi_gt'
    unfold spanA spanB
    nlinarith
  · have := (mem_spanInner.1 h).2.1
    change spanA - spanCap (Real.sin (φB s)) < spanA - spanD * Real.cos (φB s) at this
    rw [hcap] at this
    exact lt_irrefl _ this

/-- **CP1, arc I.** -/
theorem coreBoundaryParam_arcI {s : ℝ} (h₁ : sW4 < s) (h₂ : s < sW1) :
    (coreBoundaryParam (s : Real.Angle)).val = (ΘI s, 1) :=
  coreBoundaryParam_eq_of (arcI_mem_spanEdge h₁ h₂) (tubeChart_zero_arcI h₁ h₂)

/-- **CP1, hook A.** -/
theorem coreBoundaryParam_hookA {s : ℝ} (h₁ : sW1 ≤ s) (h₂ : s ≤ sW2) :
    (coreBoundaryParam (s : Real.Angle)).val = coreQA s :=
  coreBoundaryParam_eq_of (coreQA_mem_spanEdge h₁ h₂) (tubeChart_zero_hookA' h₁ h₂)

/-- **CP1, arc III.** -/
theorem coreBoundaryParam_arcIII {s : ℝ} (h₁ : sW2 < s) (h₂ : s < sW3) :
    (coreBoundaryParam (s : Real.Angle)).val = (ΘIII s, -1) :=
  coreBoundaryParam_eq_of (arcIII_mem_spanEdge h₁ h₂) (tubeChart_zero_arcIII h₁ h₂)

/-- **CP1, hook B.** -/
theorem coreBoundaryParam_hookB {s : ℝ} (h₁ : sW3 ≤ s) (h₂ : s ≤ sW4 + 2 * Real.pi) :
    (coreBoundaryParam (s : Real.Angle)).val = coreQB s :=
  coreBoundaryParam_eq_of (coreQB_mem_spanEdge h₁ h₂) (tubeChart_zero_hookB' h₁ h₂)

/-- Nonvacuity: the core point at `cA` is the explicit apex `(spanB + spanD, 0)`. -/
theorem coreBoundaryParam_cA : (coreBoundaryParam (cA : Real.Angle)).val = (spanB + spanD, 0) := by
  rw [coreBoundaryParam_hookA cA_mem.1 cA_mem.2]
  simp [coreQA, φA_cA]

/-! ### CP2: a global clockwise lift -/

/-- The actual closed boundary loop in the global source parameter. -/
def edgeLoop (s : ℝ) : ℝ × ℝ := (coreBoundaryParam (s : Real.Angle)).val

theorem edgeLoop_mem (s : ℝ) : edgeLoop s ∈ spanEdge := (coreBoundaryParam (s : Real.Angle)).2

theorem continuous_edgeLoop : Continuous edgeLoop :=
  continuous_subtype_val.comp (coreBoundaryParam.continuous.comp Real.Angle.continuous_coe)

theorem edgeLoop_add_two_pi (s : ℝ) : edgeLoop (s + 2 * π) = edgeLoop s := by
  unfold edgeLoop
  rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]

/-- The radial coordinate rotated by `e^{i(s - cA)}`. -/
def twistedRadial (s : ℝ) : ℂ := radial (edgeLoop s) * Complex.exp (((s - cA : ℝ) : ℂ) * Complex.I)

theorem continuous_twistedRadial : Continuous twistedRadial :=
  (continuous_radial.comp continuous_edgeLoop).mul (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).mul continuous_const))

theorem twistedRadial_ne_zero (s : ℝ) : twistedRadial s ≠ 0 :=
  mul_ne_zero (radial_ne_zero (edgeLoop_mem s)) (Complex.exp_ne_zero _)

theorem twistedRadial_angle (s : ℝ) :
    (Complex.arg (twistedRadial s) : Real.Angle) =
      (Complex.arg (radial (edgeLoop s)) : Real.Angle) + ((s - cA : ℝ) : Real.Angle) := by
  unfold twistedRadial
  rw [Complex.arg_mul_coe_angle (radial_ne_zero (edgeLoop_mem s)) (Complex.exp_ne_zero _),
    Complex.arg_exp_mul_I, Real.Angle.coe_toIocMod]

/-- An angle with a representative strictly inside `(-π, π)` modulo `2π` is not `π`. -/
theorem coe_ne_pi_of_mem {x : ℝ} (k : ℤ) (h1 : -π < x - 2 * π * k) (h2 : x - 2 * π * k < π) :
    (x : Real.Angle) ≠ (π : Real.Angle) := by
  intro h
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  have hp := Real.pi_pos
  have hlt : ((m - k : ℤ) : ℝ) < 0 := by push_cast; nlinarith
  have hgt : (-1 : ℝ) < ((m - k : ℤ) : ℝ) := by push_cast; nlinarith
  have hlt' : m - k < 0 := by exact_mod_cast hlt
  have hgt' : -1 < m - k := by exact_mod_cast hgt
  omega

theorem cA_sub_bounds : sW4 - cA = -(3 * π / 4) - 15 / 512 ∧ sW1 - cA = -(π / 4) + 15 / 512 ∧
    sW2 - cA = π / 4 - 15 / 512 ∧ sW3 - cA = 3 * π / 4 + 15 / 512 ∧
    sW4 + 2 * π - cA = 5 * π / 4 - 15 / 512 := by
  rw [cA_eq]
  unfold sW4 sW1 sW2 sW3
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- The rotated angle avoids `π`, piece by piece on the ACTUAL boundary. -/
theorem twisted_angle_ne_pi (s : ℝ) :
    (Complex.arg (radial (edgeLoop s)) : Real.Angle) + ((s - cA : ℝ) : Real.Angle) ≠ (π : Real.Angle) := by
  set σ := sOf (s : Real.Angle) with hσdef
  have hσ : ((σ : ℝ) : Real.Angle) = (s : Real.Angle) := coe_sOf _
  obtain ⟨hs1, hs2⟩ := sOf_mem (s : Real.Angle)
  rw [← hσdef] at hs1 hs2
  have hE : edgeLoop s = edgeLoop σ := by unfold edgeLoop; rw [hσ]
  have hsc : ((s - cA : ℝ) : Real.Angle) = ((σ - cA : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_sub, Real.Angle.coe_sub, hσ]
  rw [hE, hsc, ← Real.Angle.coe_add]
  obtain ⟨b1, b2, b3, b4, b5⟩ := cA_sub_bounds
  have hp := pi_gt'
  have hA0 := Complex.neg_pi_lt_arg (radial (edgeLoop σ))
  have hA1 := Complex.arg_le_pi (radial (edgeLoop σ))
  rcases lt_or_ge σ sW1 with h1 | h1
  · -- arc I: `Im = 1`
    have hE1 : edgeLoop σ = (ΘI σ, 1) := coreBoundaryParam_arcI hs1 h1
    have him : 0 ≤ (radial (edgeLoop σ)).im := by rw [radial_im, hE1]; norm_num
    have hA := Complex.arg_nonneg_iff.2 him
    exact coe_ne_pi_of_mem 0 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_or_gt σ sW2 with h2 | h2
  · -- hook A: `Re > 0`
    have hE1 : edgeLoop σ = coreQA σ := coreBoundaryParam_hookA h1 h2
    obtain ⟨hφ1, hφ2⟩ := φA_mem h1 h2
    have hcos : 0 ≤ Real.cos (φA σ) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hφ1 hφ2
    have hre : 0 < (radial (edgeLoop σ)).re := by
      rw [radial_re, hE1]
      change 0 < spanB + spanD * Real.cos (φA σ) - π
      have := spanD_pos
      unfold spanB
      nlinarith
    have hA := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
    exact coe_ne_pi_of_mem 0 (by push_cast; linarith) (by push_cast; linarith)
  rcases lt_or_ge σ sW3 with h3 | h3
  · -- arc III: `Im = -1`
    have hE1 : edgeLoop σ = (ΘIII σ, -1) := coreBoundaryParam_arcIII h2 h3
    have him : (radial (edgeLoop σ)).im < 0 := by rw [radial_im, hE1]; norm_num
    have hA := Complex.arg_neg_iff.2 him
    exact coe_ne_pi_of_mem 0 (by push_cast; linarith) (by push_cast; linarith)
  · -- hook B: `Re < 0`, split by the sign of `Im`
    have hE1 : edgeLoop σ = coreQB σ := coreBoundaryParam_hookB h3 hs2
    obtain ⟨hφ1, hφ2⟩ := φB_mem h3 hs2
    have hcos : 0 ≤ Real.cos (φB σ) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hφ1 hφ2
    have hre : (radial (edgeLoop σ)).re < 0 := by
      rw [radial_re, hE1]
      change spanA - spanD * Real.cos (φB σ) - π < 0
      have := spanD_pos
      unfold spanA
      nlinarith
    have habs : π / 2 < |Complex.arg (radial (edgeLoop σ))| := by
      by_contra hc
      push Not at hc
      exact absurd (Complex.abs_arg_le_pi_div_two_iff.1 hc) (not_le.2 hre)
    rcases lt_or_ge (radial (edgeLoop σ)).im 0 with him | him
    · have hA := Complex.arg_neg_iff.2 him
      rw [abs_of_neg hA] at habs
      exact coe_ne_pi_of_mem 0 (by push_cast; linarith) (by push_cast; linarith)
    · have hA := Complex.arg_nonneg_iff.2 him
      rw [abs_of_nonneg hA] at habs
      exact coe_ne_pi_of_mem 1 (by push_cast; linarith) (by push_cast; linarith)

theorem twistedRadial_mem_slitPlane (s : ℝ) : twistedRadial s ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h => ?_, twistedRadial_ne_zero s⟩
  have := twistedRadial_angle s
  rw [h] at this
  exact twisted_angle_ne_pi s this.symm

/-- The global lift of the actual boundary angle. -/
def boundaryLift (s : ℝ) : ℝ := -s + cA + Complex.arg (twistedRadial s)

theorem continuous_boundaryLift : Continuous boundaryLift := by
  have harg : Continuous (fun s => Complex.arg (twistedRadial s)) :=
    continuous_iff_continuousAt.2 fun s =>
      (Complex.continuousAt_arg (twistedRadial_mem_slitPlane s)).comp continuous_twistedRadial.continuousAt
  exact (continuous_neg.add continuous_const).add harg

theorem boundaryLift_coe (s : ℝ) :
    (boundaryLift s : Real.Angle) = (Complex.arg (radial (edgeLoop s)) : Real.Angle) := by
  unfold boundaryLift
  rw [Real.Angle.coe_add, Real.Angle.coe_add, twistedRadial_angle, Real.Angle.coe_sub, Real.Angle.coe_neg]
  abel

theorem boundaryLift_add_two_pi (s : ℝ) : boundaryLift (s + 2 * π) = boundaryLift s + 2 * π := by
  have ht : twistedRadial (s + 2 * π) = twistedRadial s := by
    unfold twistedRadial
    rw [edgeLoop_add_two_pi,
      show (((s + 2 * π - cA : ℝ)) : ℂ) * Complex.I = ((s - cA : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by
        push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  unfold boundaryLift
  rw [ht]
  ring

/-- **CP2.** A continuous real lift of the actual boundary angle with one-period increment `-2π`. -/
theorem exists_clockwise_boundary_lift :
    ∃ β : ℝ → ℝ, Continuous β ∧
      (∀ s : ℝ, (β s : Real.Angle) =
          (Complex.arg (radial (coreBoundaryParam (s : Real.Angle)).val) : Real.Angle)) ∧
      (∀ s : ℝ, β (s + 2 * Real.pi) = β s + 2 * Real.pi) :=
  ⟨boundaryLift, continuous_boundaryLift, boundaryLift_coe, boundaryLift_add_two_pi⟩

end Poincare4D.BingShrinking.Whitehead.BoundaryParam

#print axioms Poincare4D.BingShrinking.Whitehead.BoundaryParam.coreBoundaryParam
#print axioms Poincare4D.BingShrinking.Whitehead.BoundaryParam.spanMap_coreBoundaryParam
#print axioms Poincare4D.BingShrinking.Whitehead.BoundaryParam.coreBoundaryParam_arcI
#print axioms Poincare4D.BingShrinking.Whitehead.BoundaryParam.coreBoundaryParam_hookA
#print axioms Poincare4D.BingShrinking.Whitehead.BoundaryParam.coreBoundaryParam_arcIII
#print axioms Poincare4D.BingShrinking.Whitehead.BoundaryParam.coreBoundaryParam_hookB
#print axioms Poincare4D.BingShrinking.Whitehead.BoundaryParam.exists_clockwise_boundary_lift
