import Poincare4DModern.Core.OAI_SwarmL4DualElim_BodyClearCaps4D

/-!
# Frontier #5 Dual Elimination — Module 4: Exponential-Shell Thimble-Torus, Exact Commutator Contraction & Framing Obstruction (`OAI_SwarmL4DualElim_ThimbleContract4D`)

Formalizes the exact homotopy algebra and framing obstruction of the 4D Thimble-Torus Crossing
Resolution model from Module 2 (`OAI_SwarmL4DualElim_ThimbleTorusModel4D`):

1. **Section 1 — Arbitrary-Twist Exponential-Shell Thimble-Torus Carrier**:
   - `l4ThimbleTwistedW`, `l4ThimbleTwistedArc`, `l4ThimbleTwistedAnn2`, `l4ThimbleTwistedCarrier`.
   - `l4ThimbleTwistedCarrier_subset_puncturedTorus_box`, `l4ThimbleTwistedCarrier_disjoint_models`,
     `l4ThimbleTwistedCarrier_pairwise_disjoint` (exponential-shell norm gap
     `u² + v² ≤ 80 s(a)² < 256 s(a)² ≤ u² + v²`, valid for ANY `twist : unitCircle → unitCircle`!),
     and `l4ThimbleTwistedCarrier_matches_firstCap_outlet`.
2. **Section 2 — Path/Free-Loop Homotopy Calculus, Quotient-Map Disk Lifting & Casson Algebra**:
   - `PathIn S p`, `PathHomIn S p q`, `LoopHomIn S γ₀ γ₁`, `pathConcat`, `pathRev`,
     rectangle/cylinder basepoint slides (`PathHomIn.rect_slide`, `PathHomIn.conj_slide`),
     reparameterization, associativity, cancellation, and cyclic shift (`LoopHomIn.cycle`).
   - `l4DualElim_commutator_nullHom_of_commute`, `l4DualElim_commute_of_left_null`,
     `l4DualElim_commute_of_right_null`, and `l4DualElim_group_commute_of_word_commute`
     (Casson commutator algebra for products of commuting meridian conjugates).
   - `l4DualElim_closedD2_of_loopNullHom`: compact→T2 quotient-map disk lifting (zero branch cuts!).
3. **Section 3 — Exact Commutator Factorization & Continuous Meridian Contraction**:
   - `l4Thimble_meridian_eq_commutator`: **unconditionally** proves that inside the embedded
     punctured torus `l4ThimbleTorus ε_u N a`, the `.second` meridian circle `μ_a` is free-loop
     homotopic to the exact commutator `(m_pos * a_σ) * (m_pos⁻¹ * a_σ⁻¹)` of the Stage-3
     meridian `m_pos` and the parallel `.first` curve `a_σ`, and `a_σ` is free-loop homotopic
     inside `l4ThimbleCarrier ε_u N a` to the reversed flat `.first`-cap seam!
   - `l4Thimble_contract_meridian_of_commuting_generators`: builds `f_mer : C(ClosedD2, M)` inside
     ANY `S ⊇ Ψ_torus '' l4ThimbleTorus ε_u N a` whenever `Ψ_torus ∘ m_pos` and `Ψ_torus ∘ a_σ`
     commute up to based homotopy in `S` (unifying zero-framed thimble contraction `a_σ = 1`,
     balanced-dual meridian propagation `m_pos = 1`, AND arbitrary-twist Casson finger-move
     contraction!).
   - `l4Thimble_contract_meridian_disk_of_nullTwist` & `l4Thimble_contract_meridian_disk_untwisted`:
     explicit continuous meridian-filling disk `f_mer : C(ClosedD2, M)` strictly inside
     `Ψ_torus '' l4ThimbleTwistedCarrier ∪ Δ_a` (resp. `l4ThimbleCarrier ∪ Δ_a`) for any
     nullhomotopic continuous `.first`-cap twist (`deg(twist) = 0`, i.e., `e(ν Δ₁) = 0`).
4. **Section 4 — Formal `e(ν Δ₁) = ±1` Framing-Twist Obstruction Diagnosis**:
   - `l4Thimble_twistedArc_degree_obstruction`: proves via globally continuous `Real.arcsin`
     `S¹`-projection and `DiffTop.no_retraction_stdDisk 1` that for `twist = id` (`deg = +1`) and
     `twist = (·)⁻¹` (`deg = -1`) — the exact relative normal Euler twist `e(ν Δ₁) = ±1` of a
     resolved 4D kink — NO continuous free-loop homotopy inside `l4ThimbleTwistedArc ε_u N a`
     connects `l4ThimbleFirstSeamLoop` to the twisted `.first`-cap boundary circle.
   - `l4Thimble_freeGroup_commutator_ne_one`: verifies `[a, m] ≠ 1` in `FreeGroup Bool`.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 1 — Arbitrary-Twist Exponential-Shell Thimble-Torus Carrier -/

section TwistedThimbleCarrier

lemma l4Thimble_circleParam_re (t : ℝ) : (circleParam t).val.re = Real.cos (2 * Real.pi * t) := by
  rw [circleParam_val, Complex.exp_ofReal_mul_I_re]

lemma l4Thimble_circleParam_im (t : ℝ) : (circleParam t).val.im = Real.sin (2 * Real.pi * t) := by
  rw [circleParam_val, Complex.exp_ofReal_mul_I_im]

lemma l4Thimble_mem_puncturedTorus_of_abs_phi_lt_quarter {θ φ : ℝ} (hφ : |φ| < 1 / 4) :
    (circleParam θ, circleParam φ) ∈ puncturedTorus := by
  intro hmem
  rcases hmem with ⟨z, hz, heq⟩
  have hz2 : ‖z‖ ≤ 2 := (mem_ball_zero_iff.mp hz).le.trans (by norm_num)
  have hbd := (punctureDisk_coordinate_bounds hz2).2
  have hcp : circleParam (punctureDisk.parametrize z).im = circleParam φ := congrArg Prod.snd heq
  have hclose : |(punctureDisk.parametrize z).im - φ| < 1 :=
    abs_lt.mpr ⟨by linarith [hbd.1, (abs_lt.mp hφ).2], by linarith [hbd.2, (abs_lt.mp hφ).1]⟩
  have hEq : (punctureDisk.parametrize z).im = φ := (circleParam_eq_of_close hclose).mp hcp
  linarith [hbd.1, (abs_lt.mp hφ).2]

/-- Twisted `.first`-cap boundary normal offset `w_θ = (twist θ).1 * toComplex 0 τ` (exact norm `τ`). -/
def l4ThimbleTwistedW (twist : unitCircle → unitCircle) (τ : ℝ) (θ : unitCircle) : ℂ :=
  (twist θ).1 * toComplex 0 τ

lemma l4ThimbleTwistedW_norm (twist : unitCircle → unitCircle) {τ : ℝ} (hτ : 0 ≤ τ) (θ : unitCircle) :
    ‖l4ThimbleTwistedW twist τ θ‖ = τ := by
  unfold l4ThimbleTwistedW
  rw [norm_mul, unitSphere.unit, one_mul]
  have hsq : ‖toComplex 0 τ‖ ^ 2 = τ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  nlinarith [norm_nonneg (toComplex 0 τ)]

lemma l4ThimbleTwistedW_re_sq_add_im_sq (twist : unitCircle → unitCircle) {τ : ℝ} (hτ : 0 ≤ τ)
    (θ : unitCircle) :
    (l4ThimbleTwistedW twist τ θ).re ^ 2 + (l4ThimbleTwistedW twist τ θ).im ^ 2 = τ ^ 2 := by
  have h1 := l4ThimbleTwistedW_norm twist hτ θ
  have h2 : ‖l4ThimbleTwistedW twist τ θ‖ ^ 2 =
      (l4ThimbleTwistedW twist τ θ).re ^ 2 + (l4ThimbleTwistedW twist τ θ).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [← h2, h1]

/-- Segment 2 of twisted `Ann2_a`: circular arc in `(φ, v)` of radius `τ_a` at constant `u = σ_a`
(never hitting `(φ = 0, v = 0)` because `φ² + v² = τ_a² > 0`). -/
def l4ThimbleTwistedArc (ε_u : ℝ) (N : ℕ) (a : Fin N) : Set (twoTorus × ℂ) :=
  {q : twoTorus × ℂ | ∃ (θ φ v : ℝ),
    q = ((circleParam θ, circleParam φ), toComplex (l4ThimbleSigma ε_u N a) v) ∧
    φ ^ 2 + v ^ 2 = (l4ThimbleTau ε_u N a) ^ 2}

/-- Full arbitrary-twist horizontal slab `l4ThimbleAnn2 ∪ l4ThimbleTwistedArc` at constant `u = σ_a`. -/
def l4ThimbleTwistedAnn2 (ε_u : ℝ) (N : ℕ) (a : Fin N) : Set (twoTorus × ℂ) :=
  l4ThimbleAnn2 ε_u N a ∪ l4ThimbleTwistedArc ε_u N a

/-- Complete arbitrary-twist thimble-torus carrier in `twoTorus × ℂ` for crossing `a : Fin N`. -/
def l4ThimbleTwistedCarrier (ε_u : ℝ) (N : ℕ) (a : Fin N) : Set (twoTorus × ℂ) :=
  l4ThimbleTorus ε_u N a ∪ l4ThimbleAnn1 ε_u N a ∪ l4ThimbleTwistedAnn2 ε_u N a

lemma l4ThimbleTwistedCarrier_norm_shell {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N)
    {q : twoTorus × ℂ} (hq : q ∈ l4ThimbleTwistedCarrier ε_u N a) :
    (l4ThimbleSigma ε_u N a) ^ 2 ≤ q.2.re ^ 2 + q.2.im ^ 2 ∧
    q.2.re ^ 2 + q.2.im ^ 2 ≤ 80 * (l4ThimbleScale ε_u N a) ^ 2 := by
  have hs := l4ThimbleScale_pos hε N a
  have hσ : l4ThimbleSigma ε_u N a = l4ThimbleScale ε_u N a := rfl
  have hρ : l4ThimbleRho ε_u N a = 2 * l4ThimbleScale ε_u N a := rfl
  have hδ : l4ThimbleDelta ε_u N a = 4 * l4ThimbleScale ε_u N a := rfl
  have hτ : l4ThimbleTau ε_u N a = 8 * l4ThimbleScale ε_u N a := rfl
  rcases hq with (((hA | hC) | hB) | hA1) | (hA2 | hArc)
  · rcases hA with ⟨_, u, v, rfl, huv, _, _⟩
    simp only [toComplex_re, toComplex_im]; rw [huv, hσ]; exact ⟨le_rfl, by nlinarith⟩
  · rcases hC with ⟨_, u, v, rfl, hθv, hu1, hu2, huv⟩
    simp only [toComplex_re, toComplex_im]
    refine ⟨huv, ?_⟩
    rw [hρ] at hθv; rw [hδ] at hu1 hu2
    nlinarith [sq_nonneg u, sq_nonneg v]
  · rcases hB with ⟨_, v, rfl, hθv⟩
    simp only [toComplex_re, toComplex_im]
    rw [hρ] at hθv; rw [hσ, hδ]
    exact ⟨by nlinarith [sq_nonneg v], by nlinarith [sq_nonneg v]⟩
  · rcases hA1 with ⟨_, _, u, v, rfl, _, _, hu1, hu2, hv1, hv2⟩
    simp only [toComplex_re, toComplex_im]
    rw [hσ] at hu1 ⊢; rw [hδ] at hu2; rw [hτ] at hv2
    exact ⟨by nlinarith [sq_nonneg v], by nlinarith⟩
  · rcases hA2 with ⟨_, _, rfl, _, _⟩
    simp only [toComplex_re, toComplex_im]
    rw [hσ, hτ]; exact ⟨by nlinarith, by nlinarith⟩
  · rcases hArc with ⟨_, φ, v, rfl, hφv⟩
    simp only [toComplex_re, toComplex_im]
    rw [hσ]; rw [hτ] at hφv
    exact ⟨by nlinarith [sq_nonneg v], by nlinarith [sq_nonneg φ]⟩

/-- **Box Containment (`l4ThimbleTwistedCarrier_subset_puncturedTorus_box`)**. -/
theorem l4ThimbleTwistedCarrier_subset_puncturedTorus_box
    {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N) :
    l4ThimbleTwistedCarrier ε_u N a ⊆ puncturedTorus ×ˢ Metric.ball (0 : ℂ) ε_u := by
  intro q hq
  rcases hq with hbase | (hA2 | hArc)
  · exact l4ThimbleCarrier_subset_puncturedTorus_box hε N a (Or.inl hbase)
  · exact l4ThimbleCarrier_subset_puncturedTorus_box hε N a (Or.inr hA2)
  · rcases hArc with ⟨θ, φ, v, rfl, hφv⟩
    have hs := l4ThimbleScale_pos hε N a
    have hτ_pos : 0 < l4ThimbleTau ε_u N a := by unfold l4ThimbleTau; linarith
    have hτ_lt : l4ThimbleTau ε_u N a < min ε_u (1 / 4) := l4ThimbleTau_lt_min hε N a
    have hφ_abs : |φ| < 1 / 4 := by
      have h1 : φ ^ 2 ≤ (l4ThimbleTau ε_u N a) ^ 2 := by nlinarith [sq_nonneg v]
      have h2 : |φ| ≤ l4ThimbleTau ε_u N a := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      exact h2.trans_lt (hτ_lt.trans_le (min_le_right _ _))
    refine ⟨l4Thimble_mem_puncturedTorus_of_abs_phi_lt_quarter hφ_abs, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖toComplex (l4ThimbleSigma ε_u N a) v‖ ^ 2 =
        (l4ThimbleSigma ε_u N a) ^ 2 + v ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    have hlt_sq : (l4ThimbleSigma ε_u N a) ^ 2 + v ^ 2 < ε_u ^ 2 := by
      have hs_le := l4ThimbleScale_le_div16 hε N a
      have hm_le : min ε_u (1 / 4 : ℝ) ≤ ε_u := min_le_left _ _
      have hσ : l4ThimbleSigma ε_u N a = l4ThimbleScale ε_u N a := rfl
      have hτ : l4ThimbleTau ε_u N a = 8 * l4ThimbleScale ε_u N a := rfl
      nlinarith [sq_nonneg φ]
    nlinarith [norm_nonneg (toComplex (l4ThimbleSigma ε_u N a) v)]

/-- **Disjointness from Stage-3 surface, `.second` disk collar, and `.first` cap collar**. -/
theorem l4ThimbleTwistedCarrier_disjoint_models
    {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N) :
    Disjoint (l4ThimbleTwistedCarrier ε_u N a) l4ModelStage3Surf ∧
    Disjoint (l4ThimbleTwistedCarrier ε_u N a) l4ModelSecondDisk ∧
    Disjoint (l4ThimbleTwistedCarrier ε_u N a) l4ModelFirstCap := by
  have hs := l4ThimbleScale_pos hε N a
  have hσ_pos : 0 < l4ThimbleSigma ε_u N a := hs
  have hτ_pos : 0 < l4ThimbleTau ε_u N a := by unfold l4ThimbleTau; linarith
  have hτ_lt : l4ThimbleTau ε_u N a < 1 / 4 :=
    (l4ThimbleTau_lt_min hε N a).trans_le (min_le_right _ _)
  refine ⟨disjoint_left.mpr ?_, disjoint_left.mpr ?_, disjoint_left.mpr ?_⟩
  · intro q hq hM
    rcases hq with hbase | (hA2 | hArc)
    · exact disjoint_left.mp (l4ThimbleCarrier_disjoint_stage3 hε N a) (Or.inl hbase) hM
    · exact disjoint_left.mp (l4ThimbleCarrier_disjoint_stage3 hε N a) (Or.inr hA2) hM
    · rcases hArc with ⟨_, _, _, rfl, _⟩
      have hre : l4ThimbleSigma ε_u N a = 0 := by simpa [toComplex_re] using congrArg Complex.re hM.2
      linarith
  · intro q hq hM
    rcases hq with hbase | (hA2 | hArc)
    · exact disjoint_left.mp (l4ThimbleCarrier_disjoint_secondDisk hε N a) (Or.inl hbase) hM
    · exact disjoint_left.mp (l4ThimbleCarrier_disjoint_secondDisk hε N a) (Or.inr hA2) hM
    · rcases hArc with ⟨_, _, _, rfl, _⟩
      have hle : l4ThimbleSigma ε_u N a ≤ 0 := by simpa [toComplex_re] using hM.2.1
      linarith
  · intro q hq hM
    rcases hq with hbase | (hA2 | hArc)
    · exact disjoint_left.mp (l4ThimbleCarrier_disjoint_firstCap hε N a) (Or.inl hbase) hM
    · exact disjoint_left.mp (l4ThimbleCarrier_disjoint_firstCap hε N a) (Or.inr hA2) hM
    · rcases hArc with ⟨_, φ, v, rfl, hφv⟩
      have hv0 : v = 0 := by simpa [toComplex_im] using hM.2.2
      have hφ_abs : |φ| < 1 := by
        have h1 : φ ^ 2 ≤ (l4ThimbleTau ε_u N a) ^ 2 := by nlinarith [sq_nonneg v]
        have h2 : |φ| ≤ l4ThimbleTau ε_u N a := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
        linarith
      have hφ0 : φ = 0 :=
        (circleParam_eq_of_close (by simpa using hφ_abs)).mp (hM.1.trans circleParam_zero.symm)
      rw [hφ0, hv0] at hφv; nlinarith

/-- **Exponential-Shell Pairwise Disjointness (`l4ThimbleTwistedCarrier_pairwise_disjoint`)**:
`80 s(a)² < 256 s(a)² ≤ s(b)²` whenever `a < b`, independent of any `.first`-cap twist! -/
theorem l4ThimbleTwistedCarrier_pairwise_disjoint
    {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) :
    Pairwise (fun a b : Fin N =>
      Disjoint (l4ThimbleTwistedCarrier ε_u N a) (l4ThimbleTwistedCarrier ε_u N b)) := by
  intro a b hab
  wlog hlt : a < b generalizing a b
  · exact (this hab.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)).symm
  rw [Set.disjoint_left]
  intro q hqa hqb
  have ha_ub := (l4ThimbleTwistedCarrier_norm_shell hε N a hqa).2
  have hb_lb := (l4ThimbleTwistedCarrier_norm_shell hε N b hqb).1
  have hstep := l4ThimbleScale_strict_step hε hlt
  have hs := l4ThimbleScale_pos hε N a
  change (l4ThimbleScale ε_u N b) ^ 2 ≤ q.2.re ^ 2 + q.2.im ^ 2 at hb_lb
  nlinarith

/-- **Exact Arbitrary-Twist `.first` Outlet Matching (`l4ThimbleTwistedCarrier_matches_firstCap_outlet`)**. -/
theorem l4ThimbleTwistedCarrier_matches_firstCap_outlet
    {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N)
    (twist : unitCircle → unitCircle) (θ : unitCircle) :
    let wθ := l4ThimbleTwistedW twist (l4ThimbleTau ε_u N a) θ
    TorusFactor.first.outletCoordinates
      (rotateNormal twist ((1 - l4ThimbleSigma ε_u N a) • θ.val, toComplex 0 (l4ThimbleTau ε_u N a))) =
      ((θ, circleParam wθ.re), toComplex (l4ThimbleSigma ε_u N a) wθ.im) ∧
    TorusFactor.first.outletCoordinates
      (rotateNormal twist ((1 - l4ThimbleSigma ε_u N a) • θ.val, toComplex 0 (l4ThimbleTau ε_u N a))) ∈
      l4ThimbleTwistedArc ε_u N a := by
  intro wθ
  have hs := l4ThimbleScale_pos hε N a
  have hσ_lt1 : l4ThimbleSigma ε_u N a < 1 := by
    have h1 := l4ThimbleScale_le_div16 hε N a
    have h2 : min ε_u (1 / 4 : ℝ) ≤ 1 / 4 := min_le_right _ _
    unfold l4ThimbleSigma; linarith
  have h1m_pos : 0 < 1 - l4ThimbleSigma ε_u N a := by linarith
  have hnorm : ‖(1 - l4ThimbleSigma ε_u N a) • θ.val‖ = 1 - l4ThimbleSigma ε_u N a := by
    rw [norm_smul, Real.norm_of_nonneg h1m_pos.le, unitSphere.unit, mul_one]
  have hrad : radialDirection ((1 - l4ThimbleSigma ε_u N a) • θ.val) = θ := by
    rw [radialDirection_smul h1m_pos, radialDirection_at]
  have hEq : TorusFactor.first.outletCoordinates
      (rotateNormal twist ((1 - l4ThimbleSigma ε_u N a) • θ.val, toComplex 0 (l4ThimbleTau ε_u N a))) =
      ((θ, circleParam wθ.re), toComplex (l4ThimbleSigma ε_u N a) wθ.im) := by
    simp only [rotateNormal, TorusFactor.outletCoordinates, TorusFactor.permute,
      TorusFactor.signedDistance, id_eq, hrad, hnorm, sub_sub_cancel, l4ThimbleTwistedW, wθ]
    rfl
  refine ⟨hEq, ?_⟩
  rw [hEq]
  obtain ⟨t, ht⟩ := circleParam_surj θ
  refine ⟨t, wθ.re, wθ.im, ?_, l4ThimbleTwistedW_re_sq_add_im_sq twist (by unfold l4ThimbleTau; linarith) θ⟩
  rw [ht]

end TwistedThimbleCarrier

/-! ## Section 2 — Path/Free-Loop Homotopy Calculus, Quotient-Map Disk Lifting & Casson Algebra -/

section HomotopyCalculus

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Continuous path `[0, 1] → X` landing in `S ⊆ X`. -/
def PathIn (S : Set X) (p : ℝ → X) : Prop :=
  ContinuousOn p (Set.Icc (0 : ℝ) 1) ∧ MapsTo p (Set.Icc (0 : ℝ) 1) S

/-- Concatenation of two paths on `[0, 1]` split at `1 / 2`. -/
def pathConcat (p q : ℝ → X) (s : ℝ) : X :=
  if s ≤ 1 / 2 then p (2 * s) else q (2 * s - 1)

/-- Reverse of a path on `[0, 1]`. -/
def pathRev (p : ℝ → X) (s : ℝ) : X := p (1 - s)

omit [TopologicalSpace X] in
@[simp] lemma pathConcat_zero (p q : ℝ → X) : pathConcat p q 0 = p 0 := by
  simp [pathConcat]

omit [TopologicalSpace X] in
@[simp] lemma pathConcat_one (p q : ℝ → X) : pathConcat p q 1 = q 1 := by
  simp only [pathConcat, show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte]; norm_num

omit [TopologicalSpace X] in
@[simp] lemma pathRev_zero (p : ℝ → X) : pathRev p 0 = p 1 := by simp [pathRev]

omit [TopologicalSpace X] in
@[simp] lemma pathRev_one (p : ℝ → X) : pathRev p 1 = p 0 := by simp [pathRev]

omit [TopologicalSpace X] in
@[simp] lemma pathRev_pathRev (p : ℝ → X) : pathRev (pathRev p) = p := by
  funext s; simp [pathRev]

omit [TopologicalSpace X] in
lemma pathRev_pathConcat {p q : ℝ → X} (hpq : p 1 = q 0) :
    pathRev (pathConcat p q) = pathConcat (pathRev q) (pathRev p) := by
  funext s; dsimp only [pathRev, pathConcat]
  by_cases hs : s < 1 / 2
  · simp only [show ¬ (1 - s ≤ 1 / 2) by linarith, show s ≤ 1 / 2 by linarith, ↓reduceIte]
    congr 1; ring
  · by_cases heq : s = 1 / 2
    · subst heq; norm_num [hpq]
    · have hgt : 1 / 2 < s := lt_of_le_of_ne (not_lt.mp hs) (Ne.symm heq)
      simp only [show 1 - s ≤ 1 / 2 by linarith, show ¬ (s ≤ 1 / 2) by linarith, ↓reduceIte]
      congr 1; ring

lemma continuousOn_Icc_split {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {f : ℝ → X}
    (h1 : ContinuousOn f (Set.Icc a b)) (h2 : ContinuousOn f (Set.Icc b c)) :
    ContinuousOn f (Set.Icc a c) := by
  rw [show Set.Icc a c = Set.Icc a b ∪ Set.Icc b c from (Set.Icc_union_Icc_eq_Icc hab hbc).symm]
  exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc

lemma continuousOn_prod_split_fst {a b c d e : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {f : ℝ × ℝ → X}
    (h1 : ContinuousOn f (Set.Icc a b ×ˢ Set.Icc d e))
    (h2 : ContinuousOn f (Set.Icc b c ×ˢ Set.Icc d e)) :
    ContinuousOn f (Set.Icc a c ×ˢ Set.Icc d e) := by
  rw [show Set.Icc a c ×ˢ Set.Icc d e =
      (Set.Icc a b ×ˢ Set.Icc d e) ∪ (Set.Icc b c ×ˢ Set.Icc d e) by
    rw [← Set.union_prod, Set.Icc_union_Icc_eq_Icc hab hbc]]
  exact h1.union_of_isClosed h2 (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)

lemma continuousOn_prod_split_snd {a b c d e : ℝ} (hcd : c ≤ d) (hde : d ≤ e) {f : ℝ × ℝ → X}
    (h1 : ContinuousOn f (Set.Icc a b ×ˢ Set.Icc c d))
    (h2 : ContinuousOn f (Set.Icc a b ×ˢ Set.Icc d e)) :
    ContinuousOn f (Set.Icc a b ×ˢ Set.Icc c e) := by
  rw [show Set.Icc a b ×ˢ Set.Icc c e =
      (Set.Icc a b ×ˢ Set.Icc c d) ∪ (Set.Icc a b ×ˢ Set.Icc d e) by
    rw [← Set.prod_union, Set.Icc_union_Icc_eq_Icc hcd hde]]
  exact h1.union_of_isClosed h2 (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)

lemma pathConcat_continuousOn {p q : ℝ → X}
    (hp : ContinuousOn p (Set.Icc 0 1)) (hq : ContinuousOn q (Set.Icc 0 1))
    (hmatch : p 1 = q 0) : ContinuousOn (pathConcat p q) (Set.Icc 0 1) := by
  refine continuousOn_Icc_split (b := 1 / 2) (by norm_num) (by norm_num) ?_ ?_
  · exact (hp.comp (f := fun s : ℝ => 2 * s) (by fun_prop)
      (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)).congr
      (fun s hs => by simp only [pathConcat, hs.2, ↓reduceIte, Function.comp_apply])
  · exact (hq.comp (f := fun s : ℝ => 2 * s - 1) (by fun_prop)
      (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)).congr (fun s hs => by
        dsimp only [pathConcat, Function.comp_apply]
        by_cases h : s ≤ 1 / 2
        · have heq : s = 1 / 2 := le_antisymm h hs.1; subst heq; norm_num [hmatch]
        · simp only [h, ↓reduceIte])

lemma PathIn.mono {S S' : Set X} {p : ℝ → X} (hp : PathIn S p) (hsub : S ⊆ S') : PathIn S' p :=
  ⟨hp.1, hp.2.mono_right hsub⟩

lemma PathIn.concat {S : Set X} {p q : ℝ → X} (hp : PathIn S p) (hq : PathIn S q)
    (hmatch : p 1 = q 0) : PathIn S (pathConcat p q) :=
  ⟨pathConcat_continuousOn hp.1 hq.1 hmatch, fun s hs => by
    dsimp only [pathConcat]; split_ifs with h
    · exact hp.2 ⟨by linarith [hs.1], by linarith⟩
    · exact hq.2 ⟨by linarith, by linarith [hs.2]⟩⟩

lemma PathIn.rev {S : Set X} {p : ℝ → X} (hp : PathIn S p) : PathIn S (pathRev p) :=
  ⟨hp.1.comp (continuous_const.sub continuous_id).continuousOn
      (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩),
   fun s hs => hp.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩

lemma PathIn.const {S : Set X} {x : X} (hx : x ∈ S) : PathIn S (fun _ => x) :=
  ⟨continuousOn_const, fun _ _ => hx⟩

/-- Path homotopy relative to endpoints inside `S ⊆ X`. -/
def PathHomIn (S : Set X) (p q : ℝ → X) : Prop :=
  ∃ H : ℝ × ℝ → X,
    ContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∧
    MapsTo H (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) S ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, H (s, 0) = p s) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, H (s, 1) = q s) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, H (0, t) = p 0) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, H (1, t) = p 1)

/-- Free-loop homotopy inside `S ⊆ X` (`H(0, t) = H(1, t)` for all `t ∈ [0, 1]`). -/
def LoopHomIn (S : Set X) (γ₀ γ₁ : ℝ → X) : Prop :=
  ∃ H : ℝ × ℝ → X,
    ContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∧
    MapsTo H (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) S ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, H (s, 0) = γ₀ s) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, H (s, 1) = γ₁ s) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, H (0, t) = H (1, t))

lemma PathHomIn.refl {S : Set X} {p : ℝ → X} (hp : PathIn S p) : PathHomIn S p p :=
  ⟨fun z => p z.1, hp.1.comp continuousOn_fst (fun _ hz => hz.1),
    fun _ hz => hp.2 hz.1, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

lemma PathHomIn.congr {S : Set X} {p q : ℝ → X} (hp : PathIn S p)
    (heq : ∀ s ∈ Set.Icc (0 : ℝ) 1, p s = q s) : PathHomIn S p q :=
  ⟨fun z => p z.1, hp.1.comp continuousOn_fst (fun _ hz => hz.1),
    fun _ hz => hp.2 hz.1, fun _ _ => rfl, fun s hs => heq s hs, fun _ _ => rfl, fun _ _ => rfl⟩

lemma PathHomIn.eq_zero {S : Set X} {p q : ℝ → X} (h : PathHomIn S p q) : p 0 = q 0 := by
  rcases h with ⟨H, _, _, _, h1, hl, _⟩
  exact (hl 1 ⟨zero_le_one, le_rfl⟩).symm.trans (h1 0 ⟨le_rfl, zero_le_one⟩)

lemma PathHomIn.eq_one {S : Set X} {p q : ℝ → X} (h : PathHomIn S p q) : p 1 = q 1 := by
  rcases h with ⟨H, _, _, _, h1, _, hr⟩
  exact (hr 1 ⟨zero_le_one, le_rfl⟩).symm.trans (h1 1 ⟨zero_le_one, le_rfl⟩)

lemma PathHomIn.left_in {S : Set X} {p q : ℝ → X} (h : PathHomIn S p q) : PathIn S p := by
  rcases h with ⟨H, hC, hM, h0, _, _, _⟩
  exact ⟨(hC.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => ⟨hs, le_rfl, zero_le_one⟩)).congr (fun s hs => (h0 s hs).symm),
    fun s hs => h0 s hs ▸ hM ⟨hs, le_rfl, zero_le_one⟩⟩

lemma PathHomIn.symm {S : Set X} {p q : ℝ → X} (h : PathHomIn S p q) : PathHomIn S q p := by
  have h0 := h.eq_zero; have h1 := h.eq_one
  rcases h with ⟨H, hC, hM, hs0, hs1, hl, hr⟩
  exact ⟨fun z => H (z.1, 1 - z.2),
    hC.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd)).continuousOn
      (fun z hz => ⟨hz.1, by linarith [hz.2.2], by linarith [hz.2.1]⟩),
    fun z hz => hM ⟨hz.1, by linarith [hz.2.2], by linarith [hz.2.1]⟩,
    fun s hs => by simpa using hs1 s hs,
    fun s hs => by simpa using hs0 s hs,
    fun t ht => (hl (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).trans h0,
    fun t ht => (hr (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).trans h1⟩

lemma PathHomIn.right_in {S : Set X} {p q : ℝ → X} (h : PathHomIn S p q) : PathIn S q :=
  h.symm.left_in

lemma PathHomIn.mono {S S' : Set X} {p q : ℝ → X} (h : PathHomIn S p q) (hsub : S ⊆ S') :
    PathHomIn S' p q := by
  rcases h with ⟨H, hC, hM, h0, h1, hl, hr⟩
  exact ⟨H, hC, hM.mono_right hsub, h0, h1, hl, hr⟩

lemma PathHomIn.map {S : Set X} {p q : ℝ → X} (h : PathHomIn S p q)
    {f : X → Y} (hf : ContinuousOn f S) : PathHomIn (f '' S) (f ∘ p) (f ∘ q) := by
  rcases h with ⟨H, hC, hM, h0, h1, hl, hr⟩
  exact ⟨f ∘ H, hf.comp hC hM, fun z hz => mem_image_of_mem f (hM hz),
    fun s hs => congrArg f (h0 s hs), fun s hs => congrArg f (h1 s hs),
    fun t ht => congrArg f (hl t ht), fun t ht => congrArg f (hr t ht)⟩

lemma PathHomIn.trans {S : Set X} {p q r : ℝ → X}
    (h1 : PathHomIn S p q) (h2 : PathHomIn S q r) : PathHomIn S p r := by
  have hpq0 := h1.eq_zero; have hpq1 := h1.eq_one
  rcases h1 with ⟨H1, hC1, hM1, h10, h11, h1l, h1r⟩
  rcases h2 with ⟨H2, hC2, hM2, h20, h21, h2l, h2r⟩
  let H : ℝ × ℝ → X := fun z => if z.2 ≤ 1 / 2 then H1 (z.1, 2 * z.2) else H2 (z.1, 2 * z.2 - 1)
  refine ⟨H, continuousOn_prod_split_snd (d := 1 / 2) (by norm_num) (by norm_num) ?_ ?_,
    fun z hz => ?_, fun s hs => ?_, fun s hs => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · exact (hC1.comp (f := fun z : ℝ × ℝ => (z.1, 2 * z.2)) (by fun_prop)
      (fun z hz => ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩)).congr
      (fun z hz => by simp only [H, hz.2.2, ↓reduceIte, Function.comp_apply])
  · exact (hC2.comp (f := fun z : ℝ × ℝ => (z.1, 2 * z.2 - 1)) (by fun_prop)
      (fun z hz => ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩)).congr (fun z hz => by
        dsimp only [H, Function.comp_apply]
        by_cases h : z.2 ≤ 1 / 2
        · have heq : z.2 = 1 / 2 := le_antisymm h hz.2.1
          rw [heq]; norm_num; exact (h11 z.1 hz.1).trans (h20 z.1 hz.1).symm
        · simp only [h, ↓reduceIte])
  · dsimp only [H]; split_ifs with h
    · exact hM1 ⟨hz.1, by linarith [hz.2.1], by linarith⟩
    · exact hM2 ⟨hz.1, by linarith, by linarith [hz.2.2]⟩
  · dsimp only [H]; norm_num; exact h10 s hs
  · dsimp only [H]; norm_num; exact h21 s hs
  · dsimp only [H]; split_ifs with h
    · exact h1l (2 * t) ⟨by linarith [ht.1], by linarith⟩
    · exact (h2l (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩).trans hpq0.symm
  · dsimp only [H]; split_ifs with h
    · exact h1r (2 * t) ⟨by linarith [ht.1], by linarith⟩
    · exact (h2r (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩).trans hpq1.symm

lemma PathHomIn.concat {S : Set X} {p₁ p₂ q₁ q₂ : ℝ → X}
    (hp : PathHomIn S p₁ p₂) (hq : PathHomIn S q₁ q₂) (hmatch : p₁ 1 = q₁ 0) :
    PathHomIn S (pathConcat p₁ q₁) (pathConcat p₂ q₂) := by
  rcases hp with ⟨Hp, hCp, hMp, hp0, hp1, hpl, hpr⟩
  rcases hq with ⟨Hq, hCq, hMq, hq0, hq1, hql, hqr⟩
  let H : ℝ × ℝ → X := fun z => if z.1 ≤ 1 / 2 then Hp (2 * z.1, z.2) else Hq (2 * z.1 - 1, z.2)
  refine ⟨H, continuousOn_prod_split_fst (b := 1 / 2) (by norm_num) (by norm_num) ?_ ?_,
    fun z hz => ?_, fun s hs => ?_, fun s hs => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · exact (hCp.comp (f := fun z : ℝ × ℝ => (2 * z.1, z.2)) (by fun_prop)
      (fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩)).congr
      (fun z hz => by simp only [H, hz.1.2, ↓reduceIte, Function.comp_apply])
  · exact (hCq.comp (f := fun z : ℝ × ℝ => (2 * z.1 - 1, z.2)) (by fun_prop)
      (fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩)).congr (fun z hz => by
        dsimp only [H, Function.comp_apply]
        by_cases h : z.1 ≤ 1 / 2
        · have heq : z.1 = 1 / 2 := le_antisymm h hz.1.1
          rw [heq]; norm_num
          exact (hpr z.2 hz.2).trans (hmatch.trans (hql z.2 hz.2).symm)
        · simp only [h, ↓reduceIte])
  · dsimp only [H]; split_ifs with h
    · exact hMp ⟨⟨by linarith [hz.1.1], by linarith⟩, hz.2⟩
    · exact hMq ⟨⟨by linarith, by linarith [hz.1.2]⟩, hz.2⟩
  · dsimp only [H, pathConcat]; split_ifs with h
    · exact hp0 (2 * s) ⟨by linarith [hs.1], by linarith⟩
    · exact hq0 (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩
  · dsimp only [H, pathConcat]; split_ifs with h
    · exact hp1 (2 * s) ⟨by linarith [hs.1], by linarith⟩
    · exact hq1 (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩
  · dsimp only [H, pathConcat]; norm_num; exact hpl t ht
  · dsimp only [H, pathConcat]; norm_num; exact hqr t ht

lemma PathHomIn.reparam {S : Set X} {p : ℝ → X} (hp : PathIn S p)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc 0 1))
    (hφM : MapsTo φ (Set.Icc 0 1) (Set.Icc 0 1)) (h0 : φ 0 = 0) (h1 : φ 1 = 1) :
    PathHomIn S (p ∘ φ) p :=
  ⟨fun z => p ((1 - z.2) * φ z.1 + z.2 * z.1),
   hp.1.comp (((continuous_const.sub continuous_snd).continuousOn.mul
      (hφ.comp continuousOn_fst (fun _ hz => hz.1))).add
      (continuousOn_snd.mul continuousOn_fst))
      (fun z hz => ⟨by nlinarith [(hφM hz.1).1, hz.1.1, hz.2.1, hz.2.2],
        by nlinarith [(hφM hz.1).2, hz.1.2, hz.2.1, hz.2.2]⟩),
   fun z hz => hp.2 ⟨by nlinarith [(hφM hz.1).1, hz.1.1, hz.2.1, hz.2.2],
     by nlinarith [(hφM hz.1).2, hz.1.2, hz.2.1, hz.2.2]⟩,
   fun s _ => by simp, fun s _ => by simp,
   fun t _ => by simp [h0], fun t _ => by simp [h1]⟩

lemma PathHomIn.concat_const_left {S : Set X} {p : ℝ → X} (hp : PathIn S p) :
    PathHomIn S (pathConcat (fun _ => p 0) p) p := by
  let φ : ℝ → ℝ := fun s => max 0 (2 * s - 1)
  have heq : ∀ s ∈ Set.Icc (0 : ℝ) 1, pathConcat (fun _ => p 0) p s = p (φ s) := by
    intro s _; dsimp only [pathConcat, φ]; split_ifs with h
    · rw [max_eq_left (by linarith)]
    · rw [max_eq_right (by linarith)]
  exact (PathHomIn.congr ((PathIn.const (hp.2 ⟨le_rfl, zero_le_one⟩)).concat hp rfl) heq).trans
    (PathHomIn.reparam hp (by dsimp only [φ]; fun_prop)
      (fun s hs => ⟨le_max_left _ _, max_le zero_le_one (by linarith [hs.2])⟩)
      (by simp [φ]) (by simp [φ]; norm_num))

lemma PathHomIn.concat_const_right {S : Set X} {p : ℝ → X} (hp : PathIn S p) :
    PathHomIn S (pathConcat p (fun _ => p 1)) p := by
  let φ : ℝ → ℝ := fun s => min 1 (2 * s)
  have heq : ∀ s ∈ Set.Icc (0 : ℝ) 1, pathConcat p (fun _ => p 1) s = p (φ s) := by
    intro s _; dsimp only [pathConcat, φ]; split_ifs with h
    · rw [min_eq_right (by linarith)]
    · rw [min_eq_left (by linarith)]
  exact (PathHomIn.congr (hp.concat (PathIn.const (hp.2 ⟨zero_le_one, le_rfl⟩)) rfl) heq).trans
    (PathHomIn.reparam hp (by dsimp only [φ]; fun_prop)
      (fun s hs => ⟨le_min zero_le_one (by linarith [hs.1]), min_le_left _ _⟩)
      (by simp [φ]) (by simp [φ]))

lemma PathHomIn.cancel_right {S : Set X} {p : ℝ → X} (hp : PathIn S p) :
    PathHomIn S (pathConcat p (pathRev p)) (fun _ => p 0) := by
  let ψ : ℝ → ℝ := fun s => min (2 * s) (2 - 2 * s)
  refine ⟨fun z => p ((1 - z.2) * ψ z.1),
    hp.1.comp ((continuous_const.sub continuous_snd).mul
      ((continuous_const.mul continuous_fst).min
        (continuous_const.sub (continuous_const.mul continuous_fst)))).continuousOn
      (fun z hz => by
        have hψ0 : 0 ≤ ψ z.1 := le_min (by linarith [hz.1.1]) (by linarith [hz.1.2])
        have hψ1 : ψ z.1 ≤ 1 := by
          rcases le_total z.1 (1 / 2) with h | h
          · exact (min_le_left _ _).trans (by linarith)
          · exact (min_le_right _ _).trans (by linarith)
        exact ⟨by nlinarith [hz.2.2], by nlinarith [hz.2.1, hz.2.2]⟩),
    fun z hz => hp.2 (by
      have hψ0 : 0 ≤ ψ z.1 := le_min (by linarith [hz.1.1]) (by linarith [hz.1.2])
      have hψ1 : ψ z.1 ≤ 1 := by
        rcases le_total z.1 (1 / 2) with h | h
        · exact (min_le_left _ _).trans (by linarith)
        · exact (min_le_right _ _).trans (by linarith)
      exact ⟨by nlinarith [hz.2.2], by nlinarith [hz.2.1, hz.2.2]⟩),
    fun s _ => by
      dsimp only [pathConcat, pathRev, ψ]; rw [sub_zero, one_mul]
      split_ifs with h
      · rw [min_eq_left (by linarith)]
      · rw [min_eq_right (by linarith)]; congr 1; ring,
    fun s _ => by simp,
    fun t _ => by simp [ψ, pathConcat],
    fun t _ => by simp [ψ]⟩

lemma PathHomIn.cancel_left {S : Set X} {p : ℝ → X} (hp : PathIn S p) :
    PathHomIn S (pathConcat (pathRev p) p) (fun _ => p 1) := by
  have h := PathHomIn.cancel_right hp.rev
  rw [pathRev_pathRev] at h; simpa [pathRev] using h

lemma PathHomIn.concat_assoc {S : Set X} {p q r : ℝ → X}
    (hp : PathIn S p) (hq : PathIn S q) (hr : PathIn S r)
    (hpq : p 1 = q 0) (hqr : q 1 = r 0) :
    PathHomIn S (pathConcat (pathConcat p q) r) (pathConcat p (pathConcat q r)) := by
  let φ : ℝ → ℝ := fun s =>
    2 * min s (1 / 4) + max 0 (min (s - 1 / 4) (1 / 4)) + (1 / 2) * max 0 (s - 1 / 2)
  have hφ_cont : Continuous φ := by dsimp only [φ]; fun_prop
  have hφ_map : MapsTo φ (Set.Icc 0 1) (Set.Icc 0 1) := fun s hs => by
    dsimp only [φ]
    constructor
    · linarith [le_min hs.1 (by norm_num : (0 : ℝ) ≤ 1 / 4),
        le_max_left (0 : ℝ) (min (s - 1 / 4) (1 / 4)), le_max_left (0 : ℝ) (s - 1 / 2)]
    · linarith [min_le_right s (1 / 4),
        max_le (by norm_num : (0 : ℝ) ≤ 1 / 4) (min_le_right (s - 1 / 4) (1 / 4)),
        max_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (show s - 1 / 2 ≤ 1 / 2 by linarith [hs.2])]
  have heq : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      pathConcat (pathConcat p q) r s = pathConcat p (pathConcat q r) (φ s) := by
    intro s _; dsimp only [pathConcat, φ]
    by_cases h1 : s ≤ 1 / 4
    · simp only [show s ≤ 1 / 2 by linarith, show 2 * s ≤ 1 / 2 by linarith, ↓reduceIte,
          min_eq_left h1, max_eq_left (by linarith [min_le_left (s - 1 / 4) (1 / 4)] : min (s - 1 / 4) (1 / 4) ≤ 0),
          max_eq_left (by linarith : s - 1 / 2 ≤ 0)]
      simp only [show 2 * s + 0 + 1 / 2 * 0 ≤ 1 / 2 by linarith, ↓reduceIte]
      congr 1; ring
    · by_cases h2 : s ≤ 1 / 2
      · simp only [h2, show ¬ (2 * s ≤ 1 / 2) by linarith, ↓reduceIte,
            min_eq_right (by linarith : 1 / 4 ≤ s),
            min_eq_left (by linarith : s - 1 / 4 ≤ 1 / 4),
            max_eq_right (by linarith : 0 ≤ s - 1 / 4),
            max_eq_left (by linarith : s - 1 / 2 ≤ 0)]
        simp only [show ¬ (2 * (1 / 4) + (s - 1 / 4) + 1 / 2 * 0 ≤ 1 / 2) by linarith,
            show 2 * (2 * (1 / 4) + (s - 1 / 4) + 1 / 2 * 0) - 1 ≤ 1 / 2 by linarith, ↓reduceIte]
        congr 1; ring
      · simp only [h2, ↓reduceIte,
            min_eq_right (by linarith : 1 / 4 ≤ s),
            min_eq_right (by linarith : 1 / 4 ≤ s - 1 / 4),
            max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 4),
            max_eq_right (by linarith : 0 ≤ s - 1 / 2)]
        simp only [show ¬ (2 * (1 / 4) + 1 / 4 + 1 / 2 * (s - 1 / 2) ≤ 1 / 2) by linarith,
            show ¬ (2 * (2 * (1 / 4) + 1 / 4 + 1 / 2 * (s - 1 / 2)) - 1 ≤ 1 / 2) by linarith, ↓reduceIte]
        congr 1; ring
  have hR_in := hp.concat (hq.concat hr hqr) (by simpa using hpq)
  exact (PathHomIn.congr ((hp.concat hq hpq).concat hr (by simpa using hqr)) heq).trans
    (PathHomIn.reparam hR_in hφ_cont.continuousOn hφ_map
      (by dsimp only [φ]; norm_num) (by dsimp only [φ]; norm_num))

/-- **Rectangle Basepoint Slide (`PathHomIn.rect_slide`)**:
For any continuous square `G : I × I → S`, the bottom edge `G(·, 0)` is endpoint-fixed homotopic
to `left * (top * right⁻¹)` where `left(t) = G(0, t)`, `top(s) = G(s, 1)`, `right(t) = G(1, t)`! -/
lemma PathHomIn.rect_slide {S : Set X} {G : ℝ × ℝ → X}
    (hC : ContinuousOn G (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hM : MapsTo G (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) S) :
    PathHomIn S (fun s => G (s, 0))
      (pathConcat (fun t => G (0, t))
        (pathConcat (fun s => G (s, 1)) (pathRev (fun t => G (1, t))))) := by
  let γ₀ : ℝ → X := fun s => G (s, 0)
  have hγ₀_in : PathIn S γ₀ :=
    ⟨hC.comp (continuous_id.prodMk continuous_const).continuousOn (fun s hs => ⟨hs, le_rfl, zero_le_one⟩),
     fun s hs => hM ⟨hs, le_rfl, zero_le_one⟩⟩
  have hpad : PathHomIn S γ₀ (pathConcat (fun _ => γ₀ 0) (pathConcat γ₀ (fun _ => γ₀ 1))) :=
    (PathHomIn.concat_const_left hγ₀_in).symm.trans
      ((PathHomIn.refl (PathIn.const (hγ₀_in.2 ⟨le_rfl, zero_le_one⟩))).concat
        (PathHomIn.concat_const_right hγ₀_in).symm rfl)
  let K : ℝ × ℝ → X := fun z =>
    if z.1 ≤ 1 / 2 then G (0, z.2 * (2 * z.1))
    else if z.1 ≤ 3 / 4 then G (4 * z.1 - 2, z.2)
    else G (1, z.2 * (4 - 4 * z.1))
  have hK_cont : ContinuousOn K (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    refine continuousOn_prod_split_fst (b := 1 / 2) (by norm_num) (by norm_num) ?_
      (continuousOn_prod_split_fst (b := 3 / 4) (by norm_num) (by norm_num) ?_ ?_)
    · exact (hC.comp (f := fun z : ℝ × ℝ => (0, z.2 * (2 * z.1))) (by fun_prop)
        (fun z hz => ⟨⟨le_rfl, zero_le_one⟩, by nlinarith [hz.1.1, hz.2.1],
          by nlinarith [hz.1.2, hz.2.1, hz.2.2]⟩)).congr
        (fun z hz => by simp only [K, hz.1.2, ↓reduceIte, Function.comp_apply])
    · exact (hC.comp (f := fun z : ℝ × ℝ => (4 * z.1 - 2, z.2)) (by fun_prop)
        (fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩)).congr (fun z hz => by
          dsimp only [K, Function.comp_apply]
          by_cases h : z.1 ≤ 1 / 2
          · have heq : z.1 = 1 / 2 := le_antisymm h hz.1.1
            rw [heq]; norm_num
          · simp only [h, hz.1.2, ↓reduceIte])
    · exact (hC.comp (f := fun z : ℝ × ℝ => (1, z.2 * (4 - 4 * z.1))) (by fun_prop)
        (fun z hz => ⟨⟨zero_le_one, le_rfl⟩, by nlinarith [hz.1.2, hz.2.1],
          by nlinarith [hz.1.1, hz.2.1, hz.2.2]⟩)).congr (fun z hz => by
          dsimp only [K, Function.comp_apply]
          simp only [show ¬ (z.1 ≤ 1 / 2) by linarith [hz.1.1], ↓reduceIte]
          by_cases h : z.1 ≤ 3 / 4
          · have heq : z.1 = 3 / 4 := le_antisymm h hz.1.1
            rw [heq]; norm_num
          · simp only [h, ↓reduceIte])
  refine hpad.trans ⟨K, hK_cont, fun z hz => ?_, fun s _ => ?_, fun s _ => ?_, fun _ _ => ?_, fun _ _ => ?_⟩
  · dsimp only [K]; split_ifs
    · exact hM ⟨⟨le_rfl, zero_le_one⟩, by nlinarith [hz.1.1, hz.2.1], by nlinarith [hz.1.2, hz.2.1, hz.2.2]⟩
    · exact hM ⟨⟨by linarith, by linarith⟩, hz.2⟩
    · exact hM ⟨⟨zero_le_one, le_rfl⟩, by nlinarith [hz.1.2, hz.2.1], by nlinarith [hz.1.1, hz.2.1, hz.2.2]⟩
  · dsimp only [K, pathConcat, γ₀]
    by_cases h1 : s ≤ 1 / 2
    · simp only [h1, ↓reduceIte, zero_mul]
    · by_cases h2 : s ≤ 3 / 4
      · simp only [h1, h2, show 2 * s - 1 ≤ 1 / 2 by linarith, ↓reduceIte]; congr 1; apply Prod.ext <;> ring
      · simp only [h1, h2, show ¬ (2 * s - 1 ≤ 1 / 2) by linarith, ↓reduceIte, zero_mul]
  · dsimp only [K, pathConcat, pathRev]
    by_cases h1 : s ≤ 1 / 2
    · simp only [h1, ↓reduceIte, one_mul]
    · by_cases h2 : s ≤ 3 / 4
      · simp only [h1, h2, show 2 * s - 1 ≤ 1 / 2 by linarith, ↓reduceIte]; congr 1; apply Prod.ext <;> ring
      · simp only [h1, h2, show ¬ (2 * s - 1 ≤ 1 / 2) by linarith, ↓reduceIte, one_mul]; congr 1; apply Prod.ext <;> ring
  · dsimp only [K, pathConcat, γ₀]; norm_num
  · dsimp only [K, pathConcat, γ₀]; norm_num

/-- Cylinder basepoint-conjugation slide (free-loop specialization of `rect_slide`). -/
lemma PathHomIn.conj_slide {S : Set X} {G : ℝ × ℝ → X}
    (hC : ContinuousOn G (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hM : MapsTo G (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) S)
    (hloop : ∀ t ∈ Set.Icc (0 : ℝ) 1, G (0, t) = G (1, t)) :
    PathHomIn S (fun s => G (s, 0))
      (pathConcat (fun t => G (0, t))
        (pathConcat (fun s => G (s, 1)) (pathRev (fun t => G (0, t))))) := by
  have hr := PathHomIn.rect_slide hC hM
  have h1_in : PathIn S (fun t => G (1, t)) :=
    ⟨hC.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨⟨zero_le_one, le_rfl⟩, ht⟩),
     fun t ht => hM ⟨⟨zero_le_one, le_rfl⟩, ht⟩⟩
  have htop_in : PathIn S (fun s => G (s, 1)) :=
    ⟨hC.comp (continuous_id.prodMk continuous_const).continuousOn (fun s hs => ⟨hs, zero_le_one, le_rfl⟩),
     fun s hs => hM ⟨hs, zero_le_one, le_rfl⟩⟩
  have h0_in : PathIn S (fun t => G (0, t)) :=
    ⟨hC.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨⟨le_rfl, zero_le_one⟩, ht⟩),
     fun t ht => hM ⟨⟨le_rfl, zero_le_one⟩, ht⟩⟩
  have hrev_eq : PathHomIn S (pathRev (fun t => G (1, t))) (pathRev (fun t => G (0, t))) :=
    PathHomIn.congr h1_in.rev (fun s hs => (hloop (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).symm)
  exact hr.trans ((PathHomIn.refl h0_in).concat
    ((PathHomIn.refl htop_in).concat hrev_eq (by simp [pathRev])) (by simp [pathConcat]))

lemma PathHomIn.toLoopHomIn {S : Set X} {p q : ℝ → X} (h : PathHomIn S p q) (hloop : p 0 = p 1) :
    LoopHomIn S p q := by
  rcases h with ⟨H, hC, hM, h0, h1, hl, hr⟩
  exact ⟨H, hC, hM, h0, h1, fun t ht => (hl t ht).trans (hloop.trans (hr t ht).symm)⟩

lemma LoopHomIn.symm {S : Set X} {γ₀ γ₁ : ℝ → X} (h : LoopHomIn S γ₀ γ₁) :
    LoopHomIn S γ₁ γ₀ := by
  rcases h with ⟨H, hC, hM, h0, h1, hp⟩
  exact ⟨fun z => H (z.1, 1 - z.2),
    hC.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd)).continuousOn
      (fun z hz => ⟨hz.1, by linarith [hz.2.2], by linarith [hz.2.1]⟩),
    fun z hz => hM ⟨hz.1, by linarith [hz.2.2], by linarith [hz.2.1]⟩,
    fun s hs => by simpa using h1 s hs, fun s hs => by simpa using h0 s hs,
    fun t ht => hp (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩

lemma LoopHomIn.trans {S : Set X} {γ₀ γ₁ γ₂ : ℝ → X}
    (h1 : LoopHomIn S γ₀ γ₁) (h2 : LoopHomIn S γ₁ γ₂) : LoopHomIn S γ₀ γ₂ := by
  rcases h1 with ⟨H1, hC1, hM1, h10, h11, h1p⟩
  rcases h2 with ⟨H2, hC2, hM2, h20, h21, h2p⟩
  let H : ℝ × ℝ → X := fun z => if z.2 ≤ 1 / 2 then H1 (z.1, 2 * z.2) else H2 (z.1, 2 * z.2 - 1)
  refine ⟨H, continuousOn_prod_split_snd (d := 1 / 2) (by norm_num) (by norm_num) ?_ ?_,
    fun z hz => ?_, fun s hs => ?_, fun s hs => ?_, fun t ht => ?_⟩
  · exact (hC1.comp (f := fun z : ℝ × ℝ => (z.1, 2 * z.2)) (by fun_prop)
      (fun z hz => ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩)).congr
      (fun z hz => by simp only [H, hz.2.2, ↓reduceIte, Function.comp_apply])
  · exact (hC2.comp (f := fun z : ℝ × ℝ => (z.1, 2 * z.2 - 1)) (by fun_prop)
      (fun z hz => ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩)).congr (fun z hz => by
        dsimp only [H, Function.comp_apply]
        by_cases h : z.2 ≤ 1 / 2
        · have heq : z.2 = 1 / 2 := le_antisymm h hz.2.1
          rw [heq]; norm_num; exact (h11 z.1 hz.1).trans (h20 z.1 hz.1).symm
        · simp only [h, ↓reduceIte])
  · dsimp only [H]; split_ifs with h
    · exact hM1 ⟨hz.1, by linarith [hz.2.1], by linarith⟩
    · exact hM2 ⟨hz.1, by linarith, by linarith [hz.2.2]⟩
  · dsimp only [H]; norm_num; exact h10 s hs
  · dsimp only [H]; norm_num; exact h21 s hs
  · dsimp only [H]; split_ifs with h
    · exact h1p (2 * t) ⟨by linarith [ht.1], by linarith⟩
    · exact h2p (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩

lemma LoopHomIn.mono {S S' : Set X} {γ₀ γ₁ : ℝ → X} (h : LoopHomIn S γ₀ γ₁) (hsub : S ⊆ S') :
    LoopHomIn S' γ₀ γ₁ := by
  rcases h with ⟨H, hC, hM, h0, h1, hp⟩
  exact ⟨H, hC, hM.mono_right hsub, h0, h1, hp⟩

lemma LoopHomIn.map {S : Set X} {γ₀ γ₁ : ℝ → X} (h : LoopHomIn S γ₀ γ₁)
    {f : X → Y} (hf : ContinuousOn f S) : LoopHomIn (f '' S) (f ∘ γ₀) (f ∘ γ₁) := by
  rcases h with ⟨H, hC, hM, h0, h1, hp⟩
  exact ⟨f ∘ H, hf.comp hC hM, fun z hz => mem_image_of_mem f (hM hz),
    fun s hs => congrArg f (h0 s hs), fun s hs => congrArg f (h1 s hs),
    fun t ht => congrArg f (hp t ht)⟩

/-- Free-loop cyclic shift: `pathConcat p q ~ pathConcat q p`. -/
lemma LoopHomIn.cycle {S : Set X} {p q : ℝ → X}
    (hp : PathIn S p) (hq : PathIn S q) (hpq : p 1 = q 0) (hqp : q 1 = p 0) :
    LoopHomIn S (pathConcat p q) (pathConcat q p) := by
  let γ : ℝ → X := pathConcat p q
  have hγC : ContinuousOn γ (Set.Icc 0 1) := pathConcat_continuousOn hp.1 hq.1 hpq
  have hγM : MapsTo γ (Set.Icc 0 1) S := (hp.concat hq hpq).2
  have hγ01 : γ 0 = γ 1 := by simp [γ, hqp]
  let ext : ℝ → X := fun u => if u ≤ 1 then γ u else γ (u - 1)
  have hextC : ContinuousOn ext (Set.Icc 0 2) :=
    continuousOn_Icc_split (b := 1) (by norm_num) (by norm_num)
      (hγC.congr (fun u hu => by simp only [ext, hu.2, ↓reduceIte]))
      ((hγC.comp (f := fun u : ℝ => u - 1) (by fun_prop)
        (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)).congr (fun u hu => by
          dsimp only [ext, Function.comp_apply]
          by_cases h : u ≤ 1
          · have heq : u = 1 := le_antisymm h hu.1; subst heq; norm_num [hγ01]
          · simp only [h, ↓reduceIte]))
  refine ⟨fun z => ext (z.1 + z.2 / 2),
    hextC.comp (f := fun z : ℝ × ℝ => z.1 + z.2 / 2) (by fun_prop)
      (fun z hz => ⟨by linarith [hz.1.1, hz.2.1], by linarith [hz.1.2, hz.2.2]⟩),
    fun z hz => ?_, fun s hs => ?_, fun s hs => ?_, fun t ht => ?_⟩
  · dsimp only [ext]; split_ifs with h
    · exact hγM ⟨by linarith [hz.1.1, hz.2.1], h⟩
    · exact hγM ⟨by linarith, by linarith [hz.1.2, hz.2.2]⟩
  · dsimp only [ext]; simp only [zero_div, add_zero, hs.2, ↓reduceIte]; rfl
  · dsimp only [ext, γ, pathConcat]
    by_cases h : s ≤ 1 / 2
    · simp only [show s + 1 / 2 ≤ 1 by linarith, h, ↓reduceIte]
      by_cases hs0 : s = 0
      · subst hs0; norm_num [hpq]
      · simp only [show ¬ (s + 1 / 2 ≤ 1 / 2) by linarith [lt_of_le_of_ne hs.1 (Ne.symm hs0)], ↓reduceIte]
        congr 1; ring
    · simp only [show ¬ (s + 1 / 2 ≤ 1) by linarith, h, show s + 1 / 2 - 1 ≤ 1 / 2 by linarith [hs.2], ↓reduceIte]
      congr 1; ring
  · dsimp only [ext]
    simp only [zero_add, show t / 2 ≤ 1 by linarith [ht.2], ↓reduceIte]
    by_cases ht0 : t = 0
    · subst ht0; norm_num [hγ01]
    · simp only [show ¬ (1 + t / 2 ≤ 1) by linarith [lt_of_le_of_ne ht.1 (Ne.symm ht0)], ↓reduceIte]
      congr 1; ring

/-- **Commutator Null-Homotopy from Commuting Based Loops**. -/
theorem l4DualElim_commutator_nullHom_of_commute {S : Set X} {p q : ℝ → X}
    (hp01 : p 0 = p 1) (hq0 : q 0 = p 0) (hq1 : q 1 = p 0)
    (hcomm : PathHomIn S (pathConcat p q) (pathConcat q p)) :
    PathHomIn S (pathConcat (pathConcat p q) (pathConcat (pathRev p) (pathRev q)))
      (fun _ => p 0) := by
  have hqp_in : PathIn S (pathConcat q p) := hcomm.right_in
  have hrev_qp : pathConcat (pathRev p) (pathRev q) = pathRev (pathConcat q p) :=
    (pathRev_pathConcat hq1).symm
  have h1 : PathHomIn S (pathConcat (pathConcat p q) (pathConcat (pathRev p) (pathRev q)))
      (pathConcat (pathConcat q p) (pathRev (pathConcat q p))) := by
    rw [hrev_qp]
    exact hcomm.concat (PathHomIn.refl hqp_in.rev) (by simp [hp01, hq1])
  have h2 := PathHomIn.cancel_right hqp_in
  simpa [hq0] using h1.trans h2

/-- If `p` is based-nullhomotopic in `S`, then `p` and `q` commute up to based homotopy in `S`. -/
theorem l4DualElim_commute_of_left_null {S : Set X} {p q : ℝ → X}
    (hq_in : PathIn S q) (hq0 : q 0 = p 0) (hq1 : q 1 = p 0)
    (hp_null : PathHomIn S p (fun _ => p 0)) :
    PathHomIn S (pathConcat p q) (pathConcat q p) := by
  have h1 : PathHomIn S (pathConcat p q) (pathConcat (fun _ => p 0) q) :=
    hp_null.concat (PathHomIn.refl hq_in) (by rw [hp_null.eq_one, hq0])
  have h2 : PathHomIn S (pathConcat (fun _ => p 0) q) q := by
    rw [← hq0]; exact PathHomIn.concat_const_left hq_in
  have h3 : PathHomIn S q (pathConcat q (fun _ => p 0)) := by
    rw [← hq1]; exact (PathHomIn.concat_const_right hq_in).symm
  have h4 : PathHomIn S (pathConcat q (fun _ => p 0)) (pathConcat q p) :=
    (PathHomIn.refl hq_in).concat hp_null.symm hq1
  exact h1.trans (h2.trans (h3.trans h4))

/-- If `q` is based-nullhomotopic in `S`, then `p` and `q` commute up to based homotopy in `S`. -/
theorem l4DualElim_commute_of_right_null {S : Set X} {p q : ℝ → X}
    (hp_in : PathIn S p) (hp01 : p 0 = p 1) (hq0 : q 0 = p 0)
    (hq_null : PathHomIn S q (fun _ => p 0)) :
    PathHomIn S (pathConcat p q) (pathConcat q p) :=
  (l4DualElim_commute_of_left_null hp_in hq0.symm (hp01.symm.trans hq0.symm)
    (by rwa [hq0])).symm

/-- **Algebraic Casson Commutator Lemma (`l4DualElim_group_commute_of_word_commute`)**:
In ANY group `G`, if every factor of `u : List G` commutes with every factor of `v : List G`,
then `Commute u.prod v.prod` and `u.prod * v.prod * (u.prod)⁻¹ * (v.prod)⁻¹ = 1`. -/
theorem l4DualElim_group_commute_of_word_commute {G : Type*} [Group G]
    (u v : List G) (h : ∀ x ∈ u, ∀ y ∈ v, Commute x y) :
    Commute u.prod v.prod ∧ u.prod * v.prod * (u.prod)⁻¹ * (v.prod)⁻¹ = 1 := by
  have ha_comm : ∀ (a : G) (w : List G), (∀ y ∈ w, Commute a y) → Commute a w.prod := by
    intro a w
    induction w with
    | nil => intro _; simp [Commute, SemiconjBy]
    | cons b bs ihb =>
      intro hw; simp only [List.prod_cons]
      exact (hw b (by simp)).mul_right (ihb fun y hy => hw y (List.mem_cons_of_mem b hy))
  have hc : Commute u.prod v.prod := by
    induction u with
    | nil => simp [Commute, SemiconjBy]
    | cons a as ih =>
      simp only [List.prod_cons]
      exact (ha_comm a v (fun y hy => h a (by simp) y hy)).mul_left
        (ih fun x hx y hy => h x (List.mem_cons_of_mem a hx) y hy)
  refine ⟨hc, ?_⟩
  rw [hc.eq, mul_assoc, mul_assoc]; group

/-- **Quotient-Map Disk Lifting (`l4DualElim_closedD2_of_loopNullHom`)**:
Turns ANY free-loop null-homotopy `LoopHomIn S γ (fun _ => x₀)` on `[0, 1]` into an explicit
continuous disk `f : C(ClosedD2, X)` with `range f ⊆ S` matching `γ t` at `circleParam t`! -/
theorem l4DualElim_closedD2_of_loopNullHom [T2Space X]
    {S : Set X} {γ : ℝ → X} {x₀ : X}
    (hNull : LoopHomIn S γ (fun _ => x₀)) :
    ∃ f : C(ClosedD2, X),
      range f ⊆ S ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        f ⟨complexToEuc2CLE_A8 (circleParam t).val,
          mem_closedBall_zero_iff.mpr (by rw [complexToEuc2CLE_A8_norm, unitSphere.unit])⟩ = γ t) := by
  classical
  rcases hNull with ⟨H, hC, hM, h0, h1, hp⟩
  let I : Type := Set.Icc (0 : ℝ) 1
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let : CompactSpace unitCircle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let q₁ : I × I → unitCircle × I := fun z => (circleParam z.1.1, z.2)
  have hq₁_cont : Continuous q₁ :=
    (continuous_circleParam.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd
  have hq₁_surj : Surjective q₁ := by
    rintro ⟨u, r⟩
    have harg := argumentLift_mem 0 u
    exact ⟨(⟨argumentLift 0 u, ⟨by linarith [harg.1], by linarith [harg.2]⟩⟩, r),
      Prod.ext (circleParam_argumentLift 0 u) rfl⟩
  have hq₁_quot : Topology.IsQuotientMap q₁ := hq₁_cont.isClosedMap.isQuotientMap hq₁_cont hq₁_surj
  let H₁ : I × I → X := fun z => H (z.1.1, 1 - z.2.1)
  have hH₁_cont : Continuous H₁ :=
    hC.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_const.sub (continuous_subtype_val.comp continuous_snd)))
      (fun z => ⟨z.1.2, by linarith [z.2.2.2], by linarith [z.2.2.1]⟩)
  have hH₁_fiber : ∀ a b : I × I, q₁ a = q₁ b → H₁ a = H₁ b := by
    rintro ⟨⟨s₁, hs₁⟩, ⟨r₁, hr₁⟩⟩ ⟨⟨s₂, hs₂⟩, ⟨r₂, hr₂⟩⟩ hq
    have hr : r₁ = r₂ := congrArg (fun x : unitCircle × I => x.2.1) hq
    subst hr
    obtain ⟨k, hk⟩ := circleParam_iff.mp (congrArg Prod.fst hq)
    have hk_le : |k| ≤ 1 := by
      exact_mod_cast (hk ▸ abs_le.mpr ⟨by linarith [hs₁.1, hs₂.2], by linarith [hs₁.2, hs₂.1]⟩ :
        |(k : ℝ)| ≤ 1)
    have h1mr : 1 - r₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hr₁.2], by linarith [hr₁.1]⟩
    have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by
      have ⟨hk1, hk2⟩ := abs_le.mp hk_le; omega
    rcases hcases with rfl | rfl | rfl
    · have hs1 : s₁ = 0 := by push_cast at hk; linarith [hs₁.1, hs₂.2]
      have hs2 : s₂ = 1 := by push_cast at hk; linarith [hs₁.1, hs₂.2]
      simp only [H₁, hs1, hs2]; exact hp (1 - r₁) h1mr
    · have hseq : s₁ = s₂ := by push_cast at hk; linarith
      simp only [H₁, hseq]
    · have hs1 : s₁ = 1 := by push_cast at hk; linarith [hs₁.2, hs₂.1]
      have hs2 : s₂ = 0 := by push_cast at hk; linarith [hs₁.2, hs₂.1]
      simp only [H₁, hs1, hs2]; exact (hp (1 - r₁) h1mr).symm
  let H_cyl : unitCircle × I → X := fun y => H₁ (Classical.choose (hq₁_surj y))
  have hHcyl_comp : H_cyl ∘ q₁ = H₁ := funext fun z =>
    hH₁_fiber _ z (Classical.choose_spec (hq₁_surj (q₁ z)))
  have hHcyl_cont : Continuous H_cyl :=
    hq₁_quot.continuous_iff.mpr (by rw [hHcyl_comp]; exact hH₁_cont)
  let q₂ : unitCircle × I → ClosedD2 := fun y =>
    ⟨complexToEuc2CLE_A8 (y.2.1 • y.1.val), mem_closedBall_zero_iff.mpr (by
      rw [complexToEuc2CLE_A8_norm, norm_smul, Real.norm_of_nonneg y.2.2.1, unitSphere.unit, mul_one]
      exact y.2.2.2)⟩
  have hq₂_cont : Continuous q₂ :=
    (complexToEuc2CLE_A8.continuous.comp ((continuous_subtype_val.comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst))).subtype_mk _
  have hq₂_surj : Surjective q₂ := by
    rintro ⟨u, hu⟩
    let z : ℂ := complexToEuc2CLE_A8.symm u
    have hzn : ‖z‖ ≤ 1 := by
      rw [← complexToEuc2CLE_A8_norm, ContinuousLinearEquiv.apply_symm_apply]
      exact mem_closedBall_zero_iff.mp hu
    by_cases hz0 : z = 0
    · refine ⟨(1, ⟨0, le_rfl, zero_le_one⟩), Subtype.ext ?_⟩
      change complexToEuc2CLE_A8 ((0 : ℝ) • (1 : ℂ)) = u
      rw [zero_smul, ← hz0, ContinuousLinearEquiv.apply_symm_apply]
    · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      let w : unitCircle := ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne'])⟩
      refine ⟨(w, ⟨‖z‖, hpos.le, hzn⟩), Subtype.ext ?_⟩
      change complexToEuc2CLE_A8 (‖z‖ • (‖z‖⁻¹ • z)) = u
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, ContinuousLinearEquiv.apply_symm_apply]
  have hq₂_quot : Topology.IsQuotientMap q₂ := hq₂_cont.isClosedMap.isQuotientMap hq₂_cont hq₂_surj
  have hHcyl_fiber : ∀ y₁ y₂ : unitCircle × I, q₂ y₁ = q₂ y₂ → H_cyl y₁ = H_cyl y₂ := by
    rintro ⟨u₁, ⟨r₁, hr₁⟩⟩ ⟨u₂, ⟨r₂, hr₂⟩⟩ hq
    have hce : r₁ • u₁.val = r₂ • u₂.val :=
      complexToEuc2CLE_A8.injective (congrArg Subtype.val hq)
    have hreq : r₁ = r₂ := by
      have hn := congrArg norm hce
      simpa [norm_smul, Real.norm_of_nonneg hr₁.1, Real.norm_of_nonneg hr₂.1, unitSphere.unit] using hn
    subst hreq
    by_cases hr0 : r₁ = 0
    · subst hr0
      have hval (u : unitCircle) : H_cyl (u, ⟨0, hr₁⟩) = x₀ := by
        obtain ⟨z, hz⟩ := hq₁_surj (u, ⟨0, hr₁⟩)
        rw [← hz]; change (H_cyl ∘ q₁) z = x₀; rw [hHcyl_comp]
        have hz2 : z.2.1 = 0 := congrArg (fun x : unitCircle × I => x.2.1) hz
        dsimp only [H₁]; rw [hz2, sub_zero]; exact h1 z.1.1 z.1.2
      rw [hval u₁, hval u₂]
    · have hu : u₁ = u₂ := Subtype.ext (smul_right_injective ℂ hr0 hce)
      subst hu; rfl
  let fFun : ClosedD2 → X := fun u => H_cyl (Classical.choose (hq₂_surj u))
  have hf_comp : fFun ∘ q₂ = H_cyl := funext fun y =>
    hHcyl_fiber _ y (Classical.choose_spec (hq₂_surj (q₂ y)))
  have hf_cont : Continuous fFun :=
    hq₂_quot.continuous_iff.mpr (by rw [hf_comp]; exact hHcyl_cont)
  refine ⟨⟨fFun, hf_cont⟩, ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩
    dsimp only [fFun]
    let z := Classical.choose (hq₁_surj (Classical.choose (hq₂_surj u)))
    exact hM ⟨z.1.2, by linarith [z.2.2.2], by linarith [z.2.2.1]⟩
  · intro t ht0 ht1
    let zI : I × I := (⟨t, ht0, ht1⟩, ⟨1, zero_le_one, le_rfl⟩)
    have hq2_eq : q₂ (q₁ zI) = ⟨complexToEuc2CLE_A8 (circleParam t).val,
        mem_closedBall_zero_iff.mpr (by rw [complexToEuc2CLE_A8_norm, unitSphere.unit])⟩ := by
      apply Subtype.ext; change complexToEuc2CLE_A8 ((1 : ℝ) • (circleParam t).val) = _
      rw [one_smul]
    rw [← hq2_eq]
    change (fFun ∘ q₂) (q₁ zI) = γ t; rw [hf_comp]
    change (H_cyl ∘ q₁) zI = γ t; rw [hHcyl_comp]
    dsimp only [H₁, zI]; rw [sub_self]; exact h0 t ⟨ht0, ht1⟩

end HomotopyCalculus

/-! ## Section 3 — Exact Commutator Factorization & Continuous Meridian Contraction -/

section MeridianContraction

/-- Exact `.second` meridian circle around `D₂` at `z = (1 - δ_a) • circleParam φ_a`. -/
def l4ThimbleSecondMeridian (ε_u : ℝ) (N : ℕ) (a : Fin N) (t : ℝ) : twoTorus × ℂ :=
  TorusFactor.second.outletCoordinates
    ((1 - l4ThimbleDelta ε_u N a) • (circleParam (l4ThimblePhi N a)).val,
      l4ThimbleRho ε_u N a • (circleParam t).val)

/-- Basepoint `((circleParam ρ_a, circleParam φ_a), σ_a)` on `l4ThimbleTorus ε_u N a`. -/
def l4ThimbleBasePt (ε_u : ℝ) (N : ℕ) (a : Fin N) : twoTorus × ℂ :=
  ((circleParam (l4ThimbleRho ε_u N a), circleParam (l4ThimblePhi N a)),
    toComplex (l4ThimbleSigma ε_u N a) 0)

/-- Flat `.first`-factor seam loop `t ↦ ((circleParam t, 1), σ_a + i τ_a)` on `l4ThimbleAnn2`. -/
def l4ThimbleFirstSeamLoop (ε_u : ℝ) (N : ℕ) (a : Fin N) (t : ℝ) : twoTorus × ℂ :=
  ((circleParam t, 1), toComplex (l4ThimbleSigma ε_u N a) (l4ThimbleTau ε_u N a))

/-- Cylinder parameterization `(α, u) ↦ ((circleParam (ρ cos α), circleParam φ_a), u + i ρ sin α)`. -/
private def l4CylMap (ε_u : ℝ) (N : ℕ) (a : Fin N) (p : ℝ × ℝ) : twoTorus × ℂ :=
  ((circleParam (l4ThimbleRho ε_u N a * Real.cos p.1), circleParam (l4ThimblePhi N a)),
    toComplex p.2 (l4ThimbleRho ε_u N a * Real.sin p.1))

private lemma l4CylMap_cont (ε_u : ℝ) (N : ℕ) (a : Fin N) : Continuous (l4CylMap ε_u N a) :=
  ((continuous_circleParam.comp (continuous_const.mul (Real.continuous_cos.comp continuous_fst))).prodMk
    continuous_const).prodMk
    (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_snd.prodMk (continuous_const.mul (Real.continuous_sin.comp continuous_fst))))

private def l4CylSeg (ε_u : ℝ) (N : ℕ) (a : Fin N) (p₀ p₁ : ℝ × ℝ) (t : ℝ) : twoTorus × ℂ :=
  l4CylMap ε_u N a ((1 - t) * p₀.1 + t * p₁.1, (1 - t) * p₀.2 + t * p₁.2)

@[simp] private lemma l4CylSeg_zero (ε_u : ℝ) (N : ℕ) (a : Fin N) (p₀ p₁ : ℝ × ℝ) :
    l4CylSeg ε_u N a p₀ p₁ 0 = l4CylMap ε_u N a p₀ := by simp [l4CylSeg]

@[simp] private lemma l4CylSeg_one (ε_u : ℝ) (N : ℕ) (a : Fin N) (p₀ p₁ : ℝ × ℝ) :
    l4CylSeg ε_u N a p₀ p₁ 1 = l4CylMap ε_u N a p₁ := by simp [l4CylSeg]

private lemma l4CylSeg_cont (ε_u : ℝ) (N : ℕ) (a : Fin N) (p₀ p₁ : ℝ × ℝ) :
    ContinuousOn (l4CylSeg ε_u N a p₀ p₁) (Set.Icc 0 1) :=
  ((l4CylMap_cont ε_u N a).comp
    ((((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)).prodMk
      (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)))).continuousOn

private lemma l4CylSeg_split (ε_u : ℝ) (N : ℕ) (a : Fin N) {S : Set (twoTorus × ℂ)}
    {p₀ p₁ p₂ : ℝ × ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hpm : p₁ = ((1 - c) * p₀.1 + c * p₂.1, (1 - c) * p₀.2 + c * p₂.2))
    (hin : PathIn S (l4CylSeg ε_u N a p₀ p₂)) :
    PathHomIn S (l4CylSeg ε_u N a p₀ p₂)
      (pathConcat (l4CylSeg ε_u N a p₀ p₁) (l4CylSeg ε_u N a p₁ p₂)) := by
  let φ : ℝ → ℝ := fun s => c * min (2 * s) 1 + (1 - c) * max 0 (2 * s - 1)
  have hφ_c : Continuous φ := by dsimp only [φ]; fun_prop
  have hφ_m : MapsTo φ (Set.Icc 0 1) (Set.Icc 0 1) := fun s hs => by
    dsimp only [φ]; constructor
    · nlinarith [le_min (show (0 : ℝ) ≤ 2 * s by linarith [hs.1]) zero_le_one,
        le_max_left (0 : ℝ) (2 * s - 1)]
    · nlinarith [min_le_right (2 * s) 1,
        max_le zero_le_one (show 2 * s - 1 ≤ 1 by linarith [hs.2])]
  have heq : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      pathConcat (l4CylSeg ε_u N a p₀ p₁) (l4CylSeg ε_u N a p₁ p₂) s =
        l4CylSeg ε_u N a p₀ p₂ (φ s) := by
    intro s _; dsimp only [pathConcat, l4CylSeg, φ]; rw [hpm]
    split_ifs with h
    · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
      congr 1; apply Prod.ext <;> ring
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      congr 1; apply Prod.ext <;> ring
  have hcat_in : PathIn S (pathConcat (l4CylSeg ε_u N a p₀ p₁) (l4CylSeg ε_u N a p₁ p₂)) :=
    ⟨pathConcat_continuousOn (l4CylSeg_cont _ _ _ _ _) (l4CylSeg_cont _ _ _ _ _) (by simp [l4CylSeg]),
     fun s hs => by rw [heq s hs]; exact hin.2 (hφ_m hs)⟩
  exact ((PathHomIn.congr hcat_in heq).trans
    (PathHomIn.reparam hin hφ_c.continuousOn hφ_m (by simp [φ]) (by simp [φ]; norm_num))).symm

private lemma l4CylMap_mem_C {ε_u : ℝ} (N : ℕ) (a : Fin N) (α u : ℝ)
    (hu1 : -(l4ThimbleDelta ε_u N a) ≤ u) (hu2 : u ≤ l4ThimbleDelta ε_u N a)
    (hsq : (l4ThimbleSigma ε_u N a) ^ 2 ≤ u ^ 2 + (l4ThimbleRho ε_u N a * Real.sin α) ^ 2) :
    l4CylMap ε_u N a (α, u) ∈ l4ThimbleCylC ε_u N a :=
  ⟨l4ThimbleRho ε_u N a * Real.cos α, u, l4ThimbleRho ε_u N a * Real.sin α, rfl, by
    have := Real.sin_sq_add_cos_sq α; nlinarith [sq_nonneg (l4ThimbleRho ε_u N a)],
    hu1, hu2, hsq⟩

private lemma l4SinSq_ge_half {α : ℝ}
    (hα : (Real.pi / 4 ≤ α ∧ α ≤ 3 * Real.pi / 4) ∨
          (-Real.pi / 2 ≤ α ∧ α ≤ -Real.pi / 4) ∨
          (5 * Real.pi / 4 ≤ α ∧ α ≤ 3 * Real.pi / 2)) :
    (1 / 2 : ℝ) ≤ Real.sin α ^ 2 := by
  have hsq : Real.sin α ^ 2 = (1 - Real.cos (2 * α)) / 2 := by
    rw [Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq α]
  rw [hsq]
  have hc : Real.cos (2 * α) ≤ 0 := by
    rcases hα with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    · rw [← Real.cos_neg]; exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    · rw [show 2 * α = (2 * α - 2 * Real.pi) + 2 * Real.pi by ring, Real.cos_add_two_pi]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  linarith

lemma l4ThimbleSecondMeridian_eq_cyl {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N) (t : ℝ) :
    l4ThimbleSecondMeridian ε_u N a t =
      l4CylMap ε_u N a (2 * Real.pi * t, -(l4ThimbleDelta ε_u N a)) := by
  have h1 := (l4ThimbleTorus_meridian_matches_secondDisk hε N a (2 * Real.pi * t)).1
  have h2 : l4ThimbleRho ε_u N a • (circleParam t).val =
      toComplex (l4ThimbleRho ε_u N a * Real.cos (2 * Real.pi * t))
        (l4ThimbleRho ε_u N a * Real.sin (2 * Real.pi * t)) := by
    apply Complex.ext
    · rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, l4Thimble_circleParam_re, toComplex_re]
    · rw [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, l4Thimble_circleParam_im, toComplex_im]
  unfold l4ThimbleSecondMeridian l4CylMap
  rw [h2]; exact h1

private def l4BoxTop (ε_u : ℝ) (N : ℕ) (a : Fin N) (αL αR : ℝ) : ℝ → twoTorus × ℂ :=
  let s₀ := l4ThimbleScale ε_u N a
  pathConcat (l4CylSeg ε_u N a (αL, 2 * s₀) (αL, -2 * s₀))
    (pathConcat (l4CylSeg ε_u N a (αL, -2 * s₀) (αR, -2 * s₀))
      (l4CylSeg ε_u N a (αR, -2 * s₀) (αR, 2 * s₀)))

@[simp] private lemma l4BoxTop_zero (ε_u : ℝ) (N : ℕ) (a : Fin N) (αL αR : ℝ) :
    l4BoxTop ε_u N a αL αR 0 = l4CylMap ε_u N a (αL, 2 * l4ThimbleScale ε_u N a) := by
  simp [l4BoxTop]

@[simp] private lemma l4BoxTop_one (ε_u : ℝ) (N : ℕ) (a : Fin N) (αL αR : ℝ) :
    l4BoxTop ε_u N a αL αR 1 = l4CylMap ε_u N a (αR, 2 * l4ThimbleScale ε_u N a) := by
  simp [l4BoxTop]

private def l4BoxLoop (ε_u : ℝ) (N : ℕ) (a : Fin N) (αL αM αR : ℝ) : ℝ → twoTorus × ℂ :=
  let s₀ := l4ThimbleScale ε_u N a
  pathConcat (pathRev (l4CylSeg ε_u N a (αL, 2 * s₀) (αM, 2 * s₀)))
    (pathConcat (l4BoxTop ε_u N a αL αR)
      (pathRev (l4CylSeg ε_u N a (αM, 2 * s₀) (αR, 2 * s₀))))

@[simp] private lemma l4BoxLoop_zero (ε_u : ℝ) (N : ℕ) (a : Fin N) (αL αM αR : ℝ) :
    l4BoxLoop ε_u N a αL αM αR 0 = l4CylMap ε_u N a (αM, 2 * l4ThimbleScale ε_u N a) := by
  simp [l4BoxLoop]

@[simp] private lemma l4BoxLoop_one (ε_u : ℝ) (N : ℕ) (a : Fin N) (αL αM αR : ℝ) :
    l4BoxLoop ε_u N a αL αM αR 1 = l4CylMap ε_u N a (αM, 2 * l4ThimbleScale ε_u N a) := by
  simp [l4BoxLoop]

/-- Step 1: Deform `l4ThimbleSecondMeridian` inside `C_set ∪ B_set` to
`(box1 * bridge) * (box2 * bridge⁻¹)` via three 2-line `rect_slide` calls! -/
private lemma l4Thimble_step1_meridian_to_boxes
    {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N) :
    let s₀ := l4ThimbleScale ε_u N a
    let box1 := l4BoxLoop ε_u N a (-Real.pi / 4) 0 (Real.pi / 4)
    let box2 := l4BoxLoop ε_u N a (3 * Real.pi / 4) Real.pi (5 * Real.pi / 4)
    let bridge := l4CylSeg ε_u N a (0, 2 * s₀) (Real.pi, 2 * s₀)
    LoopHomIn (l4ThimbleCylC ε_u N a ∪ l4ThimbleBotB ε_u N a)
      (l4ThimbleSecondMeridian ε_u N a)
      (pathConcat (pathConcat box1 bridge) (pathConcat box2 (pathRev bridge))) := by
  intro s₀ box1 box2 bridge
  let C_set := l4ThimbleCylC ε_u N a
  let B_set := l4ThimbleBotB ε_u N a
  let seg := l4CylSeg ε_u N a
  have hs : 0 < s₀ := l4ThimbleScale_pos hε N a
  have hσ_eq : l4ThimbleSigma ε_u N a = s₀ := rfl
  have hρ_eq : l4ThimbleRho ε_u N a = 2 * s₀ := rfl
  have hδ_eq : l4ThimbleDelta ε_u N a = 4 * s₀ := rfl
  have hmem2s : ∀ α u : ℝ, (-4 * s₀ ≤ u ∧ u ≤ -2 * s₀) ∨ (2 * s₀ ≤ u ∧ u ≤ 4 * s₀) →
      l4CylMap ε_u N a (α, u) ∈ C_set := fun α u hu =>
    l4CylMap_mem_C N a α u (by rw [hδ_eq]; rcases hu with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith)
      (by rw [hδ_eq]; rcases hu with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith)
      (by rw [hσ_eq]; rcases hu with ⟨_, h⟩ | ⟨h, _⟩ <;>
        nlinarith [sq_nonneg (l4ThimbleRho ε_u N a * Real.sin α)])
  have hmemExt : ∀ α u : ℝ, -2 * s₀ ≤ u → u ≤ 2 * s₀ →
      ((Real.pi / 4 ≤ α ∧ α ≤ 3 * Real.pi / 4) ∨
       (-Real.pi / 2 ≤ α ∧ α ≤ -Real.pi / 4) ∨
       (5 * Real.pi / 4 ≤ α ∧ α ≤ 3 * Real.pi / 2)) →
      l4CylMap ε_u N a (α, u) ∈ C_set := fun α u hu1 hu2 hα =>
    l4CylMap_mem_C N a α u (by rw [hδ_eq]; linarith) (by rw [hδ_eq]; linarith) (by
      have hs2 := l4SinSq_ge_half hα
      rw [hσ_eq, mul_pow, hρ_eq]; nlinarith [sq_nonneg u])
  have h2pi_eq : ∀ u : ℝ, l4CylMap ε_u N a (3 * Real.pi / 2, u) =
      l4CylMap ε_u N a (-Real.pi / 2, u) := fun u => by
    dsimp only [l4CylMap]
    rw [show 3 * Real.pi / 2 = -Real.pi / 2 + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.sin_add_two_pi]
  -- Slide `γ_target` (`u = -δ`) cyclically to `[-π/2, 3π/2]` and down to `u = -2s₀`:
  let topAll := seg (-Real.pi / 2, -2 * s₀) (3 * Real.pi / 2, -2 * s₀)
  have hmer_top : LoopHomIn C_set (l4ThimbleSecondMeridian ε_u N a) topAll := by
    refine ⟨fun z => l4CylMap ε_u N a (2 * Real.pi * z.1 - z.2 * (Real.pi / 2),
        (1 - z.2) * (-4 * s₀) + z.2 * (-2 * s₀)),
      ((l4CylMap_cont _ _ _).comp (((continuous_const.mul continuous_fst).sub
          (continuous_snd.mul continuous_const)).prodMk
        (((continuous_const.sub continuous_snd).mul continuous_const).add
          (continuous_snd.mul continuous_const)))).continuousOn,
      fun z hz => hmem2s _ _ (Or.inl ⟨by nlinarith [hz.2.1, hz.2.2], by nlinarith [hz.2.1, hz.2.2]⟩),
      fun s _ => by
        rw [l4ThimbleSecondMeridian_eq_cyl hε, hδ_eq]
        exact congrArg (l4CylMap ε_u N a) (Prod.ext (by ring) (by ring)),
      fun s _ => by
        dsimp only [topAll, seg, l4CylSeg]
        exact congrArg (l4CylMap ε_u N a) (Prod.ext (by ring) (by ring)),
      fun t _ => by
        dsimp only [l4CylMap]
        rw [show 2 * Real.pi * 1 - t * (Real.pi / 2) =
            (2 * Real.pi * 0 - t * (Real.pi / 2)) + 2 * Real.pi by ring,
          Real.cos_add_two_pi, Real.sin_add_two_pi]⟩
  have hseg2s (α₀ α₁ u : ℝ) (hu : u = -2 * s₀ ∨ u = 2 * s₀) : PathIn C_set (seg (α₀, u) (α₁, u)) :=
    ⟨l4CylSeg_cont _ _ _ _ _, fun t _ => hmem2s _ _ (by
      have h : (1 - t) * u + t * u = u := by ring
      rw [h]; rcases hu with rfl | rfl
      · exact Or.inl ⟨by linarith, le_rfl⟩
      · exact Or.inr ⟨le_rfl, by linarith⟩)⟩
  -- Rectangle slide helper on `[α₀, α₁] × [-2s₀, 2s₀]`:
  have hrect (α₀ α₁ : ℝ) (hα : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (Real.pi / 4 ≤ (1 - t) * α₀ + t * α₁ ∧ (1 - t) * α₀ + t * α₁ ≤ 3 * Real.pi / 4) ∨
      (-Real.pi / 2 ≤ (1 - t) * α₀ + t * α₁ ∧ (1 - t) * α₀ + t * α₁ ≤ -Real.pi / 4) ∨
      (5 * Real.pi / 4 ≤ (1 - t) * α₀ + t * α₁ ∧ (1 - t) * α₀ + t * α₁ ≤ 3 * Real.pi / 2)) :
      PathHomIn C_set (seg (α₀, -2 * s₀) (α₁, -2 * s₀))
        (pathConcat (seg (α₀, -2 * s₀) (α₀, 2 * s₀))
          (pathConcat (seg (α₀, 2 * s₀) (α₁, 2 * s₀)) (seg (α₁, 2 * s₀) (α₁, -2 * s₀)))) := by
    let G : ℝ × ℝ → twoTorus × ℂ := fun z =>
      l4CylMap ε_u N a ((1 - z.1) * α₀ + z.1 * α₁, (1 - z.2) * (-2 * s₀) + z.2 * (2 * s₀))
    have hG := PathHomIn.rect_slide (S := C_set) (G := G)
      ((l4CylMap_cont _ _ _).comp
        ((((continuous_const.sub continuous_fst).mul continuous_const).add
            (continuous_fst.mul continuous_const)).prodMk
          (((continuous_const.sub continuous_snd).mul continuous_const).add
            (continuous_snd.mul continuous_const)))).continuousOn
      (fun z hz => hmemExt _ _ (by nlinarith [hz.2.1, hz.2.2]) (by nlinarith [hz.2.1, hz.2.2]) (hα z.1 hz.1))
    convert hG using 1
    · funext s; dsimp only [G, seg, l4CylSeg]; congr 1; apply Prod.ext <;> ring
    · funext s; dsimp only [G, seg, l4CylSeg, pathConcat, pathRev]
      split_ifs <;> (congr 1; apply Prod.ext <;> ring)
  -- Split `topAll` at `-π/4, π/4, 3π/4, 5π/4`:
  let e1T := seg (-Real.pi / 2, -2 * s₀) (-Real.pi / 4, -2 * s₀)
  let t1T := seg (-Real.pi / 4, -2 * s₀) (Real.pi / 4, -2 * s₀)
  let e2T := seg (Real.pi / 4, -2 * s₀) (3 * Real.pi / 4, -2 * s₀)
  let t2T := seg (3 * Real.pi / 4, -2 * s₀) (5 * Real.pi / 4, -2 * s₀)
  let e3T := seg (5 * Real.pi / 4, -2 * s₀) (3 * Real.pi / 2, -2 * s₀)
  have hsp_top : PathHomIn C_set topAll
      (pathConcat e1T (pathConcat t1T (pathConcat e2T (pathConcat t2T e3T)))) := by
    have s1 := l4CylSeg_split ε_u N a (c := 1 / 8) (by norm_num) (by norm_num)
      (p₀ := (-Real.pi / 2, -2 * s₀)) (p₁ := (-Real.pi / 4, -2 * s₀)) (p₂ := (3 * Real.pi / 2, -2 * s₀))
      (by apply Prod.ext <;> ring) (hseg2s _ _ _ (Or.inl rfl))
    have s2 := l4CylSeg_split ε_u N a (c := 2 / 7) (by norm_num) (by norm_num)
      (p₀ := (-Real.pi / 4, -2 * s₀)) (p₁ := (Real.pi / 4, -2 * s₀)) (p₂ := (3 * Real.pi / 2, -2 * s₀))
      (by apply Prod.ext <;> ring) (hseg2s _ _ _ (Or.inl rfl))
    have s3 := l4CylSeg_split ε_u N a (c := 2 / 5) (by norm_num) (by norm_num)
      (p₀ := (Real.pi / 4, -2 * s₀)) (p₁ := (3 * Real.pi / 4, -2 * s₀)) (p₂ := (3 * Real.pi / 2, -2 * s₀))
      (by apply Prod.ext <;> ring) (hseg2s _ _ _ (Or.inl rfl))
    have s4 := l4CylSeg_split ε_u N a (c := 2 / 3) (by norm_num) (by norm_num)
      (p₀ := (3 * Real.pi / 4, -2 * s₀)) (p₁ := (5 * Real.pi / 4, -2 * s₀)) (p₂ := (3 * Real.pi / 2, -2 * s₀))
      (by apply Prod.ext <;> ring) (hseg2s _ _ _ (Or.inl rfl))
    exact s1.trans ((PathHomIn.refl (hseg2s _ _ _ (Or.inl rfl))).concat
      (s2.trans ((PathHomIn.refl (hseg2s _ _ _ (Or.inl rfl))).concat
        (s3.trans ((PathHomIn.refl (hseg2s _ _ _ (Or.inl rfl))).concat s4 (by simp [seg])))
        (by simp [seg]))) (by simp [seg]))
  let w0 := seg (-Real.pi / 2, -2 * s₀) (-Real.pi / 2, 2 * s₀)
  let w1 := seg (-Real.pi / 4, 2 * s₀) (-Real.pi / 4, -2 * s₀)
  let w2 := seg (Real.pi / 4, -2 * s₀) (Real.pi / 4, 2 * s₀)
  let w3 := seg (3 * Real.pi / 4, 2 * s₀) (3 * Real.pi / 4, -2 * s₀)
  let w4 := seg (5 * Real.pi / 4, -2 * s₀) (5 * Real.pi / 4, 2 * s₀)
  let w5 := seg (3 * Real.pi / 2, 2 * s₀) (3 * Real.pi / 2, -2 * s₀)
  let leftExt := seg (-Real.pi / 2, 2 * s₀) (-Real.pi / 4, 2 * s₀)
  let midExt := seg (Real.pi / 4, 2 * s₀) (3 * Real.pi / 4, 2 * s₀)
  let rightExt := seg (5 * Real.pi / 4, 2 * s₀) (3 * Real.pi / 2, 2 * s₀)
  let top1 := l4BoxTop ε_u N a (-Real.pi / 4) (Real.pi / 4)
  let top2 := l4BoxTop ε_u N a (3 * Real.pi / 4) (5 * Real.pi / 4)
  have hw_in (α u₀ u₁ : ℝ) (hu0 : -2 * s₀ ≤ u₀ ∧ u₀ ≤ 2 * s₀) (hu1 : -2 * s₀ ≤ u₁ ∧ u₁ ≤ 2 * s₀)
      (hα : (Real.pi / 4 ≤ α ∧ α ≤ 3 * Real.pi / 4) ∨
            (-Real.pi / 2 ≤ α ∧ α ≤ -Real.pi / 4) ∨
            (5 * Real.pi / 4 ≤ α ∧ α ≤ 3 * Real.pi / 2)) :
      PathIn C_set (seg (α, u₀) (α, u₁)) :=
    ⟨l4CylSeg_cont _ _ _ _ _, fun t ht => by
      dsimp only [seg, l4CylSeg]
      rw [show (1 - t) * α + t * α = α by ring]
      exact hmemExt α _ (by nlinarith [ht.1, ht.2, hu0.1, hu1.1])
        (by nlinarith [ht.1, ht.2, hu0.2, hu1.2]) hα⟩
  have hw0 : PathIn C_set w0 := hw_in _ _ _ ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    (Or.inr (Or.inl ⟨le_rfl, by linarith [Real.pi_pos]⟩))
  have hw1 : PathIn C_set w1 := hw_in _ _ _ ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
    (Or.inr (Or.inl ⟨by linarith [Real.pi_pos], le_rfl⟩))
  have hw2 : PathIn C_set w2 := hw_in _ _ _ ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    (Or.inl ⟨le_rfl, by linarith [Real.pi_pos]⟩)
  have hw3 : PathIn C_set w3 := hw_in _ _ _ ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
    (Or.inl ⟨by linarith [Real.pi_pos], le_rfl⟩)
  have hw4 : PathIn C_set w4 := hw_in _ _ _ ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    (Or.inr (Or.inr ⟨le_rfl, by linarith [Real.pi_pos]⟩))
  have hw5_eq : w5 = pathRev w0 := by
    funext t; dsimp only [w5, w0, pathRev, seg, l4CylSeg]
    rw [show (1 - t) * (3 * Real.pi / 2) + t * (3 * Real.pi / 2) = 3 * Real.pi / 2 by ring,
        show (1 - (1 - t)) * (-Real.pi / 2) + (1 - t) * (-Real.pi / 2) = -Real.pi / 2 by ring,
        h2pi_eq,
        show (1 - t) * (2 * s₀) + t * (-2 * s₀) = (1 - (1 - t)) * (-2 * s₀) + (1 - t) * (2 * s₀) by ring]
  have hre1 := hrect (-Real.pi / 2) (-Real.pi / 4) (fun t ht =>
    Or.inr (Or.inl ⟨by nlinarith [ht.1, ht.2, Real.pi_pos], by nlinarith [ht.1, ht.2, Real.pi_pos]⟩))
  have hre2 := hrect (Real.pi / 4) (3 * Real.pi / 4) (fun t ht =>
    Or.inl ⟨by nlinarith [ht.1, ht.2, Real.pi_pos], by nlinarith [ht.1, ht.2, Real.pi_pos]⟩)
  have hre3 := hrect (5 * Real.pi / 4) (3 * Real.pi / 2) (fun t ht =>
    Or.inr (Or.inr ⟨by nlinarith [ht.1, ht.2, Real.pi_pos], by nlinarith [ht.1, ht.2, Real.pi_pos]⟩))
  have hL : PathIn C_set leftExt := hseg2s _ _ _ (Or.inr rfl)
  have hM : PathIn C_set midExt := hseg2s _ _ _ (Or.inr rfl)
  have hR : PathIn C_set rightExt := hseg2s _ _ _ (Or.inr rfl)
  have ht1 : PathIn C_set t1T := hseg2s _ _ _ (Or.inl rfl)
  have ht2 : PathIn C_set t2T := hseg2s _ _ _ (Or.inl rfl)
  have htop1 : PathIn C_set top1 := hw1.concat (ht1.concat hw2 (by simp [t1T, seg, s₀])) (by simp [w1, seg, s₀])
  have htop2 : PathIn C_set top2 := hw3.concat (ht2.concat hw4 (by simp [t2T, seg, s₀])) (by simp [w3, seg, s₀])
  -- Helper reassociator: `(a * (b * c)) * d ~ a * (b * (c * d))`
  have rass {p q r s : ℝ → twoTorus × ℂ} (hp : PathIn C_set p) (hq : PathIn C_set q)
      (hr : PathIn C_set r) (hs_ : PathIn C_set s) (h1 : p 1 = q 0) (h2 : q 1 = r 0) (h3 : r 1 = s 0) :
      PathHomIn C_set (pathConcat (pathConcat p (pathConcat q r)) s)
        (pathConcat p (pathConcat q (pathConcat r s))) :=
    (PathHomIn.concat_assoc hp (hq.concat hr h2) hs_ (by simpa using h1) (by simpa using h3)).trans
      ((PathHomIn.refl hp).concat (PathHomIn.concat_assoc hq hr hs_ h2 h3) (by simpa using h1))
  have hL_t1 : leftExt 1 = top1 0 := by simp [leftExt, top1, seg, s₀]
  have ht1_M : top1 1 = midExt 0 := by simp [top1, midExt, seg, s₀]
  have hM_t2 : midExt 1 = top2 0 := by simp [midExt, top2, seg, s₀]
  have ht2_R : top2 1 = rightExt 0 := by simp [top2, rightExt, seg, s₀]
  have hR_w5 : rightExt 1 = w5 0 := by simp [rightExt, w5, seg]
  have hw0_L : w0 1 = leftExt 0 := by simp [w0, leftExt, seg]
  have hL_w1 : leftExt 1 = w1 0 := by simp [leftExt, w1, seg]
  have hw1_t1 : w1 1 = t1T 0 := by simp [w1, t1T, seg]
  have ht1_w2 : t1T 1 = w2 0 := by simp [t1T, w2, seg]
  have hw2_M : w2 1 = midExt 0 := by simp [w2, midExt, seg]
  have hM_w3 : midExt 1 = w3 0 := by simp [midExt, w3, seg]
  have hw3_t2 : w3 1 = t2T 0 := by simp [w3, t2T, seg]
  have ht2_w4 : t2T 1 = w4 0 := by simp [t2T, w4, seg]
  have hw4_R : w4 1 = rightExt 0 := by simp [w4, rightExt, seg]
  have hw5_w0 : w5 1 = w0 0 := by simp [w5, w0, seg, h2pi_eq]
  have hR_w0 : rightExt 1 = w0 1 := by simp [rightExt, w0, seg, h2pi_eq]
  let P_end := pathConcat leftExt (pathConcat top1 (pathConcat midExt (pathConcat top2 rightExt)))
  have hP_end : PathIn C_set P_end :=
    hL.concat (htop1.concat (hM.concat (htop2.concat hR ht2_R) (by simpa using hM_t2))
      (by simpa using ht1_M)) (by simpa using hL_t1)
  have htop_Pend : LoopHomIn C_set topAll P_end := by
    have hsub := hsp_top.trans (hre1.concat ((PathHomIn.refl ht1).concat
      (hre2.concat ((PathHomIn.refl ht2).concat hre3 (by simp [t2T, e3T, seg]))
        (by simp [t2T, seg])) (by simp [t1T, e2T, seg]))
      (by simp [t1T, seg]))
    have hw5' : PathIn C_set w5 := hw5_eq ▸ hw0.rev
    have hpull2 : PathHomIn C_set
        (pathConcat (pathConcat w2 (pathConcat midExt w3))
          (pathConcat t2T (pathConcat w4 (pathConcat rightExt w5))))
        (pathConcat w2 (pathConcat midExt (pathConcat top2 (pathConcat rightExt w5)))) :=
      (rass hw2 hM hw3 (ht2.concat (hw4.concat (hR.concat hw5' hR_w5) (by simpa using hw4_R))
        (by simpa using ht2_w4)) hw2_M hM_w3 (by simpa using hw3_t2)).trans
        ((PathHomIn.refl hw2).concat ((PathHomIn.refl hM).concat
          ((PathHomIn.refl hw3).concat
            (PathHomIn.concat_assoc ht2 hw4 (hR.concat hw5' hR_w5) ht2_w4 (by simpa using hw4_R)).symm
              (by simpa using hw3_t2) |>.trans
            (PathHomIn.concat_assoc hw3 (ht2.concat hw4 ht2_w4) (hR.concat hw5' hR_w5)
              (by simpa using hw3_t2) (by simpa using hw4_R)).symm)
          (by simpa using hM_w3)) (by simpa using hw2_M))
    have hpull1 : PathHomIn C_set
        (pathConcat (pathConcat w0 (pathConcat leftExt w1))
          (pathConcat t1T (pathConcat w2 (pathConcat midExt (pathConcat top2 (pathConcat rightExt w5))))))
        (pathConcat w0 (pathConcat leftExt (pathConcat top1 (pathConcat midExt (pathConcat top2 (pathConcat rightExt w5)))))) :=
      (rass hw0 hL hw1 (ht1.concat (hw2.concat (hM.concat (htop2.concat (hR.concat hw5' hR_w5)
        (by simpa using ht2_R)) (by simpa using hM_t2)) (by simpa using hw2_M)) (by simpa using ht1_w2))
        hw0_L hL_w1 (by simpa using hw1_t1)).trans
        ((PathHomIn.refl hw0).concat ((PathHomIn.refl hL).concat
          ((PathHomIn.refl hw1).concat
            (PathHomIn.concat_assoc ht1 hw2 (hM.concat (htop2.concat (hR.concat hw5' hR_w5)
              (by simpa using ht2_R)) (by simpa using hM_t2))
              ht1_w2 (by simpa using hw2_M)).symm (by simpa using hw1_t1) |>.trans
            (PathHomIn.concat_assoc hw1 (ht1.concat hw2 ht1_w2)
              (hM.concat (htop2.concat (hR.concat hw5' hR_w5) (by simpa using ht2_R)) (by simpa using hM_t2))
              (by simpa using hw1_t1) (by simpa using hw2_M)).symm)
          (by simpa using hL_w1)) (by simpa using hw0_L))
    have hpullw5 : PathHomIn C_set
        (pathConcat leftExt (pathConcat top1 (pathConcat midExt (pathConcat top2 (pathConcat rightExt w5)))))
        (pathConcat P_end w5) := by
      have a1 := (PathHomIn.concat_assoc htop2 hR hw5' ht2_R hR_w5).symm
      have a2 := ((PathHomIn.refl hM).concat a1 (by simpa using hM_t2)).trans
        (PathHomIn.concat_assoc hM (htop2.concat hR ht2_R) hw5' (by simpa using hM_t2) (by simpa using hR_w5)).symm
      have a3 := ((PathHomIn.refl htop1).concat a2 (by simpa using ht1_M)).trans
        (PathHomIn.concat_assoc htop1 (hM.concat (htop2.concat hR ht2_R) (by simpa using hM_t2)) hw5'
          (by simpa using ht1_M) (by simpa using hR_w5)).symm
      exact ((PathHomIn.refl hL).concat a3 (by simpa using hL_t1)).trans
        (PathHomIn.concat_assoc hL (htop1.concat (hM.concat (htop2.concat hR ht2_R) (by simpa using hM_t2))
          (by simpa using ht1_M)) hw5' (by simpa using hL_t1) (by simpa using hR_w5)).symm
    have hconj := hsub.trans (((PathHomIn.refl (hw0.concat (hL.concat hw1 hL_w1) (by simpa using hw0_L))).concat
        ((PathHomIn.refl ht1).concat hpull2 (by simpa using ht1_w2)) (by simpa using hw1_t1)).trans
      (hpull1.trans ((PathHomIn.refl hw0).concat hpullw5 (by simpa using hw0_L))))
    have hloop_top : topAll 0 = topAll 1 := by simp [topAll, seg, h2pi_eq]
    have hcyc := LoopHomIn.cycle hw0 (hP_end.concat hw5' (by simpa [P_end] using hR_w5))
      (by simpa [P_end] using hw0_L) (by simpa using hw5_w0)
    have hcan : PathHomIn C_set (pathConcat (pathConcat P_end w5) w0) P_end := by
      rw [hw5_eq]
      refine (PathHomIn.concat_assoc hP_end hw0.rev hw0 (by simpa [P_end] using hR_w0) (by simp)).trans ?_
      refine ((PathHomIn.refl hP_end).concat (PathHomIn.cancel_left hw0)
        (by simpa [P_end] using hR_w0)).trans ?_
      have he : w0 1 = P_end 1 := by simpa [P_end] using hR_w0.symm
      rw [he]; exact PathHomIn.concat_const_right hP_end
    exact (hconj.toLoopHomIn hloop_top).trans (hcyc.trans (hcan.toLoopHomIn (by
      simp [P_end, hw0_L])))
  -- Insert `bot1L * bot1L⁻¹`, `bot1R⁻¹ * bot1R`, `bot2L * bot2L⁻¹`, `bot2R⁻¹ * bot2R` to form `box1, box2`:
  let bot1L := seg (-Real.pi / 4, 2 * s₀) (0, 2 * s₀)
  let bot1R := seg (0, 2 * s₀) (Real.pi / 4, 2 * s₀)
  let bot2L := seg (3 * Real.pi / 4, 2 * s₀) (Real.pi, 2 * s₀)
  let bot2R := seg (Real.pi, 2 * s₀) (5 * Real.pi / 4, 2 * s₀)
  have hb1L : PathIn C_set bot1L := hseg2s _ _ _ (Or.inr rfl)
  have hb1R : PathIn C_set bot1R := hseg2s _ _ _ (Or.inr rfl)
  have hb2L : PathIn C_set bot2L := hseg2s _ _ _ (Or.inr rfl)
  have hb2R : PathIn C_set bot2R := hseg2s _ _ _ (Or.inr rfl)
  have hb1L_t1 : bot1L 0 = top1 0 := by simp [bot1L, top1, seg, s₀]
  have ht1_b1R : top1 1 = bot1R 1 := by simp [top1, bot1R, seg, s₀]
  have hb2L_t2 : bot2L 0 = top2 0 := by simp [bot2L, top2, seg, s₀]
  have ht2_b2R : top2 1 = bot2R 1 := by simp [top2, bot2R, seg, s₀]
  have hL_b1L : leftExt 1 = bot1L 0 := by simp [leftExt, bot1L, seg]
  have hb1L_bx1 : bot1L 1 = box1 0 := by simp [bot1L, box1, seg, s₀]
  have hbx1_b1R : box1 1 = bot1R 0 := by simp [box1, bot1R, seg, s₀]
  have hb1R_M : bot1R 1 = midExt 0 := by simp [bot1R, midExt, seg]
  have hM_b2L : midExt 1 = bot2L 0 := by simp [midExt, bot2L, seg]
  have hb2L_bx2 : bot2L 1 = box2 0 := by simp [bot2L, box2, seg, s₀]
  have hbx2_b2R : box2 1 = bot2R 0 := by simp [box2, bot2R, seg, s₀]
  have hb2R_R : bot2R 1 = rightExt 0 := by simp [bot2R, rightExt, seg]
  have hR_L : rightExt 1 = leftExt 0 := by simp [rightExt, leftExt, seg, h2pi_eq]
  have hbox1 : PathIn C_set box1 :=
    hb1L.rev.concat (htop1.concat hb1R.rev (by simp [top1])) (by simp [bot1L, seg, s₀])
  have hbox2 : PathIn C_set box2 :=
    hb2L.rev.concat (htop2.concat hb2R.rev (by simp [top2])) (by simp [bot2L, seg, s₀])
  have hins {bL t bR : ℝ → twoTorus × ℂ} (hbL_ : PathIn C_set bL) (ht_ : PathIn C_set t)
      (hbR_ : PathIn C_set bR) (h1 : bL 0 = t 0) (h2 : t 1 = bR 1) :
      PathHomIn C_set t (pathConcat bL (pathConcat (pathConcat (pathRev bL) (pathConcat t (pathRev bR))) bR)) := by
    have ha : PathHomIn C_set t (pathConcat (pathConcat bL (pathRev bL)) t) := by
      have hc := (PathHomIn.concat_const_left ht_).symm
      rw [← h1] at hc
      exact hc.trans (((PathHomIn.cancel_right hbL_).symm).concat (PathHomIn.refl ht_) h1)
    have hb := ha.trans (PathHomIn.concat_assoc hbL_ hbL_.rev ht_ (by simp) (by simpa using h1))
    have hc : PathHomIn C_set (pathConcat (pathRev bL) t)
        (pathConcat (pathConcat (pathRev bL) (pathConcat t (pathRev bR))) bR) := by
      have hcr := (PathHomIn.concat_const_right (hbL_.rev.concat ht_ (by simpa using h1))).symm
      have h2' : pathConcat (pathRev bL) t 1 = pathRev bR 0 := by simpa using h2
      rw [h2'] at hcr
      have h1' := hcr.trans
        ((PathHomIn.refl (hbL_.rev.concat ht_ (by simpa using h1))).concat
          (PathHomIn.cancel_right hbR_.rev).symm h2')
      rw [pathRev_pathRev] at h1'
      exact h1'.trans ((PathHomIn.concat_assoc (hbL_.rev.concat ht_ (by simpa using h1)) hbR_.rev hbR_
        (by simpa using h2) (by simp)).symm.trans
        ((PathHomIn.concat_assoc hbL_.rev ht_ hbR_.rev (by simpa using h1) (by simpa using h2)).concat
          (PathHomIn.refl hbR_) (by simp)))
    exact hb.trans ((PathHomIn.refl hbL_).concat hc (by simp))
  have hbr_eq : PathHomIn C_set (pathConcat bot1R (pathConcat midExt bot2L)) bridge := by
    have s1 := l4CylSeg_split ε_u N a (c := 1 / 4) (by norm_num) (by norm_num)
      (p₀ := (0, 2 * s₀)) (p₁ := (Real.pi / 4, 2 * s₀)) (p₂ := (Real.pi, 2 * s₀))
      (by apply Prod.ext <;> ring) (hseg2s _ _ _ (Or.inr rfl))
    have s2 := l4CylSeg_split ε_u N a (c := 2 / 3) (by norm_num) (by norm_num)
      (p₀ := (Real.pi / 4, 2 * s₀)) (p₁ := (3 * Real.pi / 4, 2 * s₀)) (p₂ := (Real.pi, 2 * s₀))
      (by apply Prod.ext <;> ring) (hseg2s _ _ _ (Or.inr rfl))
    exact (s1.trans ((PathHomIn.refl hb1R).concat s2 (by simp [bot1R, seg]))).symm
  let outer := seg (Real.pi, 2 * s₀) (2 * Real.pi, 2 * s₀)
  have hout : PathIn C_set outer := hseg2s _ _ _ (Or.inr rfl)
  have hbr_in : PathIn C_set bridge := hseg2s _ _ _ (Or.inr rfl)
  have hout_eq : PathHomIn C_set (pathConcat bot2R (pathConcat rightExt (pathConcat leftExt bot1L))) outer := by
    have hL' : leftExt = seg (3 * Real.pi / 2, 2 * s₀) (7 * Real.pi / 4, 2 * s₀) := by
      funext t; dsimp only [leftExt, seg, l4CylSeg, l4CylMap]
      rw [show (1 - t) * (3 * Real.pi / 2) + t * (7 * Real.pi / 4) =
          ((1 - t) * (-Real.pi / 2) + t * (-Real.pi / 4)) + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hb1L' : bot1L = seg (7 * Real.pi / 4, 2 * s₀) (2 * Real.pi, 2 * s₀) := by
      funext t; dsimp only [bot1L, seg, l4CylSeg, l4CylMap]
      rw [show (1 - t) * (7 * Real.pi / 4) + t * (2 * Real.pi) =
          ((1 - t) * (-Real.pi / 4) + t * 0) + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.sin_add_two_pi]
    rw [hL', hb1L']
    have s1 := l4CylSeg_split ε_u N a (c := 1 / 4) (by norm_num) (by norm_num)
      (p₀ := (Real.pi, 2 * s₀)) (p₁ := (5 * Real.pi / 4, 2 * s₀)) (p₂ := (2 * Real.pi, 2 * s₀))
      (by apply Prod.ext <;> ring) hout
    have s2 := l4CylSeg_split ε_u N a (c := 1 / 3) (by norm_num) (by norm_num)
      (p₀ := (5 * Real.pi / 4, 2 * s₀)) (p₁ := (3 * Real.pi / 2, 2 * s₀)) (p₂ := (2 * Real.pi, 2 * s₀))
      (by apply Prod.ext <;> ring) (hseg2s _ _ _ (Or.inr rfl))
    have s3 := l4CylSeg_split ε_u N a (c := 1 / 2) (by norm_num) (by norm_num)
      (p₀ := (3 * Real.pi / 2, 2 * s₀)) (p₁ := (7 * Real.pi / 4, 2 * s₀)) (p₂ := (2 * Real.pi, 2 * s₀))
      (by apply Prod.ext <;> ring) (hseg2s _ _ _ (Or.inr rfl))
    exact (s1.trans ((PathHomIn.refl hb2R).concat
      (s2.trans ((PathHomIn.refl hR).concat s3 (by simp [rightExt, seg])))
      (by simp [bot2R, seg]))).symm
  have hPend_boxes : LoopHomIn C_set P_end
      (pathConcat (pathConcat box1 bridge) (pathConcat box2 outer)) := by
    let brRaw := pathConcat bot1R (pathConcat midExt bot2L)
    have hbrRaw : PathIn C_set brRaw := hb1R.concat (hM.concat hb2L hM_b2L) (by simpa using hb1R_M)
    have hbx1_brR : box1 1 = brRaw 0 := by simpa [brRaw] using hbx1_b1R
    have hbrR_bx2 : brRaw 1 = box2 0 := by simpa [brRaw] using hb2L_bx2
    have hbx2_out : box2 1 = outer 0 := by simp [box2, outer, seg, s₀]
    have hbx2_tail : PathIn C_set (pathConcat box2 (pathConcat bot2R rightExt)) :=
      hbox2.concat (hb2R.concat hR hb2R_R) (by simpa using hbx2_b2R)
    have ht1_ins := hins hb1L htop1 hb1R hb1L_t1 ht1_b1R
    have ht2_ins := hins hb2L htop2 hb2R hb2L_t2 ht2_b2R
    have htail : PathHomIn C_set
        (pathConcat midExt (pathConcat top2 rightExt))
        (pathConcat (pathConcat midExt bot2L) (pathConcat box2 (pathConcat bot2R rightExt))) :=
      ((PathHomIn.refl hM).concat
        ((ht2_ins.concat (PathHomIn.refl hR) ht2_R).trans
          (rass hb2L hbox2 hb2R hR hb2L_bx2 hbx2_b2R hb2R_R)) (by simpa using hM_t2)).trans
        (PathHomIn.concat_assoc hM hb2L hbx2_tail hM_b2L (by simpa using hb2L_bx2)).symm
    have hmid : PathHomIn C_set
        (pathConcat top1 (pathConcat midExt (pathConcat top2 rightExt)))
        (pathConcat bot1L (pathConcat (pathConcat box1 brRaw) (pathConcat box2 (pathConcat bot2R rightExt)))) :=
      (ht1_ins.concat htail (by simpa using ht1_M)).trans
        ((rass hb1L hbox1 hb1R ((hM.concat hb2L hM_b2L).concat hbx2_tail (by simpa using hb2L_bx2))
          hb1L_bx1 hbx1_b1R (by simpa using hb1R_M)).trans
          ((PathHomIn.refl hb1L).concat
            (((PathHomIn.refl hbox1).concat
              (PathHomIn.concat_assoc hb1R (hM.concat hb2L hM_b2L) hbx2_tail
                (by simpa using hb1R_M) (by simpa using hb2L_bx2)).symm
              (by simpa using hbx1_b1R)).trans
              (PathHomIn.concat_assoc hbox1 hbrRaw hbx2_tail
                hbx1_brR (by simpa using hbrR_bx2)).symm)
            (by simpa using hb1L_bx1)))
    have hhead : PathHomIn C_set P_end
        (pathConcat (pathConcat leftExt bot1L)
          (pathConcat (pathConcat box1 brRaw) (pathConcat box2 (pathConcat bot2R rightExt)))) :=
      ((PathHomIn.refl hL).concat hmid (by simpa using hL_t1)).trans
        (PathHomIn.concat_assoc hL hb1L
          ((hbox1.concat hbrRaw hbx1_brR).concat hbx2_tail (by simpa using hbrR_bx2))
          hL_b1L (by simpa using hb1L_bx1)).symm
    have hcyc := LoopHomIn.cycle (hL.concat hb1L hL_b1L)
      ((hbox1.concat hbrRaw hbx1_brR).concat hbx2_tail (by simpa using hbrR_bx2))
      (by simpa using hb1L_bx1) (by simpa using hR_L)
    have hfin := rass (hbox1.concat hbrRaw hbx1_brR) hbox2
      (hb2R.concat hR hb2R_R) (hL.concat hb1L hL_b1L)
      (by simpa using hbrR_bx2) (by simpa using hbx2_b2R) (by simpa using hR_L)
    have hfin2 := hfin.trans ((PathHomIn.refl (hbox1.concat hbrRaw hbx1_brR)).concat
      ((PathHomIn.refl hbox2).concat
        ((PathHomIn.concat_assoc hb2R hR (hL.concat hb1L hL_b1L) hb2R_R (by simpa using hR_L)).trans hout_eq)
        (by simpa using hbx2_b2R)) (by simpa using hbrR_bx2))
    have hfin3 := hfin2.trans (((PathHomIn.refl hbox1).concat hbr_eq hbx1_brR).concat
      (PathHomIn.refl (hbox2.concat hout hbx2_out)) (by simpa using hb2L_bx2))
    exact (hhead.toLoopHomIn (by simpa [P_end] using hR_L.symm)).trans
      (hcyc.trans (hfin3.toLoopHomIn (by simpa using hb1L_bx1.symm)))
  -- Contract `bridge * outer ~ seg (0, 2s₀) (2π, 2s₀)` down `C_set` to `u = δ` and across `B_set`:
  have hout_rev : PathHomIn (C_set ∪ B_set) outer (pathRev bridge) := by
    have hbo_full : PathHomIn C_set (pathConcat bridge outer) (seg (0, 2 * s₀) (2 * Real.pi, 2 * s₀)) :=
      (l4CylSeg_split ε_u N a (c := 1 / 2) (by norm_num) (by norm_num)
        (p₀ := (0, 2 * s₀)) (p₁ := (Real.pi, 2 * s₀)) (p₂ := (2 * Real.pi, 2 * s₀))
        (by apply Prod.ext <;> ring) (hseg2s _ _ _ (Or.inr rfl))).symm
    let G_d : ℝ × ℝ → twoTorus × ℂ := fun z =>
      l4CylMap ε_u N a (2 * Real.pi * z.1, (1 - z.2) * (2 * s₀) + z.2 * (4 * s₀))
    have hGd_cont : ContinuousOn G_d (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      ((l4CylMap_cont _ _ _).comp ((continuous_const.mul continuous_fst).prodMk
        (((continuous_const.sub continuous_snd).mul continuous_const).add
          (continuous_snd.mul continuous_const)))).continuousOn
    have hslide := PathHomIn.conj_slide (S := C_set ∪ B_set) (G := G_d) hGd_cont
      (fun z hz => Or.inl (hmem2s _ _ (Or.inr ⟨by nlinarith [hz.2.1, hz.2.2], by nlinarith [hz.2.1, hz.2.2]⟩)))
      (fun t _ => by dsimp only [G_d, l4CylMap]; rw [mul_zero, mul_one, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero])
    let s0 : ℝ → twoTorus × ℂ := fun t => G_d (0, t)
    have hs0_in : PathIn (C_set ∪ B_set) s0 :=
      ⟨hGd_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun t ht => ⟨⟨le_rfl, zero_le_one⟩, ht⟩),
       fun t ht => Or.inl (hmem2s _ _ (Or.inr ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩))⟩
    have hB_null : PathHomIn (C_set ∪ B_set) (fun s => G_d (s, 1)) (fun _ => l4CylMap ε_u N a (0, 4 * s₀)) := by
      let ρ := l4ThimbleRho ε_u N a
      refine ⟨fun z => ((circleParam ((1 - z.2) * (ρ * Real.cos (2 * Real.pi * z.1)) + z.2 * ρ),
            circleParam (l4ThimblePhi N a)), toComplex (4 * s₀) ((1 - z.2) * (ρ * Real.sin (2 * Real.pi * z.1)))),
        (((continuous_circleParam.comp (((continuous_const.sub continuous_snd).mul
            (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_fst)))).add
            (continuous_snd.mul continuous_const))).prodMk continuous_const).prodMk
          (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk
            ((continuous_const.sub continuous_snd).mul
              (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_fst))))))).continuousOn,
        fun z hz => Or.inr ⟨_, _, rfl, by
          have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * z.1)
          have hcl := Real.cos_le_one (2 * Real.pi * z.1)
          have hc : ((1 - z.2) * (ρ * Real.cos (2 * Real.pi * z.1)) + z.2 * ρ) ^ 2 +
              ((1 - z.2) * (ρ * Real.sin (2 * Real.pi * z.1))) ^ 2 =
              ρ ^ 2 * ((1 - z.2) ^ 2 * (Real.sin (2 * Real.pi * z.1) ^ 2 + Real.cos (2 * Real.pi * z.1) ^ 2) +
                z.2 ^ 2 + 2 * z.2 * (1 - z.2) * Real.cos (2 * Real.pi * z.1)) := by ring
          change ((1 - z.2) * (ρ * Real.cos (2 * Real.pi * z.1)) + z.2 * ρ) ^ 2 +
              ((1 - z.2) * (ρ * Real.sin (2 * Real.pi * z.1))) ^ 2 ≤ ρ ^ 2
          rw [hc, hsc, mul_one]
          have hle1 : (1 - z.2) ^ 2 + z.2 ^ 2 + 2 * z.2 * (1 - z.2) * Real.cos (2 * Real.pi * z.1) ≤ 1 := by
            have h2nn : 0 ≤ 2 * z.2 * (1 - z.2) := by
              have : 0 ≤ 1 - z.2 := by linarith [hz.2.2]
              nlinarith [hz.2.1]
            have hcm : 2 * z.2 * (1 - z.2) * Real.cos (2 * Real.pi * z.1) ≤ 2 * z.2 * (1 - z.2) :=
              mul_le_of_le_one_right h2nn hcl
            nlinarith
          nlinarith [sq_nonneg ρ]⟩,
        fun s _ => by dsimp only [G_d, l4CylMap, ρ]; norm_num,
        fun s _ => by dsimp only [l4CylMap, ρ]; norm_num,
        fun t _ => by
          dsimp only [G_d, l4CylMap, ρ]
          exact Prod.ext (Prod.ext (congrArg circleParam (by rw [mul_zero, Real.cos_zero]; ring)) rfl)
            (congrArg₂ toComplex (by ring) (by rw [mul_zero, Real.sin_zero]; ring)),
        fun t _ => by
          dsimp only [G_d, l4CylMap, ρ]
          exact Prod.ext (Prod.ext (congrArg circleParam (by rw [mul_one, Real.cos_two_pi]; ring)) rfl)
            (congrArg₂ toComplex (by ring) (by rw [mul_one, Real.sin_two_pi]; ring))⟩
    have hbo_null : PathHomIn (C_set ∪ B_set) (pathConcat bridge outer)
        (fun _ => l4CylMap ε_u N a (0, 2 * s₀)) := by
      have hg0 : (fun s => G_d (s, 0)) = seg (0, 2 * s₀) (2 * Real.pi, 2 * s₀) := by
        funext s; dsimp only [G_d, seg, l4CylSeg]
        exact congrArg (l4CylMap ε_u N a) (Prod.ext (by ring) (by ring))
      have hm : PathHomIn (C_set ∪ B_set) (pathConcat (fun s => G_d (s, 1)) (pathRev s0)) (pathRev s0) :=
        (hB_null.concat (PathHomIn.refl hs0_in.rev) (by simp [G_d, s0, l4CylMap])).trans
          (by simpa [s0, G_d] using PathHomIn.concat_const_left hs0_in.rev)
      exact (hbo_full.mono subset_union_left).trans (hg0 ▸ hslide.trans
        (((PathHomIn.refl hs0_in).concat hm (by simp [s0, G_d])).trans
          (by simpa [s0, G_d] using PathHomIn.cancel_right hs0_in)))
    have hbr_cb := hbr_in.mono subset_union_left
    have hout_cb := hout.mono subset_union_left
    exact (PathHomIn.concat_const_left hout_cb).symm.trans
      (((show PathHomIn (C_set ∪ B_set) (fun _ => outer 0) (pathConcat (pathRev bridge) bridge) by
          have := (PathHomIn.cancel_left hbr_cb).symm; simpa [bridge, outer, seg] using this).concat
        (PathHomIn.refl hout_cb) rfl).trans
      ((PathHomIn.concat_assoc hbr_cb.rev hbr_cb hout_cb (by simp) (by simp [bridge, outer, seg])).trans
      (((PathHomIn.refl hbr_cb.rev).concat hbo_null (by simp [bridge, seg])).trans
        (by simpa [bridge, seg] using PathHomIn.concat_const_right hbr_cb.rev))))
  exact ((hmer_top.trans (htop_Pend.trans hPend_boxes)).mono subset_union_left).trans
    ((((PathHomIn.refl (hbox1.concat hbr_in (by simp [box1, bridge, s₀]))).mono subset_union_left).concat
      ((PathHomIn.refl (hbox2.mono subset_union_left)).concat hout_rev
        (by simp [box2, outer, seg, s₀]))
      (by simp [bridge, box2, s₀])).toLoopHomIn
      (by simp [box1, outer, seg, s₀, l4CylMap]))

set_option maxHeartbeats 600000 in
/-- **Unconditional Exact Commutator Factorization (`l4Thimble_meridian_eq_commutator`)**:
Inside the embedded punctured torus `l4ThimbleTorus ε_u N a` (with NO framing twist hypothesis!),
the `.second` meridian circle `μ_a` is free-loop homotopic to the exact commutator
`(m_pos * a_σ) * (m_pos⁻¹ * a_σ⁻¹)` of the Stage-3 meridian `m_pos` and the parallel `.first`
curve `a_σ`, and `a_σ` is free-loop homotopic inside `l4ThimbleCarrier ε_u N a` to the reversed
flat `.first`-cap seam! -/
theorem l4Thimble_meridian_eq_commutator
    {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N) :
    ∃ (m_pos a_σ : ℝ → twoTorus × ℂ),
      PathIn (l4ThimbleTorus ε_u N a) m_pos ∧
      PathIn (l4ThimbleTorus ε_u N a) a_σ ∧
      m_pos 0 = l4ThimbleBasePt ε_u N a ∧ m_pos 1 = l4ThimbleBasePt ε_u N a ∧
      a_σ 0 = l4ThimbleBasePt ε_u N a ∧ a_σ 1 = l4ThimbleBasePt ε_u N a ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        (m_pos t).2.re ^ 2 + (m_pos t).2.im ^ 2 = (l4ThimbleSigma ε_u N a) ^ 2 ∧
        (m_pos t).1.2 = circleParam (l4ThimblePhi N a)) ∧
      LoopHomIn (l4ThimbleTorus ε_u N a)
        (l4ThimbleSecondMeridian ε_u N a)
        (pathConcat (pathConcat m_pos a_σ) (pathConcat (pathRev m_pos) (pathRev a_σ))) ∧
      LoopHomIn (l4ThimbleCarrier ε_u N a)
        a_σ (fun t => l4ThimbleFirstSeamLoop ε_u N a (1 - t)) := by
  let s₀ := l4ThimbleScale ε_u N a
  let σ := l4ThimbleSigma ε_u N a
  let ρ := l4ThimbleRho ε_u N a
  let δ := l4ThimbleDelta ε_u N a
  let τ := l4ThimbleTau ε_u N a
  let φ_a := l4ThimblePhi N a
  let η := l4ThimbleEta N
  have hs : 0 < s₀ := l4ThimbleScale_pos hε N a
  have hσ_eq : σ = s₀ := rfl
  have hρ_eq : ρ = 2 * s₀ := rfl
  have hδ_eq : δ = 4 * s₀ := rfl
  have hτ_eq : τ = 8 * s₀ := rfl
  have hφ_sub_pos : 0 < φ_a - η := l4ThimblePhi_sub_eta_pos N a
  have hη_pos : 0 < η := l4ThimbleEta_pos N
  have hρ_lt_q : ρ < 1 / 4 := by
    have h1 := l4ThimbleScale_le_div16 hε N a
    linarith [min_le_right ε_u (1 / 4 : ℝ), hρ_eq]
  let A_set := l4ThimbleTubeA ε_u N a
  let C_set := l4ThimbleCylC ε_u N a
  let B_set := l4ThimbleBotB ε_u N a
  let T_set := l4ThimbleTorus ε_u N a
  let Ann1_set := l4ThimbleAnn1 ε_u N a
  let Ann2_set := l4ThimbleAnn2 ε_u N a
  let Car_set := l4ThimbleCarrier ε_u N a
  have hA_T : A_set ⊆ T_set := fun _ h => Or.inl (Or.inl h)
  have hC_T : C_set ⊆ T_set := fun _ h => Or.inl (Or.inr h)
  have hCB_T : C_set ∪ B_set ⊆ T_set := union_subset hC_T (fun _ h => Or.inr h)
  have hT_Car : T_set ⊆ Car_set := fun _ h => Or.inl (Or.inl h)
  have hA1_Car : Ann1_set ⊆ Car_set := fun _ h => Or.inl (Or.inr h)
  have hA2_Car : Ann2_set ⊆ Car_set := fun _ h => Or.inr h
  let seg := l4CylSeg ε_u N a
  let bot1L := seg (-Real.pi / 4, 2 * s₀) (0, 2 * s₀)
  let bot1R := seg (0, 2 * s₀) (Real.pi / 4, 2 * s₀)
  let top1 := l4BoxTop ε_u N a (-Real.pi / 4) (Real.pi / 4)
  let box1 := l4BoxLoop ε_u N a (-Real.pi / 4) 0 (Real.pi / 4)
  let box2 := l4BoxLoop ε_u N a (3 * Real.pi / 4) Real.pi (5 * Real.pi / 4)
  let bridge := seg (0, 2 * s₀) (Real.pi, 2 * s₀)
  let box1_rev := pathConcat bot1R (pathConcat (pathRev top1) bot1L)
  let C_pos : Set (twoTorus × ℂ) :=
    {q | 2 * s₀ ^ 2 ≤ q.2.re ^ 2 + q.2.im ^ 2 ∧ |q.2.re| ≤ 2 * s₀ ∧ q.2.im ^ 2 ≤ 2 * s₀ ^ 2}
  let uvNorm (w : ℂ) : ℝ := Real.sqrt (w.re ^ 2 + w.im ^ 2)
  let radScale (w : ℂ) (lam : ℝ) : ℝ := (1 - lam) + lam * (σ / uvNorm w)
  let proj (sgn : Bool) (lam : ℝ) (q : twoTorus × ℂ) : twoTorus × ℂ :=
    let sc := radScale q.2 lam
    let rt := Real.sqrt (ρ ^ 2 - (sc * q.2.im) ^ 2)
    ((circleParam (if sgn then rt else -rt), circleParam φ_a),
      toComplex (sc * q.2.re) (sc * q.2.im))
  have hproj_mem : ∀ sgn lam q, lam ∈ Set.Icc (0 : ℝ) 1 → q ∈ C_pos → proj sgn lam q ∈ C_set := by
    intro sgn lam q hlam ⟨hlb, hre, him⟩
    have hr_pos : 0 < uvNorm q.2 := Real.sqrt_pos.mpr (by nlinarith)
    have hr_ge : σ ≤ uvNorm q.2 :=
      hσ_eq ▸ (Real.le_sqrt hs.le (by nlinarith)).mpr (by nlinarith)
    have hsc_le1 : radScale q.2 lam ≤ 1 := by
      dsimp only [radScale]; nlinarith [hlam.1, hlam.2, (div_le_one hr_pos).mpr hr_ge]
    have hsc_nn : 0 ≤ radScale q.2 lam := by
      dsimp only [radScale]; nlinarith [hlam.1, hlam.2, div_nonneg (show 0 ≤ σ by linarith) hr_pos.le]
    have hsc_r_ge : σ ≤ radScale q.2 lam * uvNorm q.2 := by
      dsimp only [radScale]; rw [add_mul, mul_assoc, div_mul_cancel₀ _ hr_pos.ne']
      nlinarith [hlam.1, hlam.2]
    have him' : (radScale q.2 lam * q.2.im) ^ 2 ≤ ρ ^ 2 := by
      rw [mul_pow, hρ_eq]; nlinarith [show radScale q.2 lam ^ 2 ≤ 1 by nlinarith, sq_nonneg q.2.im]
    have hre' : |radScale q.2 lam * q.2.re| ≤ δ := by
      rw [abs_mul, abs_of_nonneg hsc_nn, hδ_eq]; nlinarith [abs_nonneg q.2.re]
    have hnorm' : σ ^ 2 ≤ (radScale q.2 lam * q.2.re) ^ 2 + (radScale q.2 lam * q.2.im) ^ 2 := by
      have hsq : (radScale q.2 lam * q.2.re) ^ 2 + (radScale q.2 lam * q.2.im) ^ 2 =
          (radScale q.2 lam * uvNorm q.2) ^ 2 := by
        dsimp only [uvNorm]
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by nlinarith)]
        ring
      rw [hsq]; nlinarith [hσ_eq]
    refine ⟨_, _, _, rfl, ?_, (abs_le.mp hre').1, (abs_le.mp hre').2, hnorm'⟩
    cases sgn <;> simp [ρ, Real.sq_sqrt (by linarith : 0 ≤ ρ ^ 2 - (radScale q.2 lam * q.2.im) ^ 2)]
  have hproj_cont (sgn : Bool) : ContinuousOn (fun p : ℝ × (twoTorus × ℂ) => proj sgn p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ C_pos) := by
    have huv : ContinuousOn (fun p : ℝ × (twoTorus × ℂ) => uvNorm p.2.2) (Set.Icc 0 1 ×ˢ C_pos) :=
      (((Complex.continuous_re.comp (continuous_snd.comp continuous_snd)).pow 2).add
        ((Complex.continuous_im.comp (continuous_snd.comp continuous_snd)).pow 2)).sqrt.continuousOn
    have hsc : ContinuousOn (fun p : ℝ × (twoTorus × ℂ) => radScale p.2.2 p.1) (Set.Icc 0 1 ×ˢ C_pos) :=
      (continuousOn_const.sub continuousOn_fst).add
        (continuousOn_fst.mul (continuousOn_const.div huv
          (fun p hp => (Real.sqrt_pos.mpr (by nlinarith [hp.2.1])).ne')))
    have hre_c := hsc.mul (Complex.continuous_re.comp (continuous_snd.comp continuous_snd)).continuousOn
    have him_c := hsc.mul (Complex.continuous_im.comp (continuous_snd.comp continuous_snd)).continuousOn
    have hrt_c : ContinuousOn
        (fun p : ℝ × (twoTorus × ℂ) => Real.sqrt (ρ ^ 2 - (radScale p.2.2 p.1 * p.2.2.im) ^ 2))
        (Set.Icc 0 1 ×ˢ C_pos) :=
      (continuousOn_const.sub (him_c.pow 2)).sqrt
    cases sgn
    · exact ((continuous_circleParam.comp_continuousOn hrt_c.neg).prodMk
        continuousOn_const).prodMk
        (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (hre_c.prodMk him_c))
    · exact ((continuous_circleParam.comp_continuousOn hrt_c).prodMk
        continuousOn_const).prodMk
        (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (hre_c.prodMk him_c))
  -- Segment-in-`C_pos` helper for `α ∈ [-π/4, π/4]`:
  have hseg_Cpos (α₀ α₁ u₀ u₁ : ℝ)
      (ha0 : -Real.pi / 4 ≤ α₀ ∧ α₀ ≤ Real.pi / 4) (ha1 : -Real.pi / 4 ≤ α₁ ∧ α₁ ≤ Real.pi / 4)
      (hu0 : |u₀| ≤ 2 * s₀) (hu1 : |u₁| ≤ 2 * s₀)
      (hlb : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        2 * s₀ ^ 2 ≤ ((1 - t) * u₀ + t * u₁) ^ 2 + (ρ * Real.sin ((1 - t) * α₀ + t * α₁)) ^ 2) :
      PathIn C_pos (seg (α₀, u₀) (α₁, u₁)) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, proj true 0 (seg (α₀, u₀) (α₁, u₁) t) = seg (α₀, u₀) (α₁, u₁) t := by
    have hpt (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        seg (α₀, u₀) (α₁, u₁) t ∈ C_pos ∧
        proj true 0 (seg (α₀, u₀) (α₁, u₁) t) = seg (α₀, u₀) (α₁, u₁) t := by
      set α := (1 - t) * α₀ + t * α₁
      have hαl : -Real.pi / 4 ≤ α := by nlinarith [ht.1, ht.2, ha0.1, ha1.1]
      have hαu : α ≤ Real.pi / 4 := by nlinarith [ht.1, ht.2, ha0.2, ha1.2]
      have hsin2 : Real.sin α ^ 2 ≤ 1 / 2 := by
        have hc := Real.cos_nonneg_of_mem_Icc ⟨(by linarith : -(Real.pi / 2) ≤ 2 * α), by linarith⟩
        rw [Real.cos_two_mul] at hc; nlinarith [Real.sin_sq_add_cos_sq α]
      have hcos_nn : 0 ≤ Real.cos α :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      refine ⟨⟨by simpa [seg, l4CylSeg, l4CylMap] using hlb t ht,
        by rw [abs_le] at hu0 hu1; simp only [seg, l4CylSeg, l4CylMap, toComplex_re, abs_le]
           exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩,
        by simp only [seg, l4CylSeg, l4CylMap, toComplex_im, mul_pow]
           change ρ ^ 2 * Real.sin α ^ 2 ≤ 2 * s₀ ^ 2
           rw [hρ_eq]; nlinarith⟩, ?_⟩
      dsimp only [proj, radScale, seg, l4CylSeg, l4CylMap]
      simp only [sub_zero, zero_mul, add_zero, one_mul, ↓reduceIte, toComplex_re, toComplex_im]
      refine Prod.ext (Prod.ext (congrArg circleParam ?_) rfl) rfl
      change Real.sqrt (ρ ^ 2 - (ρ * Real.sin α) ^ 2) = ρ * Real.cos α
      have hsc_id : ρ ^ 2 - (ρ * Real.sin α) ^ 2 = (ρ * Real.cos α) ^ 2 := by
        linear_combination -ρ ^ 2 * Real.sin_sq_add_cos_sq α
      rw [hsc_id, Real.sqrt_sq (mul_nonneg (by linarith only [hs, hρ_eq]) hcos_nn)]
    exact ⟨⟨l4CylSeg_cont _ _ _ _ _, fun t ht => (hpt t ht).1⟩, fun t ht => (hpt t ht).2⟩
  have hb1L_p := hseg_Cpos (-Real.pi / 4) 0 (2 * s₀) (2 * s₀)
    ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    (by rw [abs_of_pos (by linarith)]) (by rw [abs_of_pos (by linarith)])
    (fun t _ => by rw [show (1 - t) * (2 * s₀) + t * (2 * s₀) = 2 * s₀ by ring]
                   nlinarith [sq_nonneg (ρ * Real.sin ((1 - t) * (-Real.pi / 4) + t * 0))])
  have hb1R_p := hseg_Cpos 0 (Real.pi / 4) (2 * s₀) (2 * s₀)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩
    (by rw [abs_of_pos (by linarith)]) (by rw [abs_of_pos (by linarith)])
    (fun t _ => by rw [show (1 - t) * (2 * s₀) + t * (2 * s₀) = 2 * s₀ by ring]
                   nlinarith [sq_nonneg (ρ * Real.sin ((1 - t) * 0 + t * (Real.pi / 4)))])
  have hw1_p := hseg_Cpos (-Real.pi / 4) (-Real.pi / 4) (2 * s₀) (-2 * s₀)
    ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨le_rfl, by linarith [Real.pi_pos]⟩
    (by rw [abs_of_pos (by linarith)]) (by rw [abs_of_neg (by linarith)]; linarith)
    (fun t _ => by rw [show (1 - t) * (-Real.pi / 4) + t * (-Real.pi / 4) = -Real.pi / 4 by ring, mul_pow, hρ_eq]
                   have := l4SinSq_ge_half (Or.inr (Or.inl ⟨by linarith [Real.pi_pos], le_rfl⟩))
                   nlinarith [sq_nonneg ((1 - t) * (2 * s₀) + t * (-2 * s₀))])
  have ht1_p := hseg_Cpos (-Real.pi / 4) (Real.pi / 4) (-2 * s₀) (-2 * s₀)
    ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩
    (by rw [abs_of_neg (by linarith)]; linarith) (by rw [abs_of_neg (by linarith)]; linarith)
    (fun t _ => by rw [show (1 - t) * (-2 * s₀) + t * (-2 * s₀) = -2 * s₀ by ring]
                   nlinarith [sq_nonneg (ρ * Real.sin ((1 - t) * (-Real.pi / 4) + t * (Real.pi / 4)))])
  have hw2_p := hseg_Cpos (Real.pi / 4) (Real.pi / 4) (-2 * s₀) (2 * s₀)
    ⟨by linarith [Real.pi_pos], le_rfl⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩
    (by rw [abs_of_neg (by linarith)]; linarith) (by rw [abs_of_pos (by linarith)])
    (fun t _ => by rw [show (1 - t) * (Real.pi / 4) + t * (Real.pi / 4) = Real.pi / 4 by ring, mul_pow, hρ_eq]
                   have := l4SinSq_ge_half (Or.inl ⟨le_rfl, by linarith [Real.pi_pos]⟩)
                   nlinarith [sq_nonneg ((1 - t) * (-2 * s₀) + t * (2 * s₀))])
  have htop1_Cpos : PathIn C_pos top1 :=
    hw1_p.1.concat (ht1_p.1.concat hw2_p.1 (by simp [seg, s₀])) (by simp [seg, s₀])
  have hbox1_Cpos : PathIn C_pos box1 :=
    hb1L_p.1.rev.concat (htop1_Cpos.concat hb1R_p.1.rev (by simp [top1]))
      (by simp [seg, s₀])
  have hbox1_p0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, proj true 0 (box1 s) = box1 s := by
    intro s ⟨hs0, hs1⟩; dsimp only [box1, l4BoxLoop, top1, l4BoxTop, pathConcat, pathRev]; split_ifs
    · exact hb1L_p.2 _ ⟨by linarith, by linarith⟩
    · exact hw1_p.2 _ ⟨by linarith, by linarith⟩
    · exact ht1_p.2 _ ⟨by linarith, by linarith⟩
    · exact hw2_p.2 _ ⟨by linarith, by linarith⟩
    · exact hb1R_p.2 _ ⟨by linarith, by linarith⟩
  let box1_mir := pathConcat bot1R
    (pathConcat
      (pathConcat (seg (Real.pi / 4, 2 * s₀) (Real.pi / 4, -2 * s₀))
        (pathConcat (seg (Real.pi / 4, -2 * s₀) (-Real.pi / 4, -2 * s₀))
          (seg (-Real.pi / 4, -2 * s₀) (-Real.pi / 4, 2 * s₀))))
      bot1L)
  have hrseg (p q : ℝ × ℝ) : pathRev (seg p q) = seg q p := by
    funext t; dsimp only [pathRev, seg, l4CylSeg]
    exact congrArg (l4CylMap ε_u N a) (Prod.ext (by ring) (by ring))
  have hbox1_mir_Cpos : PathIn C_pos box1_mir :=
    hb1R_p.1.concat
      (((hrseg _ _ ▸ hw2_p.1.rev).concat
        ((hrseg _ _ ▸ ht1_p.1.rev).concat (hrseg _ _ ▸ hw1_p.1.rev) (by simp [seg]))
        (by simp [seg])).concat hb1L_p.1 (by simp [bot1L, seg]))
      (by simp [seg])
  have hbox1_mir_hom : PathHomIn C_pos box1_mir (pathRev box1) := by
    have hrt1 : pathRev top1 =
        pathConcat (pathConcat (seg (Real.pi / 4, 2 * s₀) (Real.pi / 4, -2 * s₀))
          (seg (Real.pi / 4, -2 * s₀) (-Real.pi / 4, -2 * s₀)))
          (seg (-Real.pi / 4, -2 * s₀) (-Real.pi / 4, 2 * s₀)) := by
      dsimp only [top1, l4BoxTop]
      rw [pathRev_pathConcat (by simp), pathRev_pathConcat (by simp)]
      exact congrArg₂ pathConcat (congrArg₂ pathConcat (hrseg _ _) (hrseg _ _)) (hrseg _ _)
    have hrb1 : pathRev box1 = pathConcat (pathConcat bot1R (pathRev top1)) bot1L := by
      dsimp only [box1, l4BoxLoop]
      rw [pathRev_pathConcat (by simp), pathRev_pathConcat (by simp), pathRev_pathRev, pathRev_pathRev]
    have ha_top : PathHomIn C_pos
        (pathConcat (seg (Real.pi / 4, 2 * s₀) (Real.pi / 4, -2 * s₀))
          (pathConcat (seg (Real.pi / 4, -2 * s₀) (-Real.pi / 4, -2 * s₀))
            (seg (-Real.pi / 4, -2 * s₀) (-Real.pi / 4, 2 * s₀)))) (pathRev top1) := by
      rw [hrt1]
      exact (PathHomIn.concat_assoc (hrseg _ _ ▸ hw2_p.1.rev) (hrseg _ _ ▸ ht1_p.1.rev)
        (hrseg _ _ ▸ hw1_p.1.rev) (by simp [seg]) (by simp [seg])).symm
    rw [hrb1]
    exact ((PathHomIn.refl hb1R_p.1).concat
      (ha_top.concat (PathHomIn.refl hb1L_p.1) (by simp [seg]))
      (by simp [seg])).trans
      (PathHomIn.concat_assoc hb1R_p.1 htop1_Cpos.rev hb1L_p.1
        (by simp [top1, seg, s₀])
        (by simp [top1, seg, s₀])).symm
  have hbox2_uv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (box2 s).2 = (box1_mir s).2 ∧ proj false 0 (box2 s) = box2 s := by
    have hpair (α₀ α₁ u₀ u₁ t : ℝ) (h0 : 3 * Real.pi / 4 ≤ α₀ ∧ α₀ ≤ 5 * Real.pi / 4)
        (h1 : 3 * Real.pi / 4 ≤ α₁ ∧ α₁ ≤ 5 * Real.pi / 4) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        (seg (α₀, u₀) (α₁, u₁) t).2 = (seg (Real.pi - α₀, u₀) (Real.pi - α₁, u₁) t).2 ∧
        proj false 0 (seg (α₀, u₀) (α₁, u₁) t) = seg (α₀, u₀) (α₁, u₁) t := by
      set α := (1 - t) * α₀ + t * α₁
      refine ⟨by dsimp only [seg, l4CylSeg, l4CylMap]
                 exact congrArg (toComplex _) (by
                   rw [show (1 - t) * (Real.pi - α₀) + t * (Real.pi - α₁) = Real.pi - α by ring,
                       Real.sin_pi_sub]), ?_⟩
      have hc : Real.cos α ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le
        (by nlinarith [ht.1, ht.2, h0.1, h1.1, Real.pi_pos])
        (by nlinarith [ht.1, ht.2, h0.2, h1.2, Real.pi_pos])
      dsimp only [proj, radScale, seg, l4CylSeg, l4CylMap]
      simp only [sub_zero, zero_mul, add_zero, one_mul, Bool.false_eq_true, ↓reduceIte,
        toComplex_re, toComplex_im]
      refine Prod.ext (Prod.ext (congrArg circleParam ?_) rfl) rfl
      change -Real.sqrt (ρ ^ 2 - (ρ * Real.sin α) ^ 2) = ρ * Real.cos α
      have hsc_id : ρ ^ 2 - (ρ * Real.sin α) ^ 2 = (-(ρ * Real.cos α)) ^ 2 := by
        linear_combination -ρ ^ 2 * Real.sin_sq_add_cos_sq α
      rw [hsc_id, Real.sqrt_sq (by nlinarith only [hs, hρ_eq, hc]), neg_neg]
    intro s ⟨hs0, hs1⟩
    have hre_b2 : box2 = pathConcat (seg (Real.pi, 2 * s₀) (3 * Real.pi / 4, 2 * s₀))
        (pathConcat (l4BoxTop ε_u N a (3 * Real.pi / 4) (5 * Real.pi / 4))
          (seg (5 * Real.pi / 4, 2 * s₀) (Real.pi, 2 * s₀))) := by
      dsimp only [box2, l4BoxLoop]; rw [hrseg, hrseg]
    rw [hre_b2]; dsimp only [l4BoxTop, box1_mir, bot1R, bot1L, pathConcat]; split_ifs
    · simpa [show Real.pi - Real.pi = 0 by ring, show Real.pi - 3 * Real.pi / 4 = Real.pi / 4 by ring] using
        hpair Real.pi (3 * Real.pi / 4) (2 * s₀) (2 * s₀) (2 * s)
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith, by linarith⟩
    · simpa [show Real.pi - 3 * Real.pi / 4 = Real.pi / 4 by ring] using
        hpair (3 * Real.pi / 4) (3 * Real.pi / 4) (2 * s₀) (-2 * s₀) _
          ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨le_rfl, by linarith [Real.pi_pos]⟩
          ⟨by linarith, by linarith⟩
    · simpa [show Real.pi - 3 * Real.pi / 4 = Real.pi / 4 by ring,
             show Real.pi - 5 * Real.pi / 4 = -Real.pi / 4 by ring] using
        hpair (3 * Real.pi / 4) (5 * Real.pi / 4) (-2 * s₀) (-2 * s₀) _
          ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩
          ⟨by linarith, by linarith⟩
    · simpa [show Real.pi - 5 * Real.pi / 4 = -Real.pi / 4 by ring] using
        hpair (5 * Real.pi / 4) (5 * Real.pi / 4) (-2 * s₀) (2 * s₀) _
          ⟨by linarith [Real.pi_pos], le_rfl⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩
          ⟨by linarith, by linarith⟩
    · simpa [show Real.pi - 5 * Real.pi / 4 = -Real.pi / 4 by ring,
             show Real.pi - Real.pi = 0 by ring] using
        hpair (5 * Real.pi / 4) Real.pi (2 * s₀) (2 * s₀) _
          ⟨by linarith [Real.pi_pos], le_rfl⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ⟨by linarith, by linarith⟩
  have hbox2_Cpos : PathIn C_pos box2 :=
    ⟨pathConcat_continuousOn (l4CylSeg_cont _ _ _ _ _ |>.comp (continuous_const.sub continuous_id).continuousOn
        (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩))
      (pathConcat_continuousOn
        (pathConcat_continuousOn (l4CylSeg_cont _ _ _ _ _)
          (pathConcat_continuousOn (l4CylSeg_cont _ _ _ _ _) (l4CylSeg_cont _ _ _ _ _) (by simp))
          (by simp))
        (l4CylSeg_cont _ _ _ _ _ |>.comp (continuous_const.sub continuous_id).continuousOn
          (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩))
        (by simp))
      (by simp),
     fun s hs => by
       change 2 * s₀ ^ 2 ≤ (box2 s).2.re ^ 2 + (box2 s).2.im ^ 2 ∧
         |(box2 s).2.re| ≤ 2 * s₀ ∧ (box2 s).2.im ^ 2 ≤ 2 * s₀ ^ 2
       rw [(hbox2_uv s hs).1]
       exact hbox1_mir_Cpos.2 hs⟩
  -- Radial projections `m_pos`, `m_neg`, `r_pos`, `r_neg`:
  let m_pos : ℝ → twoTorus × ℂ := fun s => proj true 1 (box1 s)
  let m_neg : ℝ → twoTorus × ℂ := fun s => proj false 1 (box2 s)
  let r_pos : ℝ → twoTorus × ℂ := fun lam => proj true lam (box1 0)
  let r_neg : ℝ → twoTorus × ℂ := fun lam => proj false lam (box2 0)
  have hrpos_eq (lam : ℝ) :
      r_pos lam = ((circleParam ρ, circleParam φ_a), toComplex ((1 - lam) * (2 * s₀) + lam * σ) 0) := by
    have hb0 : box1 0 = ((circleParam ρ, circleParam φ_a), toComplex (2 * s₀) 0) := by
      simp [box1, l4CylMap, s₀, ρ, φ_a]
    dsimp only [r_pos, proj, radScale, uvNorm]; rw [hb0]
    simp only [toComplex_re, toComplex_im, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, sub_zero, ↓reduceIte]
    rw [Real.sqrt_sq (by linarith), Real.sqrt_sq (by linarith)]
    exact Prod.ext rfl (congrArg (fun x => toComplex x 0) (by field_simp))
  have hrneg_eq (lam : ℝ) :
      r_neg lam = ((circleParam (-ρ), circleParam φ_a), toComplex ((1 - lam) * (2 * s₀) + lam * σ) 0) := by
    have hb0 : box2 0 = ((circleParam (-ρ), circleParam φ_a), toComplex (2 * s₀) 0) := by
      simp [box2, l4CylMap, s₀, ρ, φ_a]
    dsimp only [r_neg, proj, radScale, uvNorm]; rw [hb0]
    simp only [toComplex_re, toComplex_im, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, sub_zero, Bool.false_eq_true, ↓reduceIte]
    rw [Real.sqrt_sq (by linarith), Real.sqrt_sq (by linarith)]
    exact Prod.ext rfl (congrArg (fun x => toComplex x 0) (by field_simp))
  have hbox1_C : PathIn C_set box1 :=
    ⟨hbox1_Cpos.1, fun s hs => hbox1_p0 s hs ▸ hproj_mem true 0 (box1 s) ⟨le_rfl, zero_le_one⟩ (hbox1_Cpos.2 hs)⟩
  have hbox2_C : PathIn C_set box2 :=
    ⟨hbox2_Cpos.1, fun s hs => (hbox2_uv s hs).2 ▸ hproj_mem false 0 (box2 s) ⟨le_rfl, zero_le_one⟩ (hbox2_Cpos.2 hs)⟩
  have hbox1_slide : PathHomIn C_set box1 (pathConcat r_pos (pathConcat m_pos (pathRev r_pos))) :=
    (PathHomIn.congr hbox1_C (fun s hs => (hbox1_p0 s hs).symm)).trans
      (PathHomIn.conj_slide (G := fun z : ℝ × ℝ => proj true z.2 (box1 z.1))
        ((hproj_cont true).comp (continuousOn_snd.prodMk (hbox1_Cpos.1.comp continuousOn_fst (fun _ hz => hz.1)))
          (fun z hz => ⟨hz.2, hbox1_Cpos.2 hz.1⟩))
        (fun z hz => hproj_mem true z.2 (box1 z.1) hz.2 (hbox1_Cpos.2 hz.1))
        (fun _ _ => by simp [show box1 0 = box1 1 by simp [box1]]))
  have hbox2_slide : PathHomIn C_set box2 (pathConcat r_neg (pathConcat m_neg (pathRev r_neg))) :=
    (PathHomIn.congr hbox2_C (fun s hs => (hbox2_uv s hs).2.symm)).trans
      (PathHomIn.conj_slide (G := fun z : ℝ × ℝ => proj false z.2 (box2 z.1))
        ((hproj_cont false).comp (continuousOn_snd.prodMk (hbox2_Cpos.1.comp continuousOn_fst (fun _ hz => hz.1)))
          (fun z hz => ⟨hz.2, hbox2_Cpos.2 hz.1⟩))
        (fun z hz => hproj_mem false z.2 (box2 z.1) hz.2 (hbox2_Cpos.2 hz.1))
        (fun _ _ => by simp [show box2 0 = box2 1 by simp [box2]]))
  have hm_norm_sq : ∀ q ∈ C_pos,
      (proj true 1 q).2.re ^ 2 + (proj true 1 q).2.im ^ 2 = σ ^ 2 ∧
      (proj true 1 q).2.im ^ 2 ≤ ρ ^ 2 := by
    intro q hq
    have hr_pos : 0 < uvNorm q.2 := Real.sqrt_pos.mpr (by nlinarith [hq.1])
    dsimp only [proj, radScale]; simp only [sub_self, zero_add, one_mul, toComplex_re, toComplex_im]
    have hsq := Real.sq_sqrt (show 0 ≤ q.2.re ^ 2 + q.2.im ^ 2 by nlinarith [hq.1])
    change uvNorm q.2 ^ 2 = q.2.re ^ 2 + q.2.im ^ 2 at hsq
    have h1 : (σ / uvNorm q.2 * q.2.re) ^ 2 + (σ / uvNorm q.2 * q.2.im) ^ 2 = σ ^ 2 := by
      field_simp [hr_pos.ne']
      linear_combination σ ^ 2 * hsq.symm
    exact ⟨h1, by
      have hsq_nn : 0 ≤ (σ / uvNorm q.2 * q.2.re) ^ 2 := sq_nonneg _
      nlinarith only [h1, hσ_eq, hρ_eq, hsq_nn, hs]⟩
  -- Slide `m_neg` across `A_set` to `proj true 1 ∘ box1_mir ~ pathRev m_pos`:
  let G_tube : ℝ × ℝ → twoTorus × ℂ := fun z =>
    let w := (proj true 1 (box1_mir z.1)).2
    let rt := Real.sqrt (ρ ^ 2 - w.im ^ 2)
    ((circleParam ((1 - z.2) * (1 - rt) + z.2 * rt), circleParam φ_a), w)
  let tube_arc : ℝ → twoTorus × ℂ := fun lam => G_tube (0, lam)
  have hG_tube_cont : ContinuousOn G_tube (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    have hp1 : ContinuousOn (fun z : ℝ × ℝ => proj true 1 (box1_mir z.1)) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      (hproj_cont true).comp (continuousOn_const.prodMk (hbox1_mir_Cpos.1.comp continuousOn_fst (fun _ hz => hz.1)))
        (fun z hz => ⟨⟨zero_le_one, le_rfl⟩, hbox1_mir_Cpos.2 hz.1⟩)
    have hw : ContinuousOn (fun z : ℝ × ℝ => (proj true 1 (box1_mir z.1)).2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      continuous_snd.comp_continuousOn hp1
    have hrt : ContinuousOn
        (fun z : ℝ × ℝ => Real.sqrt (ρ ^ 2 - (proj true 1 (box1_mir z.1)).2.im ^ 2))
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      (continuousOn_const.sub ((Complex.continuous_im.comp_continuousOn hw).pow 2)).sqrt
    exact ((continuous_circleParam.comp_continuousOn
      (((continuousOn_const.sub continuousOn_snd).mul (continuousOn_const.sub hrt)).add
        (continuousOn_snd.mul hrt))).prodMk continuousOn_const).prodMk hw
  have hG_tube_mem : MapsTo G_tube (Set.Icc 0 1 ×ˢ Set.Icc 0 1) A_set := fun z hz => by
    have hnm := hm_norm_sq _ (hbox1_mir_Cpos.2 hz.1)
    have hrt_le : Real.sqrt (ρ ^ 2 - (proj true 1 (box1_mir z.1)).2.im ^ 2) ≤ ρ :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg (proj true 1 (box1_mir z.1)).2.im]⟩
    refine ⟨_, (proj true 1 (box1_mir z.1)).2.re, (proj true 1 (box1_mir z.1)).2.im,
      Prod.ext rfl (Complex.ext (by simp) (by simp)), hnm.1,
      by nlinarith [hz.2.1, hz.2.2, hρ_lt_q], by nlinarith [hz.2.1, hz.2.2, hρ_lt_q]⟩
  have hta_in : PathIn T_set tube_arc :=
    ⟨hG_tube_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨⟨le_rfl, zero_le_one⟩, ht⟩),
     fun t ht => hA_T (hG_tube_mem ⟨⟨le_rfl, zero_le_one⟩, ht⟩)⟩
  have hta_eq (lam : ℝ) : tube_arc lam =
      ((circleParam ((1 - lam) * (1 - ρ) + lam * ρ), circleParam φ_a), toComplex σ 0) := by
    have hb0 : box1_mir 0 = ((circleParam ρ, circleParam φ_a), toComplex (2 * s₀) 0) := by
      simp [box1_mir, bot1R, seg, l4CylMap, ρ, φ_a]
    dsimp only [tube_arc, G_tube, proj, radScale, uvNorm]; rw [hb0]
    simp only [sub_self, zero_add, one_mul, toComplex_re, toComplex_im, mul_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sub_zero]
    rw [Real.sqrt_sq (by linarith), Real.sqrt_sq (by linarith)]
    exact Prod.ext rfl (congrArg (fun x => toComplex x 0) (by field_simp))
  have hmneg_to_rev : PathHomIn T_set m_neg
      (pathConcat tube_arc (pathConcat (pathRev m_pos) (pathRev tube_arc))) := by
    have hmir_loop : box1_mir 0 = box1_mir 1 := by simp [box1_mir, bot1R, bot1L, seg]
    have hsl := PathHomIn.conj_slide hG_tube_cont hG_tube_mem (fun _ _ => by
      simp [G_tube, hmir_loop])
    have hmneg_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, m_neg s = G_tube (s, 0) := fun s hs => by
      dsimp only [m_neg, G_tube, proj]; rw [(hbox2_uv s hs).1]
      simp only [sub_zero, one_mul, zero_mul, add_zero, Bool.false_eq_true, ↓reduceIte, toComplex_im]
      exact Prod.ext (Prod.ext (circleParam_iff.mpr ⟨-1, by ring⟩) rfl) rfl
    have hgt1_in : PathIn C_set (fun s => G_tube (s, 1)) :=
      ⟨hG_tube_cont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun s hs => ⟨hs, ⟨zero_le_one, le_rfl⟩⟩),
       fun s hs => by
         have heq1 : G_tube (s, 1) = proj true 1 (box1_mir s) := by
           dsimp only [G_tube, proj]; simp only [sub_self, zero_mul, one_mul, zero_add, ↓reduceIte, toComplex_im]
         rw [heq1]; exact hproj_mem true 1 _ ⟨zero_le_one, le_rfl⟩ (hbox1_mir_Cpos.2 hs)⟩
    have hrev_proj : PathHomIn C_set (fun s => G_tube (s, 1)) (pathRev m_pos) := by
      have hm := hbox1_mir_hom.map (f := proj true 1)
        ((hproj_cont true).comp (continuousOn_const.prodMk continuousOn_id)
          (fun q hq => ⟨⟨zero_le_one, le_rfl⟩, hq⟩))
      refine (PathHomIn.congr hgt1_in (fun s _ => by
        dsimp only [G_tube, proj, Function.comp_apply]
        simp only [sub_self, zero_mul, one_mul, zero_add, ↓reduceIte, toComplex_im])).trans ?_
      refine hm.mono ?_
      rintro _ ⟨q, hq, rfl⟩; exact hproj_mem true 1 q ⟨zero_le_one, le_rfl⟩ hq
    have hmneg_in : PathIn T_set m_neg :=
      ⟨(hproj_cont false).comp (continuousOn_const.prodMk hbox2_Cpos.1)
          (fun s hs => ⟨⟨zero_le_one, le_rfl⟩, hbox2_Cpos.2 hs⟩),
       fun s hs => hC_T (hproj_mem false 1 (box2 s) ⟨zero_le_one, le_rfl⟩ (hbox2_Cpos.2 hs))⟩
    exact (PathHomIn.congr hmneg_in hmneg_eq).trans ((hsl.mono hA_T).trans
      ((PathHomIn.refl hta_in).concat
        ((hrev_proj.mono hC_T).concat (PathHomIn.refl hta_in.rev) (by
          simp [tube_arc, G_tube, hmir_loop]))
        (by simp [tube_arc])))
  -- Assemble `a_σ` and commutator `(m_pos * a_σ) * (m_pos⁻¹ * a_σ⁻¹)`:
  let a_σ : ℝ → twoTorus × ℂ :=
    pathConcat (pathRev r_pos) (pathConcat bridge (pathConcat r_neg tube_arc))
  have hmpos_in : PathIn T_set m_pos :=
    ⟨(hproj_cont true).comp (continuousOn_const.prodMk hbox1_Cpos.1)
        (fun s hs => ⟨⟨zero_le_one, le_rfl⟩, hbox1_Cpos.2 hs⟩),
     fun s hs => hC_T (hproj_mem true 1 (box1 s) ⟨zero_le_one, le_rfl⟩ (hbox1_Cpos.2 hs))⟩
  have hrpos_in : PathIn T_set r_pos :=
    ⟨(hproj_cont true).comp (continuousOn_id.prodMk continuousOn_const)
        (fun t ht => ⟨ht, hbox1_Cpos.2 ⟨le_rfl, zero_le_one⟩⟩),
     fun t ht => hC_T (hproj_mem true t (box1 0) ht (hbox1_Cpos.2 ⟨le_rfl, zero_le_one⟩))⟩
  have hrneg_in : PathIn T_set r_neg :=
    ⟨(hproj_cont false).comp (continuousOn_id.prodMk continuousOn_const)
        (fun t ht => ⟨ht, hbox2_Cpos.2 ⟨le_rfl, zero_le_one⟩⟩),
     fun t ht => hC_T (hproj_mem false t (box2 0) ht (hbox2_Cpos.2 ⟨le_rfl, zero_le_one⟩))⟩
  have hbr_T : PathIn T_set bridge :=
    ⟨l4CylSeg_cont _ _ _ _ _, fun t _ => hC_T (l4CylMap_mem_C N a _ _
      (by rw [hδ_eq]; nlinarith) (by rw [hδ_eq]; nlinarith)
      (by rw [hσ_eq, show (1 - t) * (2 * s₀) + t * (2 * s₀) = 2 * s₀ by ring]
          nlinarith [sq_nonneg (l4ThimbleRho ε_u N a * Real.sin ((1 - t) * 0 + t * Real.pi))]))⟩
  have hrp1 : r_pos 1 = l4ThimbleBasePt ε_u N a := by rw [hrpos_eq]; simp [l4ThimbleBasePt, ρ, φ_a, σ]
  have hrp0 : r_pos 0 = bridge 0 := by rw [hrpos_eq]; simp [bridge, seg, l4CylMap, ρ, φ_a]
  have hrn0 : r_neg 0 = bridge 1 := by rw [hrneg_eq]; simp [bridge, seg, l4CylMap, ρ, φ_a]
  have hta0 : tube_arc 0 = r_neg 1 := by
    rw [hta_eq, hrneg_eq]; simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self]
    exact Prod.ext (Prod.ext (circleParam_iff.mpr ⟨1, by ring⟩) rfl) rfl
  have hta1 : tube_arc 1 = l4ThimbleBasePt ε_u N a := by rw [hta_eq]; simp [l4ThimbleBasePt, ρ, φ_a, σ]
  have hmpos0 : m_pos 0 = l4ThimbleBasePt ε_u N a := hrp1
  have hmpos1 : m_pos 1 = l4ThimbleBasePt ε_u N a := by
    change proj true 1 (box1 1) = _
    rw [show box1 1 = box1 0 by simp [box1]]; exact hrp1
  let q_rt := pathConcat r_neg tube_arc
  let p_a := pathConcat bridge q_rt
  have hqrt : PathIn T_set q_rt := hrneg_in.concat hta_in hta0.symm
  have hpa : PathIn T_set p_a := hbr_T.concat hqrt hrn0.symm
  have ha_in : PathIn T_set a_σ := hrpos_in.rev.concat hpa (by simpa using hrp0)
  have ha0 : a_σ 0 = l4ThimbleBasePt ε_u N a := by simp [a_σ, hrp1]
  have ha1 : a_σ 1 = l4ThimbleBasePt ε_u N a := by simp [a_σ, hta1]
  have hcomm_loop : LoopHomIn T_set
      (pathConcat (pathConcat box1 bridge) (pathConcat box2 (pathRev bridge)))
      (pathConcat (pathConcat m_pos a_σ) (pathConcat (pathRev m_pos) (pathRev a_σ))) := by
    have hL : PathHomIn T_set (pathConcat box1 bridge)
        (pathConcat r_pos (pathConcat m_pos (pathConcat (pathRev r_pos) bridge))) :=
      ((hbox1_slide.mono hC_T).concat (PathHomIn.refl hbr_T)
        (by simp [box1, bridge, seg, s₀])).trans
      ((PathHomIn.concat_assoc hrpos_in (hmpos_in.concat hrpos_in.rev (by simp [hmpos1, hrp1])) hbr_T
        (by simp [hmpos0, hrp1]) (by simpa using hrp0)).trans
        ((PathHomIn.refl hrpos_in).concat
          (PathHomIn.concat_assoc hmpos_in hrpos_in.rev hbr_T (by simp [hmpos1, hrp1]) (by simpa using hrp0))
          (by simp [hmpos0, hrp1])))
    have hbox2_full : PathHomIn T_set box2
        (pathConcat q_rt (pathConcat (pathRev m_pos) (pathRev q_rt))) := by
      rw [show pathRev q_rt = pathConcat (pathRev tube_arc) (pathRev r_neg) from pathRev_pathConcat hta0.symm]
      refine ((hbox2_slide.mono hC_T).trans ((PathHomIn.refl hrneg_in).concat
        (hmneg_to_rev.concat (PathHomIn.refl hrneg_in.rev)
          (by change proj false 1 (box2 1) = r_neg 1
              rw [show box2 1 = box2 0 by simp [box2]]))
        (by rfl))).trans ?_
      refine ((PathHomIn.refl hrneg_in).concat
        ((PathHomIn.concat_assoc hta_in (hmpos_in.rev.concat hta_in.rev (by simp [hmpos0, hta1])) hrneg_in.rev
          (by simp [hta1, hmpos1]) (by simp [hta0])).trans
          ((PathHomIn.refl hta_in).concat
            (PathHomIn.concat_assoc hmpos_in.rev hta_in.rev hrneg_in.rev (by simp [hmpos0, hta1]) (by simp [hta0]))
            (by simp [hta1, hmpos1])))
        (by simp [hta0])).trans ?_
      exact (PathHomIn.concat_assoc hrneg_in hta_in
        (hmpos_in.rev.concat (hta_in.rev.concat hrneg_in.rev (by simp [hta0])) (by simp [hmpos0, hta1]))
        hta0.symm (by simp [hta1, hmpos1])).symm
    have hR : PathHomIn T_set (pathConcat box2 (pathRev bridge))
        (pathConcat q_rt (pathConcat (pathRev m_pos) (pathRev p_a))) := by
      rw [show pathRev p_a = pathConcat (pathRev q_rt) (pathRev bridge) from pathRev_pathConcat hrn0.symm]
      exact (hbox2_full.concat (PathHomIn.refl hbr_T.rev)
        (by simp [box2, bridge, seg, s₀])).trans
        ((PathHomIn.concat_assoc hqrt (hmpos_in.rev.concat hqrt.rev (by simp [q_rt, hmpos0, hta1])) hbr_T.rev
          (by simp [q_rt, hta1, hmpos1]) (by simpa [q_rt] using hrn0)).trans
          ((PathHomIn.refl hqrt).concat
            (PathHomIn.concat_assoc hmpos_in.rev hqrt.rev hbr_T.rev
              (by simp [q_rt, hmpos0, hta1]) (by simpa [q_rt] using hrn0))
            (by simp [q_rt, hta1, hmpos1])))
    have hAll : PathHomIn T_set
        (pathConcat (pathConcat box1 bridge) (pathConcat box2 (pathRev bridge)))
        (pathConcat r_pos (pathConcat (pathConcat m_pos a_σ) (pathConcat (pathRev m_pos) (pathRev p_a)))) :=
      (hL.concat hR (by simp [bridge, box2, seg, s₀])).trans
      ((PathHomIn.concat_assoc hrpos_in
          (hmpos_in.concat (hrpos_in.rev.concat hbr_T (by simpa using hrp0)) (by simp [hmpos1, hrp1]))
          (hqrt.concat (hmpos_in.rev.concat hpa.rev (by simp [p_a, q_rt, hmpos0, hta1]))
            (by simp [q_rt, hta1, hmpos1]))
          (by simp [hmpos0, hrp1]) (by simpa [q_rt] using hrn0.symm)).trans
        ((PathHomIn.refl hrpos_in).concat
          ((PathHomIn.concat_assoc
              (hmpos_in.concat (hrpos_in.rev.concat hbr_T (by simpa using hrp0)) (by simp [hmpos1, hrp1]))
              hqrt (hmpos_in.rev.concat hpa.rev (by simp [p_a, q_rt, hmpos0, hta1]))
              (by simpa [q_rt] using hrn0.symm) (by simp [q_rt, hta1, hmpos1])).symm.trans
            (((PathHomIn.concat_assoc hmpos_in (hrpos_in.rev.concat hbr_T (by simpa using hrp0)) hqrt
                (by simp [hmpos1, hrp1]) (by simpa [q_rt] using hrn0.symm)).trans
              ((PathHomIn.refl hmpos_in).concat
                (PathHomIn.concat_assoc hrpos_in.rev hbr_T hqrt (by simpa using hrp0)
                  (by simpa [q_rt] using hrn0.symm))
                (by simp [hmpos1, hrp1]))).concat
              (PathHomIn.refl _) (by simp [q_rt, hta1, hmpos1])))
          (by simp [hmpos0, hrp1])))
    have hcyc := LoopHomIn.cycle hrpos_in
      ((hmpos_in.concat ha_in (hmpos1.trans ha0.symm)).concat
        (hmpos_in.rev.concat hpa.rev (by simp [p_a, q_rt, hmpos0, hta1])) (by simp [ha1, hmpos1]))
      (by simp [hmpos0, hrp1]) (by simpa [p_a] using hrp0.symm)
    have hfin : PathHomIn T_set
        (pathConcat (pathConcat (pathConcat m_pos a_σ) (pathConcat (pathRev m_pos) (pathRev p_a))) r_pos)
        (pathConcat (pathConcat m_pos a_σ) (pathConcat (pathRev m_pos) (pathRev a_σ))) := by
      rw [show pathRev a_σ = pathConcat (pathRev p_a) r_pos by
        dsimp only [a_σ]; rw [pathRev_pathConcat (by simpa [p_a] using hrp0), pathRev_pathRev]]
      exact (PathHomIn.concat_assoc (hmpos_in.concat ha_in (hmpos1.trans ha0.symm))
          (hmpos_in.rev.concat hpa.rev (by simp [p_a, q_rt, hmpos0, hta1])) hrpos_in
          (by simp [ha1, hmpos1]) (by simpa [p_a] using hrp0.symm)).trans
        ((PathHomIn.refl _).concat
          (PathHomIn.concat_assoc hmpos_in.rev hpa.rev hrpos_in
            (by simp [p_a, q_rt, hmpos0, hta1]) (by simpa [p_a] using hrp0.symm))
          (by simp [ha1, hmpos1]))
    exact (hAll.toLoopHomIn (by simp [box1, bridge, seg, s₀])).trans
      (hcyc.trans (hfin.toLoopHomIn (by simp [hmpos0, hrp1])))
  -- Step 5: Deform `a_σ` inside `l4ThimbleCarrier` to `t ↦ l4ThimbleFirstSeamLoop (1 - t)` via ONE `rect_slide`!
  have ha_to_seam : LoopHomIn Car_set a_σ (fun t => l4ThimbleFirstSeamLoop ε_u N a (1 - t)) := by
    let G_br : ℝ × ℝ → twoTorus × ℂ := fun z =>
      ((circleParam (ρ * Real.cos (Real.pi * z.1)), circleParam φ_a),
        toComplex ((1 - z.2) * (2 * s₀) + z.2 * σ) ((1 - z.2) * (ρ * Real.sin (Real.pi * z.1))))
    have hbr_rect := PathHomIn.rect_slide (S := Ann1_set) (G := G_br)
      (((continuous_circleParam.comp (continuous_const.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_fst)))).prodMk continuous_const).prodMk
        (Complex.equivRealProdCLM.symm.continuous.comp
          ((((continuous_const.sub continuous_snd).mul continuous_const).add
              (continuous_snd.mul continuous_const)).prodMk
            ((continuous_const.sub continuous_snd).mul
              (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_fst))))))).continuousOn
      (fun z hz => ⟨_, φ_a, _, _, rfl, by linarith, le_rfl,
        by nlinarith [hz.2.1, hz.2.2, hσ_eq], by nlinarith [hz.2.1, hz.2.2, hσ_eq, hδ_eq],
        mul_nonneg (by linarith [hz.2.2]) (mul_nonneg (by linarith)
          (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hz.1.1, Real.pi_pos]) (by nlinarith [hz.1.2, Real.pi_pos]))),
        by have hsin1 := Real.sin_le_one (Real.pi * z.1)
           have h0 : 0 ≤ 1 - z.2 := by linarith [hz.2.2]
           nlinarith [hρ_eq, hτ_eq, mul_le_of_le_one_right (show 0 ≤ ρ by linarith) hsin1]⟩)
    let br_cos : ℝ → twoTorus × ℂ := fun s => ((circleParam (ρ * Real.cos (Real.pi * s)), circleParam φ_a), toComplex σ 0)
    have hbr_eq0 : (fun s => G_br (s, 0)) = bridge := by
      funext s; dsimp only [G_br, bridge, seg, l4CylSeg, l4CylMap]
      have harg : (1 - s) * 0 + s * Real.pi = Real.pi * s := by ring
      rw [harg]
      exact Prod.ext (Prod.ext (congrArg circleParam (by ring)) rfl)
        (congrArg₂ toComplex (by ring) (by ring))
    have hbr_eq1 : (fun s => G_br (s, 1)) = br_cos := by funext s; simp [G_br, br_cos]
    have hbr_l : (fun t => G_br (0, t)) = r_pos := by funext t; rw [hrpos_eq]; simp [G_br]
    have hbr_r : (fun t => G_br (1, t)) = r_neg := by funext t; rw [hrneg_eq]; simp [G_br]
    rw [hbr_eq0, hbr_eq1, hbr_l, hbr_r] at hbr_rect
    have hrp_a1 : PathIn Ann1_set r_pos :=
      ⟨hrpos_in.1, fun t ht => by rw [hrpos_eq]; exact ⟨_, φ_a, _, 0, rfl, by linarith, le_rfl,
        by nlinarith [ht.1, ht.2, hσ_eq], by nlinarith [ht.1, ht.2, hσ_eq, hδ_eq], le_rfl, by linarith [hτ_eq]⟩⟩
    have hrn_a1 : PathIn Ann1_set r_neg :=
      ⟨hrneg_in.1, fun t ht => by rw [hrneg_eq]; exact ⟨_, φ_a, _, 0, rfl, by linarith, le_rfl,
        by nlinarith [ht.1, ht.2, hσ_eq], by nlinarith [ht.1, ht.2, hσ_eq, hδ_eq], le_rfl, by linarith [hτ_eq]⟩⟩
    have hbrc_a1 : PathIn Ann1_set br_cos :=
      ⟨((continuous_circleParam.comp (continuous_const.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id)))).prodMk continuous_const).prodMk continuous_const |>.continuousOn,
       fun _ _ => ⟨_, φ_a, σ, 0, rfl, by linarith, le_rfl, le_rfl, by linarith [hσ_eq, hδ_eq], le_rfl, by linarith [hτ_eq]⟩⟩
    have hta_a1 : PathIn Ann1_set tube_arc :=
      ⟨hta_in.1, fun _ _ => by rw [hta_eq]; exact ⟨_, φ_a, σ, 0, rfl, by linarith, le_rfl,
        le_rfl, by linarith [hσ_eq, hδ_eq], le_rfl, by linarith [hτ_eq]⟩⟩
    have hfront : PathHomIn Ann1_set (pathConcat (pathRev r_pos) (pathConcat bridge r_neg)) br_cos := by
      have h1 : PathHomIn Ann1_set (pathConcat bridge r_neg) (pathConcat r_pos br_cos) :=
        (hbr_rect.concat (PathHomIn.refl hrn_a1) hrn0.symm).trans
        ((PathHomIn.concat_assoc hrp_a1 (hbrc_a1.concat hrn_a1.rev (by rw [hrneg_eq]; simp [br_cos])) hrn_a1
          (by rw [hrpos_eq]; simp [br_cos]) (by simp)).trans
        ((PathHomIn.refl hrp_a1).concat
          ((PathHomIn.concat_assoc hbrc_a1 hrn_a1.rev hrn_a1 (by rw [hrneg_eq]; simp [br_cos]) (by simp)).trans
            (((PathHomIn.refl hbrc_a1).concat (PathHomIn.cancel_left hrn_a1) (by rw [hrneg_eq]; simp [br_cos])).trans
              (by simpa [br_cos, hrneg_eq] using PathHomIn.concat_const_right hbrc_a1)))
          (by rw [hrpos_eq]; simp [br_cos])))
      exact ((PathHomIn.refl hrp_a1.rev).concat h1 (by simpa using hrp0)).trans
        ((PathHomIn.concat_assoc hrp_a1.rev hrp_a1 hbrc_a1 (by simp) (by rw [hrpos_eq]; simp [br_cos])).symm.trans
          (((PathHomIn.cancel_left hrp_a1).concat (PathHomIn.refl hbrc_a1) (by rw [hrpos_eq]; simp [br_cos])).trans
            (by simpa [br_cos, hrpos_eq] using PathHomIn.concat_const_left hbrc_a1)))
    let front_flat : ℝ → twoTorus × ℂ := fun s => ((circleParam (ρ - 2 * ρ * s), circleParam φ_a), toComplex σ 0)
    have hcos_flat : PathHomIn Ann1_set br_cos front_flat :=
      ⟨fun z => ((circleParam ((1 - z.2) * (ρ * Real.cos (Real.pi * z.1)) + z.2 * (ρ - 2 * ρ * z.1)),
          circleParam φ_a), toComplex σ 0),
       ((continuous_circleParam.comp (((continuous_const.sub continuous_snd).mul
            (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_fst)))).add
            (continuous_snd.mul (continuous_const.sub (continuous_const.mul continuous_fst))))).prodMk
          continuous_const).prodMk continuous_const |>.continuousOn,
       fun _ _ => ⟨_, φ_a, σ, 0, rfl, by linarith, le_rfl, le_rfl, by linarith [hσ_eq, hδ_eq], le_rfl, by linarith [hτ_eq]⟩,
       fun _ _ => by simp [br_cos], fun _ _ => by simp [front_flat],
       fun _ _ => by simp [br_cos]; congr 2; ring,
       fun _ _ => by simp [br_cos]; congr 2; ring⟩
    let flat_loop : ℝ → twoTorus × ℂ := fun s => ((circleParam (1 - s), circleParam φ_a), toComplex σ 0)
    have hcat_flat : PathHomIn Ann1_set (pathConcat front_flat tube_arc)
        (fun s => ((circleParam (ρ - s), circleParam φ_a), toComplex σ 0)) := by
      let θc : ℝ → ℝ := fun s => ρ - 2 * ρ * min (2 * s) 1 - (1 - 2 * ρ) * max 0 (2 * s - 1)
      have heq : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          pathConcat front_flat tube_arc s = ((circleParam (θc s), circleParam φ_a), toComplex σ 0) := fun s _ => by
        dsimp only [pathConcat, front_flat, θc]; split_ifs with h
        · rw [min_eq_left (by linarith), max_eq_left (by linarith)]; congr 2; congr 1; ring
        · rw [min_eq_right (by linarith), max_eq_right (by linarith), hta_eq]
          congr 2; exact circleParam_iff.mpr ⟨1, by ring⟩
      refine ⟨fun z => ((circleParam ((1 - z.2) * θc z.1 + z.2 * (ρ - z.1)), circleParam φ_a), toComplex σ 0),
        ((continuous_circleParam.comp (((continuous_const.sub continuous_snd).mul (by dsimp only [θc]; fun_prop)).add
            (continuous_snd.mul (continuous_const.sub continuous_fst)))).prodMk
          continuous_const).prodMk continuous_const |>.continuousOn,
        fun _ _ => ⟨_, φ_a, σ, 0, rfl, by linarith, le_rfl, le_rfl, by linarith [hσ_eq, hδ_eq], le_rfl, by linarith [hτ_eq]⟩,
        fun s hs => by rw [heq s hs]; simp, fun _ _ => by simp,
        fun _ _ => by rw [heq 0 ⟨le_rfl, zero_le_one⟩]; dsimp only [θc]; norm_num; congr 2; ring,
        fun _ _ => by rw [heq 1 ⟨zero_le_one, le_rfl⟩]; dsimp only [θc]; norm_num; congr 2; ring⟩
    have hshift : LoopHomIn Ann1_set
        (fun s => ((circleParam (ρ - s), circleParam φ_a), toComplex σ 0)) flat_loop :=
      ⟨fun z => ((circleParam ((1 - z.2) * ρ + z.2 * 1 - z.1), circleParam φ_a), toComplex σ 0),
       ((continuous_circleParam.comp ((((continuous_const.sub continuous_snd).mul continuous_const).add
           (continuous_snd.mul continuous_const)).sub continuous_fst)).prodMk
         continuous_const).prodMk continuous_const |>.continuousOn,
       fun _ _ => ⟨_, φ_a, σ, 0, rfl, by linarith, le_rfl, le_rfl, by linarith [hσ_eq, hδ_eq], le_rfl, by linarith [hτ_eq]⟩,
       fun _ _ => by simp, fun _ _ => by simp [flat_loop],
       fun _ _ => by dsimp only; congr 2; exact circleParam_iff.mpr ⟨1, by ring⟩⟩
    have hlift : LoopHomIn Ann1_set flat_loop
        (fun s => ((circleParam (1 - s), circleParam (φ_a - η)), toComplex σ τ)) :=
      ⟨fun z => ((circleParam (1 - z.1), circleParam ((1 - z.2) * φ_a + z.2 * (φ_a - η))),
          toComplex σ (z.2 * τ)),
       ((continuous_circleParam.comp (continuous_const.sub continuous_fst)).prodMk
          (continuous_circleParam.comp (((continuous_const.sub continuous_snd).mul continuous_const).add
            (continuous_snd.mul continuous_const)))).prodMk
         (Complex.equivRealProdCLM.symm.continuous.comp
           (continuous_const.prodMk (continuous_snd.mul continuous_const))) |>.continuousOn,
       fun z hz => ⟨1 - z.1, _, σ, z.2 * τ, rfl,
         by nlinarith [hz.2.1, hz.2.2], by nlinarith [hz.2.1, hz.2.2],
         le_rfl, by linarith [hσ_eq, hδ_eq], by nlinarith [hz.2.1, hτ_eq], by nlinarith [hz.2.2, hτ_eq]⟩,
       fun _ _ => by simp [flat_loop], fun _ _ => by simp,
       fun _ _ => by dsimp only; congr 2; exact circleParam_iff.mpr ⟨1, by ring⟩⟩
    have hslide2 : LoopHomIn Ann2_set
        (fun s => ((circleParam (1 - s), circleParam (φ_a - η)), toComplex σ τ))
        (fun s => l4ThimbleFirstSeamLoop ε_u N a (1 - s)) :=
      ⟨fun z => ((circleParam (1 - z.1), circleParam ((1 - z.2) * (φ_a - η))), toComplex σ τ),
       ((continuous_circleParam.comp (continuous_const.sub continuous_fst)).prodMk
          (continuous_circleParam.comp ((continuous_const.sub continuous_snd).mul continuous_const))).prodMk
         continuous_const |>.continuousOn,
       fun z hz => ⟨1 - z.1, _, rfl, by nlinarith [hz.2.2, hφ_sub_pos], by nlinarith [hz.2.1, hφ_sub_pos]⟩,
       fun _ _ => by simp, fun _ _ => by simp [l4ThimbleFirstSeamLoop, σ, τ],
       fun _ _ => by dsimp only; congr 2; exact circleParam_iff.mpr ⟨1, by ring⟩⟩
    have ha_assoc : PathHomIn T_set a_σ
        (pathConcat (pathConcat (pathRev r_pos) (pathConcat bridge r_neg)) tube_arc) :=
      ((PathHomIn.refl hrpos_in.rev).concat
        (PathHomIn.concat_assoc hbr_T hrneg_in hta_in hrn0.symm hta0.symm).symm (by simpa using hrp0)).trans
      (PathHomIn.concat_assoc hrpos_in.rev (hbr_T.concat hrneg_in hrn0.symm) hta_in
        (by simpa using hrp0) (by simp [hta0])).symm
    exact (((ha_assoc.mono hT_Car).trans
      (((hfront.trans hcos_flat).concat (PathHomIn.refl hta_a1) (by simp [hta0])).mono hA1_Car)).toLoopHomIn
        (ha0.trans ha1.symm)).trans
      (((hcat_flat.toLoopHomIn (by simp [front_flat, hta1, l4ThimbleBasePt, ρ, φ_a, σ])).trans
        (hshift.trans hlift)).mono hA1_Car |>.trans (hslide2.mono hA2_Car))
  exact ⟨m_pos, a_σ, hmpos_in, ha_in, hmpos0, hmpos1, ha0, ha1,
    fun t ht => ⟨(hm_norm_sq _ (hbox1_Cpos.2 ht)).1, rfl⟩,
    ((l4Thimble_step1_meridian_to_boxes hε N a).mono hCB_T).trans hcomm_loop,
    ha_to_seam⟩

/-- **General Commuting-Generator Meridian Contraction (`l4Thimble_contract_meridian_of_commuting_generators`)**:
Unifies zero-framed thimble contraction (`a_σ = 1`), balanced-dual meridian propagation (`m_pos = 1`),
and arbitrary-framing (`e(ν Δ₁) = ±1`) Casson finger-move contraction! -/
theorem l4Thimble_contract_meridian_of_commuting_generators
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N)
    (Ψ_torus : twoTorus × ℂ → M) {S : Set M}
    (hΨt_cont : ContinuousOn Ψ_torus (l4ThimbleTorus ε_u N a))
    (hSub : Ψ_torus '' l4ThimbleTorus ε_u N a ⊆ S)
    (hComm : ∀ m_pos a_σ : ℝ → twoTorus × ℂ,
      PathIn (l4ThimbleTorus ε_u N a) m_pos →
      PathIn (l4ThimbleTorus ε_u N a) a_σ →
      m_pos 0 = l4ThimbleBasePt ε_u N a → m_pos 1 = l4ThimbleBasePt ε_u N a →
      a_σ 0 = l4ThimbleBasePt ε_u N a → a_σ 1 = l4ThimbleBasePt ε_u N a →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        (m_pos t).2.re ^ 2 + (m_pos t).2.im ^ 2 = (l4ThimbleSigma ε_u N a) ^ 2 ∧
        (m_pos t).1.2 = circleParam (l4ThimblePhi N a)) →
      LoopHomIn (l4ThimbleCarrier ε_u N a) a_σ
        (fun t => l4ThimbleFirstSeamLoop ε_u N a (1 - t)) →
      PathHomIn S (pathConcat (Ψ_torus ∘ m_pos) (Ψ_torus ∘ a_σ))
        (pathConcat (Ψ_torus ∘ a_σ) (Ψ_torus ∘ m_pos))) :
    ∃ f_mer : C(ClosedD2, M),
      range f_mer ⊆ S ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        f_mer ⟨complexToEuc2CLE_A8 (circleParam t).val,
          mem_closedBall_zero_iff.mpr (by rw [complexToEuc2CLE_A8_norm, unitSphere.unit])⟩ =
        Ψ_torus (l4ThimbleSecondMeridian ε_u N a t)) := by
  obtain ⟨m_pos, a_σ, hm_in, ha_in, hm0, hm1, ha0, ha1, hm_rad, hloop, hseam⟩ :=
    l4Thimble_meridian_eq_commutator hε N a
  have hcomp_eq : Ψ_torus ∘ pathConcat (pathConcat m_pos a_σ) (pathConcat (pathRev m_pos) (pathRev a_σ)) =
      pathConcat (pathConcat (Ψ_torus ∘ m_pos) (Ψ_torus ∘ a_σ))
        (pathConcat (pathRev (Ψ_torus ∘ m_pos)) (pathRev (Ψ_torus ∘ a_σ))) := by
    funext s; simp only [Function.comp_apply, pathConcat, pathRev]; split_ifs <;> rfl
  have hmap : LoopHomIn S (Ψ_torus ∘ l4ThimbleSecondMeridian ε_u N a)
      (pathConcat (pathConcat (Ψ_torus ∘ m_pos) (Ψ_torus ∘ a_σ))
        (pathConcat (pathRev (Ψ_torus ∘ m_pos)) (pathRev (Ψ_torus ∘ a_σ)))) := by
    rw [← hcomp_eq]; exact (hloop.map hΨt_cont).mono hSub
  have hnull := l4DualElim_commutator_nullHom_of_commute
    (congrArg Ψ_torus (hm0.trans hm1.symm))
    (congrArg Ψ_torus (ha0.trans hm0.symm))
    (congrArg Ψ_torus (ha1.trans hm0.symm))
    (hComm m_pos a_σ hm_in ha_in hm0 hm1 ha0 ha1 hm_rad hseam)
  exact l4DualElim_closedD2_of_loopNullHom
    (hmap.trans (hnull.toLoopHomIn (by simp [hm0, ha0])))

/-- Helper: convert any free-loop nullhomotopy `LoopHomIn S γ (const x₁)` to a based nullhomotopy
`PathHomIn S γ (const (γ 0))` via `conj_slide`. -/
lemma l4DualElim_based_nullHom_of_free_nullHom {X : Type*} [TopologicalSpace X]
    {S : Set X} {γ : ℝ → X} {x₁ : X}
    (hfree : LoopHomIn S γ (fun _ => x₁)) :
    PathHomIn S γ (fun _ => γ 0) := by
  rcases hfree with ⟨G, hGC, hGM, hG0, hG1, hGp⟩
  let c : ℝ → X := fun t => G (0, t)
  have hc_in : PathIn S c :=
    ⟨hGC.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨⟨le_rfl, zero_le_one⟩, ht⟩),
     fun t ht => hGM ⟨⟨le_rfl, zero_le_one⟩, ht⟩⟩
  have hG1_const : PathHomIn S (fun s => G (s, 1)) (fun _ => c 1) :=
    PathHomIn.congr
      ⟨hGC.comp (continuous_id.prodMk continuous_const).continuousOn (fun s hs => ⟨hs, zero_le_one, le_rfl⟩),
       fun s hs => hGM ⟨hs, zero_le_one, le_rfl⟩⟩
      (fun s hs => (hG1 s hs).trans (hG1 0 ⟨le_rfl, zero_le_one⟩).symm)
  have hstart : PathHomIn S γ (fun s => G (s, 0)) :=
    (PathHomIn.congr
      ⟨hGC.comp (continuous_id.prodMk continuous_const).continuousOn (fun s hs => ⟨hs, le_rfl, zero_le_one⟩),
       fun s hs => hGM ⟨hs, le_rfl, zero_le_one⟩⟩ hG0).symm
  have hmid : PathHomIn S (pathConcat (fun s => G (s, 1)) (pathRev c)) (pathRev c) :=
    (hG1_const.concat (PathHomIn.refl hc_in.rev) (by simp [c, hGp 1 ⟨zero_le_one, le_rfl⟩])).trans
      (by simpa [pathRev] using PathHomIn.concat_const_left hc_in.rev)
  have hres := hstart.trans ((PathHomIn.conj_slide hGC hGM hGp).trans
    (((PathHomIn.refl hc_in).concat hmid (by simp [c])).trans (PathHomIn.cancel_right hc_in)))
  simpa [c, hG0 0 ⟨le_rfl, zero_le_one⟩] using hres

/-- **Nullhomotopic-Twist (`e(ν Δ₁) = 0`) Continuous Meridian Contraction**. -/
theorem l4Thimble_contract_meridian_disk_of_nullTwist
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N)
    (twist : unitCircle → unitCircle)
    (htwist_null : ∃ α : ℝ → ℝ, Continuous α ∧ α 0 = α 1 ∧
      ∀ t : ℝ, twist (circleParam t) = circleParam (α t))
    (Ψ_torus : twoTorus × ℂ → M)
    (hΨt_cont : ContinuousOn Ψ_torus (puncturedTorus ×ˢ Metric.ball (0 : ℂ) ε_u))
    (Ψ_cap : complexTwoSpace → M)
    (hΨc_cont : ContinuousOn Ψ_cap (Metric.closedBall (0 : ℂ) (1 - l4ThimbleSigma ε_u N a) ×ˢ
      {toComplex 0 (l4ThimbleTau ε_u N a)}))
    (hGlue : ∀ θ : unitCircle,
      Ψ_cap ((1 - l4ThimbleSigma ε_u N a) • θ.val, toComplex 0 (l4ThimbleTau ε_u N a)) =
        Ψ_torus (TorusFactor.first.outletCoordinates
          (rotateNormal twist ((1 - l4ThimbleSigma ε_u N a) • θ.val,
            toComplex 0 (l4ThimbleTau ε_u N a))))) :
    let K_all : Set M :=
      Ψ_torus '' l4ThimbleTwistedCarrier ε_u N a ∪
      Ψ_cap '' ((fun z : ℂ => (z, toComplex 0 (l4ThimbleTau ε_u N a))) ''
        Metric.closedBall (0 : ℂ) (1 - l4ThimbleSigma ε_u N a))
    ∃ f_mer : C(ClosedD2, M),
      range f_mer ⊆ K_all ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        f_mer ⟨complexToEuc2CLE_A8 (circleParam t).val,
          mem_closedBall_zero_iff.mpr (by rw [complexToEuc2CLE_A8_norm, unitSphere.unit])⟩ =
        Ψ_torus (l4ThimbleSecondMeridian ε_u N a t)) := by
  intro K_all
  rcases htwist_null with ⟨α, hα_cont, hα01, hα_eq⟩
  let σ := l4ThimbleSigma ε_u N a
  let τ := l4ThimbleTau ε_u N a
  have hs := l4ThimbleScale_pos hε N a
  have hσ_lt1 : σ < 1 := by
    have h1 := l4ThimbleScale_le_div16 hε N a
    linarith [min_le_right ε_u (1 / 4 : ℝ), show σ = l4ThimbleScale ε_u N a from rfl]
  have hτ_nn : 0 ≤ τ := by show 0 ≤ 8 * l4ThimbleScale ε_u N a; linarith
  have hT_Tw : l4ThimbleTorus ε_u N a ⊆ l4ThimbleTwistedCarrier ε_u N a := fun _ h => Or.inl (Or.inl h)
  have hCar_Tw : l4ThimbleCarrier ε_u N a ⊆ l4ThimbleTwistedCarrier ε_u N a := fun _ h =>
    h.elim Or.inl (fun h2 => Or.inr (Or.inl h2))
  have hTw_box := l4ThimbleTwistedCarrier_subset_puncturedTorus_box hε N a
  refine l4Thimble_contract_meridian_of_commuting_generators hε N a Ψ_torus
    (hΨt_cont.mono (hT_Tw.trans hTw_box)) ((image_mono hT_Tw).trans subset_union_left) ?_
  intro m_pos a_σ hm_in _ hm0 hm1 ha0 _ _ hseam
  have htw_hom : LoopHomIn (l4ThimbleTwistedArc ε_u N a)
      (fun t => l4ThimbleFirstSeamLoop ε_u N a (1 - t))
      (fun t => TorusFactor.first.outletCoordinates
        (rotateNormal twist ((1 - σ) • (circleParam (1 - t)).val, toComplex 0 τ))) := by
    let wLam : ℝ × ℝ → ℂ := fun z => (circleParam (z.2 * α (1 - z.1))).val * toComplex 0 τ
    have hw_cont : Continuous wLam :=
      (continuous_subtype_val.comp (continuous_circleParam.comp
        (continuous_snd.mul (hα_cont.comp (continuous_const.sub continuous_fst))))).mul continuous_const
    have hw_sq (z : ℝ × ℝ) : (wLam z).re ^ 2 + (wLam z).im ^ 2 = τ ^ 2 := by
      have hn : ‖wLam z‖ = τ := by
        dsimp only [wLam]; rw [norm_mul, unitSphere.unit, one_mul]
        have hsq : ‖toComplex 0 τ‖ ^ 2 = τ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
        nlinarith [norm_nonneg (toComplex 0 τ)]
      rw [← show ‖wLam z‖ ^ 2 = (wLam z).re ^ 2 + (wLam z).im ^ 2 by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring, hn]
    refine ⟨fun z => ((circleParam (1 - z.1), circleParam (wLam z).re), toComplex σ (wLam z).im),
      ((continuous_circleParam.comp (continuous_const.sub continuous_fst)).prodMk
        (continuous_circleParam.comp (Complex.continuous_re.comp hw_cont))).prodMk
        (Complex.equivRealProdCLM.symm.continuous.comp
          (continuous_const.prodMk (Complex.continuous_im.comp hw_cont))) |>.continuousOn,
      fun z _ => ⟨1 - z.1, (wLam z).re, (wLam z).im, rfl, hw_sq z⟩,
      fun s _ => by
        dsimp only [l4ThimbleFirstSeamLoop]
        have hw0 : wLam (s, 0) = toComplex 0 τ := by simp [wLam]
        rw [hw0, toComplex_re, toComplex_im, circleParam_zero],
      fun s _ => by
        dsimp only [σ, τ]
        rw [(l4ThimbleTwistedCarrier_matches_firstCap_outlet hε N a twist (circleParam (1 - s))).1]
        have hw1 : wLam (s, 1) = l4ThimbleTwistedW twist (l4ThimbleTau ε_u N a) (circleParam (1 - s)) := by
          simp [wLam, l4ThimbleTwistedW, τ, hα_eq (1 - s)]
        rw [hw1],
      fun t _ => by
        have hc : circleParam (1 - (0 : ℝ)) = circleParam (1 - 1) := by simp
        have hw : wLam (0, t) = wLam (1, t) := by simp [wLam, hα01]
        dsimp only; rw [hc, hw]⟩
  have hcap_null : LoopHomIn K_all
      (fun t => Ψ_torus (TorusFactor.first.outletCoordinates
        (rotateNormal twist ((1 - σ) • (circleParam (1 - t)).val, toComplex 0 τ))))
      (fun _ => Ψ_cap (0, toComplex 0 τ)) := by
    have hmb : MapsTo (fun z : ℝ × ℝ => (((1 - z.2) * (1 - σ)) • (circleParam (1 - z.1)).val, toComplex 0 τ))
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (Metric.closedBall (0 : ℂ) (1 - σ) ×ˢ {toComplex 0 τ}) := fun z hz =>
      ⟨mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (by nlinarith [hz.2.2, hσ_lt1]), unitSphere.unit, mul_one]
        nlinarith [hz.2.1, hσ_lt1]), rfl⟩
    refine ⟨fun z => Ψ_cap (((1 - z.2) * (1 - σ)) • (circleParam (1 - z.1)).val, toComplex 0 τ),
      hΨc_cont.comp ((((continuous_const.sub continuous_snd).mul continuous_const).smul
        (continuous_subtype_val.comp (continuous_circleParam.comp
          (continuous_const.sub continuous_fst)))).prodMk continuous_const).continuousOn hmb,
      fun z hz => Or.inr ⟨_, ⟨_, (hmb hz).1, rfl⟩, rfl⟩,
      fun s _ => by dsimp only; rw [sub_zero, one_mul, hGlue (circleParam (1 - s))],
      fun _ _ => by simp,
      fun _ _ => by dsimp only; rw [show circleParam (1 - (0 : ℝ)) = circleParam (1 - 1) by simp]⟩
  have ha_null := l4DualElim_based_nullHom_of_free_nullHom
    ((((hseam.mono hCar_Tw).trans (htw_hom.mono fun _ h => Or.inr (Or.inr h))).map
      (hΨt_cont.mono hTw_box) |>.mono subset_union_left).trans hcap_null)
  have hm_K : PathIn K_all (Ψ_torus ∘ m_pos) :=
    ⟨(hΨt_cont.mono (hT_Tw.trans hTw_box)).comp hm_in.1 hm_in.2,
     fun s hs => Or.inl (mem_image_of_mem Ψ_torus (hT_Tw (hm_in.2 hs)))⟩
  exact l4DualElim_commute_of_right_null hm_K
    (congrArg Ψ_torus (hm0.trans hm1.symm)) (congrArg Ψ_torus (ha0.trans hm0.symm))
    (by simpa [congrArg Ψ_torus (ha0.trans hm0.symm)] using ha_null)

/-- **Untwisted (`twist = 1`) Continuous Meridian Contraction** strictly inside
`Ψ_torus '' l4ThimbleCarrier ε_u N a ∪ Δ_a`. -/
theorem l4Thimble_contract_meridian_disk_untwisted
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N)
    (Ψ_torus : twoTorus × ℂ → M)
    (hΨt_cont : ContinuousOn Ψ_torus (puncturedTorus ×ˢ Metric.ball (0 : ℂ) ε_u))
    (Ψ_cap : complexTwoSpace → M)
    (hΨc_cont : ContinuousOn Ψ_cap (Metric.closedBall (0 : ℂ) (1 - l4ThimbleSigma ε_u N a) ×ˢ
      {toComplex 0 (l4ThimbleTau ε_u N a)}))
    (hGlue : ∀ θ : unitCircle,
      Ψ_cap ((1 - l4ThimbleSigma ε_u N a) • θ.val, toComplex 0 (l4ThimbleTau ε_u N a)) =
        Ψ_torus (TorusFactor.first.outletCoordinates
          ((1 - l4ThimbleSigma ε_u N a) • θ.val, toComplex 0 (l4ThimbleTau ε_u N a)))) :
    let K_untw : Set M :=
      Ψ_torus '' l4ThimbleCarrier ε_u N a ∪
      Ψ_cap '' ((fun z : ℂ => (z, toComplex 0 (l4ThimbleTau ε_u N a))) ''
        Metric.closedBall (0 : ℂ) (1 - l4ThimbleSigma ε_u N a))
    ∃ f_mer : C(ClosedD2, M),
      range f_mer ⊆ K_untw ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        f_mer ⟨complexToEuc2CLE_A8 (circleParam t).val,
          mem_closedBall_zero_iff.mpr (by rw [complexToEuc2CLE_A8_norm, unitSphere.unit])⟩ =
        Ψ_torus (l4ThimbleSecondMeridian ε_u N a t)) := by
  intro K_untw
  let σ := l4ThimbleSigma ε_u N a
  let τ := l4ThimbleTau ε_u N a
  have hσ_lt1 : σ < 1 := by
    have h1 := l4ThimbleScale_le_div16 hε N a
    linarith [min_le_right ε_u (1 / 4 : ℝ), show σ = l4ThimbleScale ε_u N a from rfl]
  have hT_Car : l4ThimbleTorus ε_u N a ⊆ l4ThimbleCarrier ε_u N a := fun _ h => Or.inl (Or.inl h)
  have hCar_box := l4ThimbleCarrier_subset_puncturedTorus_box hε N a
  refine l4Thimble_contract_meridian_of_commuting_generators hε N a Ψ_torus
    (hΨt_cont.mono (hT_Car.trans hCar_box)) ((image_mono hT_Car).trans subset_union_left) ?_
  intro m_pos a_σ hm_in _ hm0 hm1 ha0 _ _ hseam
  have hcap_null : LoopHomIn K_untw
      (fun t => Ψ_torus (l4ThimbleFirstSeamLoop ε_u N a (1 - t)))
      (fun _ => Ψ_cap (0, toComplex 0 τ)) := by
    have hmb : MapsTo (fun z : ℝ × ℝ => (((1 - z.2) * (1 - σ)) • (circleParam (1 - z.1)).val, toComplex 0 τ))
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (Metric.closedBall (0 : ℂ) (1 - σ) ×ˢ {toComplex 0 τ}) := fun z hz =>
      ⟨mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (by nlinarith [hz.2.2, hσ_lt1]), unitSphere.unit, mul_one]
        nlinarith [hz.2.1, hσ_lt1]), rfl⟩
    refine ⟨fun z => Ψ_cap (((1 - z.2) * (1 - σ)) • (circleParam (1 - z.1)).val, toComplex 0 τ),
      hΨc_cont.comp ((((continuous_const.sub continuous_snd).mul continuous_const).smul
        (continuous_subtype_val.comp (continuous_circleParam.comp
          (continuous_const.sub continuous_fst)))).prodMk continuous_const).continuousOn hmb,
      fun z hz => Or.inr ⟨_, ⟨_, (hmb hz).1, rfl⟩, rfl⟩,
      fun s _ => by
        dsimp only; rw [sub_zero, one_mul, hGlue (circleParam (1 - s)),
          (l4ThimbleAnn2_matches_firstCap_outlet hε N a (circleParam (1 - s))).1]; rfl,
      fun _ _ => by simp,
      fun _ _ => by dsimp only; rw [show circleParam (1 - (0 : ℝ)) = circleParam (1 - 1) by simp]⟩
  have ha_null := l4DualElim_based_nullHom_of_free_nullHom
    (((hseam.map (hΨt_cont.mono hCar_box)).mono subset_union_left).trans hcap_null)
  have hm_K : PathIn K_untw (Ψ_torus ∘ m_pos) :=
    ⟨(hΨt_cont.mono (hT_Car.trans hCar_box)).comp hm_in.1 hm_in.2,
     fun s hs => Or.inl (mem_image_of_mem Ψ_torus (hT_Car (hm_in.2 hs)))⟩
  exact l4DualElim_commute_of_right_null hm_K
    (congrArg Ψ_torus (hm0.trans hm1.symm)) (congrArg Ψ_torus (ha0.trans hm0.symm))
    (by simpa [congrArg Ψ_torus (ha0.trans hm0.symm)] using ha_null)

/-- **Balanced-Dual Meridian Propagation Corollary (`l4Thimble_contract_meridian_of_stage3_meridian_null`)**:
Whenever the Stage-3 meridian loop `Ψ_torus ∘ m_pos` is free-loop nullhomotopic inside `S`
(e.g., via a balanced dual sphere `S_bal` disjoint from `D`), `l4ThimbleSecondMeridian` bounds
an explicit continuous disk `f_mer : C(ClosedD2, M)` inside `S` for **ANY** `.first`-cap framing! -/
theorem l4Thimble_contract_meridian_of_stage3_meridian_null
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N)
    (Ψ_torus : twoTorus × ℂ → M) {S : Set M}
    (hΨt_cont : ContinuousOn Ψ_torus (l4ThimbleTorus ε_u N a))
    (hSub : Ψ_torus '' l4ThimbleTorus ε_u N a ⊆ S)
    (hMerNull : ∀ γ : ℝ → twoTorus × ℂ,
      PathIn (l4ThimbleTorus ε_u N a) γ → γ 0 = γ 1 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        (γ t).2.re ^ 2 + (γ t).2.im ^ 2 = (l4ThimbleSigma ε_u N a) ^ 2 ∧
        (γ t).1.2 = circleParam (l4ThimblePhi N a)) →
      ∃ x₁ : M, LoopHomIn S (Ψ_torus ∘ γ) (fun _ => x₁)) :
    ∃ f_mer : C(ClosedD2, M),
      range f_mer ⊆ S ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        f_mer ⟨complexToEuc2CLE_A8 (circleParam t).val,
          mem_closedBall_zero_iff.mpr (by rw [complexToEuc2CLE_A8_norm, unitSphere.unit])⟩ =
        Ψ_torus (l4ThimbleSecondMeridian ε_u N a t)) := by
  refine l4Thimble_contract_meridian_of_commuting_generators hε N a Ψ_torus hΨt_cont hSub ?_
  intro m_pos a_σ hm_in ha_in hm0 hm1 ha0 ha1 hm_rad _
  obtain ⟨_, hfree⟩ := hMerNull m_pos hm_in (hm0.trans hm1.symm) hm_rad
  have ha_S : PathIn S (Ψ_torus ∘ a_σ) :=
    ⟨hΨt_cont.comp ha_in.1 ha_in.2, fun s hs => hSub (mem_image_of_mem Ψ_torus (ha_in.2 hs))⟩
  exact l4DualElim_commute_of_left_null ha_S
    (congrArg Ψ_torus (ha0.trans hm0.symm)) (congrArg Ψ_torus (ha1.trans hm0.symm))
    (l4DualElim_based_nullHom_of_free_nullHom hfree)

end MeridianContraction

/-! ## Section 4 — Formal `e(ν Δ₁) = ±1` Framing-Twist Obstruction Diagnosis -/

section FramingTwistObstruction

/-- Globally continuous `Real.arcsin`-based projection recovering `((φ + i v) / τ) * (-i)`
on `l4ThimbleTwistedArc ε_u N a` (exact because `|φ| ≤ τ < 1/4`). -/
def l4ThimbleTwistedProj (ε_u : ℝ) (N : ℕ) (a : Fin N) (q : twoTorus × ℂ) : ℂ :=
  let τ := l4ThimbleTau ε_u N a
  let φ := Real.arcsin q.1.2.val.im / (2 * Real.pi)
  toComplex (q.2.im / τ) (-(φ / τ))

lemma l4ThimbleTwistedProj_continuous (ε_u : ℝ) (N : ℕ) (a : Fin N) :
    Continuous (l4ThimbleTwistedProj ε_u N a) := by
  unfold l4ThimbleTwistedProj
  have hφ : Continuous (fun q : twoTorus × ℂ => Real.arcsin q.1.2.val.im / (2 * Real.pi)) :=
    (Real.continuous_arcsin.comp (Complex.continuous_im.comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))).div_const _
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (((Complex.continuous_im.comp continuous_snd).div_const _).prodMk (hφ.div_const _).neg)

private lemma l4Thimble_arcsin_circleParam {φ : ℝ} (hφ : |φ| < 1 / 4) :
    Real.arcsin (circleParam φ).val.im / (2 * Real.pi) = φ := by
  have hlt := abs_lt.mp hφ
  rw [l4Thimble_circleParam_im,
      Real.arcsin_sin (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])]
  field_simp [Real.pi_ne_zero]

lemma l4ThimbleTwistedProj_mem_sphere {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N)
    {q : twoTorus × ℂ} (hq : q ∈ l4ThimbleTwistedArc ε_u N a) :
    ‖l4ThimbleTwistedProj ε_u N a q‖ = 1 := by
  rcases hq with ⟨_, φ, v, rfl, hφv⟩
  have hs := l4ThimbleScale_pos hε N a
  have hτ_pos : 0 < l4ThimbleTau ε_u N a := by unfold l4ThimbleTau; linarith
  have hτ_lt : l4ThimbleTau ε_u N a < 1 / 4 :=
    (l4ThimbleTau_lt_min hε N a).trans_le (min_le_right _ _)
  have hφ_abs : |φ| < 1 / 4 :=
    (abs_le.mpr ⟨by nlinarith [sq_nonneg v], by nlinarith [sq_nonneg v]⟩).trans_lt hτ_lt
  change ‖toComplex (v / l4ThimbleTau ε_u N a)
      (-(Real.arcsin (circleParam φ).val.im / (2 * Real.pi) / l4ThimbleTau ε_u N a))‖ = 1
  rw [l4Thimble_arcsin_circleParam hφ_abs]
  have hsq : ‖toComplex (v / l4ThimbleTau ε_u N a) (-(φ / l4ThimbleTau ε_u N a))‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [toComplex_re, toComplex_im, neg_mul, mul_neg, neg_neg]
    field_simp [hτ_pos.ne']; linarith
  nlinarith [norm_nonneg (toComplex (v / l4ThimbleTau ε_u N a) (-(φ / l4ThimbleTau ε_u N a)))]

lemma l4ThimbleTwistedProj_on_twisted {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N)
    (twist : unitCircle → unitCircle) (θ : unitCircle) :
    l4ThimbleTwistedProj ε_u N a
      (TorusFactor.first.outletCoordinates
        (rotateNormal twist ((1 - l4ThimbleSigma ε_u N a) • θ.val,
          toComplex 0 (l4ThimbleTau ε_u N a)))) = (twist θ).val := by
  rw [(l4ThimbleTwistedCarrier_matches_firstCap_outlet hε N a twist θ).1]
  let τ := l4ThimbleTau ε_u N a
  have hs := l4ThimbleScale_pos hε N a
  have hτ_pos : 0 < τ := by show 0 < 8 * l4ThimbleScale ε_u N a; linarith
  have hτ_lt : τ < 1 / 4 := (l4ThimbleTau_lt_min hε N a).trans_le (min_le_right _ _)
  let w := l4ThimbleTwistedW twist τ θ
  have hw_sq := l4ThimbleTwistedW_re_sq_add_im_sq twist hτ_pos.le θ
  have hw_abs : |w.re| < 1 / 4 :=
    (abs_le.mpr ⟨by nlinarith [sq_nonneg w.im], by nlinarith [sq_nonneg w.im]⟩).trans_lt hτ_lt
  have hre_eq : w.re = -(twist θ).val.im * τ := by
    simp [w, l4ThimbleTwistedW, Complex.mul_re]
  have him_eq : w.im = (twist θ).val.re * τ := by
    simp [w, l4ThimbleTwistedW, Complex.mul_im]
  change toComplex (w.im / τ) (-(Real.arcsin (circleParam w.re).val.im / (2 * Real.pi) / τ)) = _
  rw [l4Thimble_arcsin_circleParam hw_abs, hre_eq, him_eq]
  apply Complex.ext
  · simp only [toComplex_re]; field_simp [hτ_pos.ne']
  · simp only [toComplex_im]; field_simp [hτ_pos.ne']

/-- **Formal `e(ν Δ₁) = ±1` Framing-Twist Obstruction (`l4Thimble_twistedArc_degree_obstruction`)**:
Proves via `DiffTop.no_retraction_stdDisk 1` that for `twist = id` (`deg = +1`) and
`twist = (·)⁻¹` (`deg = -1`) — the exact normal framing twist `e(ν Δ₁) = ±1` of a resolved
4D kink — there is **NO** continuous free-loop homotopy inside `l4ThimbleTwistedArc ε_u N a`
connecting `l4ThimbleFirstSeamLoop ε_u N a` to the twisted `.first`-cap boundary circle! -/
theorem l4Thimble_twistedArc_degree_obstruction
    {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N) (neg : Bool) :
    let twist : unitCircle → unitCircle := fun u => if neg then u⁻¹ else u
    ¬ LoopHomIn (l4ThimbleTwistedArc ε_u N a)
        (l4ThimbleFirstSeamLoop ε_u N a)
        (fun t => TorusFactor.first.outletCoordinates
          (rotateNormal twist ((1 - l4ThimbleSigma ε_u N a) • (circleParam t).val,
            toComplex 0 (l4ThimbleTau ε_u N a)))) := by
  intro twist hHom
  have hs := l4ThimbleScale_pos hε N a
  have hτ_pos : 0 < l4ThimbleTau ε_u N a := by unfold l4ThimbleTau; linarith
  let π : twoTorus × ℂ → ℂ := fun q =>
    let z := l4ThimbleTwistedProj ε_u N a q
    if neg then starRingEnd ℂ z else z
  have hπ_cont : Continuous π := by
    cases neg
    · exact l4ThimbleTwistedProj_continuous ε_u N a
    · exact Complex.continuous_conj.comp (l4ThimbleTwistedProj_continuous ε_u N a)
  have hnull : LoopHomIn (Metric.sphere (0 : ℂ) 1)
      (fun t => (circleParam t).val) (fun _ => (1 : ℂ)) := by
    obtain ⟨H, hC, hM, h0, h1, hp⟩ := hHom.symm.map hπ_cont.continuousOn
    refine ⟨H, hC, ?_, ?_, ?_, hp⟩
    · intro z hz
      rcases hM hz with ⟨q, hq, hqe⟩
      rw [← hqe, mem_sphere_zero_iff_norm]
      have hn := l4ThimbleTwistedProj_mem_sphere hε N a hq
      cases neg <;> simpa [π] using hn
    · intro s hsI
      rw [h0 s hsI]
      dsimp only [Function.comp_apply, π]
      rw [l4ThimbleTwistedProj_on_twisted hε N a twist (circleParam s)]
      cases neg
      · rfl
      · simp only [twist, ↓reduceIte]
        rw [← circleParam_neg]
        apply Complex.ext
        · rw [Complex.conj_re, l4Thimble_circleParam_re, l4Thimble_circleParam_re]
          rw [show 2 * Real.pi * (-s) = -(2 * Real.pi * s) by ring, Real.cos_neg]
        · rw [Complex.conj_im, l4Thimble_circleParam_im, l4Thimble_circleParam_im]
          rw [show 2 * Real.pi * (-s) = -(2 * Real.pi * s) by ring, Real.sin_neg, neg_neg]
    · intro s hsI
      rw [h1 s hsI]
      dsimp only [Function.comp_apply, π, l4ThimbleFirstSeamLoop, l4ThimbleTwistedProj]
      have h1im : (1 : unitCircle).val.im = 0 := by simp
      rw [h1im, Real.arcsin_zero, zero_div, zero_div, neg_zero, toComplex_im, div_self hτ_pos.ne']
      have h1c : toComplex 1 0 = (1 : ℂ) := Complex.ext (by simp) (by simp)
      rw [h1c]; cases neg <;> simp
  obtain ⟨f, hf_rng, hf_bdy⟩ := l4DualElim_closedD2_of_loopNullHom hnull
  let retr : C(stdDisk 2, stdSphere 1) :=
    ⟨fun u => ⟨complexToEuc2CLE_A8 (f u), mem_sphere_zero_iff_norm.mpr (by
        rw [complexToEuc2CLE_A8_norm]
        exact mem_sphere_zero_iff_norm.mp (hf_rng ⟨u, rfl⟩))⟩,
      (complexToEuc2CLE_A8.continuous.comp f.continuous).subtype_mk _⟩
  refine no_retraction_stdDisk 1 ⟨retr, fun z => Subtype.ext ?_⟩
  let uC : unitCircle := ⟨complexToEuc2CLE_A8.symm z.1,
    mem_sphere_zero_iff_norm.mpr (by
      rw [← complexToEuc2CLE_A8_norm, ContinuousLinearEquiv.apply_symm_apply]
      exact mem_sphere_zero_iff_norm.mp z.2)⟩
  let t := argumentLift 0 uC
  have ht := argumentLift_mem 0 uC
  have hct : circleParam t = uC := circleParam_argumentLift 0 uC
  have hpt : (⟨z.1, Metric.sphere_subset_closedBall z.2⟩ : ClosedD2) =
      ⟨complexToEuc2CLE_A8 (circleParam t).val,
        mem_closedBall_zero_iff.mpr (by rw [complexToEuc2CLE_A8_norm, unitSphere.unit])⟩ :=
    Subtype.ext (by rw [hct]; simp [uC])
  change complexToEuc2CLE_A8 (f ⟨z.1, Metric.sphere_subset_closedBall z.2⟩) = z.1
  rw [hpt, hf_bdy t (by linarith [ht.1]) (by linarith [ht.2]), hct]; simp [uC]

/-- **Free-Group Commutator Non-Triviality (`l4Thimble_freeGroup_commutator_ne_one`)**:
Confirms `[a, m] ≠ 1` in `FreeGroup Bool`, mirroring `π₁(l4ThimbleTwistedCarrier ∪_{a·m_Δ^{±1}} D²) ≅ F₂`
for resolved-kink framing `e(ν Δ₁) = ±1`. -/
theorem l4Thimble_freeGroup_commutator_ne_one :
    let a_gen : FreeGroup Bool := FreeGroup.of true
    let m_gen : FreeGroup Bool := FreeGroup.of false
    a_gen * m_gen * a_gen⁻¹ * m_gen⁻¹ ≠ 1 := by
  intro a_gen m_gen heq
  let φ : FreeGroup Bool →* Equiv.Perm (Fin 3) :=
    FreeGroup.lift (fun b => if b then Equiv.swap 0 1 else Equiv.swap 1 2)
  have h1 := congrArg (fun g => φ g 0) heq
  simp [φ, a_gen, m_gen] at h1
  revert h1; decide

end FramingTwistObstruction

#print axioms l4ThimbleTwistedCarrier_subset_puncturedTorus_box
#print axioms l4ThimbleTwistedCarrier_disjoint_models
#print axioms l4ThimbleTwistedCarrier_pairwise_disjoint
#print axioms l4ThimbleTwistedCarrier_matches_firstCap_outlet
#print axioms l4DualElim_commutator_nullHom_of_commute
#print axioms l4DualElim_commute_of_left_null
#print axioms l4DualElim_commute_of_right_null
#print axioms l4DualElim_group_commute_of_word_commute
#print axioms l4DualElim_closedD2_of_loopNullHom
#print axioms l4Thimble_meridian_eq_commutator
#print axioms l4Thimble_contract_meridian_of_commuting_generators
#print axioms l4Thimble_contract_meridian_disk_of_nullTwist
#print axioms l4Thimble_contract_meridian_disk_untwisted
#print axioms l4Thimble_contract_meridian_of_stage3_meridian_null
#print axioms l4Thimble_twistedArc_degree_obstruction
#print axioms l4Thimble_freeGroup_commutator_ne_one

end Poincare4DModern.Core
