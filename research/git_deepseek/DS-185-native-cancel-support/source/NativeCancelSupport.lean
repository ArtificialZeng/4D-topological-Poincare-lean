import NativeCancelSupportTarget

/-!
# DS-185: actual native cancellation support geometry

This file proves the exact unchanged target
`NativeCancelSupportTargets.nativeCancelSupportTarget`.  The quantitative
annular scales and all-y `theta` control are the reference cancelling-pair
formulae; the closed conical supports `Kp`, `Kq` are the actual model regions
of the native Morse charts, their compactness is proved from closedness and
norm bounds, and their chart images are actual compact images in the native
interior with actual chart disjointness.

No chosen support, cone, compactness certificate or cancellation field is an
input.  The DS-184 module supplies the old `ε₁`, `ε₂`, `η` facts; only the
new `ρA`, `ρB`, `uA`, `uB` annuli and the actual support geometry are proved
here.
-/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCancelSupportTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open Poincare4D.NativeRelativeCriticalSwap.NormalChartInterior
open DifferentialGeometry.Topology.ModelField
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Elementary symmetry of the smooth transition near one half. -/
private theorem smoothTransition_add_one_sub (x : ℝ) :
    Real.smoothTransition x + Real.smoothTransition (1 - x) = 1 := by
  have h := Real.smoothTransition.pos_denom x
  simp only [Real.smoothTransition, sub_sub_cancel]
  rw [add_comm (expNegInvGlue (1 - x)), ← add_div, div_self h.ne']

/-- The transition is at least one half on the right half-line. -/
private theorem smoothTransition_ge_half {x : ℝ} (hx : 1 / 2 ≤ x) :
    1 / 2 ≤ Real.smoothTransition x := by
  have h1 := smoothTransition_add_one_sub x
  have h2 : Real.smoothTransition (1 - x) ≤ Real.smoothTransition x :=
    Real.smoothTransition.monotone (by linarith)
  linarith

/-- The reference all-points `theta` bound: `theta r₀ y * ‖y‖ ≤ 3 / r₀`.
This is the small-bump/large-bump estimate of `CancelModel`, ported locally so
that the target needs no half-ball side condition. -/
private theorem theta_mul_morseNorm_le_five {r₀ : ℝ} (hr₀ : 0 < r₀)
    (y : Fin 5 → ℝ) : ModelField.theta r₀ y * morseNorm 5 y ≤ 3 / r₀ := by
  have hden := ModelField.thetaDen_pos hr₀ y
  have hb0 := ModelField.bump_nonneg r₀ y
  have hy0 := morseNorm_nonneg y
  rw [ModelField.theta, ← div_eq_inv_mul, div_le_div_iff₀ hden hr₀]
  unfold ModelField.thetaDen
  rcases le_or_gt (morseNorm 5 y ^ 2) (r₀ ^ 2 / 8) with h | h
  · have hb : 1 / 2 ≤ ModelField.bump r₀ y := by
      apply smoothTransition_ge_half
      have h4 : 4 * morseNorm 5 y ^ 2 / r₀ ^ 2 ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    have hle : morseNorm 5 y ≤ r₀ / 2 := by nlinarith
    nlinarith
  · have : r₀ ≤ 3 * morseNorm 5 y := by nlinarith
    nlinarith

/-- The negative part in index one is the single `uq` coordinate. -/
private theorem norm_negPart_sq_of_k_one {k : ℕ} (hk : k ≤ 5) (hk1 : k = 1)
    (y : Fin 5 → ℝ) :
    ‖negPart hk y‖ ^ 2 = supportUq hk hk1 y ^ 2 := by
  have h1 : ‖negPart hk y‖ ^ 2 = ∑ i : Fin k, (negPart hk y i) ^ 2 := by
    simpa using (EuclideanSpace.real_norm_sq_eq (negPart hk y))
  rw [h1]
  subst hk1
  rw [Fin.sum_univ_one]
  simp only [supportUq]
  congr 1

/-- In index zero the negative part vanishes, so the Morse norm is the norm of
the positive part. -/
private theorem norm_negPart_eq_zero_of_k_zero {k : ℕ} (hk : k ≤ 5) (hk0 : k = 0)
    (y : Fin 5 → ℝ) : ‖negPart hk y‖ = 0 := by
  subst hk0
  apply norm_eq_zero.mpr
  ext i
  exact i.elim0

/-- The index-one Morse norm squared is `uq²` plus the positive-part norm
squared. -/
private theorem morseNorm_sq_eq_supportUq_of_k_one {k : ℕ} (hk : k ≤ 5)
    (hk1 : k = 1) (y : Fin 5 → ℝ) :
    morseNorm 5 y ^ 2 = supportUq hk hk1 y ^ 2 + ‖posPart hk y‖ ^ 2 := by
  rw [morseNorm_sq_eq_negPart_add_posPart hk,
    norm_negPart_sq_of_k_one hk hk1 y]

/-- The axial support coordinate is continuous. -/
private theorem continuous_supportAxial (e₁ : Fin 5 → ℝ) :
    Continuous (supportAxial e₁) := by
  unfold supportAxial
  exact (EuclideanSpace.equiv (Fin 5) ℝ).symm.continuous.inner continuous_const

/-- The transverse squared support is continuous. -/
private theorem continuous_supportPerpSq (e₁ : Fin 5 → ℝ) :
    Continuous (supportPerpSq e₁) := by
  unfold supportPerpSq
  exact (continuous_morseNorm.pow 2).sub ((continuous_supportAxial e₁).pow 2)

/-- The index-one negative coordinate is continuous. -/
private theorem continuous_supportUq {k : ℕ} (hk : k ≤ 5) (hk1 : k = 1) :
    Continuous (supportUq hk hk1) := by
  have h : supportUq hk hk1 =
      fun y : Fin 5 → ℝ =>
        (EuclideanSpace.proj (⟨0, by omega⟩ : Fin k) ∘L
          ModelField.negPartL hk) y := rfl
  rw [h]
  exact (EuclideanSpace.proj (⟨0, by omega⟩ : Fin k) ∘L
    ModelField.negPartL hk).continuous

/-- Squared norm of the positive part is continuous. -/
private theorem continuous_normSq_posPart {k : ℕ} (hk : k ≤ 5) :
    Continuous (fun y : Fin 5 → ℝ => ‖posPart hk y‖ ^ 2) :=
  ((continuous_posPart hk).norm).pow 2

/-- The actual closed `p` conical support region is closed. -/
private theorem isClosed_pSupportRegion (δ τ : ℝ) (e₁ : Fin 5 → ℝ) (ρB : ℝ) :
    IsClosed (pSupportRegion δ τ e₁ ρB) := by
  unfold pSupportRegion
  exact (isClosed_le continuous_morseNorm continuous_const).inter
    ((isClosed_le (continuous_supportPerpSq e₁)
      ((continuous_const.mul ((continuous_supportAxial e₁).pow 2)).add
        continuous_const)).inter
      (isClosed_le continuous_const (continuous_supportAxial e₁)))

/-- The actual closed `p` conical support region is compact, from its norm
bound and closedness. -/
private theorem isCompact_pSupportRegion (δ τ : ℝ) (e₁ : Fin 5 → ℝ) (ρB : ℝ) :
    IsCompact (pSupportRegion δ τ e₁ ρB) :=
  (isCompact_morseNorm_le ρB).of_isClosed_subset
    (isClosed_pSupportRegion δ τ e₁ ρB) fun _ hy => hy.1

/-- The actual closed `q` conical support region is closed. -/
private theorem isClosed_qSupportRegion {k : ℕ} (hk : k ≤ 5) (hk1 : k = 1)
    (δ τ σ uB : ℝ) : IsClosed (qSupportRegion hk hk1 δ τ σ uB) := by
  unfold qSupportRegion
  exact (isClosed_le ((continuous_supportUq hk hk1).pow 2) continuous_const).inter
    ((isClosed_le (continuous_normSq_posPart hk)
      ((continuous_const.mul ((continuous_supportUq hk hk1).pow 2)).add
        continuous_const)).inter
      (isClosed_le continuous_const
        (continuous_const.mul (continuous_supportUq hk hk1))))

/-- The concrete norm-squared bound for the `q` support region. -/
private theorem morseNorm_sq_le_of_mem_qSupportRegion {k : ℕ} (hk : k ≤ 5)
    (hk1 : k = 1) {δ τ σ uB : ℝ} {y : Fin 5 → ℝ}
    (hy : y ∈ qSupportRegion hk hk1 δ τ σ uB) :
    morseNorm 5 y ^ 2 ≤ uB ^ 2 + τ ^ 2 * uB ^ 2 + 2 * δ ^ 2 := by
  obtain ⟨h1, h2, _⟩ := hy
  rw [morseNorm_sq_eq_supportUq_of_k_one hk hk1]
  have hτ : 0 ≤ τ ^ 2 := sq_nonneg τ
  have h3 : τ ^ 2 * supportUq hk hk1 y ^ 2 ≤ τ ^ 2 * uB ^ 2 := by
    gcongr
  nlinarith

/-- The actual closed `q` conical support region is compact, from the concrete
norm-squared bound and closedness. -/
private theorem isCompact_qSupportRegion {k : ℕ} (hk : k ≤ 5) (hk1 : k = 1)
    (δ τ σ uB : ℝ) : IsCompact (qSupportRegion hk hk1 δ τ σ uB) := by
  refine (isCompact_morseNorm_le
    (Real.sqrt (uB ^ 2 + τ ^ 2 * uB ^ 2 + 2 * δ ^ 2))).of_isClosed_subset
    (isClosed_qSupportRegion hk hk1 δ τ σ uB) fun y hy => ?_
  have h := morseNorm_sq_le_of_mem_qSupportRegion hk hk1 hy
  exact (Real.le_sqrt (morseNorm_nonneg y) ((sq_nonneg _).trans h)).2 h

/-- The exact unchanged target.  The block above is a compiled helper
checkpoint; this theorem is the actual target closure. -/
theorem nativeCancelSupportTarget_proof :
    nativeCancelSupportTarget (P := P) (U := U) (g := g) (a := a) (b := b) := by
  intro p q D F hg hp hq hkp hkq ε hε hcst hlt
  dsimp only
  let rp := (D.chart p hp).r₀
  let rq := (D.chart q hq).r₀
  let eps1 := (rp ^ 2 / 2 + ε) / 2
  let eps2 := (rq ^ 2 / 2 + ε) / 2
  let c1 := g p + eps1
  let c2 := g q - eps2
  let eta := min (eps1 - rp ^ 2 / 2) (eps2 - rq ^ 2 / 2) / 2
  let mprime := 3 / rp + 3 / rq + 1
  let lo1 := c1 - eta / 4
  let lo2 := c1 + eta / 4
  let hi1 := c2 - eta / 4
  let hi2 := c2 + eta / 4
  let rhoA := Real.sqrt (2 * eps1 - eta / 2)
  let rhoB := Real.sqrt (2 * eps1 + eta / 2)
  let uA := Real.sqrt (2 * eps2 - eta / 2)
  let uB := Real.sqrt (2 * eps2 + eta / 2)
  have hrp : 0 < rp := (D.chart p hp).hr₀
  have hrq : 0 < rq := (D.chart q hq).hr₀
  have h8p : 8 * ε < (D.rm p hp) ^ 2 := (hcst p hp).2
  have h8q : 8 * ε < (D.rm q hq) ^ 2 := (hcst q hq).2
  have B := CancellationBufferTargets.nativeCancellationBuffers D F hg hp hq hε hcst hlt
  have he1lo : rp ^ 2 / 2 < eps1 := B.eps_left.1
  have he1lt : eps1 < ε := B.eps_left.2.1
  have he1pos : 0 < eps1 := B.eps_left.2.2
  have he2lo : rq ^ 2 / 2 < eps2 := B.eps_right.1
  have he2lt : eps2 < ε := B.eps_right.2.1
  have he2pos : 0 < eps2 := B.eps_right.2.2
  have hc12 : c1 < c2 := B.c_lt
  have heta_pos : 0 < eta := B.eta_pos
  have heta_left : eta < eps1 - rp ^ 2 / 2 := B.eta_left
  have heta_right : eta < eps2 - rq ^ 2 / 2 := B.eta_right
  have hpq : p ≠ q := by
    intro hpq
    subst hpq
    have hchart : D.chart p hp = D.chart p hq := by
      rw [Subsingleton.elim hp hq]
    rw [hchart, hkq] at hkp
    exact Nat.zero_ne_one hkp.symm
  have h3rp : 0 < 3 / rp := div_pos (by norm_num) hrp
  have h3rq : 0 < 3 / rq := div_pos (by norm_num) hrq
  have hm1 : 3 / rp < mprime := by
    dsimp only [mprime]
    linarith
  have hm2 : 3 / rq < mprime := by
    dsimp only [mprime]
    linarith
  have hmpos : 0 < mprime := by
    dsimp only [mprime]
    linarith
  have hthetap : ∀ y : Fin 5 → ℝ,
      ModelField.theta rp y * morseNorm 5 y < mprime := fun y =>
    lt_of_le_of_lt (theta_mul_morseNorm_le_five hrp y) hm1
  have hthetaq : ∀ y : Fin 5 → ℝ,
      ModelField.theta rq y * morseNorm 5 y < mprime := fun y =>
    lt_of_le_of_lt (theta_mul_morseNorm_le_five hrq y) hm2
  have heps1_rel : eps1 - rp ^ 2 / 2 = ε - eps1 := by
    dsimp only [eps1]
    ring
  have heps2_rel : eps2 - rq ^ 2 / 2 = ε - eps2 := by
    dsimp only [eps2]
    ring
  have heta1 : eta < ε - eps1 := by linarith [heta_left, heps1_rel]
  have heta2 : eta < ε - eps2 := by linarith [heta_right, heps2_rel]
  have hc21 : c2 - c1 = (g q - g p) - eps1 - eps2 := by
    dsimp only [c1, c2]
    ring
  have hgap : 2 * eta < c2 - c1 := by
    rw [hc21]
    nlinarith [hlt, heta1, heta2]
  have hlo12 : lo1 < lo2 := by
    dsimp only [lo1, lo2]
    linarith [heta_pos]
  have hlo2hi1 : lo2 < hi1 := by
    dsimp only [lo2, hi1]
    linarith [hgap]
  have hhi12 : hi1 < hi2 := by
    dsimp only [hi1, hi2]
    linarith [heta_pos]
  have hradA : 0 < 2 * eps1 - eta / 2 := by
    nlinarith [heta_left, heta_pos, sq_nonneg rp]
  have hradB : 0 < 2 * eps1 + eta / 2 := by
    nlinarith [he1pos, heta_pos]
  have hradC : 0 < 2 * eps2 - eta / 2 := by
    nlinarith [heta_right, heta_pos, sq_nonneg rq]
  have hradD : 0 < 2 * eps2 + eta / 2 := by
    nlinarith [he2pos, heta_pos]
  have hrhoA_sq_eq : rhoA ^ 2 = 2 * eps1 - eta / 2 := by
    dsimp only [rhoA]
    rw [Real.sq_sqrt hradA.le]
  have hrhoB_sq_eq : rhoB ^ 2 = 2 * eps1 + eta / 2 := by
    dsimp only [rhoB]
    rw [Real.sq_sqrt hradB.le]
  have huA_sq_eq : uA ^ 2 = 2 * eps2 - eta / 2 := by
    dsimp only [uA]
    rw [Real.sq_sqrt hradC.le]
  have huB_sq_eq : uB ^ 2 = 2 * eps2 + eta / 2 := by
    dsimp only [uB]
    rw [Real.sq_sqrt hradD.le]
  have hrhoApos : 0 < rhoA := Real.sqrt_pos.2 hradA
  have hrp_lt_rhoA : rp < rhoA := by
    change rp < Real.sqrt (2 * eps1 - eta / 2)
    rw [Real.lt_sqrt hrp.le]
    nlinarith [heta_left, heta_pos, sq_nonneg rp]
  have hrhoA_lt_rhoB : rhoA < rhoB := by
    change Real.sqrt (2 * eps1 - eta / 2) < Real.sqrt (2 * eps1 + eta / 2)
    exact Real.sqrt_lt_sqrt hradA.le (by linarith [heta_pos])
  have hrhoBpos : 0 < rhoB := hrhoApos.trans hrhoA_lt_rhoB
  have hradB_lt : 2 * eps1 + eta / 2 < 2 * ε := by
    nlinarith [he1lt, heta1]
  have hrhoB_sq_lt : rhoB ^ 2 < 2 * ε := by
    rw [hrhoB_sq_eq]
    exact hradB_lt
  have hrhoB_lt_rm : rhoB < D.rm p hp := by
    have hsq : rhoB ^ 2 < (D.rm p hp) ^ 2 := by
      rw [hrhoB_sq_eq]
      nlinarith [hradB_lt, h8p, hε]
    have htmp : rhoB < Real.sqrt ((D.rm p hp) ^ 2) := by
      rw [Real.lt_sqrt hrhoBpos.le]
      exact hsq
    rwa [Real.sqrt_sq (D.rm_pos p hp).le] at htmp
  have hrhoB_le_R : rhoB ≤ (D.chart p hp).R :=
    (hrhoB_lt_rm.trans_le (D.hrm p hp).2).le
  have hannp : 0 < rhoA ∧ rp < rhoA ∧ rhoA < rhoB ∧ rhoB ^ 2 < 2 * ε ∧
      rhoB < D.rm p hp ∧ rhoB ≤ (D.chart p hp).R :=
    ⟨hrhoApos, hrp_lt_rhoA, hrhoA_lt_rhoB, hrhoB_sq_lt, hrhoB_lt_rm,
      hrhoB_le_R⟩
  have huApos : 0 < uA := Real.sqrt_pos.2 hradC
  have hrq_lt_uA : rq < uA := by
    change rq < Real.sqrt (2 * eps2 - eta / 2)
    rw [Real.lt_sqrt hrq.le]
    nlinarith [heta_right, heta_pos, sq_nonneg rq]
  have huA_lt_uB : uA < uB := by
    change Real.sqrt (2 * eps2 - eta / 2) < Real.sqrt (2 * eps2 + eta / 2)
    exact Real.sqrt_lt_sqrt hradC.le (by linarith [heta_pos])
  have huBpos : 0 < uB := huApos.trans huA_lt_uB
  have hradD_lt : 2 * eps2 + eta / 2 < 2 * ε := by
    nlinarith [he2lt, heta2]
  have huB_sq_lt : uB ^ 2 < 2 * ε := by
    rw [huB_sq_eq]
    exact hradD_lt
  have huB_lt_rm : uB < D.rm q hq := by
    have hsq : uB ^ 2 < (D.rm q hq) ^ 2 := by
      rw [huB_sq_eq]
      nlinarith [hradD_lt, h8q, hε]
    have htmp : uB < Real.sqrt ((D.rm q hq) ^ 2) := by
      rw [Real.lt_sqrt huBpos.le]
      exact hsq
    rwa [Real.sqrt_sq (D.rm_pos q hq).le] at htmp
  have huB_le_R : uB ≤ (D.chart q hq).R :=
    (huB_lt_rm.trans_le (D.hrm q hq).2).le
  have hannq : 0 < uA ∧ rq < uA ∧ uA < uB ∧ uB ^ 2 < 2 * ε ∧
      uB < D.rm q hq ∧ uB ≤ (D.chart q hq).R :=
    ⟨huApos, hrq_lt_uA, huA_lt_uB, huB_sq_lt, huB_lt_rm, huB_le_R⟩
  have hrhoA_target : rhoA ^ 2 = 2 * (lo1 - g p) := by
    rw [hrhoA_sq_eq]
    dsimp only [lo1]
    ring
  have hrhoB_target : rhoB ^ 2 = 2 * (lo2 - g p) := by
    rw [hrhoB_sq_eq]
    dsimp only [lo2]
    ring
  have huA_target : uA ^ 2 = 2 * (g q - hi2) := by
    rw [huA_sq_eq]
    dsimp only [hi2]
    ring
  have huB_target : uB ^ 2 = 2 * (g q - hi1) := by
    rw [huB_sq_eq]
    dsimp only [hi1]
    ring
  have hp_ann : ∀ y : Fin 5 → ℝ, rhoA ≤ morseNorm 5 y →
      morseNorm 5 y ≤ rhoB → g ((D.chart p hp).χ y) ∈ Icc lo1 lo2 := by
    intro y hyA hyB
    have hyR : morseNorm 5 y ≤ (D.chart p hp).R := hyB.trans hrhoB_le_R
    have hgform : g ((D.chart p hp).χ y) = g p + morseNorm 5 y ^ 2 / 2 := by
      rw [(D.chart p hp).hnorm y hyR, morseNormalForm_split]
      have hneg : ‖negPart (D.chart p hp).hk y‖ = 0 :=
        norm_negPart_eq_zero_of_k_zero (D.chart p hp).hk hkp y
      have hsq : morseNorm 5 y ^ 2 = ‖posPart (D.chart p hp).hk y‖ ^ 2 := by
        simpa [hneg] using
          (morseNorm_sq_eq_negPart_add_posPart (D.chart p hp).hk y)
      rw [hneg]
      simp only [zero_pow two_ne_zero, zero_add, sub_zero]
      nlinarith
    have hAsq : rhoA ^ 2 ≤ morseNorm 5 y ^ 2 :=
      pow_le_pow_left₀ hrhoApos.le hyA 2
    have hBsq : morseNorm 5 y ^ 2 ≤ rhoB ^ 2 :=
      pow_le_pow_left₀ (morseNorm_nonneg y) hyB 2
    rw [hgform]
    constructor
    · nlinarith [hAsq, hrhoA_target]
    · nlinarith [hBsq, hrhoB_target]
  have hq_ann : ∀ y : Fin 5 → ℝ, posPart (D.chart q hq).hk y = 0 →
      uA ≤ |supportUq (D.chart q hq).hk hkq y| →
      |supportUq (D.chart q hq).hk hkq y| ≤ uB →
      g ((D.chart q hq).χ y) ∈ Icc hi1 hi2 := by
    intro y hpos huA huB
    have hsq : morseNorm 5 y ^ 2 =
        supportUq (D.chart q hq).hk hkq y ^ 2 := by
      simpa [hpos] using
        (morseNorm_sq_eq_supportUq_of_k_one (D.chart q hq).hk hkq y)
    have hnorm_eq : morseNorm 5 y =
        |supportUq (D.chart q hq).hk hkq y| := by
      have hsq' : morseNorm 5 y ^ 2 =
          |supportUq (D.chart q hq).hk hkq y| ^ 2 := by
        rw [hsq, sq_abs]
      exact (sq_eq_sq₀ (morseNorm_nonneg y) (abs_nonneg _)).mp hsq'
    have hyR : morseNorm 5 y ≤ (D.chart q hq).R := by
      rw [hnorm_eq]
      exact huB.trans (huB_lt_rm.trans_le (D.hrm q hq).2).le
    have hqform : g ((D.chart q hq).χ y) =
        g q - supportUq (D.chart q hq).hk hkq y ^ 2 / 2 := by
      rw [(D.chart q hq).hnorm y hyR, morseNormalForm_split]
      rw [hpos, norm_zero, zero_pow two_ne_zero, zero_sub,
        norm_negPart_sq_of_k_one (D.chart q hq).hk hkq]
      ring
    have hAsq : uA ^ 2 ≤ supportUq (D.chart q hq).hk hkq y ^ 2 := by
      have h := pow_le_pow_left₀ huApos.le huA 2
      rwa [sq_abs] at h
    have hBsq : supportUq (D.chart q hq).hk hkq y ^ 2 ≤ uB ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) huB 2
      rwa [sq_abs] at h
    have h_hi1 : hi1 = g q - uB ^ 2 / 2 := by
      rw [huB_sq_eq]
      dsimp only [hi1, c2]
      ring
    have h_hi2 : hi2 = g q - uA ^ 2 / 2 := by
      rw [huA_sq_eq]
      dsimp only [hi2, c2]
      ring
    rw [hqform]
    constructor
    · rw [h_hi1]
      nlinarith [hBsq]
    · rw [h_hi2]
      nlinarith [hAsq]
  refine ⟨hm1, hm2, hmpos, hthetap, hthetaq, hlo12, hlo2hi1, hhi12,
    hannp, hannq, hrhoA_target, hrhoB_target, huA_target, huB_target,
    hp_ann, hq_ann, ?_⟩
  intro δ τ σ e₁ hδ h4ε hτ hτ2 he₁norm hσ
  have hKpnorm : ∀ y ∈ pSupportRegion δ τ e₁ rhoB,
      morseNorm 5 y ^ 2 < 3 * ε ∧ morseNorm 5 y < D.rm p hp ∧
      morseNorm 5 y ≤ (D.chart p hp).R := by
    intro y hy
    have hy1 : morseNorm 5 y ≤ rhoB := hy.1
    have hsq : morseNorm 5 y ^ 2 ≤ rhoB ^ 2 :=
      pow_le_pow_left₀ (morseNorm_nonneg y) hy1 2
    have h3 : morseNorm 5 y ^ 2 < 3 * ε := by
      nlinarith [hsq, hrhoB_sq_lt, hε]
    exact ⟨h3, hy1.trans_lt hrhoB_lt_rm,
      (hy1.trans_lt hrhoB_lt_rm).le.trans (D.hrm p hp).2⟩
  have hKqnorm : ∀ y ∈ qSupportRegion (D.chart q hq).hk hkq δ τ σ uB,
      morseNorm 5 y ^ 2 ≤ uB ^ 2 + τ ^ 2 * uB ^ 2 + 2 * δ ^ 2 ∧
      morseNorm 5 y ^ 2 < 3 * ε ∧ morseNorm 5 y < D.rm q hq ∧
      morseNorm 5 y ≤ (D.chart q hq).R := by
    intro y hy
    have hqsq := morseNorm_sq_le_of_mem_qSupportRegion (D.chart q hq).hk hkq hy
    have ht : τ ^ 2 * uB ^ 2 ≤ (1 / 4) * uB ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hτ2 (sq_nonneg uB)]
    have h5 : (5 / 4) * uB ^ 2 < (5 / 4) * (2 * ε) :=
      mul_lt_mul_of_pos_left huB_sq_lt (by norm_num)
    have hδ2 : 2 * δ ^ 2 < ε / 2 := by nlinarith [h4ε]
    have h3 : morseNorm 5 y ^ 2 < 3 * ε := by
      nlinarith [hqsq, ht, h5, hδ2]
    have h3rm : morseNorm 5 y ^ 2 < (D.rm q hq) ^ 2 := by
      nlinarith [h3, h8q, hε]
    have hlt : morseNorm 5 y < D.rm q hq := by
      have hsqrt : morseNorm 5 y < Real.sqrt ((D.rm q hq) ^ 2) := by
        rw [Real.lt_sqrt (morseNorm_nonneg y)]
        exact h3rm
      rwa [Real.sqrt_sq (D.rm_pos q hq).le] at hsqrt
    exact ⟨hqsq, h3, hlt, hlt.le.trans (D.hrm q hq).2⟩
  have hKpball : pSupportRegion δ τ e₁ rhoB ⊆
      Metric.ball 0 (D.chart p hp).R' := by
    intro y hy
    exact (D.chart p hp).mem_ball_of_le (hy.1.trans hrhoB_le_R)
  have hKqball : qSupportRegion (D.chart q hq).hk hkq δ τ σ uB ⊆
      Metric.ball 0 (D.chart q hq).R' := by
    intro y hy
    exact (D.chart q hq).mem_ball_of_le ((hKqnorm y hy).2.2.2)
  have hKpsrc : pSupportRegion δ τ e₁ rhoB ⊆ (D.chart p hp).χ.source :=
    fun y hy => (D.chart p hp).hball (hKpball hy)
  have hKqsrc : qSupportRegion (D.chart q hq).hk hkq δ τ σ uB ⊆
      (D.chart q hq).χ.source :=
    fun y hy => (D.chart q hq).hball (hKqball hy)
  have hKpimgc : IsCompact ((D.chart p hp).χ ''
      pSupportRegion δ τ e₁ rhoB) :=
    (isCompact_pSupportRegion δ τ e₁ rhoB).image_of_continuousOn
      ((D.chart p hp).χ.continuousOn.mono hKpsrc)
  have hKqimgc : IsCompact ((D.chart q hq).χ ''
      qSupportRegion (D.chart q hq).hk hkq δ τ σ uB) :=
    (isCompact_qSupportRegion (D.chart q hq).hk hkq δ τ σ uB).image_of_continuousOn
      ((D.chart q hq).χ.continuousOn.mono hKqsrc)
  have hKpint : ∀ x ∈ (D.chart p hp).χ '' pSupportRegion δ τ e₁ rhoB,
      nativeModel.IsInteriorPoint x := by
    intro x hx
    exact morseNormalChart_ball_interior (D.chart p hp) (image_mono hKpball hx)
  have hKqint : ∀ x ∈ (D.chart q hq).χ ''
      qSupportRegion (D.chart q hq).hk hkq δ τ σ uB,
      nativeModel.IsInteriorPoint x := by
    intro x hx
    exact morseNormalChart_ball_interior (D.chart q hq) (image_mono hKqball hx)
  have hdisj : Disjoint ((D.chart p hp).χ '' pSupportRegion δ τ e₁ rhoB)
      ((D.chart q hq).χ '' qSupportRegion (D.chart q hq).hk hkq δ τ σ uB) :=
    (D.disjoint p hp q hq hpq).mono (image_mono hKpball) (image_mono hKqball)
  exact ⟨isCompact_pSupportRegion δ τ e₁ rhoB,
    isCompact_qSupportRegion (D.chart q hq).hk hkq δ τ σ uB,
    hKpnorm, hKqnorm, hKpball, hKqball, hKpsrc, hKqsrc, hKpimgc, hKqimgc,
    hKpint, hKqint, hdisj⟩

end Poincare4D.NativeRelativeCriticalSwap.NativeCancelSupportTargets
