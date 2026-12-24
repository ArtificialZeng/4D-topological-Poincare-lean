import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SmoothMorseLayerAdaptedFlow5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 2B Step 1 (Part D) — Exact `Obs`-Avoidance, Annular Smooth Belt Spheres (`beltAnn`),
Attaching Tubes (`attach2`), and Exterior Gradient Flow (`loFlow`)

Given `D : AdaptedMorse2StripData5D` and `O : ObstacleAvoidingFlow5D D`, this module proves:
1. The exact upward/downward `clObsSet D`-avoidance lemmas (`up_from_tube_coords_exact`,
   `down_from_rawTubePt_inner_buffer`, `down_from_outerTube_and_attach_exact`).
2. Genuine `AnnularCInfFramedSphere M_b ∅` belt spheres `beltAnn` with **bijective `fderiv`** at
   every `θ : SphereS2` and exact identity `loTube p (w, θ) = (beltAnn p).extMap (θ.1, (1/2) • w.1)`.
3. Pairwise disjoint, closed, locally finite attaching tubes `attach2Map p` on `M_a` and radius-2
   belt tubes `loTube p` on `M_b`.
4. Exact global trajectory dichotomy outside `⋃ p, intBelt p` / `⋃ p, intAttach p` and the
   exterior regular gradient flow homeomorphism `loFlow` matching at every handle corner!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

section RawHandleAndAvoidance5D

/-- Raw standard 2-handle body inside Morse chart `D.φ p`:
`(D.φ p).symm '' (prodEucIso 2 3 '' StdHandle23 (D.ε p))`. -/
def rawHandle2
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (p : CritInStrip5D F a b) : Set X :=
  (D.φ p).symm '' (prodEucIso 2 3 '' StdHandle23 (D.ε p))

/-- Point on the bottom face `∂_- rawHandle2 D p` (at constant height `v - D.ε p`) indexed by `ModelA2`. -/
def rawAttachPt
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (p : CritInStrip5D F a b) (q : ModelA2) : X :=
  (D.φ p).symm (prodEucIso 2 3 ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩).1)

/-- Point on the extended radius-2 belt slice `{‖v‖² = D.ε p, ‖u‖² ≤ 8 * D.ε p}` inside `D.φ p`. -/
def rawTubePt
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (p : CritInStrip5D F a b)
    (w : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3) : X :=
  (D.φ p).symm (prodEucIso 2 3 (Real.sqrt (2 * D.ε p) • w.1, Real.sqrt (D.ε p) • θ.1))

lemma stdHandle23_norm_sq_le
    {ε : ℝ} (_hε : 0 < ε) {q : Euc 2 × Euc 3} (hq : q ∈ StdHandle23 ε) :
    ‖prodEucIso 2 3 q‖ ^ 2 ≤ 3 * ε := by
  rw [prodEucIso_norm_sq]
  have h1 : -ε ≤ -‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := hq.1
  have h2 : ‖q.2‖ ^ 2 ≤ ε := hq.2
  linarith

lemma rawHandle2_sub_halfBall
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b) (p : CritInStrip5D F a b) :
    rawHandle2 D p ⊆ (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2) := by
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  refine ⟨prodEucIso 2 3 q, ?_, rfl⟩
  rw [Metric.mem_ball, dist_zero_right]
  have h1 := stdHandle23_norm_sq_le (D.ε_pos p) hq
  have h2 := D.ε_le_R p
  have hRp := D.R_pos p
  nlinarith [norm_nonneg (prodEucIso 2 3 q)]

lemma rawHandle2_F_bounds
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (p : CritInStrip5D F a b) {x : X} (hx : x ∈ rawHandle2 D p) :
    v - D.ε p ≤ F x ∧ F x ≤ v + D.ε p := by
  rcases hx with ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  have hmem : prodEucIso 2 3 q ∈ (D.φ p).target := by
    have h1 := stdHandle23_norm_sq_le (D.ε_pos p) hq
    have h2 := D.ε_le_R p; have hRp := D.R_pos p
    exact D.cbR_sub_tgt p (Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]; nlinarith [norm_nonneg (prodEucIso 2 3 q)]))
  rw [D.φ_quad p _ hmem, morseQuad_prodEucIso_23]
  have hlo : -D.ε p ≤ -‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := hq.1
  have hhi : ‖q.2‖ ^ 2 ≤ D.ε p := hq.2
  unfold morseModel
  constructor <;> linarith [sq_nonneg ‖q.1‖]

lemma rawTubePt_coord_norm_sq
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (p : CritInStrip5D F a b)
    (w : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3) :
    ‖Real.sqrt (2 * D.ε p) • w.1‖ ^ 2 = 2 * D.ε p * ‖w.1‖ ^ 2 ∧
    ‖Real.sqrt (D.ε p) • θ.1‖ ^ 2 = D.ε p ∧
    ‖prodEucIso 2 3 (Real.sqrt (2 * D.ε p) • w.1, Real.sqrt (D.ε p) • θ.1)‖ ^ 2 ≤ 9 * D.ε p := by
  have hε := D.ε_pos p
  have hw : ‖w.1‖ ≤ 2 := mem_closedBall_zero_iff.mp w.2
  have hθ : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hn1 : ‖Real.sqrt (2 * D.ε p) • w.1‖ ^ 2 = 2 * D.ε p * ‖w.1‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity)]
  have hn2 : ‖Real.sqrt (D.ε p) • θ.1‖ ^ 2 = D.ε p := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hε.le, hθ]; ring
  refine ⟨hn1, hn2, ?_⟩
  rw [prodEucIso_norm_sq, hn1, hn2]
  have hwsq : ‖w.1‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg w.1]
  nlinarith

lemma rawTubePt_mem_halfBall
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (p : CritInStrip5D F a b)
    (w : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3) :
    prodEucIso 2 3 (Real.sqrt (2 * D.ε p) • w.1, Real.sqrt (D.ε p) • θ.1) ∈
      Metric.ball (0 : Euc5) (D.R p / 2) := by
  rw [Metric.mem_ball, dist_zero_right]
  have h9 := (rawTubePt_coord_norm_sq D p w θ).2.2
  have hεR := D.ε_le_R p; have hRp := D.R_pos p
  nlinarith [norm_nonneg (prodEucIso 2 3 (Real.sqrt (2 * D.ε p) • w.1, Real.sqrt (D.ε p) • θ.1))]

lemma F_rawTubePt
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (p : CritInStrip5D F a b)
    (w : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3) :
    F (rawTubePt D p w θ) = v + D.ε p * (1 - 2 * ‖w.1‖ ^ 2) := by
  have hmem : prodEucIso 2 3 (Real.sqrt (2 * D.ε p) • w.1, Real.sqrt (D.ε p) • θ.1) ∈ (D.φ p).target :=
    D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith [D.R_pos p])
      (Metric.ball_subset_closedBall (rawTubePt_mem_halfBall D p w θ)))
  unfold rawTubePt
  rw [D.φ_quad p _ hmem, morseQuad_prodEucIso_23]
  unfold morseModel
  rw [(rawTubePt_coord_norm_sq D p w θ).1, (rawTubePt_coord_norm_sq D p w θ).2.1]
  ring

lemma rawTubePt_u_sq_le_16
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (p : CritInStrip5D F a b)
    (w : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3) :
    ‖Real.sqrt (2 * D.ε p) • w.1‖ ^ 2 ≤ 16 * D.ε p := by
  rw [(rawTubePt_coord_norm_sq D p w θ).1]
  have hw : ‖w.1‖ ≤ 2 := mem_closedBall_zero_iff.mp w.2
  have hwsq : ‖w.1‖ ^ 2 ≤ 4 := by nlinarith only [hw, norm_nonneg w.1]
  nlinarith only [hwsq, D.ε_pos p]

lemma F_rawTubePt_mem_Icc
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (p : CritInStrip5D F a b)
    (w : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3) :
    a ≤ F (rawTubePt D p w θ) ∧ F (rawTubePt D p w θ) ≤ b := by
  rw [F_rawTubePt D p w θ]
  have hw : ‖w.1‖ ≤ 2 := mem_closedBall_zero_iff.mp w.2
  have hwsq : ‖w.1‖ ^ 2 ≤ 4 := by nlinarith only [hw, norm_nonneg w.1]
  have h1 : D.ε p ≤ (v - a) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_left (v - a) (b - v)])
  have h2 : D.ε p ≤ (b - v) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_right (v - a) (b - v)])
  constructor
  · nlinarith only [hwsq, h1, D.ε_pos p]
  · nlinarith only [sq_nonneg ‖w.1‖, h2, D.ε_pos p]

lemma F_rawAttachPt
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (p : CritInStrip5D F a b) (q : ModelA2) :
    F (rawAttachPt D p q) = v - D.ε p := by
  let pt := (stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩
  have hmod : morseModel 2 3 pt.1 = -D.ε p := by
    have h := (stdHandle23HomeoModelH2Cap_attach (D.ε_pos p) pt).mp
    rw [(stdHandle23HomeoModelH2Cap (D.ε_pos p)).apply_symm_apply] at h
    exact h q.2
  have hnsq : ‖prodEucIso 2 3 pt.1‖ ^ 2 ≤ 3 * D.ε p := stdHandle23_norm_sq_le (D.ε_pos p) pt.2
  have hlt : ‖prodEucIso 2 3 pt.1‖ < D.R p / 2 := by
    have hεR := D.ε_le_R p; have hRp := D.R_pos p
    nlinarith [norm_nonneg (prodEucIso 2 3 pt.1)]
  have hmem : prodEucIso 2 3 pt.1 ∈ (D.φ p).target :=
    D.cbR_sub_tgt p (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith [D.R_pos p]))
  change F ((D.φ p).symm (prodEucIso 2 3 pt.1)) = v - D.ε p
  rw [D.φ_quad p _ hmem, morseQuad_prodEucIso_23, hmod]; ring

/-- Open annulus `(D.φ p).symm '' (ball 0 (R p / 2) \ closedBall 0 (√(ε p / 4)))` inside `B_p`. -/
def openMorseAnnulus
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (p : CritInStrip5D F a b) : Set X :=
  (D.φ p).symm '' (Metric.ball (0 : Euc5) (D.R p / 2) \ Metric.closedBall (0 : Euc5) (Real.sqrt (D.ε p / 4)))

lemma isOpen_openMorseAnnulus
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b) (p : CritInStrip5D F a b) :
    IsOpen (openMorseAnnulus D p) := by
  let A : Set Euc5 := Metric.ball (0 : Euc5) (D.R p / 2) \ Metric.closedBall (0 : Euc5) (Real.sqrt (D.ε p / 4))
  have hA_open : IsOpen A := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hA_sub : A ⊆ (D.φ p).target := fun y hy =>
    D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hy.1))
  have hEq : openMorseAnnulus D p = (D.φ p).source ∩ (D.φ p) ⁻¹' A := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(D.φ p).map_target (hA_sub hy), by rw [Set.mem_preimage, (D.φ p).right_inv (hA_sub hy)]; exact hy⟩
    · rintro ⟨hx, hφx⟩
      exact ⟨D.φ p x, hφx, (D.φ p).left_inv hx⟩
  rw [hEq]
  exact (D.φ p).continuousOn.isOpen_inter_preimage (D.φ p).open_source hA_open

lemma mem_clObsSet_of_mem_BR_iff
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (p : CritInStrip5D F a b) {y : Euc5} (hy : y ∈ Metric.closedBall (0 : Euc5) (D.R p)) :
    (D.φ p).symm y ∈ clObsSet D ↔ y ∈ Metric.closedBall (0 : Euc5) (Real.sqrt (D.ε p / 4)) := by
  constructor
  · intro h
    rcases Set.mem_iUnion.mp h with ⟨q, z, hz, hzEq⟩
    have hq_eq : q = p := by
      by_contra hne
      have hzR : z ∈ Metric.closedBall (0 : Euc5) (D.R q) :=
        Metric.closedBall_subset_closedBall (by linarith [sqrt_eps_div_four_lt_half_R D q, D.R_pos q]) hz
      exact Set.disjoint_left.mp (D.BR_disj hne) ⟨z, hzR, rfl⟩ ⟨y, hy, hzEq.symm⟩
    subst hq_eq
    have hz_tgt : z ∈ (D.φ q).target :=
      D.cbR_sub_tgt q (Metric.closedBall_subset_closedBall
        (by linarith [sqrt_eps_div_four_lt_half_R D q, D.R_pos q]) hz)
    have hzy : z = y := by
      have h1 := congrArg (D.φ q) hzEq
      rw [(D.φ q).right_inv hz_tgt, (D.φ q).right_inv (D.cbR_sub_tgt q hy)] at h1
      exact h1
    rwa [← hzy]
  · intro h
    exact Set.mem_iUnion.mpr ⟨p, y, h, rfl⟩

lemma mem_obsSet_of_mem_BR_iff
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (p : CritInStrip5D F a b) {y : Euc5} (hy : y ∈ Metric.closedBall (0 : Euc5) (D.R p)) :
    (D.φ p).symm y ∈ obsSet D ↔ y ∈ Metric.ball (0 : Euc5) (Real.sqrt (D.ε p / 4)) := by
  constructor
  · intro h
    rcases Set.mem_iUnion.mp h with ⟨q, z, hz, hzEq⟩
    have hq_eq : q = p := by
      by_contra hne
      have hzR : z ∈ Metric.closedBall (0 : Euc5) (D.R q) :=
        Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall (by linarith [sqrt_eps_div_four_lt_half_R D q, D.R_pos q])) hz
      exact Set.disjoint_left.mp (D.BR_disj hne) ⟨z, hzR, rfl⟩ ⟨y, hy, hzEq.symm⟩
    subst hq_eq
    have hz_tgt : z ∈ (D.φ q).target :=
      D.cbR_sub_tgt q (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith [sqrt_eps_div_four_lt_half_R D q, D.R_pos q])) hz)
    have hzy : z = y := by
      have h1 := congrArg (D.φ q) hzEq
      rw [(D.φ q).right_inv hz_tgt, (D.φ q).right_inv (D.cbR_sub_tgt q hy)] at h1
      exact h1
    rwa [← hzy]
  · intro h
    exact Set.mem_iUnion.mpr ⟨p, y, h, rfl⟩

lemma halfBall_closure_of_openAnnulus_limit
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (p : CritInStrip5D F a b) {γ : ℝ → X} (hγ_cont : Continuous γ)
    {s₁ s₂ : ℝ} (hs : s₁ < s₂)
    (hin : ∀ τ ∈ Set.Ico s₁ s₂, γ τ ∈ openMorseAnnulus D p) :
    γ s₂ ∈ (D.φ p).symm ''
      (Metric.closedBall (0 : Euc5) (D.R p / 2) \ Metric.ball (0 : Euc5) (Real.sqrt (D.ε p / 4))) := by
  let K : Set X := (D.φ p).symm ''
    (Metric.closedBall (0 : Euc5) (D.R p / 2) \ Metric.ball (0 : Euc5) (Real.sqrt (D.ε p / 4)))
  have hK_cpt : IsCompact K := by
    have hsub : Metric.closedBall (0 : Euc5) (D.R p / 2) \ Metric.ball (0 : Euc5) (Real.sqrt (D.ε p / 4)) ⊆
        (D.φ p).target := fun y hy =>
      D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) hy.1)
    exact ((isCompact_closedBall (0 : Euc5) _).diff Metric.isOpen_ball).image_of_continuousOn
      ((D.φ p).continuousOn_symm.mono hsub)
  have hK_cl : IsClosed K := hK_cpt.isClosed
  have hpre_cl : IsClosed (γ ⁻¹' K) := hK_cl.preimage hγ_cont
  have hsub : Set.Ico s₁ s₂ ⊆ γ ⁻¹' K := fun τ hτ => by
    rcases hin τ hτ with ⟨y, ⟨hy1, hy2⟩, hyEq⟩
    exact ⟨y, ⟨Metric.ball_subset_closedBall hy1, fun h => hy2 (Metric.ball_subset_closedBall h)⟩, hyEq⟩
  have hs₂_cl : s₂ ∈ closure (Set.Ico s₁ s₂) := by
    rw [closure_Ico hs.ne]; exact ⟨hs.le, le_rfl⟩
  exact (closure_minimal hsub hpre_cl) hs₂_cl

lemma halfBall_closure_of_openAnnulus_limit_left
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (p : CritInStrip5D F a b) {γ : ℝ → X} (hγ_cont : Continuous γ)
    {s₁ s₂ : ℝ} (hs : s₁ < s₂)
    (hin : ∀ τ ∈ Set.Ioc s₁ s₂, γ τ ∈ openMorseAnnulus D p) :
    γ s₁ ∈ (D.φ p).symm ''
      (Metric.closedBall (0 : Euc5) (D.R p / 2) \ Metric.ball (0 : Euc5) (Real.sqrt (D.ε p / 4))) := by
  let K : Set X := (D.φ p).symm ''
    (Metric.closedBall (0 : Euc5) (D.R p / 2) \ Metric.ball (0 : Euc5) (Real.sqrt (D.ε p / 4)))
  have hK_cl : IsClosed K := by
    have hsub : Metric.closedBall (0 : Euc5) (D.R p / 2) \ Metric.ball (0 : Euc5) (Real.sqrt (D.ε p / 4)) ⊆
        (D.φ p).target := fun y hy =>
      D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) hy.1)
    exact (((isCompact_closedBall (0 : Euc5) _).diff Metric.isOpen_ball).image_of_continuousOn
      ((D.φ p).continuousOn_symm.mono hsub)).isClosed
  have hsub : Set.Ioc s₁ s₂ ⊆ γ ⁻¹' K := fun τ hτ => by
    rcases hin τ hτ with ⟨y, ⟨hy1, hy2⟩, hyEq⟩
    exact ⟨y, ⟨Metric.ball_subset_closedBall hy1, fun h => hy2 (Metric.ball_subset_closedBall h)⟩, hyEq⟩
  have hs₁_cl : s₁ ∈ closure (Set.Ioc s₁ s₂) := by
    rw [closure_Ioc hs.ne]; exact ⟨le_rfl, hs.le⟩
  exact (closure_minimal hsub (hK_cl.preimage hγ_cont)) hs₁_cl

set_option maxHeartbeats 1200000 in
/-- **Master Upward Lemma (`up_from_tube_coords_exact`)**:
Starting from ANY `(u₀, v₀) : Euc 2 × Euc 3` with `‖u₀‖² ≤ 16 * D.ε p` and `‖v₀‖² = D.ε p`
inside `D.φ p`:
1. On `[0, t_hi]` (`t_hi = (v + 10 * D.ε p) - F z₀`), the trajectory stays strictly inside
   `openMorseAnnulus D p` (hence avoids `clObsSet D`),
2. At `t_hi`, it lands **IDENTICALLY** at `morse23FlowToConstLevel (D.ε p) (10 * D.ε p) u₀ v₀`,
3. On the entire upward interval `[0, b - F z₀]`, it avoids `clObsSet D` AND never hits any
   `rawHandle2 D q` or `{‖u‖² ≤ 16 * D.ε q, ‖v‖² = D.ε q}` for any `q ≠ p`! -/
theorem up_from_tube_coords_exact
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (_hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D)
    (p : CritInStrip5D F a b)
    {u₀ : Euc 2} {v₀ : Euc 3} (hu₀ : ‖u₀‖ ^ 2 ≤ 16 * D.ε p) (hv₀ : ‖v₀‖ ^ 2 = D.ε p)
    {N : ℕ} (hzr : r_sm ((D.φ p).symm (prodEucIso 2 3 (u₀, v₀))) < slabCut (2 * N + 2)) :
    let z₀ : X := (D.φ p).symm (prodEucIso 2 3 (u₀, v₀))
    let t_hi : ℝ := (v + 10 * D.ε p) - F z₀
    let t_top : ℝ := b - F z₀
    0 ≤ t_hi ∧ t_hi ≤ t_top ∧
    (∀ τ ∈ Set.Icc 0 t_hi, O.Φ_N N τ z₀ ∈ openMorseAnnulus D p) ∧
    O.Φ_N N t_hi z₀ = (D.φ p).symm (prodEucIso 2 3 (morse23FlowToConstLevel (D.ε p) (10 * D.ε p) u₀ v₀)) ∧
    (∀ τ ∈ Set.Icc 0 t_top, O.Φ_N N τ z₀ ∉ clObsSet D) ∧
    (∀ τ ∈ Set.Icc 0 t_top, ∀ q : CritInStrip5D F a b, q ≠ p →
      ∀ (uq : Euc 2) (vq : Euc 3), ‖uq‖ ^ 2 ≤ 16 * D.ε q → ‖vq‖ ^ 2 ≤ D.ε q →
        O.Φ_N N τ z₀ ≠ (D.φ q).symm (prodEucIso 2 3 (uq, vq))) := by
  intro z₀ t_hi t_top
  have hε := D.ε_pos p
  have hεR := D.ε_le_R p
  have hεgap := D.ε_le_gap p
  have hRp := D.R_pos p
  have hy0_sq : ‖prodEucIso 2 3 (u₀, v₀)‖ ^ 2 ≤ 17 * D.ε p := by
    rw [prodEucIso_norm_sq, hv₀]; linarith
  have hy0_ball : prodEucIso 2 3 (u₀, v₀) ∈ Metric.ball (0 : Euc5) (D.R p / 2) := by
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith [norm_nonneg (prodEucIso 2 3 (u₀, v₀))]
  have hy0_cbR : prodEucIso 2 3 (u₀, v₀) ∈ Metric.closedBall (0 : Euc5) (D.R p) :=
    Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hy0_ball)
  have hy0_tgt : prodEucIso 2 3 (u₀, v₀) ∈ (D.φ p).target := D.cbR_sub_tgt p hy0_cbR
  have hy0_not_clObs : prodEucIso 2 3 (u₀, v₀) ∉ Metric.closedBall (0 : Euc5) (Real.sqrt (D.ε p / 4)) := by
    rw [Metric.mem_closedBall, dist_zero_right, not_le]
    have hsq : Real.sqrt (D.ε p / 4) ^ 2 < ‖prodEucIso 2 3 (u₀, v₀)‖ ^ 2 := by
      rw [Real.sq_sqrt (by positivity), prodEucIso_norm_sq, hv₀]; linarith [sq_nonneg ‖u₀‖]
    nlinarith [Real.sqrt_nonneg (D.ε p / 4), norm_nonneg (prodEucIso 2 3 (u₀, v₀))]
  have hz0_ann : z₀ ∈ openMorseAnnulus D p := ⟨prodEucIso 2 3 (u₀, v₀), ⟨hy0_ball, hy0_not_clObs⟩, rfl⟩
  have hFz0 : F z₀ = v - ‖u₀‖ ^ 2 + D.ε p := by
    change F ((D.φ p).symm (prodEucIso 2 3 (u₀, v₀))) = _
    rw [D.φ_quad p _ hy0_tgt, morseQuad_prodEucIso_23]; unfold morseModel; rw [hv₀]; ring
  have hFz0_ge : a ≤ F z₀ := by
    have : D.ε p ≤ (v - a) / 4000 := hεgap.trans (by linarith [min_le_left (v - a) (b - v)])
    linarith
  have hFz0_le : F z₀ ≤ b := by
    have : D.ε p ≤ (b - v) / 4000 := hεgap.trans (by linarith [min_le_right (v - a) (b - v)])
    linarith [sq_nonneg ‖u₀‖]
  have ht_hi_nn : 0 ≤ t_hi := by dsimp only [t_hi]; rw [hFz0]; linarith [sq_nonneg ‖u₀‖]
  have ht_hi_le : t_hi ≤ t_top := by
    have : D.ε p ≤ (b - v) / 4000 := hεgap.trans (by linarith [min_le_right (v - a) (b - v)])
    dsimp only [t_hi, t_top]; linarith
  have hγ_cont : Continuous (fun τ => O.Φ_N N τ z₀) :=
    (O.ΦN_sm N).continuous.comp (continuous_id.prodMk continuous_const)
  -- Step 1: Stay strictly inside `openMorseAnnulus D p` on `[0, t_hi]`!
  have hstay_hi : ∀ τ ∈ Set.Icc 0 t_hi, O.Φ_N N τ z₀ ∈ openMorseAnnulus D p := by
    by_contra hnot
    push Not at hnot
    let Bad : Set ℝ := {τ ∈ Set.Icc 0 t_hi | O.Φ_N N τ z₀ ∉ openMorseAnnulus D p}
    have hBad_ne : Bad.Nonempty := by rcases hnot with ⟨τ, hτ, hno⟩; exact ⟨τ, hτ, hno⟩
    have hBad_cl : IsClosed Bad := isClosed_Icc.inter ((isOpen_openMorseAnnulus D p).isClosed_compl.preimage hγ_cont)
    let τ₁ : ℝ := sInf Bad
    have hτ₁_mem : τ₁ ∈ Bad := hBad_cl.csInf_mem hBad_ne ⟨0, fun _ h => h.1.1⟩
    have hτ₁_pos : 0 < τ₁ := lt_of_le_of_ne hτ₁_mem.1.1 fun h0 => by
      have h0' := hτ₁_mem.2; rw [← h0, O.ΦN_zero N] at h0'; exact h0' hz0_ann
    have hin_Ico : ∀ τ ∈ Set.Ico 0 τ₁, O.Φ_N N τ z₀ ∈ openMorseAnnulus D p := fun τ hτ => by
      by_contra hno
      exact not_lt.mpr (csInf_le (s := Bad) ⟨0, fun _ h => h.1.1⟩ ⟨⟨hτ.1, hτ.2.le.trans hτ₁_mem.1.2⟩, hno⟩) hτ.2
    have hlim : O.Φ_N N τ₁ z₀ ∈ (D.φ p).symm ''
        (Metric.closedBall (0 : Euc5) (D.R p / 2) \ Metric.ball (0 : Euc5) (Real.sqrt (D.ε p / 4))) :=
      halfBall_closure_of_openAnnulus_limit D p hγ_cont hτ₁_pos hin_Ico
    have hin_cb : ∀ τ ∈ Set.Icc 0 τ₁, O.Φ_N N τ z₀ ∈ (D.φ p).symm ''
        (Metric.closedBall (0 : Euc5) (D.R p / 2) \ Metric.ball (0 : Euc5) (Real.sqrt (D.ε p / 4))) := by
      intro τ hτ
      rcases eq_or_lt_of_le hτ.2 with rfl | hlt
      · exact hlim
      · rcases hin_Ico τ ⟨hτ.1, hlt⟩ with ⟨y, ⟨hy1, hy2⟩, hyEq⟩
        exact ⟨y, ⟨Metric.ball_subset_closedBall hy1, fun h => hy2 (Metric.ball_subset_closedBall h)⟩, hyEq⟩
    have havoid : ∀ τ ∈ Set.uIcc 0 τ₁, O.Φ_N N τ z₀ ∉ obsSet D := fun τ hτ => by
      rw [Set.uIcc_of_le hτ₁_pos.le] at hτ
      rcases hin_cb τ hτ with ⟨y, ⟨hy1, hy2⟩, hyEq⟩
      rw [← hyEq, mem_obsSet_of_mem_BR_iff D p (Metric.closedBall_subset_closedBall (by linarith) hy1)]
      exact hy2
    have htr := O.trap_N N z₀ τ₁ hzr hFz0_ge hFz0_le (by linarith) (by linarith [hτ₁_mem.1.2, ht_hi_le]) havoid
    have hin_ne0 : ∀ τ ∈ Set.Icc 0 τ₁, O.Φ_N N τ z₀ ∈ (D.φ p).symm ''
        (Metric.closedBall (0 : Euc5) (D.R p / 2) \ {0}) := fun τ hτ => by
      rcases hin_cb τ hτ with ⟨y, ⟨hy1, hy2⟩, hyEq⟩
      refine ⟨y, ⟨hy1, fun h0 => hy2 ?_⟩, hyEq⟩
      rw [h0]; exact Metric.mem_ball_self (Real.sqrt_pos.mpr (by positivity))
    have hexact := O.morse23_exact_on_segment hF_sm hτ₁_pos.le
      (fun τ hτ => (htr τ (by rwa [Set.uIcc_of_le hτ₁_pos.le])).2.2) hin_ne0
    dsimp only at hexact
    let y₁ : Euc5 := D.φ p (O.Φ_N N τ₁ z₀)
    let u₁ : Euc 2 := ((prodEucIso 2 3).symm y₁).1
    let v₁ : Euc 3 := ((prodEucIso 2 3).symm y₁).2
    have hy0_eq : D.φ p (O.Φ_N N 0 z₀) = prodEucIso 2 3 (u₀, v₀) := by
      rw [O.ΦN_zero N]; exact (D.φ p).right_inv hy0_tgt
    have hu0_eq : ((prodEucIso 2 3).symm (D.φ p (O.Φ_N N 0 z₀))).1 = u₀ := by
      rw [hy0_eq, (prodEucIso 2 3).symm_apply_apply]
    have hv0_eq : ((prodEucIso 2 3).symm (D.φ p (O.Φ_N N 0 z₀))).2 = v₀ := by
      rw [hy0_eq, (prodEucIso 2 3).symm_apply_apply]
    have hmono := hexact.2.1 0 ⟨le_rfl, hτ₁_pos.le⟩ τ₁ ⟨hτ₁_pos.le, le_rfl⟩ hτ₁_pos.le
    rw [hu0_eq, hv0_eq] at hmono
    have hF1 : F (O.Φ_N N τ₁ z₀) = F z₀ + τ₁ := (htr τ₁ (by rw [Set.uIcc_of_le hτ₁_pos.le]; exact ⟨hτ₁_pos.le, le_rfl⟩)).2.1
    rcases hlim with ⟨y₁', ⟨hy₁'_cb, hy₁'_out⟩, hy₁'_eq⟩
    have hy₁'_tgt : y₁' ∈ (D.φ p).target := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hy₁'_cb)
    have hy₁_eq : y₁ = y₁' := by dsimp only [y₁]; rw [← hy₁'_eq, (D.φ p).right_inv hy₁'_tgt]
    have hmod1 : -‖u₁‖ ^ 2 + ‖v₁‖ ^ 2 ≤ 10 * D.ε p := by
      have hq := D.φ_quad p y₁' hy₁'_tgt
      rw [hy₁'_eq, hF1, ← hy₁_eq] at hq
      have hiso : prodEucIso 2 3 (u₁, v₁) = y₁ := (prodEucIso 2 3).apply_symm_apply y₁
      rw [← hiso, morseQuad_prodEucIso_23] at hq
      unfold morseModel at hq
      linarith [hτ₁_mem.1.2]
    have hny1_sq : ‖y₁‖ ^ 2 = ‖u₁‖ ^ 2 + ‖v₁‖ ^ 2 := by
      have hiso : prodEucIso 2 3 (u₁, v₁) = y₁ := (prodEucIso 2 3).apply_symm_apply y₁
      rw [← hiso, prodEucIso_norm_sq]
    have hny1_lt : ‖y₁'‖ < D.R p / 2 := by
      rw [← hy₁_eq]
      have hsq : ‖y₁‖ ^ 2 < (D.R p / 2) ^ 2 := by nlinarith
      nlinarith [norm_nonneg y₁]
    have hny1_gt : Real.sqrt (D.ε p / 4) < ‖y₁'‖ := by
      rw [← hy₁_eq]
      have hsq : Real.sqrt (D.ε p / 4) ^ 2 < ‖y₁‖ ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; linarith [sq_nonneg ‖u₁‖]
      nlinarith [Real.sqrt_nonneg (D.ε p / 4), norm_nonneg y₁]
    exact hτ₁_mem.2 ⟨y₁', ⟨Metric.mem_ball.mpr (by rwa [dist_zero_right]),
      fun h => not_lt.mpr (by simpa [Metric.mem_closedBall, dist_zero_right] using h) hny1_gt⟩, hy₁'_eq⟩
  -- Step 2: Exact landing at `t_hi` via `O.morse23_exact_on_segment` + `morse23_ratio_eq_flowFactor`!
  have havoid_hi : ∀ τ ∈ Set.uIcc 0 t_hi, O.Φ_N N τ z₀ ∉ obsSet D := fun τ hτ => by
    rw [Set.uIcc_of_le ht_hi_nn] at hτ
    rcases hstay_hi τ hτ with ⟨y, ⟨hy1, hy2⟩, hyEq⟩
    rw [← hyEq, mem_obsSet_of_mem_BR_iff D p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hy1))]
    exact fun h => hy2 (Metric.ball_subset_closedBall h)
  have htr_hi := O.trap_N N z₀ t_hi hzr hFz0_ge hFz0_le (by linarith) (by linarith [ht_hi_le]) havoid_hi
  have hland_hi : O.Φ_N N t_hi z₀ =
      (D.φ p).symm (prodEucIso 2 3 (morse23FlowToConstLevel (D.ε p) (10 * D.ε p) u₀ v₀)) := by
    have hin_ne0 : ∀ τ ∈ Set.Icc 0 t_hi, O.Φ_N N τ z₀ ∈ (D.φ p).symm ''
        (Metric.closedBall (0 : Euc5) (D.R p / 2) \ {0}) := fun τ hτ => by
      rcases hstay_hi τ hτ with ⟨y, ⟨hy1, hy2⟩, hyEq⟩
      exact ⟨y, ⟨Metric.ball_subset_closedBall hy1, fun h0 => hy2 (by rw [h0]; exact Metric.mem_closedBall_self (Real.sqrt_nonneg _))⟩, hyEq⟩
    have hexact := O.morse23_exact_on_segment hF_sm ht_hi_nn
      (fun τ hτ => (htr_hi τ (by rwa [Set.uIcc_of_le ht_hi_nn])).2.2) hin_ne0
    dsimp only at hexact
    have hy0_eq : D.φ p (O.Φ_N N 0 z₀) = prodEucIso 2 3 (u₀, v₀) := by
      rw [O.ΦN_zero N]; exact (D.φ p).right_inv hy0_tgt
    have hu0_eq : ((prodEucIso 2 3).symm (D.φ p (O.Φ_N N 0 z₀))).1 = u₀ := by
      rw [hy0_eq, (prodEucIso 2 3).symm_apply_apply]
    have hv0_eq : ((prodEucIso 2 3).symm (D.φ p (O.Φ_N N 0 z₀))).2 = v₀ := by
      rw [hy0_eq, (prodEucIso 2 3).symm_apply_apply]
    have hv0_ne : ((prodEucIso 2 3).symm (D.φ p (O.Φ_N N 0 z₀))).2 ≠ 0 := by
      rw [hv0_eq]; intro h0; rw [h0, norm_zero] at hv₀; linarith
    have hray := hexact.2.2 hv0_ne t_hi ⟨ht_hi_nn, le_rfl⟩
    have hprod := hexact.1 t_hi ⟨ht_hi_nn, le_rfl⟩
    rw [hu0_eq, hv0_eq] at hray hprod
    rcases hstay_hi t_hi ⟨ht_hi_nn, le_rfl⟩ with ⟨y_hi, ⟨hy_hi_b, _⟩, hy_hi_eq⟩
    have hy_hi_tgt : y_hi ∈ (D.φ p).target :=
      D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hy_hi_b))
    have hφ_hi : D.φ p (O.Φ_N N t_hi z₀) = y_hi := by rw [← hy_hi_eq, (D.φ p).right_inv hy_hi_tgt]
    let u_hi : Euc 2 := ((prodEucIso 2 3).symm y_hi).1
    let v_hi : Euc 3 := ((prodEucIso 2 3).symm y_hi).2
    have hF_hi : F (O.Φ_N N t_hi z₀) = v + 10 * D.ε p := by
      have h1 := (htr_hi t_hi (by rw [Set.uIcc_of_le ht_hi_nn]; exact ⟨ht_hi_nn, le_rfl⟩)).2.1
      dsimp only [t_hi] at h1; linarith
    have hmod_hi : -‖u_hi‖ ^ 2 + ‖v_hi‖ ^ 2 = 10 * D.ε p := by
      have hq := D.φ_quad p y_hi hy_hi_tgt
      rw [hy_hi_eq, hF_hi] at hq
      have hiso : prodEucIso 2 3 (u_hi, v_hi) = y_hi := (prodEucIso 2 3).apply_symm_apply y_hi
      rw [← hiso, morseQuad_prodEucIso_23] at hq
      unfold morseModel at hq; linarith
    rw [hφ_hi] at hray hprod
    have hrat := morse23_ratio_eq_flowFactor hε (by positivity : (0 : ℝ) < 10 * D.ε p)
      hv₀ hprod hmod_hi hray.1
    rw [hrat] at hray
    have hpair_eq : (u_hi, v_hi) = morse23FlowToConstLevel (D.ε p) (10 * D.ε p) u₀ v₀ :=
      Prod.ext hray.2.1 hray.2.2
    have hy_eq_iso : y_hi = prodEucIso 2 3 (morse23FlowToConstLevel (D.ε p) (10 * D.ε p) u₀ v₀) := by
      rw [← hpair_eq]; exact ((prodEucIso 2 3).apply_symm_apply y_hi).symm
    rw [← hy_hi_eq, hy_eq_iso]
  -- Step 3: Prove `∀ τ ∈ [0, t_top]`, `O.Φ_N N τ z₀ ∉ clObsSet D` AND never hits bad sets in `q ≠ p`!
  -- First establish a single helper: if `τ₂ ∈ [0, t_top]` satisfies `∀ s ∈ [0, τ₂), O.Φ_N N s z₀ ∉ obsSet D`
  -- AND `O.Φ_N N τ₂ z₀ ∈ (D.φ q).symm '' closedBall 0 (D.R q)` for some `q ≠ p`,
  -- then `v + (D.R p / 2)² - 32 * D.ε p ≤ F (O.Φ_N N τ₂ z₀)`!
  have hcross_other_height : ∀ (τ₂ : ℝ), τ₂ ∈ Set.Icc 0 t_top →
      (∀ s ∈ Set.uIcc 0 τ₂, O.Φ_N N s z₀ ∉ obsSet D) →
      ∀ q : CritInStrip5D F a b, q ≠ p →
      O.Φ_N N τ₂ z₀ ∈ (D.φ q).symm '' Metric.closedBall (0 : Euc5) (D.R q) →
      v + (D.R p / 2) ^ 2 - 32 * D.ε p ≤ F (O.Φ_N N τ₂ z₀) ∧ D.ε q ≤ D.R p ^ 2 / 1000 := by
    intro τ₂ hτ₂ hav₂ q hqp hqB
    have htr₂ := O.trap_N N z₀ τ₂ hzr hFz0_ge hFz0_le (by linarith [hτ₂.1]) (by linarith [hτ₂.2]) hav₂
    have hreach := O.trap_slab_reach N p z₀ τ₂ (D.BR_sub_slab p ⟨prodEucIso 2 3 (u₀, v₀), hy0_cbR, rfl⟩)
      hzr hFz0_ge hFz0_le (by linarith [hτ₂.1]) (by linarith [hτ₂.2]) hav₂ τ₂
      (by rw [Set.uIcc_of_le hτ₂.1]; exact ⟨hτ₂.1, le_rfl⟩) q (D.BR_sub_slab q hqB)
    have hεq_le : D.ε q ≤ D.R p ^ 2 / 1000 := D.ε_le_near q p hreach.2
    -- Since `O.Φ_N N 0 z₀ ∈ openMorseAnnulus D p` and `O.Φ_N N τ₂ z₀ ∉ B_p` (disjoint from `B_q`!),
    -- take the first exit `τ_ex ∈ (0, τ₂]` from `openMorseAnnulus D p`!
    let Ex : Set ℝ := {s ∈ Set.Icc 0 τ₂ | O.Φ_N N s z₀ ∉ openMorseAnnulus D p}
    have hτ₂_not_ann : O.Φ_N N τ₂ z₀ ∉ openMorseAnnulus D p := fun hann => by
      rcases hann with ⟨y, ⟨hy1, _⟩, hyEq⟩
      exact Set.disjoint_left.mp (D.BR_disj hqp) hqB
        ⟨y, Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hy1), hyEq⟩
    have hEx_ne : Ex.Nonempty := ⟨τ₂, ⟨hτ₂.1, le_rfl⟩, hτ₂_not_ann⟩
    have hEx_cl : IsClosed Ex := isClosed_Icc.inter ((isOpen_openMorseAnnulus D p).isClosed_compl.preimage hγ_cont)
    let τ_ex : ℝ := sInf Ex
    have hτex_mem : τ_ex ∈ Ex := hEx_cl.csInf_mem hEx_ne ⟨0, fun _ h => h.1.1⟩
    have hτex_pos : 0 < τ_ex := lt_of_le_of_ne hτex_mem.1.1 fun h0 => by
      have h0' := hτex_mem.2; rw [← h0, O.ΦN_zero N] at h0'; exact h0' hz0_ann
    have hin_Ico : ∀ s ∈ Set.Ico 0 τ_ex, O.Φ_N N s z₀ ∈ openMorseAnnulus D p := fun s hs => by
      by_contra hno
      exact not_lt.mpr (csInf_le (s := Ex) ⟨0, fun _ h => h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hτex_mem.1.2⟩, hno⟩) hs.2
    have hlim := halfBall_closure_of_openAnnulus_limit D p hγ_cont hτex_pos hin_Ico
    have hin_ne0 : ∀ s ∈ Set.Icc 0 τ_ex, O.Φ_N N s z₀ ∈ (D.φ p).symm ''
        (Metric.closedBall (0 : Euc5) (D.R p / 2) \ {0}) := fun s hs => by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · rcases hlim with ⟨y, ⟨hy1, hy2⟩, hyEq⟩
        exact ⟨y, ⟨hy1, fun h0 => hy2 (by rw [h0]; exact Metric.mem_ball_self (Real.sqrt_pos.mpr (by positivity)))⟩, hyEq⟩
      · rcases hin_Ico s ⟨hs.1, hlt⟩ with ⟨y, ⟨hy1, hy2⟩, hyEq⟩
        exact ⟨y, ⟨Metric.ball_subset_closedBall hy1, fun h0 => hy2 (by rw [h0]; exact Metric.mem_closedBall_self (Real.sqrt_nonneg _))⟩, hyEq⟩
    have hexact := O.morse23_exact_on_segment hF_sm hτex_pos.le
      (fun s hs => (htr₂ s (by rw [Set.uIcc_of_le hτ₂.1]; exact ⟨hs.1, hs.2.trans hτex_mem.1.2⟩)).2.2) hin_ne0
    dsimp only at hexact
    have hmono := hexact.2.1 0 ⟨le_rfl, hτex_pos.le⟩ τ_ex ⟨hτex_pos.le, le_rfl⟩ hτex_pos.le
    have hy0_eq : D.φ p (O.Φ_N N 0 z₀) = prodEucIso 2 3 (u₀, v₀) := by
      rw [O.ΦN_zero N]; exact (D.φ p).right_inv hy0_tgt
    have hu0_eq : ((prodEucIso 2 3).symm (D.φ p (O.Φ_N N 0 z₀))).1 = u₀ := by
      rw [hy0_eq, (prodEucIso 2 3).symm_apply_apply]
    have hv0_eq : ((prodEucIso 2 3).symm (D.φ p (O.Φ_N N 0 z₀))).2 = v₀ := by
      rw [hy0_eq, (prodEucIso 2 3).symm_apply_apply]
    rw [hu0_eq, hv0_eq] at hmono
    rcases hlim with ⟨y_ex, ⟨hy_ex_cb, _⟩, hy_ex_eq⟩
    have hy_ex_tgt : y_ex ∈ (D.φ p).target := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hy_ex_cb)
    have hφ_ex : D.φ p (O.Φ_N N τ_ex z₀) = y_ex := by rw [← hy_ex_eq, (D.φ p).right_inv hy_ex_tgt]
    let u_ex : Euc 2 := ((prodEucIso 2 3).symm y_ex).1
    let v_ex : Euc 3 := ((prodEucIso 2 3).symm y_ex).2
    rw [hφ_ex] at hmono
    have hny_ex_sq : ‖y_ex‖ ^ 2 = ‖u_ex‖ ^ 2 + ‖v_ex‖ ^ 2 := by
      have hiso : prodEucIso 2 3 (u_ex, v_ex) = y_ex := (prodEucIso 2 3).apply_symm_apply y_ex
      rw [← hiso, prodEucIso_norm_sq]
    have hny_ex_eq : ‖y_ex‖ = D.R p / 2 := by
      refine le_antisymm (mem_closedBall_zero_iff.mp hy_ex_cb) ?_
      by_contra hlt; push Not at hlt
      have hgt : Real.sqrt (D.ε p / 4) < ‖y_ex‖ := by
        have hsq : Real.sqrt (D.ε p / 4) ^ 2 < ‖y_ex‖ ^ 2 := by
          rw [Real.sq_sqrt (by positivity), hny_ex_sq]; linarith [sq_nonneg ‖u_ex‖]
        nlinarith [Real.sqrt_nonneg (D.ε p / 4), norm_nonneg y_ex]
      exact hτex_mem.2 ⟨y_ex, ⟨Metric.mem_ball.mpr (by rwa [dist_zero_right]),
        fun h => not_lt.mpr (by simpa [Metric.mem_closedBall, dist_zero_right] using h) hgt⟩, hy_ex_eq⟩
    have hF_ex : v + (D.R p / 2) ^ 2 - 32 * D.ε p ≤ F (O.Φ_N N τ_ex z₀) := by
      have hq := D.φ_quad p y_ex hy_ex_tgt
      rw [hy_ex_eq] at hq
      have hiso : prodEucIso 2 3 (u_ex, v_ex) = y_ex := (prodEucIso 2 3).apply_symm_apply y_ex
      rw [← hiso, morseQuad_prodEucIso_23] at hq
      unfold morseModel at hq
      rw [hny_ex_eq] at hny_ex_sq
      rw [hq]
      linarith
    have hF_ex_val := (htr₂ τ_ex (by rw [Set.uIcc_of_le hτ₂.1]; exact ⟨hτex_pos.le, hτex_mem.1.2⟩)).2.1
    have hF_2_val := (htr₂ τ₂ (by rw [Set.uIcc_of_le hτ₂.1]; exact ⟨hτ₂.1, le_rfl⟩)).2.1
    exact ⟨by linarith [hτex_mem.1.2], hεq_le⟩
  -- Now `∀ τ ∈ [0, t_top], O.Φ_N N τ z₀ ∉ clObsSet D`:
  have havoid_all : ∀ τ ∈ Set.Icc 0 t_top, O.Φ_N N τ z₀ ∉ clObsSet D := by
    by_contra hnot; push Not at hnot
    let Hit : Set ℝ := {τ ∈ Set.Icc 0 t_top | O.Φ_N N τ z₀ ∈ clObsSet D}
    have hHit_ne : Hit.Nonempty := by rcases hnot with ⟨τ, hτ, hmem⟩; exact ⟨τ, hτ, hmem⟩
    have hHit_cl : IsClosed Hit :=
      isClosed_Icc.inter ((isClosed_clObsSet hr_cont hslab_mono hslab_unbdd hδ_pos D).preimage hγ_cont)
    let τ₂ : ℝ := sInf Hit
    have hτ₂_mem : τ₂ ∈ Hit := hHit_cl.csInf_mem hHit_ne ⟨0, fun _ h => h.1.1⟩
    have hτ₂_gt_hi : t_hi < τ₂ := by
      by_contra hle; push Not at hle
      rcases hstay_hi τ₂ ⟨hτ₂_mem.1.1, hle⟩ with ⟨y, ⟨hy1, hy2⟩, hyEq⟩
      have h1 := hτ₂_mem.2
      rw [← hyEq, mem_clObsSet_of_mem_BR_iff D p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hy1))] at h1
      exact hy2 h1
    have hav₂ : ∀ s ∈ Set.uIcc 0 τ₂, O.Φ_N N s z₀ ∉ obsSet D := fun s hs => by
      rw [Set.uIcc_of_le hτ₂_mem.1.1] at hs
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · -- At `τ₂`, `O.Φ_N N τ₂ z₀ ∉ obsSet D` since `obsSet D` is open and `s < τ₂` avoids `clObsSet D`!
        intro hobs
        have hev := hγ_cont.continuousAt.eventually ((isOpen_obsSet D).mem_nhds hobs)
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hev
        let s' : ℝ := max 0 (τ₂ - δ / 2)
        have hs'_lt : s' < τ₂ := max_lt (by linarith) (by linarith)
        have hs'_dist : dist s' τ₂ < δ := by
          rw [Real.dist_eq, abs_of_neg (by linarith)]
          have : τ₂ - δ / 2 ≤ s' := le_max_right _ _
          linarith
        have hs'_hit : s' ∈ Hit :=
          ⟨⟨le_max_left _ _, hs'_lt.le.trans hτ₂_mem.1.2⟩, obsSet_subset_clObsSet D (hδ_sub hs'_dist)⟩
        exact not_lt.mpr (csInf_le (s := Hit) ⟨0, fun _ h => h.1.1⟩ hs'_hit) hs'_lt
      · intro hobs
        exact not_lt.mpr (csInf_le (s := Hit) ⟨0, fun _ h => h.1.1⟩
          ⟨⟨hs.1, hlt.le.trans hτ₂_mem.1.2⟩, obsSet_subset_clObsSet D hobs⟩) hlt
    have htr₂ := O.trap_N N z₀ τ₂ hzr hFz0_ge hFz0_le (by linarith [hτ₂_mem.1.1]) (by linarith [hτ₂_mem.1.2]) hav₂
    rcases Set.mem_iUnion.mp hτ₂_mem.2 with ⟨q, yq, hyq_cb, hyq_eq⟩
    have hyq_cbR : yq ∈ Metric.closedBall (0 : Euc5) (D.R q) :=
      Metric.closedBall_subset_closedBall (by linarith [sqrt_eps_div_four_lt_half_R D q, D.R_pos q]) hyq_cb
    have hFq_le : F (O.Φ_N N τ₂ z₀) ≤ v + D.ε q / 4 := by
      rw [← hyq_eq, D.φ_quad q yq (D.cbR_sub_tgt q hyq_cbR), morseQuad_eq_pos_sub_neg]
      have hny : ‖yq‖ ≤ Real.sqrt (D.ε q / 4) := mem_closedBall_zero_iff.mp hyq_cb
      have hysq : ‖yq‖ ^ 2 ≤ D.ε q / 4 := by
        have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ D.ε q / 4 by linarith [D.ε_pos q])
        nlinarith [norm_nonneg yq, Real.sqrt_nonneg (D.ε q / 4)]
      have hsum : negNormSq 2 5 yq + posNormSq 2 5 yq = ‖yq‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
        simp [negNormSq, posNormSq, Finset.sum_filter, Fin.sum_univ_five, Real.norm_eq_abs]; ring
      have hneg_nn : 0 ≤ negNormSq 2 5 yq := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    by_cases hqp : q = p
    · subst hqp
      have hF_hi : v + 10 * D.ε q < F (O.Φ_N N τ₂ z₀) := by
        have h1 := (htr₂ τ₂ (by rw [Set.uIcc_of_le hτ₂_mem.1.1]; exact ⟨hτ₂_mem.1.1, le_rfl⟩)).2.1
        dsimp only [t_hi] at hτ₂_gt_hi; linarith
      linarith [D.ε_pos q]
    · obtain ⟨hF_ge, hεq_le⟩ := hcross_other_height τ₂ hτ₂_mem.1 hav₂ q hqp ⟨yq, hyq_cbR, hyq_eq⟩
      nlinarith [D.ε_pos q]
  refine ⟨ht_hi_nn, ht_hi_le, hstay_hi, hland_hi, havoid_all, ?_⟩
  -- Step 4: Disjointness from `{‖uq‖² ≤ 16 * D.ε q, ‖vq‖² ≤ D.ε q}` for ALL `q ≠ p`!
  intro τ hτ q hqp uq vq huq hvq hEq
  have hεq := D.ε_pos q; have hεqR := D.ε_le_R q; have hRq := D.R_pos q
  have hyq_cbR : prodEucIso 2 3 (uq, vq) ∈ Metric.closedBall (0 : Euc5) (D.R q) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖prodEucIso 2 3 (uq, vq)‖ ^ 2 ≤ 17 * D.ε q := by rw [prodEucIso_norm_sq]; linarith
    nlinarith [norm_nonneg (prodEucIso 2 3 (uq, vq))]
  have havτ : ∀ s ∈ Set.uIcc 0 τ, O.Φ_N N s z₀ ∉ obsSet D := fun s hs => by
    rw [Set.uIcc_of_le hτ.1] at hs
    exact fun h => havoid_all s ⟨hs.1, hs.2.trans hτ.2⟩ (obsSet_subset_clObsSet D h)
  obtain ⟨hF_ge, hεq_le⟩ := hcross_other_height τ hτ havτ q hqp ⟨prodEucIso 2 3 (uq, vq), hyq_cbR, hEq.symm⟩
  have hFq_le : F (O.Φ_N N τ z₀) ≤ v + D.ε q := by
    rw [hEq, D.φ_quad q _ (D.cbR_sub_tgt q hyq_cbR), morseQuad_prodEucIso_23]
    unfold morseModel; linarith [sq_nonneg ‖uq‖]
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **Inner Buffer Downward Lemma (`down_from_rawTubePt_inner_buffer`)**:
For `‖w.1‖ ≤ 1`, flowing DOWN from `rawTubePt D p w θ` by `τ ∈ [-(D.ε p / 2), 0]` stays
strictly inside `openMorseAnnulus D p` (hence avoids `clObsSet D`)! -/
theorem down_from_rawTubePt_inner_buffer
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D)
    (p : CritInStrip5D F a b)
    (w : Metric.closedBall (0 : Euc 2) 2) (hw1 : ‖w.1‖ ≤ 1) (θ : unitSphere 3)
    {N : ℕ} (hzr : r_sm (rawTubePt D p w θ) < slabCut (2 * N + 2)) :
    ∀ τ ∈ Set.Icc (-(D.ε p / 2)) 0, O.Φ_N N τ (rawTubePt D p w θ) ∈ openMorseAnnulus D p := by
  let z₀ : X := rawTubePt D p w θ
  let u₀ : Euc 2 := Real.sqrt (2 * D.ε p) • w.1
  let v₀ : Euc 3 := Real.sqrt (D.ε p) • θ.1
  have hε := D.ε_pos p; have hεR := D.ε_le_R p; have hεgap := D.ε_le_gap p; have hRp := D.R_pos p
  have hu0_sq : ‖u₀‖ ^ 2 = 2 * D.ε p * ‖w.1‖ ^ 2 := (rawTubePt_coord_norm_sq D p w θ).1
  have hv0_sq : ‖v₀‖ ^ 2 = D.ε p := (rawTubePt_coord_norm_sq D p w θ).2.1
  have hwsq : ‖w.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w.1]
  have hy0_ball : prodEucIso 2 3 (u₀, v₀) ∈ Metric.ball (0 : Euc5) (D.R p / 2) :=
    rawTubePt_mem_halfBall D p w θ
  have hy0_tgt : prodEucIso 2 3 (u₀, v₀) ∈ (D.φ p).target :=
    D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hy0_ball))
  have hz0_ann : z₀ ∈ openMorseAnnulus D p := by
    refine ⟨prodEucIso 2 3 (u₀, v₀), ⟨hy0_ball, ?_⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, not_le]
    have hsq : Real.sqrt (D.ε p / 4) ^ 2 < ‖prodEucIso 2 3 (u₀, v₀)‖ ^ 2 := by
      rw [Real.sq_sqrt (by positivity), prodEucIso_norm_sq, hv0_sq]; linarith [sq_nonneg ‖u₀‖]
    nlinarith [Real.sqrt_nonneg (D.ε p / 4), norm_nonneg (prodEucIso 2 3 (u₀, v₀))]
  have hFz0 : F z₀ = v + D.ε p * (1 - 2 * ‖w.1‖ ^ 2) := F_rawTubePt D p w θ
  have hFz0_ge : a + D.ε p / 2 ≤ F z₀ := by
    have : D.ε p ≤ (v - a) / 4000 := hεgap.trans (by linarith [min_le_left (v - a) (b - v)])
    nlinarith
  have hFz0_le : F z₀ ≤ b := by
    have : D.ε p ≤ (b - v) / 4000 := hεgap.trans (by linarith [min_le_right (v - a) (b - v)])
    nlinarith [sq_nonneg ‖w.1‖]
  have hγ_cont : Continuous (fun τ => O.Φ_N N τ z₀) :=
    (O.ΦN_sm N).continuous.comp (continuous_id.prodMk continuous_const)
  by_contra hnot; push Not at hnot
  let Bad : Set ℝ := {τ ∈ Set.Icc (-(D.ε p / 2)) 0 | O.Φ_N N τ z₀ ∉ openMorseAnnulus D p}
  have hBad_ne : Bad.Nonempty := by rcases hnot with ⟨τ, hτ, hno⟩; exact ⟨τ, hτ, hno⟩
  have hBad_cl : IsClosed Bad := isClosed_Icc.inter ((isOpen_openMorseAnnulus D p).isClosed_compl.preimage hγ_cont)
  let τ₁ : ℝ := sSup Bad
  have hτ₁_mem : τ₁ ∈ Bad := hBad_cl.csSup_mem hBad_ne ⟨0, fun _ h => h.1.2⟩
  have hτ₁_neg : τ₁ < 0 := lt_of_le_of_ne hτ₁_mem.1.2 fun h0 => by
    have h0' := hτ₁_mem.2; rw [h0, O.ΦN_zero N] at h0'; exact h0' hz0_ann
  have hin_Ioc : ∀ τ ∈ Set.Ioc τ₁ 0, O.Φ_N N τ z₀ ∈ openMorseAnnulus D p := fun τ hτ => by
    by_contra hno
    exact not_lt.mpr (le_csSup (s := Bad) ⟨0, fun _ h => h.1.2⟩ ⟨⟨hτ₁_mem.1.1.trans hτ.1.le, hτ.2⟩, hno⟩) hτ.1
  have hlim := halfBall_closure_of_openAnnulus_limit_left D p hγ_cont hτ₁_neg hin_Ioc
  have hin_cb : ∀ τ ∈ Set.Icc τ₁ 0, O.Φ_N N τ z₀ ∈ (D.φ p).symm ''
      (Metric.closedBall (0 : Euc5) (D.R p / 2) \ Metric.ball (0 : Euc5) (Real.sqrt (D.ε p / 4))) := by
    intro τ hτ
    rcases eq_or_lt_of_le hτ.1 with rfl | hlt
    · exact hlim
    · rcases hin_Ioc τ ⟨hlt, hτ.2⟩ with ⟨y, ⟨hy1, hy2⟩, hyEq⟩
      exact ⟨y, ⟨Metric.ball_subset_closedBall hy1, fun h => hy2 (Metric.ball_subset_closedBall h)⟩, hyEq⟩
  have havoid : ∀ τ ∈ Set.uIcc 0 τ₁, O.Φ_N N τ z₀ ∉ obsSet D := fun τ hτ => by
    rw [Set.uIcc_of_ge hτ₁_neg.le] at hτ
    rcases hin_cb τ hτ with ⟨y, ⟨hy1, hy2⟩, hyEq⟩
    rw [← hyEq, mem_obsSet_of_mem_BR_iff D p (Metric.closedBall_subset_closedBall (by linarith) hy1)]
    exact hy2
  have htr := O.trap_N N z₀ τ₁ hzr (by linarith) hFz0_le (by linarith [hτ₁_mem.1.1]) (by linarith) havoid
  have hin_ne0 : ∀ τ ∈ Set.Icc τ₁ 0, O.Φ_N N τ z₀ ∈ (D.φ p).symm ''
      (Metric.closedBall (0 : Euc5) (D.R p / 2) \ {0}) := fun τ hτ => by
    rcases hin_cb τ hτ with ⟨y, ⟨hy1, hy2⟩, hyEq⟩
    exact ⟨y, ⟨hy1, fun h0 => hy2 (by rw [h0]; exact Metric.mem_ball_self (Real.sqrt_pos.mpr (by positivity)))⟩, hyEq⟩
  have hexact := O.morse23_exact_on_segment hF_sm hτ₁_neg.le
    (fun τ hτ => (htr τ (by rwa [Set.uIcc_of_ge hτ₁_neg.le])).2.2) hin_ne0
  dsimp only at hexact
  have hmono := hexact.2.1 τ₁ ⟨le_rfl, hτ₁_neg.le⟩ 0 ⟨hτ₁_neg.le, le_rfl⟩ hτ₁_neg.le
  have hy0_eq : D.φ p (O.Φ_N N 0 z₀) = prodEucIso 2 3 (u₀, v₀) := by
    rw [O.ΦN_zero N]; exact (D.φ p).right_inv hy0_tgt
  have hu0_eq : ((prodEucIso 2 3).symm (D.φ p (O.Φ_N N 0 z₀))).1 = u₀ := by
    rw [hy0_eq, (prodEucIso 2 3).symm_apply_apply]
  have hv0_eq : ((prodEucIso 2 3).symm (D.φ p (O.Φ_N N 0 z₀))).2 = v₀ := by
    rw [hy0_eq, (prodEucIso 2 3).symm_apply_apply]
  rw [hu0_eq, hv0_eq] at hmono
  rcases hlim with ⟨y₁, ⟨hy₁_cb, _⟩, hy₁_eq⟩
  have hy₁_tgt : y₁ ∈ (D.φ p).target := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hy₁_cb)
  have hφ₁ : D.φ p (O.Φ_N N τ₁ z₀) = y₁ := by rw [← hy₁_eq, (D.φ p).right_inv hy₁_tgt]
  let u₁ : Euc 2 := ((prodEucIso 2 3).symm y₁).1
  let v₁ : Euc 3 := ((prodEucIso 2 3).symm y₁).2
  rw [hφ₁] at hmono
  have hF1 : F (O.Φ_N N τ₁ z₀) = F z₀ + τ₁ :=
    (htr τ₁ (by rw [Set.uIcc_of_ge hτ₁_neg.le]; exact ⟨le_rfl, hτ₁_neg.le⟩)).2.1
  have hmod1 : -‖u₁‖ ^ 2 + ‖v₁‖ ^ 2 = D.ε p - ‖u₀‖ ^ 2 + τ₁ := by
    have hq := D.φ_quad p y₁ hy₁_tgt
    rw [hy₁_eq, hF1, hFz0] at hq
    have hiso : prodEucIso 2 3 (u₁, v₁) = y₁ := (prodEucIso 2 3).apply_symm_apply y₁
    rw [← hiso, morseQuad_prodEucIso_23] at hq
    unfold morseModel at hq; linarith
  have hny1_sq : ‖y₁‖ ^ 2 = ‖u₁‖ ^ 2 + ‖v₁‖ ^ 2 := by
    have hiso : prodEucIso 2 3 (u₁, v₁) = y₁ := (prodEucIso 2 3).apply_symm_apply y₁
    rw [← hiso, prodEucIso_norm_sq]
  -- Exact bounds: `‖y₁‖² = 2‖u₁‖² + D.ε p - ‖u₀‖² + τ₁ ≥ ‖u₀‖² + D.ε p / 2 ≥ D.ε p / 2 > D.ε p / 4`
  -- AND `‖u₁‖² = ‖v₁‖² - (D.ε p - ‖u₀‖² + τ₁) ≤ D.ε p + ‖u₀‖² - D.ε p + D.ε p / 2 ≤ 2.5 * D.ε p`,
  -- so `‖y₁‖² ≤ 3.5 * D.ε p < (D.R p / 2)²`!
  have hny1_gt : Real.sqrt (D.ε p / 4) < ‖y₁‖ := by
    have hsq : Real.sqrt (D.ε p / 4) ^ 2 < ‖y₁‖ ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; linarith [hτ₁_mem.1.1, sq_nonneg ‖u₀‖]
    nlinarith [Real.sqrt_nonneg (D.ε p / 4), norm_nonneg y₁]
  have hny1_lt : ‖y₁‖ < D.R p / 2 := by
    have hsq : ‖y₁‖ ^ 2 < (D.R p / 2) ^ 2 := by nlinarith [hτ₁_mem.1.1]
    nlinarith [norm_nonneg y₁]
  exact hτ₁_mem.2 ⟨y₁, ⟨Metric.mem_ball.mpr (by rwa [dist_zero_right]),
    fun h => not_lt.mpr (by simpa [Metric.mem_closedBall, dist_zero_right] using h) hny1_gt⟩, hy₁_eq⟩

set_option maxHeartbeats 1200000 in
/-- **Master Downward Lemma (`down_from_lower_coords_exact`)**:
Unified downward theorem covering BOTH every attaching point `rawAttachPt D p q` AND every outer
belt-annulus point `rawTubePt D p w θ` (`1 ≤ ‖w.1‖ ≤ 2`)!
Whenever `D.ε p ≤ ‖u₀‖² ≤ 8 * D.ε p`, `‖v₀‖² ≤ D.ε p`, and `morseModel 2 3 (u₀, v₀) ≤ -D.ε p`:
flowing DOWN from `z₀ := (D.φ p).symm (prodEucIso 2 3 (u₀, v₀))` ALL THE WAY to `a` avoids
`clObsSet D`, never hits ANY `rawHandle2 D q` for `q ≠ p`, and for `τ < 0` never hits `rawHandle2 D p`! -/
theorem down_from_lower_coords_exact
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D)
    (p : CritInStrip5D F a b)
    {u₀ : Euc 2} {v₀ : Euc 3}
    (hu₀_lo : D.ε p ≤ ‖u₀‖ ^ 2) (hu₀_hi : ‖u₀‖ ^ 2 ≤ 8 * D.ε p)
    (hv₀_hi : ‖v₀‖ ^ 2 ≤ D.ε p) (hmod0 : morseModel 2 3 (u₀, v₀) ≤ -D.ε p)
    {N : ℕ} (hzr : r_sm ((D.φ p).symm (prodEucIso 2 3 (u₀, v₀))) < slabCut (2 * N + 2)) :
    let z₀ : X := (D.φ p).symm (prodEucIso 2 3 (u₀, v₀))
    let t_bot : ℝ := a - F z₀
    t_bot ≤ 0 ∧
    (∀ τ ∈ Set.Icc t_bot 0, O.Φ_N N τ z₀ ∉ clObsSet D) ∧
    (∀ τ ∈ Set.Icc t_bot 0, ∀ q : CritInStrip5D F a b, q ≠ p → O.Φ_N N τ z₀ ∉ rawHandle2 D q) ∧
    (∀ τ ∈ Set.Ico t_bot 0, O.Φ_N N τ z₀ ∉ rawHandle2 D p) := by
  intro z₀ t_bot
  have hε := D.ε_pos p; have hεR := D.ε_le_R p; have hεgap := D.ε_le_gap p; have hRp := D.R_pos p
  have hy0_sq : ‖prodEucIso 2 3 (u₀, v₀)‖ ^ 2 ≤ 9 * D.ε p := by rw [prodEucIso_norm_sq]; linarith
  have hy0_ball : prodEucIso 2 3 (u₀, v₀) ∈ Metric.ball (0 : Euc5) (D.R p / 2) := by
    rw [Metric.mem_ball, dist_zero_right]; nlinarith [norm_nonneg (prodEucIso 2 3 (u₀, v₀))]
  have hy0_cbR : prodEucIso 2 3 (u₀, v₀) ∈ Metric.closedBall (0 : Euc5) (D.R p) :=
    Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hy0_ball)
  have hy0_tgt : prodEucIso 2 3 (u₀, v₀) ∈ (D.φ p).target := D.cbR_sub_tgt p hy0_cbR
  have hz0_ann : z₀ ∈ openMorseAnnulus D p := by
    refine ⟨prodEucIso 2 3 (u₀, v₀), ⟨hy0_ball, ?_⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, not_le]
    have hsq : Real.sqrt (D.ε p / 4) ^ 2 < ‖prodEucIso 2 3 (u₀, v₀)‖ ^ 2 := by
      rw [Real.sq_sqrt (by positivity), prodEucIso_norm_sq]; linarith [sq_nonneg ‖v₀‖]
    nlinarith [Real.sqrt_nonneg (D.ε p / 4), norm_nonneg (prodEucIso 2 3 (u₀, v₀))]
  have hFz0 : F z₀ = v + morseModel 2 3 (u₀, v₀) := by
    change F ((D.φ p).symm (prodEucIso 2 3 (u₀, v₀))) = _
    rw [D.φ_quad p _ hy0_tgt, morseQuad_prodEucIso_23]
  have hFz0_le_v : F z₀ ≤ v - D.ε p := by linarith
  have hFz0_ge : a ≤ F z₀ := by
    have : D.ε p ≤ (v - a) / 4000 := hεgap.trans (by linarith [min_le_left (v - a) (b - v)])
    unfold morseModel at hFz0; linarith [sq_nonneg ‖v₀‖]
  have hFz0_le : F z₀ ≤ b := by linarith
  have ht_bot_le : t_bot ≤ 0 := by dsimp only [t_bot]; linarith
  have hγ_cont : Continuous (fun τ => O.Φ_N N τ z₀) :=
    (O.ΦN_sm N).continuous.comp (continuous_id.prodMk continuous_const)
  -- Helper: while avoiding `obsSet D` on `[τ₂, 0]`, if `O.Φ_N N τ₂ z₀ ∈ B_q` (`q ≠ p`),
  -- then `F (O.Φ_N N τ₂ z₀) ≤ v - (D.R p / 2)² + 2 * D.ε p` AND `D.ε q ≤ D.R p² / 1000`!
  have hcross_other : ∀ (τ₂ : ℝ), τ₂ ∈ Set.Icc t_bot 0 →
      (∀ s ∈ Set.uIcc 0 τ₂, O.Φ_N N s z₀ ∉ obsSet D) →
      ∀ q : CritInStrip5D F a b, q ≠ p →
      O.Φ_N N τ₂ z₀ ∈ (D.φ q).symm '' Metric.closedBall (0 : Euc5) (D.R q) →
      F (O.Φ_N N τ₂ z₀) ≤ v - (D.R p / 2) ^ 2 + 2 * D.ε p ∧ D.ε q ≤ D.R p ^ 2 / 1000 := by
    intro τ₂ hτ₂ hav₂ q hqp hqB
    have htr₂ := O.trap_N N z₀ τ₂ hzr hFz0_ge hFz0_le (by linarith [hτ₂.1]) (by linarith [hτ₂.2]) hav₂
    have hreach := O.trap_slab_reach N p z₀ τ₂ (D.BR_sub_slab p ⟨prodEucIso 2 3 (u₀, v₀), hy0_cbR, rfl⟩)
      hzr hFz0_ge hFz0_le (by linarith [hτ₂.1]) (by linarith [hτ₂.2]) hav₂ τ₂
      (by rw [Set.uIcc_of_ge hτ₂.2]; exact ⟨le_rfl, hτ₂.2⟩) q (D.BR_sub_slab q hqB)
    have hεq_le : D.ε q ≤ D.R p ^ 2 / 1000 := D.ε_le_near q p hreach.2
    let Ex : Set ℝ := {s ∈ Set.Icc τ₂ 0 | O.Φ_N N s z₀ ∉ openMorseAnnulus D p}
    have hτ₂_not_ann : O.Φ_N N τ₂ z₀ ∉ openMorseAnnulus D p := fun hann => by
      rcases hann with ⟨y, ⟨hy1, _⟩, hyEq⟩
      exact Set.disjoint_left.mp (D.BR_disj hqp) hqB
        ⟨y, Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hy1), hyEq⟩
    have hEx_ne : Ex.Nonempty := ⟨τ₂, ⟨le_rfl, hτ₂.2⟩, hτ₂_not_ann⟩
    have hEx_cl : IsClosed Ex := isClosed_Icc.inter ((isOpen_openMorseAnnulus D p).isClosed_compl.preimage hγ_cont)
    let τ_ex : ℝ := sSup Ex
    have hτex_mem : τ_ex ∈ Ex := hEx_cl.csSup_mem hEx_ne ⟨0, fun _ h => h.1.2⟩
    have hτex_neg : τ_ex < 0 := lt_of_le_of_ne hτex_mem.1.2 fun h0 => by
      have h0' := hτex_mem.2; rw [h0, O.ΦN_zero N] at h0'; exact h0' hz0_ann
    have hin_Ioc : ∀ s ∈ Set.Ioc τ_ex 0, O.Φ_N N s z₀ ∈ openMorseAnnulus D p := fun s hs => by
      by_contra hno
      exact not_lt.mpr (le_csSup (s := Ex) ⟨0, fun _ h => h.1.2⟩ ⟨⟨hτex_mem.1.1.trans hs.1.le, hs.2⟩, hno⟩) hs.1
    have hlim := halfBall_closure_of_openAnnulus_limit_left D p hγ_cont hτex_neg hin_Ioc
    have hin_ne0 : ∀ s ∈ Set.Icc τ_ex 0, O.Φ_N N s z₀ ∈ (D.φ p).symm ''
        (Metric.closedBall (0 : Euc5) (D.R p / 2) \ {0}) := fun s hs => by
      rcases eq_or_lt_of_le hs.1 with rfl | hlt
      · rcases hlim with ⟨y, ⟨hy1, hy2⟩, hyEq⟩
        exact ⟨y, ⟨hy1, fun h0 => hy2 (by rw [h0]; exact Metric.mem_ball_self (Real.sqrt_pos.mpr (by positivity)))⟩, hyEq⟩
      · rcases hin_Ioc s ⟨hlt, hs.2⟩ with ⟨y, ⟨hy1, hy2⟩, hyEq⟩
        exact ⟨y, ⟨Metric.ball_subset_closedBall hy1, fun h0 => hy2 (by rw [h0]; exact Metric.mem_closedBall_self (Real.sqrt_nonneg _))⟩, hyEq⟩
    have hexact := O.morse23_exact_on_segment hF_sm hτex_neg.le
      (fun s hs => (htr₂ s (by rw [Set.uIcc_of_ge hτ₂.2]; exact ⟨hτex_mem.1.1.trans hs.1, hs.2⟩)).2.2) hin_ne0
    dsimp only at hexact
    have hmono := hexact.2.1 τ_ex ⟨le_rfl, hτex_neg.le⟩ 0 ⟨hτex_neg.le, le_rfl⟩ hτex_neg.le
    have hy0_eq : D.φ p (O.Φ_N N 0 z₀) = prodEucIso 2 3 (u₀, v₀) := by
      rw [O.ΦN_zero N]; exact (D.φ p).right_inv hy0_tgt
    have hu0_eq : ((prodEucIso 2 3).symm (D.φ p (O.Φ_N N 0 z₀))).1 = u₀ := by
      rw [hy0_eq, (prodEucIso 2 3).symm_apply_apply]
    have hv0_eq : ((prodEucIso 2 3).symm (D.φ p (O.Φ_N N 0 z₀))).2 = v₀ := by
      rw [hy0_eq, (prodEucIso 2 3).symm_apply_apply]
    rw [hu0_eq, hv0_eq] at hmono
    rcases hlim with ⟨y_ex, ⟨hy_ex_cb, _⟩, hy_ex_eq⟩
    have hy_ex_tgt : y_ex ∈ (D.φ p).target := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hy_ex_cb)
    have hφ_ex : D.φ p (O.Φ_N N τ_ex z₀) = y_ex := by rw [← hy_ex_eq, (D.φ p).right_inv hy_ex_tgt]
    let u_ex : Euc 2 := ((prodEucIso 2 3).symm y_ex).1
    let v_ex : Euc 3 := ((prodEucIso 2 3).symm y_ex).2
    rw [hφ_ex] at hmono
    have hny_ex_sq : ‖y_ex‖ ^ 2 = ‖u_ex‖ ^ 2 + ‖v_ex‖ ^ 2 := by
      have hiso : prodEucIso 2 3 (u_ex, v_ex) = y_ex := (prodEucIso 2 3).apply_symm_apply y_ex
      rw [← hiso, prodEucIso_norm_sq]
    have hny_ex_eq : ‖y_ex‖ = D.R p / 2 := by
      refine le_antisymm (mem_closedBall_zero_iff.mp hy_ex_cb) ?_
      by_contra hlt; push Not at hlt
      have hgt : Real.sqrt (D.ε p / 4) < ‖y_ex‖ := by
        have hsq : Real.sqrt (D.ε p / 4) ^ 2 < ‖y_ex‖ ^ 2 := by
          rw [Real.sq_sqrt (by positivity), hny_ex_sq]; linarith [sq_nonneg ‖v_ex‖]
        nlinarith [Real.sqrt_nonneg (D.ε p / 4), norm_nonneg y_ex]
      exact hτex_mem.2 ⟨y_ex, ⟨Metric.mem_ball.mpr (by rwa [dist_zero_right]),
        fun h => not_lt.mpr (by simpa [Metric.mem_closedBall, dist_zero_right] using h) hgt⟩, hy_ex_eq⟩
    have hF_ex : F (O.Φ_N N τ_ex z₀) ≤ v - (D.R p / 2) ^ 2 + 2 * D.ε p := by
      have hq := D.φ_quad p y_ex hy_ex_tgt
      rw [hy_ex_eq] at hq
      have hiso : prodEucIso 2 3 (u_ex, v_ex) = y_ex := (prodEucIso 2 3).apply_symm_apply y_ex
      rw [← hiso, morseQuad_prodEucIso_23] at hq
      unfold morseModel at hq
      rw [hny_ex_eq] at hny_ex_sq
      rw [hq]
      linarith
    have hF_ex_val := (htr₂ τ_ex (by rw [Set.uIcc_of_ge hτ₂.2]; exact ⟨hτex_mem.1.1, hτex_neg.le⟩)).2.1
    have hF_2_val := (htr₂ τ₂ (by rw [Set.uIcc_of_ge hτ₂.2]; exact ⟨le_rfl, hτ₂.2⟩)).2.1
    exact ⟨by linarith [hτex_mem.1.1], hεq_le⟩
  -- Prove `∀ τ ∈ [t_bot, 0], O.Φ_N N τ z₀ ∉ clObsSet D`:
  have havoid_all : ∀ τ ∈ Set.Icc t_bot 0, O.Φ_N N τ z₀ ∉ clObsSet D := by
    by_contra hnot; push Not at hnot
    let Hit : Set ℝ := {τ ∈ Set.Icc t_bot 0 | O.Φ_N N τ z₀ ∈ clObsSet D}
    have hHit_ne : Hit.Nonempty := by rcases hnot with ⟨τ, hτ, hmem⟩; exact ⟨τ, hτ, hmem⟩
    have hHit_cl : IsClosed Hit :=
      isClosed_Icc.inter ((isClosed_clObsSet hr_cont hslab_mono hslab_unbdd hδ_pos D).preimage hγ_cont)
    let τ₂ : ℝ := sSup Hit
    have hτ₂_mem : τ₂ ∈ Hit := hHit_cl.csSup_mem hHit_ne ⟨0, fun _ h => h.1.2⟩
    have hτ₂_neg : τ₂ < 0 := lt_of_le_of_ne hτ₂_mem.1.2 fun h0 => by
      have h0' := hτ₂_mem.2; rw [h0, O.ΦN_zero N] at h0'
      rcases hz0_ann with ⟨y, ⟨hy1, hy2⟩, hyEq⟩
      rw [← hyEq, mem_clObsSet_of_mem_BR_iff D p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hy1))] at h0'
      exact hy2 h0'
    have hav₂ : ∀ s ∈ Set.uIcc 0 τ₂, O.Φ_N N s z₀ ∉ obsSet D := fun s hs => by
      rw [Set.uIcc_of_ge hτ₂_neg.le] at hs
      rcases eq_or_lt_of_le hs.1 with rfl | hlt
      · intro hobs
        have hev := hγ_cont.continuousAt.eventually ((isOpen_obsSet D).mem_nhds hobs)
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hev
        let s' : ℝ := min 0 (τ₂ + δ / 2)
        have hs'_gt : τ₂ < s' := lt_min hτ₂_neg (by linarith)
        have hs'_dist : dist s' τ₂ < δ := by
          rw [Real.dist_eq, abs_of_pos (by linarith)]
          have : s' ≤ τ₂ + δ / 2 := min_le_right _ _
          linarith
        have hs'_hit : s' ∈ Hit :=
          ⟨⟨hτ₂_mem.1.1.trans hs'_gt.le, min_le_left _ _⟩, obsSet_subset_clObsSet D (hδ_sub hs'_dist)⟩
        exact not_lt.mpr (le_csSup (s := Hit) ⟨0, fun _ h => h.1.2⟩ hs'_hit) hs'_gt
      · intro hobs
        exact not_lt.mpr (le_csSup (s := Hit) ⟨0, fun _ h => h.1.2⟩
          ⟨⟨hτ₂_mem.1.1.trans hlt.le, hs.2⟩, obsSet_subset_clObsSet D hobs⟩) hlt
    have htr₂ := O.trap_N N z₀ τ₂ hzr hFz0_ge hFz0_le (by linarith [hτ₂_mem.1.1]) (by linarith [hτ₂_mem.1.2]) hav₂
    rcases Set.mem_iUnion.mp hτ₂_mem.2 with ⟨q, yq, hyq_cb, hyq_eq⟩
    have hyq_cbR : yq ∈ Metric.closedBall (0 : Euc5) (D.R q) :=
      Metric.closedBall_subset_closedBall (by linarith [sqrt_eps_div_four_lt_half_R D q, D.R_pos q]) hyq_cb
    have hFq_ge : v - D.ε q / 4 ≤ F (O.Φ_N N τ₂ z₀) := by
      rw [← hyq_eq, D.φ_quad q yq (D.cbR_sub_tgt q hyq_cbR), morseQuad_eq_pos_sub_neg]
      have hny : ‖yq‖ ≤ Real.sqrt (D.ε q / 4) := mem_closedBall_zero_iff.mp hyq_cb
      have hysq : ‖yq‖ ^ 2 ≤ D.ε q / 4 := by
        have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ D.ε q / 4 by linarith [D.ε_pos q])
        nlinarith [norm_nonneg yq, Real.sqrt_nonneg (D.ε q / 4)]
      have hsum : negNormSq 2 5 yq + posNormSq 2 5 yq = ‖yq‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
        simp [negNormSq, posNormSq, Finset.sum_filter, Fin.sum_univ_five, Real.norm_eq_abs]; ring
      have hpos_nn : 0 ≤ posNormSq 2 5 yq := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    by_cases hqp : q = p
    · subst hqp
      have hF2 : F (O.Φ_N N τ₂ z₀) < v - D.ε q := by
        have h1 := (htr₂ τ₂ (by rw [Set.uIcc_of_ge hτ₂_neg.le]; exact ⟨le_rfl, hτ₂_neg.le⟩)).2.1
        linarith
      linarith [D.ε_pos q]
    · obtain ⟨hF_le, hεq_le⟩ := hcross_other τ₂ hτ₂_mem.1 hav₂ q hqp ⟨yq, hyq_cbR, hyq_eq⟩
      nlinarith [D.ε_pos q]
  have htr_all := O.trap_N N z₀ t_bot hzr hFz0_ge hFz0_le (by dsimp only [t_bot]; linarith) (by linarith)
    (fun s hs => by rw [Set.uIcc_of_ge ht_bot_le] at hs; exact fun h => havoid_all s hs (obsSet_subset_clObsSet D h))
  refine ⟨ht_bot_le, havoid_all, ?_, ?_⟩
  · intro τ hτ q hqp hqH
    have havτ : ∀ s ∈ Set.uIcc 0 τ, O.Φ_N N s z₀ ∉ obsSet D := fun s hs => by
      rw [Set.uIcc_of_ge hτ.2] at hs
      exact fun h => havoid_all s ⟨hτ.1.trans hs.1, hs.2⟩ (obsSet_subset_clObsSet D h)
    have hqB : O.Φ_N N τ z₀ ∈ (D.φ q).symm '' Metric.closedBall (0 : Euc5) (D.R q) := by
      rcases rawHandle2_sub_halfBall D q hqH with ⟨y, hy, hyEq⟩
      exact ⟨y, Metric.closedBall_subset_closedBall (by linarith [D.R_pos q]) (Metric.ball_subset_closedBall hy), hyEq⟩
    obtain ⟨hF_le, hεq_le⟩ := hcross_other τ hτ havτ q hqp hqB
    have hF_ge := (rawHandle2_F_bounds D q hqH).1
    nlinarith [D.ε_pos q]
  · intro τ hτ hpH
    have hFτ : F (O.Φ_N N τ z₀) = F z₀ + τ :=
      (htr_all τ (by rw [Set.uIcc_of_ge ht_bot_le]; exact ⟨hτ.1, hτ.2.le⟩)).2.1
    have hF_ge := (rawHandle2_F_bounds D p hpH).1
    linarith [hτ.2]

theorem down_from_rawAttachPt_exact
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D)
    (p : CritInStrip5D F a b) (q : ModelA2)
    {N : ℕ} (hzr : r_sm (rawAttachPt D p q) < slabCut (2 * N + 2)) :
    a - (v - D.ε p) ≤ 0 ∧
    (∀ τ ∈ Set.Icc (a - (v - D.ε p)) 0, O.Φ_N N τ (rawAttachPt D p q) ∉ clObsSet D) ∧
    (∀ τ ∈ Set.Icc (a - (v - D.ε p)) 0, ∀ q' : CritInStrip5D F a b, q' ≠ p →
      O.Φ_N N τ (rawAttachPt D p q) ∉ rawHandle2 D q') ∧
    (∀ τ ∈ Set.Ico (a - (v - D.ε p)) 0, O.Φ_N N τ (rawAttachPt D p q) ∉ rawHandle2 D p) := by
  let pt := (stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩
  have hmod : morseModel 2 3 pt.1 = -D.ε p := by
    have h := (stdHandle23HomeoModelH2Cap_attach (D.ε_pos p) pt).mp
    rw [(stdHandle23HomeoModelH2Cap (D.ε_pos p)).apply_symm_apply] at h; exact h q.2
  have hv_le : ‖pt.1.2‖ ^ 2 ≤ D.ε p := pt.2.2
  have hu_lo : D.ε p ≤ ‖pt.1.1‖ ^ 2 := by unfold morseModel at hmod; linarith [sq_nonneg ‖pt.1.2‖]
  have hu_hi : ‖pt.1.1‖ ^ 2 ≤ 8 * D.ε p := by unfold morseModel at hmod; linarith [D.ε_pos p]
  have hdn := down_from_lower_coords_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p
    hu_lo hu_hi hv_le hmod.le hzr
  have hF : F ((D.φ p).symm (prodEucIso 2 3 (pt.1.1, pt.1.2))) = v - D.ε p := F_rawAttachPt D p q
  dsimp only at hdn
  rw [hF] at hdn
  exact hdn

end RawHandleAndAvoidance5D

/-! ## Part 2 — Smooth Annular Belt Spheres `beltAnn`, `loTube`, `attach2Map`, and `loFlow` -/

section BeltSpheresAndExteriorFlow5D

/-- Auxiliary Euclidean product equivalence `Euc4 ≃L[ℝ] (Euc 2 × Euc 2)`. -/
private def euc4ProdCLETraj : Euc4 ≃L[ℝ] (Euc 2 × Euc 2) :=
  ({ toFun := euc4ToEuc2Prod
     invFun := euc2ProdToEuc4
     left_inv := euc2ProdToEuc4_euc4ToEuc2Prod
     right_inv := euc4ToEuc2Prod_euc2ProdToEuc4
     map_add' := fun a b => Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
     map_smul' := fun c a => Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) } :
    Euc4 ≃ₗ[ℝ] (Euc 2 × Euc 2)).toContinuousLinearEquiv

/-- **Complete Smooth Belt-Sphere, Attaching-Tube, and Exterior-Flow Data (`Morse2TrajectoriesData5D`)**:
Packages for a wall-trapped index-2 strip `(D, O)`:
- Radius-2 belt tubes `loTube p : closedBall 0 2 × unitSphere 3 → M_b` (continuous, injective,
  pairwise disjoint, locally finite),
- Genuine `AnnularCInfFramedSphere M_b ∅` belt spheres `beltAnn p` with **bijective `fderiv`** at
  every `θ : SphereS2` and `loTube p (w, θ) = (beltAnn p).extMap (θ.1, (1/2) • w.1)`!
- Attaching tubes `attach2Map p : ModelA2 → M_a` (continuous, injective, pairwise disjoint, locally finite),
- Exact global trajectory dichotomy outside `intBelt` / `intAttach`, and
- The exterior gradient-flow homeomorphism `loFlow` matching at every corner! -/
structure Morse2TrajectoriesData5D
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (hreg_b : ∀ x : X, F x = b → ¬ IsCriticalPt 5 F x)
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (O : ObstacleAvoidingFlow5D D) where
  loTube : CritInStrip5D F a b → (Metric.closedBall (0 : Euc 2) 2 × unitSphere 3) → {x : X // F x = b}
  loTube_val : ∀ p w θ, (loTube p (w, θ)).1 = O.Φ_ext (b - F (rawTubePt D p w θ)) (rawTubePt D p w θ)
  continuous_loTube : ∀ p, Continuous (loTube p)
  injective_loTube : ∀ p, Function.Injective (loTube p)
  disjoint_loTube : Pairwise (Disjoint on fun p => Set.range (loTube p))
  locallyFinite_loTube : LocallyFinite (fun p => Set.range (loTube p))
  beltAnn :
    let _ := regularLevelChartedSpace hF_sm hreg_b
    let _ := (regular_level_is_smooth_4manifold hF_sm hreg_b).1
    CritInStrip5D F a b → AnnularCInfFramedSphere {x : X // F x = b} ∅
  loTube_eq_beltAnn :
    let _ := regularLevelChartedSpace hF_sm hreg_b
    let _ := (regular_level_is_smooth_4manifold hF_sm hreg_b).1
    ∀ p (w : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3),
      loTube p (w, θ) = (beltAnn p).extMap (θ.1, (1 / 2 : ℝ) • w.1)
  beltAnn_bijective_fderiv :
    let _ := regularLevelChartedSpace hF_sm hreg_b
    let _ := (regular_level_is_smooth_4manifold hF_sm hreg_b).1
    ∀ (p : CritInStrip5D F a b) (θ : SphereS2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((beltAnn p).core θ) ∘ annularLocalFramedMap4D (beltAnn p) θ)
          (euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2))))
  attach2Map : CritInStrip5D F a b → ModelA2 → {x : X // F x = a}
  attach2Map_val : ∀ p q, (attach2Map p q).1 = O.Φ_ext (a - (v - D.ε p)) (rawAttachPt D p q)
  continuous_attach2Map : ∀ p, Continuous (attach2Map p)
  injective_attach2Map : ∀ p, Function.Injective (attach2Map p)
  disjoint_attach2Map : Pairwise (Disjoint on fun p => Set.range (attach2Map p))
  locallyFinite_attach2Map : LocallyFinite (fun p => Set.range (attach2Map p))
  -- Belt map restricted to `ModelBelt2` (via `modelH2ToDiskCap one_pos`):
  belt2Map : CritInStrip5D F a b → ModelBelt2 → {x : X // F x = b}
  belt2Map_eq_loTube : ∀ p (q : ModelBelt2),
    belt2Map p q = loTube p
      (⟨(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.1, by
        have h1 : ‖(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.1‖ ≤ 1 :=
          mem_closedBall_zero_iff.mp (modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.2
        rw [mem_closedBall_zero_iff]; linarith⟩,
       ⟨(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1,
        (modelH2ToDiskCap_mem_ModelBelt2 one_pos ⟨q.1, q.2.1⟩).mpr q.2⟩)
  -- Global dichotomy: points outside `intBelt` / `intAttach` flow across `[a, b]` avoiding `clObsSet D`!
  avoid_down_not_intBelt : ∀ (y : {x : X // F x = b}),
    y ∉ (⋃ p, belt2Map p '' {q : ModelBelt2 | q.1 ∉ ModelA2}) →
    ∀ (N : ℕ), r_sm y.1 < slabCut (2 * N + 2) →
      (∀ τ ∈ Set.Icc (a - b) 0, O.Φ_N N τ y.1 ∉ clObsSet D) ∧
      (∀ τ ∈ Set.Icc (a - b) 0, ∀ p, O.Φ_N N τ y.1 ∈ rawHandle2 D p ↔
        ∃ (q : ModelBelt2) (_hA : q.1 ∈ ModelA2), y = belt2Map p q ∧ τ = (v - D.ε p) - b)
  avoid_up_not_intAttach : ∀ (x : {x : X // F x = a}),
    x ∉ (⋃ p, attach2Map p '' {q : ModelA2 | q.1 ∉ ModelBelt2}) →
    ∀ (N : ℕ), r_sm x.1 < slabCut (2 * N + 2) →
      (∀ τ ∈ Set.Icc 0 (b - a), O.Φ_N N τ x.1 ∉ clObsSet D) ∧
      (∀ τ ∈ Set.Icc 0 (b - a), ∀ p, O.Φ_N N τ x.1 ∈ rawHandle2 D p ↔
        ∃ (q : ModelA2) (_hB : q.1 ∈ ModelBelt2), x = attach2Map p q ∧ τ = (v - D.ε p) - a)
  loFlow :
    ((⋃ p, attach2Map p '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ : Set {x : X // F x = a}) ≃ₜ
    ((⋃ p, belt2Map p '' {q : ModelBelt2 | q.1 ∉ ModelA2})ᶜ : Set {x : X // F x = b})
  loFlow_val : ∀ x, (loFlow x).1.1 = O.Φ_ext (b - a) x.1.1
  loFlow_symm_val : ∀ y, (loFlow.symm y).1.1 = O.Φ_ext (a - b) y.1.1
  loFlow_corner : ∀ p (q : ModelA2) (hB : q.1 ∈ ModelBelt2)
    (hm : attach2Map p q ∈ (⋃ k, attach2Map k '' {r : ModelA2 | r.1 ∉ ModelBelt2})ᶜ),
    (loFlow ⟨attach2Map p q, hm⟩).1 = belt2Map p ⟨q.1, hB⟩

private lemma traj_hBp_lt_N
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut) (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b) :
    ∀ p : CritInStrip5D F a b, ∀ z ∈ (D.φ p).symm '' Metric.closedBall (0 : Euc5) (D.R p),
      r_sm z < slabCut (2 * D.slabOf p + 2) := fun p z hz =>
  lt_trans (wallFreeSlabOn_lt_slabCut hδ_pos (D.BR_sub_slab p hz)) (hslab_mono (by omega))

private lemma traj_loTube_mem
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) :
    ∀ p (w : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3),
      F (O.Φ_ext (b - F (rawTubePt D p w θ)) (rawTubePt D p w θ)) = b := by
  have hr_cont : Continuous r_sm := hr_sm.continuous
  have hBp_lt_N := traj_hBp_lt_N hslab_mono hδ_pos D
  intro p w θ
  let z₀ := rawTubePt D p w θ
  have hu₀ : ‖Real.sqrt (2 * D.ε p) • w.1‖ ^ 2 ≤ 16 * D.ε p := rawTubePt_u_sq_le_16 D p w θ
  have hv₀ : ‖Real.sqrt (D.ε p) • θ.1‖ ^ 2 = D.ε p := (rawTubePt_coord_norm_sq D p w θ).2.1
  have hzr : r_sm z₀ < slabCut (2 * D.slabOf p + 2) :=
    hBp_lt_N p z₀ ⟨_, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p])
      (Metric.ball_subset_closedBall (rawTubePt_mem_halfBall D p w θ)), rfl⟩
  have hup := up_from_tube_coords_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p hu₀ hv₀ hzr
  have hFz0_ge : a ≤ F z₀ := (F_rawTubePt_mem_Icc D p w θ).1
  have hFz0_le : F z₀ ≤ b := (F_rawTubePt_mem_Icc D p w θ).2
  have hav' : ∀ τ ∈ Set.uIcc 0 (b - F z₀), O.Φ_N (D.slabOf p) τ z₀ ∉ obsSet D := fun τ hτ => by
    rw [Set.uIcc_of_le (by linarith)] at hτ
    exact fun h => hup.2.2.2.2.1 τ hτ (obsSet_subset_clObsSet D h)
  rw [O.Φ_ext_eq_N (D.slabOf p) z₀ (b - F z₀) hzr hFz0_ge hFz0_le (by linarith) (by linarith) hav'
    (b - F z₀) Set.right_mem_uIcc]
  have htr := O.trap_N (D.slabOf p) z₀ (b - F z₀) hzr hFz0_ge hFz0_le (by linarith) (by linarith) hav'
    (b - F z₀) Set.right_mem_uIcc
  linarith [htr.2.1]

private def traj_loTube
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) :
    CritInStrip5D F a b → (Metric.closedBall (0 : Euc 2) 2 × unitSphere 3) → {x : X // F x = b} :=
  fun p q => ⟨O.Φ_ext (b - F (rawTubePt D p q.1 q.2)) (rawTubePt D p q.1 q.2),
    traj_loTube_mem hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O p q.1 q.2⟩

private def traj_loc5D
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (p : CritInStrip5D F a b) (q : Euc 3 × Euc 2) : X :=
  (D.φ p).symm (prodEucIso 2 3 (morse23FlowToConstLevel (D.ε p) (10 * D.ε p)
    ((2 * Real.sqrt (2 * D.ε p)) • (annularRadialPullback q).2)
    (Real.sqrt (D.ε p) • (annularRadialPullback q).1)))

private lemma traj_loc5D_in_ball
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b) :
    ∀ p (q : Euc 3 × Euc 2), q ∈ annularSphereDomain →
      prodEucIso 2 3 (morse23FlowToConstLevel (D.ε p) (10 * D.ε p)
        ((2 * Real.sqrt (2 * D.ε p)) • (annularRadialPullback q).2)
        (Real.sqrt (D.ε p) • (annularRadialPullback q).1)) ∈ Metric.ball (0 : Euc5) (D.R p / 2) := by
  intro p q hq
  have hpull := annularRadialPullback_mem_target hq
  have hv1 : ‖(annularRadialPullback q).1‖ = 1 := mem_sphere_zero_iff_norm.mp hpull.1
  have hvε : ‖Real.sqrt (D.ε p) • (annularRadialPullback q).1‖ ^ 2 = D.ε p := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (D.ε_pos p).le, hv1]; ring
  have hu16 : ‖(2 * Real.sqrt (2 * D.ε p)) • (annularRadialPullback q).2‖ ^ 2 ≤ 16 * D.ε p := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow, mul_pow,
      Real.sq_sqrt (by linarith [D.ε_pos p])]
    nlinarith [hpull.2, D.ε_pos p]
  have hle := norm_sq_morse23FlowToConstLevel_le
    (u₀ := (2 * Real.sqrt (2 * D.ε p)) • (annularRadialPullback q).2)
    (D.ε_pos p) (mul_pos (by norm_num : (0 : ℝ) < 10) (D.ε_pos p)) hvε
  have hle' : ‖prodEucIso 2 3 (morse23FlowToConstLevel (D.ε p) (10 * D.ε p)
      ((2 * Real.sqrt (2 * D.ε p)) • (annularRadialPullback q).2)
      (Real.sqrt (D.ε p) • (annularRadialPullback q).1))‖ ^ 2 ≤ 14 * D.ε p := by
    have hratio : D.ε p / (10 * D.ε p) = 1 / 10 := by field_simp [(D.ε_pos p).ne']
    have hεp := D.ε_pos p
    rw [hratio] at hle
    have h2 : (2 : ℝ) * (1 / 10) = 1 / 5 := by norm_num
    rw [h2] at hle
    linarith
  rw [Metric.mem_ball, dist_zero_right]
  have hεR := D.ε_le_R p; have hRp := D.R_pos p
  nlinarith [norm_nonneg (prodEucIso 2 3 (morse23FlowToConstLevel (D.ε p) (10 * D.ε p)
    ((2 * Real.sqrt (2 * D.ε p)) • (annularRadialPullback q).2)
    (Real.sqrt (D.ε p) • (annularRadialPullback q).1)))]

private lemma traj_beltExt_F
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) :
    ∀ p (q : Euc 3 × Euc 2), q ∈ annularSphereDomain →
      F (O.Φ_N (D.slabOf p) (b - (v + 10 * D.ε p)) (traj_loc5D D p q)) = b := by
  have hr_cont : Continuous r_sm := hr_sm.continuous
  have hBp_lt_N := traj_hBp_lt_N hslab_mono hδ_pos D
  let loc5D := traj_loc5D D
  intro p q hq
  have hpull := annularRadialPullback_mem_target hq
  have hv1 : ‖(annularRadialPullback q).1‖ = 1 := mem_sphere_zero_iff_norm.mp hpull.1
  have hvε : ‖Real.sqrt (D.ε p) • (annularRadialPullback q).1‖ ^ 2 = D.ε p := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (D.ε_pos p).le, hv1]; ring
  have hu16 : ‖(2 * Real.sqrt (2 * D.ε p)) • (annularRadialPullback q).2‖ ^ 2 ≤ 16 * D.ε p := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow, mul_pow,
      Real.sq_sqrt (by linarith [D.ε_pos p])]
    nlinarith [hpull.2, D.ε_pos p]
  let u₀ := (2 * Real.sqrt (2 * D.ε p)) • (annularRadialPullback q).2
  let v₀ := Real.sqrt (D.ε p) • (annularRadialPullback q).1
  let z₀ := (D.φ p).symm (prodEucIso 2 3 (u₀, v₀))
  have hy0_cbR : prodEucIso 2 3 (u₀, v₀) ∈ Metric.closedBall (0 : Euc5) (D.R p) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖prodEucIso 2 3 (u₀, v₀)‖ ^ 2 ≤ 17 * D.ε p := by rw [prodEucIso_norm_sq]; linarith
    nlinarith [D.ε_le_R p, D.R_pos p, norm_nonneg (prodEucIso 2 3 (u₀, v₀))]
  have hzr : r_sm z₀ < slabCut (2 * D.slabOf p + 2) := hBp_lt_N p z₀ ⟨_, hy0_cbR, rfl⟩
  have hup := up_from_tube_coords_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p hu16 hvε hzr
  have hFz0 : F z₀ = v - ‖u₀‖ ^ 2 + D.ε p := by
    change F ((D.φ p).symm (prodEucIso 2 3 (u₀, v₀))) = _
    rw [D.φ_quad p _ (D.cbR_sub_tgt p hy0_cbR), morseQuad_prodEucIso_23]; unfold morseModel; rw [hvε]; ring
  have hFz0_ge : a ≤ F z₀ := by
    have : D.ε p ≤ (v - a) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_left (v - a) (b - v)])
    linarith
  have hFz0_le : F z₀ ≤ b := by
    have : D.ε p ≤ (b - v) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_right (v - a) (b - v)])
    linarith [sq_nonneg ‖u₀‖]
  have hEq_loc : loc5D p q = O.Φ_N (D.slabOf p) ((v + 10 * D.ε p) - F z₀) z₀ := hup.2.2.2.1.symm
  change F (O.Φ_N (D.slabOf p) (b - (v + 10 * D.ε p)) (loc5D p q)) = b
  rw [hEq_loc, O.ΦN_add]
  have hsum_t : b - (v + 10 * D.ε p) + ((v + 10 * D.ε p) - F z₀) = b - F z₀ := by ring
  rw [hsum_t]
  have hav' : ∀ τ ∈ Set.uIcc 0 (b - F z₀), O.Φ_N (D.slabOf p) τ z₀ ∉ obsSet D := fun τ hτ => by
    rw [Set.uIcc_of_le (by linarith)] at hτ
    exact fun h => hup.2.2.2.2.1 τ hτ (obsSet_subset_clObsSet D h)
  have htr := O.trap_N (D.slabOf p) z₀ (b - F z₀) hzr hFz0_ge hFz0_le (by linarith) (by linarith) hav'
    (b - F z₀) Set.right_mem_uIcc
  linarith [htr.2.1]

private lemma traj_loTube_eq_ext
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) :
    ∀ p (w : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3),
      (traj_loTube hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O p (w, θ)).1 =
        O.Φ_N (D.slabOf p) (b - (v + 10 * D.ε p)) (traj_loc5D D p (θ.1, (1 / 2 : ℝ) • w.1)) := by
  have hr_cont : Continuous r_sm := hr_sm.continuous
  have hBp_lt_N := traj_hBp_lt_N hslab_mono hδ_pos D
  let loc5D := traj_loc5D D
  intro p w θ
  let z₀ := rawTubePt D p w θ
  have hu₀ : ‖Real.sqrt (2 * D.ε p) • w.1‖ ^ 2 ≤ 16 * D.ε p := rawTubePt_u_sq_le_16 D p w θ
  have hv₀ : ‖Real.sqrt (D.ε p) • θ.1‖ ^ 2 = D.ε p := (rawTubePt_coord_norm_sq D p w θ).2.1
  have hzr : r_sm z₀ < slabCut (2 * D.slabOf p + 2) :=
    hBp_lt_N p z₀ ⟨_, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p])
      (Metric.ball_subset_closedBall (rawTubePt_mem_halfBall D p w θ)), rfl⟩
  have hup := up_from_tube_coords_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p hu₀ hv₀ hzr
  have hw : ‖w.1‖ ≤ 2 := mem_closedBall_zero_iff.mp w.2
  have hFz0_ge : a ≤ F z₀ := (F_rawTubePt_mem_Icc D p w θ).1
  have hFz0_le : F z₀ ≤ b := (F_rawTubePt_mem_Icc D p w θ).2
  have hav' : ∀ τ ∈ Set.uIcc 0 (b - F z₀), O.Φ_N (D.slabOf p) τ z₀ ∉ obsSet D := fun τ hτ => by
    rw [Set.uIcc_of_le (by linarith)] at hτ
    exact fun h => hup.2.2.2.2.1 τ hτ (obsSet_subset_clObsSet D h)
  have hpull_eq : annularRadialPullback (θ.1, (1 / 2 : ℝ) • w.1) = (θ.1, (1 / 2 : ℝ) • w.1) := by
    have hw_half : (1 / 2 : ℝ) • w.1 ∈ ClosedD2 := by
      rw [ClosedD2, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]
      norm_num; linarith
    exact annularRadialPullback_eq_self ⟨θ.1, θ.2⟩ ⟨(1 / 2 : ℝ) • w.1, hw_half⟩
  have hloc_eq : loc5D p (θ.1, (1 / 2 : ℝ) • w.1) =
      O.Φ_N (D.slabOf p) ((v + 10 * D.ε p) - F z₀) z₀ := by
    dsimp only [z₀, rawTubePt]
    rw [hup.2.2.2.1]
    dsimp only [loc5D, traj_loc5D]
    rw [hpull_eq]
    congr 3
    rw [smul_smul]; congr 1; ring
  change O.Φ_ext (b - F z₀) z₀ = O.Φ_N (D.slabOf p) (b - (v + 10 * D.ε p)) (loc5D p (θ.1, (1 / 2 : ℝ) • w.1))
  rw [O.Φ_ext_eq_N (D.slabOf p) z₀ (b - F z₀) hzr hFz0_ge hFz0_le (by linarith) (by linarith) hav'
    (b - F z₀) Set.right_mem_uIcc, hloc_eq, O.ΦN_add]
  have hsum : b - (v + 10 * D.ε p) + ((v + 10 * D.ε p) - F z₀) = b - F z₀ := by ring
  rw [hsum]

private lemma continuous_prodEuc_morse23Flow {ε c_hi : ℝ} (hε : 0 < ε) (hc : 0 < c_hi)
    {α : Type*} [TopologicalSpace α]
    {f₁ : α → Euc 2} {f₂ : α → Euc 3} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) :
    Continuous (fun q => prodEucIso 2 3 (morse23FlowToConstLevel ε c_hi (f₁ q) (f₂ q))) := by
  have h1 : Continuous (fun q => (f₁ q, f₂ q)) := hf₁.prodMk hf₂
  generalize hg : (fun q => (f₁ q, f₂ q)) = g at h1
  have h2 : Continuous (fun q => prodEucIso 2 3 (morse23FlowToConstLevel ε c_hi (g q).1 (g q).2)) :=
    (prodEucIso 2 3).continuous.comp ((contDiff_morse23FlowToConstLevel hε hc).continuous.comp h1)
  refine h2.congr fun q => ?_
  have hgq : g q = (f₁ q, f₂ q) := congrFun hg.symm q
  rw [hgq]

private lemma contDiffOn_prodEuc_morse23Flow {ε c_hi : ℝ} (hε : 0 < ε) (hc : 0 < c_hi)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {f₁ : E → Euc 2} {f₂ : E → Euc 3} (hf₁ : ContDiffOn ℝ ∞ f₁ s) (hf₂ : ContDiffOn ℝ ∞ f₂ s) :
    ContDiffOn ℝ ∞ (fun q => prodEucIso 2 3 (morse23FlowToConstLevel ε c_hi (f₁ q) (f₂ q))) s := by
  have h1 : ContDiffOn ℝ ∞ (fun q => (f₁ q, f₂ q)) s := hf₁.prodMk hf₂
  generalize hg : (fun q => (f₁ q, f₂ q)) = g at h1
  have h2 : ContDiffOn ℝ ∞ (fun q => prodEucIso 2 3 (morse23FlowToConstLevel ε c_hi (g q).1 (g q).2)) s :=
    (prodEucIso 2 3).contDiff.comp_contDiffOn ((contDiff_morse23FlowToConstLevel hε hc).comp_contDiffOn h1)
  refine h2.congr fun q _ => ?_
  have hgq : g q = (f₁ q, f₂ q) := congrFun hg.symm q
  rw [hgq]

set_option maxHeartbeats 800000 in
private lemma traj_loTube_props
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) :
    let loTube := traj_loTube hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O
    (∀ p, Continuous (loTube p)) ∧
    (∀ p, Function.Injective (loTube p)) ∧
    Pairwise (Disjoint on fun p => Set.range (loTube p)) ∧
    LocallyFinite (fun p => Set.range (loTube p)) := by
  intro loTube
  have hr_cont : Continuous r_sm := hr_sm.continuous
  have hΦN_cont : ∀ N, Continuous (Function.uncurry (O.Φ_N N)) := fun N => (O.ΦN_sm N).continuous
  let M_b := {x : X // F x = b}
  have hBp_lt_N := traj_hBp_lt_N hslab_mono hδ_pos D
  let loc5D := traj_loc5D D
  have hloc5D_in_ball := traj_loc5D_in_ball D
  have hloTube_eq_ext := traj_loTube_eq_ext hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O
  -- Continuity, injectivity, disjointness, and local finiteness of `loTube`:
  have hloTube_cont : ∀ p, Continuous (loTube p) := fun p => by
    refine Continuous.subtype_mk ?_ _
    have hloc_cont : Continuous (fun q : Metric.closedBall (0 : Euc 2) 2 × unitSphere 3 =>
        loc5D p (q.2.1, (1 / 2 : ℝ) • q.1.1)) := by
      have hinner : Continuous (fun q : Metric.closedBall (0 : Euc 2) 2 × unitSphere 3 =>
          prodEucIso 2 3 (morse23FlowToConstLevel (D.ε p) (10 * D.ε p)
            ((2 * Real.sqrt (2 * D.ε p)) • (annularRadialPullback (q.2.1, (1 / 2 : ℝ) • q.1.1)).2)
            (Real.sqrt (D.ε p) • (annularRadialPullback (q.2.1, (1 / 2 : ℝ) • q.1.1)).1))) := by
        have hpull : Continuous (fun q : Metric.closedBall (0 : Euc 2) 2 × unitSphere 3 =>
            annularRadialPullback (q.2.1, (1 / 2 : ℝ) • q.1.1)) :=
          contDiffOn_annularRadialPullback.continuousOn.comp_continuous
            ((continuous_subtype_val.comp continuous_snd).prodMk
              ((continuous_subtype_val.comp continuous_fst).const_smul (1 / 2 : ℝ)))
            (fun q => mem_annularSphereDomain_of_sphere ⟨q.2.1, q.2.2⟩ _)
        exact continuous_prodEuc_morse23Flow (D.ε_pos p) (mul_pos (by norm_num : (0 : ℝ) < 10) (D.ε_pos p))
          ((continuous_snd.comp hpull).const_smul (2 * Real.sqrt (2 * D.ε p)))
          ((continuous_fst.comp hpull).const_smul (Real.sqrt (D.ε p)))
      exact (D.φ p).continuousOn_symm.comp_continuous hinner fun q =>
        D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith [D.R_pos p])
          (Metric.ball_subset_closedBall (hloc5D_in_ball p (q.2.1, (1 / 2 : ℝ) • q.1.1)
            (mem_annularSphereDomain_of_sphere ⟨q.2.1, q.2.2⟩ _))))
    have hcomp : Continuous (fun q : Metric.closedBall (0 : Euc 2) 2 × unitSphere 3 =>
        O.Φ_N (D.slabOf p) (b - (v + 10 * D.ε p)) (loc5D p (q.2.1, (1 / 2 : ℝ) • q.1.1))) :=
      (hΦN_cont (D.slabOf p)).comp (continuous_const.prodMk hloc_cont)
    exact hcomp.congr fun q => (hloTube_eq_ext p q.1 q.2).symm
  have hloTube_inj : ∀ p, Function.Injective (loTube p) := fun p ⟨w₁, θ₁⟩ ⟨w₂, θ₂⟩ hEq => by
    have hval := congrArg Subtype.val hEq
    rw [hloTube_eq_ext p w₁ θ₁, hloTube_eq_ext p w₂ θ₂] at hval
    have hinv := congrArg (O.Φ_N (D.slabOf p) (-(b - (v + 10 * D.ε p)))) hval
    simp only [O.ΦN_add, neg_add_cancel, O.ΦN_zero] at hinv
    have hm1 := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith [D.R_pos p])
      (Metric.ball_subset_closedBall (hloc5D_in_ball p (θ₁.1, (1 / 2 : ℝ) • w₁.1)
        (mem_annularSphereDomain_of_sphere ⟨θ₁.1, θ₁.2⟩ _))))
    have hm2 := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith [D.R_pos p])
      (Metric.ball_subset_closedBall (hloc5D_in_ball p (θ₂.1, (1 / 2 : ℝ) • w₂.1)
        (mem_annularSphereDomain_of_sphere ⟨θ₂.1, θ₂.2⟩ _))))
    have hφ := congrArg (D.φ p) hinv
    unfold traj_loc5D at hφ
    rw [(D.φ p).right_inv hm1, (D.φ p).right_inv hm2] at hφ
    have hflow := (prodEucIso 2 3).injective hφ
    have hp1 : annularRadialPullback (θ₁.1, (1 / 2 : ℝ) • w₁.1) = (θ₁.1, (1 / 2 : ℝ) • w₁.1) :=
      annularRadialPullback_eq_self ⟨θ₁.1, θ₁.2⟩ ⟨(1 / 2 : ℝ) • w₁.1, by
        rw [ClosedD2, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]; norm_num
        linarith [mem_closedBall_zero_iff.mp w₁.2]⟩
    have hp2 : annularRadialPullback (θ₂.1, (1 / 2 : ℝ) • w₂.1) = (θ₂.1, (1 / 2 : ℝ) • w₂.1) :=
      annularRadialPullback_eq_self ⟨θ₂.1, θ₂.2⟩ ⟨(1 / 2 : ℝ) • w₂.1, by
        rw [ClosedD2, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]; norm_num
        linarith [mem_closedBall_zero_iff.mp w₂.2]⟩
    rw [hp1, hp2] at hflow
    obtain ⟨hu_eq, hv_eq⟩ := morse23FlowToConstLevel_injective_on_sphere (D.ε_pos p) (by linarith [D.ε_pos p])
      (rawTubePt_coord_norm_sq D p w₁ θ₁).2.1 (rawTubePt_coord_norm_sq D p w₂ θ₂).2.1 hflow
    have hw_eq : w₁.1 = w₂.1 := by
      have h1 : Real.sqrt (2 * D.ε p) • w₁.1 = Real.sqrt (2 * D.ε p) • w₂.1 := by
        rw [smul_smul, smul_smul] at hu_eq
        rwa [show (2 : ℝ) * Real.sqrt (2 * D.ε p) * (1 / 2) = Real.sqrt (2 * D.ε p) by ring] at hu_eq
      exact smul_right_injective (Euc 2) (Real.sqrt_pos.mpr (by linarith [D.ε_pos p])).ne' h1
    have hθ_eq : θ₁.1 = θ₂.1 :=
      smul_right_injective (Euc 3) (Real.sqrt_pos.mpr (D.ε_pos p)).ne' hv_eq
    exact Prod.ext (Subtype.ext hw_eq) (Subtype.ext hθ_eq)
  have hloTube_disj : Pairwise (Disjoint on fun p => Set.range (loTube p)) := by
    intro p₁ p₂ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    rintro y ⟨⟨w₁, θ₁⟩, hy₁⟩ ⟨⟨w₂, θ₂⟩, hy₂⟩
    suffices haux : ∀ (p₁ p₂ : CritInStrip5D F a b) (w₁ w₂ : Metric.closedBall (0 : Euc 2) 2)
        (θ₁ θ₂ : unitSphere 3), p₁ ≠ p₂ → loTube p₁ (w₁, θ₁) = y → loTube p₂ (w₂, θ₂) = y →
        F (rawTubePt D p₁ w₁ θ₁) ≤ F (rawTubePt D p₂ w₂ θ₂) → False by
      rcases le_total (F (rawTubePt D p₁ w₁ θ₁)) (F (rawTubePt D p₂ w₂ θ₂)) with hle | hle
      · exact haux p₁ p₂ w₁ w₂ θ₁ θ₂ hne hy₁ hy₂ hle
      · exact haux p₂ p₁ w₂ w₁ θ₂ θ₁ hne.symm hy₂ hy₁ hle
    clear p₁ p₂ w₁ θ₁ w₂ θ₂ hne hy₁ hy₂
    intro p₁ p₂ w₁ w₂ θ₁ θ₂ hne hy₁ hy₂ hle
    let z₁ := rawTubePt D p₁ w₁ θ₁
    let z₂ := rawTubePt D p₂ w₂ θ₂
    let N : ℕ := max (D.slabOf p₁) (D.slabOf p₂) + 1
    have hzr1 : r_sm z₁ < slabCut (2 * N + 2) :=
      lt_trans (hBp_lt_N p₁ z₁ ⟨_, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p₁])
        (Metric.ball_subset_closedBall (rawTubePt_mem_halfBall D p₁ w₁ θ₁)), rfl⟩) (hslab_mono (by omega))
    have hzr2 : r_sm z₂ < slabCut (2 * N + 2) :=
      lt_trans (hBp_lt_N p₂ z₂ ⟨_, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p₂])
        (Metric.ball_subset_closedBall (rawTubePt_mem_halfBall D p₂ w₂ θ₂)), rfl⟩) (hslab_mono (by omega))
    have hu1 : ‖Real.sqrt (2 * D.ε p₁) • w₁.1‖ ^ 2 ≤ 16 * D.ε p₁ := rawTubePt_u_sq_le_16 D p₁ w₁ θ₁
    have hu2 : ‖Real.sqrt (2 * D.ε p₂) • w₂.1‖ ^ 2 ≤ 16 * D.ε p₂ := rawTubePt_u_sq_le_16 D p₂ w₂ θ₂
    have hup1 := up_from_tube_coords_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p₁ hu1
      (rawTubePt_coord_norm_sq D p₁ w₁ θ₁).2.1 hzr1
    have hup2 := up_from_tube_coords_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p₂ hu2
      (rawTubePt_coord_norm_sq D p₂ w₂ θ₂).2.1 hzr2
    have hF1_ge : a ≤ F z₁ := (F_rawTubePt_mem_Icc D p₁ w₁ θ₁).1
    have hF1_le : F z₁ ≤ b := (F_rawTubePt_mem_Icc D p₁ w₁ θ₁).2
    have hF2_ge : a ≤ F z₂ := (F_rawTubePt_mem_Icc D p₂ w₂ θ₂).1
    have hF2_le : F z₂ ≤ b := (F_rawTubePt_mem_Icc D p₂ w₂ θ₂).2
    have hav1 : ∀ τ ∈ Set.uIcc 0 (b - F z₁), O.Φ_N N τ z₁ ∉ obsSet D := fun τ hτ => by
      rw [Set.uIcc_of_le (by linarith)] at hτ; exact fun h => hup1.2.2.2.2.1 τ hτ (obsSet_subset_clObsSet D h)
    have hav2 : ∀ τ ∈ Set.uIcc 0 (b - F z₂), O.Φ_N N τ z₂ ∉ obsSet D := fun τ hτ => by
      rw [Set.uIcc_of_le (by linarith)] at hτ; exact fun h => hup2.2.2.2.2.1 τ hτ (obsSet_subset_clObsSet D h)
    have hEq_y : O.Φ_N N (b - F z₁) z₁ = O.Φ_N N (b - F z₂) z₂ := by
      have hy := congrArg Subtype.val (hy₁.trans hy₂.symm)
      change O.Φ_ext (b - F z₁) z₁ = O.Φ_ext (b - F z₂) z₂ at hy
      rw [O.Φ_ext_eq_N N z₁ (b - F z₁) hzr1 hF1_ge hF1_le (by linarith) (by linarith) hav1 (b - F z₁) Set.right_mem_uIcc,
        O.Φ_ext_eq_N N z₂ (b - F z₂) hzr2 hF2_ge hF2_le (by linarith) (by linarith) hav2 (b - F z₂) Set.right_mem_uIcc] at hy
      exact hy
    have hhit : O.Φ_N N (F z₂ - F z₁) z₁ = z₂ := by
      have h := congrArg (O.Φ_N N (-(b - F z₂))) hEq_y
      simp only [O.ΦN_add, neg_add_cancel, O.ΦN_zero] at h
      have hsub : -(b - F z₂) + (b - F z₁) = F z₂ - F z₁ := by ring
      rwa [hsub] at h
    exact hup1.2.2.2.2.2 (F z₂ - F z₁) ⟨by linarith, by change F z₂ - F z₁ ≤ b - F z₁; linarith⟩ p₂ hne.symm
      (Real.sqrt (2 * D.ε p₂) • w₂.1) (Real.sqrt (D.ε p₂) • θ₂.1) hu2
      (rawTubePt_coord_norm_sq D p₂ w₂ θ₂).2.1.le hhit
  have hloTube_lf : LocallyFinite (fun p => Set.range (loTube p)) := by
    intro y
    obtain ⟨N, hN⟩ := hslab_unbdd y.1
    refine ⟨{z : M_b | r_sm z.1 < slabCut (2 * N + 2)},
      (isOpen_lt (hr_cont.comp continuous_subtype_val) continuous_const).mem_nhds hN, ?_⟩
    refine (D.slabOf_fin (2 * N + 4)).subset ?_
    rintro p ⟨y', ⟨⟨w, θ⟩, hy'⟩, hy'r⟩
    by_contra hgt
    have hgt' : 2 * N + 4 < D.slabOf p := Nat.lt_of_not_ge hgt
    -- `y'` is reached from `z₀ ∈ wallFreeSlabOn (D.slabOf p)` by `O.Φ_N (D.slabOf p)` avoiding `obsSet D`,
    -- so `r_sm y' > slabCut (D.slabOf p - 2) ≥ slabCut (2 * N + 2)`!
    let z₀ := rawTubePt D p w θ
    have hu₀ : ‖Real.sqrt (2 * D.ε p) • w.1‖ ^ 2 ≤ 16 * D.ε p := rawTubePt_u_sq_le_16 D p w θ
    have hzr : r_sm z₀ < slabCut (2 * D.slabOf p + 2) :=
      hBp_lt_N p z₀ ⟨_, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p])
        (Metric.ball_subset_closedBall (rawTubePt_mem_halfBall D p w θ)), rfl⟩
    have hup := up_from_tube_coords_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p hu₀
      (rawTubePt_coord_norm_sq D p w θ).2.1 hzr
    have hFz0_ge : a ≤ F z₀ := (F_rawTubePt_mem_Icc D p w θ).1
    have hFz0_le : F z₀ ≤ b := (F_rawTubePt_mem_Icc D p w θ).2
    have hav : ∀ τ ∈ Set.uIcc 0 (b - F z₀), O.Φ_N (D.slabOf p) τ z₀ ∉ obsSet D := fun τ hτ => by
      rw [Set.uIcc_of_le (by linarith)] at hτ; exact fun h => hup.2.2.2.2.1 τ hτ (obsSet_subset_clObsSet D h)
    -- Flow backward from `y'` using `O.Φ_N N` vs forward from `z₀`: `r_sm y' < slabCut (2*N+2)` forces
    -- `r_sm (O.Φ_N N (F z₀ - b) y') < slabCut (2*N+3)` AND `O.Φ_N N (F z₀ - b) y' = z₀`, impossible since `z₀ ∈ wallFreeSlabOn (D.slabOf p)`!
    have hy'_eq : O.Φ_N (D.slabOf p) (b - F z₀) z₀ = y'.1 := by
      have h1 := congrArg Subtype.val hy'
      change O.Φ_ext (b - F z₀) z₀ = y'.1 at h1
      rwa [O.Φ_ext_eq_N (D.slabOf p) z₀ (b - F z₀) hzr hFz0_ge hFz0_le (by linarith) (by linarith) hav
        (b - F z₀) Set.right_mem_uIcc] at h1
    have hrev_avoid : ∀ s ∈ Set.uIcc 0 (F z₀ - b), O.Φ_N (D.slabOf p) s y'.1 ∉ obsSet D := fun s hs => by
      rw [Set.uIcc_of_ge (by linarith)] at hs
      rw [← hy'_eq, O.ΦN_add]
      exact hav (s + (b - F z₀)) (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have hy'r_big : r_sm y'.1 < slabCut (2 * D.slabOf p + 2) := lt_trans hy'r (hslab_mono (by omega))
    have hagree := O.agree_N (D.slabOf p) N y'.1 (F z₀ - b) hy'r_big hy'r
      (by rw [y'.2]; linarith) (by rw [y'.2]) (by rw [y'.2]; linarith) (by rw [y'.2]; linarith) hrev_avoid
    have hrev_avoidN : ∀ s ∈ Set.uIcc 0 (F z₀ - b), O.Φ_N N s y'.1 ∉ obsSet D := fun s hs => by
      rw [← hagree s hs]; exact hrev_avoid s hs
    have htrN := O.trap_N N y'.1 (F z₀ - b) hy'r (by rw [y'.2]; linarith) (by rw [y'.2])
      (by rw [y'.2]; linarith) (by rw [y'.2]; linarith) hrev_avoidN (F z₀ - b) Set.right_mem_uIcc
    have hz0_eq : O.Φ_N N (F z₀ - b) y'.1 = z₀ := by
      rw [← hagree (F z₀ - b) Set.right_mem_uIcc, ← hy'_eq, O.ΦN_add, show F z₀ - b + (b - F z₀) = 0 by ring, O.ΦN_zero]
    rw [hz0_eq] at htrN
    have hz0_slab := D.BR_sub_slab p ⟨_, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p])
      (Metric.ball_subset_closedBall (rawTubePt_mem_halfBall D p w θ)), rfl⟩
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : D.slabOf p ≠ 0) with ⟨mp, hmp⟩
    rw [hmp] at hz0_slab
    have h1 : slabCut mp < r_sm z₀ := wallFreeSlabOn_gt_slabCut hδ_pos hz0_slab
    have h2 : slabCut (2 * N + 3) ≤ slabCut mp := hslab_mono.monotone (by omega)
    linarith [htrN.1]
  exact ⟨hloTube_cont, hloTube_inj, hloTube_disj, hloTube_lf⟩

set_option maxHeartbeats 800000 in
private def traj_buildBeltAnn
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    (hreg_b : ∀ x : X, F x = b → ¬ IsCriticalPt 5 F x)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) :
    let _ := regularLevelChartedSpace hF_sm hreg_b
    let _ := (regular_level_is_smooth_4manifold hF_sm hreg_b).1
    ∀ p : CritInStrip5D F a b,
      { g : AnnularCInfFramedSphere {x : X // F x = b} ∅ //
        (∀ (w : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3),
          traj_loTube hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O p (w, θ) =
            g.extMap (θ.1, (1 / 2 : ℝ) • w.1)) ∧
        (∀ θ : SphereS2, Function.Bijective
          (fderiv ℝ (chartAt Euc4 (g.core θ) ∘ annularLocalFramedMap4D g θ)
            (euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2))))) } := by
    classical
    intro _ _ p
    let M_b := {x : X // F x = b}
    let loTube := traj_loTube hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O
    let loc5D := traj_loc5D D
    have hloc5D_in_ball := traj_loc5D_in_ball D
    have hbeltExt_F := traj_beltExt_F hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O
    have hloTube_eq_ext := traj_loTube_eq_ext hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O
    have hloTube_inj := (traj_loTube_props hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O).2.1
    let t_up : ℝ := b - (v + 10 * D.ε p)
    let Np : ℕ := D.slabOf p
    let basePt : M_b := loTube p (⟨0, mem_closedBall_self (by norm_num)⟩, northPoleU3)
    let extMap : Euc 3 × Euc 2 → M_b := fun q =>
      if hq : q ∈ annularSphereDomain then
        ⟨O.Φ_N Np t_up (loc5D p q), hbeltExt_F p q hq⟩
      else basePt
    have hloc5D_sm : ContMDiffOn (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc5)) ∞ (loc5D p) annularSphereDomain := by
      have hinner : ContDiffOn ℝ ∞ (fun q : Euc 3 × Euc 2 =>
          prodEucIso 2 3 (morse23FlowToConstLevel (D.ε p) (10 * D.ε p)
            ((2 * Real.sqrt (2 * D.ε p)) • (annularRadialPullback q).2)
            (Real.sqrt (D.ε p) • (annularRadialPullback q).1))) annularSphereDomain := by
        exact contDiffOn_prodEuc_morse23Flow (D.ε_pos p) (mul_pos (by norm_num : (0 : ℝ) < 10) (D.ε_pos p))
          ((contDiff_snd.comp_contDiffOn contDiffOn_annularRadialPullback).const_smul _)
          ((contDiff_fst.comp_contDiffOn contDiffOn_annularRadialPullback).const_smul _)
      exact (D.φ_symm_sm p).comp hinner.contMDiffOn fun q hq =>
        D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith [D.R_pos p])
          (Metric.ball_subset_closedBall (hloc5D_in_ball p q hq)))
    have hext_sm : ContMDiffOn (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ extMap annularSphereDomain := by
      intro q hq
      have h5_at : ContMDiffAt (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc5)) ∞ (fun r => (extMap r).1) q := by
        have hev : (fun r => (extMap r).1) =ᶠ[𝓝 q] fun r => O.Φ_N Np t_up (loc5D p r) := by
          filter_upwards [isOpen_annularSphereDomain.mem_nhds hq] with r hr
          simp only [extMap, hr, ↓reduceDIte]
        have hloc_at : ContMDiffAt (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc5)) ∞
            (fun r => O.Φ_N Np t_up (loc5D p r)) q := by
          have hpair : ContMDiffAt (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) ∞
              (fun r => (t_up, loc5D p r)) q :=
            contMDiffAt_const.prodMk (hloc5D_sm.contMDiffAt (isOpen_annularSphereDomain.mem_nhds hq))
          exact ContMDiffAt.comp (g := Function.uncurry (O.Φ_N Np)) (f := fun r => (t_up, loc5D p r))
            q ((O.ΦN_sm Np) (t_up, loc5D p q)) hpair
        exact hloc_at.congr_of_eventuallyEq hev
      have h5_euc5 : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞
          (fun z : Euc5 => (extMap ((prodEucIso 3 2).symm z)).1) (prodEucIso 3 2 q) := by
        have hsymm : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc 3 × Euc 2)) ∞
            (fun z : Euc5 => (prodEucIso 3 2).symm z) (prodEucIso 3 2 q) :=
          (prodEucIso 3 2).symm.contDiff.contMDiff.contMDiffAt
        have h5' : ContMDiffAt (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc5)) ∞
            (fun r => (extMap r).1) ((prodEucIso 3 2).symm (prodEucIso 3 2 q)) := by
          rwa [(prodEucIso 3 2).symm_apply_apply]
        exact h5'.comp (prodEucIso 3 2 q) hsymm
      have h4_euc5 : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc4)) ∞
          (fun z : Euc5 => extMap ((prodEucIso 3 2).symm z)) (prodEucIso 3 2 q) :=
        contMDiffAt_regularLevel_subtype_mk hF_sm hreg_b h5_euc5
      have h4_prod : ContMDiffAt (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞
          (fun r => extMap ((prodEucIso 3 2).symm (prodEucIso 3 2 r))) q :=
        h4_euc5.comp q (prodEucIso 3 2).contDiff.contMDiff.contMDiffAt
      exact (h4_prod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by
        dsimp only; rw [(prodEucIso 3 2).symm_apply_apply])).contMDiffWithinAt
    have hext_eq_loTube : ∀ (w : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3),
        loTube p (w, θ) = extMap (θ.1, (1 / 2 : ℝ) • w.1) := fun w θ => by
      apply Subtype.ext
      have hmem : (θ.1, (1 / 2 : ℝ) • w.1) ∈ annularSphereDomain :=
        mem_annularSphereDomain_of_sphere ⟨θ.1, θ.2⟩ _
      simp only [extMap, hmem, ↓reduceDIte]
      exact hloTube_eq_ext p w θ
    let framingFun : (SphereS2 × ClosedD2) → M_b := fun q => extMap (q.1.1, q.2.1)
    have hframing_cont : Continuous framingFun :=
      hext_sm.continuousOn.comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
        (fun q => mem_annularSphereDomain_of_sphere q.1 q.2.1)
    have hframing_inj : Function.Injective framingFun := fun ⟨θ₁, v₁⟩ ⟨θ₂, v₂⟩ hEq => by
      have hw₁ : (2 : ℝ) • v₁.1 ∈ Metric.closedBall (0 : Euc 2) 2 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]; norm_num
        linarith [mem_closedBall_zero_iff.mp v₁.2]
      have hw₂ : (2 : ℝ) • v₂.1 ∈ Metric.closedBall (0 : Euc 2) 2 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]; norm_num
        linarith [mem_closedBall_zero_iff.mp v₂.2]
      have h1 : (1 / 2 : ℝ) • ((2 : ℝ) • v₁.1) = v₁.1 := by rw [smul_smul]; norm_num
      have h2 : (1 / 2 : ℝ) • ((2 : ℝ) • v₂.1) = v₂.1 := by rw [smul_smul]; norm_num
      have hlt : loTube p (⟨(2 : ℝ) • v₁.1, hw₁⟩, ⟨θ₁.1, θ₁.2⟩) =
          loTube p (⟨(2 : ℝ) • v₂.1, hw₂⟩, ⟨θ₂.1, θ₂.2⟩) := by
        rw [hext_eq_loTube, hext_eq_loTube, h1, h2]; exact hEq
      have hp := hloTube_inj p hlt
      have hv_eq : v₁.1 = v₂.1 :=
        smul_right_injective (Euc 2) (by norm_num : (2 : ℝ) ≠ 0) (congrArg Subtype.val (congrArg Prod.fst hp))
      have hθ_eq : θ₁.1 = θ₂.1 := congrArg Subtype.val (congrArg Prod.snd hp)
      exact Prod.ext (Subtype.ext hθ_eq) (Subtype.ext hv_eq)
    let g : AnnularCInfFramedSphere M_b ∅ :=
      { framing := ⟨framingFun, hframing_cont⟩
        disjoint_K := Set.disjoint_empty _
        locally_injective := fun _ => ⟨Set.univ, isOpen_univ.mem_nhds trivial, fun _ _ _ _ h => hframing_inj h⟩
        extMap := extMap
        contMDiffOn_extMap := hext_sm
        extMap_eq := fun _ _ => rfl }
    refine ⟨g, hext_eq_loTube, ?_⟩
    -- Bijectivity of `fderiv` at every `θ : SphereS2` via injectivity into `Euc5` + `fderiv_morse23FlowToConstLevel_injective_at_core`!
    intro θ
    let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2))
    let q₀ : M_b := g.core θ
    let e4 := chartAt Euc4 q₀
    have hpt : annularLocalFramedMap4D g θ z₀ = q₀ := by
      simp only [annularLocalFramedMap4D, z₀, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact annularLocalCoreMap4D_apply_coord g θ
    have hinj : Function.Injective (fderiv ℝ (e4 ∘ annularLocalFramedMap4D g θ) z₀) := by
      -- Compose on the left with `D.φ p ∘ O.Φ_N Np (-t_up) ∘ Subtype.val ∘ e4.symm`!
      let ψ : Euc4 → Euc5 := fun u => D.φ p (O.Φ_N Np (-t_up) (e4.symm u).1)
      have hval_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) ∞ (Subtype.val : M_b → X) :=
        (regular_level_is_smooth_4manifold hF_sm hreg_b).2
      have hq₀_loc : O.Φ_N Np (-t_up) q₀.1 = loc5D p (θ.1, (0 : Euc 2)) := by
        have h1 : q₀.1 = O.Φ_N Np t_up (loc5D p (θ.1, (0 : Euc 2))) := by
          change (extMap (θ.1, (0 : Euc 2))).1 = _
          have hm : (θ.1, (0 : Euc 2)) ∈ annularSphereDomain := mem_annularSphereDomain_of_sphere θ 0
          simp only [extMap, hm, ↓reduceDIte]
        rw [h1, O.ΦN_add, neg_add_cancel, O.ΦN_zero]
      have hloc0_src : loc5D p (θ.1, (0 : Euc 2)) ∈ (D.φ p).source :=
        (D.φ p).map_target (D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith [D.R_pos p])
          (Metric.ball_subset_closedBall (hloc5D_in_ball p (θ.1, 0) (mem_annularSphereDomain_of_sphere θ 0)))))
      have hψ_cd : ContDiffAt ℝ ∞ ψ (e4 q₀) := by
        have he4_max : e4 ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M_b :=
          IsManifold.chart_mem_maximalAtlas q₀
        have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e4.symm (e4 q₀) :=
          (contMDiffOn_symm_of_mem_maximalAtlas he4_max).contMDiffAt
            (e4.open_target.mem_nhds (e4.map_source (mem_chart_source Euc4 q₀)))
        have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) ∞ (fun u => (e4.symm u).1) (e4 q₀) :=
          (hval_sm (e4.symm (e4 q₀))).comp (e4 q₀) h1
        have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) ∞ (fun u => O.Φ_N Np (-t_up) (e4.symm u).1) (e4 q₀) := by
          have hpair : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) ∞
              (fun u => (-t_up, (e4.symm u).1)) (e4 q₀) := contMDiffAt_const.prodMk h2
          exact ContMDiffAt.comp (g := Function.uncurry (O.Φ_N Np)) (f := fun u => (-t_up, (e4.symm u).1))
            (e4 q₀) ((O.ΦN_sm Np) (-t_up, (e4.symm (e4 q₀)).1)) hpair
        have hmem_src : O.Φ_N Np (-t_up) (e4.symm (e4 q₀)).1 ∈ (D.φ p).source := by
          rw [e4.left_inv (mem_chart_source Euc4 q₀), hq₀_loc]; exact hloc0_src
        have h4 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) ∞ ψ (e4 q₀) :=
          ((D.φ_sm p).contMDiffAt ((D.φ p).open_source.mem_nhds hmem_src)).comp (e4 q₀) h3
        exact contMDiffAt_iff_contDiffAt.mp h4
      let F_euc : Euc4 → Euc5 := fun z =>
        prodEucIso 2 3 (morse23FlowToConstLevel (D.ε p) (10 * D.ε p)
          ((2 * Real.sqrt (2 * D.ε p)) • (euc4ToEuc2Prod z).2)
          (Real.sqrt (D.ε p) • sphereLocalParam4D θ (euc4ToEuc2Prod z).1))
      have hev_comp : (ψ ∘ (e4 ∘ annularLocalFramedMap4D g θ)) =ᶠ[𝓝 z₀] F_euc := by
        have hcontG := (contMDiff_annularLocalFramedMap4D g θ).continuous.continuousAt (x := z₀)
        have hmem_e4 : ∀ᶠ z in 𝓝 z₀, annularLocalFramedMap4D g θ z ∈ e4.source :=
          hcontG.eventually (e4.open_source.mem_nhds (hpt.symm ▸ mem_chart_source Euc4 q₀))
        have hsmall_w : ∀ᶠ z in 𝓝 z₀, ‖(euc4ToEuc2Prod z).2‖ < 1 := by
          have hc : Continuous (fun z : Euc4 => ‖(euc4ToEuc2Prod z).2‖) :=
            continuous_norm.comp (continuous_snd.comp euc4ProdCLETraj.continuous)
          exact hc.continuousAt.eventually (isOpen_Iio.mem_nhds (by
            change ‖(euc4ToEuc2Prod z₀).2‖ < 1
            simp [z₀, euc4ToEuc2Prod_euc2ProdToEuc4]))
        filter_upwards [hmem_e4, hsmall_w] with z hz_src hz_w
        change D.φ p (O.Φ_N Np (-t_up) (e4.symm (e4 (annularLocalFramedMap4D g θ z))).1) = F_euc z
        rw [e4.left_inv hz_src]
        have hdom : (sphereLocalParam4D θ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) ∈ annularSphereDomain :=
          mem_annularSphereDomain_of_sphere ⟨sphereLocalParam4D θ _, sphereLocalParam4D_mem_sphere θ _⟩ _
        change D.φ p (O.Φ_N Np (-t_up) (extMap (sphereLocalParam4D θ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)).1) = F_euc z
        simp only [extMap, hdom, ↓reduceDIte, O.ΦN_add, neg_add_cancel, O.ΦN_zero]
        have hpull : annularRadialPullback (sphereLocalParam4D θ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) =
            (sphereLocalParam4D θ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) :=
          annularRadialPullback_eq_self ⟨sphereLocalParam4D θ _, sphereLocalParam4D_mem_sphere θ _⟩
            ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz_w.le⟩
        have hloc_tgt := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith [D.R_pos p])
          (Metric.ball_subset_closedBall (hloc5D_in_ball p _ hdom)))
        dsimp only [loc5D, traj_loc5D]
        rw [(D.φ p).right_inv hloc_tgt, hpull]
      have hfd_comp := fderiv_comp z₀
        (by change DifferentiableAt ℝ ψ (e4 (annularLocalFramedMap4D g θ z₀)); rw [hpt]; exact hψ_cd.differentiableAt (by simp))
        ((contDiffAt_chart_annularLocalFramedMap4D g θ).differentiableAt (by simp))
      rw [hev_comp.fderiv_eq] at hfd_comp
      have hFeuc_inj : Function.Injective (fderiv ℝ F_euc z₀) :=
        fderiv_morse23FlowToConstLevel_injective_at_core (D.ε_pos p)
          (mul_pos (by norm_num : (0 : ℝ) < 10) (D.ε_pos p))
          (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos two_pos (D.ε_pos p)))) θ
      intro u₁ u₂ hEq
      apply hFeuc_inj
      rw [hfd_comp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hEq]
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

private lemma traj_attach2Map_mem
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) :
    ∀ p (q : ModelA2),
      F (O.Φ_ext (a - (v - D.ε p)) (rawAttachPt D p q)) = a := by
  have hr_cont : Continuous r_sm := hr_sm.continuous
  have hBp_lt_N := traj_hBp_lt_N hslab_mono hδ_pos D
  intro p q
  let pt := (stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩
  let z₀ := rawAttachPt D p q
  have hmod : morseModel 2 3 pt.1 = -D.ε p := by
    have h := (stdHandle23HomeoModelH2Cap_attach (D.ε_pos p) pt).mp
    rw [(stdHandle23HomeoModelH2Cap (D.ε_pos p)).apply_symm_apply] at h; exact h q.2
  have hv_le : ‖pt.1.2‖ ^ 2 ≤ D.ε p := pt.2.2
  have hu_lo : D.ε p ≤ ‖pt.1.1‖ ^ 2 := by unfold morseModel at hmod; linarith [sq_nonneg ‖pt.1.2‖]
  have hu_hi : ‖pt.1.1‖ ^ 2 ≤ 8 * D.ε p := by unfold morseModel at hmod; linarith [D.ε_pos p]
  have hzr : r_sm z₀ < slabCut (2 * D.slabOf p + 2) := by
    rcases rawHandle2_sub_halfBall D p ⟨_, ⟨pt.1, pt.2, rfl⟩, rfl⟩ with ⟨y, hy, hyEq⟩
    exact hBp_lt_N p z₀ ⟨y, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hy), hyEq⟩
  have hdn := down_from_lower_coords_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p
    hu_lo hu_hi hv_le hmod.le hzr
  have hFz0 : F z₀ = v - D.ε p := F_rawAttachPt D p q
  have hFz0_ge : a ≤ F z₀ := by
    have : D.ε p ≤ (v - a) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_left (v - a) (b - v)])
    linarith
  have hFz0_le : F z₀ ≤ b := by linarith [D.ε_pos p]
  have hav' : ∀ τ ∈ Set.uIcc 0 (a - (v - D.ε p)), O.Φ_N (D.slabOf p) τ z₀ ∉ obsSet D := fun τ hτ => by
    rw [Set.uIcc_of_ge (by linarith)] at hτ
    have hτ' : τ ∈ Set.Icc (a - F z₀) 0 := by rwa [hFz0]
    exact fun h => hdn.2.1 τ hτ' (obsSet_subset_clObsSet D h)
  rw [O.Φ_ext_eq_N (D.slabOf p) z₀ (a - (v - D.ε p)) hzr hFz0_ge hFz0_le (by linarith) (by linarith) hav'
    (a - (v - D.ε p)) Set.right_mem_uIcc]
  have htr := O.trap_N (D.slabOf p) z₀ (a - (v - D.ε p)) hzr hFz0_ge hFz0_le (by linarith) (by linarith) hav'
    (a - (v - D.ε p)) Set.right_mem_uIcc
  linarith [htr.2.1]

private def traj_attach2Map
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) :
    CritInStrip5D F a b → ModelA2 → {x : X // F x = a} :=
  fun p q => ⟨O.Φ_ext (a - (v - D.ε p)) (rawAttachPt D p q),
    traj_attach2Map_mem hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O p q⟩

set_option maxHeartbeats 800000 in
private lemma traj_attach2Map_props
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) :
    let attach2Map := traj_attach2Map hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O
    (∀ p, Continuous (attach2Map p)) ∧
    (∀ p, Function.Injective (attach2Map p)) ∧
    Pairwise (Disjoint on fun p => Set.range (attach2Map p)) ∧
    LocallyFinite (fun p => Set.range (attach2Map p)) := by
  intro attach2Map
  have hr_cont : Continuous r_sm := hr_sm.continuous
  have hΦN_cont : ∀ N, Continuous (Function.uncurry (O.Φ_N N)) := fun N => (O.ΦN_sm N).continuous
  let M_a := {x : X // F x = a}
  have hBp_lt_N := traj_hBp_lt_N hslab_mono hδ_pos D
  have hattach_eq_N : ∀ p (q : ModelA2),
      (attach2Map p q).1 = O.Φ_N (D.slabOf p) (a - (v - D.ε p)) (rawAttachPt D p q) := by
    intro p q
    let pt := (stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩
    let z₀ := rawAttachPt D p q
    have hzr : r_sm z₀ < slabCut (2 * D.slabOf p + 2) := by
      rcases rawHandle2_sub_halfBall D p ⟨_, ⟨pt.1, pt.2, rfl⟩, rfl⟩ with ⟨y, hy, hyEq⟩
      exact hBp_lt_N p z₀ ⟨y, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hy), hyEq⟩
    have hdn := down_from_rawAttachPt_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p q hzr
    have hFz0 : F z₀ = v - D.ε p := F_rawAttachPt D p q
    have hFz0_ge : a ≤ F z₀ := by
      have : D.ε p ≤ (v - a) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_left (v - a) (b - v)])
      linarith
    have hav' : ∀ τ ∈ Set.uIcc 0 (a - (v - D.ε p)), O.Φ_N (D.slabOf p) τ z₀ ∉ obsSet D := fun τ hτ => by
      rw [Set.uIcc_of_ge (by linarith)] at hτ
      exact fun h => hdn.2.1 τ hτ (obsSet_subset_clObsSet D h)
    exact O.Φ_ext_eq_N (D.slabOf p) z₀ (a - (v - D.ε p)) hzr hFz0_ge (by linarith [D.ε_pos p])
      (by linarith) (by linarith) hav' (a - (v - D.ε p)) Set.right_mem_uIcc
  have hattach_cont : ∀ p, Continuous (attach2Map p) := fun p => by
    refine Continuous.subtype_mk ?_ _
    have hraw_cont : Continuous (rawAttachPt D p) := by
      have h1 : Continuous (fun q : ModelA2 =>
          prodEucIso 2 3 ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩).1) :=
        (prodEucIso 2 3).continuous.comp (continuous_subtype_val.comp
          ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm.continuous.comp
            (Continuous.subtype_mk continuous_subtype_val _)))
      exact (D.φ p).continuousOn_symm.comp_continuous h1 fun q => by
        have hsq := stdHandle23_norm_sq_le (D.ε_pos p) ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩).2
        exact D.cbR_sub_tgt p (Metric.mem_closedBall.mpr (by
          rw [dist_zero_right]; nlinarith [D.ε_le_R p, D.R_pos p, norm_nonneg (prodEucIso 2 3 ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩).1)]))
    exact ((hΦN_cont (D.slabOf p)).comp (continuous_const.prodMk hraw_cont)).congr fun q =>
      (hattach_eq_N p q).symm
  have hattach_inj : ∀ p, Function.Injective (attach2Map p) := fun p q₁ q₂ hEq => by
    have hval := congrArg Subtype.val hEq
    rw [hattach_eq_N p q₁, hattach_eq_N p q₂] at hval
    have hinv := congrArg (O.Φ_N (D.slabOf p) (-(a - (v - D.ε p)))) hval
    simp only [O.ΦN_add, neg_add_cancel, O.ΦN_zero] at hinv
    have h1 := D.cbR_sub_tgt p (Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]
      have := stdHandle23_norm_sq_le (D.ε_pos p) ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q₁.1, q₁.2.1⟩).2
      nlinarith [D.ε_le_R p, D.R_pos p, norm_nonneg (prodEucIso 2 3 ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q₁.1, q₁.2.1⟩).1)]))
    have h2 := D.cbR_sub_tgt p (Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]
      have := stdHandle23_norm_sq_le (D.ε_pos p) ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q₂.1, q₂.2.1⟩).2
      nlinarith [D.ε_le_R p, D.R_pos p, norm_nonneg (prodEucIso 2 3 ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q₂.1, q₂.2.1⟩).1)]))
    have hφ := congrArg (D.φ p) hinv
    unfold rawAttachPt at hφ
    rw [(D.φ p).right_inv h1, (D.φ p).right_inv h2] at hφ
    have hpt := Subtype.ext ((prodEucIso 2 3).injective hφ)
    have hH := (stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm.injective hpt
    exact Subtype.ext (congrArg (Subtype.val : ModelH2 → _) hH)
  have hattach_disj : Pairwise (Disjoint on fun p => Set.range (attach2Map p)) := by
    intro p₁ p₂ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    rintro x ⟨q₁, hx₁⟩ ⟨q₂, hx₂⟩
    suffices haux : ∀ (p₁ p₂ : CritInStrip5D F a b) (q₁ q₂ : ModelA2),
        p₁ ≠ p₂ → attach2Map p₁ q₁ = x → attach2Map p₂ q₂ = x → D.ε p₁ ≤ D.ε p₂ → False by
      rcases le_total (D.ε p₁) (D.ε p₂) with hle | hle
      · exact haux p₁ p₂ q₁ q₂ hne hx₁ hx₂ hle
      · exact haux p₂ p₁ q₂ q₁ hne.symm hx₂ hx₁ hle
    clear p₁ p₂ q₁ q₂ hne hx₁ hx₂
    intro p₁ p₂ q₁ q₂ hne hx₁ hx₂ hle
    let z₁ := rawAttachPt D p₁ q₁
    let z₂ := rawAttachPt D p₂ q₂
    let N : ℕ := max (D.slabOf p₁) (D.slabOf p₂) + 1
    let pt₁ := (stdHandle23HomeoModelH2Cap (D.ε_pos p₁)).symm ⟨q₁.1, q₁.2.1⟩
    let pt₂ := (stdHandle23HomeoModelH2Cap (D.ε_pos p₂)).symm ⟨q₂.1, q₂.2.1⟩
    have hm₁ : morseModel 2 3 pt₁.1 = -D.ε p₁ := by
      have h := (stdHandle23HomeoModelH2Cap_attach (D.ε_pos p₁) pt₁).mp
      rw [(stdHandle23HomeoModelH2Cap (D.ε_pos p₁)).apply_symm_apply] at h; exact h q₁.2
    have hm₂ : morseModel 2 3 pt₂.1 = -D.ε p₂ := by
      have h := (stdHandle23HomeoModelH2Cap_attach (D.ε_pos p₂) pt₂).mp
      rw [(stdHandle23HomeoModelH2Cap (D.ε_pos p₂)).apply_symm_apply] at h; exact h q₂.2
    have hzr1 : r_sm z₁ < slabCut (2 * N + 2) := by
      rcases rawHandle2_sub_halfBall D p₁ ⟨_, ⟨pt₁.1, pt₁.2, rfl⟩, rfl⟩ with ⟨y, hy, hyEq⟩
      exact lt_trans (hBp_lt_N p₁ z₁ ⟨y, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p₁]) (Metric.ball_subset_closedBall hy), hyEq⟩) (hslab_mono (by omega))
    have hzr2 : r_sm z₂ < slabCut (2 * N + 2) := by
      rcases rawHandle2_sub_halfBall D p₂ ⟨_, ⟨pt₂.1, pt₂.2, rfl⟩, rfl⟩ with ⟨y, hy, hyEq⟩
      exact lt_trans (hBp_lt_N p₂ z₂ ⟨y, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p₂]) (Metric.ball_subset_closedBall hy), hyEq⟩) (hslab_mono (by omega))
    have hdn1 := down_from_rawAttachPt_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p₁ q₁ hzr1
    have hdn2 := down_from_rawAttachPt_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p₂ q₂ hzr2
    have hF1 : F z₁ = v - D.ε p₁ := F_rawAttachPt D p₁ q₁
    have hF2 : F z₂ = v - D.ε p₂ := F_rawAttachPt D p₂ q₂
    have hF1_ge : a ≤ F z₁ := by
      have : D.ε p₁ ≤ (v - a) / 4000 := (D.ε_le_gap p₁).trans (by linarith [min_le_left (v - a) (b - v)])
      linarith
    have hF2_ge : a ≤ F z₂ := by
      have : D.ε p₂ ≤ (v - a) / 4000 := (D.ε_le_gap p₂).trans (by linarith [min_le_left (v - a) (b - v)])
      linarith
    have hav1 : ∀ τ ∈ Set.uIcc 0 (a - (v - D.ε p₁)), O.Φ_N N τ z₁ ∉ obsSet D := fun τ hτ => by
      rw [Set.uIcc_of_ge (by linarith)] at hτ
      exact fun h => hdn1.2.1 τ hτ (obsSet_subset_clObsSet D h)
    have hav2 : ∀ τ ∈ Set.uIcc 0 (a - (v - D.ε p₂)), O.Φ_N N τ z₂ ∉ obsSet D := fun τ hτ => by
      rw [Set.uIcc_of_ge (by linarith)] at hτ
      exact fun h => hdn2.2.1 τ hτ (obsSet_subset_clObsSet D h)
    have hEq_x : O.Φ_N N (a - (v - D.ε p₁)) z₁ = O.Φ_N N (a - (v - D.ε p₂)) z₂ := by
      have hx := congrArg Subtype.val (hx₁.trans hx₂.symm)
      change O.Φ_ext (a - (v - D.ε p₁)) z₁ = O.Φ_ext (a - (v - D.ε p₂)) z₂ at hx
      rw [O.Φ_ext_eq_N N z₁ _ hzr1 hF1_ge (by linarith [D.ε_pos p₁]) (by linarith) (by linarith) hav1 _ Set.right_mem_uIcc,
        O.Φ_ext_eq_N N z₂ _ hzr2 hF2_ge (by linarith [D.ε_pos p₂]) (by linarith) (by linarith) hav2 _ Set.right_mem_uIcc] at hx
      exact hx
    have hhit : O.Φ_N N (D.ε p₁ - D.ε p₂) z₁ = z₂ := by
      have h := congrArg (O.Φ_N N (-(a - (v - D.ε p₂)))) hEq_x
      simp only [O.ΦN_add, neg_add_cancel, O.ΦN_zero] at h
      have hsub : -(a - (v - D.ε p₂)) + (a - (v - D.ε p₁)) = D.ε p₁ - D.ε p₂ := by ring
      rwa [hsub] at h
    have hz₂_H : z₂ ∈ rawHandle2 D p₂ := ⟨_, ⟨pt₂.1, pt₂.2, rfl⟩, rfl⟩
    exact hdn1.2.2.1 (D.ε p₁ - D.ε p₂) ⟨by linarith, by linarith⟩ p₂ hne.symm (hhit.symm ▸ hz₂_H)
  have hattach_lf : LocallyFinite (fun p => Set.range (attach2Map p)) := by
    intro x
    obtain ⟨N, hN⟩ := hslab_unbdd x.1
    refine ⟨{z : M_a | r_sm z.1 < slabCut (2 * N + 2)},
      (isOpen_lt (hr_cont.comp continuous_subtype_val) continuous_const).mem_nhds hN, ?_⟩
    refine (D.slabOf_fin (2 * N + 4)).subset ?_
    rintro p ⟨x', ⟨q, hx'⟩, hx'r⟩
    by_contra hgt
    have hgt' : 2 * N + 4 < D.slabOf p := Nat.lt_of_not_ge hgt
    let pt := (stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩
    let z₀ := rawAttachPt D p q
    have hmod : morseModel 2 3 pt.1 = -D.ε p := by
      have h := (stdHandle23HomeoModelH2Cap_attach (D.ε_pos p) pt).mp
      rw [(stdHandle23HomeoModelH2Cap (D.ε_pos p)).apply_symm_apply] at h; exact h q.2
    have hzr : r_sm z₀ < slabCut (2 * D.slabOf p + 2) := by
      rcases rawHandle2_sub_halfBall D p ⟨_, ⟨pt.1, pt.2, rfl⟩, rfl⟩ with ⟨y, hy, hyEq⟩
      exact hBp_lt_N p z₀ ⟨y, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hy), hyEq⟩
    have hdn := down_from_rawAttachPt_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p q hzr
    have hFz0 : F z₀ = v - D.ε p := F_rawAttachPt D p q
    have hFz0_ge : a ≤ F z₀ := by
      have : D.ε p ≤ (v - a) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_left (v - a) (b - v)])
      linarith
    have hx'_eq : O.Φ_N (D.slabOf p) (a - (v - D.ε p)) z₀ = x'.1 := by
      rw [← hattach_eq_N p q, hx']
    have hrev_avoid : ∀ s ∈ Set.uIcc 0 ((v - D.ε p) - a), O.Φ_N (D.slabOf p) s x'.1 ∉ obsSet D := fun s hs => by
      rw [Set.uIcc_of_le (by linarith)] at hs
      rw [← hx'_eq, O.ΦN_add]
      exact fun h => hdn.2.1 (s + (a - (v - D.ε p))) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (obsSet_subset_clObsSet D h)
    have hx'r_big : r_sm x'.1 < slabCut (2 * D.slabOf p + 2) := lt_trans hx'r (hslab_mono (by omega))
    have hagree := O.agree_N (D.slabOf p) N x'.1 ((v - D.ε p) - a) hx'r_big hx'r
      (by rw [x'.2]) (by rw [x'.2]; linarith) (by rw [x'.2]; linarith) (by rw [x'.2]; linarith [D.ε_pos p]) hrev_avoid
    have hrev_avoidN : ∀ s ∈ Set.uIcc 0 ((v - D.ε p) - a), O.Φ_N N s x'.1 ∉ obsSet D := fun s hs => by
      rw [← hagree s hs]; exact hrev_avoid s hs
    have htrN := O.trap_N N x'.1 ((v - D.ε p) - a) hx'r (by rw [x'.2]) (by rw [x'.2]; linarith)
      (by rw [x'.2]; linarith) (by rw [x'.2]; linarith [D.ε_pos p]) hrev_avoidN ((v - D.ε p) - a) Set.right_mem_uIcc
    have hz0_eq : O.Φ_N N ((v - D.ε p) - a) x'.1 = z₀ := by
      rw [← hagree ((v - D.ε p) - a) Set.right_mem_uIcc, ← hx'_eq, O.ΦN_add,
        show (v - D.ε p) - a + (a - (v - D.ε p)) = 0 by ring, O.ΦN_zero]
    rw [hz0_eq] at htrN
    have hz0_slab : z₀ ∈ wallFreeSlabOn r_sm slabCut δ_wall (D.slabOf p) := by
      rcases rawHandle2_sub_halfBall D p ⟨_, ⟨pt.1, pt.2, rfl⟩, rfl⟩ with ⟨y, hy, hyEq⟩
      exact D.BR_sub_slab p ⟨y, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hy), hyEq⟩
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : D.slabOf p ≠ 0) with ⟨mp, hmp⟩
    rw [hmp] at hz0_slab
    have h1 := wallFreeSlabOn_gt_slabCut hδ_pos hz0_slab
    have h2 : slabCut (2 * N + 3) ≤ slabCut mp := hslab_mono.monotone (by omega)
    linarith [htrN.1]
  exact ⟨hattach_cont, hattach_inj, hattach_disj, hattach_lf⟩

private def traj_belt2Map
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) :
    CritInStrip5D F a b → ModelBelt2 → {x : X // F x = b} := fun p q =>
  traj_loTube hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O p
    (⟨(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.1, by
      have h1 : ‖(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.1‖ ≤ 1 :=
        mem_closedBall_zero_iff.mp (modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.2
      rw [mem_closedBall_zero_iff]; linarith⟩,
     ⟨(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1,
      (modelH2ToDiskCap_mem_ModelBelt2 one_pos ⟨q.1, q.2.1⟩).mpr q.2⟩)

private lemma traj_raw_corner_eq
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b) :
    ∀ p (q : ModelA2) (hB : q.1 ∈ ModelBelt2),
      rawAttachPt D p q = rawTubePt D p
        ⟨(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.1, by
          have h1 : ‖(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.1‖ ≤ 1 :=
            mem_closedBall_zero_iff.mp (modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.2
          rw [mem_closedBall_zero_iff]; linarith⟩
        ⟨(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1,
          (modelH2ToDiskCap_mem_ModelBelt2 one_pos ⟨q.1, q.2.1⟩).mpr hB⟩ := fun p q hB => by
  unfold rawAttachPt rawTubePt
  congr 2
  exact stdHandle23HomeoModelH2Cap_symm_belt (D.ε_pos p) ⟨q.1, hB⟩

set_option maxHeartbeats 800000 in
private lemma traj_avoid_down
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) :
    let belt2Map := traj_belt2Map hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O
    ∀ (y : {x : X // F x = b}),
      y ∉ (⋃ p, belt2Map p '' {q : ModelBelt2 | q.1 ∉ ModelA2}) →
      ∀ (N : ℕ), r_sm y.1 < slabCut (2 * N + 2) →
        (∀ τ ∈ Set.Icc (a - b) 0, O.Φ_N N τ y.1 ∉ clObsSet D) ∧
        (∀ τ ∈ Set.Icc (a - b) 0, ∀ p, O.Φ_N N τ y.1 ∈ rawHandle2 D p ↔
          ∃ (q : ModelBelt2) (_hA : q.1 ∈ ModelA2), y = belt2Map p q ∧ τ = (v - D.ε p) - b) := by
    intro belt2Map y hy_out N hyr
    have hr_cont : Continuous r_sm := hr_sm.continuous
    have hΦN_cont : ∀ M, Continuous (Function.uncurry (O.Φ_N M)) := fun M => (O.ΦN_sm M).continuous
    have hBp_lt_N := traj_hBp_lt_N hslab_mono hδ_pos D
    have hraw_corner_eq := traj_raw_corner_eq D
    have hγ_cont : Continuous (fun τ => O.Φ_N N τ y.1) :=
      (hΦN_cont N).comp (continuous_id.prodMk continuous_const)
    -- Step 3a: `y.1` cannot hit `clObsSet D` on `[a - b, 0]`!
    have hno_clObs : ∀ τ ∈ Set.Icc (a - b) 0, O.Φ_N N τ y.1 ∉ clObsSet D := by
      by_contra hnot; push Not at hnot
      let Hit : Set ℝ := {τ ∈ Set.Icc (a - b) 0 | O.Φ_N N τ y.1 ∈ clObsSet D}
      have hHit_ne : Hit.Nonempty := by rcases hnot with ⟨τ, hτ, hm⟩; exact ⟨τ, hτ, hm⟩
      have hHit_cl : IsClosed Hit :=
        isClosed_Icc.inter ((isClosed_clObsSet hr_cont hslab_mono hslab_unbdd hδ_pos D).preimage hγ_cont)
      let τ₁ : ℝ := sSup Hit
      have hτ₁_mem : τ₁ ∈ Hit := hHit_cl.csSup_mem hHit_ne ⟨0, fun _ h => h.1.2⟩
      have hτ₁_neg : τ₁ < 0 := lt_of_le_of_ne hτ₁_mem.1.2 fun h0 => by
        have h0' := hτ₁_mem.2; rw [h0, O.ΦN_zero N] at h0'
        rcases Set.mem_iUnion.mp h0' with ⟨p, z, hz, hzEq⟩
        have hFb : F y.1 = b := y.2
        rw [← hzEq, D.φ_quad p z (D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall
          (by linarith [sqrt_eps_div_four_lt_half_R D p, D.R_pos p]) hz)), morseQuad_eq_pos_sub_neg] at hFb
        have hysq : ‖z‖ ^ 2 ≤ D.ε p / 4 := by
          have hny : ‖z‖ ≤ Real.sqrt (D.ε p / 4) := mem_closedBall_zero_iff.mp hz
          have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ D.ε p / 4 by linarith [D.ε_pos p])
          nlinarith [norm_nonneg z, Real.sqrt_nonneg (D.ε p / 4)]
        have hsum : negNormSq 2 5 z + posNormSq 2 5 z = ‖z‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
          simp [negNormSq, posNormSq, Finset.sum_filter, Fin.sum_univ_five, Real.norm_eq_abs]; ring
        have hneg_nn : 0 ≤ negNormSq 2 5 z := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have : D.ε p ≤ (b - v) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_right (v - a) (b - v)])
        linarith
      have hav₁ : ∀ s ∈ Set.uIcc 0 τ₁, O.Φ_N N s y.1 ∉ obsSet D := fun s hs => by
        rw [Set.uIcc_of_ge hτ₁_neg.le] at hs
        rcases eq_or_lt_of_le hs.1 with rfl | hlt
        · intro hobs
          have hev := hγ_cont.continuousAt.eventually ((isOpen_obsSet D).mem_nhds hobs)
          obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hev
          let s' : ℝ := min 0 (τ₁ + δ / 2)
          have hs'_gt : τ₁ < s' := lt_min hτ₁_neg (by linarith)
          have hs'_dist : dist s' τ₁ < δ := by
            rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [min_le_right 0 (τ₁ + δ / 2)]
          exact not_lt.mpr (le_csSup (s := Hit) ⟨0, fun _ h => h.1.2⟩
            ⟨⟨hτ₁_mem.1.1.trans hs'_gt.le, min_le_left _ _⟩, obsSet_subset_clObsSet D (hδ_sub hs'_dist)⟩) hs'_gt
        · intro hobs
          exact not_lt.mpr (le_csSup (s := Hit) ⟨0, fun _ h => h.1.2⟩
            ⟨⟨hτ₁_mem.1.1.trans hlt.le, hs.2⟩, obsSet_subset_clObsSet D hobs⟩) hlt
      have htr₁ := O.trap_N N y.1 τ₁ hyr (by rw [y.2]; linarith) (by rw [y.2])
        (by rw [y.2]; linarith [hτ₁_mem.1.1]) (by rw [y.2]; linarith [hτ₁_mem.1.2]) hav₁
      rcases Set.mem_iUnion.mp hτ₁_mem.2 with ⟨p, z₁, hz₁_cb, hz₁_eq⟩
      have hε := D.ε_pos p; have hεR := D.ε_le_R p; have hRp := D.R_pos p
      have hz₁_cb_half : z₁ ∈ Metric.closedBall (0 : Euc5) (D.R p / 2) :=
        Metric.closedBall_subset_closedBall (sqrt_eps_div_four_lt_half_R D p).le hz₁_cb
      have hz₁_tgt : z₁ ∈ (D.φ p).target := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hz₁_cb_half)
      -- Follow forward from `τ₁` inside `closedBall 0 (D.R p / 2)`: since `O.Φ_N N 0 y.1 = y.1 ∉ B_p`,
      -- take first exit `τ_ex ∈ (τ₁, 0]` from `ball 0 (D.R p / 2)`!
      let Ex : Set ℝ := {s ∈ Set.Icc τ₁ 0 | O.Φ_N N s y.1 ∉ (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2)}
      have h0_not_in : O.Φ_N N 0 y.1 ∉ (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2) := by
        rw [O.ΦN_zero N]
        rintro ⟨w, hw, hwEq⟩
        have hF_lt := (D.BR_sub_int_strip p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hw))).2
        rw [hwEq, y.2] at hF_lt; exact lt_irrefl b hF_lt
      have hEx_ne : Ex.Nonempty := ⟨0, ⟨hτ₁_neg.le, le_rfl⟩, h0_not_in⟩
      have hball_open : IsOpen ((D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2)) := by
        have hsub : Metric.ball (0 : Euc5) (D.R p / 2) ⊆ (D.φ p).target := fun w hw =>
          D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hw))
        have hEq : (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2) =
            (D.φ p).source ∩ (D.φ p) ⁻¹' Metric.ball (0 : Euc5) (D.R p / 2) := by
          ext w; constructor
          · rintro ⟨u, hu, rfl⟩; exact ⟨(D.φ p).map_target (hsub hu), by rw [Set.mem_preimage, (D.φ p).right_inv (hsub hu)]; exact hu⟩
          · rintro ⟨hw, hφw⟩; exact ⟨D.φ p w, hφw, (D.φ p).left_inv hw⟩
        rw [hEq]; exact (D.φ p).continuousOn.isOpen_inter_preimage (D.φ p).open_source Metric.isOpen_ball
      have hEx_cl : IsClosed Ex := isClosed_Icc.inter (hball_open.isClosed_compl.preimage hγ_cont)
      let τ_ex : ℝ := sInf Ex
      have hτex_mem : τ_ex ∈ Ex := hEx_cl.csInf_mem hEx_ne ⟨τ₁, fun _ h => h.1.1⟩
      have hτex_gt : τ₁ < τ_ex := lt_of_le_of_ne hτex_mem.1.1 fun h => by
        have h' := hτex_mem.2; rw [← h, ← hz₁_eq] at h'
        exact h' ⟨z₁, Metric.closedBall_subset_ball (sqrt_eps_div_four_lt_half_R D p) hz₁_cb, rfl⟩
      have hin_ball : ∀ s ∈ Set.Icc τ₁ τ_ex, O.Φ_N N s y.1 ∈ (D.φ p).symm ''
          (Metric.closedBall (0 : Euc5) (D.R p / 2) \ {0}) := by
        intro s hs
        have hnot0 : O.Φ_N N s y.1 ∉ obsSet D := hav₁ s (by rw [Set.uIcc_of_ge hτ₁_neg.le]; exact ⟨hs.1, hs.2.trans hτex_mem.1.2⟩)
        have hmem_cb : O.Φ_N N s y.1 ∈ (D.φ p).symm '' Metric.closedBall (0 : Euc5) (D.R p / 2) := by
          rcases eq_or_lt_of_le hs.2 with rfl | hlt
          · have hsub : Set.Ico τ₁ τ_ex ⊆ (fun τ => O.Φ_N N τ y.1) ⁻¹' ((D.φ p).symm '' Metric.closedBall (0 : Euc5) (D.R p / 2)) :=
              fun τ hτ => by
                have hin' : O.Φ_N N τ y.1 ∈ (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2) := by
                  by_contra hno
                  exact not_lt.mpr (csInf_le (s := Ex) ⟨τ₁, fun _ h => h.1.1⟩ ⟨⟨hτ.1, hτ.2.le.trans hτex_mem.1.2⟩, hno⟩) hτ.2
                rcases hin' with ⟨w, hw, hwEq⟩; exact ⟨w, Metric.ball_subset_closedBall hw, hwEq⟩
            have hKcl : IsClosed ((D.φ p).symm '' Metric.closedBall (0 : Euc5) (D.R p / 2)) :=
              ((isCompact_closedBall (0 : Euc5) _).image_of_continuousOn
                ((D.φ p).continuousOn_symm.mono fun w hw => D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hw))).isClosed
            exact closure_minimal hsub (hKcl.preimage hγ_cont) (by rw [closure_Ico hτex_gt.ne]; exact ⟨hτex_gt.le, le_rfl⟩)
          · have hin' : O.Φ_N N s y.1 ∈ (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2) := by
              by_contra hno
              exact not_lt.mpr (csInf_le (s := Ex) ⟨τ₁, fun _ h => h.1.1⟩ ⟨⟨hs.1, hlt.le.trans hτex_mem.1.2⟩, hno⟩) hlt
            rcases hin' with ⟨w, hw, hwEq⟩; exact ⟨w, Metric.ball_subset_closedBall hw, hwEq⟩
        rcases hmem_cb with ⟨w, hw, hwEq⟩
        refine ⟨w, ⟨hw, fun h0 => hnot0 ?_⟩, hwEq⟩
        rw [← hwEq, h0]; exact Set.mem_iUnion.mpr ⟨p, 0, Metric.mem_ball_self (Real.sqrt_pos.mpr (by positivity)), rfl⟩
      have hexact := O.morse23_exact_on_segment hF_sm hτex_gt.le
        (fun s hs => (htr₁ s (by rw [Set.uIcc_of_ge hτ₁_neg.le]; exact ⟨hs.1, hs.2.trans hτex_mem.1.2⟩)).2.2) hin_ball
      dsimp only at hexact
      have hφ1 : D.φ p (O.Φ_N N τ₁ y.1) = z₁ := by rw [← hz₁_eq, (D.φ p).right_inv hz₁_tgt]
      let u₁ := ((prodEucIso 2 3).symm z₁).1
      let v₁ := ((prodEucIso 2 3).symm z₁).2
      have hnsq1 : ‖u₁‖ ^ 2 + ‖v₁‖ ^ 2 ≤ D.ε p / 4 := by
        have h1 : ‖z₁‖ ^ 2 = ‖u₁‖ ^ 2 + ‖v₁‖ ^ 2 := by
          have := (prodEucIso 2 3).apply_symm_apply z₁; rw [← this, prodEucIso_norm_sq]
        have hny : ‖z₁‖ ≤ Real.sqrt (D.ε p / 4) := mem_closedBall_zero_iff.mp hz₁_cb
        have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ D.ε p / 4 by positivity)
        nlinarith [norm_nonneg z₁, Real.sqrt_nonneg (D.ε p / 4)]
      -- At `τ_ex`, `‖y(τ_ex)‖ = D.R p / 2`, while `‖u(τ_ex)‖² ≤ ‖u₁‖² ≤ D.ε p / 4`,
      -- so `‖v(τ_ex)‖² = (D.R p / 2)² - ‖u(τ_ex)‖² > D.ε p`!
      rcases hin_ball τ_ex ⟨hτex_gt.le, le_rfl⟩ with ⟨z_ex, ⟨hzex_cb, _⟩, hzex_eq⟩
      have hzex_tgt : z_ex ∈ (D.φ p).target := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hzex_cb)
      have hφex : D.φ p (O.Φ_N N τ_ex y.1) = z_ex := by rw [← hzex_eq, (D.φ p).right_inv hzex_tgt]
      have hzex_norm : ‖z_ex‖ = D.R p / 2 := by
        refine le_antisymm (mem_closedBall_zero_iff.mp hzex_cb) ?_
        by_contra hlt; push Not at hlt
        exact hτex_mem.2 ⟨z_ex, Metric.mem_ball.mpr (by rwa [dist_zero_right]), hzex_eq⟩
      have hmono_ex := hexact.2.1 τ₁ ⟨le_rfl, hτex_gt.le⟩ τ_ex ⟨hτex_gt.le, le_rfl⟩ hτex_gt.le
      rw [hφ1, hφex] at hmono_ex
      have hv_ex_gt : D.ε p < ‖((prodEucIso 2 3).symm z_ex).2‖ ^ 2 := by
        have h1 : ‖z_ex‖ ^ 2 = ‖((prodEucIso 2 3).symm z_ex).1‖ ^ 2 + ‖((prodEucIso 2 3).symm z_ex).2‖ ^ 2 := by
          have hiso : prodEucIso 2 3 (((prodEucIso 2 3).symm z_ex).1, ((prodEucIso 2 3).symm z_ex).2) = z_ex :=
            (prodEucIso 2 3).apply_symm_apply z_ex
          conv_lhs => rw [← hiso]
          rw [prodEucIso_norm_sq]
        rw [hzex_norm] at h1
        nlinarith [sq_nonneg ‖v₁‖]
      -- By IVT on `s ↦ ‖v(s)‖²` on `[τ₁, τ_ex]`, there exists `τ* ∈ [τ₁, τ_ex]` with `‖v(τ*)‖² = D.ε p`!
      have hv_cont : ContinuousOn (fun s => ‖((prodEucIso 2 3).symm (D.φ p (O.Φ_N N s y.1))).2‖ ^ 2) (Set.Icc τ₁ τ_ex) := by
        have hφ_cont : ContinuousOn (fun s => D.φ p (O.Φ_N N s y.1)) (Set.Icc τ₁ τ_ex) :=
          (D.φ p).continuousOn.comp hγ_cont.continuousOn fun s hs => by
            rcases hin_ball s hs with ⟨w, ⟨hw, _⟩, hwEq⟩
            rw [← hwEq]; exact (D.φ p).map_target (D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hw))
        exact ((continuous_norm.comp (continuous_snd.comp (prodEucIso 2 3).symm.continuous)).pow 2).comp_continuousOn hφ_cont
      have hmem_ivt : D.ε p ∈ Set.Icc (‖v₁‖ ^ 2) (‖((prodEucIso 2 3).symm z_ex).2‖ ^ 2) :=
        ⟨by linarith [sq_nonneg ‖u₁‖], hv_ex_gt.le⟩
      have hivt := intermediate_value_Icc hτex_gt.le hv_cont (by rw [hφ1, hφex]; exact hmem_ivt)
      obtain ⟨τs, hτs_Icc, hτs_eq⟩ := hivt
      rcases hin_ball τs hτs_Icc with ⟨z_s, ⟨hzs_cb, _⟩, hzs_eq⟩
      have hzs_tgt : z_s ∈ (D.φ p).target := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hzs_cb)
      have hφs : D.φ p (O.Φ_N N τs y.1) = z_s := by rw [← hzs_eq, (D.φ p).right_inv hzs_tgt]
      let u_s := ((prodEucIso 2 3).symm z_s).1
      let v_s := ((prodEucIso 2 3).symm z_s).2
      dsimp only at hτs_eq
      rw [hφs] at hτs_eq
      have hu_s_lt : ‖u_s‖ ^ 2 < 2 * D.ε p := by
        have hms := hexact.2.1 τ₁ ⟨le_rfl, hτex_gt.le⟩ τs hτs_Icc hτs_Icc.1
        rw [hφ1, hφs] at hms
        linarith [sq_nonneg ‖v₁‖]
      -- Construct `q_s : ModelBelt2` with `q_s.1 ∉ ModelA2` such that `y = belt2Map p q_s`!
      have hst_mem : (u_s, v_s) ∈ StdHandle23 (D.ε p) := by
        refine ⟨?_, hτs_eq.le⟩
        unfold morseModel; linarith
      let qH : ModelH2 := stdHandle23HomeoModelH2Cap (D.ε_pos p) ⟨(u_s, v_s), hst_mem⟩
      have hqH_belt : qH.1 ∈ ModelBelt2 := (stdHandle23HomeoModelH2Cap_belt (D.ε_pos p) _).mpr hτs_eq
      have hqH_notA : qH.1 ∉ ModelA2 := by
        rw [stdHandle23HomeoModelH2Cap_attach (D.ε_pos p)]
        unfold morseModel; linarith
      let qB : ModelBelt2 := ⟨qH.1, hqH_belt⟩
      have hy_eq_belt : y = belt2Map p qB := by
        apply Subtype.ext
        let w_q : Metric.closedBall (0 : Euc 2) 2 := ⟨(modelH2ToDiskCap one_pos qH).1.1, by
          have h1 := mem_closedBall_zero_iff.mp (modelH2ToDiskCap one_pos qH).1.2
          rw [mem_closedBall_zero_iff]; linarith⟩
        let θ_q : unitSphere 3 := ⟨(modelH2ToDiskCap one_pos qH).2.1,
          (modelH2ToDiskCap_mem_ModelBelt2 one_pos qH).mpr hqH_belt⟩
        have hraw_eq : rawTubePt D p w_q θ_q = O.Φ_N N τs y.1 := by
          have hsym := stdHandle23HomeoModelH2Cap_symm_belt (D.ε_pos p) qB
          have hleft : ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm qH).1 = (u_s, v_s) :=
            congrArg Subtype.val ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm_apply_apply _)
          have heq_p : (Real.sqrt (2 * D.ε p) • w_q.1, Real.sqrt (D.ε p) • θ_q.1) = (u_s, v_s) :=
            hsym.symm.trans hleft
          rw [← hzs_eq]
          unfold rawTubePt
          rw [heq_p, (prodEucIso 2 3).apply_symm_apply z_s]
        have hF_s : F (rawTubePt D p w_q θ_q) = b + τs := by
          rw [hraw_eq]
          have h1 := (htr₁ τs (by rw [Set.uIcc_of_ge hτ₁_neg.le]; exact ⟨hτs_Icc.1, hτs_Icc.2.trans hτex_mem.1.2⟩)).2.1
          rw [y.2] at h1; exact h1
        have hzr_s : r_sm (rawTubePt D p w_q θ_q) < slabCut (2 * (N + 1) + 2) := by
          rw [hraw_eq]
          have h1 := (htr₁ τs (by rw [Set.uIcc_of_ge hτ₁_neg.le]; exact ⟨hτs_Icc.1, hτs_Icc.2.trans hτex_mem.1.2⟩)).1
          exact lt_trans h1 (hslab_mono (by omega))
        have hyr_big : r_sm y.1 < slabCut (2 * (N + 1) + 2) := lt_trans hyr (hslab_mono (by omega))
        have hagree := O.agree_N N (N + 1) y.1 τ₁ hyr hyr_big (by rw [y.2]; linarith) (by rw [y.2])
          (by rw [y.2]; linarith [hτ₁_mem.1.1]) (by rw [y.2]; linarith [hτ₁_mem.1.2]) hav₁
        have hraw_eq1 : rawTubePt D p w_q θ_q = O.Φ_N (N + 1) τs y.1 :=
          hraw_eq.trans (hagree τs (by rw [Set.uIcc_of_ge hτ₁_neg.le]; exact ⟨hτs_Icc.1, hτs_Icc.2.trans hτex_mem.1.2⟩))
        have hav_fwd : ∀ s ∈ Set.uIcc 0 (b - F (rawTubePt D p w_q θ_q)),
            O.Φ_N (N + 1) s (rawTubePt D p w_q θ_q) ∉ obsSet D := fun s hs => by
          have hbf : b - F (rawTubePt D p w_q θ_q) = -τs := by linarith
          rw [hbf, Set.uIcc_of_le (by linarith [hτs_Icc.2, hτex_mem.1.2])] at hs
          rw [hraw_eq1, O.ΦN_add]
          have hmem_u : s + τs ∈ Set.uIcc 0 τ₁ := by
            rw [Set.uIcc_of_ge hτ₁_neg.le]; exact ⟨by linarith [hτs_Icc.1, hs.1], by linarith [hs.2]⟩
          rw [← hagree (s + τs) hmem_u]
          exact hav₁ (s + τs) hmem_u
        have hF_s_ge : a ≤ F (rawTubePt D p w_q θ_q) := by linarith [hτ₁_mem.1.1, hτs_Icc.1]
        have hF_s_le : F (rawTubePt D p w_q θ_q) ≤ b := by linarith [hτs_Icc.2, hτex_mem.1.2]
        change y.1 = O.Φ_ext (b - F (rawTubePt D p w_q θ_q)) (rawTubePt D p w_q θ_q)
        rw [O.Φ_ext_eq_N (N + 1) (rawTubePt D p w_q θ_q) (b - F (rawTubePt D p w_q θ_q)) hzr_s
          hF_s_ge hF_s_le (by linarith) (by linarith) hav_fwd _ Set.right_mem_uIcc,
          hF_s, hraw_eq1, O.ΦN_add, show b - (b + τs) + τs = 0 by ring, O.ΦN_zero]
      exact hy_out (Set.mem_iUnion.mpr ⟨p, qB, hqH_notA, hy_eq_belt.symm⟩)
    -- Step 3b: Characterization of `O.Φ_N N τ y.1 ∈ rawHandle2 D p` for `τ ∈ [a - b, 0]`!
    have hav_all : ∀ s ∈ Set.uIcc 0 (a - b), O.Φ_N N s y.1 ∉ obsSet D := fun s hs => by
      rw [Set.uIcc_of_ge (by linarith)] at hs
      exact fun h => hno_clObs s hs (obsSet_subset_clObsSet D h)
    have htr_all := O.trap_N N y.1 (a - b) hyr (by rw [y.2]; linarith) (by rw [y.2])
      (by rw [y.2]; linarith) (by rw [y.2]; linarith) hav_all
    refine ⟨hno_clObs, ?_⟩
    intro τ hτ p
    constructor
    · intro hH
      have hε := D.ε_pos p; have hεR := D.ε_le_R p; have hRp := D.R_pos p
      rcases hH with ⟨_, ⟨⟨u₀, v₀⟩, hst0, rfl⟩, hz0_eq⟩
      let z₀ : Euc5 := prodEucIso 2 3 (u₀, v₀)
      have hz0_ball : z₀ ∈ Metric.ball (0 : Euc5) (D.R p / 2) := by
        rw [Metric.mem_ball, dist_zero_right]
        have := stdHandle23_norm_sq_le hε hst0
        nlinarith [norm_nonneg z₀]
      have hz0_tgt : z₀ ∈ (D.φ p).target :=
        D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hz0_ball))
      -- Follow forward from `τ` to first exit `τ_ex ∈ (τ, 0]` from `ball 0 (D.R p / 2)`:
      let Ex : Set ℝ := {s ∈ Set.Icc τ 0 | O.Φ_N N s y.1 ∉ (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2)}
      have h0_not_in : O.Φ_N N 0 y.1 ∉ (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2) := by
        rw [O.ΦN_zero N]; rintro ⟨w, hw, hwEq⟩
        have hF_lt := (D.BR_sub_int_strip p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hw))).2
        rw [hwEq, y.2] at hF_lt; exact lt_irrefl b hF_lt
      have hball_open : IsOpen ((D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2)) := by
        have hsub : Metric.ball (0 : Euc5) (D.R p / 2) ⊆ (D.φ p).target := fun w hw =>
          D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hw))
        have hEq : (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2) =
            (D.φ p).source ∩ (D.φ p) ⁻¹' Metric.ball (0 : Euc5) (D.R p / 2) := by
          ext w; constructor
          · rintro ⟨u, hu, rfl⟩; exact ⟨(D.φ p).map_target (hsub hu), by rw [Set.mem_preimage, (D.φ p).right_inv (hsub hu)]; exact hu⟩
          · rintro ⟨hw, hφw⟩; exact ⟨D.φ p w, hφw, (D.φ p).left_inv hw⟩
        rw [hEq]; exact (D.φ p).continuousOn.isOpen_inter_preimage (D.φ p).open_source Metric.isOpen_ball
      have hEx_cl : IsClosed Ex := isClosed_Icc.inter (hball_open.isClosed_compl.preimage hγ_cont)
      let τ_ex : ℝ := sInf Ex
      have hτex_mem : τ_ex ∈ Ex := hEx_cl.csInf_mem ⟨0, ⟨hτ.2, le_rfl⟩, h0_not_in⟩ ⟨τ, fun _ h => h.1.1⟩
      have hτex_gt : τ < τ_ex := lt_of_le_of_ne hτex_mem.1.1 fun h => by
        have h' := hτex_mem.2; rw [← h, ← hz0_eq] at h'; exact h' ⟨z₀, hz0_ball, rfl⟩
      have hin_ball : ∀ s ∈ Set.Icc τ τ_ex, O.Φ_N N s y.1 ∈ (D.φ p).symm ''
          (Metric.closedBall (0 : Euc5) (D.R p / 2) \ {0}) := by
        intro s hs
        have hnot0 : O.Φ_N N s y.1 ∉ obsSet D :=
          hav_all s (by rw [Set.uIcc_of_ge (by linarith)]; exact ⟨hτ.1.trans hs.1, hs.2.trans hτex_mem.1.2⟩)
        have hmem_cb : O.Φ_N N s y.1 ∈ (D.φ p).symm '' Metric.closedBall (0 : Euc5) (D.R p / 2) := by
          rcases eq_or_lt_of_le hs.2 with rfl | hlt
          · have hsub : Set.Ico τ τ_ex ⊆ (fun s' => O.Φ_N N s' y.1) ⁻¹' ((D.φ p).symm '' Metric.closedBall (0 : Euc5) (D.R p / 2)) :=
              fun s' hs' => by
                have hin' : O.Φ_N N s' y.1 ∈ (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2) := by
                  by_contra hno
                  exact not_lt.mpr (csInf_le (s := Ex) ⟨τ, fun _ h => h.1.1⟩ ⟨⟨hs'.1, hs'.2.le.trans hτex_mem.1.2⟩, hno⟩) hs'.2
                rcases hin' with ⟨w, hw, hwEq⟩; exact ⟨w, Metric.ball_subset_closedBall hw, hwEq⟩
            have hKcl : IsClosed ((D.φ p).symm '' Metric.closedBall (0 : Euc5) (D.R p / 2)) :=
              ((isCompact_closedBall (0 : Euc5) _).image_of_continuousOn
                ((D.φ p).continuousOn_symm.mono fun w hw => D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hw))).isClosed
            exact closure_minimal hsub (hKcl.preimage hγ_cont) (by rw [closure_Ico hτex_gt.ne]; exact ⟨hτex_gt.le, le_rfl⟩)
          · have hin' : O.Φ_N N s y.1 ∈ (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2) := by
              by_contra hno
              exact not_lt.mpr (csInf_le (s := Ex) ⟨τ, fun _ h => h.1.1⟩ ⟨⟨hs.1, hlt.le.trans hτex_mem.1.2⟩, hno⟩) hlt
            rcases hin' with ⟨w, hw, hwEq⟩; exact ⟨w, Metric.ball_subset_closedBall hw, hwEq⟩
        rcases hmem_cb with ⟨w, hw, hwEq⟩
        refine ⟨w, ⟨hw, fun h0 => hnot0 ?_⟩, hwEq⟩
        rw [← hwEq, h0]; exact Set.mem_iUnion.mpr ⟨p, 0, Metric.mem_ball_self (Real.sqrt_pos.mpr (by positivity)), rfl⟩
      have hexact := O.morse23_exact_on_segment hF_sm hτex_gt.le
        (fun s hs => (htr_all s (by rw [Set.uIcc_of_ge (by linarith)]; exact ⟨hτ.1.trans hs.1, hs.2.trans hτex_mem.1.2⟩)).2.2) hin_ball
      dsimp only at hexact
      have hφ0 : D.φ p (O.Φ_N N τ y.1) = z₀ := by rw [← hz0_eq, (D.φ p).right_inv hz0_tgt]
      have hu0_eq : ((prodEucIso 2 3).symm (D.φ p (O.Φ_N N τ y.1))).1 = u₀ := by
        rw [hφ0]; exact congrArg Prod.fst ((prodEucIso 2 3).symm_apply_apply (u₀, v₀))
      have hv0_eq : ((prodEucIso 2 3).symm (D.φ p (O.Φ_N N τ y.1))).2 = v₀ := by
        rw [hφ0]; exact congrArg Prod.snd ((prodEucIso 2 3).symm_apply_apply (u₀, v₀))
      rcases hin_ball τ_ex ⟨hτex_gt.le, le_rfl⟩ with ⟨z_ex, ⟨hzex_cb, _⟩, hzex_eq⟩
      have hzex_tgt : z_ex ∈ (D.φ p).target := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hzex_cb)
      have hφex : D.φ p (O.Φ_N N τ_ex y.1) = z_ex := by rw [← hzex_eq, (D.φ p).right_inv hzex_tgt]
      have hzex_norm : ‖z_ex‖ = D.R p / 2 := by
        refine le_antisymm (mem_closedBall_zero_iff.mp hzex_cb) ?_
        by_contra hlt; push Not at hlt
        exact hτex_mem.2 ⟨z_ex, Metric.mem_ball.mpr (by rwa [dist_zero_right]), hzex_eq⟩
      have hmono_ex := hexact.2.1 τ ⟨le_rfl, hτex_gt.le⟩ τ_ex ⟨hτex_gt.le, le_rfl⟩ hτex_gt.le
      rw [hu0_eq, hv0_eq, hφex] at hmono_ex
      have hu0_le : ‖u₀‖ ^ 2 ≤ 2 * D.ε p := by
        have h1 : -D.ε p ≤ -‖u₀‖ ^ 2 + ‖v₀‖ ^ 2 := hst0.1
        linarith [hst0.2]
      have hv_ex_gt : D.ε p < ‖((prodEucIso 2 3).symm z_ex).2‖ ^ 2 := by
        have h1 : ‖z_ex‖ ^ 2 = ‖((prodEucIso 2 3).symm z_ex).1‖ ^ 2 + ‖((prodEucIso 2 3).symm z_ex).2‖ ^ 2 := by
          have hiso : prodEucIso 2 3 (((prodEucIso 2 3).symm z_ex).1, ((prodEucIso 2 3).symm z_ex).2) = z_ex :=
            (prodEucIso 2 3).apply_symm_apply z_ex
          conv_lhs => rw [← hiso]
          rw [prodEucIso_norm_sq]
        rw [hzex_norm] at h1; nlinarith
      have hv_cont : ContinuousOn (fun s => ‖((prodEucIso 2 3).symm (D.φ p (O.Φ_N N s y.1))).2‖ ^ 2) (Set.Icc τ τ_ex) := by
        have hφ_cont : ContinuousOn (fun s => D.φ p (O.Φ_N N s y.1)) (Set.Icc τ τ_ex) :=
          (D.φ p).continuousOn.comp hγ_cont.continuousOn fun s hs => by
            rcases hin_ball s hs with ⟨w, ⟨hw, _⟩, hwEq⟩
            rw [← hwEq]; exact (D.φ p).map_target (D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hw))
        exact ((continuous_norm.comp (continuous_snd.comp (prodEucIso 2 3).symm.continuous)).pow 2).comp_continuousOn hφ_cont
      have hivt := intermediate_value_Icc hτex_gt.le hv_cont
        (by rw [hv0_eq, hφex]; exact ⟨hst0.2, hv_ex_gt.le⟩)
      obtain ⟨τs, hτs_Icc, hτs_eq⟩ := hivt
      rcases hin_ball τs hτs_Icc with ⟨z_s, ⟨hzs_cb, _⟩, hzs_eq⟩
      have hzs_tgt : z_s ∈ (D.φ p).target := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hzs_cb)
      have hφs : D.φ p (O.Φ_N N τs y.1) = z_s := by rw [← hzs_eq, (D.φ p).right_inv hzs_tgt]
      let u_s := ((prodEucIso 2 3).symm z_s).1
      let v_s := ((prodEucIso 2 3).symm z_s).2
      dsimp only at hτs_eq
      rw [hφs] at hτs_eq
      have hprod_s := hexact.1 τs hτs_Icc
      rw [hφs, hu0_eq, hv0_eq, hτs_eq] at hprod_s
      have hhyp := stdHandle23_hyperbolic_le hε hst0
      have hu_s_le : ‖u_s‖ ^ 2 ≤ 2 * D.ε p := by nlinarith [hprod_s, hhyp.1]
      have hst_s : (u_s, v_s) ∈ StdHandle23 (D.ε p) := ⟨by unfold morseModel; linarith, hτs_eq.le⟩
      let qH : ModelH2 := stdHandle23HomeoModelH2Cap hε ⟨(u_s, v_s), hst_s⟩
      have hqH_belt : qH.1 ∈ ModelBelt2 := (stdHandle23HomeoModelH2Cap_belt hε _).mpr hτs_eq
      let qB : ModelBelt2 := ⟨qH.1, hqH_belt⟩
      have hy_eq_belt : y = belt2Map p qB := by
        apply Subtype.ext
        let w_q : Metric.closedBall (0 : Euc 2) 2 := ⟨(modelH2ToDiskCap one_pos qH).1.1, by
          have h1 := mem_closedBall_zero_iff.mp (modelH2ToDiskCap one_pos qH).1.2
          rw [mem_closedBall_zero_iff]; linarith⟩
        let θ_q : unitSphere 3 := ⟨(modelH2ToDiskCap one_pos qH).2.1,
          (modelH2ToDiskCap_mem_ModelBelt2 one_pos qH).mpr hqH_belt⟩
        have hraw_eq : rawTubePt D p w_q θ_q = O.Φ_N N τs y.1 := by
          have hsym := stdHandle23HomeoModelH2Cap_symm_belt hε qB
          have hleft : ((stdHandle23HomeoModelH2Cap hε).symm qH).1 = (u_s, v_s) :=
            congrArg Subtype.val ((stdHandle23HomeoModelH2Cap hε).symm_apply_apply _)
          have heq_p : (Real.sqrt (2 * D.ε p) • w_q.1, Real.sqrt (D.ε p) • θ_q.1) = (u_s, v_s) :=
            hsym.symm.trans hleft
          rw [← hzs_eq]; unfold rawTubePt; rw [heq_p, (prodEucIso 2 3).apply_symm_apply z_s]
        have hF_s : F (rawTubePt D p w_q θ_q) = b + τs := by
          rw [hraw_eq]
          have h1 := (htr_all τs (by rw [Set.uIcc_of_ge (by linarith)]; exact ⟨hτ.1.trans hτs_Icc.1, hτs_Icc.2.trans hτex_mem.1.2⟩)).2.1
          rw [y.2] at h1; exact h1
        have hzr_s : r_sm (rawTubePt D p w_q θ_q) < slabCut (2 * (N + 1) + 2) := by
          rw [hraw_eq]
          have h1 := (htr_all τs (by rw [Set.uIcc_of_ge (by linarith)]; exact ⟨hτ.1.trans hτs_Icc.1, hτs_Icc.2.trans hτex_mem.1.2⟩)).1
          exact lt_trans h1 (hslab_mono (by omega))
        have hyr_big : r_sm y.1 < slabCut (2 * (N + 1) + 2) := lt_trans hyr (hslab_mono (by omega))
        have hagree := O.agree_N N (N + 1) y.1 (a - b) hyr hyr_big (by rw [y.2]; linarith) (by rw [y.2])
          (by rw [y.2]; linarith) (by rw [y.2]; linarith) hav_all
        have hraw_eq1 : rawTubePt D p w_q θ_q = O.Φ_N (N + 1) τs y.1 :=
          hraw_eq.trans (hagree τs (by rw [Set.uIcc_of_ge (by linarith)]; exact ⟨hτ.1.trans hτs_Icc.1, hτs_Icc.2.trans hτex_mem.1.2⟩))
        have hav_fwd : ∀ s ∈ Set.uIcc 0 (b - F (rawTubePt D p w_q θ_q)),
            O.Φ_N (N + 1) s (rawTubePt D p w_q θ_q) ∉ obsSet D := fun s hs => by
          have hbf : b - F (rawTubePt D p w_q θ_q) = -τs := by linarith
          rw [hbf, Set.uIcc_of_le (by linarith [hτs_Icc.2, hτex_mem.1.2])] at hs
          rw [hraw_eq1, O.ΦN_add]
          have hmem_u : s + τs ∈ Set.uIcc 0 (a - b) := by
            rw [Set.uIcc_of_ge (by linarith)]; exact ⟨by linarith [hτ.1, hτs_Icc.1, hs.1], by linarith [hs.2]⟩
          rw [← hagree (s + τs) hmem_u]; exact hav_all (s + τs) hmem_u
        change y.1 = O.Φ_ext (b - F (rawTubePt D p w_q θ_q)) (rawTubePt D p w_q θ_q)
        rw [O.Φ_ext_eq_N (N + 1) (rawTubePt D p w_q θ_q) (b - F (rawTubePt D p w_q θ_q)) hzr_s
          (by linarith [hτ.1, hτs_Icc.1]) (by linarith [hτs_Icc.2, hτex_mem.1.2]) (by linarith) (by linarith)
          hav_fwd _ Set.right_mem_uIcc,
          hF_s, hraw_eq1, O.ΦN_add, show b - (b + τs) + τs = 0 by ring, O.ΦN_zero]
      have hqH_A : qH.1 ∈ ModelA2 := by
        by_contra hnotA
        exact hy_out (Set.mem_iUnion.mpr ⟨p, qB, hnotA, hy_eq_belt.symm⟩)
      have hu_s_eq : ‖u_s‖ ^ 2 = 2 * D.ε p := by
        have hm := (stdHandle23HomeoModelH2Cap_attach hε ⟨(u_s, v_s), hst_s⟩).mp hqH_A
        unfold morseModel at hm; linarith
      have hprod0_eq : ‖u₀‖ ^ 2 * ‖v₀‖ ^ 2 = 2 * D.ε p ^ 2 := by rw [← hprod_s, hu_s_eq]; ring
      have hcorner0 := hhyp.2.mp hprod0_eq
      have hFτ : F (O.Φ_N N τ y.1) = b + τ := by
        have h1 := (htr_all τ (by rw [Set.uIcc_of_ge (by linarith)]; exact hτ)).2.1
        rw [y.2] at h1; exact h1
      have hFτ_eq : F (O.Φ_N N τ y.1) = v - D.ε p := by
        rw [← hz0_eq, D.φ_quad p z₀ hz0_tgt, morseQuad_prodEucIso_23, hcorner0.1]; ring
      exact ⟨qB, hqH_A, hy_eq_belt, by linarith⟩
    · rintro ⟨q, hA, rfl, rfl⟩
      let qA : ModelA2 := ⟨q.1, hA⟩
      let w_q : Metric.closedBall (0 : Euc 2) 2 := ⟨(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.1, by
        have h1 := mem_closedBall_zero_iff.mp (modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.2
        rw [mem_closedBall_zero_iff]; linarith⟩
      let θ_q : unitSphere 3 := ⟨(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1,
        (modelH2ToDiskCap_mem_ModelBelt2 one_pos ⟨q.1, q.2.1⟩).mpr q.2⟩
      let z₀ := rawTubePt D p w_q θ_q
      have hz0_eq_att : z₀ = rawAttachPt D p qA := (hraw_corner_eq p qA q.2).symm
      have hFz0 : F z₀ = v - D.ε p := by rw [hz0_eq_att]; exact F_rawAttachPt D p qA
      have hz0_H : z₀ ∈ rawHandle2 D p := by
        rw [hz0_eq_att]; exact ⟨_, ⟨_, ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩).2, rfl⟩, rfl⟩
      let M : ℕ := max N (D.slabOf p) + 1
      have hzr_z0 : r_sm z₀ < slabCut (2 * M + 2) := by
        rcases rawHandle2_sub_halfBall D p hz0_H with ⟨w, hw, hwEq⟩
        exact lt_trans (hBp_lt_N p z₀ ⟨w, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hw), hwEq⟩)
          (hslab_mono (by omega))
      have hu₀ : ‖Real.sqrt (2 * D.ε p) • w_q.1‖ ^ 2 ≤ 16 * D.ε p := rawTubePt_u_sq_le_16 D p w_q θ_q
      have hup := up_from_tube_coords_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p hu₀
        (rawTubePt_coord_norm_sq D p w_q θ_q).2.1 hzr_z0
      have hav_up : ∀ s ∈ Set.uIcc 0 (b - (v - D.ε p)), O.Φ_N M s z₀ ∉ obsSet D := fun s hs => by
        rw [Set.uIcc_of_le (by linarith [D.ε_pos p])] at hs
        exact fun h => hup.2.2.2.2.1 s (by change s ∈ Set.Icc 0 (b - F z₀); rwa [hFz0]) (obsSet_subset_clObsSet D h)
      have hy_eq_M : (belt2Map p q).1 = O.Φ_N M (b - (v - D.ε p)) z₀ := by
        change O.Φ_ext (b - F z₀) z₀ = _
        rw [hFz0]
        exact O.Φ_ext_eq_N M z₀ (b - (v - D.ε p)) hzr_z0
          (by rw [hFz0]; have := D.ε_le_gap p; have := min_le_left (v - a) (b - v); linarith)
          (by rw [hFz0]; linarith [D.ε_pos p]) (by rw [hFz0]; linarith) (by rw [hFz0]; linarith)
          hav_up (b - (v - D.ε p)) Set.right_mem_uIcc
      have hagree := O.agree_N N M (belt2Map p q).1 (a - b) hyr (lt_trans hyr (hslab_mono (by omega)))
        (by rw [(belt2Map p q).2]; linarith) (by rw [(belt2Map p q).2])
        (by rw [(belt2Map p q).2]; linarith) (by rw [(belt2Map p q).2]; linarith) hav_all
      rw [hagree ((v - D.ε p) - b) (by rw [Set.uIcc_of_ge (by linarith)]; exact hτ), hy_eq_M, O.ΦN_add,
        show (v - D.ε p) - b + (b - (v - D.ε p)) = 0 by ring, O.ΦN_zero]
      exact hz0_H

set_option maxHeartbeats 800000 in
private lemma traj_avoid_up
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) :
    let attach2Map := traj_attach2Map hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O
    ∀ (x : {x : X // F x = a}),
      x ∉ (⋃ p, attach2Map p '' {q : ModelA2 | q.1 ∉ ModelBelt2}) →
      ∀ (N : ℕ), r_sm x.1 < slabCut (2 * N + 2) →
        (∀ τ ∈ Set.Icc 0 (b - a), O.Φ_N N τ x.1 ∉ clObsSet D) ∧
        (∀ τ ∈ Set.Icc 0 (b - a), ∀ p, O.Φ_N N τ x.1 ∈ rawHandle2 D p ↔
          ∃ (q : ModelA2) (_hB : q.1 ∈ ModelBelt2), x = attach2Map p q ∧ τ = (v - D.ε p) - a) := by
    intro attach2Map x hx_out N hxr
    have hr_cont : Continuous r_sm := hr_sm.continuous
    have hΦN_cont : ∀ M, Continuous (Function.uncurry (O.Φ_N M)) := fun M => (O.ΦN_sm M).continuous
    have hBp_lt_N := traj_hBp_lt_N hslab_mono hδ_pos D
    have hγ_cont : Continuous (fun τ => O.Φ_N N τ x.1) :=
      (hΦN_cont N).comp (continuous_id.prodMk continuous_const)
    have hno_clObs : ∀ τ ∈ Set.Icc 0 (b - a), O.Φ_N N τ x.1 ∉ clObsSet D := by
      by_contra hnot; push Not at hnot
      let Hit : Set ℝ := {τ ∈ Set.Icc 0 (b - a) | O.Φ_N N τ x.1 ∈ clObsSet D}
      have hHit_ne : Hit.Nonempty := by rcases hnot with ⟨τ, hτ, hm⟩; exact ⟨τ, hτ, hm⟩
      have hHit_cl : IsClosed Hit :=
        isClosed_Icc.inter ((isClosed_clObsSet hr_cont hslab_mono hslab_unbdd hδ_pos D).preimage hγ_cont)
      let τ₁ : ℝ := sInf Hit
      have hτ₁_mem : τ₁ ∈ Hit := hHit_cl.csInf_mem hHit_ne ⟨0, fun _ h => h.1.1⟩
      have hτ₁_pos : 0 < τ₁ := lt_of_le_of_ne hτ₁_mem.1.1 fun h0 => by
        have h0' := hτ₁_mem.2; rw [← h0, O.ΦN_zero N] at h0'
        rcases Set.mem_iUnion.mp h0' with ⟨p, z, hz, hzEq⟩
        have hFa : F x.1 = a := x.2
        rw [← hzEq, D.φ_quad p z (D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall
          (by linarith [sqrt_eps_div_four_lt_half_R D p, D.R_pos p]) hz)), morseQuad_eq_pos_sub_neg] at hFa
        have hysq : ‖z‖ ^ 2 ≤ D.ε p / 4 := by
          have hny : ‖z‖ ≤ Real.sqrt (D.ε p / 4) := mem_closedBall_zero_iff.mp hz
          have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ D.ε p / 4 by linarith [D.ε_pos p])
          nlinarith [norm_nonneg z, Real.sqrt_nonneg (D.ε p / 4)]
        have hsum : negNormSq 2 5 z + posNormSq 2 5 z = ‖z‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
          simp [negNormSq, posNormSq, Finset.sum_filter, Fin.sum_univ_five, Real.norm_eq_abs]; ring
        have hpos_nn : 0 ≤ posNormSq 2 5 z := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have : D.ε p ≤ (v - a) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_left (v - a) (b - v)])
        linarith
      have hav₁ : ∀ s ∈ Set.uIcc 0 τ₁, O.Φ_N N s x.1 ∉ obsSet D := fun s hs => by
        rw [Set.uIcc_of_le hτ₁_pos.le] at hs
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · intro hobs
          have hev := hγ_cont.continuousAt.eventually ((isOpen_obsSet D).mem_nhds hobs)
          obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hev
          let s' : ℝ := max 0 (τ₁ - δ / 2)
          have hs'_lt : s' < τ₁ := max_lt hτ₁_pos (by linarith)
          have hs'_dist : dist s' τ₁ < δ := by
            rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [le_max_right (0 : ℝ) (τ₁ - δ / 2)]
          exact not_lt.mpr (csInf_le (s := Hit) ⟨0, fun _ h => h.1.1⟩
            ⟨⟨le_max_left _ _, hs'_lt.le.trans hτ₁_mem.1.2⟩, obsSet_subset_clObsSet D (hδ_sub hs'_dist)⟩) hs'_lt
        · intro hobs
          exact not_lt.mpr (csInf_le (s := Hit) ⟨0, fun _ h => h.1.1⟩
            ⟨⟨hs.1, hlt.le.trans hτ₁_mem.1.2⟩, obsSet_subset_clObsSet D hobs⟩) hlt
      have htr₁ := O.trap_N N x.1 τ₁ hxr (by rw [x.2]) (by rw [x.2]; linarith)
        (by rw [x.2]; linarith [hτ₁_mem.1.1]) (by rw [x.2]; linarith [hτ₁_mem.1.2]) hav₁
      rcases Set.mem_iUnion.mp hτ₁_mem.2 with ⟨p, z₁, hz₁_cb, hz₁_eq⟩
      have hε := D.ε_pos p; have hεR := D.ε_le_R p; have hRp := D.R_pos p
      have hz₁_cb_half : z₁ ∈ Metric.closedBall (0 : Euc5) (D.R p / 2) :=
        Metric.closedBall_subset_closedBall (sqrt_eps_div_four_lt_half_R D p).le hz₁_cb
      have hz₁_tgt : z₁ ∈ (D.φ p).target := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hz₁_cb_half)
      -- Follow BACKWARD from `τ₁` to first exit `τ_ex ∈ [0, τ₁)` from `ball 0 (D.R p / 2)`:
      let Ex : Set ℝ := {s ∈ Set.Icc 0 τ₁ | O.Φ_N N s x.1 ∉ (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2)}
      have h0_not_in : O.Φ_N N 0 x.1 ∉ (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2) := by
        rw [O.ΦN_zero N]; rintro ⟨w, hw, hwEq⟩
        have hF_gt := (D.BR_sub_int_strip p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hw))).1
        rw [hwEq, x.2] at hF_gt; exact lt_irrefl a hF_gt
      have hball_open : IsOpen ((D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2)) := by
        have hsub : Metric.ball (0 : Euc5) (D.R p / 2) ⊆ (D.φ p).target := fun w hw =>
          D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hw))
        have hEq : (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2) =
            (D.φ p).source ∩ (D.φ p) ⁻¹' Metric.ball (0 : Euc5) (D.R p / 2) := by
          ext w; constructor
          · rintro ⟨u, hu, rfl⟩; exact ⟨(D.φ p).map_target (hsub hu), by rw [Set.mem_preimage, (D.φ p).right_inv (hsub hu)]; exact hu⟩
          · rintro ⟨hw, hφw⟩; exact ⟨D.φ p w, hφw, (D.φ p).left_inv hw⟩
        rw [hEq]; exact (D.φ p).continuousOn.isOpen_inter_preimage (D.φ p).open_source Metric.isOpen_ball
      have hEx_cl : IsClosed Ex := isClosed_Icc.inter (hball_open.isClosed_compl.preimage hγ_cont)
      let τ_ex : ℝ := sSup Ex
      have hτex_mem : τ_ex ∈ Ex := hEx_cl.csSup_mem ⟨0, ⟨le_rfl, hτ₁_pos.le⟩, h0_not_in⟩ ⟨τ₁, fun _ h => h.1.2⟩
      have hτex_lt : τ_ex < τ₁ := lt_of_le_of_ne hτex_mem.1.2 fun h => by
        have h' := hτex_mem.2; rw [h, ← hz₁_eq] at h'
        exact h' ⟨z₁, Metric.closedBall_subset_ball (sqrt_eps_div_four_lt_half_R D p) hz₁_cb, rfl⟩
      have hin_ball : ∀ s ∈ Set.Icc τ_ex τ₁, O.Φ_N N s x.1 ∈ (D.φ p).symm ''
          (Metric.closedBall (0 : Euc5) (D.R p / 2) \ {0}) := by
        intro s hs
        have hnot0 : O.Φ_N N s x.1 ∉ obsSet D :=
          hav₁ s (by rw [Set.uIcc_of_le hτ₁_pos.le]; exact ⟨hτex_mem.1.1.trans hs.1, hs.2⟩)
        have hmem_cb : O.Φ_N N s x.1 ∈ (D.φ p).symm '' Metric.closedBall (0 : Euc5) (D.R p / 2) := by
          rcases eq_or_lt_of_le hs.1 with rfl | hlt
          · have hsub : Set.Ioc τ_ex τ₁ ⊆ (fun τ => O.Φ_N N τ x.1) ⁻¹' ((D.φ p).symm '' Metric.closedBall (0 : Euc5) (D.R p / 2)) :=
              fun τ hτ => by
                have hin' : O.Φ_N N τ x.1 ∈ (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2) := by
                  by_contra hno
                  exact not_lt.mpr (le_csSup (s := Ex) ⟨τ₁, fun _ h => h.1.2⟩ ⟨⟨hτex_mem.1.1.trans hτ.1.le, hτ.2⟩, hno⟩) hτ.1
                rcases hin' with ⟨w, hw, hwEq⟩; exact ⟨w, Metric.ball_subset_closedBall hw, hwEq⟩
            have hKcl : IsClosed ((D.φ p).symm '' Metric.closedBall (0 : Euc5) (D.R p / 2)) :=
              ((isCompact_closedBall (0 : Euc5) _).image_of_continuousOn
                ((D.φ p).continuousOn_symm.mono fun w hw => D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hw))).isClosed
            exact closure_minimal hsub (hKcl.preimage hγ_cont) (by rw [closure_Ioc hτex_lt.ne]; exact ⟨le_rfl, hτex_lt.le⟩)
          · have hin' : O.Φ_N N s x.1 ∈ (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2) := by
              by_contra hno
              exact not_lt.mpr (le_csSup (s := Ex) ⟨τ₁, fun _ h => h.1.2⟩ ⟨⟨hτex_mem.1.1.trans hlt.le, hs.2⟩, hno⟩) hlt
            rcases hin' with ⟨w, hw, hwEq⟩; exact ⟨w, Metric.ball_subset_closedBall hw, hwEq⟩
        rcases hmem_cb with ⟨w, hw, hwEq⟩
        refine ⟨w, ⟨hw, fun h0 => hnot0 ?_⟩, hwEq⟩
        rw [← hwEq, h0]; exact Set.mem_iUnion.mpr ⟨p, 0, Metric.mem_ball_self (Real.sqrt_pos.mpr (by positivity)), rfl⟩
      have hexact := O.morse23_exact_on_segment hF_sm hτex_lt.le
        (fun s hs => (htr₁ s (by rw [Set.uIcc_of_le hτ₁_pos.le]; exact ⟨hτex_mem.1.1.trans hs.1, hs.2⟩)).2.2) hin_ball
      dsimp only at hexact
      have hφ1 : D.φ p (O.Φ_N N τ₁ x.1) = z₁ := by rw [← hz₁_eq, (D.φ p).right_inv hz₁_tgt]
      let u₁ := ((prodEucIso 2 3).symm z₁).1
      let v₁ := ((prodEucIso 2 3).symm z₁).2
      have hnsq1 : ‖u₁‖ ^ 2 + ‖v₁‖ ^ 2 ≤ D.ε p / 4 := by
        have h1 : ‖z₁‖ ^ 2 = ‖u₁‖ ^ 2 + ‖v₁‖ ^ 2 := by
          have := (prodEucIso 2 3).apply_symm_apply z₁; rw [← this, prodEucIso_norm_sq]
        have hny : ‖z₁‖ ≤ Real.sqrt (D.ε p / 4) := mem_closedBall_zero_iff.mp hz₁_cb
        have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ D.ε p / 4 by positivity)
        nlinarith [norm_nonneg z₁, Real.sqrt_nonneg (D.ε p / 4)]
      rcases hin_ball τ_ex ⟨le_rfl, hτex_lt.le⟩ with ⟨z_ex, ⟨hzex_cb, _⟩, hzex_eq⟩
      have hzex_tgt : z_ex ∈ (D.φ p).target := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hzex_cb)
      have hφex : D.φ p (O.Φ_N N τ_ex x.1) = z_ex := by rw [← hzex_eq, (D.φ p).right_inv hzex_tgt]
      have hzex_norm : ‖z_ex‖ = D.R p / 2 := by
        refine le_antisymm (mem_closedBall_zero_iff.mp hzex_cb) ?_
        by_contra hlt; push Not at hlt
        exact hτex_mem.2 ⟨z_ex, Metric.mem_ball.mpr (by rwa [dist_zero_right]), hzex_eq⟩
      have hmono_ex := hexact.2.1 τ_ex ⟨le_rfl, hτex_lt.le⟩ τ₁ ⟨hτex_lt.le, le_rfl⟩ hτex_lt.le
      rw [hφ1, hφex] at hmono_ex
      have hF_ex_lt : F (O.Φ_N N τ_ex x.1) < v - D.ε p := by
        have h1 : ‖z_ex‖ ^ 2 = ‖((prodEucIso 2 3).symm z_ex).1‖ ^ 2 + ‖((prodEucIso 2 3).symm z_ex).2‖ ^ 2 := by
          have hiso : prodEucIso 2 3 (((prodEucIso 2 3).symm z_ex).1, ((prodEucIso 2 3).symm z_ex).2) = z_ex :=
            (prodEucIso 2 3).apply_symm_apply z_ex
          conv_lhs => rw [← hiso]
          rw [prodEucIso_norm_sq]
        have hq := D.φ_quad p z_ex hzex_tgt
        rw [hzex_eq] at hq
        have hiso := (prodEucIso 2 3).apply_symm_apply z_ex
        rw [← hiso, morseQuad_prodEucIso_23] at hq
        unfold morseModel at hq
        rw [hzex_norm] at h1
        nlinarith [sq_nonneg ‖u₁‖]
      have hF1_gt : v - D.ε p < F (O.Φ_N N τ₁ x.1) := by
        have hq := D.φ_quad p z₁ hz₁_tgt; rw [hz₁_eq] at hq
        have hiso := (prodEucIso 2 3).apply_symm_apply z₁
        rw [← hiso, morseQuad_prodEucIso_23] at hq; unfold morseModel at hq
        linarith [sq_nonneg ‖v₁‖]
      have hF_ex_val := (htr₁ τ_ex (by rw [Set.uIcc_of_le hτ₁_pos.le]; exact ⟨hτex_mem.1.1, hτex_lt.le⟩)).2.1
      have hF1_val := (htr₁ τ₁ (by rw [Set.uIcc_of_le hτ₁_pos.le]; exact ⟨hτ₁_pos.le, le_rfl⟩)).2.1
      let τs : ℝ := (v - D.ε p) - a
      have hτs_Icc : τs ∈ Set.Icc τ_ex τ₁ := ⟨by rw [x.2] at hF_ex_val; dsimp only [τs]; linarith,
        by rw [x.2] at hF1_val; dsimp only [τs]; linarith⟩
      rcases hin_ball τs hτs_Icc with ⟨z_s, ⟨hzs_cb, _⟩, hzs_eq⟩
      have hzs_tgt : z_s ∈ (D.φ p).target := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hzs_cb)
      have hφs : D.φ p (O.Φ_N N τs x.1) = z_s := by rw [← hzs_eq, (D.φ p).right_inv hzs_tgt]
      let u_s := ((prodEucIso 2 3).symm z_s).1
      let v_s := ((prodEucIso 2 3).symm z_s).2
      have hmod_s : morseModel 2 3 (u_s, v_s) = -D.ε p := by
        have hFs := (htr₁ τs (by rw [Set.uIcc_of_le hτ₁_pos.le]; exact ⟨hτex_mem.1.1.trans hτs_Icc.1, hτs_Icc.2⟩)).2.1
        rw [x.2] at hFs
        have hq := D.φ_quad p z_s hzs_tgt; rw [hzs_eq, hFs] at hq
        have hiso := (prodEucIso 2 3).apply_symm_apply z_s
        rw [← hiso, morseQuad_prodEucIso_23] at hq
        dsimp only [τs] at hq; linarith
      have hv_s_lt : ‖v_s‖ ^ 2 < D.ε p := by
        have hms := hexact.2.1 τs hτs_Icc τ₁ ⟨hτex_lt.le, le_rfl⟩ hτs_Icc.2
        rw [hφ1, hφs] at hms; linarith [sq_nonneg ‖u₁‖]
      have hst_s : (u_s, v_s) ∈ StdHandle23 (D.ε p) := ⟨hmod_s.ge, hv_s_lt.le⟩
      let qH : ModelH2 := stdHandle23HomeoModelH2Cap hε ⟨(u_s, v_s), hst_s⟩
      have hqH_att : qH.1 ∈ ModelA2 := (stdHandle23HomeoModelH2Cap_attach hε _).mpr hmod_s
      have hqH_notB : qH.1 ∉ ModelBelt2 := by rw [stdHandle23HomeoModelH2Cap_belt hε]; linarith
      let qA : ModelA2 := ⟨qH.1, hqH_att⟩
      have hx_eq_att : x = attach2Map p qA := by
        apply Subtype.ext
        have hraw_eq : rawAttachPt D p qA = O.Φ_N N τs x.1 := by
          have hleft : ((stdHandle23HomeoModelH2Cap hε).symm qH).1 = (u_s, v_s) :=
            congrArg Subtype.val ((stdHandle23HomeoModelH2Cap hε).symm_apply_apply _)
          rw [← hzs_eq]; unfold rawAttachPt; rw [hleft, (prodEucIso 2 3).apply_symm_apply z_s]
        have hzr_s : r_sm (rawAttachPt D p qA) < slabCut (2 * (N + 1) + 2) := by
          rw [hraw_eq]
          have h1 := (htr₁ τs (by rw [Set.uIcc_of_le hτ₁_pos.le]; exact ⟨hτex_mem.1.1.trans hτs_Icc.1, hτs_Icc.2⟩)).1
          exact lt_trans h1 (hslab_mono (by omega))
        have hxr_big : r_sm x.1 < slabCut (2 * (N + 1) + 2) := lt_trans hxr (hslab_mono (by omega))
        have hagree := O.agree_N N (N + 1) x.1 τ₁ hxr hxr_big (by rw [x.2]) (by rw [x.2]; linarith)
          (by rw [x.2]; linarith [hτ₁_mem.1.1]) (by rw [x.2]; linarith [hτ₁_mem.1.2]) hav₁
        have hraw_eq1 : rawAttachPt D p qA = O.Φ_N (N + 1) τs x.1 :=
          hraw_eq.trans (hagree τs (by rw [Set.uIcc_of_le hτ₁_pos.le]; exact ⟨hτex_mem.1.1.trans hτs_Icc.1, hτs_Icc.2⟩))
        have hav_bwd : ∀ s ∈ Set.uIcc 0 (a - (v - D.ε p)),
            O.Φ_N (N + 1) s (rawAttachPt D p qA) ∉ obsSet D := fun s hs => by
          have hτs_neg : a - (v - D.ε p) = -τs := by dsimp only [τs]; ring
          rw [hτs_neg, Set.uIcc_of_ge (by linarith [hτex_mem.1.1, hτs_Icc.1])] at hs
          rw [hraw_eq1, O.ΦN_add]
          have hmem_u : s + τs ∈ Set.uIcc 0 τ₁ := by
            rw [Set.uIcc_of_le hτ₁_pos.le]; exact ⟨by linarith [hs.1], by linarith [hs.2, hτs_Icc.2]⟩
          rw [← hagree (s + τs) hmem_u]; exact hav₁ (s + τs) hmem_u
        have hFa_s : F (rawAttachPt D p qA) = v - D.ε p := F_rawAttachPt D p qA
        change x.1 = O.Φ_ext (a - (v - D.ε p)) (rawAttachPt D p qA)
        rw [O.Φ_ext_eq_N (N + 1) (rawAttachPt D p qA) (a - (v - D.ε p)) hzr_s
          (by rw [hFa_s]; have := D.ε_le_gap p; have := min_le_left (v - a) (b - v); linarith)
          (by rw [hFa_s]; linarith) (by rw [hFa_s]; linarith) (by rw [hFa_s]; linarith)
          hav_bwd _ Set.right_mem_uIcc,
          hraw_eq1, O.ΦN_add, show a - (v - D.ε p) + τs = 0 by dsimp only [τs]; ring, O.ΦN_zero]
      exact hx_out (Set.mem_iUnion.mpr ⟨p, qA, hqH_notB, hx_eq_att.symm⟩)
    -- Step 3c: Characterization of `O.Φ_N N τ x.1 ∈ rawHandle2 D p` for `τ ∈ [0, b - a]`!
    have hav_all : ∀ s ∈ Set.uIcc 0 (b - a), O.Φ_N N s x.1 ∉ obsSet D := fun s hs => by
      rw [Set.uIcc_of_le (by linarith)] at hs
      exact fun h => hno_clObs s hs (obsSet_subset_clObsSet D h)
    have htr_all := O.trap_N N x.1 (b - a) hxr (by rw [x.2]) (by rw [x.2]; linarith)
      (by rw [x.2]; linarith) (by rw [x.2]; linarith) hav_all
    refine ⟨hno_clObs, ?_⟩
    intro τ hτ p
    constructor
    · intro hH
      have hε := D.ε_pos p; have hεR := D.ε_le_R p; have hRp := D.R_pos p
      rcases hH with ⟨_, ⟨⟨u₀, v₀⟩, hst0, rfl⟩, hz0_eq⟩
      let z₀ : Euc5 := prodEucIso 2 3 (u₀, v₀)
      have hz0_ball : z₀ ∈ Metric.ball (0 : Euc5) (D.R p / 2) := by
        rw [Metric.mem_ball, dist_zero_right]
        have := stdHandle23_norm_sq_le hε hst0; nlinarith [norm_nonneg z₀]
      have hz0_tgt : z₀ ∈ (D.φ p).target :=
        D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hz0_ball))
      let Ex : Set ℝ := {s ∈ Set.Icc 0 τ | O.Φ_N N s x.1 ∉ (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2)}
      have h0_not_in : O.Φ_N N 0 x.1 ∉ (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2) := by
        rw [O.ΦN_zero N]; rintro ⟨w, hw, hwEq⟩
        have hF_gt := (D.BR_sub_int_strip p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hw))).1
        rw [hwEq, x.2] at hF_gt; exact lt_irrefl a hF_gt
      have hball_open : IsOpen ((D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2)) := by
        have hsub : Metric.ball (0 : Euc5) (D.R p / 2) ⊆ (D.φ p).target := fun w hw =>
          D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hw))
        have hEq : (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2) =
            (D.φ p).source ∩ (D.φ p) ⁻¹' Metric.ball (0 : Euc5) (D.R p / 2) := by
          ext w; constructor
          · rintro ⟨u, hu, rfl⟩; exact ⟨(D.φ p).map_target (hsub hu), by rw [Set.mem_preimage, (D.φ p).right_inv (hsub hu)]; exact hu⟩
          · rintro ⟨hw, hφw⟩; exact ⟨D.φ p w, hφw, (D.φ p).left_inv hw⟩
        rw [hEq]; exact (D.φ p).continuousOn.isOpen_inter_preimage (D.φ p).open_source Metric.isOpen_ball
      have hEx_cl : IsClosed Ex := isClosed_Icc.inter (hball_open.isClosed_compl.preimage hγ_cont)
      let τ_ex : ℝ := sSup Ex
      have hτex_mem : τ_ex ∈ Ex := hEx_cl.csSup_mem ⟨0, ⟨le_rfl, hτ.1⟩, h0_not_in⟩ ⟨τ, fun _ h => h.1.2⟩
      have hτex_lt : τ_ex < τ := lt_of_le_of_ne hτex_mem.1.2 fun h => by
        have h' := hτex_mem.2; rw [h, ← hz0_eq] at h'; exact h' ⟨z₀, hz0_ball, rfl⟩
      have hin_ball : ∀ s ∈ Set.Icc τ_ex τ, O.Φ_N N s x.1 ∈ (D.φ p).symm ''
          (Metric.closedBall (0 : Euc5) (D.R p / 2) \ {0}) := by
        intro s hs
        have hnot0 : O.Φ_N N s x.1 ∉ obsSet D :=
          hav_all s (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hτex_mem.1.1.trans hs.1, hs.2.trans hτ.2⟩)
        have hmem_cb : O.Φ_N N s x.1 ∈ (D.φ p).symm '' Metric.closedBall (0 : Euc5) (D.R p / 2) := by
          rcases eq_or_lt_of_le hs.1 with rfl | hlt
          · have hsub : Set.Ioc τ_ex τ ⊆ (fun s' => O.Φ_N N s' x.1) ⁻¹' ((D.φ p).symm '' Metric.closedBall (0 : Euc5) (D.R p / 2)) :=
              fun s' hs' => by
                have hin' : O.Φ_N N s' x.1 ∈ (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2) := by
                  by_contra hno
                  exact not_lt.mpr (le_csSup (s := Ex) ⟨τ, fun _ h => h.1.2⟩ ⟨⟨hτex_mem.1.1.trans hs'.1.le, hs'.2⟩, hno⟩) hs'.1
                rcases hin' with ⟨w, hw, hwEq⟩; exact ⟨w, Metric.ball_subset_closedBall hw, hwEq⟩
            have hKcl : IsClosed ((D.φ p).symm '' Metric.closedBall (0 : Euc5) (D.R p / 2)) :=
              ((isCompact_closedBall (0 : Euc5) _).image_of_continuousOn
                ((D.φ p).continuousOn_symm.mono fun w hw => D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hw))).isClosed
            exact closure_minimal hsub (hKcl.preimage hγ_cont) (by rw [closure_Ioc hτex_lt.ne]; exact ⟨le_rfl, hτex_lt.le⟩)
          · have hin' : O.Φ_N N s x.1 ∈ (D.φ p).symm '' Metric.ball (0 : Euc5) (D.R p / 2) := by
              by_contra hno
              exact not_lt.mpr (le_csSup (s := Ex) ⟨τ, fun _ h => h.1.2⟩ ⟨⟨hτex_mem.1.1.trans hlt.le, hs.2⟩, hno⟩) hlt
            rcases hin' with ⟨w, hw, hwEq⟩; exact ⟨w, Metric.ball_subset_closedBall hw, hwEq⟩
        rcases hmem_cb with ⟨w, hw, hwEq⟩
        refine ⟨w, ⟨hw, fun h0 => hnot0 ?_⟩, hwEq⟩
        rw [← hwEq, h0]; exact Set.mem_iUnion.mpr ⟨p, 0, Metric.mem_ball_self (Real.sqrt_pos.mpr (by positivity)), rfl⟩
      have hexact := O.morse23_exact_on_segment hF_sm hτex_lt.le
        (fun s hs => (htr_all s (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hτex_mem.1.1.trans hs.1, hs.2.trans hτ.2⟩)).2.2) hin_ball
      dsimp only at hexact
      have hφ0 : D.φ p (O.Φ_N N τ x.1) = z₀ := by rw [← hz0_eq, (D.φ p).right_inv hz0_tgt]
      have hu0_eq : ((prodEucIso 2 3).symm (D.φ p (O.Φ_N N τ x.1))).1 = u₀ := by
        rw [hφ0]; exact congrArg Prod.fst ((prodEucIso 2 3).symm_apply_apply (u₀, v₀))
      have hv0_eq : ((prodEucIso 2 3).symm (D.φ p (O.Φ_N N τ x.1))).2 = v₀ := by
        rw [hφ0]; exact congrArg Prod.snd ((prodEucIso 2 3).symm_apply_apply (u₀, v₀))
      rcases hin_ball τ_ex ⟨le_rfl, hτex_lt.le⟩ with ⟨z_ex, ⟨hzex_cb, _⟩, hzex_eq⟩
      have hzex_tgt : z_ex ∈ (D.φ p).target := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hzex_cb)
      have hφex : D.φ p (O.Φ_N N τ_ex x.1) = z_ex := by rw [← hzex_eq, (D.φ p).right_inv hzex_tgt]
      have hzex_norm : ‖z_ex‖ = D.R p / 2 := by
        refine le_antisymm (mem_closedBall_zero_iff.mp hzex_cb) ?_
        by_contra hlt; push Not at hlt
        exact hτex_mem.2 ⟨z_ex, Metric.mem_ball.mpr (by rwa [dist_zero_right]), hzex_eq⟩
      have hmono_ex := hexact.2.1 τ_ex ⟨le_rfl, hτex_lt.le⟩ τ ⟨hτex_lt.le, le_rfl⟩ hτex_lt.le
      rw [hu0_eq, hv0_eq, hφex] at hmono_ex
      have hF_ex_lt : F (O.Φ_N N τ_ex x.1) < v - D.ε p := by
        have h1 : ‖z_ex‖ ^ 2 = ‖((prodEucIso 2 3).symm z_ex).1‖ ^ 2 + ‖((prodEucIso 2 3).symm z_ex).2‖ ^ 2 := by
          have hiso : prodEucIso 2 3 (((prodEucIso 2 3).symm z_ex).1, ((prodEucIso 2 3).symm z_ex).2) = z_ex :=
            (prodEucIso 2 3).apply_symm_apply z_ex
          conv_lhs => rw [← hiso]
          rw [prodEucIso_norm_sq]
        have hq := D.φ_quad p z_ex hzex_tgt; rw [hzex_eq] at hq
        have hiso := (prodEucIso 2 3).apply_symm_apply z_ex
        rw [← hiso, morseQuad_prodEucIso_23] at hq; unfold morseModel at hq
        rw [hzex_norm] at h1; nlinarith [hst0.2]
      have hFτ_ge : v - D.ε p ≤ F (O.Φ_N N τ x.1) := by
        have hq := D.φ_quad p z₀ hz0_tgt; rw [hz0_eq] at hq
        rw [morseQuad_prodEucIso_23] at hq; linarith [hst0.1]
      have hF_ex_val := (htr_all τ_ex (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hτex_mem.1.1, hτex_lt.le.trans hτ.2⟩)).2.1
      have hFτ_val := (htr_all τ (by rw [Set.uIcc_of_le (by linarith)]; exact hτ)).2.1
      let τs : ℝ := (v - D.ε p) - a
      have hτs_Icc : τs ∈ Set.Icc τ_ex τ := ⟨by rw [x.2] at hF_ex_val; dsimp only [τs]; linarith,
        by rw [x.2] at hFτ_val; dsimp only [τs]; linarith⟩
      rcases hin_ball τs hτs_Icc with ⟨z_s, ⟨hzs_cb, _⟩, hzs_eq⟩
      have hzs_tgt : z_s ∈ (D.φ p).target := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hzs_cb)
      have hφs : D.φ p (O.Φ_N N τs x.1) = z_s := by rw [← hzs_eq, (D.φ p).right_inv hzs_tgt]
      let u_s := ((prodEucIso 2 3).symm z_s).1
      let v_s := ((prodEucIso 2 3).symm z_s).2
      have hmod_s : morseModel 2 3 (u_s, v_s) = -D.ε p := by
        have hFs := (htr_all τs (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hτex_mem.1.1.trans hτs_Icc.1, hτs_Icc.2.trans hτ.2⟩)).2.1
        rw [x.2] at hFs
        have hq := D.φ_quad p z_s hzs_tgt; rw [hzs_eq, hFs] at hq
        have hiso := (prodEucIso 2 3).apply_symm_apply z_s
        rw [← hiso, morseQuad_prodEucIso_23] at hq
        dsimp only [τs] at hq; linarith
      have hv_s_le : ‖v_s‖ ^ 2 ≤ D.ε p := by
        have hms := hexact.2.1 τs hτs_Icc τ ⟨hτex_lt.le, le_rfl⟩ hτs_Icc.2
        rw [hv0_eq, hφs] at hms; exact hms.2.trans hst0.2
      have hst_s : (u_s, v_s) ∈ StdHandle23 (D.ε p) := ⟨hmod_s.ge, hv_s_le⟩
      let qH : ModelH2 := stdHandle23HomeoModelH2Cap hε ⟨(u_s, v_s), hst_s⟩
      have hqH_att : qH.1 ∈ ModelA2 := (stdHandle23HomeoModelH2Cap_attach hε _).mpr hmod_s
      let qA : ModelA2 := ⟨qH.1, hqH_att⟩
      have hx_eq_att : x = attach2Map p qA := by
        apply Subtype.ext
        have hraw_eq : rawAttachPt D p qA = O.Φ_N N τs x.1 := by
          have hleft : ((stdHandle23HomeoModelH2Cap hε).symm qH).1 = (u_s, v_s) :=
            congrArg Subtype.val ((stdHandle23HomeoModelH2Cap hε).symm_apply_apply _)
          rw [← hzs_eq]; unfold rawAttachPt; rw [hleft, (prodEucIso 2 3).apply_symm_apply z_s]
        have hzr_s : r_sm (rawAttachPt D p qA) < slabCut (2 * (N + 1) + 2) := by
          rw [hraw_eq]
          have h1 := (htr_all τs (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hτex_mem.1.1.trans hτs_Icc.1, hτs_Icc.2.trans hτ.2⟩)).1
          exact lt_trans h1 (hslab_mono (by omega))
        have hxr_big : r_sm x.1 < slabCut (2 * (N + 1) + 2) := lt_trans hxr (hslab_mono (by omega))
        have hagree := O.agree_N N (N + 1) x.1 (b - a) hxr hxr_big (by rw [x.2]) (by rw [x.2]; linarith)
          (by rw [x.2]; linarith) (by rw [x.2]; linarith) hav_all
        have hraw_eq1 : rawAttachPt D p qA = O.Φ_N (N + 1) τs x.1 :=
          hraw_eq.trans (hagree τs (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hτex_mem.1.1.trans hτs_Icc.1, hτs_Icc.2.trans hτ.2⟩))
        have hav_bwd : ∀ s ∈ Set.uIcc 0 (a - (v - D.ε p)),
            O.Φ_N (N + 1) s (rawAttachPt D p qA) ∉ obsSet D := fun s hs => by
          have hτs_neg : a - (v - D.ε p) = -τs := by dsimp only [τs]; ring
          rw [hτs_neg, Set.uIcc_of_ge (by linarith [hτex_mem.1.1, hτs_Icc.1])] at hs
          rw [hraw_eq1, O.ΦN_add]
          have hmem_u : s + τs ∈ Set.uIcc 0 (b - a) := by
            rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith [hs.1], by linarith [hs.2, hτs_Icc.2, hτ.2]⟩
          rw [← hagree (s + τs) hmem_u]; exact hav_all (s + τs) hmem_u
        have hFa_s : F (rawAttachPt D p qA) = v - D.ε p := F_rawAttachPt D p qA
        change x.1 = O.Φ_ext (a - (v - D.ε p)) (rawAttachPt D p qA)
        rw [O.Φ_ext_eq_N (N + 1) (rawAttachPt D p qA) (a - (v - D.ε p)) hzr_s
          (by rw [hFa_s]; have := D.ε_le_gap p; have := min_le_left (v - a) (b - v); linarith)
          (by rw [hFa_s]; linarith) (by rw [hFa_s]; linarith) (by rw [hFa_s]; linarith)
          hav_bwd _ Set.right_mem_uIcc,
          hraw_eq1, O.ΦN_add, show a - (v - D.ε p) + τs = 0 by dsimp only [τs]; ring, O.ΦN_zero]
      have hqH_B : qH.1 ∈ ModelBelt2 := by
        by_contra hnotB
        exact hx_out (Set.mem_iUnion.mpr ⟨p, qA, hnotB, hx_eq_att.symm⟩)
      have hv_s_eq : ‖v_s‖ ^ 2 = D.ε p := (stdHandle23HomeoModelH2Cap_belt hε ⟨(u_s, v_s), hst_s⟩).mp hqH_B
      have hu_s_eq : ‖u_s‖ ^ 2 = 2 * D.ε p := by unfold morseModel at hmod_s; linarith
      have hprod_eq := (hexact.1 τs hτs_Icc).trans (hexact.1 τ ⟨hτex_lt.le, le_rfl⟩).symm
      rw [hφs, hu0_eq, hv0_eq, hu_s_eq, hv_s_eq] at hprod_eq
      have hcorner0 := (stdHandle23_hyperbolic_le hε hst0).2.mp (by linarith)
      have hFτ_eq : F (O.Φ_N N τ x.1) = v - D.ε p := by
        rw [← hz0_eq, D.φ_quad p z₀ hz0_tgt, morseQuad_prodEucIso_23, hcorner0.1]; ring
      exact ⟨qA, hqH_B, hx_eq_att, by rw [x.2] at hFτ_val; linarith⟩
    · rintro ⟨q, hB, rfl, rfl⟩
      let pt := (stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩
      let z₀ := rawAttachPt D p q
      have hFz0 : F z₀ = v - D.ε p := F_rawAttachPt D p q
      have hz0_H : z₀ ∈ rawHandle2 D p := ⟨_, ⟨pt.1, pt.2, rfl⟩, rfl⟩
      let M : ℕ := max N (D.slabOf p) + 1
      have hzr_z0 : r_sm z₀ < slabCut (2 * M + 2) := by
        rcases rawHandle2_sub_halfBall D p hz0_H with ⟨w, hw, hwEq⟩
        exact lt_trans (hBp_lt_N p z₀ ⟨w, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hw), hwEq⟩)
          (hslab_mono (by omega))
      have hdn := down_from_rawAttachPt_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p q hzr_z0
      have hav_dn : ∀ s ∈ Set.uIcc 0 (a - (v - D.ε p)), O.Φ_N M s z₀ ∉ obsSet D := fun s hs => by
        rw [Set.uIcc_of_ge (by have := D.ε_le_gap p; have := min_le_left (v - a) (b - v); linarith)] at hs
        exact fun h => hdn.2.1 s hs (obsSet_subset_clObsSet D h)
      have hx_eq_M : (attach2Map p q).1 = O.Φ_N M (a - (v - D.ε p)) z₀ :=
        O.Φ_ext_eq_N M z₀ (a - (v - D.ε p)) hzr_z0
          (by rw [hFz0]; have := D.ε_le_gap p; have := min_le_left (v - a) (b - v); linarith)
          (by rw [hFz0]; linarith [D.ε_pos p]) (by rw [hFz0]; linarith) (by rw [hFz0]; linarith)
          hav_dn (a - (v - D.ε p)) Set.right_mem_uIcc
      have hagree := O.agree_N N M (attach2Map p q).1 (b - a) hxr (lt_trans hxr (hslab_mono (by omega)))
        (by rw [(attach2Map p q).2]) (by rw [(attach2Map p q).2]; linarith)
        (by rw [(attach2Map p q).2]; linarith) (by rw [(attach2Map p q).2]; linarith) hav_all
      rw [hagree ((v - D.ε p) - a) (by rw [Set.uIcc_of_le (by linarith)]; exact hτ), hx_eq_M, O.ΦN_add,
        show (v - D.ε p) - a + (a - (v - D.ε p)) = 0 by ring, O.ΦN_zero]
      exact hz0_H

set_option maxHeartbeats 800000 in
/-- **Unconditional Construction of `Morse2TrajectoriesData5D`**! -/
theorem exists_morse2_trajectories_data_5d
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    (hreg_b : ∀ x : X, F x = b → ¬ IsCriticalPt 5 F x)
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (O : ObstacleAvoidingFlow5D D) :
    Nonempty (Morse2TrajectoriesData5D hF_sm hreg_b D O) := by
  classical
  have hr_cont : Continuous r_sm := hr_sm.continuous
  have hΦN_cont : ∀ N, Continuous (Function.uncurry (O.Φ_N N)) := fun N => (O.ΦN_sm N).continuous
  let M_a := {x : X // F x = a}
  let M_b := {x : X // F x = b}
  have hBp_lt_N := traj_hBp_lt_N hslab_mono hδ_pos D
  let loTube := traj_loTube hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O
  obtain ⟨hloTube_cont, hloTube_inj, hloTube_disj, hloTube_lf⟩ :=
    traj_loTube_props hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O
  let beltAnnBuilder := traj_buildBeltAnn hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb hreg_b O
  let attach2Map := traj_attach2Map hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O
  obtain ⟨hattach_cont, hattach_inj, hattach_disj, hattach_lf⟩ :=
    traj_attach2Map_props hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O
  let belt2Map := traj_belt2Map hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O
  have hraw_corner_eq := traj_raw_corner_eq D
  have havoid_down := traj_avoid_down hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O
  have havoid_up := traj_avoid_up hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos hav hvb O
  let DomA : Set M_a := (⋃ p, attach2Map p '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ
  let DomB : Set M_b := (⋃ p, belt2Map p '' {q : ModelBelt2 | q.1 ∉ ModelA2})ᶜ
  have hloFlow_to_mem : ∀ x : DomA, F (O.Φ_ext (b - a) x.1.1) = b ∧
      (⟨O.Φ_ext (b - a) x.1.1, by
        obtain ⟨N, hN⟩ := hslab_unbdd x.1.1
        have hup := (havoid_up x.1 x.2 N hN).1
        have hav : ∀ τ ∈ Set.uIcc 0 (b - a), O.Φ_N N τ x.1.1 ∉ obsSet D := fun τ hτ => by
          rw [Set.uIcc_of_le (by linarith)] at hτ; exact fun h => hup τ hτ (obsSet_subset_clObsSet D h)
        rw [O.Φ_ext_eq_N N x.1.1 (b - a) hN (by rw [x.1.2]) (by rw [x.1.2]; linarith)
          (by rw [x.1.2]; linarith) (by rw [x.1.2]; linarith) hav (b - a) Set.right_mem_uIcc]
        have htr := O.trap_N N x.1.1 (b - a) hN (by rw [x.1.2]) (by rw [x.1.2]; linarith)
          (by rw [x.1.2]; linarith) (by rw [x.1.2]; linarith) hav (b - a) Set.right_mem_uIcc
        rw [htr.2.1, x.1.2]; ring⟩ : M_b) ∈ DomB := by
    intro x
    obtain ⟨N, hN⟩ := hslab_unbdd x.1.1
    have hup := havoid_up x.1 x.2 N hN
    have hav_lo : ∀ τ ∈ Set.uIcc 0 (b - a), O.Φ_N N τ x.1.1 ∉ obsSet D := fun τ hτ => by
      rw [Set.uIcc_of_le (by linarith)] at hτ; exact fun h => hup.1 τ hτ (obsSet_subset_clObsSet D h)
    have hEqN := O.Φ_ext_eq_N N x.1.1 (b - a) hN (by rw [x.1.2]) (by rw [x.1.2]; linarith)
      (by rw [x.1.2]; linarith) (by rw [x.1.2]; linarith) hav_lo (b - a) Set.right_mem_uIcc
    have htr := O.trap_N N x.1.1 (b - a) hN (by rw [x.1.2]) (by rw [x.1.2]; linarith)
      (by rw [x.1.2]; linarith) (by rw [x.1.2]; linarith) hav_lo (b - a) Set.right_mem_uIcc
    have hFb : F (O.Φ_ext (b - a) x.1.1) = b := by rw [hEqN, htr.2.1, x.1.2]; ring
    refine ⟨hFb, ?_⟩
    intro hmemB
    rcases Set.mem_iUnion.mp hmemB with ⟨p, q, hnotA, hqEq⟩
    -- At time `τ := F z_q - a ∈ [0, b - a]`, `O.Φ_N M τ x.1.1 = z_q ∈ rawHandle2 D p`, forcing `q ∈ ModelA2`!
    let w_q : Metric.closedBall (0 : Euc 2) 2 := ⟨(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.1, by
      have h1 := mem_closedBall_zero_iff.mp (modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.2
      rw [mem_closedBall_zero_iff]; linarith⟩
    let θ_q : unitSphere 3 := ⟨(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1,
      (modelH2ToDiskCap_mem_ModelBelt2 one_pos ⟨q.1, q.2.1⟩).mpr q.2⟩
    let z_q := rawTubePt D p w_q θ_q
    have hz_q_H : z_q ∈ rawHandle2 D p := by
      have hsym := stdHandle23HomeoModelH2Cap_symm_belt (D.ε_pos p) q
      exact ⟨_, ⟨_, ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩).2, rfl⟩, by
        unfold z_q rawTubePt; rw [← hsym]⟩
    let M : ℕ := max N (D.slabOf p) + 1
    have hzr_q : r_sm z_q < slabCut (2 * M + 2) := by
      rcases rawHandle2_sub_halfBall D p hz_q_H with ⟨u, hu, huEq⟩
      exact lt_trans (hBp_lt_N p z_q ⟨u, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hu), huEq⟩)
        (hslab_mono (by omega))
    have hu₀ : ‖Real.sqrt (2 * D.ε p) • w_q.1‖ ^ 2 ≤ 16 * D.ε p := rawTubePt_u_sq_le_16 D p w_q θ_q
    have hup_q := up_from_tube_coords_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p hu₀
      (rawTubePt_coord_norm_sq D p w_q θ_q).2.1 hzr_q
    have hFq_bds := rawHandle2_F_bounds D p hz_q_H
    have hFq_ge : a ≤ F z_q := by
      have := D.ε_le_gap p; have := min_le_left (v - a) (b - v); linarith
    have hFq_le : F z_q ≤ b := by
      have := D.ε_le_gap p; have := min_le_right (v - a) (b - v); linarith
    have hav_q : ∀ s ∈ Set.uIcc 0 (b - F z_q), O.Φ_N M s z_q ∉ obsSet D := fun s hs => by
      rw [Set.uIcc_of_le (by linarith)] at hs; exact fun h => hup_q.2.2.2.2.1 s hs (obsSet_subset_clObsSet D h)
    have hEq_M : O.Φ_N M (b - F z_q) z_q = O.Φ_N M (b - a) x.1.1 := by
      have h1 : (belt2Map p q).1 = O.Φ_ext (b - a) x.1.1 := congrArg Subtype.val hqEq
      change O.Φ_ext (b - F z_q) z_q = O.Φ_ext (b - a) x.1.1 at h1
      rw [O.Φ_ext_eq_N M z_q (b - F z_q) hzr_q hFq_ge hFq_le (by linarith) (by linarith) hav_q _ Set.right_mem_uIcc,
        hEqN, O.agree_N N M x.1.1 (b - a) hN (lt_trans hN (hslab_mono (by omega)))
          (by rw [x.1.2]) (by rw [x.1.2]; linarith) (by rw [x.1.2]; linarith) (by rw [x.1.2]; linarith) hav_lo
          (b - a) Set.right_mem_uIcc] at h1
      exact h1
    have hhit_q : O.Φ_N M (F z_q - a) x.1.1 = z_q := by
      have h := congrArg (O.Φ_N M (-(b - F z_q))) hEq_M
      simp only [O.ΦN_add, neg_add_cancel, O.ΦN_zero] at h
      have hs : -(b - F z_q) + (b - a) = F z_q - a := by ring
      rw [hs] at h; exact h.symm
    have hup_M := (havoid_up x.1 x.2 M (lt_trans hN (hslab_mono (by omega)))).2 (F z_q - a)
      ⟨by linarith, by linarith⟩ p
    obtain ⟨_, _, _, hτ_eq⟩ := hup_M.mp (hhit_q.symm ▸ hz_q_H)
    have hFq_eq : F z_q = v - D.ε p := by linarith
    have hmod_q : morseModel 2 3 ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩).1 = -D.ε p := by
      have hsym := stdHandle23HomeoModelH2Cap_symm_belt (D.ε_pos p) q
      have h1 : F z_q = v + morseModel 2 3 ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩).1 := by
        unfold z_q rawTubePt; rw [← hsym]
        have hmem : prodEucIso 2 3 ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩).1 ∈ (D.φ p).target := by
          have hsq := stdHandle23_norm_sq_le (D.ε_pos p) ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩).2
          exact D.cbR_sub_tgt p (Metric.mem_closedBall.mpr (by
            rw [dist_zero_right]; nlinarith [D.ε_le_R p, D.R_pos p, norm_nonneg (prodEucIso 2 3 ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩).1)]))
        rw [D.φ_quad p _ hmem, morseQuad_prodEucIso_23]
      linarith
    have hqA : q.1 ∈ ModelA2 := by
      have h := (stdHandle23HomeoModelH2Cap_attach (D.ε_pos p) ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩)).mpr hmod_q
      rwa [(stdHandle23HomeoModelH2Cap (D.ε_pos p)).apply_symm_apply] at h
    exact hnotA hqA
  have hloFlow_inv_mem : ∀ y : DomB, F (O.Φ_ext (a - b) y.1.1) = a ∧
      (⟨O.Φ_ext (a - b) y.1.1, by
        obtain ⟨N, hN⟩ := hslab_unbdd y.1.1
        have hdn := (havoid_down y.1 y.2 N hN).1
        have hav : ∀ τ ∈ Set.uIcc 0 (a - b), O.Φ_N N τ y.1.1 ∉ obsSet D := fun τ hτ => by
          rw [Set.uIcc_of_ge (by linarith)] at hτ; exact fun h => hdn τ hτ (obsSet_subset_clObsSet D h)
        rw [O.Φ_ext_eq_N N y.1.1 (a - b) hN (by rw [y.1.2]; linarith) (by rw [y.1.2])
          (by rw [y.1.2]; linarith) (by rw [y.1.2]; linarith) hav (a - b) Set.right_mem_uIcc]
        have htr := O.trap_N N y.1.1 (a - b) hN (by rw [y.1.2]; linarith) (by rw [y.1.2])
          (by rw [y.1.2]; linarith) (by rw [y.1.2]; linarith) hav (a - b) Set.right_mem_uIcc
        rw [htr.2.1, y.1.2]; ring⟩ : M_a) ∈ DomA := by
    intro y
    obtain ⟨N, hN⟩ := hslab_unbdd y.1.1
    have hdn := havoid_down y.1 y.2 N hN
    have hav_hi : ∀ τ ∈ Set.uIcc 0 (a - b), O.Φ_N N τ y.1.1 ∉ obsSet D := fun τ hτ => by
      rw [Set.uIcc_of_ge (by linarith)] at hτ; exact fun h => hdn.1 τ hτ (obsSet_subset_clObsSet D h)
    have hEqN := O.Φ_ext_eq_N N y.1.1 (a - b) hN (by rw [y.1.2]; linarith) (by rw [y.1.2])
      (by rw [y.1.2]; linarith) (by rw [y.1.2]; linarith) hav_hi (a - b) Set.right_mem_uIcc
    have htr := O.trap_N N y.1.1 (a - b) hN (by rw [y.1.2]; linarith) (by rw [y.1.2])
      (by rw [y.1.2]; linarith) (by rw [y.1.2]; linarith) hav_hi (a - b) Set.right_mem_uIcc
    have hFa : F (O.Φ_ext (a - b) y.1.1) = a := by rw [hEqN, htr.2.1, y.1.2]; ring
    refine ⟨hFa, ?_⟩
    intro hmemA
    rcases Set.mem_iUnion.mp hmemA with ⟨p, q, hnotB, hqEq⟩
    let pt := (stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩
    let z_q := rawAttachPt D p q
    have hz_q_H : z_q ∈ rawHandle2 D p := ⟨_, ⟨pt.1, pt.2, rfl⟩, rfl⟩
    let M : ℕ := max N (D.slabOf p) + 1
    have hzr_q : r_sm z_q < slabCut (2 * M + 2) := by
      rcases rawHandle2_sub_halfBall D p hz_q_H with ⟨u, hu, huEq⟩
      exact lt_trans (hBp_lt_N p z_q ⟨u, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hu), huEq⟩)
        (hslab_mono (by omega))
    have hdn_q := down_from_rawAttachPt_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p q hzr_q
    have hFq : F z_q = v - D.ε p := F_rawAttachPt D p q
    have hFq_ge : a ≤ F z_q := by
      have := D.ε_le_gap p; have := min_le_left (v - a) (b - v); linarith
    have hav_q : ∀ s ∈ Set.uIcc 0 (a - (v - D.ε p)), O.Φ_N M s z_q ∉ obsSet D := fun s hs => by
      rw [Set.uIcc_of_ge (by linarith)] at hs; exact fun h => hdn_q.2.1 s hs (obsSet_subset_clObsSet D h)
    have hEq_M : O.Φ_N M (a - (v - D.ε p)) z_q = O.Φ_N M (a - b) y.1.1 := by
      have h1 : (attach2Map p q).1 = O.Φ_ext (a - b) y.1.1 := congrArg Subtype.val hqEq
      change O.Φ_ext (a - (v - D.ε p)) z_q = O.Φ_ext (a - b) y.1.1 at h1
      rw [O.Φ_ext_eq_N M z_q _ hzr_q hFq_ge (by rw [hFq]; linarith [D.ε_pos p]) (by rw [hFq]; linarith) (by rw [hFq]; linarith) hav_q _ Set.right_mem_uIcc,
        hEqN, O.agree_N N M y.1.1 (a - b) hN (lt_trans hN (hslab_mono (by omega)))
          (by rw [y.1.2]; linarith) (by rw [y.1.2]) (by rw [y.1.2]; linarith) (by rw [y.1.2]; linarith) hav_hi
          (a - b) Set.right_mem_uIcc] at h1
      exact h1
    have hhit_q : O.Φ_N M ((v - D.ε p) - b) y.1.1 = z_q := by
      have h := congrArg (O.Φ_N M (-(a - (v - D.ε p)))) hEq_M
      simp only [O.ΦN_add, neg_add_cancel, O.ΦN_zero] at h
      have hs : -(a - (v - D.ε p)) + (a - b) = (v - D.ε p) - b := by ring
      rw [hs] at h; exact h.symm
    have hdn_M := (havoid_down y.1 y.2 M (lt_trans hN (hslab_mono (by omega)))).2 ((v - D.ε p) - b)
      ⟨by linarith, by linarith [D.ε_pos p]⟩ p
    obtain ⟨qB, hqB_A, hy_eq_qB, _⟩ := hdn_M.mp (hhit_q.symm ▸ hz_q_H)
    -- Now `attach2Map p q = attach2Map p ⟨qB.1, hqB_A⟩`, so by injectivity `q.1 = qB.1 ∈ ModelBelt2`!
    have hEq_att : attach2Map p q = attach2Map p ⟨qB.1, hqB_A⟩ := by
      apply Subtype.ext
      have h1 : (attach2Map p q).1 = O.Φ_N M (a - b) y.1.1 := by
        rw [← hEq_M]
        exact O.Φ_ext_eq_N M z_q _ hzr_q hFq_ge (by rw [hFq]; linarith [D.ε_pos p]) (by rw [hFq]; linarith) (by rw [hFq]; linarith) hav_q _ Set.right_mem_uIcc
      -- Meanwhile flowing `rawAttachPt D p ⟨qB.1, hqB_A⟩` UP to `b` hits `y.1`, and DOWN to `a` hits `O.Φ_N M (a - b) y.1.1`!
      let w_b : Metric.closedBall (0 : Euc 2) 2 := ⟨(modelH2ToDiskCap one_pos ⟨qB.1, qB.2.1⟩).1.1, by
        have h := mem_closedBall_zero_iff.mp (modelH2ToDiskCap one_pos ⟨qB.1, qB.2.1⟩).1.2; rw [mem_closedBall_zero_iff]; linarith⟩
      let θ_b : unitSphere 3 := ⟨(modelH2ToDiskCap one_pos ⟨qB.1, qB.2.1⟩).2.1,
        (modelH2ToDiskCap_mem_ModelBelt2 one_pos ⟨qB.1, qB.2.1⟩).mpr qB.2⟩
      let z_b := rawAttachPt D p ⟨qB.1, hqB_A⟩
      have hzb_tube : z_b = rawTubePt D p w_b θ_b := hraw_corner_eq p ⟨qB.1, hqB_A⟩ qB.2
      have hFzb : F z_b = v - D.ε p := F_rawAttachPt D p ⟨qB.1, hqB_A⟩
      have hzb_H : z_b ∈ rawHandle2 D p := ⟨_, ⟨_, ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨qB.1, qB.2.1⟩).2, rfl⟩, rfl⟩
      have hzr_b : r_sm z_b < slabCut (2 * M + 2) := by
        rcases rawHandle2_sub_halfBall D p hzb_H with ⟨u, hu, huEq⟩
        exact lt_trans (hBp_lt_N p z_b ⟨u, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hu), huEq⟩)
          (hslab_mono (by omega))
      have hup_b := up_from_tube_coords_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p
        (rawTubePt_u_sq_le_16 D p w_b θ_b)
        (rawTubePt_coord_norm_sq D p w_b θ_b).2.1 (hzb_tube ▸ hzr_b)
      have hav_up_b : ∀ s ∈ Set.uIcc 0 (b - (v - D.ε p)), O.Φ_N M s z_b ∉ obsSet D := fun s hs => by
        rw [Set.uIcc_of_le (by linarith [D.ε_pos p])] at hs
        rw [hzb_tube]; exact fun h => hup_b.2.2.2.2.1 s (by change s ∈ Set.Icc 0 (b - F (rawTubePt D p w_b θ_b)); rw [← hzb_tube, hFzb]; exact hs) (obsSet_subset_clObsSet D h)
      have hy_eq_Mb : y.1.1 = O.Φ_N M (b - (v - D.ε p)) z_b := by
        have h := congrArg Subtype.val hy_eq_qB
        change y.1.1 = O.Φ_ext (b - F (rawTubePt D p w_b θ_b)) (rawTubePt D p w_b θ_b) at h
        rw [← hzb_tube, hFzb] at h
        rw [h]
        exact O.Φ_ext_eq_N M z_b _ hzr_b (by rw [hFzb]; have := D.ε_le_gap p; have := min_le_left (v - a) (b - v); linarith)
          (by rw [hFzb]; linarith [D.ε_pos p]) (by rw [hFzb]; linarith) (by rw [hFzb]; linarith) hav_up_b _ Set.right_mem_uIcc
      have hdn_b := down_from_rawAttachPt_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p ⟨qB.1, hqB_A⟩ hzr_b
      have hav_dn_b : ∀ s ∈ Set.uIcc 0 (a - (v - D.ε p)), O.Φ_N M s z_b ∉ obsSet D := fun s hs => by
        rw [Set.uIcc_of_ge (by have := D.ε_le_gap p; have := min_le_left (v - a) (b - v); linarith)] at hs
        exact fun h => hdn_b.2.1 s hs (obsSet_subset_clObsSet D h)
      have h2 : (attach2Map p ⟨qB.1, hqB_A⟩).1 = O.Φ_N M (a - (v - D.ε p)) z_b :=
        O.Φ_ext_eq_N M z_b _ hzr_b (by rw [hFzb]; have := D.ε_le_gap p; have := min_le_left (v - a) (b - v); linarith)
          (by rw [hFzb]; linarith [D.ε_pos p]) (by rw [hFzb]; linarith) (by rw [hFzb]; linarith) hav_dn_b _ Set.right_mem_uIcc
      rw [h1, h2, hy_eq_Mb, O.ΦN_add, show a - b + (b - (v - D.ε p)) = a - (v - D.ε p) by ring]
    have hq_eq : q.1 = qB.1 := congrArg Subtype.val (hattach_inj p hEq_att)
    exact hnotB (hq_eq ▸ qB.2)
  let loFlowTo : DomA → DomB := fun x => ⟨⟨O.Φ_ext (b - a) x.1.1, (hloFlow_to_mem x).1⟩, (hloFlow_to_mem x).2⟩
  let loFlowInv : DomB → DomA := fun y => ⟨⟨O.Φ_ext (a - b) y.1.1, (hloFlow_inv_mem y).1⟩, (hloFlow_inv_mem y).2⟩
  have hloFlow_left : ∀ x : DomA, loFlowInv (loFlowTo x) = x := fun x => by
    apply Subtype.ext; apply Subtype.ext
    obtain ⟨N, hN⟩ := hslab_unbdd x.1.1
    have hup := (havoid_up x.1 x.2 N hN).1
    have hav : ∀ τ ∈ Set.uIcc 0 (b - a), O.Φ_N N τ x.1.1 ∉ obsSet D := fun τ hτ => by
      rw [Set.uIcc_of_le (by linarith)] at hτ; exact fun h => hup τ hτ (obsSet_subset_clObsSet D h)
    have htr := O.trap_N N x.1.1 (b - a) hN (by rw [x.1.2]) (by rw [x.1.2]; linarith)
      (by rw [x.1.2]; linarith) (by rw [x.1.2]; linarith) hav (b - a) Set.right_mem_uIcc
    have hN1 : r_sm (O.Φ_N N (b - a) x.1.1) < slabCut (2 * (N + 1) + 2) := lt_trans htr.1 (hslab_mono (by omega))
    have hagree := O.agree_N N (N + 1) x.1.1 (b - a) hN (lt_trans hN (hslab_mono (by omega)))
      (by rw [x.1.2]) (by rw [x.1.2]; linarith) (by rw [x.1.2]; linarith) (by rw [x.1.2]; linarith) hav
    have hto_eq : (loFlowTo x).1.1 = O.Φ_N (N + 1) (b - a) x.1.1 := by
      change O.Φ_ext (b - a) x.1.1 = _
      rw [O.Φ_ext_eq_N N x.1.1 (b - a) hN (by rw [x.1.2]) (by rw [x.1.2]; linarith)
        (by rw [x.1.2]; linarith) (by rw [x.1.2]; linarith) hav (b - a) Set.right_mem_uIcc]
      exact hagree (b - a) Set.right_mem_uIcc
    have hav_inv : ∀ s ∈ Set.uIcc 0 (a - b), O.Φ_N (N + 1) s (loFlowTo x).1.1 ∉ obsSet D := fun s hs => by
      rw [Set.uIcc_of_ge (by linarith)] at hs
      rw [hto_eq, O.ΦN_add]
      have hm : s + (b - a) ∈ Set.uIcc 0 (b - a) := by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [← hagree (s + (b - a)) hm]; exact hav (s + (b - a)) hm
    change O.Φ_ext (a - b) (loFlowTo x).1.1 = x.1.1
    rw [O.Φ_ext_eq_N (N + 1) (loFlowTo x).1.1 (a - b) (by rw [hto_eq, ← hagree (b - a) Set.right_mem_uIcc]; exact hN1)
      (by rw [(loFlowTo x).1.2]; linarith) (by rw [(loFlowTo x).1.2])
      (by rw [(loFlowTo x).1.2]; linarith) (by rw [(loFlowTo x).1.2]; linarith) hav_inv (a - b) Set.right_mem_uIcc,
      hto_eq, O.ΦN_add, show a - b + (b - a) = 0 by ring, O.ΦN_zero]
  have hloFlow_right : ∀ y : DomB, loFlowTo (loFlowInv y) = y := fun y => by
    apply Subtype.ext; apply Subtype.ext
    obtain ⟨N, hN⟩ := hslab_unbdd y.1.1
    have hdn := (havoid_down y.1 y.2 N hN).1
    have hav : ∀ τ ∈ Set.uIcc 0 (a - b), O.Φ_N N τ y.1.1 ∉ obsSet D := fun τ hτ => by
      rw [Set.uIcc_of_ge (by linarith)] at hτ; exact fun h => hdn τ hτ (obsSet_subset_clObsSet D h)
    have htr := O.trap_N N y.1.1 (a - b) hN (by rw [y.1.2]; linarith) (by rw [y.1.2])
      (by rw [y.1.2]; linarith) (by rw [y.1.2]; linarith) hav (a - b) Set.right_mem_uIcc
    have hN1 : r_sm (O.Φ_N N (a - b) y.1.1) < slabCut (2 * (N + 1) + 2) := lt_trans htr.1 (hslab_mono (by omega))
    have hagree := O.agree_N N (N + 1) y.1.1 (a - b) hN (lt_trans hN (hslab_mono (by omega)))
      (by rw [y.1.2]; linarith) (by rw [y.1.2]) (by rw [y.1.2]; linarith) (by rw [y.1.2]; linarith) hav
    have hinv_eq : (loFlowInv y).1.1 = O.Φ_N (N + 1) (a - b) y.1.1 := by
      change O.Φ_ext (a - b) y.1.1 = _
      rw [O.Φ_ext_eq_N N y.1.1 (a - b) hN (by rw [y.1.2]; linarith) (by rw [y.1.2])
        (by rw [y.1.2]; linarith) (by rw [y.1.2]; linarith) hav (a - b) Set.right_mem_uIcc]
      exact hagree (a - b) Set.right_mem_uIcc
    have hav_to : ∀ s ∈ Set.uIcc 0 (b - a), O.Φ_N (N + 1) s (loFlowInv y).1.1 ∉ obsSet D := fun s hs => by
      rw [Set.uIcc_of_le (by linarith)] at hs
      rw [hinv_eq, O.ΦN_add]
      have hm : s + (a - b) ∈ Set.uIcc 0 (a - b) := by rw [Set.uIcc_of_ge (by linarith)]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [← hagree (s + (a - b)) hm]; exact hav (s + (a - b)) hm
    change O.Φ_ext (b - a) (loFlowInv y).1.1 = y.1.1
    rw [O.Φ_ext_eq_N (N + 1) (loFlowInv y).1.1 (b - a) (by rw [hinv_eq, ← hagree (a - b) Set.right_mem_uIcc]; exact hN1)
      (by rw [(loFlowInv y).1.2]) (by rw [(loFlowInv y).1.2]; linarith)
      (by rw [(loFlowInv y).1.2]; linarith) (by rw [(loFlowInv y).1.2]; linarith) hav_to (b - a) Set.right_mem_uIcc,
      hinv_eq, O.ΦN_add, show b - a + (a - b) = 0 by ring, O.ΦN_zero]
  have hloFlow_cont : Continuous loFlowTo := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    rw [continuous_iff_continuousAt]
    intro x₀
    obtain ⟨N, hN⟩ := hslab_unbdd x₀.1.1
    have hO_open : IsOpen {x : DomA | r_sm x.1.1 < slabCut (2 * N + 2)} :=
      isOpen_lt (hr_cont.comp (continuous_subtype_val.comp continuous_subtype_val)) continuous_const
    have hev : (fun x : DomA => O.Φ_ext (b - a) x.1.1) =ᶠ[𝓝 x₀] fun x : DomA => O.Φ_N N (b - a) x.1.1 := by
      filter_upwards [hO_open.mem_nhds hN] with x hx
      have hup := (havoid_up x.1 x.2 N hx).1
      have hav : ∀ τ ∈ Set.uIcc 0 (b - a), O.Φ_N N τ x.1.1 ∉ obsSet D := fun τ hτ => by
        rw [Set.uIcc_of_le (by linarith)] at hτ; exact fun h => hup τ hτ (obsSet_subset_clObsSet D h)
      exact O.Φ_ext_eq_N N x.1.1 (b - a) hx (by rw [x.1.2]) (by rw [x.1.2]; linarith)
        (by rw [x.1.2]; linarith) (by rw [x.1.2]; linarith) hav (b - a) Set.right_mem_uIcc
    exact (((hΦN_cont N).comp (continuous_const.prodMk (continuous_subtype_val.comp continuous_subtype_val))).continuousAt).congr hev.symm
  have hloFlow_inv_cont : Continuous loFlowInv := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    rw [continuous_iff_continuousAt]
    intro y₀
    obtain ⟨N, hN⟩ := hslab_unbdd y₀.1.1
    have hO_open : IsOpen {y : DomB | r_sm y.1.1 < slabCut (2 * N + 2)} :=
      isOpen_lt (hr_cont.comp (continuous_subtype_val.comp continuous_subtype_val)) continuous_const
    have hev : (fun y : DomB => O.Φ_ext (a - b) y.1.1) =ᶠ[𝓝 y₀] fun y : DomB => O.Φ_N N (a - b) y.1.1 := by
      filter_upwards [hO_open.mem_nhds hN] with y hy
      have hdn := (havoid_down y.1 y.2 N hy).1
      have hav : ∀ τ ∈ Set.uIcc 0 (a - b), O.Φ_N N τ y.1.1 ∉ obsSet D := fun τ hτ => by
        rw [Set.uIcc_of_ge (by linarith)] at hτ; exact fun h => hdn τ hτ (obsSet_subset_clObsSet D h)
      exact O.Φ_ext_eq_N N y.1.1 (a - b) hy (by rw [y.1.2]; linarith) (by rw [y.1.2])
        (by rw [y.1.2]; linarith) (by rw [y.1.2]; linarith) hav (a - b) Set.right_mem_uIcc
    exact (((hΦN_cont N).comp (continuous_const.prodMk (continuous_subtype_val.comp continuous_subtype_val))).continuousAt).congr hev.symm
  let loFlow : DomA ≃ₜ DomB :=
    { toFun := loFlowTo
      invFun := loFlowInv
      left_inv := hloFlow_left
      right_inv := hloFlow_right
      continuous_toFun := hloFlow_cont
      continuous_invFun := hloFlow_inv_cont }
  have hloFlow_corner : ∀ p (q : ModelA2) (hB : q.1 ∈ ModelBelt2) (hm : attach2Map p q ∈ DomA),
      (loFlow ⟨attach2Map p q, hm⟩).1 = belt2Map p ⟨q.1, hB⟩ := by
    intro p q hB hm
    apply Subtype.ext
    let z₀ := rawAttachPt D p q
    let w_q : Metric.closedBall (0 : Euc 2) 2 := ⟨(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.1, by
      have h1 := mem_closedBall_zero_iff.mp (modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.2
      rw [mem_closedBall_zero_iff]; linarith⟩
    let θ_q : unitSphere 3 := ⟨(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1,
      (modelH2ToDiskCap_mem_ModelBelt2 one_pos ⟨q.1, q.2.1⟩).mpr hB⟩
    have hz0_tube : z₀ = rawTubePt D p w_q θ_q := hraw_corner_eq p q hB
    have hFz0 : F z₀ = v - D.ε p := F_rawAttachPt D p q
    obtain ⟨Nx, hNx⟩ := hslab_unbdd (attach2Map p q).1
    let M : ℕ := max Nx (D.slabOf p) + 1
    have hzr0 : r_sm z₀ < slabCut (2 * M + 2) := by
      have hz0_H : z₀ ∈ rawHandle2 D p := ⟨_, ⟨_, ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩).2, rfl⟩, rfl⟩
      rcases rawHandle2_sub_halfBall D p hz0_H with ⟨u, hu, huEq⟩
      exact lt_trans (hBp_lt_N p z₀ ⟨u, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hu), huEq⟩)
        (hslab_mono (by omega))
    have hup_x := (havoid_up (attach2Map p q) hm M (lt_trans hNx (hslab_mono (by omega)))).1
    have hav_x : ∀ τ ∈ Set.uIcc 0 (b - a), O.Φ_N M τ (attach2Map p q).1 ∉ obsSet D := fun τ hτ => by
      rw [Set.uIcc_of_le (by linarith)] at hτ; exact fun h => hup_x τ hτ (obsSet_subset_clObsSet D h)
    have hup_z := up_from_tube_coords_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p
      (rawTubePt_u_sq_le_16 D p w_q θ_q)
      (rawTubePt_coord_norm_sq D p w_q θ_q).2.1 (hz0_tube ▸ hzr0)
    have hav_z_up : ∀ s ∈ Set.uIcc 0 (b - (v - D.ε p)), O.Φ_N M s z₀ ∉ obsSet D := fun s hs => by
      rw [Set.uIcc_of_le (by linarith [D.ε_pos p])] at hs
      rw [hz0_tube]; exact fun h => hup_z.2.2.2.2.1 s (by change s ∈ Set.Icc 0 (b - F (rawTubePt D p w_q θ_q)); rw [← hz0_tube, hFz0]; exact hs) (obsSet_subset_clObsSet D h)
    have hdn_z := down_from_rawAttachPt_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p q hzr0
    have hav_z_dn : ∀ s ∈ Set.uIcc 0 (a - (v - D.ε p)), O.Φ_N M s z₀ ∉ obsSet D := fun s hs => by
      rw [Set.uIcc_of_ge (by have := D.ε_le_gap p; have := min_le_left (v - a) (b - v); linarith)] at hs
      exact fun h => hdn_z.2.1 s hs (obsSet_subset_clObsSet D h)
    have hFz0_ge : a ≤ F z₀ := by
      rw [hFz0]; have := D.ε_le_gap p; have := min_le_left (v - a) (b - v); linarith
    change O.Φ_ext (b - a) (attach2Map p q).1 = O.Φ_ext (b - F (rawTubePt D p w_q θ_q)) (rawTubePt D p w_q θ_q)
    rw [← hz0_tube, hFz0,
      O.Φ_ext_eq_N M (attach2Map p q).1 (b - a) (lt_trans hNx (hslab_mono (by omega)))
        (by rw [(attach2Map p q).2]) (by rw [(attach2Map p q).2]; linarith)
        (by rw [(attach2Map p q).2]; linarith) (by rw [(attach2Map p q).2]; linarith) hav_x (b - a) Set.right_mem_uIcc,
      O.Φ_ext_eq_N M z₀ (b - (v - D.ε p)) hzr0 hFz0_ge (by rw [hFz0]; linarith [D.ε_pos p])
        (by rw [hFz0]; linarith) (by rw [hFz0]; linarith) hav_z_up _ Set.right_mem_uIcc]
    have hxM : (attach2Map p q).1 = O.Φ_N M (a - (v - D.ε p)) z₀ :=
      O.Φ_ext_eq_N M z₀ (a - (v - D.ε p)) hzr0 hFz0_ge (by rw [hFz0]; linarith [D.ε_pos p])
        (by rw [hFz0]; linarith) (by rw [hFz0]; linarith) hav_z_dn _ Set.right_mem_uIcc
    rw [hxM, O.ΦN_add, show b - a + (a - (v - D.ε p)) = b - (v - D.ε p) by ring]
  exact ⟨{
    loTube := loTube
    loTube_val := fun _ _ _ => rfl
    continuous_loTube := hloTube_cont
    injective_loTube := hloTube_inj
    disjoint_loTube := hloTube_disj
    locallyFinite_loTube := hloTube_lf
    beltAnn := fun p => (beltAnnBuilder p).1
    loTube_eq_beltAnn := fun p w θ => (beltAnnBuilder p).2.1 w θ
    beltAnn_bijective_fderiv := fun p θ => (beltAnnBuilder p).2.2 θ
    attach2Map := attach2Map
    attach2Map_val := fun _ _ => rfl
    continuous_attach2Map := hattach_cont
    injective_attach2Map := hattach_inj
    disjoint_attach2Map := hattach_disj
    locallyFinite_attach2Map := hattach_lf
    belt2Map := belt2Map
    belt2Map_eq_loTube := fun _ _ => rfl
    avoid_down_not_intBelt := havoid_down
    avoid_up_not_intAttach := havoid_up
    loFlow := loFlow
    loFlow_val := fun _ => rfl
    loFlow_symm_val := fun _ => rfl
    loFlow_corner := hloFlow_corner }⟩

end BeltSpheresAndExteriorFlow5D

end Poincare4DModern.Outer

#print axioms Poincare4DModern.Outer.up_from_tube_coords_exact
#print axioms Poincare4DModern.Outer.down_from_rawTubePt_inner_buffer
#print axioms Poincare4DModern.Outer.down_from_lower_coords_exact
#print axioms Poincare4DModern.Outer.exists_morse2_trajectories_data_5d

