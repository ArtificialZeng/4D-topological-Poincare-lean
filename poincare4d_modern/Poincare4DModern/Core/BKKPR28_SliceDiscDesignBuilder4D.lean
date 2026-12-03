import Poincare4DModern.Core.BKKPR18_28KirbyStageHomeo4D
import Poincare4DModern.DiffTop.InvarianceOfDomain4D

/-!
# Collared defining sequences for slice-disc skyscrapers

The carved balls in a `SliceDiscTowerStep4D` give a collared defining sequence for
the repositioned limit decomposition. This supplies the collar sequence and its
relation in the Chapter 28 design extension. The finite-word design and its geometric
compatibility data are inputs to the extension.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop hiding Euc
open Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

/-! ## Part 1 — Unconditional BKKPR Lemma 25.3 `CollaredDefiningSequence` & Collar Adding Lemma
for ANY Non-Contractible `SliceDiscTowerStep4D` -/

section UnconditionalLemma25_3

/-! ### 1.1 Invariance-of-Domain Interior-Boundary Identification (4D Ball & 3D Solid Torus) -/

/-- **4D Invariance-of-Domain Interior-Boundary Theorem**:
For any topological embedding `f : ClosedUnitBall 4 → Euc 4` whose open-ball image
`f '' ballInterior 4` is open in `Euc 4`, the image of `ballInterior 4` equals the exact
topological interior `interior (Set.range f)` in `Euc 4`! -/
theorem embeddedClosedBall_openCore_eq_interior_euc4
    (f : ClosedUnitBall 4 → Euc 4)
    (hf_emb : Topology.IsEmbedding f)
    (hf_open : IsOpen (f '' ballInterior 4)) :
    f '' ballInterior 4 = interior (Set.range f) := by
  classical
  apply Subset.antisymm
  · exact interior_maximal (Set.image_subset_range _ _) hf_open
  · intro y hyInt
    have hyR : y ∈ Set.range f := interior_subset hyInt
    rcases hyR with ⟨a, rfl⟩
    refine ⟨a, ?_, rfl⟩
    by_contra haNotInt
    have haBdry : ‖(a : Euc 4)‖ = 1 := by
      have hle : ‖(a : Euc 4)‖ ≤ 1 := mem_closedBall_zero_iff.mp a.2
      have hnotlt : ¬ ‖(a : Euc 4)‖ < 1 := by
        simpa [mem_ballInterior_iff] using haNotInt
      linarith
    let U : Set (Euc 4) := interior (Set.range f)
    have hU_open : IsOpen U := isOpen_interior
    have hU_sub : U ⊆ Set.range f := interior_subset
    let e : ClosedUnitBall 4 ≃ₜ Set.range f := hf_emb.toHomeomorph
    let g : Euc 4 → Euc 4 := fun z =>
      if hz : z ∈ Set.range f then (e.symm ⟨z, hz⟩ : ClosedUnitBall 4).1 else 0
    have hg_eq : ∀ (z : Euc 4) (hz : z ∈ Set.range f), g z = (e.symm ⟨z, hz⟩).1 := fun z hz => by
      dsimp only [g]; exact dite_eq_left hz
    have hg_cont : ContinuousOn g U := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hfun : U.domRestrict g = fun z => (e.symm ⟨z.1, hU_sub z.2⟩).1 := by
        funext z; exact hg_eq z.1 (hU_sub z.2)
      rw [hfun]
      exact continuous_subtype_val.comp
        (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
    have hg_inj : Set.InjOn g U := by
      intro z₁ hz₁ z₂ hz₂ hEq
      rw [hg_eq z₁ (hU_sub hz₁), hg_eq z₂ (hU_sub hz₂)] at hEq
      have hsub : (⟨z₁, hU_sub hz₁⟩ : Set.range f) = ⟨z₂, hU_sub hz₂⟩ :=
        e.symm.injective (Subtype.ext hEq)
      exact congrArg Subtype.val hsub
    have hOpenImg : IsOpen (g '' U) :=
      invariance_of_domain_open_map g U hU_open hg_cont hg_inj
    have ha_in : (a : Euc 4) ∈ g '' U := by
      refine ⟨f a, hyInt, ?_⟩
      rw [hg_eq (f a) ⟨a, rfl⟩]
      have hfa : (⟨f a, ⟨a, rfl⟩⟩ : Set.range f) = e a := rfl
      rw [hfa, e.symm_apply_apply]
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hOpenImg (a : Euc 4) ha_in
    let z : Euc 4 := (1 + δ / 2) • (a : Euc 4)
    have hz_in : z ∈ Metric.ball (a : Euc 4) δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z - (a : Euc 4) = (δ / 2) • (a : Euc 4) := by
        dsimp only [z]; rw [add_smul, one_smul, add_sub_cancel_left]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hδ_pos), haBdry, mul_one]
      linarith
    have hz_img : z ∈ g '' U := hball hz_in
    rcases hz_img with ⟨w, hwU, hgw⟩
    rw [hg_eq w (hU_sub hwU)] at hgw
    have hnorm_le : ‖z‖ ≤ 1 := hgw ▸ mem_closedBall_zero_iff.mp (e.symm ⟨w, hU_sub hwU⟩).2
    have hnorm_z : ‖z‖ = 1 + δ / 2 := by
      dsimp only [z]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), haBdry, mul_one]
    linarith

private def mkEuc3 (a b c : ℝ) : Euc 3 :=
  WithLp.toLp 2 ![a, b, c]

private lemma mkEuc3_apply_0 (a b c : ℝ) : mkEuc3 a b c 0 = a := rfl
private lemma mkEuc3_apply_1 (a b c : ℝ) : mkEuc3 a b c 1 = b := rfl
private lemma mkEuc3_apply_2 (a b c : ℝ) : mkEuc3 a b c 2 = c := rfl

private lemma euc3_norm_sq (x : Euc 3) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

private def rot90Euc2 (w : Euc 2) : Euc 2 :=
  mkEuc2 (-w 1) (w 0)

private lemma euc2_rot90_orth_sq (w : Euc 2) (a b : ℝ) :
    ‖a • w + b • rot90Euc2 w‖ ^ 2 = (a ^ 2 + b ^ 2) * ‖w‖ ^ 2 := by
  rw [euc2_norm_sq, euc2_norm_sq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot90Euc2, mkEuc2_apply_0, mkEuc2_apply_1]
  ring

/-- **3D Invariance-of-Domain Solid-Torus Boundary Disjointness Theorem**:
For any `SolidTorusEmb` landing inside `intSolidTorus`, the boundary torus image
`e.toFun '' solidTorusBoundary` is completely disjoint from `interior (Set.range e.toFun)`! -/
theorem solidTorusEmb_boundary_disjoint_interior (e : SolidTorusEmb)
    (hsub_int : Set.range e.toFun ⊆ intSolidTorus) :
    Disjoint (e.toFun '' solidTorusBoundary) (interior (Set.range e.toFun)) := by
  classical
  rw [Set.disjoint_left]
  rintro _ ⟨v, hvB, rfl⟩ huInt
  let u : SolidTorus := e.toFun v
  have hv1_norm : ‖(v.1 : Euc 2)‖ = 1 := mem_solidTorusBoundary_iff.mp hvB
  have hu1_lt : ‖(u.1 : Euc 2)‖ < 1 := mem_intSolidTorus_iff.mp (hsub_int ⟨v, rfl⟩)
  have hv2_norm : ‖(v.2 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2.2
  have hu2_norm : ‖(u.2 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2.2
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.isOpen_iff.mp isOpen_interior u huInt
  let eH : SolidTorus ≃ₜ Set.range e.toFun := e.toHomeoRange
  -- Open semicircular neighborhood of `v.2` on `S¹`.
  let halfCirc : Set (UnitSphere 2) :=
    {w : UnitSphere 2 | 0 < (w : Euc 2) 0 * (v.2 : Euc 2) 0 + (w : Euc 2) 1 * (v.2 : Euc 2) 1}
  have hhalf_open : IsOpen halfCirc := by
    have hcont : Continuous (fun w : UnitSphere 2 =>
        (w : Euc 2) 0 * (v.2 : Euc 2) 0 + (w : Euc 2) 1 * (v.2 : Euc 2) 1) :=
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_subtype_val).mul continuous_const).add
        (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp continuous_subtype_val).mul continuous_const)
    exact isOpen_lt continuous_const hcont
  have hv2_half : v.2 ∈ halfCirc := by
    change 0 < (v.2 : Euc 2) 0 * (v.2 : Euc 2) 0 + (v.2 : Euc 2) 1 * (v.2 : Euc 2) 1
    have hsq : ((v.2 : Euc 2) 0) ^ 2 + ((v.2 : Euc 2) 1) ^ 2 = 1 := by
      rw [← euc2_norm_sq, hv2_norm, one_pow]
    nlinarith
  -- Continuity of `eH.symm` at `⟨u, ⟨v, rfl⟩⟩` yields a radius `r₂ > 0` where `eH.symm` lands in `D² × halfCirc`.
  have hcont_at : ContinuousAt (fun z : Set.range e.toFun => (eH.symm z).2) ⟨u, ⟨v, rfl⟩⟩ :=
    (continuous_snd.comp eH.symm.continuous).continuousAt
  have hv_mem_pre : (eH.symm ⟨u, ⟨v, rfl⟩⟩).2 ∈ halfCirc := by
    have h1 : eH.symm ⟨u, ⟨v, rfl⟩⟩ = v := eH.symm_apply_apply v
    rw [h1]; exact hv2_half
  have hnhds : (fun z : Set.range e.toFun => (eH.symm z).2) ⁻¹' halfCirc ∈ 𝓝 (⟨u, ⟨v, rfl⟩⟩ : Set.range e.toFun) :=
    hcont_at.preimage_mem_nhds (hhalf_open.mem_nhds hv_mem_pre)
  obtain ⟨r₃, hr₃_pos, hr₃_ball⟩ := Metric.mem_nhds_iff.mp hnhds
  let ρ : ℝ := min (min (r₁ / 4) (r₃ / 4)) (min ((1 - ‖(u.1 : Euc 2)‖) / 2) (Real.pi / 2))
  have hρ_pos : 0 < ρ :=
    lt_min (lt_min (by positivity) (by positivity)) (lt_min (by linarith) Real.pi_div_two_pos)
  have hρ_le_r1 : ρ ≤ r₁ / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hρ_le_r3 : ρ ≤ r₃ / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hρ_le_gap : ρ ≤ (1 - ‖(u.1 : Euc 2)‖) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hρ_le_half : ρ ≤ Real.pi / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  -- Local 3D chart `φ : ball 0 ρ ⊆ Euc 3 → SolidTorus` around `u`.
  let U : Set (Euc 3) := Metric.ball (0 : Euc 3) ρ
  let arcU : ℝ → UnitSphere 2 := fun t =>
    ⟨Real.cos t • (u.2 : Euc 2) + Real.sin t • rot90Euc2 (u.2 : Euc 2), by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖Real.cos t • (u.2 : Euc 2) + Real.sin t • rot90Euc2 (u.2 : Euc 2)‖ ^ 2 = 1 := by
        rw [euc2_rot90_orth_sq, Real.cos_sq_add_sin_sq, hu2_norm]; ring
      nlinarith [norm_nonneg (Real.cos t • (u.2 : Euc 2) + Real.sin t • rot90Euc2 (u.2 : Euc 2))]⟩
  have harcU_cont : Continuous arcU := by
    refine Continuous.subtype_mk ?_ _
    exact (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  have harcU_dist : ∀ t : ℝ, dist (arcU t) u.2 ≤ |t| := fun t => by
    rw [Subtype.dist_eq, dist_eq_norm]
    have hsplit : (arcU t : Euc 2) - (u.2 : Euc 2) =
        (Real.cos t - 1) • (u.2 : Euc 2) + Real.sin t • rot90Euc2 (u.2 : Euc 2) := by
      change Real.cos t • (u.2 : Euc 2) + Real.sin t • rot90Euc2 (u.2 : Euc 2) - (u.2 : Euc 2) = _
      rw [sub_smul, one_smul]; abel
    have hsq : ‖(arcU t : Euc 2) - (u.2 : Euc 2)‖ ^ 2 ≤ |t| ^ 2 := by
      rw [hsplit, euc2_rot90_orth_sq, hu2_norm, one_pow, mul_one]
      have hcos_id : (Real.cos t - 1) ^ 2 + (Real.sin t) ^ 2 = 2 - 2 * Real.cos t := by
        have hcs := Real.cos_sq_add_sin_sq t; nlinarith
      rw [hcos_id]
      have hhalf : 2 - 2 * Real.cos t = 4 * (Real.sin (t / 2)) ^ 2 := by
        have h := Real.cos_two_mul (t / 2)
        have h2 : 2 * (t / 2) = t := by ring
        rw [h2] at h
        have hcs := Real.cos_sq_add_sin_sq (t / 2)
        nlinarith
      rw [hhalf]
      have hsin_le : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
      have hsin_sq : (Real.sin (t / 2)) ^ 2 ≤ (t / 2) ^ 2 := by
        rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
        exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
      rw [sq_abs]
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (abs_nonneg t)).mp hsq
  have hxy_norm : ∀ x : Euc 3, x ∈ U → ‖mkEuc2 (x 0) (x 1)‖ < ρ ∧ |x 2| < ρ := fun x hx => by
    have hx' : ‖x‖ < ρ := by simpa [U, Metric.mem_ball, dist_zero_right] using hx
    have hsq_x : (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 < ρ ^ 2 := by
      rw [← euc3_norm_sq]; exact (sq_lt_sq₀ (norm_nonneg x) hρ_pos.le).mpr hx'
    constructor
    · have hsq1 : ‖mkEuc2 (x 0) (x 1)‖ ^ 2 < ρ ^ 2 := by
        rw [euc2_norm_sq]; simp only [mkEuc2_apply_0, mkEuc2_apply_1]
        nlinarith [sq_nonneg (x 2)]
      exact (sq_lt_sq₀ (norm_nonneg _) hρ_pos.le).mp hsq1
    · have hsq2 : |x 2| ^ 2 < ρ ^ 2 := by
        rw [sq_abs]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      exact (sq_lt_sq₀ (abs_nonneg _) hρ_pos.le).mp hsq2
  let φ : U → SolidTorus := fun x =>
    (⟨(u.1 : Euc 2) + mkEuc2 (x.1 0) (x.1 1), by
      rw [mem_closedBall_zero_iff]
      have h1 := norm_add_le (u.1 : Euc 2) (mkEuc2 (x.1 0) (x.1 1))
      have h2 := (hxy_norm x.1 x.2).1
      linarith⟩,
     arcU (x.1 2))
  have hφ_cont : Continuous φ := by
    refine Continuous.prodMk ?_ (harcU_cont.comp ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_subtype_val))
    refine Continuous.subtype_mk (continuous_const.add ?_) _
    unfold mkEuc2
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp continuous_subtype_val
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp continuous_subtype_val
  have hφ_inj : Function.Injective φ := by
    intro x₁ x₂ hEq
    have h1 : (u.1 : Euc 2) + mkEuc2 (x₁.1 0) (x₁.1 1) = (u.1 : Euc 2) + mkEuc2 (x₂.1 0) (x₂.1 1) :=
      congrArg (fun p : SolidTorus => (p.1 : Euc 2)) hEq
    have h1' := add_left_cancel h1
    have hc0 : x₁.1 0 = x₂.1 0 := congrArg (fun w : Euc 2 => w 0) h1'
    have hc1 : x₁.1 1 = x₂.1 1 := congrArg (fun w : Euc 2 => w 1) h1'
    have h2 : (arcU (x₁.1 2) : Euc 2) = (arcU (x₂.1 2) : Euc 2) :=
      congrArg (fun p : SolidTorus => (p.2 : Euc 2)) hEq
    -- Project onto `rot90Euc2 u.2` to recover `sin (x 2)`.
    have hsin_eq : Real.sin (x₁.1 2) = Real.sin (x₂.1 2) := by
      have hdot : ∀ t : ℝ, (arcU t : Euc 2) 0 * (-(u.2 : Euc 2) 1) + (arcU t : Euc 2) 1 * (u.2 : Euc 2) 0 =
          Real.sin t := fun t => by
        have hu2sq : ((u.2 : Euc 2) 0) ^ 2 + ((u.2 : Euc 2) 1) ^ 2 = 1 := by
          rw [← euc2_norm_sq, hu2_norm, one_pow]
        change (Real.cos t * (u.2 : Euc 2) 0 + Real.sin t * (-(u.2 : Euc 2) 1)) * (-(u.2 : Euc 2) 1) +
            (Real.cos t * (u.2 : Euc 2) 1 + Real.sin t * (u.2 : Euc 2) 0) * (u.2 : Euc 2) 0 = Real.sin t
        calc
          _ = Real.sin t * (((u.2 : Euc 2) 0) ^ 2 + ((u.2 : Euc 2) 1) ^ 2) := by ring
          _ = Real.sin t := by rw [hu2sq, mul_one]
      rw [← hdot (x₁.1 2), ← hdot (x₂.1 2), h2]
    have ht1 : x₁.1 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      have habs : |x₁.1 2| < Real.pi / 2 := lt_of_lt_of_le (hxy_norm x₁.1 x₁.2).2 hρ_le_half
      rw [abs_lt] at habs; exact ⟨by linarith, by linarith⟩
    have ht2 : x₂.1 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      have habs : |x₂.1 2| < Real.pi / 2 := lt_of_lt_of_le (hxy_norm x₂.1 x₂.2).2 hρ_le_half
      rw [abs_lt] at habs; exact ⟨by linarith, by linarith⟩
    have hc2 : x₁.1 2 = x₂.1 2 := Real.injOn_sin ht1 ht2 hsin_eq
    exact Subtype.ext (by ext i; fin_cases i <;> assumption)
  have hφ_dist : ∀ x : U, dist (φ x) u < ρ := fun x => by
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · rw [Subtype.dist_eq, dist_eq_norm]
      change ‖(u.1 : Euc 2) + mkEuc2 (x.1 0) (x.1 1) - (u.1 : Euc 2)‖ < ρ
      rw [add_sub_cancel_left]; exact (hxy_norm x.1 x.2).1
    · exact lt_of_le_of_lt (harcU_dist (x.1 2)) (hxy_norm x.1 x.2).2
  have hφ_mem_range : ∀ x : U, φ x ∈ Set.range e.toFun := fun x =>
    interior_subset (hr₁_ball (Metric.mem_ball.mpr (lt_of_lt_of_le (hφ_dist x) (by linarith))))
  have hφ_half : ∀ x : U, (eH.symm ⟨φ x, hφ_mem_range x⟩).2 ∈ halfCirc := fun x => by
    apply hr₃_ball
    rw [Metric.mem_ball]
    exact lt_of_lt_of_le (hφ_dist x) (by linarith)
  -- Local 3D coordinate map `g : Euc 3 → Euc 3` into `{(a, b, c) | a² + b² ≤ 1}`.
  let g : Euc 3 → Euc 3 := fun x =>
    if hx : x ∈ U then
      let q := eH.symm ⟨φ ⟨x, hx⟩, hφ_mem_range ⟨x, hx⟩⟩
      mkEuc3 ((q.1 : Euc 2) 0) ((q.1 : Euc 2) 1)
        ((q.2 : Euc 2) 0 * (-(v.2 : Euc 2) 1) + (q.2 : Euc 2) 1 * (v.2 : Euc 2) 0)
    else 0
  have hg_cont : ContinuousOn g U := by
    rw [continuousOn_iff_continuous_domRestrict]
    let gU : U → Euc 3 := fun x =>
      let q := eH.symm ⟨φ x, hφ_mem_range x⟩
      mkEuc3 ((q.1 : Euc 2) 0) ((q.1 : Euc 2) 1)
        ((q.2 : Euc 2) 0 * (-(v.2 : Euc 2) 1) + (q.2 : Euc 2) 1 * (v.2 : Euc 2) 0)
    have hEq : U.domRestrict g = gU := by funext x; dsimp only [g, gU]; exact dite_eq_left x.2
    rw [hEq]
    have hq_cont : Continuous (fun x : U => eH.symm ⟨φ x, hφ_mem_range x⟩) :=
      eH.symm.continuous.comp (hφ_cont.subtype_mk _)
    have hq10 : Continuous (fun x : U => ((eH.symm ⟨φ x, hφ_mem_range x⟩).1 : Euc 2) 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp (continuous_subtype_val.comp (continuous_fst.comp hq_cont))
    have hq11 : Continuous (fun x : U => ((eH.symm ⟨φ x, hφ_mem_range x⟩).1 : Euc 2) 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp (continuous_subtype_val.comp (continuous_fst.comp hq_cont))
    have hq20 : Continuous (fun x : U => ((eH.symm ⟨φ x, hφ_mem_range x⟩).2 : Euc 2) 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp (continuous_subtype_val.comp (continuous_snd.comp hq_cont))
    have hq21 : Continuous (fun x : U => ((eH.symm ⟨φ x, hφ_mem_range x⟩).2 : Euc 2) 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp (continuous_subtype_val.comp (continuous_snd.comp hq_cont))
    unfold gU mkEuc3
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact hq10
    · exact hq11
    · exact (hq20.mul continuous_const).add (hq21.mul continuous_const)
  have hg_inj : Set.InjOn g U := by
    intro x₁ hx₁ x₂ hx₂ hEq
    dsimp only [g] at hEq
    rw [dite_eq_left hx₁, dite_eq_left hx₂] at hEq
    set q₁ := eH.symm ⟨φ ⟨x₁, hx₁⟩, hφ_mem_range ⟨x₁, hx₁⟩⟩
    set q₂ := eH.symm ⟨φ ⟨x₂, hx₂⟩, hφ_mem_range ⟨x₂, hx₂⟩⟩
    have hc0 : (q₁.1 : Euc 2) 0 = (q₂.1 : Euc 2) 0 := congrArg (fun w : Euc 3 => w 0) hEq
    have hc1 : (q₁.1 : Euc 2) 1 = (q₂.1 : Euc 2) 1 := congrArg (fun w : Euc 3 => w 1) hEq
    have hc2 : (q₁.2 : Euc 2) 0 * (-(v.2 : Euc 2) 1) + (q₁.2 : Euc 2) 1 * (v.2 : Euc 2) 0 =
        (q₂.2 : Euc 2) 0 * (-(v.2 : Euc 2) 1) + (q₂.2 : Euc 2) 1 * (v.2 : Euc 2) 0 :=
      congrArg (fun w : Euc 3 => w 2) hEq
    have hq1_eq : q₁.1 = q₂.1 := Subtype.ext (by ext i; fin_cases i <;> assumption)
    -- Since both `q₁.2, q₂.2 ∈ halfCirc`, equal projection on `rot90 v.2` forces `q₁.2 = q₂.2`!
    have hq2_eq : q₁.2 = q₂.2 := by
      let a₁ := (q₁.2 : Euc 2) 0 * (v.2 : Euc 2) 0 + (q₁.2 : Euc 2) 1 * (v.2 : Euc 2) 1
      let a₂ := (q₂.2 : Euc 2) 0 * (v.2 : Euc 2) 0 + (q₂.2 : Euc 2) 1 * (v.2 : Euc 2) 1
      let b₁ := (q₁.2 : Euc 2) 0 * (-(v.2 : Euc 2) 1) + (q₁.2 : Euc 2) 1 * (v.2 : Euc 2) 0
      let b₂ := (q₂.2 : Euc 2) 0 * (-(v.2 : Euc 2) 1) + (q₂.2 : Euc 2) 1 * (v.2 : Euc 2) 0
      have ha₁_pos : 0 < a₁ := hφ_half ⟨x₁, hx₁⟩
      have ha₂_pos : 0 < a₂ := hφ_half ⟨x₂, hx₂⟩
      have hv2sq : ((v.2 : Euc 2) 0) ^ 2 + ((v.2 : Euc 2) 1) ^ 2 = 1 := by
        rw [← euc2_norm_sq, hv2_norm, one_pow]
      have hq1sq : ((q₁.2 : Euc 2) 0) ^ 2 + ((q₁.2 : Euc 2) 1) ^ 2 = 1 := by
        rw [← euc2_norm_sq, mem_sphere_zero_iff_norm.mp q₁.2.2, one_pow]
      have hq2sq : ((q₂.2 : Euc 2) 0) ^ 2 + ((q₂.2 : Euc 2) 1) ^ 2 = 1 := by
        rw [← euc2_norm_sq, mem_sphere_zero_iff_norm.mp q₂.2.2, one_pow]
      have hpyth1 : a₁ ^ 2 + b₁ ^ 2 = 1 := by
        calc
          _ = (((q₁.2 : Euc 2) 0) ^ 2 + ((q₁.2 : Euc 2) 1) ^ 2) *
              (((v.2 : Euc 2) 0) ^ 2 + ((v.2 : Euc 2) 1) ^ 2) := by
                dsimp only [a₁, b₁]
                ring
          _ = 1 := by rw [hq1sq, hv2sq, mul_one]
      have hpyth2 : a₂ ^ 2 + b₂ ^ 2 = 1 := by
        calc
          _ = (((q₂.2 : Euc 2) 0) ^ 2 + ((q₂.2 : Euc 2) 1) ^ 2) *
              (((v.2 : Euc 2) 0) ^ 2 + ((v.2 : Euc 2) 1) ^ 2) := by
                dsimp only [a₂, b₂]
                ring
          _ = 1 := by rw [hq2sq, hv2sq, mul_one]
      have hb_eq : b₁ = b₂ := hc2
      have ha_eq : a₁ = a₂ := by
        apply (sq_eq_sq₀ ha₁_pos.le ha₂_pos.le).mp
        rw [hb_eq] at hpyth1
        linarith only [hpyth1, hpyth2]
      apply Subtype.ext
      ext i; fin_cases i
      · have h1 : (q₁.2 : Euc 2) 0 = a₁ * (v.2 : Euc 2) 0 - b₁ * (v.2 : Euc 2) 1 := by
          calc
            _ = (q₁.2 : Euc 2) 0 * (((v.2 : Euc 2) 0) ^ 2 + ((v.2 : Euc 2) 1) ^ 2) := by
              rw [hv2sq, mul_one]
            _ = _ := by
              dsimp only [a₁, b₁]
              ring
        have h2 : (q₂.2 : Euc 2) 0 = a₂ * (v.2 : Euc 2) 0 - b₂ * (v.2 : Euc 2) 1 := by
          calc
            _ = (q₂.2 : Euc 2) 0 * (((v.2 : Euc 2) 0) ^ 2 + ((v.2 : Euc 2) 1) ^ 2) := by
              rw [hv2sq, mul_one]
            _ = _ := by
              dsimp only [a₂, b₂]
              ring
        change (q₁.2 : Euc 2) 0 = (q₂.2 : Euc 2) 0
        rw [h1, h2, ha_eq, hb_eq]
      · have h1 : (q₁.2 : Euc 2) 1 = a₁ * (v.2 : Euc 2) 1 + b₁ * (v.2 : Euc 2) 0 := by
          calc
            _ = (q₁.2 : Euc 2) 1 * (((v.2 : Euc 2) 0) ^ 2 + ((v.2 : Euc 2) 1) ^ 2) := by
              rw [hv2sq, mul_one]
            _ = _ := by
              dsimp only [a₁, b₁]
              ring
        have h2 : (q₂.2 : Euc 2) 1 = a₂ * (v.2 : Euc 2) 1 + b₂ * (v.2 : Euc 2) 0 := by
          calc
            _ = (q₂.2 : Euc 2) 1 * (((v.2 : Euc 2) 0) ^ 2 + ((v.2 : Euc 2) 1) ^ 2) := by
              rw [hv2sq, mul_one]
            _ = _ := by
              dsimp only [a₂, b₂]
              ring
        change (q₁.2 : Euc 2) 1 = (q₂.2 : Euc 2) 1
        rw [h1, h2, ha_eq, hb_eq]
    have hq_eq : q₁ = q₂ := Prod.ext hq1_eq hq2_eq
    have hφ_eq : φ ⟨x₁, hx₁⟩ = φ ⟨x₂, hx₂⟩ :=
      congrArg Subtype.val (eH.symm.injective hq_eq)
    exact congrArg Subtype.val (hφ_inj hφ_eq)
  have hOpenImg : IsOpen (g '' U) :=
    invariance_of_domain_open_map g U Metric.isOpen_ball hg_cont hg_inj
  have h0U : (0 : Euc 3) ∈ U := Metric.mem_ball_self hρ_pos
  have hφ0 : φ ⟨0, h0U⟩ = u := by
    apply Prod.ext
    · apply Subtype.ext
      change (u.1 : Euc 2) + mkEuc2 ((0 : Euc 3) 0) ((0 : Euc 3) 1) = (u.1 : Euc 2)
      have hz : mkEuc2 ((0 : Euc 3) 0) ((0 : Euc 3) 1) = 0 := by
        ext i; fin_cases i <;> rfl
      rw [hz, add_zero]
    · apply Subtype.ext
      change Real.cos ((0 : Euc 3) 2) • (u.2 : Euc 2) +
          Real.sin ((0 : Euc 3) 2) • rot90Euc2 (u.2 : Euc 2) = (u.2 : Euc 2)
      have hz : (0 : Euc 3) 2 = 0 := rfl
      rw [hz, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
  have hg0 : g 0 = mkEuc3 ((v.1 : Euc 2) 0) ((v.1 : Euc 2) 1) 0 := by
    dsimp only [g]
    rw [dite_eq_left h0U]
    have hq0 : eH.symm ⟨φ ⟨0, h0U⟩, hφ_mem_range ⟨0, h0U⟩⟩ = v := by
      have hsub : (⟨φ ⟨0, h0U⟩, hφ_mem_range ⟨0, h0U⟩⟩ : Set.range e.toFun) = eH v :=
        Subtype.ext hφ0
      rw [hsub, eH.symm_apply_apply]
    rw [hq0]
    congr 1; ring
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hOpenImg (g 0) ⟨0, h0U, rfl⟩
  let z : Euc 3 := mkEuc3 ((1 + δ / 2) * (v.1 : Euc 2) 0) ((1 + δ / 2) * (v.1 : Euc 2) 1) 0
  have hv1sq : ((v.1 : Euc 2) 0) ^ 2 + ((v.1 : Euc 2) 1) ^ 2 = 1 := by
    rw [← euc2_norm_sq, hv1_norm, one_pow]
  have hz_ball : z ∈ Metric.ball (g 0) δ := by
    rw [Metric.mem_ball, dist_eq_norm, hg0]
    have hsq : ‖z - mkEuc3 ((v.1 : Euc 2) 0) ((v.1 : Euc 2) 1) 0‖ ^ 2 = (δ / 2) ^ 2 := by
      rw [euc3_norm_sq]
      simp only [PiLp.sub_apply, z, mkEuc3_apply_0, mkEuc3_apply_1, mkEuc3_apply_2, sub_self,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      calc
        _ = (δ / 2) ^ 2 * (((v.1 : Euc 2) 0) ^ 2 + ((v.1 : Euc 2) 1) ^ 2) := by ring
        _ = _ := by rw [hv1sq, mul_one]
    have hnorm : ‖z - mkEuc3 ((v.1 : Euc 2) 0) ((v.1 : Euc 2) 1) 0‖ = δ / 2 :=
      (sq_eq_sq₀ (norm_nonneg _) (half_pos hδ_pos).le).mp hsq
    linarith
  rcases hball hz_ball with ⟨x, hxU, hgx⟩
  dsimp only [g] at hgx
  rw [dite_eq_left hxU] at hgx
  set q := eH.symm ⟨φ ⟨x, hxU⟩, hφ_mem_range ⟨x, hxU⟩⟩
  have hq1_le : ((q.1 : Euc 2) 0) ^ 2 + ((q.1 : Euc 2) 1) ^ 2 ≤ 1 := by
    rw [← euc2_norm_sq]
    have hn : ‖(q.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp q.1.2
    nlinarith [norm_nonneg (q.1 : Euc 2)]
  have h0 : (q.1 : Euc 2) 0 = (1 + δ / 2) * (v.1 : Euc 2) 0 := congrArg (fun w : Euc 3 => w 0) hgx
  have h1 : (q.1 : Euc 2) 1 = (1 + δ / 2) * (v.1 : Euc 2) 1 := congrArg (fun w : Euc 3 => w 1) hgx
  rw [h0, h1] at hq1_le
  have hge : (1 + δ / 2) ^ 2 ≤ 1 := by
    calc
      _ = ((1 + δ / 2) * (v.1 : Euc 2) 0) ^ 2 +
          ((1 + δ / 2) * (v.1 : Euc 2) 1) ^ 2 := by
            rw [mul_pow, mul_pow, ← mul_add, hv1sq, mul_one]
      _ ≤ _ := hq1_le
  nlinarith only [hge, hδ_pos, sq_nonneg δ]

/-- Any two `SolidTorusEmb`s into `intSolidTorus` with the same range have identical images of
`intSolidTorus` and identical images of `solidTorusBoundary`. -/
lemma solidTorusEmb_boundary_eq_of_range_eq (e₁ e₂ : SolidTorusEmb)
    (hsub₁ : Set.range e₁.toFun ⊆ intSolidTorus)
    (hEq : Set.range e₁.toFun = Set.range e₂.toFun) :
    e₁.toFun '' solidTorusBoundary = e₂.toFun '' solidTorusBoundary := by
  have hint_eq : ∀ e : SolidTorusEmb, Set.range e.toFun ⊆ intSolidTorus →
      e.toFun '' intSolidTorus = interior (Set.range e.toFun) := fun e hsub => by
    apply Subset.antisymm
    · exact interior_maximal (Set.image_subset_range _ _) e.isOpen_image_int
    · intro y hyInt
      rcases interior_subset hyInt with ⟨u, rfl⟩
      by_cases hu : u ∈ intSolidTorus
      · exact ⟨u, hu, rfl⟩
      · exact (Set.disjoint_left.mp (solidTorusEmb_boundary_disjoint_interior e hsub)
          ⟨u, mem_solidTorusBoundary_iff_not_int.mpr hu, rfl⟩ hyInt).elim
  have hbdry_eq : ∀ e : SolidTorusEmb, Set.range e.toFun ⊆ intSolidTorus →
      e.toFun '' solidTorusBoundary = Set.range e.toFun \ interior (Set.range e.toFun) := fun e hsub => by
    rw [← hint_eq e hsub]
    ext y
    constructor
    · rintro ⟨u, huB, rfl⟩
      refine ⟨⟨u, rfl⟩, ?_⟩
      rintro ⟨u', hu'I, hEq'⟩
      exact mem_solidTorusBoundary_iff_not_int.mp huB ((e.injective hEq') ▸ hu'I)
    · rintro ⟨⟨u, rfl⟩, hnot⟩
      refine ⟨u, mem_solidTorusBoundary_iff_not_int.mpr (fun huI => hnot ⟨u, huI, rfl⟩), rfl⟩
  rw [hbdry_eq e₁ hsub₁, hbdry_eq e₂ (hEq ▸ hsub₁), hEq]

/-! ### 1.2 Shifted Bing–Whitehead Boundary Isotopy on a Stage-`d` Solid Torus -/

private lemma ramifiedBWSpec_boundary_disjoint_stageUnion_succ (spec : RamifiedBWSpec)
    {d : ℕ} {p : List ℕ} (hp : p ∈ spec.paths d) :
    Disjoint ((spec.emb p).toFun '' solidTorusBoundary)
      (spec.definingSequence.stageUnion (d + 1)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, huB, rfl⟩ hmem
  rcases (spec.definingSequence.mem_stageUnion_iff).mp hmem with ⟨T, hT, hxT⟩
  rcases Finset.mem_image.mp hT with ⟨q, hq, rfl⟩
  rcases (spec.mem_paths_succ_iff d q).mp (List.mem_toFinset.mp hq) with ⟨par, hpar, c, hc, rfl⟩
  have hx_par : (spec.emb p).toFun u ∈ Set.range (spec.emb par).toFun :=
    spec.range_emb_cons_subset hc hxT
  have hpeq : p = par := by
    by_contra hne
    exact Set.disjoint_left.mp (spec.disjoint_range_emb hp hpar hne) ⟨u, rfl⟩ hx_par
  subst hpeq
  rw [spec.emb_cons_toFun hc] at hxT
  rcases hxT with ⟨y, hyEq⟩
  have hu_eq : (spec.childEmb p c).toFun y = u := (spec.emb p).injective hyEq
  have hint : u ∈ intSolidTorus := hu_eq ▸ spec.childEmb_range_subset_int p c hc ⟨y, rfl⟩
  exact mem_solidTorusBoundary_iff_not_int.mp huB hint

/-- A staged shrinking of a solid-torus defining sequence, in the form of Scholium 8.13. -/
def BWScholiumShrinking (DS : DefiningSequence SolidTorus) : Prop :=
    ∃ (h : ℕ → SolidTorus ≃ₜ SolidTorus) (G_inf : C(SolidTorus, SolidTorus))
      (e : DS.decomp.QuotSpace ≃ₜ SolidTorus),
      (∀ n : ℕ,
        IsotopicToIdPreserving
          ((DS.stage (1 + n)).image (fun T => seqComp h n '' T)) (h n)) ∧
      Filter.Tendsto
        (fun n : ℕ => (⟨seqComp h n, (seqComp h n).continuous⟩ : C(SolidTorus, SolidTorus)))
        Filter.atTop (nhds G_inf) ∧
      Function.Surjective G_inf ∧
      (∀ x ∈ (DS.stageUnion 1)ᶜ, G_inf x = x) ∧
      (∀ x ∈ solidTorusBoundary, G_inf x = x) ∧
      (∀ x y : SolidTorus, G_inf x = G_inf y ↔ DS.decomp.rel x y) ∧
      (∀ x : SolidTorus, e (DS.decomp.proj x) = G_inf x) ∧
      (∀ Δ ∈ DS.decomp.elements, ∃ y : SolidTorus, G_inf '' Δ = {y})

/-- Restrict and conjugate the staged shrinking on a stage torus. Its boundary must
lie outside the union of the next stage. -/
theorem shiftedBWBoundaryIsotopy_of_scholium
    (DS : DefiningSequence SolidTorus) (hsch : BWScholiumShrinking DS)
    {d : ℕ} (e_tr : SolidTorusEmb)
    (hT_stage : Set.range e_tr.toFun ∈ DS.stage d)
    (hbdry_disj : Disjoint (e_tr.toFun '' solidTorusBoundary) (DS.stageUnion (d + 1))) :
    ∃ (K : ℕ → I → (SolidTorus ≃ₜ SolidTorus)) (G_T : SolidTorus → SolidTorus),
      (∀ m, Continuous (fun z : I × SolidTorus => K m z.1 z.2)) ∧
      (∀ m, K m 0 = Homeomorph.refl SolidTorus) ∧
      (∀ m s, ∀ u ∈ solidTorusBoundary, K m s u = u) ∧
      (∀ u ∈ solidTorusBoundary, G_T u = u) ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ s : I, ∀ u : SolidTorus,
        dist (K m s (partialComp K m u)) (G_T u) < ε) ∧
      (∀ u₁ u₂ : SolidTorus,
        G_T u₁ = G_T u₂ ↔ DS.decomp.rel (e_tr.toFun u₁) (e_tr.toFun u₂)) := by
  classical
  let h : ℕ → SolidTorus ≃ₜ SolidTorus := hsch.choose
  let G_ST : C(SolidTorus, SolidTorus) := hsch.choose_spec.choose
  let e_ST : DS.decomp.QuotSpace ≃ₜ SolidTorus :=
    hsch.choose_spec.choose_spec.choose
  have hspec := hsch.choose_spec.choose_spec.choose_spec
  have hisot : ∀ n : ℕ,
      IsotopicToIdPreserving
        ((DS.stage (1 + n)).image (fun T => seqComp h n '' T)) (h n) :=
    hspec.1
  have htend : Filter.Tendsto
      (fun n : ℕ => (⟨seqComp h n, (seqComp h n).continuous⟩ : C(SolidTorus, SolidTorus)))
      Filter.atTop (nhds G_ST) := hspec.2.1
  have hfib_ST : ∀ x y : SolidTorus, G_ST x = G_ST y ↔ DS.decomp.rel x y :=
    hspec.2.2.2.2.2.1
  have hfac : ∀ x : SolidTorus, e_ST (DS.decomp.proj x) = G_ST x :=
    hspec.2.2.2.2.2.2.1
  let H_ST : ℕ → I → SolidTorus ≃ₜ SolidTorus := fun n => (hisot n).choose
  have hHST_cont : ∀ n, Continuous (fun z : I × SolidTorus => H_ST n z.1 z.2) :=
    fun n => (hisot n).choose_spec.1
  have hHST_0 : ∀ n, H_ST n 0 = Homeomorph.refl SolidTorus :=
    fun n => (hisot n).choose_spec.2.1
  have hHST_1 : ∀ n, H_ST n 1 = h n :=
    fun n => (hisot n).choose_spec.2.2.1
  have hHST_pres : ∀ n s,
      PreservesCollection ((DS.stage (1 + n)).image (fun T => seqComp h n '' T)) (H_ST n s) :=
    fun n s => (hisot n).choose_spec.2.2.2 s
  let T : Set SolidTorus := Set.range e_tr.toFun
  let f₀ : SolidTorus ≃ₜ SolidTorus := seqComp h d
  -- For every `m : ℕ`, `seqComp h (d + m) '' T = f₀ '' T` and `H_ST (d + m) s` preserves `f₀ '' T`.
  have hpres_d : ∀ m : ℕ,
      (∀ S ∈ DS.stage d, seqComp h (d + m) '' S = f₀ '' S) ∧
      (∀ s : I, PreservesCollection ((DS.stage d).image (fun S => f₀ '' S)) (H_ST (d + m) s)) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun S _ => by simp [f₀], fun s => ?_⟩
      simpa [f₀] using (hHST_pres d s).mono_stage DS (Nat.le_add_left d 1) f₀
    | succ m ih =>
      have himg_eq : (DS.stage d).image (fun S => seqComp h (d + m) '' S) =
          (DS.stage d).image (fun S => f₀ '' S) := by
        ext U
        simp only [Finset.mem_image]
        exact ⟨fun ⟨S, hS, hEq⟩ => ⟨S, hS, ih.1 S hS ▸ hEq⟩,
          fun ⟨S, hS, hEq⟩ => ⟨S, hS, (ih.1 S hS).symm ▸ hEq⟩⟩
      have hdisj_f0 : (((DS.stage d).image (fun S => f₀ '' S) : Finset (Set SolidTorus)) :
          Set (Set SolidTorus)).PairwiseDisjoint id := by
        rintro _ h1 _ h2 hne
        rcases Finset.mem_image.mp (Finset.mem_coe.mp h1) with ⟨S₁, hS₁, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp h2) with ⟨S₂, hS₂, rfl⟩
        have hSne : S₁ ≠ S₂ := fun h => hne (by rw [h])
        exact Set.disjoint_image_of_injective f₀.injective (DS.pairwiseDisjoint d hS₁ hS₂ hSne)
      have hstep : ∀ S ∈ DS.stage d, seqComp h (d + (m + 1)) '' S = f₀ '' S := fun S hS => by
        have hcomp : seqComp h (d + (m + 1)) = (seqComp h (d + m)).trans (h (d + m)) := rfl
        rw [hcomp]
        change (h (d + m) ∘ seqComp h (d + m)) '' S = _
        rw [Set.image_comp, ih.1 S hS, ← hHST_1 (d + m)]
        exact (ih.2 1).image_eq hdisj_f0 (Finset.mem_image_of_mem _ hS)
      refine ⟨hstep, fun s => ?_⟩
      have hmono := (hHST_pres (d + (m + 1)) s).mono_stage DS (by omega : d ≤ 1 + (d + (m + 1)))
        (seqComp h (d + (m + 1)))
      have himg_eq' : (DS.stage d).image (fun S => seqComp h (d + (m + 1)) '' S) =
          (DS.stage d).image (fun S => f₀ '' S) := by
        ext U
        simp only [Finset.mem_image]
        exact ⟨fun ⟨S, hS, hEq⟩ => ⟨S, hS, hstep S hS ▸ hEq⟩,
          fun ⟨S, hS, hEq⟩ => ⟨S, hS, (hstep S hS).symm ▸ hEq⟩⟩
      rwa [himg_eq'] at hmono
  have hT_img_eq : ∀ m : ℕ, seqComp h (d + m) '' T = f₀ '' T := fun m => (hpres_d m).1 T hT_stage
  have hdisj_f0 : (((DS.stage d).image (fun S => f₀ '' S) : Finset (Set SolidTorus)) :
      Set (Set SolidTorus)).PairwiseDisjoint id := by
    rintro _ h1 _ h2 hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp h1) with ⟨S₁, hS₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp h2) with ⟨S₂, hS₂, rfl⟩
    have hSne : S₁ ≠ S₂ := fun h => hne (by rw [h])
    exact Set.disjoint_image_of_injective f₀.injective (DS.pairwiseDisjoint d hS₁ hS₂ hSne)
  -- `G_ST '' T ⊆ f₀ '' T` (closed limit of `seqComp h (d + m) '' T = f₀ '' T`).
  have hGST_mem : ∀ u : SolidTorus, G_ST (e_tr.toFun u) ∈ f₀ '' T := fun u => by
    have hcl : IsClosed (f₀ '' T) := (f₀.isClosedMap _ e_tr.isCompact_range.isClosed)
    have htend_u : Tendsto (fun m : ℕ => seqComp h (d + m) (e_tr.toFun u)) atTop (𝓝 (G_ST (e_tr.toFun u))) := by
      have h1 : Tendsto (fun n : ℕ => seqComp h n (e_tr.toFun u)) atTop (𝓝 (G_ST (e_tr.toFun u))) :=
        (continuous_eval_const (e_tr.toFun u)).continuousAt.tendsto.comp htend
      exact h1.comp (show Tendsto (fun m : ℕ => d + m) atTop atTop by
          simpa only [Nat.add_comm d] using Filter.tendsto_add_atTop_nat d)
    exact hcl.mem_of_tendsto htend_u (Filter.Eventually.of_forall fun m =>
      (hT_img_eq m) ▸ ⟨e_tr.toFun u, ⟨u, rfl⟩, rfl⟩)
  -- Boundary points of `e_tr` lie outside `DS.stageUnion (d + 1)`, hence are fixed by `H_ST (d + m) s` and `G_ST`!
  have hHST_fix_bdry : ∀ m s, ∀ u ∈ solidTorusBoundary,
      H_ST (d + m) s (f₀ (e_tr.toFun u)) = f₀ (e_tr.toFun u) := by
    intro m s u huB
    have hseq_eq : ∀ k : ℕ, seqComp h (d + k) (e_tr.toFun u) = f₀ (e_tr.toFun u) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk =>
        change h (d + k) (seqComp h (d + k) (e_tr.toFun u)) = f₀ (e_tr.toFun u)
        rw [ihk, ← hHST_1 (d + k)]
        apply (hHST_pres (d + k) 1).1
        intro S hS hmem
        rcases Finset.mem_image.mp hS with ⟨S', hS', rfl⟩
        rcases hmem with ⟨x, hxS', hxEq⟩
        rw [← ihk] at hxEq
        have hxu : x = e_tr.toFun u := (seqComp h (d + k)).injective hxEq
        obtain ⟨U, hU, hsubU⟩ := DS.exists_ancestor (by omega : d + 1 ≤ 1 + (d + k)) hS'
        exact Set.disjoint_left.mp hbdry_disj ⟨u, huB, rfl⟩
          ((DS.mem_stageUnion_iff).mpr ⟨U, hU, hsubU (hxu ▸ hxS')⟩)
    apply (hHST_pres (d + m) s).1
    intro S hS hmem
    rcases Finset.mem_image.mp hS with ⟨S', hS', rfl⟩
    rcases hmem with ⟨x, hxS', hxEq⟩
    rw [← hseq_eq m] at hxEq
    have hxu : x = e_tr.toFun u := (seqComp h (d + m)).injective hxEq
    obtain ⟨U, hU, hsubU⟩ := DS.exists_ancestor (by omega : d + 1 ≤ 1 + (d + m)) hS'
    exact Set.disjoint_left.mp hbdry_disj ⟨u, huB, rfl⟩
      ((DS.mem_stageUnion_iff).mpr ⟨U, hU, hsubU (hxu ▸ hxS')⟩)
  have hseq_fix_bdry : ∀ m, ∀ u ∈ solidTorusBoundary,
      seqComp h (d + m) (e_tr.toFun u) = f₀ (e_tr.toFun u) := fun m u huB => by
    induction m with
    | zero => rfl
    | succ m ihm =>
      change h (d + m) (seqComp h (d + m) (e_tr.toFun u)) = f₀ (e_tr.toFun u)
      rw [ihm, ← hHST_1 (d + m)]
      exact hHST_fix_bdry m 1 u huB
  have hGST_fix_bdry : ∀ u ∈ solidTorusBoundary, G_ST (e_tr.toFun u) = f₀ (e_tr.toFun u) := fun u huB => by
    have htend_u : Tendsto (fun m : ℕ => seqComp h (d + m) (e_tr.toFun u)) atTop (𝓝 (G_ST (e_tr.toFun u))) :=
      ((continuous_eval_const (e_tr.toFun u)).continuousAt.tendsto.comp htend).comp
        (show Tendsto (fun m : ℕ => d + m) atTop atTop by
          simpa only [Nat.add_comm d] using Filter.tendsto_add_atTop_nat d)
    have hconst : (fun m : ℕ => seqComp h (d + m) (e_tr.toFun u)) = fun _ => f₀ (e_tr.toFun u) :=
      funext fun m => hseq_fix_bdry m u huB
    rw [hconst] at htend_u
    exact tendsto_nhds_unique htend_u tendsto_const_nhds
  -- Homeomorphism `φ_T : SolidTorus ≃ₜ (f₀ '' T)`.
  let φ_T : SolidTorus ≃ₜ (f₀ '' T : Set SolidTorus) :=
    ((f₀.isEmbedding.comp (e_tr.continuous_toFun.isClosedEmbedding e_tr.injective).isEmbedding).toHomeomorph).trans
      (Homeomorph.setCongr (by
        change Set.range (f₀ ∘ e_tr.toFun) = f₀ '' Set.range e_tr.toFun
        exact Set.range_comp _ _))
  have hφ_T_apply : ∀ u : SolidTorus, (φ_T u).1 = f₀ (e_tr.toFun u) := fun _ => rfl
  have hH_maps : ∀ m s (x : (f₀ '' T : Set SolidTorus)), H_ST (d + m) s x.1 ∈ f₀ '' T := fun m s x =>
    (hpres_d m).2 s |>.2 (f₀ '' T) (Finset.mem_image_of_mem _ hT_stage) x.1 x.2
  have hH_symm_maps : ∀ m s (x : (f₀ '' T : Set SolidTorus)), (H_ST (d + m) s).symm x.1 ∈ f₀ '' T := fun m s x =>
    ((hpres_d m).2 s).symm hdisj_f0 |>.2 (f₀ '' T) (Finset.mem_image_of_mem _ hT_stage) x.1 x.2
  let K : ℕ → I → (SolidTorus ≃ₜ SolidTorus) := fun m s =>
    { toFun := fun u => φ_T.symm ⟨H_ST (d + m) s (φ_T u).1, hH_maps m s (φ_T u)⟩
      invFun := fun u => φ_T.symm ⟨(H_ST (d + m) s).symm (φ_T u).1, hH_symm_maps m s (φ_T u)⟩
      left_inv := fun u => by
        simp only [φ_T.apply_symm_apply, Homeomorph.symm_apply_apply, φ_T.symm_apply_apply]
      right_inv := fun u => by
        simp only [φ_T.apply_symm_apply, Homeomorph.apply_symm_apply, φ_T.symm_apply_apply]
      continuous_toFun := φ_T.symm.continuous.comp
        (((H_ST (d + m) s).continuous.comp (continuous_subtype_val.comp φ_T.continuous)).subtype_mk _)
      continuous_invFun := φ_T.symm.continuous.comp
        (((H_ST (d + m) s).symm.continuous.comp (continuous_subtype_val.comp φ_T.continuous)).subtype_mk _) }
  let G_T : SolidTorus → SolidTorus := fun u => φ_T.symm ⟨G_ST (e_tr.toFun u), hGST_mem u⟩
  have hK_apply : ∀ m s u, (φ_T (K m s u)).1 = H_ST (d + m) s (φ_T u).1 := fun m s u =>
    congrArg Subtype.val (φ_T.apply_symm_apply _)
  have hPK_apply : ∀ m u, (φ_T (partialComp K m u)).1 = seqComp h (d + m) (e_tr.toFun u) := by
    intro m
    induction m with
    | zero => intro u; rfl
    | succ m ihm =>
      intro u
      change (φ_T (K m 1 (partialComp K m u))).1 = h (d + m) (seqComp h (d + m) (e_tr.toFun u))
      rw [hK_apply m 1 (partialComp K m u), ihm u, hHST_1 (d + m)]
  have hGT_apply : ∀ u, (φ_T (G_T u)).1 = G_ST (e_tr.toFun u) := fun u =>
    congrArg Subtype.val (φ_T.apply_symm_apply _)
  -- Uniform convergence `K m s (partialComp K m u) → G_T u`.
  have hK_conv : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ s : I, ∀ u : SolidTorus,
      dist (K m s (partialComp K m u)) (G_T u) < ε := by
    intro ε hε
    have : CompactSpace (f₀ '' T : Set SolidTorus) :=
      isCompact_iff_compactSpace.mp (e_tr.isCompact_range.image f₀.continuous)
    have huc : UniformContinuous φ_T.symm := CompactSpace.uniformContinuous_of_continuous φ_T.symm.continuous
    obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuous_iff.mp huc ε hε
    let mQ : MetricSpace DS.decomp.QuotSpace :=
      MetricSpace.induced e_ST e_ST.injective inferInstance
    have hmQ : mQ.toUniformSpace.toTopologicalSpace =
        (inferInstance : TopologicalSpace DS.decomp.QuotSpace) :=
      e_ST.isInducing.eq_induced.symm
    obtain ⟨N₁, hN₁⟩ := DS.exists_stage_diam_proj_lt mQ hmQ (by positivity : 0 < δ / 3)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp htend (δ / 3) (by positivity : 0 < δ / 3)
    refine ⟨max N₁ N₂, fun m hm s u => ?_⟩
    have hdist_sub : dist (φ_T (K m s (partialComp K m u))) (φ_T (G_T u)) < δ := by
      rw [Subtype.dist_eq, hK_apply m s (partialComp K m u), hPK_apply m u, hGT_apply u]
      have hk : max N₁ N₂ ≤ d + m := le_trans hm (Nat.le_add_left m d)
      have hseq_close : ∀ z : SolidTorus, dist (seqComp h (d + m) z) (G_ST z) < δ / 3 := fun z =>
        lt_of_le_of_lt
          (ContinuousMap.dist_apply_le_dist
            (f := (⟨seqComp h (d + m), (seqComp h (d + m)).continuous⟩ : C(SolidTorus, SolidTorus)))
            (g := G_ST) z)
          (hN₂ (d + m) (le_trans (le_max_right N₁ N₂) hk))
      by_cases hx : e_tr.toFun u ∈ DS.stageUnion (1 + (d + m))
      · rcases (DS.mem_stageUnion_iff).mp hx with ⟨S, hS, hxS⟩
        have hpres_mem : H_ST (d + m) s (seqComp h (d + m) (e_tr.toFun u)) ∈ seqComp h (d + m) '' S :=
          (hHST_pres (d + m) s).2 (seqComp h (d + m) '' S) (Finset.mem_image_of_mem _ hS) _
            ⟨e_tr.toFun u, hxS, rfl⟩
        rcases hpres_mem with ⟨y, hyS, hyEq⟩
        rw [← hyEq]
        obtain ⟨S₀, hS₀, hSS₀⟩ := DS.exists_ancestor (show N₁ ≤ 1 + (d + m) by
          have := le_trans (le_max_left N₁ N₂) hk
          omega) hS
        have hdistG : dist (G_ST y) (G_ST (e_tr.toFun u)) < δ / 3 := by
          let mQ' : MetricSpace DS.decomp.QuotSpace := mQ.replaceTopology hmQ.symm
          have hbd : @Bornology.IsBounded DS.decomp.QuotSpace mQ.toPseudoMetricSpace.toBornology
              (DS.decomp.proj '' S₀) := by
            let _ : MetricSpace DS.decomp.QuotSpace := mQ'
            have : CompactSpace DS.decomp.QuotSpace := DS.decomp.compactSpace_quotSpace
            exact Metric.isBounded_of_compactSpace
          have hle : @dist DS.decomp.QuotSpace mQ.toDist (DS.decomp.proj y) (DS.decomp.proj (e_tr.toFun u)) ≤
              @Metric.diam DS.decomp.QuotSpace mQ.toPseudoMetricSpace (DS.decomp.proj '' S₀) := by
            let _ : MetricSpace DS.decomp.QuotSpace := mQ
            exact Metric.dist_le_diam_of_mem hbd ⟨y, hSS₀ hyS, rfl⟩ ⟨e_tr.toFun u, hSS₀ hxS, rfl⟩
          have hdeq : dist (G_ST y) (G_ST (e_tr.toFun u)) =
              @dist DS.decomp.QuotSpace mQ.toDist (DS.decomp.proj y) (DS.decomp.proj (e_tr.toFun u)) := by
            rw [← hfac y, ← hfac (e_tr.toFun u)]; rfl
          rw [hdeq]; exact lt_of_le_of_lt hle (hN₁ S₀ hS₀)
        calc dist (seqComp h (d + m) y) (G_ST (e_tr.toFun u))
            ≤ dist (seqComp h (d + m) y) (G_ST y) + dist (G_ST y) (G_ST (e_tr.toFun u)) := dist_triangle _ _ _
          _ < δ / 3 + δ / 3 := add_lt_add (hseq_close y) hdistG
          _ < δ := by linarith
      · have hnot_mem : ∀ S ∈ (DS.stage (1 + (d + m))).image (fun U => seqComp h (d + m) '' U),
            seqComp h (d + m) (e_tr.toFun u) ∉ S := fun S hS hmemS => by
          rcases Finset.mem_image.mp hS with ⟨U, hU, rfl⟩
          rcases hmemS with ⟨y, hyU, hyEq⟩
          exact hx ((DS.mem_stageUnion_iff).mpr ⟨U, hU, ((seqComp h (d + m)).injective hyEq) ▸ hyU⟩)
        rw [(hHST_pres (d + m) s).1 (seqComp h (d + m) (e_tr.toFun u)) hnot_mem]
        exact lt_trans (hseq_close (e_tr.toFun u)) (by linarith)
    simpa [φ_T.symm_apply_apply] using hδ_uc hdist_sub
  refine ⟨K, G_T, ?_, ?_, ?_, ?_, hK_conv, ?_⟩
  · intro m
    exact φ_T.symm.continuous.comp
      (((hHST_cont (d + m)).comp (continuous_fst.prodMk
        (continuous_subtype_val.comp (φ_T.continuous.comp continuous_snd)))).subtype_mk _)
  · intro m
    apply Homeomorph.ext
    intro u
    change (φ_T.symm ⟨H_ST (d + m) 0 (φ_T u).1, _⟩) = u
    have h0 : H_ST (d + m) 0 (φ_T u).1 = (φ_T u).1 := by rw [hHST_0 (d + m)]; rfl
    have hsub : (⟨H_ST (d + m) 0 (φ_T u).1, hH_maps m 0 (φ_T u)⟩ : (f₀ '' T : Set SolidTorus)) = φ_T u :=
      Subtype.ext h0
    rw [hsub, φ_T.symm_apply_apply]
  · intro m s u huB
    apply φ_T.injective
    apply Subtype.ext
    rw [hK_apply m s u, hφ_T_apply u, hHST_fix_bdry m s u huB]
  · intro u huB
    apply φ_T.injective
    apply Subtype.ext
    rw [hGT_apply u, hφ_T_apply u, hGST_fix_bdry u huB]
  · intro u₁ u₂
    constructor
    · intro hEq
      have h1 : G_ST (e_tr.toFun u₁) = G_ST (e_tr.toFun u₂) := by
        rw [← hGT_apply u₁, ← hGT_apply u₂, hEq]
      exact (hfib_ST _ _).mp h1
    · intro hrel
      apply φ_T.injective
      apply Subtype.ext
      rw [hGT_apply u₁, hGT_apply u₂]
      exact (hfib_ST _ _).mpr hrel

/-! ### 1.3 Vertical-Collar Repositioning Homeomorphism on Each Carved 4-Ball -/

/-- Interior vertical collar `SolidTorus × I ↪ StandardHandleH` given by
`((z, ω), t) ↦ (z, (1 - t / 2) • ω)` (radius `∈ [1/2, 1]`). -/
def verticalHandleCollar (p : SolidTorus × I) : StandardHandleH :=
  (p.1.1,
    ⟨(1 - (p.2 : ℝ) / 2) • (p.1.2 : Euc 2), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [p.2.2.2]), mem_sphere_zero_iff_norm.mp p.1.2.2, mul_one]
      linarith [p.2.2.1]⟩)

lemma verticalHandleCollar_zero (u : SolidTorus) :
    verticalHandleCollar (u, 0) = solidTorusToHandle u := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (1 - (0 : ℝ) / 2) • (u.2 : Euc 2) = (u.2 : Euc 2)
    simp

lemma isEmbedding_verticalHandleCollar : Topology.IsEmbedding verticalHandleCollar := by
  have hcont : Continuous verticalHandleCollar := by
    refine Continuous.prodMk (continuous_fst.comp continuous_fst) (Continuous.subtype_mk ?_ _)
    exact (continuous_const.sub ((continuous_subtype_val.comp continuous_snd).div_const 2)).smul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
  have hinj : Function.Injective verticalHandleCollar := by
    rintro ⟨u₁, t₁⟩ ⟨u₂, t₂⟩ h
    have h1 : u₁.1 = u₂.1 := congrArg (Prod.fst : StandardHandleH → ClosedUnitBall 2) h
    have h2 : (1 - (t₁ : ℝ) / 2) • (u₁.2 : Euc 2) = (1 - (t₂ : ℝ) / 2) • (u₂.2 : Euc 2) :=
      congrArg (fun q : StandardHandleH => (q.2 : Euc 2)) h
    have hn1 : ‖(1 - (t₁ : ℝ) / 2) • (u₁.2 : Euc 2)‖ = 1 - (t₁ : ℝ) / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [t₁.2.2]),
        mem_sphere_zero_iff_norm.mp u₁.2.2, mul_one]
    have hn2 : ‖(1 - (t₂ : ℝ) / 2) • (u₂.2 : Euc 2)‖ = 1 - (t₂ : ℝ) / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [t₂.2.2]),
        mem_sphere_zero_iff_norm.mp u₂.2.2, mul_one]
    have ht : t₁ = t₂ := by
      apply Subtype.ext
      have := congrArg norm h2
      rw [hn1, hn2] at this
      linarith
    subst ht
    have hpos : (1 - (t₁ : ℝ) / 2) ≠ 0 := by linarith [t₁.2.2]
    have hu2 : u₁.2 = u₂.2 := Subtype.ext (smul_right_injective (Euc 2) hpos h2)
    exact Prod.ext (Prod.ext h1 hu2) rfl
  exact (hcont.isClosedEmbedding hinj).isEmbedding

lemma isOpen_verticalHandleCollar_open :
    IsOpen (verticalHandleCollar '' (Set.univ ×ˢ {t : I | (t : ℝ) < 1})) := by
  have hEq : verticalHandleCollar '' (Set.univ ×ˢ {t : I | (t : ℝ) < 1}) =
      {q : StandardHandleH | (1 / 2 : ℝ) < ‖(q.2 : Euc 2)‖} := by
    ext q
    constructor
    · rintro ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩
      have ht' : (t : ℝ) < 1 := ht
      change (1 / 2 : ℝ) < ‖(1 - (t : ℝ) / 2) • (u.2 : Euc 2)‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [t.2.2]),
        mem_sphere_zero_iff_norm.mp u.2.2, mul_one]
      linarith
    · intro hq
      have hq' : (1 / 2 : ℝ) < ‖(q.2 : Euc 2)‖ := hq
      have hpos : 0 < ‖(q.2 : Euc 2)‖ := lt_trans (by norm_num) hq'
      have hle : ‖(q.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp q.2.2
      let u₂ : UnitSphere 2 := ⟨(‖(q.2 : Euc 2)‖⁻¹ • (q.2 : Euc 2)), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']⟩
      let t : I := ⟨2 * (1 - ‖(q.2 : Euc 2)‖), ⟨by linarith, by linarith⟩⟩
      refine ⟨((q.1, u₂), t), ⟨Set.mem_univ _, by change 2 * (1 - ‖(q.2 : Euc 2)‖) < 1; linarith⟩,
        Prod.ext rfl (Subtype.ext ?_)⟩
      change (1 - 2 * (1 - ‖(q.2 : Euc 2)‖) / 2) • (‖(q.2 : Euc 2)‖⁻¹ • (q.2 : Euc 2)) = (q.2 : Euc 2)
      have h1 : 1 - 2 * (1 - ‖(q.2 : Euc 2)‖) / 2 = ‖(q.2 : Euc 2)‖ := by ring
      rw [h1, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  rw [hEq]
  exact isOpen_lt continuous_const (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))

/-- Properties of `collarRepositionMap` specialized to any interior collar and uniformly convergent
boundary isotopy sequence. -/
theorem collarRepositionMap_basic_props
    {X Bdy : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Bdy] [CompactSpace Bdy]
    (c : Bdy × I → X) (hc_emb : Topology.IsEmbedding c)
    (hc_open : IsOpen (c '' (Set.univ ×ˢ {t : I | (t : ℝ) < 1})))
    (H : ℕ → I → (Bdy ≃ₜ Bdy))
    (hH_cont : ∀ k, Continuous (fun p : I × Bdy => H k p.1 p.2))
    (hH0 : ∀ k, H k 0 = Homeomorph.refl Bdy)
    (G_inf : Bdy → Bdy)
    (hconv : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ s : I, ∀ y : Bdy,
      dist (H k s (partialComp H k y)) (G_inf y) < ε) :
    let Ψ := collarRepositionMap c H G_inf
    Continuous Ψ ∧
    Function.Surjective Ψ ∧
    (∀ p : Bdy × I, Ψ (c p) = c (taperedCollarMap H G_inf p)) ∧
    (∀ x ∉ c '' (Set.univ ×ˢ {t : I | (t : ℝ) < 1}), Ψ x = x) ∧
    (∀ x₁ x₂ : X, Ψ x₁ = Ψ x₂ ↔
      x₁ = x₂ ∨ ∃ y₁ y₂ : Bdy, x₁ = c (y₁, 0) ∧ x₂ = c (y₂, 0) ∧ G_inf y₁ = G_inf y₂) := by
  classical
  intro Ψ
  obtain ⟨-, hG_surj⟩ := continuous_and_surjective_of_tapered_conv H hH0 G_inf hconv
  have hΦ_cont : Continuous (taperedCollarMap H G_inf) :=
    continuous_taperedCollarMap H hH_cont hH0 G_inf hconv
  have hΨ_on : ∀ p : Bdy × I, Ψ (c p) = c (taperedCollarMap H G_inf p) := fun p => by
    dsimp only [Ψ, collarRepositionMap]
    rw [dite_eq_left ⟨p, rfl⟩]
    have hch : (⟨p, rfl⟩ : c p ∈ Set.range c).choose = p :=
      hc_emb.injective (⟨p, rfl⟩ : c p ∈ Set.range c).choose_spec
    rw [hch]
  have hΨ_out : ∀ x ∉ c '' (Set.univ ×ˢ {t : I | (t : ℝ) < 1}), Ψ x = x := fun x hx => by
    by_cases hrc : x ∈ Set.range c
    · rcases hrc with ⟨⟨y, t⟩, rfl⟩
      have ht1 : t = 1 := by
        apply Subtype.ext; by_contra hne
        exact hx ⟨(y, t), ⟨Set.mem_univ _, lt_of_le_of_ne t.2.2 hne⟩, rfl⟩
      subst ht1
      rw [hΨ_on, taperedCollarMap_at_one H hH0 G_inf y]
    · dsimp only [Ψ, collarRepositionMap]; rw [dite_eq_right hrc]
  have hΨ_cont : Continuous Ψ := by
    let e_c : (Bdy × I) ≃ₜ Set.range c := hc_emb.toHomeomorph
    have hclosed₁ : IsClosed (Set.range c) := (isCompact_range hc_emb.continuous).isClosed
    have hclosed₂ : IsClosed (c '' (Set.univ ×ˢ {t : I | (t : ℝ) < 1}))ᶜ := hc_open.isClosed_compl
    have hcov : Set.range c ∪ (c '' (Set.univ ×ˢ {t : I | (t : ℝ) < 1}))ᶜ = Set.univ := by
      ext x; simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
      by_cases hx : x ∈ c '' (Set.univ ×ˢ {t : I | (t : ℝ) < 1})
      · exact Or.inl (Set.image_subset_range _ _ hx)
      · exact Or.inr hx
    have hcont₁ : ContinuousOn Ψ (Set.range c) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq : (Set.range c).domRestrict Ψ = fun x => c (taperedCollarMap H G_inf (e_c.symm x)) := by
        ext x
        have hx : c (e_c.symm x) = x.1 := congrArg Subtype.val (e_c.apply_symm_apply x)
        change Ψ x.1 = _
        rw [← hx, hΨ_on]
      rw [hEq]; exact hc_emb.continuous.comp (hΦ_cont.comp e_c.symm.continuous)
    have hcont₂ : ContinuousOn Ψ (c '' (Set.univ ×ˢ {t : I | (t : ℝ) < 1}))ᶜ :=
      continuousOn_id.congr fun x hx => hΨ_out x hx
    rw [← continuousOn_univ, ← hcov]
    exact hcont₁.union_of_isClosed hcont₂ hclosed₁ hclosed₂
  have hΨ_surj : Function.Surjective Ψ := fun x => by
    by_cases hrc : x ∈ Set.range c
    · rcases hrc with ⟨⟨z, t⟩, rfl⟩
      by_cases ht0 : (t : ℝ) = 0
      · have ht_eq : t = 0 := Subtype.ext ht0
        subst ht_eq
        obtain ⟨y, rfl⟩ := hG_surj z
        exact ⟨c (y, 0), by rw [hΨ_on, taperedCollarMap_at_zero]⟩
      · let k := slabIdx (t : ℝ)
        let s := slabParam k (t : ℝ)
        let y : Bdy := (partialComp H k).symm ((H k s).symm z)
        refine ⟨c (y, t), ?_⟩
        rw [hΨ_on]; unfold taperedCollarMap; rw [ite_eq_right ht0]; simp [k, s, y]
    · exact ⟨x, by dsimp only [Ψ, collarRepositionMap]; rw [dite_eq_right hrc]⟩
  have hΨ_iff : ∀ x₁ x₂ : X, Ψ x₁ = Ψ x₂ ↔
      x₁ = x₂ ∨ ∃ y₁ y₂ : Bdy, x₁ = c (y₁, 0) ∧ x₂ = c (y₂, 0) ∧ G_inf y₁ = G_inf y₂ := by
    intro x₁ x₂
    constructor
    · intro hEq
      by_cases h1 : x₁ ∈ Set.range c <;> by_cases h2 : x₂ ∈ Set.range c
      · rcases h1 with ⟨⟨y₁, t₁⟩, rfl⟩
        rcases h2 with ⟨⟨y₂, t₂⟩, rfl⟩
        rw [hΨ_on, hΨ_on] at hEq
        have htap := hc_emb.injective hEq
        have ht : t₁ = t₂ := by
          have := congrArg Prod.snd htap; simpa [taperedCollarMap_snd] using this
        subst ht
        by_cases ht0 : (t₁ : ℝ) = 0
        · have ht_eq : t₁ = 0 := Subtype.ext ht0
          subst ht_eq
          rw [taperedCollarMap_at_zero, taperedCollarMap_at_zero] at htap
          exact Or.inr ⟨y₁, y₂, rfl, rfl, congrArg Prod.fst htap⟩
        · unfold taperedCollarMap at htap
          rw [ite_eq_right ht0, ite_eq_right ht0] at htap
          have hy : y₁ = y₂ :=
            (partialComp H (slabIdx (t₁ : ℝ))).injective
              ((H (slabIdx (t₁ : ℝ)) (slabParam (slabIdx (t₁ : ℝ)) (t₁ : ℝ))).injective
                (congrArg Prod.fst htap))
          subst hy; exact Or.inl rfl
      · rcases h1 with ⟨p₁, rfl⟩
        rw [hΨ_on] at hEq
        dsimp only [Ψ, collarRepositionMap] at hEq
        rw [dite_eq_right h2] at hEq
        exact (h2 ⟨taperedCollarMap H G_inf p₁, hEq⟩).elim
      · rcases h2 with ⟨p₂, rfl⟩
        rw [hΨ_on] at hEq
        dsimp only [Ψ, collarRepositionMap] at hEq
        rw [dite_eq_right h1] at hEq
        exact (h1 ⟨taperedCollarMap H G_inf p₂, hEq.symm⟩).elim
      · dsimp only [Ψ, collarRepositionMap] at hEq
        rw [dite_eq_right h1, dite_eq_right h2] at hEq
        exact Or.inl hEq
    · rintro (rfl | ⟨y₁, y₂, rfl, rfl, hG⟩)
      · rfl
      · rw [hΨ_on, hΨ_on, taperedCollarMap_at_zero, taperedCollarMap_at_zero, hG]
  exact ⟨hΨ_cont, hΨ_surj, hΨ_on, hΨ_out, hΨ_iff⟩

private lemma norm_standardBall4Collar (p : UnitSphere 4 × I) :
    ‖(standardBall4Collar p : Euc 4)‖ = 1 - (p.2 : ℝ) / 2 := by
  change ‖(1 - (p.2 : ℝ) / 2) • p.1.1‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [p.2.2.2]), norm_unitSphere, mul_one]

private lemma norm_collarRepositionMap_standardBall4Collar
    (H : ℕ → I → (UnitSphere 4 ≃ₜ UnitSphere 4)) (G : UnitSphere 4 → UnitSphere 4)
    (hon : ∀ p : UnitSphere 4 × I, collarRepositionMap standardBall4Collar H G (standardBall4Collar p) =
      standardBall4Collar (taperedCollarMap H G p))
    (hout : ∀ x ∉ standardBall4Collar '' (Set.univ ×ˢ {t : I | (t : ℝ) < 1}),
      collarRepositionMap standardBall4Collar H G x = x)
    (x : Ball4) :
    ‖((collarRepositionMap standardBall4Collar H G x : Ball4) : Euc 4)‖ = ‖(x : Euc 4)‖ := by
  by_cases hx : x ∈ Set.range standardBall4Collar
  · obtain ⟨p, rfl⟩ := hx
    rw [hon, norm_standardBall4Collar, norm_standardBall4Collar, taperedCollarMap_snd]
  · rw [hout x (fun h => hx (Set.image_subset_range _ _ h))]


/-- The carved stages and their decomposition data used by the collar construction. -/
structure SliceDiscCollarSequence where
  paths : ℕ → List (List ℕ)
  carvedSeq : (i : ℕ) → SliceDiscCarvedHandle4D {p : List ℕ // p ∈ (paths i).toFinset}
  parent : ∀ i, {p : List ℕ // p ∈ (paths (i + 1)).toFinset} →
    {p : List ℕ // p ∈ (paths i).toFinset}
  nextCarved_nested : ∀ i q,
    Set.range ((carvedSeq (i + 1)).ballEmb q) ⊆ (carvedSeq i).openCarve (parent i q)
  sliceLimitSet : Set StandardHandleH
  sliceLimitPath : ∀ {q : StandardHandleH}, q ∈ sliceLimitSet →
    (i : ℕ) → {p : List ℕ // p ∈ (paths i).toFinset}
  sliceLimitSet_eq : sliceLimitSet = ⋂ i, ⋃ p, Set.range ((carvedSeq i).ballEmb p)
  sliceLimitPath_mem_openCarve : ∀ {q} (hq : q ∈ sliceLimitSet) i,
    q ∈ (carvedSeq i).openCarve (sliceLimitPath hq i)
  sliceLimitComponent : ∀ {q : StandardHandleH}, q ∈ sliceLimitSet → Set StandardHandleH
  sliceLimitComponent_eq : ∀ {q} (hq : q ∈ sliceLimitSet),
    sliceLimitComponent hq = ⋂ i, Set.range ((carvedSeq i).ballEmb (sliceLimitPath hq i))
  sliceLimitDecomp : Decomposition Ball4
  sliceLimitDecomp_elements : sliceLimitDecomp.elements =
    {E | ∃ q, ∃ hq : q ∈ sliceLimitSet, E = handleToBall4 '' sliceLimitComponent hq}
  sliceLimitDecomp_rel_handleToBall4_iff : ∀ q₁ q₂ : StandardHandleH,
    sliceLimitDecomp.rel (handleToBall4 q₁) (handleToBall4 q₂) ↔
      q₁ = q₂ ∨ ∃ (h₁ : q₁ ∈ sliceLimitSet) (h₂ : q₂ ∈ sliceLimitSet),
        ∀ i, sliceLimitPath h₁ i = sliceLimitPath h₂ i

/-- Boundary shrinking data used in collar repositioning. -/
structure SliceDiscBoundaryShrinking (D : Decomposition Ball4) where
  H : ℕ → I → (UnitSphere 4 ≃ₜ UnitSphere 4)
  hH_cont : ∀ k, Continuous (fun p : I × UnitSphere 4 => H k p.1 p.2)
  hH0 : ∀ k, H k 0 = Homeomorph.refl (UnitSphere 4)
  G_inf : UnitSphere 4 → UnitSphere 4
  hconv : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ s : I, ∀ u : UnitSphere 4,
    dist (H k s (partialComp H k u)) (G_inf u) < ε
  hfib : ∀ u₁ u₂, G_inf u₁ = G_inf u₂ ↔
    D.rel (standardBall4Collar (u₁, 0)) (standardBall4Collar (u₂, 0))

namespace SliceDiscCollarSequence

variable (S : SliceDiscCollarSequence) (iso : SliceDiscBoundaryShrinking S.sliceLimitDecomp)

def repositionMap : Ball4 → Ball4 := collarRepositionMap standardBall4Collar iso.H iso.G_inf

def carvedBall4 (i : ℕ) (p : {p : List ℕ // p ∈ (S.paths i).toFinset}) : Set Ball4 :=
  handleToBall4 '' Set.range ((S.carvedSeq i).ballEmb p)

def repositionedStageEuc (i : ℕ) (p : {p : List ℕ // p ∈ (S.paths i).toFinset}) : Set (Euc 4) :=
  ((↑) : Ball4 → Euc 4) '' (S.repositionMap iso '' S.carvedBall4 i p)

private lemma sliceLimitPath_unique {q : StandardHandleH} (hq : q ∈ S.sliceLimitSet)
    (i : ℕ) (p : {p : List ℕ // p ∈ (S.paths i).toFinset})
    (hp : q ∈ (S.carvedSeq i).openCarve p) : p = S.sliceLimitPath hq i := by
  by_contra hne
  exact Set.disjoint_left.mp ((S.carvedSeq i).ballEmb_pairwiseDisjoint hne)
    ((S.carvedSeq i).openCarve_subset_ballRange _ hp)
    ((S.carvedSeq i).openCarve_subset_ballRange _ (S.sliceLimitPath_mem_openCarve hq i))

private lemma sliceLimitPath_parent {q : StandardHandleH} (hq : q ∈ S.sliceLimitSet) (i : ℕ) :
    S.parent i (S.sliceLimitPath hq (i + 1)) = S.sliceLimitPath hq i :=
  S.sliceLimitPath_unique hq i _ (S.nextCarved_nested i _
    ((S.carvedSeq (i + 1)).openCarve_subset_ballRange _ (S.sliceLimitPath_mem_openCarve hq (i + 1))))


/-- Local shrinking on every carved boundary trace compatible with the global boundary map. -/
def HasLocalShrinking : Prop :=
∀ i (p : {p : List ℕ // p ∈ (S.paths i).toFinset}),
      ∃ (K : ℕ → I → SolidTorus ≃ₜ SolidTorus) (G_T : SolidTorus → SolidTorus),
        (∀ m, Continuous (fun z : I × SolidTorus => K m z.1 z.2)) ∧
        (∀ m, K m 0 = Homeomorph.refl SolidTorus) ∧
        (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ s : I, ∀ u : SolidTorus,
          dist (K m s (partialComp K m u)) (G_T u) < ε) ∧
        ∀ u v : SolidTorus, G_T u = G_T v ↔
          iso.G_inf (verticalSolidTorusEmb (((S.carvedSeq i).ballEmb_verticalTrace_emb p).toFun u)) =
          iso.G_inf (verticalSolidTorusEmb (((S.carvedSeq i).ballEmb_verticalTrace_emb p).toFun v))

private lemma repositionMap_props
    : let Ψ := S.repositionMap iso
    Continuous Ψ ∧
    Function.Surjective Ψ ∧
    (∀ p : UnitSphere 4 × I, Ψ (standardBall4Collar p) =
      standardBall4Collar (taperedCollarMap iso.H iso.G_inf p)) ∧
    (∀ x₁ x₂ : Ball4, Ψ x₁ = Ψ x₂ → S.sliceLimitDecomp.rel x₁ x₂) ∧
    (∀ x : Ball4, ‖(Ψ x : Euc 4)‖ = 1 ↔ ‖(x : Euc 4)‖ = 1) := by
  intro Ψ
  obtain ⟨hcont, hsurj, hon, hout, hiff⟩ := collarRepositionMap_basic_props
    standardBall4Collar isEmbedding_standardBall4Collar isOpen_standardBall4Collar_open
    iso.H iso.hH_cont iso.hH0 iso.G_inf iso.hconv
  refine ⟨hcont, hsurj, hon, ?_, fun x => ?_⟩
  · intro x₁ x₂ hEq
    rcases (hiff x₁ x₂).mp hEq with rfl | ⟨u₁, u₂, rfl, rfl, hG⟩
    · exact S.sliceLimitDecomp.rel_refl _
    · exact (iso.hfib u₁ u₂).mp hG
  · have hn : ‖(Ψ x : Euc 4)‖ = ‖(x : Euc 4)‖ :=
      norm_collarRepositionMap_standardBall4Collar iso.H iso.G_inf hon hout x
    rw [hn]

/-- **Homeomorphism `StandardHandleH ≃ₜ Ψ '' B_{i, p}` for Each Repositioned Carved 4-Ball**:
Uses `shiftedBWBoundaryIsotopy_on_stageTorus`, `verticalHandleCollar`, and `homeomorphOfQuotientMaps`! -/
private def repositionedCarvedBallHomeo
    (localShrink : S.HasLocalShrinking iso) (i : ℕ)
    (p : {p : List ℕ // p ∈ (S.paths i).toFinset}) :
    { θ : StandardHandleH ≃ₜ (S.repositionMap iso '' S.carvedBall4 i p : Set Ball4) //
      ∀ z : StandardHandleH, ‖((θ z).1 : Euc 4)‖ = 1 ↔ z ∈ verticalBoundaryH } := by
  classical
  let Ψ := S.repositionMap iso
  have hΨ := repositionMap_props S iso
  have hΨ_basic := collarRepositionMap_basic_props
    standardBall4Collar isEmbedding_standardBall4Collar isOpen_standardBall4Collar_open
    iso.H iso.hH_cont iso.hH0 iso.G_inf iso.hconv
  let e_tr := (S.carvedSeq i).ballEmb_verticalTrace_emb p
  let K := (localShrink i p).choose
  let G_T := (localShrink i p).choose_spec.choose
  have ⟨hK_cont, hK_0, hK_conv, hGT_fib⟩ := (localShrink i p).choose_spec.choose_spec
  let Φ_V : StandardHandleH → StandardHandleH := collarRepositionMap verticalHandleCollar K G_T
  obtain ⟨hΦ_cont, hΦ_surj, hΦ_on, hΦ_out, hΦ_iff⟩ := collarRepositionMap_basic_props
    verticalHandleCollar isEmbedding_verticalHandleCollar isOpen_verticalHandleCollar_open
    K hK_cont hK_0 G_T hK_conv
  -- `Φ_V` preserves `verticalBoundaryH` and `attachingBoundaryH`.
  have hΦ_vert_iff : ∀ z : StandardHandleH, Φ_V z ∈ verticalBoundaryH ↔ z ∈ verticalBoundaryH := fun z => by
    by_cases hz : z ∈ Set.range verticalHandleCollar
    · rcases hz with ⟨⟨u, t⟩, rfl⟩
      have heq : Φ_V (verticalHandleCollar (u, t)) = _ := hΦ_on (u, t)
      rw [heq]
      have hsnd : (taperedCollarMap K G_T (u, t)).2 = t := taperedCollarMap_snd _ _ _
      have hn : ∀ (v : SolidTorus) (s : I),
          ‖((verticalHandleCollar (v, s)).2 : Euc 2)‖ = 1 - (s : ℝ) / 2 := fun v s => by
        change ‖(1 - (s : ℝ) / 2) • (v.2 : Euc 2)‖ = _
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [s.2.2]),
          mem_sphere_zero_iff_norm.mp v.2.2, mul_one]
      change ‖((verticalHandleCollar (taperedCollarMap K G_T (u, t))).2 : Euc 2)‖ = 1 ↔
        ‖((verticalHandleCollar (u, t)).2 : Euc 2)‖ = 1
      rw [show taperedCollarMap K G_T (u, t) = ((taperedCollarMap K G_T (u, t)).1, t) from Prod.ext rfl hsnd,
        hn, hn]
    · have hout : z ∉ verticalHandleCollar '' (Set.univ ×ˢ {t : I | (t : ℝ) < 1}) :=
        fun h => hz (Set.image_subset_range _ _ h)
      have heq : Φ_V z = z := hΦ_out z hout
      rw [heq]
  -- Now compare the quotient maps `Φ_V : StandardHandleH → StandardHandleH` and `π_p : StandardHandleH → Ψ '' B_{i, p}`!
  let tgt : Set Ball4 := Ψ '' S.carvedBall4 i p
  let π_p : StandardHandleH → tgt := fun z =>
    ⟨Ψ (handleToBall4 ((S.carvedSeq i).ballEmb p z)),
      ⟨handleToBall4 ((S.carvedSeq i).ballEmb p z), ⟨_, ⟨z, rfl⟩, rfl⟩, rfl⟩⟩
  have hπ_cont : Continuous π_p :=
    (hΨ.1.comp (handleToBall4.continuous.comp ((S.carvedSeq i).ballEmb_isEmbedding p).continuous)).subtype_mk _
  have hπ_surj : Function.Surjective π_p := by
    rintro ⟨_, _, ⟨_, ⟨z, rfl⟩, rfl⟩, rfl⟩
    exact ⟨z, rfl⟩
  have hΦ_quot : Topology.IsQuotientMap Φ_V :=
    hΦ_cont.isClosedMap.isQuotientMap hΦ_cont hΦ_surj
  have hπ_quot : Topology.IsQuotientMap π_p :=
    hπ_cont.isClosedMap.isQuotientMap hπ_cont hπ_surj
  have hker_eq : ∀ z₁ z₂ : StandardHandleH, Φ_V z₁ = Φ_V z₂ ↔ π_p z₁ = π_p z₂ := fun z₁ z₂ => by
    rw [hΦ_iff z₁ z₂]
    have hπ_iff : π_p z₁ = π_p z₂ ↔
        Ψ (handleToBall4 ((S.carvedSeq i).ballEmb p z₁)) =
        Ψ (handleToBall4 ((S.carvedSeq i).ballEmb p z₂)) :=
      Subtype.ext_iff
    rw [hπ_iff]
    have hΨ_iff (x y : Ball4) : Ψ x = Ψ y ↔
        x = y ∨ ∃ u v : UnitSphere 4,
          x = standardBall4Collar (u, 0) ∧ y = standardBall4Collar (v, 0) ∧
            iso.G_inf u = iso.G_inf v := hΨ_basic.2.2.2.2 x y
    rw [hΨ_iff]
    constructor
    · rintro (rfl | ⟨u₁, u₂, rfl, rfl, hG⟩)
      · exact Or.inl rfl
      · rw [verticalHandleCollar_zero, verticalHandleCollar_zero,
          (S.carvedSeq i).ballEmb_verticalTrace_eq p u₁,
          (S.carvedSeq i).ballEmb_verticalTrace_eq p u₂,
          handleToBall4_solidTorusToHandle, handleToBall4_solidTorusToHandle]
        refine Or.inr ⟨verticalSolidTorusEmb (e_tr.toFun u₁), verticalSolidTorusEmb (e_tr.toFun u₂),
          (standardBall4Collar_zero _).symm, (standardBall4Collar_zero _).symm, ?_⟩
        exact (hGT_fib u₁ u₂).mp hG
    · rintro (hEq | ⟨v₁, v₂, hv₁, hv₂, hG⟩)
      · exact Or.inl (((S.carvedSeq i).ballEmb_isEmbedding p).injective (handleToBall4.injective hEq))
      · rw [standardBall4Collar_zero] at hv₁ hv₂
        have hb₁ : (S.carvedSeq i).ballEmb p z₁ ∈ HandleBoundary :=
          (handleToBall4_mem_ballBdry_iff _).mp (hv₁ ▸ v₁.2)
        have hb₂ : (S.carvedSeq i).ballEmb p z₂ ∈ HandleBoundary :=
          (handleToBall4_mem_ballBdry_iff _).mp (hv₂ ▸ v₂.2)
        have hV₁ : z₁ ∈ verticalBoundaryH := ((S.carvedSeq i).ballEmb_mem_handleBoundary_iff p z₁).mp hb₁
        have hV₂ : z₂ ∈ verticalBoundaryH := ((S.carvedSeq i).ballEmb_mem_handleBoundary_iff p z₂).mp hb₂
        let u₁ : SolidTorus := (z₁.1, ⟨z₁.2.1, mem_sphere_zero_iff_norm.mpr hV₁⟩)
        let u₂ : SolidTorus := (z₂.1, ⟨z₂.2.1, mem_sphere_zero_iff_norm.mpr hV₂⟩)
        have hz₁u : z₁ = verticalHandleCollar (u₁, 0) := by
          rw [verticalHandleCollar_zero]; exact Prod.ext rfl (Subtype.ext rfl)
        have hz₂u : z₂ = verticalHandleCollar (u₂, 0) := by
          rw [verticalHandleCollar_zero]; exact Prod.ext rfl (Subtype.ext rfl)
        have hv₁_eq : v₁ = verticalSolidTorusEmb (e_tr.toFun u₁) := by
          apply isEmbedding_sphereToBall4.injective
          rw [← hv₁, hz₁u, verticalHandleCollar_zero, (S.carvedSeq i).ballEmb_verticalTrace_eq p u₁,
            handleToBall4_solidTorusToHandle]
          rfl
        have hv₂_eq : v₂ = verticalSolidTorusEmb (e_tr.toFun u₂) := by
          apply isEmbedding_sphereToBall4.injective
          rw [← hv₂, hz₂u, verticalHandleCollar_zero, (S.carvedSeq i).ballEmb_verticalTrace_eq p u₂,
            handleToBall4_solidTorusToHandle]
          rfl
        rw [hv₁_eq, hv₂_eq] at hG
        exact Or.inr ⟨u₁, u₂, hz₁u, hz₂u, (hGT_fib u₁ u₂).mpr hG⟩
  obtain ⟨θ, hθ⟩ := homeomorphOfQuotientMaps hΦ_quot hπ_quot hker_eq
  refine ⟨θ, fun z => ?_⟩
  obtain ⟨w, rfl⟩ := hΦ_surj z
  rw [hθ w, hΦ_vert_iff w]
  change ‖(Ψ (handleToBall4 ((S.carvedSeq i).ballEmb p w)) : Euc 4)‖ = 1 ↔ w ∈ verticalBoundaryH
  rw [hΨ.2.2.2.2, ← mem_sphere_zero_iff_norm]
  exact (handleToBall4_mem_ballBdry_iff _).trans ((S.carvedSeq i).ballEmb_mem_handleBoundary_iff p w)

private lemma openCarve_repositioned_isOpen
 (i : ℕ)
    (p : {p : List ℕ // p ∈ (S.paths i).toFinset}) :
    IsOpen (S.repositionMap iso '' (handleToBall4 '' (S.carvedSeq i).openCarve p)) := by
  let Ψ := S.repositionMap iso
  have hΨ := repositionMap_props S iso
  let U : Set Ball4 := handleToBall4 '' (S.carvedSeq i).openCarve p
  have hU_open : IsOpen U := handleToBall4.isOpenMap _ ((S.carvedSeq i).isOpen_openCarve p)
  have hU_sat : Ψ ⁻¹' (Ψ '' U) = U := by
    ext x
    constructor
    · rintro ⟨u, huU, hEq⟩
      have hrel := hΨ.2.2.2.1 u x hEq
      have hrel' := (S.sliceLimitDecomp_rel_handleToBall4_iff (handleToBall4.symm u) (handleToBall4.symm x)).mp
        (by simpa [handleToBall4.apply_symm_apply] using hrel)
      rcases hrel' with hEq' | ⟨h1l, h2l, hpath⟩
      · exact (handleToBall4.symm.injective hEq') ▸ huU
      · rcases huU with ⟨q, hqOpen, rfl⟩
        have hq_eq : handleToBall4.symm (handleToBall4 q) = q := handleToBall4.symm_apply_apply q
        have hp_eq : p = S.sliceLimitPath h1l i :=
          S.sliceLimitPath_unique h1l i p (hq_eq.symm ▸ hqOpen)
        have hx_open : handleToBall4.symm x ∈ (S.carvedSeq i).openCarve p := by
          rw [hp_eq, hpath i]; exact S.sliceLimitPath_mem_openCarve h2l i
        exact ⟨handleToBall4.symm x, hx_open, handleToBall4.apply_symm_apply x⟩
    · intro hx; exact ⟨x, hx, rfl⟩
  have hcompl : (Ψ '' U)ᶜ = Ψ '' Uᶜ := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, rfl⟩ := hΨ.2.1 y
      refine ⟨x, fun hxU => hy ⟨x, hxU, rfl⟩, rfl⟩
    · rintro ⟨x, hxUc, rfl⟩ hy
      exact hxUc (hU_sat ▸ hy)
  rw [← isClosed_compl_iff, hcompl]
  exact (hΨ.1.isClosedMap _ hU_open.isClosed_compl)

/-- **Embedded Closed 4-Ball Witness for `collarExt (Δ_{i, p}) i ⊆ CollaredBall4`**:
Extends `repositionedCarvedBallHomeo` radially across `1 ≤ r ≤ 1 + 1 / (i + 2)` and certifies
exact `carrier` and `openCore = (↑)⁻¹ (interior (collarExt Δ i))` via 4D Invariance of Domain! -/
private def collarExtBall
    (localShrink : S.HasLocalShrinking iso) (i : ℕ)
    (p : {p : List ℕ // p ∈ (S.paths i).toFinset}) :
    { B : EmbeddedClosedBall CollaredBall4 4 //
      B.carrier = ((↑) : CollaredBall4 → Euc 4) ⁻¹' collarExt (S.repositionedStageEuc iso i p) i ∧
      B.openCore = ((↑) : CollaredBall4 → Euc 4) ⁻¹' interior (collarExt (S.repositionedStageEuc iso i p) i) } := by
  classical
  let δ : ℝ := 1 / ((i : ℝ) + 2)
  have hδ_pos : 0 < δ := by positivity
  have h1δ_pos : 0 < 1 + δ := by linarith
  have h1δ_lt2 : 1 + δ < 2 := by
    dsimp only [δ]
    have hi : (2 : ℝ) ≤ (i : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have hle : 1 / ((i : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hi
    linarith
  obtain ⟨θ, hθ_vert⟩ := repositionedCarvedBallHomeo S iso localShrink i p
  let Δ : Set (Euc 4) := S.repositionedStageEuc iso i p
  have hΔ_sub : Δ ⊆ Ball4 := by rintro _ ⟨x, -, rfl⟩; exact x.2
  -- Define `fEuc : StandardHandleH → Euc 4` scaling the second `D²` factor by `1 + δ`,
  -- mapping `‖q.2‖ ≤ 1 / (1 + δ)` via `θ` into `Δ`, and `1 / (1 + δ) < ‖q.2‖ ≤ 1` radially into `collarExt Δ i`!
  let rCut : ℝ := (1 + δ)⁻¹
  have hrCut_pos : 0 < rCut := inv_pos.mpr h1δ_pos
  have hrCut_lt1 : rCut < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  let clamp2 : ClosedUnitBall 2 → ClosedUnitBall 2 := fun v =>
    if h : ‖(v : Euc 2)‖ ≤ rCut then
      ⟨(1 + δ) • (v : Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos h1δ_pos]
        have hmul := mul_le_mul_of_nonneg_left h h1δ_pos.le
        rwa [mul_inv_cancel₀ h1δ_pos.ne'] at hmul⟩
    else
      have hpos : 0 < ‖(v : Euc 2)‖ := lt_trans hrCut_pos (lt_of_not_ge h)
      ⟨‖(v : Euc 2)‖⁻¹ • (v : Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
          inv_mul_cancel₀ hpos.ne']⟩
  have hclamp2_cont : Continuous clamp2 := by
    let s1 : Set (ClosedUnitBall 2) := {v | ‖(v : Euc 2)‖ ≤ rCut}
    let s2 : Set (ClosedUnitBall 2) := {v | rCut ≤ ‖(v : Euc 2)‖}
    have hs1 : IsClosed s1 := isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const
    have hs2 : IsClosed s2 := isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val)
    have hcov : s1 ∪ s2 = Set.univ := by ext v; simp [s1, s2, le_total]
    have hc1 : ContinuousOn clamp2 s1 := by
      have hsub : ContinuousOn (fun v : ClosedUnitBall 2 => (clamp2 v : Euc 2)) s1 :=
        (show Continuous (fun v : ClosedUnitBall 2 => (1 + δ) • (v : Euc 2)) from
          (continuous_const : Continuous (fun _ : ClosedUnitBall 2 => 1 + δ)).smul
            (continuous_subtype_val : Continuous (fun v : ClosedUnitBall 2 => (v : Euc 2)))).continuousOn.congr
          fun v hv => by
            change ‖(v : Euc 2)‖ ≤ rCut at hv
            dsimp only [clamp2]
            rw [dite_eq_left hv]
      exact Topology.IsEmbedding.subtypeVal.isInducing.continuousOn_iff.mpr hsub
    have hc2 : ContinuousOn clamp2 s2 := by
      have hsub : ContinuousOn (fun v : ClosedUnitBall 2 => (clamp2 v : Euc 2)) s2 := by
        have hnz : ∀ v ∈ s2, ‖(v : Euc 2)‖ ≠ 0 := fun v hv => (lt_of_lt_of_le hrCut_pos hv).ne'
        have hcont_n : ContinuousOn (fun v : ClosedUnitBall 2 => ‖(v : Euc 2)‖⁻¹ • (v : Euc 2)) s2 :=
          ((continuous_norm.comp continuous_subtype_val).continuousOn.inv₀ hnz).smul
            continuous_subtype_val.continuousOn
        refine hcont_n.congr fun v hv => ?_
        dsimp only [clamp2]
        by_cases hle : ‖(v : Euc 2)‖ ≤ rCut
        · rw [dite_eq_left hle]
          have heq : ‖(v : Euc 2)‖ = rCut := le_antisymm hle hv
          change (1 + δ) • (v : Euc 2) = ‖(v : Euc 2)‖⁻¹ • (v : Euc 2)
          rw [heq, show rCut⁻¹ = 1 + δ from inv_inv (1 + δ)]
        · rw [dite_eq_right hle]
      exact Topology.IsEmbedding.subtypeVal.isInducing.continuousOn_iff.mpr hsub
    rw [← continuousOn_univ, ← hcov]
    exact hc1.union_of_isClosed hc2 hs1 hs2
  let radFactor : ClosedUnitBall 2 → ℝ := fun v => max 1 ((1 + δ) * ‖(v : Euc 2)‖)
  have hradFactor_cont : Continuous radFactor :=
    continuous_const.max (continuous_const.mul (continuous_norm.comp continuous_subtype_val))
  let fH : StandardHandleH → Euc 4 := fun q =>
    radFactor q.2 • ((θ (q.1, clamp2 q.2)).1 : Euc 4)
  have hfH_cont : Continuous fH :=
    (hradFactor_cont.comp continuous_snd).smul
      (continuous_subtype_val.comp (continuous_subtype_val.comp
        (θ.continuous.comp (continuous_fst.prodMk (hclamp2_cont.comp continuous_snd)))))
  have hfH_le : ∀ q : StandardHandleH, ‖(q.2 : Euc 2)‖ ≤ rCut →
      fH q = ((θ (q.1, clamp2 q.2)).1 : Euc 4) := fun q hq => by
    have hmul : (1 + δ) * ‖(q.2 : Euc 2)‖ ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hq h1δ_pos.le
      rwa [mul_inv_cancel₀ h1δ_pos.ne'] at this
    dsimp only [fH, radFactor]; rw [max_eq_left hmul, one_smul]
  have hfH_gt : ∀ q : StandardHandleH, rCut < ‖(q.2 : Euc 2)‖ →
      fH q = ((1 + δ) * ‖(q.2 : Euc 2)‖) • ((θ (q.1, clamp2 q.2)).1 : Euc 4) ∧
      1 < (1 + δ) * ‖(q.2 : Euc 2)‖ ∧
      (1 + δ) * ‖(q.2 : Euc 2)‖ ≤ 1 + δ ∧
      ‖((θ (q.1, clamp2 q.2)).1 : Euc 4)‖ = 1 := fun q hq => by
    have hgt1 : 1 < (1 + δ) * ‖(q.2 : Euc 2)‖ := by
      have := mul_lt_mul_of_pos_left hq h1δ_pos
      rwa [mul_inv_cancel₀ h1δ_pos.ne'] at this
    have hle1δ : (1 + δ) * ‖(q.2 : Euc 2)‖ ≤ 1 + δ := by
      have h1 : ‖(q.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp q.2.2
      nlinarith
    have hcl_norm : ‖(clamp2 q.2 : Euc 2)‖ = 1 := by
      dsimp only [clamp2]
      rw [dite_eq_right (not_le.mpr hq)]
      have hpos : 0 < ‖(q.2 : Euc 2)‖ := lt_trans hrCut_pos hq
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hθ1 : ‖((θ (q.1, clamp2 q.2)).1 : Euc 4)‖ = 1 := (hθ_vert _).mpr hcl_norm
    refine ⟨?_, hgt1, hle1δ, hθ1⟩
    dsimp only [fH, radFactor]; rw [max_eq_right hgt1.le]
  have hfH_inj : Function.Injective fH := by
    intro q₁ q₂ hEq
    by_cases h1 : ‖(q₁.2 : Euc 2)‖ ≤ rCut <;> by_cases h2 : ‖(q₂.2 : Euc 2)‖ ≤ rCut
    · rw [hfH_le q₁ h1, hfH_le q₂ h2] at hEq
      have hθeq := θ.injective (Subtype.ext (Subtype.ext hEq))
      have hp1 : q₁.1 = q₂.1 := Prod.mk.inj hθeq |>.1
      have hp2 : (clamp2 q₁.2 : Euc 2) = (clamp2 q₂.2 : Euc 2) :=
        congrArg (fun r : StandardHandleH => (r.2 : Euc 2)) hθeq
      dsimp only [clamp2] at hp2
      rw [dite_eq_left h1, dite_eq_left h2] at hp2
      exact Prod.ext hp1 (Subtype.ext (smul_right_injective (Euc 2) h1δ_pos.ne' hp2))
    · have hgt2 := hfH_gt q₂ (lt_of_not_ge h2)
      have hn1 : ‖fH q₁‖ ≤ 1 := by rw [hfH_le q₁ h1]; exact mem_closedBall_zero_iff.mp (θ _).1.2
      have hn2 : ‖fH q₂‖ = (1 + δ) * ‖(q₂.2 : Euc 2)‖ := by
        rw [hgt2.1, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hgt2.2.1]), hgt2.2.2.2, mul_one]
      linarith [hEq ▸ hn1]
    · have hgt1 := hfH_gt q₁ (lt_of_not_ge h1)
      have hn2 : ‖fH q₂‖ ≤ 1 := by rw [hfH_le q₂ h2]; exact mem_closedBall_zero_iff.mp (θ _).1.2
      have hn1 : ‖fH q₁‖ = (1 + δ) * ‖(q₁.2 : Euc 2)‖ := by
        rw [hgt1.1, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hgt1.2.1]), hgt1.2.2.2, mul_one]
      linarith [hEq ▸ hn2]
    · have hgt1 := hfH_gt q₁ (lt_of_not_ge h1)
      have hgt2 := hfH_gt q₂ (lt_of_not_ge h2)
      have hn1 : ‖fH q₁‖ = (1 + δ) * ‖(q₁.2 : Euc 2)‖ := by
        rw [hgt1.1, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hgt1.2.1]), hgt1.2.2.2, mul_one]
      have hn2 : ‖fH q₂‖ = (1 + δ) * ‖(q₂.2 : Euc 2)‖ := by
        rw [hgt2.1, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hgt2.2.1]), hgt2.2.2.2, mul_one]
      have hnorm_eq : ‖(q₁.2 : Euc 2)‖ = ‖(q₂.2 : Euc 2)‖ := by
        have := congrArg norm hEq; rw [hn1, hn2] at this
        exact mul_left_cancel₀ h1δ_pos.ne' this
      rw [hgt1.1, hgt2.1, hnorm_eq] at hEq
      have hθv := smul_right_injective (Euc 4) (by linarith [hgt2.2.1]) hEq
      have hθeq := θ.injective (Subtype.ext (Subtype.ext hθv))
      have hp1 : q₁.1 = q₂.1 := Prod.mk.inj hθeq |>.1
      have hp2 : (clamp2 q₁.2 : Euc 2) = (clamp2 q₂.2 : Euc 2) :=
        congrArg (fun r : StandardHandleH => (r.2 : Euc 2)) hθeq
      dsimp only [clamp2] at hp2
      rw [dite_eq_right h1, dite_eq_right h2] at hp2
      change ‖(q₁.2 : Euc 2)‖⁻¹ • (q₁.2 : Euc 2) =
        ‖(q₂.2 : Euc 2)‖⁻¹ • (q₂.2 : Euc 2) at hp2
      rw [hnorm_eq] at hp2
      have hpos2 : 0 < ‖(q₂.2 : Euc 2)‖ := lt_trans hrCut_pos (lt_of_not_ge h2)
      have hq2_eq : (q₁.2 : Euc 2) = (q₂.2 : Euc 2) :=
        smul_right_injective (Euc 2) (inv_pos.mpr hpos2).ne' hp2
      exact Prod.ext hp1 (Subtype.ext hq2_eq)
  have hfH_range : Set.range fH = collarExt Δ i := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      by_cases hle : ‖(q.2 : Euc 2)‖ ≤ rCut
      · rw [hfH_le q hle]
        exact Or.inl ⟨(θ (q.1, clamp2 q.2)).1, (θ (q.1, clamp2 q.2)).2, rfl⟩
      · have hgt := hfH_gt q (lt_of_not_ge hle)
        refine Or.inr ⟨((θ (q.1, clamp2 q.2)).1 : Euc 4), (1 + δ) * ‖(q.2 : Euc 2)‖,
          ⟨⟨(θ _).1, (θ _).2, rfl⟩, mem_sphere_zero_iff_norm.mpr hgt.2.2.2⟩,
          hgt.2.1.le, hgt.2.2.1, hgt.1⟩
    · rintro (hxΔ | ⟨u, r, ⟨huΔ, huS⟩, hr1, hr2, rfl⟩)
      · rcases hxΔ with ⟨y, hy, rfl⟩
        let z : StandardHandleH := θ.symm ⟨y, hy⟩
        let v : ClosedUnitBall 2 := ⟨rCut • (z.2 : Euc 2), by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hrCut_pos]
          have hz2 : ‖(z.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2.2
          nlinarith⟩
        have hv_le : ‖(v : Euc 2)‖ ≤ rCut := by
          change ‖rCut • (z.2 : Euc 2)‖ ≤ rCut
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrCut_pos]
          have hz2 : ‖(z.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2.2
          nlinarith
        have hcl : clamp2 v = z.2 := by
          apply Subtype.ext; dsimp only [clamp2]; rw [dite_eq_left hv_le]
          change (1 + δ) • (rCut • (z.2 : Euc 2)) = (z.2 : Euc 2)
          rw [smul_smul, mul_inv_cancel₀ h1δ_pos.ne', one_smul]
        refine ⟨(z.1, v), ?_⟩
        rw [hfH_le (z.1, v) hv_le, hcl]
        exact congrArg (fun a : (S.repositionMap iso '' S.carvedBall4 i p : Set Ball4) => (a.1 : Euc 4))
          (θ.apply_symm_apply ⟨y, hy⟩)
      · rcases huΔ with ⟨y, hy, rfl⟩
        have hy1 : ‖(y : Euc 4)‖ = 1 := mem_sphere_zero_iff_norm.mp huS
        let z : StandardHandleH := θ.symm ⟨y, hy⟩
        have hz_eq : (θ z).1 = y := congrArg Subtype.val (θ.apply_symm_apply ⟨y, hy⟩)
        have hzV : z ∈ verticalBoundaryH := (hθ_vert z).mp (hz_eq.symm ▸ hy1)
        let v : ClosedUnitBall 2 := ⟨(r / (1 + δ)) • (z.2 : Euc 2), by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg (by linarith) h1δ_pos.le), hzV, mul_one]
          exact (div_le_one h1δ_pos).mpr hr2⟩
        have hv_norm : ‖(v : Euc 2)‖ = r / (1 + δ) := by
          change ‖(r / (1 + δ)) • (z.2 : Euc 2)‖ = _
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) h1δ_pos.le), hzV, mul_one]
        refine ⟨(z.1, v), ?_⟩
        rcases eq_or_lt_of_le hr1 with rfl | hr_gt1
        · have hv_le : ‖(v : Euc 2)‖ ≤ rCut := by rw [hv_norm]; exact le_of_eq (one_div (1 + δ))
          have hcl : clamp2 v = z.2 := by
            apply Subtype.ext; dsimp only [clamp2]; rw [dite_eq_left hv_le]
            change (1 + δ) • ((1 / (1 + δ)) • (z.2 : Euc 2)) = (z.2 : Euc 2)
            rw [smul_smul, mul_div_cancel₀ _ h1δ_pos.ne', one_smul]
          rw [hfH_le (z.1, v) hv_le, hcl, hz_eq, one_smul]
        · have hv_gt : rCut < ‖(v : Euc 2)‖ := by
            rw [hv_norm]
            change (1 + δ)⁻¹ < r / (1 + δ)
            rw [← one_div]
            exact div_lt_div_of_pos_right hr_gt1 h1δ_pos
          have hgt := hfH_gt (z.1, v) hv_gt
          have hcl : clamp2 v = z.2 := by
            apply Subtype.ext; dsimp only [clamp2]; rw [dite_eq_right (not_le.mpr hv_gt)]
            change ‖(v : Euc 2)‖⁻¹ • (v : Euc 2) = (z.2 : Euc 2)
            rw [hv_norm]
            change (r / (1 + δ))⁻¹ • ((r / (1 + δ)) • (z.2 : Euc 2)) = (z.2 : Euc 2)
            rw [smul_smul, inv_mul_cancel₀ (div_pos (by linarith) h1δ_pos).ne', one_smul]
          rw [hgt.1, hcl, hz_eq, hv_norm, mul_div_cancel₀ _ h1δ_pos.ne']
  -- Compose `fH` with `handleToBall4.symm : ClosedUnitBall 4 ≃ₜ StandardHandleH`!
  let gEuc : ClosedUnitBall 4 → Euc 4 := fH ∘ handleToBall4.symm
  have hgEuc_emb : Topology.IsEmbedding gEuc :=
    ((hfH_cont.comp handleToBall4.symm.continuous).isClosedEmbedding
      (hfH_inj.comp handleToBall4.symm.injective)).isEmbedding
  have hgEuc_range : Set.range gEuc = collarExt Δ i := by
    rw [show Set.range gEuc = Set.range fH from handleToBall4.symm.surjective.range_comp fH]
    exact hfH_range
  have hgEuc_open : IsOpen (gEuc '' ballInterior 4) := by
    let U : Set (Euc 4) := Metric.ball 0 1
    have hsub : U ⊆ ClosedUnitBall 4 := Metric.ball_subset_closedBall
    let g : Euc 4 → Euc 4 := fun x => if h : x ∈ ClosedUnitBall 4 then gEuc ⟨x, h⟩ else 0
    have hg (x : Euc 4) (hx : x ∈ U) : g x = gEuc ⟨x, hsub hx⟩ := dite_eq_left (hsub hx)
    have hcont : ContinuousOn g U := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : U.domRestrict g = fun x : U => gEuc ⟨x.1, hsub x.2⟩ :=
        funext fun x => hg x.1 x.2
      rw [heq]
      exact hgEuc_emb.continuous.comp (continuous_subtype_val.subtype_mk _)
    have hinj : Set.InjOn g U := fun x hx y hy h => by
      rw [hg x hx, hg y hy] at h
      exact congrArg Subtype.val (hgEuc_emb.injective h)
    have himage : g '' U = gEuc '' ballInterior 4 := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hsub hx⟩, hx, (hg x hx).symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.1, hx, hg x.1 hx⟩
    rw [← himage]
    exact invariance_of_domain_open_map g U Metric.isOpen_ball hcont hinj
  have hgEuc_openCore : gEuc '' ballInterior 4 = interior (collarExt Δ i) := by
    rw [← hgEuc_range]
    exact embeddedClosedBall_openCore_eq_interior_euc4 gEuc hgEuc_emb hgEuc_open
  have hgEuc_mem_col : ∀ z : ClosedUnitBall 4, gEuc z ∈ CollaredBall4 := fun z =>
    Metric.ball_subset_closedBall (collarExt_subset_openBall2 hΔ_sub i (hgEuc_range ▸ ⟨z, rfl⟩))
  let toCol : ClosedUnitBall 4 → CollaredBall4 := fun z => ⟨gEuc z, hgEuc_mem_col z⟩
  have htoCol_emb : Topology.IsEmbedding toCol := by
    rw [← Topology.IsEmbedding.subtypeVal.of_comp_iff]; exact hgEuc_emb
  have htoCol_openCore : toCol '' ballInterior 4 = ((↑) : CollaredBall4 → Euc 4) ⁻¹' interior (collarExt Δ i) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hgEuc_openCore ▸ ⟨z, hz, rfl⟩
    · intro hx
      rcases hgEuc_openCore.symm ▸ hx with ⟨z, hz, hzEq⟩
      exact ⟨z, hz, Subtype.ext hzEq⟩
  let B : EmbeddedClosedBall CollaredBall4 4 :=
    { toFun := toCol
      isEmbedding := htoCol_emb
      isOpen_interior := htoCol_openCore ▸ isOpen_interior.preimage continuous_subtype_val }
  refine ⟨B, ?_, htoCol_openCore⟩
  ext x
  change x ∈ Set.range toCol ↔ (x : Euc 4) ∈ collarExt Δ i
  rw [← hgEuc_range]
  exact ⟨fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val hz⟩, fun ⟨z, hz⟩ => ⟨z, Subtype.ext hz⟩⟩

private lemma repositionedStageEuc_disjoint
 (i : ℕ)
    {p₁ p₂ : {p : List ℕ // p ∈ (S.paths i).toFinset}} (hne : p₁ ≠ p₂) :
    Disjoint (S.repositionedStageEuc iso i p₁) (S.repositionedStageEuc iso i p₂) := by
  have hΨ := repositionMap_props S iso
  rw [Set.disjoint_left]
  rintro _ ⟨x₁, ⟨_, ⟨_, ⟨z₁, rfl⟩, rfl⟩, rfl⟩, rfl⟩ ⟨x₂, ⟨_, ⟨_, ⟨z₂, rfl⟩, rfl⟩, rfl⟩, hEq⟩
  have hΨeq : S.repositionMap iso (handleToBall4 ((S.carvedSeq i).ballEmb p₂ z₂)) =
      S.repositionMap iso (handleToBall4 ((S.carvedSeq i).ballEmb p₁ z₁)) :=
    Subtype.ext hEq
  have hrel := hΨ.2.2.2.1 _ _ hΨeq
  rcases (S.sliceLimitDecomp_rel_handleToBall4_iff _ _).mp hrel with hEq' | ⟨h2l, h1l, hpath⟩
  · exact Set.disjoint_left.mp ((S.carvedSeq i).ballEmb_pairwiseDisjoint hne)
      ⟨z₁, hEq'.symm⟩ ⟨z₂, rfl⟩
  · have h1p : S.sliceLimitPath h1l i = p₁ := by
      by_contra hne1
      exact Set.disjoint_left.mp ((S.carvedSeq i).ballEmb_pairwiseDisjoint hne1)
        ((S.carvedSeq i).openCarve_subset_ballRange _ (S.sliceLimitPath_mem_openCarve h1l i)) ⟨z₁, rfl⟩
    have h2p : S.sliceLimitPath h2l i = p₂ := by
      by_contra hne2
      exact Set.disjoint_left.mp ((S.carvedSeq i).ballEmb_pairwiseDisjoint hne2)
        ((S.carvedSeq i).openCarve_subset_ballRange _ (S.sliceLimitPath_mem_openCarve h2l i)) ⟨z₂, rfl⟩
    exact hne (h1p.symm.trans ((hpath i).symm.trans h2p))

private lemma repositionedStageEuc_nonempty
 (i : ℕ)
    (p : {p : List ℕ // p ∈ (S.paths i).toFinset}) :
    (S.repositionedStageEuc iso i p).Nonempty :=
  ⟨(S.repositionMap iso (handleToBall4 ((S.carvedSeq i).ballEmb p
      (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩))) : Euc 4),
    ⟨_, ⟨_, ⟨_, ⟨_, rfl⟩, rfl⟩, rfl⟩, rfl⟩⟩

/-- A collared defining sequence for the repositioned carved stages. -/
def collaredDefiningSequence (localShrink : S.HasLocalShrinking iso) : CollaredDefiningSequence := by
  classical
  let st : ℕ → Finset (Set (Euc 4)) := fun i =>
    Finset.univ.image (S.repositionedStageEuc iso i)
  have hmem_iff : ∀ i Δ, Δ ∈ st i ↔
      ∃ p : {p : List ℕ // p ∈ (S.paths i).toFinset},
        S.repositionedStageEuc iso i p = Δ := fun i Δ => by
    simp [st]
  refine
    { stage := st
      subset_ball4 := fun i Δ hΔ => by
        rcases (hmem_iff i Δ).mp hΔ with ⟨p, rfl⟩
        rintro _ ⟨x, -, rfl⟩; exact x.2
      pairwiseDisjoint := fun i => by
        intro Δ₁ hΔ₁ Δ₂ hΔ₂ hne
        rcases (hmem_iff i Δ₁).mp (Finset.mem_coe.mp hΔ₁) with ⟨p₁, rfl⟩
        rcases (hmem_iff i Δ₂).mp (Finset.mem_coe.mp hΔ₂) with ⟨p₂, rfl⟩
        exact repositionedStageEuc_disjoint S iso i (fun h => hne (by rw [h]))
      nested_ball4 := fun i Δ' hΔ' => by
        rcases (hmem_iff (i + 1) Δ').mp hΔ' with ⟨q, rfl⟩
        let p := S.parent i q
        refine ⟨S.repositionedStageEuc iso i p, (hmem_iff i _).mpr ⟨p, rfl⟩, ?_⟩
        have hopen : IsOpen (S.repositionMap iso '' (handleToBall4 '' (S.carvedSeq i).openCarve p)) :=
          openCarve_repositioned_isOpen S iso i p
        have hsub_open : S.repositionMap iso '' S.carvedBall4 (i + 1) q ⊆
            S.repositionMap iso '' (handleToBall4 '' (S.carvedSeq i).openCarve p) :=
          Set.image_mono (Set.image_mono (S.nextCarved_nested i q))
        have hopen_sub : S.repositionMap iso '' (handleToBall4 '' (S.carvedSeq i).openCarve p) ⊆
            ((↑) : Ball4 → Euc 4) ⁻¹' S.repositionedStageEuc iso i p := by
          intro x hx
          exact ⟨x, Set.image_mono (Set.image_mono ((S.carvedSeq i).openCarve_subset_ballRange p)) hx, rfl⟩
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x, interior_maximal hopen_sub hopen (hsub_open hx), rfl⟩
      collarExt_ball := fun i Δ =>
        (collarExtBall S iso localShrink i ((hmem_iff i Δ.1).mp Δ.2).choose).1
      collarExt_ball_carrier := fun i Δ => by
        have h := (collarExtBall S iso localShrink i ((hmem_iff i Δ.1).mp Δ.2).choose).2.1
        rw [h, ((hmem_iff i Δ.1).mp Δ.2).choose_spec]
      collarExt_ball_openCore := fun i Δ => by
        have h := (collarExtBall S iso localShrink i ((hmem_iff i Δ.1).mp Δ.2).choose).2.2
        rw [h, ((hmem_iff i Δ.1).mp Δ.2).choose_spec] }

/-- The collared sequence realizes the repositioned slice-disc decomposition. -/
theorem collaredDefiningSequence_rel (localShrink : S.HasLocalShrinking iso) (x y : Ball4) :
    (S.collaredDefiningSequence iso localShrink).ball4Decomp.rel x y ↔
      (repositionedDecomp standardBall4Collar isEmbedding_standardBall4Collar
        iso.H iso.G_inf S.sliceLimitDecomp iso.hfib).rel x y := by
  classical
  let Ψ := S.repositionMap iso
  have hΨ := repositionMap_props S iso
  let CS := S.collaredDefiningSequence iso localShrink
  let D' := repositionedDecomp standardBall4Collar isEmbedding_standardBall4Collar
    iso.H iso.G_inf S.sliceLimitDecomp iso.hfib
  -- Helper: `Ψ '' (⋂ i, B_i) = ⋂ i, Ψ '' B_i` for any antitone sequence of compact sets `B_i ⊆ Ball4`.
  have hΨ_iInter : ∀ (B : ℕ → Set Ball4), (∀ i, B (i + 1) ⊆ B i) → (∀ i, IsCompact (B i)) →
      Ψ '' (⋂ i, B i) = ⋂ i, Ψ '' B i := fun B hanti hcpt => by
    apply Subset.antisymm
    · exact Set.image_iInter_subset B Ψ
    · intro z hz
      have hne : ∀ i, (B i ∩ Ψ ⁻¹' {z}).Nonempty := fun i => by
        rcases mem_iInter.mp hz i with ⟨w, hwB, hwz⟩
        exact ⟨w, hwB, hwz⟩
      have hcl : IsClosed (Ψ ⁻¹' {z}) := isClosed_singleton.preimage hΨ.1
      obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        (fun i => B i ∩ Ψ ⁻¹' {z})
        (fun i => Set.inter_subset_inter_left _ (hanti i))
        hne
        ((hcpt 0).inter_right hcl)
        (fun i => (hcpt i).isClosed.inter hcl)
      exact ⟨w, mem_iInter.mpr fun i => (mem_iInter.mp hw i).1, (mem_iInter.mp hw 0).2⟩
  have hcarved_anti (i : ℕ)
      (q : {p : List ℕ // p ∈ (S.paths (i + 1)).toFinset})
      (p : {p : List ℕ // p ∈ (S.paths i).toFinset})
      (hp : S.parent i q = p) :
      Set.range ((S.carvedSeq (i + 1)).ballEmb q) ⊆ Set.range ((S.carvedSeq i).ballEmb p) := by
    subst p
    exact (S.nextCarved_nested i q).trans ((S.carvedSeq i).openCarve_subset_ballRange _)
  have hElemEq : CS.ball4Decomp.elements = D'.elements := by
    have hDE : D'.elements = (fun Δ => Ψ '' Δ) '' S.sliceLimitDecomp.elements := rfl
    rw [hDE, S.sliceLimitDecomp_elements]
    ext E
    constructor
    · rintro ⟨f, hf, hf_anti, rfl⟩
      have hch : ∀ i, ∃ p : {p : List ℕ // p ∈ (S.paths i).toFinset},
          S.repositionedStageEuc iso i p = f i := fun i => by
        simpa [CS, collaredDefiningSequence] using hf i
      choose p hp using hch
      have hp_parent : ∀ i, S.parent i (p (i + 1)) = p i := fun i => by
        let par := S.parent i (p (i + 1))
        have hsub_par : S.repositionedStageEuc iso (i + 1) (p (i + 1)) ⊆
            S.repositionedStageEuc iso i par :=
          Set.image_mono (Set.image_mono (Set.image_mono
            ((S.nextCarved_nested i (p (i + 1))).trans
              ((S.carvedSeq i).openCarve_subset_ballRange par))))
        have hsub_pi : S.repositionedStageEuc iso (i + 1) (p (i + 1)) ⊆
            S.repositionedStageEuc iso i (p i) := by
          rw [hp (i + 1), hp i]; exact hf_anti i
        obtain ⟨z, hz⟩ := repositionedStageEuc_nonempty S iso (i + 1) (p (i + 1))
        have hpar_eq : par = p i := by
          by_contra hne
          exact Set.disjoint_left.mp (repositionedStageEuc_disjoint S iso i hne)
            (hsub_par hz) (hsub_pi hz)
        exact hpar_eq
      have hB_anti : ∀ i, S.carvedBall4 (i + 1) (p (i + 1)) ⊆ S.carvedBall4 i (p i) := fun i => by
        exact Set.image_mono (hcarved_anti i _ _ (hp_parent i))
      have hB_cpt : ∀ i, IsCompact (S.carvedBall4 i (p i)) := fun i =>
        ((S.carvedSeq i).isCompact_ballRange (p i)).image handleToBall4.continuous
      have hB_ne : ∀ i, (S.carvedBall4 i (p i)).Nonempty := fun i =>
        ⟨handleToBall4 ((S.carvedSeq i).ballEmb (p i)
          (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩)),
          ⟨_, ⟨_, rfl⟩, rfl⟩⟩
      obtain ⟨x₀, hx₀⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        (fun i => S.carvedBall4 i (p i)) hB_anti hB_ne (hB_cpt 0) (fun i => (hB_cpt i).isClosed)
      let q₀ : StandardHandleH := handleToBall4.symm x₀
      have hq₀_ball : ∀ i, q₀ ∈ Set.range ((S.carvedSeq i).ballEmb (p i)) := fun i => by
        rcases mem_iInter.mp hx₀ i with ⟨r, hr, hrx⟩
        have : r = q₀ := (handleToBall4.symm_apply_apply r).symm.trans (congrArg handleToBall4.symm hrx)
        exact this ▸ hr
      have hq₀_lim : q₀ ∈ S.sliceLimitSet := by
        rw [S.sliceLimitSet_eq]
        exact mem_iInter.mpr fun i => mem_iUnion.mpr ⟨p i, hq₀_ball i⟩
      have hq₀_path : ∀ i, S.sliceLimitPath hq₀_lim i = p i := fun i => by
        by_contra hne
        exact Set.disjoint_left.mp ((S.carvedSeq i).ballEmb_pairwiseDisjoint hne)
          ((S.carvedSeq i).openCarve_subset_ballRange _ (S.sliceLimitPath_mem_openCarve hq₀_lim i))
          (hq₀_ball i)
      refine ⟨handleToBall4 '' S.sliceLimitComponent hq₀_lim, ⟨q₀, hq₀_lim, rfl⟩, ?_⟩
      have hcomp_eq : handleToBall4 '' S.sliceLimitComponent hq₀_lim =
          ⋂ i, S.carvedBall4 i (p i) := by
        rw [S.sliceLimitComponent_eq]
        unfold carvedBall4
        rw [Set.image_iInter handleToBall4.bijective]
        congr 1; funext i; rw [hq₀_path i]
      change Ψ '' (handleToBall4 '' S.sliceLimitComponent _) = _
      rw [hcomp_eq, hΨ_iInter _ hB_anti hB_cpt]
      ext z
      simp only [mem_iInter, mem_preimage]
      refine forall_congr' fun i => ?_
      rw [← hp i]
      simp only [Ψ, repositionedStageEuc, mem_image, Subtype.val_inj, exists_eq_right]
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      let f : ℕ → Set (Euc 4) := fun i => S.repositionedStageEuc iso i (S.sliceLimitPath hq i)
      have hB_anti : ∀ i, S.carvedBall4 (i + 1) (S.sliceLimitPath hq (i + 1)) ⊆
          S.carvedBall4 i (S.sliceLimitPath hq i) := fun i =>
        Set.image_mono (hcarved_anti i _ _ (S.sliceLimitPath_parent hq i))
      have hf_anti : ∀ i, f (i + 1) ⊆ f i := fun i =>
        Set.image_mono (Set.image_mono (hB_anti i))
      have hB_cpt : ∀ i, IsCompact (S.carvedBall4 i (S.sliceLimitPath hq i)) := fun i =>
        ((S.carvedSeq i).isCompact_ballRange _).image handleToBall4.continuous
      refine ⟨f, fun i => Finset.mem_image_of_mem _ (Finset.mem_univ _), hf_anti, ?_⟩
      have hcomp_eq : handleToBall4 '' S.sliceLimitComponent hq =
          ⋂ i, S.carvedBall4 i (S.sliceLimitPath hq i) := by
        rw [S.sliceLimitComponent_eq]
        unfold carvedBall4
        exact Set.image_iInter handleToBall4.bijective _
      change Ψ '' (handleToBall4 '' S.sliceLimitComponent _) = _
      rw [hcomp_eq, hΨ_iInter _ hB_anti hB_cpt]
      ext z
      simp only [Ψ, mem_iInter, mem_preimage, f, repositionedStageEuc, mem_image,
        Subtype.val_inj, exists_eq_right]
  change (x = y ∨ ∃ E ∈ CS.ball4Decomp.elements, x ∈ E ∧ y ∈ E) ↔
    (x = y ∨ ∃ E ∈ D'.elements, x ∈ E ∧ y ∈ E)
  rw [hElemEq]


end SliceDiscCollarSequence

section SliceDiscCollaredSeq

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {N : Set M}
  {n : ℕ} {T₀ : OneStoreyCappedTower M (Set.range b.map) n}
  {hT₀_sub : T₀.carrier ⊆ N} {hDisjK : Disjoint T₀.carrier K_obs}
  {spec : RamifiedBWSpec} {hsched : spec.sched = bwSchedule skyscraperStageHeight}

/-- The canonical boundary-shrinking isotopy on `UnitSphere 4` associated with `spec`. -/
def sliceDiscBoundaryIsotopy (spec : RamifiedBWSpec)
    (hsched : spec.sched = bwSchedule skyscraperStageHeight) :
    TaperedBWBoundaryIsotopy spec verticalSolidTorusEmb :=
  taperedBWBoundaryIsotopy_of_not_summable spec hsched not_summable_skyscraperStageHeight
    verticalSolidTorusEmb isEmbedding_verticalSolidTorusEmb isOpen_verticalSolidTorusEmb_int

/-- The collar repositioning map `Ψ : Ball4 → Ball4` for `spec`. -/
def sliceDiscRepositionMap (spec : RamifiedBWSpec)
    (hsched : spec.sched = bwSchedule skyscraperStageHeight) : Ball4 → Ball4 :=
  collarRepositionMap standardBall4Collar
    (sliceDiscBoundaryIsotopy spec hsched).H
    (sliceDiscBoundaryIsotopy spec hsched).G_inf

/-- The `i`-th stage carved 4-ball inside `Ball4` for path `p`. -/
def sliceDiscCarvedBall4 (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (i : ℕ)
    (p : {p : List ℕ // p ∈ (spec.paths (S.depthSeq i)).toFinset}) : Set Ball4 :=
  handleToBall4 '' Set.range ((S.carvedSeq i).ballEmb p)

/-- The repositioned `i`-th stage subset `Δ_{i, p} := (↑) '' (Ψ '' B_{i, p}) ⊆ Ball4 ⊂ Euc 4`. -/
def sliceDiscRepositionedStageEuc (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (i : ℕ)
    (p : {p : List ℕ // p ∈ (spec.paths (S.depthSeq i)).toFinset}) : Set (Euc 4) :=
  ((↑) : Ball4 → Euc 4) '' (sliceDiscRepositionMap spec hsched '' sliceDiscCarvedBall4 S i p)


private def sliceDiscCollarSequence
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) : SliceDiscCollarSequence where
  paths i := spec.paths (S.depthSeq i)
  carvedSeq := S.carvedSeq
  parent i q := ⟨q.1.drop (S.depthSeq (i + 1) - S.depthSeq i),
    List.mem_toFinset.mpr (S.sliceDrop_mem_of_lt (Nat.lt_succ_self i) (List.mem_toFinset.mp q.2))⟩
  nextCarved_nested i q := S.nextCarved_nested (S.stageSeq i) q.1 (List.mem_toFinset.mp q.2)
  sliceLimitSet := S.sliceLimitSet
  sliceLimitPath := S.sliceLimitPath
  sliceLimitSet_eq := rfl
  sliceLimitPath_mem_openCarve := S.sliceLimitPath_mem_openCarve
  sliceLimitComponent := S.sliceLimitComponent
  sliceLimitComponent_eq := fun _ => rfl
  sliceLimitDecomp := S.sliceLimitDecomp
  sliceLimitDecomp_elements := rfl
  sliceLimitDecomp_rel_handleToBall4_iff := S.sliceLimitDecomp_rel_handleToBall4_iff

private def sliceDiscBoundaryShrinking
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    SliceDiscBoundaryShrinking (sliceDiscCollarSequence S).sliceLimitDecomp :=
  let iso := sliceDiscBoundaryIsotopy spec hsched
  ⟨iso.H, iso.hH_cont, iso.hH0, iso.G_inf, iso.hconv, fun u v =>
    (iso.hfib_bw u v).trans (S.sliceLimitDecomp_bdry_rel u v).symm⟩

private theorem sliceDiscHasLocalShrinking
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    (sliceDiscCollarSequence S).HasLocalShrinking (sliceDiscBoundaryShrinking S) := by
  intro i p
  let e := (S.carvedSeq i).ballEmb_verticalTrace_emb p
  have he := S.carved_verticalTrace_range_eq (S.stageSeq i) p
  have hstage : Set.range e.toFun ∈ spec.definingSequence.stage (S.depthSeq i) := by
    rw [he]
    exact Finset.mem_image_of_mem _ p.2
  have hbdry : Disjoint (e.toFun '' solidTorusBoundary)
      (spec.definingSequence.stageUnion (S.depthSeq i + 1)) := by
    rw [solidTorusEmb_boundary_eq_of_range_eq e (spec.emb p.1)
      ((S.carvedSeq i).ballEmb_verticalTrace_range_subset_int p) he]
    exact ramifiedBWSpec_boundary_disjoint_stageUnion_succ spec (List.mem_toFinset.mp p.2)
  obtain ⟨K, G, hK, h0, -, -, hconv, hfib⟩ :=
    shiftedBWBoundaryIsotopy_of_scholium spec.definingSequence
      (spec.mixedRamifiedBW_scholium_8_13 hsched not_summable_skyscraperStageHeight) e hstage hbdry
  refine ⟨K, G, hK, h0, hconv, fun u v => (hfib u v).trans ?_⟩
  change _ ↔
    (sliceDiscBoundaryIsotopy spec hsched).G_inf (verticalSolidTorusEmb (e.toFun u)) =
      (sliceDiscBoundaryIsotopy spec hsched).G_inf (verticalSolidTorusEmb (e.toFun v))
  rw [(sliceDiscBoundaryIsotopy spec hsched).hfib_bw]
  constructor
  · exact fun h => Or.inr ⟨e.toFun u, e.toFun v, rfl, rfl, h⟩
  · rintro (h | ⟨x, y, hx, hy, h⟩)
    · rw [isEmbedding_verticalSolidTorusEmb.injective h]
      exact spec.definingSequence.decomp.rel_refl _
    · rwa [← isEmbedding_verticalSolidTorusEmb.injective hx,
        ← isEmbedding_verticalSolidTorusEmb.injective hy]

/-- The collared defining sequence supplied by the carved stages. -/
def collaredDefiningSequence_of_sliceDiscStep
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) : CollaredDefiningSequence :=
  (sliceDiscCollarSequence S).collaredDefiningSequence
    (sliceDiscBoundaryShrinking S) (sliceDiscHasLocalShrinking S)

/-- The carved stages realize precisely the decomposition used for collar adding. -/
theorem collaredDefiningSequence_of_sliceDiscStep_rel
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (x y : Ball4) :
    (collaredDefiningSequence_of_sliceDiscStep S).ball4Decomp.rel x y ↔
      (repositionedDecomp standardBall4Collar isEmbedding_standardBall4Collar
        (sliceDiscBoundaryIsotopy spec hsched).H (sliceDiscBoundaryIsotopy spec hsched).G_inf
        S.sliceLimitDecomp (fun u v =>
          ((sliceDiscBoundaryIsotopy spec hsched).hfib_bw u v).trans
            (S.sliceLimitDecomp_bdry_rel u v).symm)).rel x y :=
  (sliceDiscCollarSequence S).collaredDefiningSequence_rel
    (sliceDiscBoundaryShrinking S) (sliceDiscHasLocalShrinking S) x y

/-- **UNCONDITIONAL `KirbyCollarAddingData` `(H4)` for EVERY Non-Contractible `SliceDiscTowerStep4D`**
(ZERO `collaredSeq` hypothesis needed!). -/
def unconditional_kirbyCollarAddingData_of_sliceDiscStep
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    KirbyCollarAddingData S.embedSky.carrier S.embedSky.interiorSetᶜ :=
  S.kirbyCollarAddingData_of_sliceDiscStep
    (collaredDefiningSequence_of_sliceDiscStep S)
    (collaredDefiningSequence_of_sliceDiscStep_rel S)

/-- **UNCONDITIONAL BKKPR Lemma 25.1 / 26.11 (The Collar Adding Lemma) for EVERY Non-Contractible
`SliceDiscTowerStep4D`**:
Attaching an external collar `∂S × [0, 1]` to ANY non-contractible squeezed skyscraper `S` yields
`Ball4` via a homeomorphism carrying the outer collar boundary `∂S × {1}` onto `∂Ball4`! -/
theorem unconditional_collarHomeo_of_sliceDiscStep
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    ∃ collarHomeo : AttachCollar S.embedSky.carrier (↑(S.embedSky.interiorSetᶜ) : Type) Subtype.val ≃ₜ Ball4,
      collarHomeo '' (Set.range fun b : (↑(S.embedSky.interiorSetᶜ) : Type) =>
          attachCollarInr (Subtype.val : (↑(S.embedSky.interiorSetᶜ) : Type) → S.embedSky.carrier) (b, 1)) =
        BallBdry 4 :=
  collarHomeo_of_kirbyCollarAdding (unconditional_kirbyCollarAddingData_of_sliceDiscStep S)

/-- Chapter 28 geometry on the squeezed slice-disc skyscraper. The collared defining
sequence is supplied by `collaredDefiningSequence_of_sliceDiscStep`. -/
structure SliceDiscCh28DesignGeometry
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) where
  /-- Attaching collar `c₋ : ∂₋S × I ↪ S`. -/
  collarMinusS : Set.range S.embedSky.attaching → I → S.embedSky.carrier
  collarMinusS_isEmbedding : Topology.IsEmbedding (Function.uncurry collarMinusS)
  collarMinusS_zero : ∀ p : Set.range S.embedSky.attaching, collarMinusS p 0 = p.1
  /-- BKKPR §28.3 binary skyscraper tree and word-branching multiplicities. -/
  tree : @SkyscraperBranchTree S.embedSky.carrier
    ((embeddedSkyscraperInducedMetric S.embedSky).replaceTopology
      (embeddedSkyscraperInducedMetric_top_eq S.embedSky).symm)
  branch : FinWord → ℕ
  /-- BKKPR §28.5 perturbed topological Red Blood Cell holes⁺ in `handleCoreOpen ⊆ D² × D²`. -/
  rbcData : PerturbedRBCHoleData branch
  /-- Closed design `Design_S ⊆ S` and dense finite-word sub-designs `D_fin`, `D_fin_H`. -/
  Design_S : Set S.embedSky.carrier
  isClosed_Design_S : IsClosed Design_S
  bdryS_subset_Design_S : S.embedSky.interiorSetᶜ ⊆ Design_S
  attachingCollarS_subset_Design_S : Set.range (Function.uncurry collarMinusS) ⊆ Design_S
  D_fin : Set S.embedSky.carrier
  D_fin_subset_Design_S : D_fin ⊆ Design_S
  closure_D_fin : closure D_fin = Design_S
  D_fin_H : Set StandardHandleH
  D_fin_H_subset_Design_H : D_fin_H ⊆ rbcData.toStandardHandleRBCData.Design_H
  closure_D_fin_H : closure D_fin_H = rbcData.toStandardHandleRBCData.Design_H
  /-- BKKPR §28.4 finite-word collar slices and finite-word bijection `e_fin : D_fin ≃ D_fin_H`. -/
  wordDom : FinWord → Set S.embedSky.carrier
  wordCollar : ∀ w : FinWord, wordDom w → I → S.embedSky.carrier
  wordCollar_mem_D_fin : ∀ (w : FinWord) (x : wordDom w) (t : I), wordCollar w x t ∈ D_fin
  wordSliceMap : ∀ w : FinWord, wordDom w → SolidTorus
  e_fin : D_fin ≃ D_fin_H
  hbasis_fwd : ∀ (x : S.embedSky.carrier) (ε : ℝ), 0 < ε →
    ∃ U : Set S.embedSky.carrier, IsOpen U ∧ x ∈ U ∧
      ∀ a₁ a₂ : D_fin, a₁.1 ∈ U → a₂.1 ∈ U → dist (e_fin a₁).1 (e_fin a₂).1 < ε
  hbasis_inv : ∀ (y : StandardHandleH) (ε : ℝ), 0 < ε →
    ∃ V : Set StandardHandleH, IsOpen V ∧ y ∈ V ∧
      ∀ b₁ b₂ : D_fin_H, b₁.1 ∈ V → b₂.1 ∈ V →
        @dist S.embedSky.carrier
          ((embeddedSkyscraperInducedMetric S.embedSky).replaceTopology
            (embeddedSkyscraperInducedMetric_top_eq S.embedSky).symm).toDist
          (e_fin.symm b₁).1 (e_fin.symm b₂).1 < ε
  e_fin_wordChart : ∀ (w : FinWord) (x : wordDom w) (t : I),
    (e_fin ⟨wordCollar w x t, wordCollar_mem_D_fin w x t⟩).1 =
      wordDesignPoint w (wordSliceMap w x) t
  closure_bdryS_inter_D_fin : closure (S.embedSky.interiorSetᶜ ∩ D_fin) = S.embedSky.interiorSetᶜ
  closure_handleBoundary_inter_D_fin_H : closure (HandleBoundary ∩ D_fin_H) = HandleBoundary
  e_fin_mem_handleBoundary_iff : ∀ a : D_fin,
    (e_fin a).1 ∈ HandleBoundary ↔ a.1 ∈ S.embedSky.interiorSetᶜ
  attachingCollarS_subset_D_fin : Set.range (Function.uncurry collarMinusS) ⊆ D_fin
  e_fin_collarMinus : ∀ (p : attachingRegion) (t : I),
    (e_fin ⟨collarMinusS (S.attachingHomeo p) t,
      attachingCollarS_subset_D_fin ⟨(S.attachingHomeo p, t), rfl⟩⟩).1 =
      collarMinus (attachingRegionEquivH p) t
  /-- BKKPR §28.5 closed pairwise-disjoint gaps⁺ matching `rbcData.hole` across `D_fin`. -/
  gapPlus : HoleIndex branch → Set S.embedSky.carrier
  gapPlus_closed : ∀ idx : HoleIndex branch, IsClosed (gapPlus idx)
  gapPlus_pairwiseDisjoint : Pairwise fun idx₁ idx₂ => Disjoint (gapPlus idx₁) (gapPlus idx₂)
  gapPlus_subset_branchBall : ∀ idx : HoleIndex branch,
    ∃ B ∈ @SkyscraperBranchTree.branchBalls S.embedSky.carrier
      ((embeddedSkyscraperInducedMetric S.embedSky).replaceTopology
        (embeddedSkyscraperInducedMetric_top_eq S.embedSky).symm) tree idx.1,
      gapPlus idx ⊆ B
  gapPlus_dense_S : ∀ idx : HoleIndex branch,
    closure (gapPlus idx ∩ D_fin) = gapPlus idx ∩ Design_S
  hole_dense_H : ∀ idx : HoleIndex branch,
    closure (rbcData.hole idx ∩ D_fin_H) =
      rbcData.hole idx ∩ rbcData.toStandardHandleRBCData.Design_H
  gapPlus_compat_fin : ∀ (a : D_fin) (idx : HoleIndex branch),
    a.1 ∈ gapPlus idx ↔ (e_fin a).1 ∈ rbcData.hole idx
  gapPlus_cover : ∀ x : S.embedSky.carrier, x ∉ Design_S →
    ∃ idx : HoleIndex branch, x ∈ gapPlus idx

/-- Supply the collar-adding sequence and its relation to the Chapter 28 design extension. -/
def SliceDiscCh28DesignGeometry.toExtension
    {S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched}
    (G : SliceDiscCh28DesignGeometry S) : SliceDiscCh28DesignExtension S where
  collaredSeq := collaredDefiningSequence_of_sliceDiscStep S
  hCollaredSeq := collaredDefiningSequence_of_sliceDiscStep_rel S
  collarMinusS := G.collarMinusS
  collarMinusS_isEmbedding := G.collarMinusS_isEmbedding
  collarMinusS_zero := G.collarMinusS_zero
  tree := G.tree
  branch := G.branch
  rbcData := G.rbcData
  Design_S := G.Design_S
  isClosed_Design_S := G.isClosed_Design_S
  bdryS_subset_Design_S := G.bdryS_subset_Design_S
  attachingCollarS_subset_Design_S := G.attachingCollarS_subset_Design_S
  D_fin := G.D_fin
  D_fin_subset_Design_S := G.D_fin_subset_Design_S
  closure_D_fin := G.closure_D_fin
  D_fin_H := G.D_fin_H
  D_fin_H_subset_Design_H := G.D_fin_H_subset_Design_H
  closure_D_fin_H := G.closure_D_fin_H
  wordDom := G.wordDom
  wordCollar := G.wordCollar
  wordCollar_mem_D_fin := G.wordCollar_mem_D_fin
  wordSliceMap := G.wordSliceMap
  e_fin := G.e_fin
  hbasis_fwd := G.hbasis_fwd
  hbasis_inv := G.hbasis_inv
  e_fin_wordChart := G.e_fin_wordChart
  closure_bdryS_inter_D_fin := G.closure_bdryS_inter_D_fin
  closure_handleBoundary_inter_D_fin_H := G.closure_handleBoundary_inter_D_fin_H
  e_fin_mem_handleBoundary_iff := G.e_fin_mem_handleBoundary_iff
  attachingCollarS_subset_D_fin := G.attachingCollarS_subset_D_fin
  e_fin_collarMinus := G.e_fin_collarMinus
  gapPlus := G.gapPlus
  gapPlus_closed := G.gapPlus_closed
  gapPlus_pairwiseDisjoint := G.gapPlus_pairwiseDisjoint
  gapPlus_subset_branchBall := G.gapPlus_subset_branchBall
  gapPlus_dense_S := G.gapPlus_dense_S
  hole_dense_H := G.hole_dense_H
  gapPlus_compat_fin := G.gapPlus_compat_fin
  gapPlus_cover := G.gapPlus_cover

end SliceDiscCollaredSeq

end UnconditionalLemma25_3

end Poincare4DModern.Core
