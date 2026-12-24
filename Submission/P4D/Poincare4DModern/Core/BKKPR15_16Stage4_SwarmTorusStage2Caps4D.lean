import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusAmbientCharts4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusCapControl4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusCapLoops4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Uniform cap-offset thresholds for the entire locally finite family

This module transports the centrality and body-complement conclusions
of the original signed filling certificates to sufficiently small
normal slices, simultaneously on every cap label. It does not assert
transport of signs, actual loop fillings, or second-stage surgery.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- Compactness gives a positive lower bound for the maximum normal
coordinate on any closed bad-pair set avoiding zero-normal pairs. -/
theorem swarm_closed_bad_pair_normal_bound
    {D : Set (StandardHandle × StandardHandle)} (hD : IsClosed D)
    (hzero : ∀ z ∈ D, (z.1.2 : Euc 2) ≠ 0 ∨ (z.2.2 : Euc 2) ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ p q : StandardHandle, ‖(p.2 : Euc 2)‖ < ε → ‖(q.2 : Euc 2)‖ < ε →
        (p,q) ∉ D := by
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let Φ : StandardHandle × StandardHandle → ℝ := fun z =>
    max ‖(z.1.2 : Euc 2)‖ ‖(z.2.2 : Euc 2)‖
  have hΦ : Continuous Φ :=
    (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).norm.max
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).norm
  by_cases h : D.Nonempty
  · obtain ⟨z, hz, hmin⟩ := hD.isCompact.exists_isMinOn h hΦ.continuousOn
    have hpos : 0 < Φ z := by
      rcases hzero z hz with h1 | h2
      · exact (norm_pos_iff.mpr h1).trans_le (le_max_left _ _)
      · exact (norm_pos_iff.mpr h2).trans_le (le_max_right _ _)
    exact ⟨Φ z, hpos, fun p q hp hq hpq => (not_lt_of_ge (hmin hpq)) (max_lt hp hq)⟩
  · exact ⟨1, zero_lt_one, fun p q _ _ hpq => h ⟨(p,q), hpq⟩⟩

section V4
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

variable (Qv : P1APreparedStage3Output_v4 η P)

/-- One index for the two prepared cap families. -/
abbrev SwarmV4CapLabel :=
  Σ k : Qv.Q.S.κ, PreparedCapIndex (Qv.Q.transverseSurface k)

/-- The actual original cap framing at a combined label. -/
def swarmV4CapMap (i : SwarmV4CapLabel Qv) : C(StandardHandle, M) :=
  (Qv.capSmooth i.1 i.2).disc.framing

/-- In a fixed pair of distinct cap framings, every sufficiently small
normal coincidence lies in the original certified body complement. -/
theorem swarm_small_distinct_cap_hits_avoid_body
    (i j : SwarmV4CapLabel Qv) (hne : i ≠ j) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p q : StandardHandle,
      ‖(p.2 : Euc 2)‖ < ε → ‖(q.2 : Euc 2)‖ < ε →
      swarmV4CapMap Qv i p = swarmV4CapMap Qv j q →
      swarmV4CapMap Qv i p ∉ Qv.Q.bodyObstacle_v4 := by
  let f := swarmV4CapMap Qv i
  let g := swarmV4CapMap Qv j
  let D : Set (StandardHandle × StandardHandle) :=
    {z | f z.1 = g z.2} ∩ {z | f z.1 ∈ Qv.Q.bodyObstacle_v4}
  have hD : IsClosed D :=
    (isClosed_eq (f.continuous.comp continuous_fst) (g.continuous.comp continuous_snd)).inter
      (Qv.swarm_bodyObstacle_v4_closed.preimage (f.continuous.comp continuous_fst))
  obtain ⟨ε, hε, hb⟩ := swarm_closed_bad_pair_normal_bound hD (by
    intro z hz
    by_contra! h
    have hp : z.1 = (z.1.1, ⟨0, mem_closedBall_self zero_le_one⟩) :=
      Prod.ext rfl (Subtype.ext h.1)
    have hq : z.2 = (z.2.1, ⟨0, mem_closedBall_self zero_le_one⟩) :=
      Prod.ext rfl (Subtype.ext h.2)
    have heq := hz.1
    have hbad := hz.2
    change f z.1 = g z.2 at heq
    change f z.1 ∈ Qv.Q.bodyObstacle_v4 at hbad
    rw [hp, hq] at heq
    rw [hp] at hbad
    exact Qv.swarm_distinct_cap_hit_avoids_body i.1 j.1 i.2 j.2 hne z.1.1 z.2.1 heq hbad)
  exact ⟨ε, hε, fun p q hp hq heq hbad => hb p q hp hq ⟨heq, hbad⟩⟩

/-- The analogous claim for different handle parameters in a single
original cap. Local injectivity is essential to compactness here. -/
theorem swarm_small_self_cap_hits_avoid_body (i : SwarmV4CapLabel Qv) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p q : StandardHandle, p ≠ q →
      ‖(p.2 : Euc 2)‖ < ε → ‖(q.2 : Euc 2)‖ < ε →
      swarmV4CapMap Qv i p = swarmV4CapMap Qv i q →
      swarmV4CapMap Qv i p ∉ Qv.Q.bodyObstacle_v4 := by
  let f := swarmV4CapMap Qv i
  let D : Set (StandardHandle × StandardHandle) :=
    {z | z.1 ≠ z.2 ∧ f z.1 = f z.2} ∩ {z | f z.1 ∈ Qv.Q.bodyObstacle_v4}
  have hD : IsClosed D :=
    (swarm_isClosed_offdiag_coincidences f (Qv.capSmooth i.1 i.2).disc.locally_injective).inter
      (Qv.swarm_bodyObstacle_v4_closed.preimage (f.continuous.comp continuous_fst))
  obtain ⟨ε, hε, hb⟩ := swarm_closed_bad_pair_normal_bound hD (by
    intro z hz
    by_contra! h
    have hp : z.1 = (z.1.1, ⟨0, mem_closedBall_self zero_le_one⟩) :=
      Prod.ext rfl (Subtype.ext h.1)
    have hq : z.2 = (z.2.1, ⟨0, mem_closedBall_self zero_le_one⟩) :=
      Prod.ext rfl (Subtype.ext h.2)
    have heq := hz.1.2
    have hbad := hz.2
    change f z.1 = f z.2 at heq
    change f z.1 ∈ Qv.Q.bodyObstacle_v4 at hbad
    rw [hp, hq] at heq
    rw [hp] at hbad
    have hne : z.1.1 ≠ z.2.1 := fun h => hz.1.1
      (hp.trans ((congrArg (fun x : ClosedD2 =>
        (x, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2))) h).trans hq.symm))
    exact Qv.swarm_self_cap_hit_avoids_body i.1 i.2 z.1.1 z.2.1 hne heq hbad)
  exact ⟨ε, hε, fun p q hne hp hq heq hbad => hb p q hp hq ⟨⟨hne, heq⟩, hbad⟩⟩

/-- The original cap framings, indexed individually rather than just
by Whitney label, are locally finite. -/
theorem swarm_v4_cap_framings_lf :
    LocallyFinite (fun i : SwarmV4CapLabel Qv => Set.range (swarmV4CapMap Qv i)) := by
  intro x
  obtain ⟨U, hU, hfin⟩ := Qv.Q.transverse_lf x
  refine ⟨U, hU, (hfin.sigma
    (t := fun k => (Set.univ : Set (PreparedCapIndex (Qv.Q.transverseSurface k))))
      (fun _ _ => Set.toFinite _)).subset ?_⟩
  intro i hi
  exact ⟨hi.mono (inter_subset_inter_left U (Qv.swarm_cap_range_sub_carrier i.1 i.2)),
    Set.mem_univ _⟩

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- A locally finite compact family permits simultaneous positive
per-index lower bounds for both directions of all intersecting pairs.
This avoids assuming the index family is finite or that a global
positive minimum exists. -/
theorem swarm_locallyFinite_pair_thresholds {I : Type} {A : I → Set M}
    (hlf : LocallyFinite A) (hcpt : ∀ i, IsCompact (A i))
    (d : I → I → ℝ) (hd : ∀ i j, 0 < d i j) :
    ∃ ε : I → ℝ, (∀ i, 0 < ε i) ∧ ∀ i j, (A i ∩ A j).Nonempty →
      ε i ≤ d i j ∧ ε j ≤ d i j := by
  classical
  have hneigh (i : I) : ∃ e : ℝ, 0 < e ∧
      ∀ j, (A j ∩ A i).Nonempty → e ≤ min (d i j) (d j i) := by
    let S := {j | (A j ∩ A i).Nonempty}
    have hS : S.Finite := hlf.finite_nonempty_inter_compact (hcpt i)
    have hb (s : Set I) (hs : s.Finite) : ∃ e : ℝ, 0 < e ∧
        ∀ j ∈ s, e ≤ min (d i j) (d j i) := by
      induction s, hs using Set.Finite.induction_on with
      | empty => exact ⟨1, zero_lt_one, by simp⟩
      | @insert j s _hj _hs ih =>
        obtain ⟨e, he, hb⟩ := ih
        refine ⟨min e (min (d i j) (d j i)), lt_min he (lt_min (hd i j) (hd j i)), ?_⟩
        intro l hl
        rcases Set.mem_insert_iff.mp hl with rfl | hl
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hb l hl)
    exact hb S hS
  choose ε hε hle using hneigh
  refine ⟨ε, hε, fun i j h => ?_⟩
  exact ⟨(hle i j (inter_comm (A i) (A j) ▸ h)).trans (min_le_left _ _),
    (hle j i h).trans (min_le_right _ _)⟩

/-- Simultaneous offset room for all cap sheets: every coincidence
between distinct original cap labels or distinct original handle
parameters is central on both sheets and avoids the closed original
body obstacle, provided each normal coordinate is below its own
positive bound. The allowance of different per-label bounds is
necessary for a locally finite but possibly infinite family. -/
theorem swarm_v4_simultaneous_cap_offset_clearance :
    ∃ ε : SwarmV4CapLabel Qv → ℝ, (∀ i, 0 < ε i) ∧
      ∀ (i j : SwarmV4CapLabel Qv) (p q : StandardHandle),
        (i,p) ≠ (j,q) →
        ‖(p.2 : Euc 2)‖ < ε i → ‖(q.2 : Euc 2)‖ < ε j →
        swarmV4CapMap Qv i p = swarmV4CapMap Qv j q →
        ‖(p.1 : Euc 2)‖ < 1 / 2 ∧ ‖(q.1 : Euc 2)‖ < 1 / 2 ∧
          swarmV4CapMap Qv i p ∉ Qv.Q.bodyObstacle_v4 := by
  classical
  have hpair (i j : SwarmV4CapLabel Qv) :
      ∃ d : ℝ, 0 < d ∧ ∀ p q : StandardHandle,
        (i,p) ≠ (j,q) →
        ‖(p.2 : Euc 2)‖ < d → ‖(q.2 : Euc 2)‖ < d →
        swarmV4CapMap Qv i p = swarmV4CapMap Qv j q →
        ‖(p.1 : Euc 2)‖ < 1 / 2 ∧ ‖(q.1 : Euc 2)‖ < 1 / 2 ∧
          swarmV4CapMap Qv i p ∉ Qv.Q.bodyObstacle_v4 := by
    by_cases h : i = j
    · subst j
      obtain ⟨a, ha, hcentral⟩ := Qv.swarm_small_cap_self_hits_central i.1 i.2
      obtain ⟨b, hb, hbody⟩ := swarm_small_self_cap_hits_avoid_body Qv i
      refine ⟨min a b, lt_min ha hb, ?_⟩
      intro p q hne hp hq heq
      have hpq : p ≠ q := fun h => hne (by rw [h])
      obtain ⟨h1,h2⟩ := hcentral p q hpq (hp.trans_le (min_le_left _ _))
        (hq.trans_le (min_le_left _ _)) heq
      exact ⟨h1,h2,hbody p q hpq (hp.trans_le (min_le_right _ _))
        (hq.trans_le (min_le_right _ _)) heq⟩
    · obtain ⟨a, ha, hcentral⟩ := Qv.swarm_small_cap_hits_central i.1 j.1 i.2 j.2 h
      obtain ⟨b, hb, hbody⟩ := swarm_small_distinct_cap_hits_avoid_body Qv i j h
      refine ⟨min a b, lt_min ha hb, ?_⟩
      intro p q _ hp hq heq
      obtain ⟨h1,h2⟩ := hcentral p q (hp.trans_le (min_le_left _ _))
        (hq.trans_le (min_le_left _ _)) heq
      exact ⟨h1,h2,hbody p q (hp.trans_le (min_le_right _ _))
        (hq.trans_le (min_le_right _ _)) heq⟩
  choose d hd hpair using hpair
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨ε, hε, hbound⟩ := swarm_locallyFinite_pair_thresholds
    (swarm_v4_cap_framings_lf Qv) (fun i => isCompact_range (swarmV4CapMap Qv i).continuous) d hd
  refine ⟨ε, hε, ?_⟩
  intro i j p q hne hp hq heq
  obtain ⟨h1, h2⟩ := hbound i j ⟨_, ⟨p,rfl⟩, ⟨q,heq.symm⟩⟩
  exact hpair i j p q hne (hp.trans_le h1) (hq.trans_le h2) heq


omit [SecondCountableTopology M] in
/-- The exact parallel-cap handle reparametrization keeps its base norm
and lies in the normal band of radius |offset| + ρ. Its normal second
coordinate is retained explicitly to discriminate different copies. -/
theorem SmoothCap4D.swarmParSubCap_handle_control
    {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (sgn : Bool) {o ρ : ℝ}
    (ho : |o| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    ∃ e : StandardHandle → StandardHandle, Function.Injective e ∧
      (∀ p, (C.swarmParSubCap sgn ho hρ0 hρ).disc.framing p = C.disc.framing (e p)) ∧
      (∀ p, ‖((e p).1 : Euc 2)‖ = ‖(p.1 : Euc 2)‖) ∧
      (∀ p, ‖((e p).2 : Euc 2)‖ ≤ |o| + ρ) ∧
      (∀ p, |((e p).2 : Euc 2) 1 - o| ≤ ρ) := by
  unfold SmoothCap4D.swarmParSubCap
  dsimp only
  refine ⟨_, ?_, fun _ => rfl, ?_, ?_, ?_⟩
  · intro p q h
    apply Prod.ext
    · apply Subtype.ext
      exact swarmPuncDiskDiffeo2D.toEquiv.injective
        (congrArg (fun z : StandardHandle => (z.1 : Euc 2)) h)
    · apply Subtype.ext
      ext i
      have hh := congrArg (fun z : StandardHandle => ((z.2 : Euc 2) i)) h
      fin_cases i
      · change ρ * (p.2 : Euc 2) 0 = ρ * (q.2 : Euc 2) 0 at hh
        exact mul_left_cancel₀ hρ0.ne' hh
      · change o + (if sgn then -ρ else ρ) * (p.2 : Euc 2) 1 =
          o + (if sgn then -ρ else ρ) * (q.2 : Euc 2) 1 at hh
        have hsgn : (if sgn then -ρ else ρ) ≠ 0 := by cases sgn <;> simp [hρ0.ne']
        exact mul_left_cancel₀ hsgn (add_left_cancel hh)
  · intro p
    exact norm_swarmPuncDiskDiffeo2D _
  · intro p
    change ‖(WithLp.toLp 2 ![ρ * (p.2 : Euc 2) 0, o + (if sgn then -ρ else ρ) *
      (p.2 : Euc 2) 1] : Euc 2)‖ ≤ |o| + ρ
    have heq : (WithLp.toLp 2 ![ρ * (p.2 : Euc 2) 0, o + (if sgn then -ρ else ρ) *
        (p.2 : Euc 2) 1] : Euc 2) =
        WithLp.toLp 2 ![0,o] + ρ • tgReflY2D (!sgn) (p.2 : Euc 2) := by
      ext i; fin_cases i <;> cases sgn <;> simp [tgReflY2D]
    have hbase : ‖(WithLp.toLp 2 ![0,o] : Euc 2)‖ = |o| := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [heq]
    calc
      _ ≤ ‖(WithLp.toLp 2 ![0,o] : Euc 2)‖ + ‖ρ • tgReflY2D (!sgn) (p.2 : Euc 2)‖ :=
        norm_add_le _ _
      _ = |o| + ρ * ‖(p.2 : Euc 2)‖ := by
        rw [hbase, norm_smul, Real.norm_of_nonneg hρ0.le, tgReflY2D_norm]
      _ ≤ |o| + ρ := by
        have h := mem_closedBall_zero_iff.mp p.2.2
        nlinarith
  · intro p
    change |o + (if sgn then -ρ else ρ) * (p.2 : Euc 2) 1 - o| ≤ ρ
    rw [add_sub_cancel_left, abs_mul]
    have hs : |if sgn then -ρ else ρ| = ρ := by cases sgn <;> simp [abs_of_pos hρ0]
    rw [hs]
    have h : |(p.2 : Euc 2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2)
    nlinarith

/-- Apply the simultaneous normal clearance theorem to arbitrary genuine
parallel subcaps. It covers distinct original labels and distinct offset
bands over the same label. The band separation distinguishes the two
original handle parameters, even when their base coordinates agree. -/
theorem swarm_v4_parallel_subcap_coincidences
    (ε : SwarmV4CapLabel Qv → ℝ)
    (hε : ∀ (i j : SwarmV4CapLabel Qv) (p q : StandardHandle),
        (i,p) ≠ (j,q) →
        ‖(p.2 : Euc 2)‖ < ε i → ‖(q.2 : Euc 2)‖ < ε j →
        swarmV4CapMap Qv i p = swarmV4CapMap Qv j q →
        ‖(p.1 : Euc 2)‖ < 1 / 2 ∧ ‖(q.1 : Euc 2)‖ < 1 / 2 ∧
          swarmV4CapMap Qv i p ∉ Qv.Q.bodyObstacle_v4)
    (i j : SwarmV4CapLabel Qv) (sgn₁ sgn₂ : Bool)
    {o₁ o₂ ρ₁ ρ₂ : ℝ} (ho₁ : |o₁| ≤ 1 / 2) (ho₂ : |o₂| ≤ 1 / 2)
    (hρ₁0 : 0 < ρ₁) (hρ₂0 : 0 < ρ₂) (hρ₁ : ρ₁ ≤ 1 / 32) (hρ₂ : ρ₂ ≤ 1 / 32)
    (h₁ : |o₁| + ρ₁ < ε i) (h₂ : |o₂| + ρ₂ < ε j)
    (hne : i ≠ j ∨ o₁ + ρ₁ < o₂ - ρ₂ ∨ o₂ + ρ₂ < o₁ - ρ₁) :
    ∀ p q : StandardHandle,
      ((Qv.capSmooth i.1 i.2).swarmParSubCap sgn₁ ho₁ hρ₁0 hρ₁).disc.framing p =
      ((Qv.capSmooth j.1 j.2).swarmParSubCap sgn₂ ho₂ hρ₂0 hρ₂).disc.framing q →
      ‖(p.1 : Euc 2)‖ < 1 / 2 ∧ ‖(q.1 : Euc 2)‖ < 1 / 2 ∧
      ((Qv.capSmooth i.1 i.2).swarmParSubCap sgn₁ ho₁ hρ₁0 hρ₁).disc.framing p ∉
        Qv.Q.bodyObstacle_v4 := by
  obtain ⟨e, _, he, hbase₁, hnorm₁, hband₁⟩ :=
    (Qv.capSmooth i.1 i.2).swarmParSubCap_handle_control sgn₁ ho₁ hρ₁0 hρ₁
  obtain ⟨f, _, hf, hbase₂, hnorm₂, hband₂⟩ :=
    (Qv.capSmooth j.1 j.2).swarmParSubCap_handle_control sgn₂ ho₂ hρ₂0 hρ₂
  intro p q hhit
  have hneq : (i, e p) ≠ (j, f q) := by
    intro h
    rcases hne with hne | hne | hne
    · exact hne (congrArg Prod.fst h)
    · have heq := congrArg (fun z : SwarmV4CapLabel Qv × StandardHandle =>
        (z.2.2 : Euc 2) 1) h
      linarith [(abs_le.mp (hband₁ p)).2, (abs_le.mp (hband₂ q)).1]
    · have heq := congrArg (fun z : SwarmV4CapLabel Qv × StandardHandle =>
        (z.2.2 : Euc 2) 1) h
      linarith [(abs_le.mp (hband₂ q)).2, (abs_le.mp (hband₁ p)).1]
  rw [he, hf] at hhit
  obtain ⟨hcent₁, hcent₂, hclear⟩ := hε i j (e p) (f q) hneq
    ((hnorm₁ p).trans_lt h₁) ((hnorm₂ q).trans_lt h₂) hhit
  rw [hbase₁] at hcent₁
  rw [hbase₂] at hcent₂
  exact ⟨hcent₁, hcent₂, he p ▸ hclear⟩


/-- The remaining self-copy case uses injectivity of the exact parallel
handle reparametrization. -/
theorem swarm_v4_parallel_subcap_self_coincidences
    (ε : SwarmV4CapLabel Qv → ℝ)
    (hε : ∀ (i j : SwarmV4CapLabel Qv) (p q : StandardHandle),
        (i,p) ≠ (j,q) →
        ‖(p.2 : Euc 2)‖ < ε i → ‖(q.2 : Euc 2)‖ < ε j →
        swarmV4CapMap Qv i p = swarmV4CapMap Qv j q →
        ‖(p.1 : Euc 2)‖ < 1 / 2 ∧ ‖(q.1 : Euc 2)‖ < 1 / 2 ∧
          swarmV4CapMap Qv i p ∉ Qv.Q.bodyObstacle_v4)
    (i : SwarmV4CapLabel Qv) (sgn : Bool)
    {o ρ : ℝ} (ho : |o| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (hsmall : |o| + ρ < ε i) :
    ∀ p q : StandardHandle, p ≠ q →
      ((Qv.capSmooth i.1 i.2).swarmParSubCap sgn ho hρ0 hρ).disc.framing p =
      ((Qv.capSmooth i.1 i.2).swarmParSubCap sgn ho hρ0 hρ).disc.framing q →
      ‖(p.1 : Euc 2)‖ < 1 / 2 ∧ ‖(q.1 : Euc 2)‖ < 1 / 2 ∧
      ((Qv.capSmooth i.1 i.2).swarmParSubCap sgn ho hρ0 hρ).disc.framing p ∉
        Qv.Q.bodyObstacle_v4 := by
  obtain ⟨e, hinj, he, hbase, hnorm, _⟩ :=
    (Qv.capSmooth i.1 i.2).swarmParSubCap_handle_control sgn ho hρ0 hρ
  intro p q hne hhit
  have hneq : (i, e p) ≠ (i, e q) :=
    fun h => hne (hinj (congrArg Prod.snd h))
  rw [he, he] at hhit
  obtain ⟨hcent₁, hcent₂, hclear⟩ := hε i i (e p) (e q) hneq
    ((hnorm p).trans_lt hsmall) ((hnorm q).trans_lt hsmall) hhit
  rw [hbase] at hcent₁ hcent₂
  exact ⟨hcent₁, hcent₂, he p ▸ hclear⟩

/-- A positive per-Whitney bound on the offset parameter α that suffices
for *both* actual parallel basis subcaps, whose offsets are ±8α.
Thus the selection of parallel torus bands can be made after all the
global cap-offset thresholds, not before them. -/
theorem swarm_cap_bound_for_torus_offsets
    (ε : SwarmV4CapLabel Qv → ℝ) (hε : ∀ i, 0 < ε i) :
    ∃ a : Qv.Q.S.κ → ℝ, (∀ k, 0 < a k) ∧
      ∀ (k : Qv.Q.S.κ) {α ρ : ℝ}, 0 < α → α ≤ a k → ρ ≤ α / 8 →
        |8 * α| + ρ < ε ⟨k, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)⟩ ∧
        |-(8 * α)| + ρ < ε ⟨k, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)⟩ := by
  let a (k : Qv.Q.S.κ) :=
    min (ε ⟨k, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)⟩)
        (ε ⟨k, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)⟩) / 10
  refine ⟨a, fun k => div_pos (lt_min (hε _) (hε _)) (by norm_num), ?_⟩
  intro k α ρ hα ha hρ
  have h1 := min_le_left (ε ⟨k, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)⟩)
    (ε ⟨k, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)⟩)
  have h2 := min_le_right (ε ⟨k, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)⟩)
    (ε ⟨k, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)⟩)
  dsimp only [a] at ha
  rw [abs_neg, abs_of_pos (by positivity : 0 < 8 * α)]
  exact ⟨by linarith, by linarith⟩

end V4

#print axioms swarm_closed_bad_pair_normal_bound
#print axioms swarm_small_distinct_cap_hits_avoid_body
#print axioms swarm_small_self_cap_hits_avoid_body
#print axioms swarm_v4_cap_framings_lf
#print axioms swarm_locallyFinite_pair_thresholds
#print axioms swarm_v4_simultaneous_cap_offset_clearance
#print axioms SmoothCap4D.swarmParSubCap_handle_control
#print axioms swarm_v4_parallel_subcap_coincidences
#print axioms swarm_v4_parallel_subcap_self_coincidences
#print axioms swarm_cap_bound_for_torus_offsets

end Poincare4DModern.Core
