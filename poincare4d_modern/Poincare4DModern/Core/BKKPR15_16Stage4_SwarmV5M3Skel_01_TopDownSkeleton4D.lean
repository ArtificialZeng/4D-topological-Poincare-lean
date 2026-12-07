import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_04HToFinalSeal_Part2A_LocalPatchTransportAndR2Audit4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Canon4D

/-!
# AGY #65 — Fast Top-Down R3 M3 Skeleton & Missing-Field Audit (`SwarmV5M3Skel_01_TopDownSkeleton4D`)

Top-down skeleton for **Milestone M3 (`SwarmW13M3Hyp`)** on R3
(`Part2A_LocalPatchTransportAndR2Audit4D.lean`) targeting `SwarmV5TubedCapsPackage m2.S3'`
(`SwarmTorusV5Canon4D.lean`), per `coord_lead/W2/CLAUDE_LEAD_MSG_05.md` §3.

- **Section 1**: Direct R3 corollaries (`m2.sym` inherits all 6 `pre.env_*` properties, `base.U`
  avoids `pre.sym_q`, `base.U ∩ m2.W'` hits lie in `{‖y‖ < bandStart}`, `open_disj_bdy`).
- **Section 2**: Mechanically stage-partitioned missing inputs:
  `SwarmV5M3MissingBase base` (**BASE**, 3), `SwarmV5M3MissingM1 base pre` (**M1**, 5),
  `SwarmV5M3MissingM2 base pre m2` (**M2**, 11), bundled in `SwarmV5M3MissingInputs`.
- **Section 3**: 4 minimal geometric sub-lemmas (`SwarmV5M3Sublemmas`), 30-field assembly of
  `SwarmV5TubedCapsPackage m2.S3'` (25/30 derived directly from R3 + `miss` + M3.1),
  `swarmV5M3Skel_m3_of_sublemmas`, and `swarmV5M3Skel_m4_p1aWhitneyCompletionHyp_v5_canon`.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section R3DerivedCorollaries
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

lemma swarmV5M3Skel_sym_framing_subset_env {base : SwarmV5PreparedBase_R2 η_fill P A}
    {pre : SwarmW13M1PreSymFamily base} (m2 : SwarmW13M2PushedWhitney base pre) (k : base.B.S3.S.κ) :
    Set.range (m2.sym k).sphere.framing ⊆ pre.closedEnvelope k :=
  (m2.sym k).framing_subset.trans (Set.union_subset_union_right _ (Set.image_mono Metric.ball_subset_closedBall))
lemma swarmV5M3Skel_sym_avoid_obs {base : SwarmV5PreparedBase_R2 η_fill P A}
    {pre : SwarmW13M1PreSymFamily base} (m2 : SwarmW13M2PushedWhitney base pre) (k : base.B.S3.S.κ) :
    Disjoint (Set.range (m2.sym k).sphere.framing) (stage3WhitneyObstacle P base.B.S3.S.F') :=
  (pre.env_avoid_obs k).mono_left (swarmV5M3Skel_sym_framing_subset_env m2 k)
lemma swarmV5M3Skel_sym_avoid_collar {base : SwarmV5PreparedBase_R2 η_fill P A}
    {pre : SwarmW13M1PreSymFamily base} (m2 : SwarmW13M2PushedWhitney base pre) (k l : base.B.S3.S.κ) :
    Disjoint (Set.range (m2.sym k).sphere.framing) (Set.range (base.B.S3.S.outerCollar l).collarMap) :=
  (pre.env_avoid_collar k l).mono_left (swarmV5M3Skel_sym_framing_subset_env m2 k)
lemma swarmV5M3Skel_sym_avoid_orig_body_punc {base : SwarmV5PreparedBase_R2 η_fill P A}
    {pre : SwarmW13M1PreSymFamily base} (m2 : SwarmW13M2PushedWhitney base pre) (k l : base.B.S3.S.κ) :
    Disjoint (Set.range (m2.sym k).sphere.framing)
      ((base.B.S3.pkg.lift l).model.toThickened.thickening ∪ Set.range (base.B.S3.pkg.lift l).punctureCap.disc.framing) :=
  (pre.env_avoid_orig_body_punc k l).mono_left (swarmV5M3Skel_sym_framing_subset_env m2 k)
lemma swarmV5M3Skel_sym_avoid_outer_meridian {base : SwarmV5PreparedBase_R2 η_fill P A}
    {pre : SwarmW13M1PreSymFamily base} (m2 : SwarmW13M2PushedWhitney base pre) (k l : base.B.S3.S.κ) (b : Bool) :
    Disjoint (Set.range (m2.sym k).sphere.framing)
      (base.B.S3.pkg.rawMeridianFraming l b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) :=
  (pre.env_avoid_outer_meridian k l b).mono_left (swarmV5M3Skel_sym_framing_subset_env m2 k)
lemma swarmV5M3Skel_sym_lf {base : SwarmV5PreparedBase_R2 η_fill P A}
    {pre : SwarmW13M1PreSymFamily base} (m2 : SwarmW13M2PushedWhitney base pre) :
    LocallyFinite fun k => Set.range (m2.sym k).sphere.framing :=
  pre.env_lf.subset (swarmV5M3Skel_sym_framing_subset_env m2)
lemma swarmV5M3Skel_sym_small {base : SwarmV5PreparedBase_R2 η_fill P A}
    {pre : SwarmW13M1PreSymFamily base} (m2 : SwarmW13M2PushedWhitney base pre) (k : base.B.S3.S.κ) :
    HasControlDiameter r (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega))
      (Set.range (m2.sym k).sphere.framing) :=
  (pre.env_small k).mono (swarmV5M3Skel_sym_framing_subset_env m2 k)

lemma swarmV5M3Skel_cap_avoid_sym_q {base : SwarmV5PreparedBase_R2 η_fill P A}
    (pre : SwarmW13M1PreSymFamily base) (k l : base.B.S3.S.κ) (b : Bool) (x : ClosedD2) :
    (if b then (base.U.meridianB_tubed k).core else (base.U.meridianA_tubed k).core) x ≠ pre.sym_q l := by
  intro hEq
  have hmem_ball2 : DiffTop.cliffordParam 1 (0, 0) ∈ Metric.ball (0 : Euc4) 2 := by
    rw [mem_ball_zero_iff]
    have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [DiffTop.cliffordParam, Real.cos_zero, Real.sin_zero]; norm_num
    nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
  have hmem_cap : pre.sym_q l ∈ Set.range
      (if b then (base.U.meridianB_tubed k).framing else (base.U.meridianA_tubed k).framing) := by
    refine ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), ?_⟩; cases b <;> exact hEq
  exact Set.disjoint_left.mp (pre.U_cap_avoid_chart k l b) hmem_cap ⟨_, hmem_ball2, rfl⟩

lemma swarmV5M3Skel_cap_whitney_hit_lt_band {base : SwarmV5PreparedBase_R2 η_fill P A}
    {pre : SwarmW13M1PreSymFamily base} (m2 : SwarmW13M2PushedWhitney base pre)
    (k l : base.B.S3.S.κ) (b : Bool) (x y : ClosedD2)
    (hHit : (if b then (base.U.meridianB_tubed k).core else (base.U.meridianA_tubed k).core) x = (m2.W' l).core y) :
    ‖(y : Euc 2)‖ < base.B.S3.bandStart l := by
  by_contra hge; push Not at hge
  let p0 : StandardHandle := (y, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hband : (m2.W' l).core y = (base.B.S3.S.whitney l).framing p0 := m2.hW'_band_eq l p0 hge
  cases b
  · exact Set.disjoint_left.mp (pre.U_cap_avoid_whitney_band k l false) ⟨x, hHit.trans hband⟩ ⟨p0, hge, rfl⟩
  · exact Set.disjoint_left.mp (pre.U_cap_avoid_whitney_band k l true) ⟨x, hHit.trans hband⟩ ⟨p0, hge, rfl⟩

private lemma swarmV5M3Skel_open_disj_bdy {base : SwarmV5PreparedBase_R2 η_fill P A}
    (k : base.B.S3.S.κ) (b : Bool)
    (D : CInfFramedDisc (preparedWeakenBoundary
      (if b then (base.B.S3.pkg.lift k).model.toThickened.basisB ((0 : Fin 1).cast (base.B.S3.pkg.lift k).genus_one.symm)
       else (base.B.S3.pkg.lift k).model.toThickened.basisA ((0 : Fin 1).cast (base.B.S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle base.B.S3.S)))
    (added : Set M)
    (hcases : ∀ p : StandardHandle, D.framing p = base.B.S3.pkg.rawMeridianFraming k b p ∨ D.framing p ∈ added)
    (hadd_out : Disjoint added
      (base.B.S3.pkg.rawMeridianFraming k b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})) :
    Disjoint (D.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (Set.range (if b then ((base.B.S3.pkg.lift k).model.toThickened.basisB
          ((0 : Fin 1).cast (base.B.S3.pkg.lift k).genus_one.symm)).map
        else ((base.B.S3.pkg.lift k).model.toThickened.basisA
          ((0 : Fin 1).cast (base.B.S3.pkg.lift k).genus_one.symm)).map)) := by
  rw [Set.disjoint_left]; rintro _ ⟨p, hp_open, rfl⟩ ⟨q, hq⟩
  have hq_norm : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  have hp_lt : ‖(p.1 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hp_open
  have hq_mer : base.B.S3.pkg.rawMeridianFraming k b q.1 = D.framing p := by
    cases b
    · exact ((base.B.S3.pkg.lift k).meridianA.agrees_boundary q).trans hq
    · exact ((base.B.S3.pkg.lift k).meridianB.agrees_boundary q).trans hq
  rcases hcases p with hraw | hadd
  · have hpq : p = q.1 := by
      cases b
      · exact base.B.S3.pkg.meridianA_framing_injective k (hraw.symm.trans hq_mer.symm)
      · exact base.B.S3.pkg.meridianB_framing_injective k (hraw.symm.trans hq_mer.symm)
    rw [hpq] at hp_lt; linarith
  · exact Set.disjoint_left.mp hadd_out hadd ⟨q.1, show (1 / 2 : ℝ) ≤ ‖(q.1.1 : Euc 2)‖ by linarith, hq_mer⟩

private def swarmV5M3SkelLiftCap {Obs : Set M} {hKObs : K ⊆ Obs} {b : FramedDiskBoundary M Obs}
    (D : CInfFramedDisc (preparedWeakenBoundary b hKObs)) (hclear : Disjoint (Set.range D.framing) Obs)
    (hbij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hopen : Disjoint (D.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) (Set.range b.map)) :
    SmoothCap4D b where
  disc := swarmW04CReobstacle D b (fun _ => rfl) hclear
  bij_fderiv := hbij
  open_disj_bdy := hopen
end R3DerivedCorollaries

/-! ## Section 2: Stage-Partitioned Missing Inputs (`BASE` / `M1` / `M2`) -/

section MissingInputs
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

private def swarmV5M3SkelBdyParam (z : BoundaryS1) : Set.Icc (0 : ℝ) 1 :=
  ⟨(1 - z.1 0) / 2, by
    have h0 : |z.1 0| ≤ 1 := by
      have h1 : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
      exact (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z.1 0 : |z.1 0| ≤ ‖z.1‖).trans h1.le
    rw [abs_le] at h0; constructor <;> linarith⟩

abbrev swarmV5M3SkelUCore (base : SwarmV5PreparedBase_R2 η_fill P A) (k : base.B.S3.S.κ) (b : Bool) : C(ClosedD2, M) :=
  if b then (base.U.meridianB_tubed k).core else (base.U.meridianA_tubed k).core

/-- Canonical 1D pairing-segment set in `ClosedD2` for `base.U`'s Clause-6 involutions (`BASE`). -/
def swarmV5M3SkelUSegSet (base : SwarmV5PreparedBase_R2 η_fill P A) (k : base.B.S3.S.κ) (b : Bool) : Set ClosedD2 :=
  (⋃ (l : base.B.S3.S.κ) (b' : Bool) (hne : (k, b) ≠ (l, b'))
      (p : {p : ClosedD2 × ClosedD2 | swarmV5M3SkelUCore base k b p.1 = swarmV5M3SkelUCore base l b' p.2}),
      Set.range (closedD2SegPath p.1.1 (Classical.choose (base.U.distinct_pair_fill k l b b' hne) p).1.1)) ∪
  (⋃ (l : base.B.S3.S.κ) (b' : Bool) (hne : (l, b') ≠ (k, b))
      (p : {p : ClosedD2 × ClosedD2 | swarmV5M3SkelUCore base l b' p.1 = swarmV5M3SkelUCore base k b p.2}),
      Set.range (closedD2SegPath p.1.2 (Classical.choose (base.U.distinct_pair_fill l k b' b hne) p).1.2)) ∪
  (⋃ (p : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ swarmV5M3SkelUCore base k b p.1 = swarmV5M3SkelUCore base k b p.2}),
      Set.range (closedD2SegPath p.1.1 (Classical.choose (base.U.self_pair_fill k b) p).1.1) ∪
      Set.range (closedD2SegPath p.1.2 (Classical.choose (base.U.self_pair_fill k b) p).1.2))

/-- **Missing M3 Inputs — Earliest Stage `BASE`** (depend ONLY on `base`; `pre`, `m2` not in scope). -/
structure SwarmV5M3MissingBase (base : SwarmV5PreparedBase_R2 η_fill P A) where
  U_small_fine : ∀ k, HasControlDiameter r (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega))
    ((base.B.S3.pkg.lift k).model.toThickened.thickening ∪
      Set.range (base.U.meridianA_tubed k).framing ∪ Set.range (base.U.meridianB_tubed k).framing)
  W_small_doubleFine : ∀ k, HasControlDiameter r
    (chainControlRadius (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega)) 3 (by omega))
    (Set.range (base.B.S3.S.whitney k).framing)
  U_g_disj_charts : ∀ k l (b : Bool),
    Disjoint (Set.range (if b then (base.U.gB k).framing else (base.U.gA k).framing))
      ((base.B.S3.pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4)

/-- **Missing M3 Inputs — Earliest Stage `M1`** (depend ONLY on `(base, pre)`; `m2` not in scope). -/
structure SwarmV5M3MissingM1 (base : SwarmV5PreparedBase_R2 η_fill P A) (pre : SwarmW13M1PreSymFamily base) where
  env_small_doubleFine : ∀ k, HasControlDiameter r
    (chainControlRadius (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega)) 3 (by omega)) (pre.closedEnvelope k)
  U_transverse_M_par : ∀ k l (b s : Bool) (x u : ClosedD2), IsManifoldTransverseAt 4
    (if b then discCoreMap4D (base.U.meridianB_tubed k) else discCoreMap4D (base.U.meridianA_tubed k))
    (if s then discCoreMap4D (pre.MB_par l) else discCoreMap4D (pre.MA_par l)) x.1 u.1
  M_par_transverse : ∀ l₁ l₂ (s₁ s₂ : Bool) (u₁ u₂ : ClosedD2), (l₁, s₁, u₁) ≠ (l₂, s₂, u₂) →
    IsManifoldTransverseAt 4 (if s₁ then discCoreMap4D (pre.MB_par l₁) else discCoreMap4D (pre.MA_par l₁))
      (if s₂ then discCoreMap4D (pre.MB_par l₂) else discCoreMap4D (pre.MA_par l₂)) u₁.1 u₂.1
  U_M_par_hit_interior : ∀ k l (b s : Bool) (x u : ClosedD2),
    swarmV5M3SkelUCore base k b x = (if s then (pre.MB_par l).core else (pre.MA_par l).core) u →
    ‖(x : Euc 2)‖ < 1 / 2 ∧ ‖(u : Euc 2)‖ ^ 2 < 1 / 2
  M_par_hit_interior : ∀ l₁ l₂ (s₁ s₂ : Bool) (u₁ u₂ : ClosedD2), (l₁, s₁, u₁) ≠ (l₂, s₂, u₂) →
    (if s₁ then (pre.MB_par l₁).core else (pre.MA_par l₁).core) u₁ = (if s₂ then (pre.MB_par l₂).core else (pre.MA_par l₂).core) u₂ →
    ‖(u₁ : Euc 2)‖ ^ 2 < 1 / 2 ∧ ‖(u₂ : Euc 2)‖ ^ 2 < 1 / 2

/-- **Missing M3 Inputs — Earliest Stage `M2`** (genuinely depend on `m2.W'` or `m2.sym`). -/
structure SwarmV5M3MissingM2
    (base : SwarmV5PreparedBase_R2 η_fill P A) (pre : SwarmW13M1PreSymFamily base)
    (m2 : SwarmW13M2PushedWhitney base pre) where
  hW'_env_small_fine : ∀ l, HasControlDiameter r (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega))
    (Set.range (m2.W' l).framing ∪ pre.closedEnvelope l)
  hW'_band_self_avoid : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < base.B.S3.bandStart l →
    (m2.W' l).core x ∉
      (base.B.S3.S.whitney l).framing '' {p : StandardHandle | base.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖}
  hW'_bodyDisc_eq : ∀ l (x : ClosedD2),
    (base.B.S3.S.whitney l).core x ∈ (base.B.S3.pkg.CC.chart l).chart.scaledEmbed ''
      {z : Euc4 | z ∈ DiffTop.ModelWhitneyQuarter ∧ (z 0 - 1) ^ 2 + (z 2 - 1) ^ 2 ≤ (9 / 64 : ℝ) ^ 2} →
    (m2.W' l).core x = (base.B.S3.S.whitney l).core x
  cap_avoid_W'_dp : ∀ k b (x : ClosedD2) (l₁ l₂ : base.B.S3.S.κ) (y₁ y₂ : ClosedD2),
    (l₁, y₁) ≠ (l₂, y₂) → (m2.W' l₁).core y₁ = (m2.W' l₂).core y₂ →
    swarmV5M3SkelUCore base k b x ≠ (m2.W' l₁).core y₁
  W'_avoid_U_segs : ∀ k l (b : Bool) (x : ClosedD2),
    x ∈ swarmV5M3SkelUSegSet base k b → swarmV5M3SkelUCore base k b x ∉ Set.range (m2.W' l).core
  W'_avoid_U_M_par_hits : ∀ k l m (b s : Bool) (x u : ClosedD2),
    swarmV5M3SkelUCore base k b x = (if s then (pre.MB_par m).core else (pre.MA_par m).core) u →
    swarmV5M3SkelUCore base k b x ∉ Set.range (m2.W' l).core
  sym_model_disj_own_caps : ∀ l (q q' : SphereS2) (w w' : ClosedD2),
    1 / 128 < symRadSqB q.1 → 1 / 128 < symRadSqA q.1 →
    (symRadSqB q'.1 ≤ 1 / 128 ∨ symRadSqA q'.1 ≤ 1 / 128) →
    (m2.sym l).sphere.framing (q, w) ≠ (m2.sym l).sphere.framing (q', w')
  sym_transverse_U_caps : ∀ k l (b : Bool) (u : SphereS2) (x : ClosedD2),
    IsManifoldTransverseAt 4 (swarmV5SphereCoreAt (m2.sym k).sphere u)
      (if b then discCoreMap4D (base.U.meridianB_tubed l) else discCoreMap4D (base.U.meridianA_tubed l)) 0 x.1
  sym_transverse_sym : ∀ k l (u v : SphereS2), (k, u) ≠ (l, v) →
    IsManifoldTransverseAt 4 (swarmV5SphereCoreAt (m2.sym k).sphere u)
      (swarmV5SphereCoreAt (m2.sym l).sphere v) 0 0
  sym_pair_fill_U : ∀ k l (b : Bool),
    let f : C(SphereS2, M) := (m2.sym k).sphere.core
    let g : C(ClosedD2, M) := swarmV5M3SkelUCore base l b
    let gMap : Euc 2 → M := if b then discCoreMap4D (base.U.meridianB_tubed l) else discCoreMap4D (base.U.meridianA_tubed l)
    ∃ inv : {p : SphereS2 × ClosedD2 | f p.1 = g p.2} → {p : SphereS2 × ClosedD2 | f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D P.orient (swarmV5SphereCoreAt (m2.sym k).sphere (inv p).1.1) gMap 0 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient (swarmV5SphereCoreAt (m2.sym k).sphere p.1.1) gMap 0 p.1.2.1))) ∧
      (∀ p : {p : SphereS2 × ClosedD2 | f p.1 = g p.2}, ∃ (γS : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γS ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧ γS ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        (∀ t, γS t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then f (γS (swarmV5M3SkelBdyParam z)) else g (closedD2SegPath p.1.2 (inv p).1.2 (swarmV5M3SkelBdyParam z))) ∧
        Disjoint (Set.range D) base.B.S3.pkg.bodyObstacle_v4 ∧ HasControlDiameter r η_fill (Set.range D))
  sym_pair_fill_sym : ∀ k l,
    let f : C(SphereS2, M) := (m2.sym k).sphere.core
    let g : C(SphereS2, M) := (m2.sym l).sphere.core
    ∃ inv : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2} →
        {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D P.orient
          (swarmV5SphereCoreAt (m2.sym k).sphere (inv p).1.1) (swarmV5SphereCoreAt (m2.sym l).sphere (inv p).1.2) 0 0) =
        !(decide (0 < manifoldTransverseSign4D P.orient
          (swarmV5SphereCoreAt (m2.sym k).sphere p.1.1) (swarmV5SphereCoreAt (m2.sym l).sphere p.1.2) 0 0))) ∧
      (∀ p : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2},
        ∃ (γ1 γ2 : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γ1 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧ γ1 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        γ2 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.2 ∧ γ2 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.2 ∧
        (∀ t, γ1 t ≠ symHitPole) ∧ (∀ t, γ2 t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then f (γ1 (swarmV5M3SkelBdyParam z)) else g (γ2 (swarmV5M3SkelBdyParam z))) ∧
        Disjoint (Set.range D) base.B.S3.pkg.bodyObstacle_v4 ∧ HasControlDiameter r η_fill (Set.range D))

/-- Complete minimal missing-field bundle for R3 M3, partitioned by earliest stage. -/
structure SwarmV5M3MissingInputs
    (base : SwarmV5PreparedBase_R2 η_fill P A) (pre : SwarmW13M1PreSymFamily base)
    (m2 : SwarmW13M2PushedWhitney base pre) where
  baseMissing : SwarmV5M3MissingBase base
  m1Missing : SwarmV5M3MissingM1 base pre
  m2Missing : SwarmV5M3MissingM2 base pre m2
end MissingInputs

/-! ## Section 3: Minimal Named Geometric Sub-Lemmas & Top-Down M3 / M4 Skeleton -/

section TopDownSkeleton
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

/-- **Exact 4 Minimal Named Geometric Sub-Lemmas for M3 (`SwarmV5M3Sublemmas`)**:
M3.1 (framed piping `D_capA`/`D_capB` + `pipeSet`/`hitIdx`), M3.2 (`cap_whitney_clear`),
M3.3 (`cap_transverse`), M3.4 (`distinct_pair_fill` / `self_pair_fill`). -/
structure SwarmV5M3Sublemmas
    (base : SwarmV5PreparedBase_R2 η_fill P A) (pre : SwarmW13M1PreSymFamily base)
    (m2 : SwarmW13M2PushedWhitney base pre) (_miss : SwarmV5M3MissingInputs base pre m2) where
  D_capA : ∀ k : base.B.S3.S.κ, CInfFramedDisc (preparedWeakenBoundary
    ((base.B.S3.pkg.lift k).model.toThickened.basisA ((0 : Fin 1).cast (base.B.S3.pkg.lift k).genus_one.symm))
    (swarmW05_K_subset_obstacle base.B.S3.S))
  D_capB : ∀ k : base.B.S3.S.κ, CInfFramedDisc (preparedWeakenBoundary
    ((base.B.S3.pkg.lift k).model.toThickened.basisB ((0 : Fin 1).cast (base.B.S3.pkg.lift k).genus_one.symm))
    (swarmW05_K_subset_obstacle base.B.S3.S))
  D_capA_bij : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((D_capA k).extMap (handleToEuc4 p)) ∘ (D_capA k).extMap) (handleToEuc4 p))
  D_capB_bij : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((D_capB k).extMap (handleToEuc4 p)) ∘ (D_capB k).extMap) (handleToEuc4 p))
  pipeSet : base.B.S3.S.κ → Bool → Set M
  hitIdx : base.B.S3.S.κ → Bool → Set base.B.S3.S.κ
  hitIdx_meets : ∀ k b l, l ∈ hitIdx k b →
    (Set.range (if b then (base.U.meridianB_tubed k).framing else (base.U.meridianA_tubed k).framing) ∩
      Set.range (m2.W' l).framing).Nonempty
  D_cap_outer_eq : ∀ k (b : Bool) (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (if b then (D_capB k).framing else (D_capA k).framing) p =
      (if b then (base.U.meridianB_tubed k).framing else (base.U.meridianA_tubed k).framing) p
  D_cap_cases : ∀ k (b : Bool) (p : StandardHandle),
    (if b then (D_capB k).framing else (D_capA k).framing) p =
      (if b then (base.U.meridianB_tubed k).framing else (base.U.meridianA_tubed k).framing) p ∨
    (if b then (D_capB k).framing else (D_capA k).framing) p ∈
      pipeSet k b ∪ ⋃ l ∈ hitIdx k b, Set.range (m2.sym l).sphere.framing
  pipeSet_sub_W' : ∀ k b, pipeSet k b ⊆ ⋃ l ∈ hitIdx k b, Set.range (m2.W' l).framing
  pipeSet_avoid_bodyPunc : ∀ k b l, Disjoint (pipeSet k b)
    ((base.B.S3.pkg.lift l).model.toThickened.thickening ∪ Set.range (base.B.S3.pkg.lift l).punctureCap.disc.framing)
  pipeSet_avoid_collar : ∀ k b l, Disjoint (pipeSet k b) (Set.range (base.B.S3.S.outerCollar l).collarMap)
  pipeSet_avoid_outer_meridian : ∀ k b l b', Disjoint (pipeSet k b)
    (base.B.S3.pkg.rawMeridianFraming l b' '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  cap_whitney_clear : ∀ k (b : Bool),
    Disjoint (Set.range (if b then (D_capB k).framing else (D_capA k).framing)) (⋃ l, Set.range (m2.W' l).core)
  cap_transverse : ∀ k l (b b' : Bool) (x y : ClosedD2), (k, b, x) ≠ (l, b', y) →
    IsManifoldTransverseAt 4
      (if b then discCoreMap4D (D_capB k) else discCoreMap4D (D_capA k))
      (if b' then discCoreMap4D (D_capB l) else discCoreMap4D (D_capA l)) x.1 y.1
  distinct_pair_fill : ∀ k l (b b' : Bool), (k, b) ≠ (l, b') →
    let f : C(ClosedD2, M) := if b then (D_capB k).core else (D_capA k).core
    let g : C(ClosedD2, M) := if b' then (D_capB l).core else (D_capA l).core
    let fMap : Euc 2 → M := if b then discCoreMap4D (D_capB k) else discCoreMap4D (D_capA k)
    let gMap : Euc 2 → M := if b' then discCoreMap4D (D_capB l) else discCoreMap4D (D_capA l)
    ∃ inv : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2} → {p : ClosedD2 × ClosedD2 | f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D P.orient fMap gMap (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient fMap gMap p.1.1.1 p.1.2.1))) ∧
      (∀ p : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2}, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = whitneySegLoop f g p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2 (inv p).2 z) ∧
        Disjoint (Set.range D) base.B.S3.pkg.bodyObstacle_v4 ∧ HasControlDiameter r η_fill (Set.range D))
  self_pair_fill : ∀ k (b : Bool),
    let f : C(ClosedD2, M) := if b then (D_capB k).core else (D_capA k).core
    let fMap : Euc 2 → M := if b then discCoreMap4D (D_capB k) else discCoreMap4D (D_capA k)
    ∃ inv : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2} →
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D P.orient fMap fMap (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient fMap fMap p.1.1.1 p.1.2.1))) ∧
      (∀ p : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2}, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = whitneySegLoop f f p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2.2 (inv p).2.2 z) ∧
        Disjoint (Set.range D) base.B.S3.pkg.bodyObstacle_v4 ∧ HasControlDiameter r η_fill (Set.range D))

/-- **Field-by-Field Construction of `SwarmV5TubedCapsPackage m2.S3'`** (all 30 fields; 25/30
derived directly from `(base, pre, m2, miss)` + M3.1). -/
def swarmV5M3Skel_build_tubedCapsPackage
    {base : SwarmV5PreparedBase_R2 η_fill P A} {pre : SwarmW13M1PreSymFamily base}
    {m2 : SwarmW13M2PushedWhitney base pre}
    (miss : SwarmV5M3MissingInputs base pre m2) (sub : SwarmV5M3Sublemmas base pre m2 miss) :
    SwarmV5TubedCapsPackage m2.S3' := by
  let U_k (k : base.B.S3.S.κ) : Set M :=
    (base.B.S3.pkg.lift k).model.toThickened.thickening ∪
      Set.range (base.U.meridianA_tubed k).framing ∪ Set.range (base.U.meridianB_tubed k).framing
  let WEnv (l : base.B.S3.S.κ) : Set M := Set.range (m2.W' l).framing ∪ pre.closedEnvelope l
  let addedF (k : base.B.S3.S.κ) (b : Bool) : Set M :=
    base.U.added k b ∪ sub.pipeSet k b ∪ ⋃ l ∈ sub.hitIdx k b, Set.range (m2.sym l).sphere.framing
  have hCap_clear : ∀ k (b : Bool),
      Disjoint (Set.range (if b then (sub.D_capB k).framing else (sub.D_capA k).framing))
        (stage3WhitneyObstacle P base.B.S3.S.F') := fun k b => by
    rw [Set.disjoint_left]; rintro y ⟨p, rfl⟩ hobs; cases b
    · rcases sub.D_cap_cases k false p with hU | (hP | hS)
      · exact Set.disjoint_left.mp (base.U.meridianA_tubed_clear k) ⟨p, hU.symm⟩ hobs
      · obtain ⟨l, _, hW⟩ := Set.mem_iUnion₂.mp (sub.pipeSet_sub_W' k false hP); exact Set.disjoint_left.mp (m2.W' l).disjoint_K hW hobs
      · obtain ⟨l, _, hSl⟩ := Set.mem_iUnion₂.mp hS; exact Set.disjoint_left.mp (swarmV5M3Skel_sym_avoid_obs m2 l) hSl hobs
    · rcases sub.D_cap_cases k true p with hU | (hP | hS)
      · exact Set.disjoint_left.mp (base.U.meridianB_tubed_clear k) ⟨p, hU.symm⟩ hobs
      · obtain ⟨l, _, hW⟩ := Set.mem_iUnion₂.mp (sub.pipeSet_sub_W' k true hP); exact Set.disjoint_left.mp (m2.W' l).disjoint_K hW hobs
      · obtain ⟨l, _, hSl⟩ := Set.mem_iUnion₂.mp hS; exact Set.disjoint_left.mp (swarmV5M3Skel_sym_avoid_obs m2 l) hSl hobs
  have hCap_cases : ∀ k (b : Bool) (p : StandardHandle),
      (if b then (sub.D_capB k).framing else (sub.D_capA k).framing) p = base.B.S3.pkg.rawMeridianFraming k b p ∨
      (if b then (sub.D_capB k).framing else (sub.D_capA k).framing) p ∈ addedF k b := fun k b p => by
    rcases sub.D_cap_cases k b p with hU | (hP | hS)
    · rw [hU]; exact (base.U.cap_cases k b p).imp_right fun h => Or.inl (Or.inl h)
    · exact Or.inr (Or.inl (Or.inr hP))
    · exact Or.inr (Or.inr hS)
  have hAdd_outer : ∀ k l b b', Disjoint (addedF k b)
      (base.B.S3.pkg.rawMeridianFraming l b' '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) :=
    fun k l b b' => ((base.U.added_outer_meridian k l b b').union_left (sub.pipeSet_avoid_outer_meridian k b l b')).union_left
      (Set.disjoint_iUnion₂_left.mpr fun m _ => swarmV5M3Skel_sym_avoid_outer_meridian m2 m l b')
  have hAdd_forBody : ∀ k l, k ≠ l → ∀ b, Disjoint (addedF k b) (base.B.S3.pkg.lift l).model.toThickened.thickening :=
    fun k l hkl b => ((base.U.added_foreign_body k l hkl b).union_left
      ((sub.pipeSet_avoid_bodyPunc k b l).mono_right Set.subset_union_left)).union_left
      (Set.disjoint_iUnion₂_left.mpr fun m _ => (swarmV5M3Skel_sym_avoid_orig_body_punc m2 m l).mono_right Set.subset_union_left)
  have hAdd_punc : ∀ k l b, Disjoint (addedF k b) (Set.range (base.B.S3.pkg.lift l).punctureCap.disc.framing) :=
    fun k l b => ((base.U.added_puncture k l b).union_left
      ((sub.pipeSet_avoid_bodyPunc k b l).mono_right Set.subset_union_right)).union_left
      (Set.disjoint_iUnion₂_left.mpr fun m _ => (swarmV5M3Skel_sym_avoid_orig_body_punc m2 m l).mono_right Set.subset_union_right)
  have hCap_collar : ∀ k l (b : Bool),
      Disjoint (Set.range (if b then (sub.D_capB k).framing else (sub.D_capA k).framing))
        (Set.range (base.B.S3.S.outerCollar l).collarMap) := fun k l b => by
    rw [Set.disjoint_left]; rintro y ⟨p, rfl⟩ hcol; cases b
    · rcases sub.D_cap_cases k false p with hU | (hP | hS)
      · exact Set.disjoint_left.mp (base.U.meridianA_tubed_collar_clear k l) ⟨p, hU.symm⟩ hcol
      · exact Set.disjoint_left.mp (sub.pipeSet_avoid_collar k false l) hP hcol
      · obtain ⟨m, _, hSm⟩ := Set.mem_iUnion₂.mp hS; exact Set.disjoint_left.mp (swarmV5M3Skel_sym_avoid_collar m2 m l) hSm hcol
    · rcases sub.D_cap_cases k true p with hU | (hP | hS)
      · exact Set.disjoint_left.mp (base.U.meridianB_tubed_collar_clear k l) ⟨p, hU.symm⟩ hcol
      · exact Set.disjoint_left.mp (sub.pipeSet_avoid_collar k true l) hP hcol
      · obtain ⟨m, _, hSm⟩ := Set.mem_iUnion₂.mp hS; exact Set.disjoint_left.mp (swarmV5M3Skel_sym_avoid_collar m2 m l) hSm hcol
  have hCap_int_core : ∀ k (b : Bool),
      Disjoint ((if b then (sub.D_capB k).core else (sub.D_capA k).core) '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1})
        (base.B.S3.pkg.lift k).model.toThickened.coreSurface := fun k b => by
    rw [Set.disjoint_left]; rintro y ⟨x, hx, rfl⟩ hcore
    have hthick := (base.B.S3.pkg.lift k).model.toThickened.coreSurface_subset hcore
    let p0 : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩); cases b
    · rcases sub.D_cap_cases k false p0 with hU | (hP | hS)
      · exact Set.disjoint_left.mp (base.U.meridianA_tubed_int_disj_core k) ⟨x, hx, hU.symm⟩ hcore
      · exact Set.disjoint_left.mp (sub.pipeSet_avoid_bodyPunc k false k) hP (Or.inl hthick)
      · obtain ⟨m, _, hSm⟩ := Set.mem_iUnion₂.mp hS; exact Set.disjoint_left.mp (swarmV5M3Skel_sym_avoid_orig_body_punc m2 m k) hSm (Or.inl hthick)
    · rcases sub.D_cap_cases k true p0 with hU | (hP | hS)
      · exact Set.disjoint_left.mp (base.U.meridianB_tubed_int_disj_core k) ⟨x, hx, hU.symm⟩ hcore
      · exact Set.disjoint_left.mp (sub.pipeSet_avoid_bodyPunc k true k) hP (Or.inl hthick)
      · obtain ⟨m, _, hSm⟩ := Set.mem_iUnion₂.mp hS; exact Set.disjoint_left.mp (swarmV5M3Skel_sym_avoid_orig_body_punc m2 m k) hSm (Or.inl hthick)
  have hStar_sub : ∀ k, (base.B.S3.pkg.lift k).model.toThickened.thickening ∪
      Set.range (sub.D_capA k).framing ∪ Set.range (sub.D_capB k).framing ⊆
      U_k k ∪ ⋃ l ∈ {l : base.B.S3.S.κ | (U_k k ∩ WEnv l).Nonempty}, WEnv l := fun k y hy => by
    have hHit_mem : ∀ (b : Bool) (l : base.B.S3.S.κ), l ∈ sub.hitIdx k b → (U_k k ∩ WEnv l).Nonempty := fun b l hl => by
      obtain ⟨z, hzU, hzW⟩ := sub.hitIdx_meets k b l hl; refine ⟨z, ?_, Or.inl hzW⟩; cases b; exact Or.inl (Or.inr hzU); exact Or.inr hzU
    rcases hy with (hB | ⟨p, rfl⟩) | ⟨p, rfl⟩
    · exact Or.inl (Or.inl (Or.inl hB))
    · rcases sub.D_cap_cases k false p with hU | (hP | hS)
      · exact Or.inl (Or.inl (Or.inr ⟨p, hU.symm⟩))
      · obtain ⟨l, hl, hWl⟩ := Set.mem_iUnion₂.mp (sub.pipeSet_sub_W' k false hP); exact Or.inr (Set.mem_iUnion₂.mpr ⟨l, hHit_mem false l hl, Or.inl hWl⟩)
      · obtain ⟨l, hl, hSl⟩ := Set.mem_iUnion₂.mp hS; exact Or.inr (Set.mem_iUnion₂.mpr ⟨l, hHit_mem false l hl, Or.inr (swarmV5M3Skel_sym_framing_subset_env m2 l hSl)⟩)
    · rcases sub.D_cap_cases k true p with hU | (hP | hS)
      · exact Or.inl (Or.inr ⟨p, hU.symm⟩)
      · obtain ⟨l, hl, hWl⟩ := Set.mem_iUnion₂.mp (sub.pipeSet_sub_W' k true hP); exact Or.inr (Set.mem_iUnion₂.mpr ⟨l, hHit_mem true l hl, Or.inl hWl⟩)
      · obtain ⟨l, hl, hSl⟩ := Set.mem_iUnion₂.mp hS; exact Or.inr (Set.mem_iUnion₂.mpr ⟨l, hHit_mem true l hl, Or.inr (swarmV5M3Skel_sym_framing_subset_env m2 l hSl)⟩)
  have hWEnv_lf : LocallyFinite WEnv := fun z => by
    obtain ⟨V₁, hV₁, hF₁⟩ := m2.hW'_lf z; obtain ⟨V₂, hV₂, hF₂⟩ := pre.env_lf z
    refine ⟨V₁ ∩ V₂, Filter.inter_mem hV₁ hV₂, (hF₁.union hF₂).subset ?_⟩
    rintro l ⟨y, hyW | hyE, hy1, hy2⟩; exact Or.inl ⟨y, hyW, hy1⟩; exact Or.inr ⟨y, hyE, hy2⟩
  have hWEnv_cpt : ∀ l, IsCompact (WEnv l) := fun l =>
    (isCompact_range (m2.W' l).framing.continuous).union
      (((isCompact_range (pre.MA_par l).framing.continuous).union (isCompact_range (pre.MB_par l).framing.continuous)).union
        ((isCompact_closedBall (0 : Euc4) 2).image_of_continuousOn
          ((OpenChart4D_A4.ofSmoothChart4D (pre.C_par l) (pre.hR_par l)).smooth_on.continuousOn.mono
            (Metric.closedBall_subset_ball (by norm_num)))))
  exact {
    capA := fun k => swarmV5M3SkelLiftCap (sub.D_capA k) (hCap_clear k false) (sub.D_capA_bij k)
      (swarmV5M3Skel_open_disj_bdy k false (sub.D_capA k) (addedF k false) (hCap_cases k false) (hAdd_outer k k false false))
    capB := fun k => swarmV5M3SkelLiftCap (sub.D_capB k) (hCap_clear k true) (sub.D_capB_bij k)
      (swarmV5M3Skel_open_disj_bdy k true (sub.D_capB k) (addedF k true) (hCap_cases k true) (hAdd_outer k k true true))
    capA_int_disj_core := fun k => hCap_int_core k false, capB_int_disj_core := fun k => hCap_int_core k true
    transverse_small := fun k =>
      (swarmW13_hasControlDiameter_starUnion3 (miss.baseMissing.U_small_fine k)
        (fun l _ => miss.m2Missing.hW'_env_small_fine l)).mono (hStar_sub k)
    transverse_lf := (swarmW13_locallyFinite_starUnion base.U.transverse_lf hWEnv_lf hWEnv_cpt).subset hStar_sub
    meridianA_raw := base.U.meridianA_raw, meridianB_raw := base.U.meridianB_raw
    meridianA_raw_core_eq := base.U.meridianA_raw_core_eq, meridianB_raw_core_eq := base.U.meridianB_raw_core_eq
    meridianA_tubed := base.U.meridianA_tubed, meridianB_tubed := base.U.meridianB_tubed
    meridianA_dual_tube := fun k => ⟨base.U.offA k, base.U.gA k, base.U.offA_ne k, base.U.gA_core_rng k, base.U.meridianA_dual_prep k⟩
    meridianB_dual_tube := fun k => ⟨base.U.offB k, base.U.gB k, base.U.offB_ne k, base.U.gB_core_rng k, base.U.meridianB_dual_prep k⟩
    meridianA_tubed_clear := base.U.meridianA_tubed_clear, meridianB_tubed_clear := base.U.meridianB_tubed_clear
    capA_outer_eq := fun k p hp => (sub.D_cap_outer_eq k false p hp).trans (base.U.meridianA_tubed_outer_eq k p hp)
    capB_outer_eq := fun k p hp => (sub.D_cap_outer_eq k true p hp).trans (base.U.meridianB_tubed_outer_eq k p hp)
    added := addedF, cap_cases := hCap_cases, added_foreign_body := hAdd_forBody
    added_puncture := hAdd_punc, added_outer_meridian := hAdd_outer
    capA_whitney_clear := fun k => sub.cap_whitney_clear k false, capB_whitney_clear := fun k => sub.cap_whitney_clear k true
    capA_collar_clear := fun k l => hCap_collar k l false, capB_collar_clear := fun k l => hCap_collar k l true
    cap_transverse := sub.cap_transverse, distinct_pair_fill := sub.distinct_pair_fill, self_pair_fill := sub.self_pair_fill }

def SwarmV5M3MissingInputsHyp : Prop :=
  ∀ (η_fill : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (base : SwarmV5PreparedBase_R2 η_fill P A) (pre : SwarmW13M1PreSymFamily base)
    (m2 : SwarmW13M2PushedWhitney base pre), Nonempty (SwarmV5M3MissingInputs base pre m2)

def SwarmV5M3SublemmasHyp : Prop :=
  ∀ (η_fill : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (base : SwarmV5PreparedBase_R2 η_fill P A) (pre : SwarmW13M1PreSymFamily base)
    (m2 : SwarmW13M2PushedWhitney base pre) (miss : SwarmV5M3MissingInputs base pre m2),
    Nonempty (SwarmV5M3Sublemmas base pre m2 miss)

/-- **Main Top-Down M3 Skeleton Theorem (`swarmV5M3Skel_m3_of_sublemmas`)**. -/
theorem swarmV5M3Skel_m3_of_sublemmas
    (hMiss : SwarmV5M3MissingInputsHyp) (hSub : SwarmV5M3SublemmasHyp) : SwarmW13M3Hyp := by
  intro η_fill M _ _ _ _ r K ι P A base pre m2
  obtain ⟨miss⟩ := hMiss η_fill P A base pre m2
  obtain ⟨sub⟩ := hSub η_fill P A base pre m2 miss
  exact ⟨swarmV5M3Skel_build_tubedCapsPackage miss sub⟩

/-- **M4 Composition into Literal `P1AWhitneyCompletionHyp_v5_canon`**. -/
theorem swarmV5M3Skel_m4_p1aWhitneyCompletionHyp_v5_canon
    (hM1 : SwarmW13M1PreHyp) (hM2 : SwarmW13M2Hyp)
    (hMiss : SwarmV5M3MissingInputsHyp) (hSub : SwarmV5M3SublemmasHyp) :
    P1AWhitneyCompletionHyp_v5_canon :=
  swarmW13_m4_p1aWhitneyCompletionHyp_v5_canon_of_audited hM1 hM2 (swarmV5M3Skel_m3_of_sublemmas hMiss hSub)

end TopDownSkeleton
end Poincare4DModern.Core
