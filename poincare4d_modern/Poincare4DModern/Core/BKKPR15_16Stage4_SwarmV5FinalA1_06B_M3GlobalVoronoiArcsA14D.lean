import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalA1_06A_M3BodyDiscA14D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM3_04A_FillUpgrade4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM3_04B1_GlobalVoronoiArcs4D

/-!
# AGY #70 — Amendment **A1** M3 Global Voronoi-Separated Arc & Pushoff Plan (`SwarmV5FinalA1_06B_M3GlobalVoronoiArcsA14D`)

Exact Amendment-A1 port of `#68`'s compiled `SwarmV5FinalM3_04B1_GlobalVoronoiArcs4D` onto
`m2 : SwarmV5FinalM2_A1 fb pre`, reusing `#68`'s compiled type-independent Clause-6 fill-upgrade
engine (`SwarmV5FinalM3_04A_FillUpgrade4D`: `swarmV5FinalM3_puncturedSphere_homotopy_to_stereo`,
`swarmV5FinalM3_upgrade_sym_sym_fill`, `swarmV5FinalM3_upgrade_sym_disc_fill`,
`swarmV5FinalM3_swap_whitneySegLoop_disc`) and `swarmV5FinalM3_bW_subset_collar` verbatim!

Exports:
- `swarmV5FinalM3HitsOnW'_A1`
- `SwarmV5FinalM3GlobalArcPlan_A1` (+ `.gSphere`, `_core`, `_bij`, `_range_subset`, `gHit_transv_gSphere`)
- **`swarmV5FinalM3_A1_exists_global_arc_plan`** (**UNCONDITIONAL** for every `m2 : SwarmV5FinalM2_A1 fb pre`!)

All declarations depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section GlobalVoronoiArcsA1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

/-- The finite set of all transverse intersections between meridian caps `U_{k,b}` and `m2.W' l`. -/
def swarmV5FinalM3HitsOnW'_A1
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (l : fb.B.S3.S.κ) :
    Set ((fb.B.S3.S.κ × Bool) × (ClosedD2 × ClosedD2)) :=
  {h | swarmV5FinalUCore fb h.1.1 h.1.2 h.2.1 = (m2.W' l).core h.2.2}

lemma swarmV5FinalM3_A1_hit_W'_lt_band
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) {k l : fb.B.S3.S.κ} {b : Bool} {x y : ClosedD2}
    (hHit : swarmV5FinalUCore fb k b x = (m2.W' l).core y) :
    ‖(y : Euc 2)‖ < 7 / 16 := by
  have h := m2.cap_whitney_hit_lt_band k l b x y hHit
  rwa [fb.bandStart_eq l] at h

/-- **Global Voronoi-Separated Arc & Constant-Pushoff Plan** for all `U ∩ W'` intersections on
Amendment **A1** (`m2 : SwarmV5FinalM2_A1 fb pre`). -/
structure SwarmV5FinalM3GlobalArcPlan_A1
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre)
    (ε_tol δ_pole : fb.B.S3.S.κ → ℝ) where
  vOff : ∀ l, swarmV5FinalM3HitsOnW'_A1 m2 l → ClosedD2
  vOff_ne_zero : ∀ l h, (vOff l h).1 ≠ 0
  vOff_lt : ∀ l h, ‖(vOff l h).1‖ < min (ε_tol l) (1 / 4)
  vOff_inj : ∀ l, Function.Injective (vOff l)
  ρPush : ∀ l, swarmV5FinalM3HitsOnW'_A1 m2 l → ℝ
  ρPush_pos : ∀ l h, 0 < ρPush l h
  ρPush_sum : ∀ l h, ‖(vOff l h).1‖ + ρPush l h ≤ 1
  xe : ∀ l, swarmV5FinalM3HitsOnW'_A1 m2 l → ClosedD2
  u_g : ∀ l, swarmV5FinalM3HitsOnW'_A1 m2 l → SphereS2
  gHit_eq : ∀ l h, (m2.W' l).core (xe l h) =
    (m2.sym l).sphere.parallelPushoff (vOff l h) (u_g l h)
  u_g_close : ∀ l h, dist (u_g l h) symHitPole < δ_pole l
  gHit_transv : ∀ l h, manifoldTransverseSign4D P.orient (discCoreMap4D (m2.W' l))
    (fun u : Euc 2 => (m2.sym l).sphere.extMap (sphereLocalParam4D (u_g l h) u, (vOff l h).1))
    (xe l h).1 (sphereLocalCoord4D (u_g l h)) ≠ 0
  gHit_uniq : ∀ l h (x : ClosedD2) (u : SphereS2),
    (m2.W' l).core x = (m2.sym l).sphere.parallelPushoff (vOff l h) u →
    x = xe l h ∧ u = u_g l h
  Φ : ∀ l, swarmV5FinalM3HitsOnW'_A1 m2 l → (Euc 2 ≃ₜ Euc 2)
  Φ_cd : ∀ l h, ContDiff ℝ ∞ (Φ l h) ∧ ContDiff ℝ ∞ (Φ l h).symm
  xs_arc : ∀ l, swarmV5FinalM3HitsOnW'_A1 m2 l → Euc 2
  xe_arc : ∀ l, swarmV5FinalM3HitsOnW'_A1 m2 l → Euc 2
  arc_pts_open : ∀ l h, xs_arc l h ∈ OpenD2 ∧ xe_arc l h ∈ OpenD2 ∧ xs_arc l h ≠ xe_arc l h
  Φ_xs : ∀ l h, Φ l h (xs_arc l h) = h.1.2.2.1
  Φ_xe : ∀ l h, Φ l h (xe_arc l h) = (xe l h).1
  Φ_sub_band : ∀ l h, Φ l h '' ClosedD2 ⊆ Metric.ball (0 : Euc 2) (7 / 16)
  Φ_avoid_dp : ∀ l h, Disjoint (Φ l h '' ClosedD2) (swarmV5FinalM3W'DPSet_A1 m2 l)
  Φ_avoid_bodyPunc : ∀ l h (m : fb.B.S3.S.κ),
    Disjoint (discCoreMap4D (m2.W' l) '' (Φ l h '' ClosedD2))
      ((fb.B.S3.pkg.lift m).model.toThickened.thickening ∪
        Set.range (fb.B.S3.pkg.lift m).punctureCap.disc.framing)
  Φ_avoid_collar : ∀ l h (m : fb.B.S3.S.κ),
    Disjoint (discCoreMap4D (m2.W' l) '' (Φ l h '' ClosedD2))
      (Set.range (fb.B.S3.S.outerCollar m).collarMap)
  Φ_avoid_outer_meridian : ∀ l h (m : fb.B.S3.S.κ) (b' : Bool),
    Disjoint (discCoreMap4D (m2.W' l) '' (Φ l h '' ClosedD2))
      (fb.B.S3.pkg.rawMeridianFraming m b' '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  Φ_avoid_foreign_W' : ∀ l h (m : fb.B.S3.S.κ), m ≠ l →
    Disjoint (discCoreMap4D (m2.W' l) '' (Φ l h '' ClosedD2)) (Set.range (m2.W' m).core)
  Φ_avoid_foreign_sym : ∀ l h (m : fb.B.S3.S.κ), m ≠ l →
    Disjoint (discCoreMap4D (m2.W' l) '' (Φ l h '' ClosedD2))
      (Set.range (m2.sym m).sphere.framing)
  Φ_pw : ∀ l, Pairwise (fun h₁ h₂ => Disjoint (Φ l h₁ '' ClosedD2) (Φ l h₂ '' ClosedD2))
  Φ_only_U : ∀ l h (k : fb.B.S3.S.κ) (b : Bool) (x : ClosedD2),
    swarmV5FinalUCore fb k b x ∈ discCoreMap4D (m2.W' l) '' (Φ l h '' ClosedD2) →
    k = h.1.1.1 ∧ b = h.1.1.2 ∧ x = h.1.2.1
  Φ_only_g : ∀ l h h' (w : SphereS2),
    (m2.sym l).sphere.parallelPushoff (vOff l h') w ∈
      discCoreMap4D (m2.W' l) '' (Φ l h '' ClosedD2) →
    h' = h ∧ w = u_g l h
  V_open : ∀ l, swarmV5FinalM3HitsOnW'_A1 m2 l → Set M
  V_isOpen : ∀ l h, IsOpen (V_open l h)
  V_contains : ∀ l h, discCoreMap4D (m2.W' l) '' (Φ l h '' ClosedD2) ⊆ V_open l h
  V_pw : Pairwise (fun (p q : Σ l, swarmV5FinalM3HitsOnW'_A1 m2 l) =>
    Disjoint (V_open p.1 p.2) (V_open q.1 q.2))
  r_tube : ∀ l, swarmV5FinalM3HitsOnW'_A1 m2 l → ℝ
  r_tube_pos : ∀ l h, 0 < r_tube l h
  r_tube_sub_V : ∀ l h,
    (m2.W' l).extMap '' (euc2ProdToEuc4 '' ((Φ l h '' ClosedD2) ×ˢ Metric.ball (0 : Euc 2) (r_tube l h))) ⊆
      V_open l h

/-- Lift `(m2.sym l).sphere` from obstacle `K` to `stage3WhitneyObstacle P fb.B.S3.S.F'`. -/
def swarmV5FinalM3SymObs_A1
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (l : fb.B.S3.S.κ) :
    CInfFramedSphere M (stage3WhitneyObstacle P fb.B.S3.S.F') :=
  { (m2.sym l).sphere with disjoint_K := swarmV5FinalM3_A1_sym_avoid_obs m2 l }

/-- Constant-offset pushoff sphere (over `stage3WhitneyObstacle`) attached to hit `(l, h)`. -/
abbrev SwarmV5FinalM3GlobalArcPlan_A1.gSphere
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {ε_tol δ_pole : fb.B.S3.S.κ → ℝ}
    (plan : SwarmV5FinalM3GlobalArcPlan_A1 fb pre m2 ε_tol δ_pole)
    (l : fb.B.S3.S.κ) (h : swarmV5FinalM3HitsOnW'_A1 m2 l) :
    CInfFramedSphere M (stage3WhitneyObstacle P fb.B.S3.S.F') :=
  swarmW12ConstPushoffSphere (swarmV5FinalM3SymObs_A1 m2 l)
    (plan.vOff l h) (plan.ρPush_pos l h) (plan.ρPush_sum l h)

lemma SwarmV5FinalM3GlobalArcPlan_A1.gSphere_core
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {ε_tol δ_pole : fb.B.S3.S.κ → ℝ}
    (plan : SwarmV5FinalM3GlobalArcPlan_A1 fb pre m2 ε_tol δ_pole)
    (l : fb.B.S3.S.κ) (h : swarmV5FinalM3HitsOnW'_A1 m2 l) (y : SphereS2) :
    (plan.gSphere l h).core y = (m2.sym l).sphere.parallelPushoff (plan.vOff l h) y :=
  swarmW12ConstPushoffSphere_core _ _ _ _ y

lemma SwarmV5FinalM3GlobalArcPlan_A1.gSphere_bij
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {ε_tol δ_pole : fb.B.S3.S.κ → ℝ}
    (plan : SwarmV5FinalM3GlobalArcPlan_A1 fb pre m2 ε_tol δ_pole)
    (l : fb.B.S3.S.κ) (h : swarmV5FinalM3HitsOnW'_A1 m2 l) (y : SphereS2) (w : ClosedD2) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((plan.gSphere l h).framing (y, w)) ∘
        sphereLocalFramedMap4D (plan.gSphere l h) y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, w.1))) :=
  swarmW12ConstPushoffSphere_bij (swarmV5FinalM3SymObs_A1 m2 l) (m2.sym l).regular
    (plan.vOff l h) (plan.ρPush_pos l h) (plan.ρPush_sum l h) y w

lemma SwarmV5FinalM3GlobalArcPlan_A1.gSphere_range_subset
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {ε_tol δ_pole : fb.B.S3.S.κ → ℝ}
    (plan : SwarmV5FinalM3GlobalArcPlan_A1 fb pre m2 ε_tol δ_pole)
    (l : fb.B.S3.S.κ) (h : swarmV5FinalM3HitsOnW'_A1 m2 l) :
    Set.range (plan.gSphere l h).framing ⊆ Set.range (m2.sym l).sphere.framing :=
  swarmW12ConstPushoffSphere_range_subset _ _ _ _

lemma SwarmV5FinalM3GlobalArcPlan_A1.gHit_transv_gSphere
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {ε_tol δ_pole : fb.B.S3.S.κ → ℝ}
    (plan : SwarmV5FinalM3GlobalArcPlan_A1 fb pre m2 ε_tol δ_pole)
    (l : fb.B.S3.S.κ) (h : swarmV5FinalM3HitsOnW'_A1 m2 l) :
    manifoldTransverseSign4D P.orient (discCoreMap4D (m2.W' l))
      (sphereLocalCoreMap4D (plan.gSphere l h) (plan.u_g l h))
      (plan.xe l h).1 (sphereLocalCoord4D (plan.u_g l h)) ≠ 0 := by
  rw [swarmW12ConstPushoffSphere_localCoreMap]; exact plan.gHit_transv l h

private theorem swarmV5FinalM3_A1_exists_local_arc_plan
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre)
    (l : fb.B.S3.S.κ) {ε_t δ_p : ℝ} (hε_t : 0 < ε_t) (hδ_p : 0 < δ_p) :
    ∃ (vOff : swarmV5FinalM3HitsOnW'_A1 m2 l → ClosedD2)
      (ρPush : swarmV5FinalM3HitsOnW'_A1 m2 l → ℝ)
      (xe : swarmV5FinalM3HitsOnW'_A1 m2 l → ClosedD2)
      (u_g : swarmV5FinalM3HitsOnW'_A1 m2 l → SphereS2)
      (Φ : swarmV5FinalM3HitsOnW'_A1 m2 l → (Euc 2 ≃ₜ Euc 2))
      (xs_arc xe_arc : swarmV5FinalM3HitsOnW'_A1 m2 l → Euc 2),
      (∀ h, (vOff h).1 ≠ 0) ∧
      (∀ h, ‖(vOff h).1‖ < min ε_t (1 / 4)) ∧
      Function.Injective vOff ∧
      (∀ h, 0 < ρPush h) ∧
      (∀ h, ‖(vOff h).1‖ + ρPush h ≤ 1) ∧
      (∀ h, (m2.W' l).core (xe h) = (m2.sym l).sphere.parallelPushoff (vOff h) (u_g h)) ∧
      (∀ h, dist (u_g h) symHitPole < δ_p) ∧
      (∀ h, manifoldTransverseSign4D P.orient (discCoreMap4D (m2.W' l))
        (fun u : Euc 2 => (m2.sym l).sphere.extMap (sphereLocalParam4D (u_g h) u, (vOff h).1))
        (xe h).1 (sphereLocalCoord4D (u_g h)) ≠ 0) ∧
      (∀ h (x : ClosedD2) (u : SphereS2),
        (m2.W' l).core x = (m2.sym l).sphere.parallelPushoff (vOff h) u →
        x = xe h ∧ u = u_g h) ∧
      (∀ h, ContDiff ℝ ∞ (Φ h) ∧ ContDiff ℝ ∞ (Φ h).symm) ∧
      (∀ h, xs_arc h ∈ OpenD2 ∧ xe_arc h ∈ OpenD2 ∧ xs_arc h ≠ xe_arc h) ∧
      (∀ h, Φ h (xs_arc h) = h.1.2.2.1 ∧ Φ h (xe_arc h) = (xe h).1) ∧
      (∀ h, Φ h '' ClosedD2 ⊆ Metric.ball (0 : Euc 2) (7 / 16)) ∧
      (∀ h, Disjoint (Φ h '' ClosedD2) (swarmV5FinalM3W'DPSet_A1 m2 l)) ∧
      (∀ h (m : fb.B.S3.S.κ),
        Disjoint (discCoreMap4D (m2.W' l) '' (Φ h '' ClosedD2))
          ((fb.B.S3.pkg.lift m).model.toThickened.thickening ∪
            Set.range (fb.B.S3.pkg.lift m).punctureCap.disc.framing)) ∧
      Pairwise (fun h₁ h₂ => Disjoint (Φ h₁ '' ClosedD2) (Φ h₂ '' ClosedD2)) := by
  classical
  have hH_fin : (swarmV5FinalM3HitsOnW'_A1 m2 l).Finite := swarmV5FinalM3_A1_hits_on_W'_finite m2 l
  let _ : Fintype (swarmV5FinalM3HitsOnW'_A1 m2 l) := hH_fin.fintype
  let mW : ℕ := Fintype.card (swarmV5FinalM3HitsOnW'_A1 m2 l)
  let eH : Fin mW ≃ swarmV5FinalM3HitsOnW'_A1 m2 l := (Fintype.equivFin _).symm
  obtain ⟨x_sym', hxsym_eq, hxsym_lt, hxsym_tr, hxsym_uniq, hxsym_ndp⟩ :=
    swarmV5FinalM3_A1_W'_xsym_props m2 l
  obtain ⟨D_body, hDb_sub, hDb_cov, hDb_avoid, hDb_chart⟩ :=
    swarmV5FinalM3_A1_exists_body_embeddedDisc fb pre m2 l hxsym_eq
  let Z := swarmV5FinalM3W'DPSet_A1 m2 l
  have hZ_fin : Z.Finite := swarmV5FinalM3_A1_W'_dp_finite m2 l
  let _ : Fintype Z := hZ_fin.fintype
  let a : Fin mW → Euc 2 := fun i => (eH i).1.2.2.1
  have ha_mem : ∀ i, a i ∈ Metric.ball (0 : Euc 2) (7 / 16) ∧ a i ∉ Z ∧ a i ∉ D_body.disc := by
    intro i
    have hHit : swarmV5FinalUCore fb (eH i).1.1.1 (eH i).1.1.2 (eH i).1.2.1 =
        (m2.W' l).core (eH i).1.2.2 := (eH i).2
    refine ⟨mem_ball_zero_iff.mpr (swarmV5FinalM3_A1_hit_W'_lt_band m2 hHit), ?_, ?_⟩
    · rintro ⟨hy, m, z, hne, hW⟩
      have heq : (⟨a i, hy⟩ : ClosedD2) = (eH i).1.2.2 := Subtype.ext rfl
      rw [heq] at hne hW
      exact m2.cap_avoid_W'_dp (eH i).1.1.1 (eH i).1.1.2 (eH i).1.2.1 l m (eH i).1.2.2 z hne hW hHit
    · intro hDb
      obtain ⟨hWeq, hW4⟩ := hDb_chart (eH i).1.2.2 hDb
      have hUmem : (fb.B.S3.S.whitney l).core (eH i).1.2.2 ∈
          Set.range (if (eH i).1.1.2 then (fb.U.meridianB_tubed (eH i).1.1.1).framing
            else (fb.U.meridianA_tubed (eH i).1.1.1).framing) := by
        refine ⟨((eH i).1.2.1, ⟨0, mem_closedBall_self zero_le_one⟩), ?_⟩
        cases hb : (eH i).1.1.2
        · simp only [Bool.false_eq_true, ↓reduceIte]
          change (fb.U.meridianA_tubed (eH i).1.1.1).core (eH i).1.2.1 = _
          simpa [swarmV5FinalUCore, hb] using hHit.trans hWeq
        · simp only [↓reduceIte]
          change (fb.U.meridianB_tubed (eH i).1.1.1).core (eH i).1.2.1 = _
          simpa [swarmV5FinalUCore, hb] using hHit.trans hWeq
      exact Set.disjoint_left.mp (fb.U_avoid_whitney_in_chart (eH i).1.1.1 l (eH i).1.1.2)
        hUmem ⟨⟨(eH i).1.2.2, rfl⟩, hW4⟩
  have ha_inj : Function.Injective a := fun i j hij => by
    apply eH.injective; apply Subtype.ext
    have hy : (eH i).1.2.2 = (eH j).1.2.2 := Subtype.ext hij
    have hUU : swarmV5FinalUCore fb (eH i).1.1.1 (eH i).1.1.2 (eH i).1.2.1 =
        swarmV5FinalUCore fb (eH j).1.1.1 (eH j).1.1.2 (eH j).1.2.1 :=
      (eH i).2.trans (hy ▸ (eH j).2.symm)
    have hkbx : ((eH i).1.1.1, (eH i).1.1.2, (eH i).1.2.1) =
        ((eH j).1.1.1, (eH j).1.1.2, (eH j).1.2.1) := by
      by_contra hne
      exact m2.W'_avoid_U_segs (eH i).1.1.1 l (eH i).1.1.2 (eH i).1.2.1
        (swarmV5FinalM3_U_dp_mem_segSet fb hne hUU) ⟨(eH i).1.2.2, (eH i).2.symm⟩
    exact Prod.ext (Prod.ext (Prod.mk.inj hkbx).1 (Prod.mk.inj (Prod.mk.inj hkbx).2).1)
      (Prod.ext (Prod.mk.inj (Prod.mk.inj hkbx).2).2 hy)
  have ha_ne_sym : ∀ i, a i ≠ x_sym'.1 := fun i h =>
    pre.U_cap_avoid_sym_q (eH i).1.1.1 l (eH i).1.1.2 (eH i).1.2.1
      ((eH i).2.trans ((Subtype.ext h : (eH i).1.2.2 = x_sym') ▸ hxsym_eq))
  have hxsym_notZ : x_sym'.1 ∉ Z := by
    rintro ⟨hy, m, z, hne, hW⟩
    have heq : (⟨x_sym'.1, hy⟩ : ClosedD2) = x_sym' := Subtype.ext rfl
    rw [heq] at hne hW; exact hxsym_ndp m z (Ne.symm hne) hW.symm
  obtain ⟨δ_inj, ε_inj, hδinj_pos, hεinj_pos, _, hinj_sym⟩ :=
    sphere_framing_uniform_local_inj (m2.sym l).sphere
  have hDb_cl : IsClosed D_body.disc :=
    ((isCompact_closedBall (0 : Euc 2) 1).image_of_continuousOn
      (D_body.cd_φ.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num)))).isClosed
  have hd_Db : 0 < Metric.infDist x_sym'.1 D_body.disc :=
    (hDb_cl.notMem_iff_infDist_pos ⟨D_body.φ 0, 0, mem_closedBall_self zero_le_one, rfl⟩).mp hDb_avoid
  let base_δ : ℝ := min (min (7 / 16 - ‖x_sym'.1‖) (Metric.infDist x_sym'.1 D_body.disc)) (min δ_p (δ_inj / 2))
  have hbase_pos : 0 < base_δ :=
    lt_min (lt_min (by linarith) hd_Db) (lt_min hδ_p (half_pos hδinj_pos))
  obtain ⟨δ₁, hδ₁_pos, hδ₁_le_b, hδ₁_le_Z⟩ := swarmV5Seal_finset_fold_min_pos base_δ
    (fun z : Z => dist x_sym'.1 z.1) hbase_pos (fun z => dist_pos.mpr fun h => hxsym_notZ (h ▸ z.2))
  obtain ⟨δ_pt, hδpt_pos, hδpt_le_1, hδpt_le_a⟩ := swarmV5Seal_finset_fold_min_pos δ₁
    (fun i : Fin mW => dist x_sym'.1 (a i)) hδ₁_pos (fun i => dist_pos.mpr (Ne.symm (ha_ne_sym i)))
  obtain ⟨ε_st, hεst_pos, _, hst_spec⟩ :=
    swarmW12_disc_sphere_constPushoff_unique_near P.orient (m2.W' l) (swarmV5FinalM3SymObs_A1 m2 l)
      (m2.sym l).regular
      ((m2.sym_avoid_collar l l).mono_right (swarmV5FinalM3_bW_subset_collar fb l))
      (hxsym_eq.trans (m2.sym l).hit_eq.symm) (fun x u h => (hxsym_uniq u x h.symm).symm) hxsym_tr hδpt_pos
  let r_v : ℝ := min (min ε_t (1 / 4)) (min ε_st ε_inj)
  have hrv_pos : 0 < r_v := lt_min (lt_min hε_t (by norm_num)) (lt_min hεst_pos hεinj_pos)
  let e0 : Euc 2 := WithLp.toLp 2 ![1, 0]
  have he0_norm : ‖e0‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e0]
  let sc : Fin mW → ℝ := fun i => ((i.1 : ℝ) + 1) / ((mW : ℝ) + 2) * r_v
  have hsc_pos : ∀ i, 0 < sc i := fun i => by dsimp only [sc]; positivity
  have hsc_lt : ∀ i, sc i < r_v := fun i => by
    dsimp only [sc]
    have hlt1 : ((i.1 : ℝ) + 1) / ((mW : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast (show i.1 + 1 < mW + 2 by omega)
    nlinarith
  have hsc_inj : Function.Injective sc := fun i j hij => by
    dsimp only [sc] at hij
    have h2 : (i.1 : ℝ) + 1 = (j.1 : ℝ) + 1 :=
      (div_left_inj' (by positivity : ((mW : ℝ) + 2) ≠ 0)).mp (mul_right_cancel₀ hrv_pos.ne' hij)
    exact Fin.ext (by exact_mod_cast (by linarith : (i.1 : ℝ) = (j.1 : ℝ)))
  let vFin : Fin mW → ClosedD2 := fun i =>
    ⟨sc i • e0, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (hsc_pos i).le, he0_norm, mul_one]
      exact (hsc_lt i).le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (by norm_num))))⟩
  have hv_norm : ∀ i, ‖(vFin i).1‖ = sc i := fun i => by
    change ‖sc i • e0‖ = sc i; rw [norm_smul, Real.norm_of_nonneg (hsc_pos i).le, he0_norm, mul_one]
  choose xeF ugF hHitF hdxF hduF htrF huniqF using fun i => hst_spec (vFin i)
    (by rw [hv_norm]; exact (hsc_lt i).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  let b : Fin mW → Euc 2 := fun i => (xeF i).1
  have hdx_pt : ∀ i, dist (b i) x_sym'.1 < δ_pt := fun i => by simpa [b, Subtype.dist_eq] using hdxF i
  have hb_mem : ∀ i, b i ∈ Metric.ball (0 : Euc 2) (7 / 16) ∧ b i ∉ Z ∧ b i ∉ D_body.disc := by
    intro i; have hd_b := (hdx_pt i).trans_le (hδpt_le_1.trans hδ₁_le_b)
    refine ⟨mem_ball_zero_iff.mpr ?_, ?_, ?_⟩
    · have htri : ‖b i‖ ≤ ‖x_sym'.1‖ + dist (b i) x_sym'.1 := by
        rw [dist_eq_norm]; have := norm_add_le x_sym'.1 (b i - x_sym'.1); simpa using this
      linarith [hd_b.trans_le ((min_le_left _ _).trans (min_le_left _ _))]
    · intro hmem; have h2 := (hdx_pt i).trans_le hδpt_le_1; rw [dist_comm] at h2
      linarith [hδ₁_le_Z ⟨b i, hmem⟩]
    · intro hmem; have h2 := hd_b.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      rw [dist_comm] at h2; linarith [Metric.infDist_le_dist_of_mem (x := x_sym'.1) hmem]
  have hb_inj : Function.Injective b := fun i j hij => by
    have hfr : (m2.sym l).sphere.framing (ugF i, vFin i) = (m2.sym l).sphere.framing (ugF j, vFin j) :=
      (hHitF i).symm.trans ((Subtype.ext hij : xeF i = xeF j) ▸ hHitF j)
    have hdu_i : dist (ugF i) symHitPole < δ_inj / 2 :=
      (hduF i).trans_le (hδpt_le_1.trans (hδ₁_le_b.trans ((min_le_right _ _).trans (min_le_right _ _))))
    have hdu_j : dist (ugF j) symHitPole < δ_inj / 2 :=
      (hduF j).trans_le (hδpt_le_1.trans (hδ₁_le_b.trans ((min_le_right _ _).trans (min_le_right _ _))))
    by_contra hne
    have hv_ne : (vFin i).1 ≠ (vFin j).1 := fun he => by
      have := congrArg norm he; rw [hv_norm i, hv_norm j] at this; exact hne (hsc_inj this)
    exact hinj_sym (ugF i) (ugF j) (vFin i).1 (vFin j).1
      ((dist_triangle (ugF i) symHitPole (ugF j)).trans_lt (by rw [dist_comm symHitPole]; linarith))
      (by rw [hv_norm]; exact (hsc_lt i).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      (by rw [hv_norm]; exact (hsc_lt j).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      (Or.inr hv_ne) (by rw [(m2.sym l).sphere.extMap_eq, (m2.sym l).sphere.extMap_eq]; exact hfr)
  have hab_disj : ∀ i j, a i ≠ b j := fun i j h => by
    have h2 := hdx_pt j; rw [← h, dist_comm] at h2; linarith [hδpt_le_a i]
  obtain ⟨ΦF, xsF, xeAF, hΦ_cd, hpts, hΦ_end, hΦ_ball, hΦ_Z, hΦ_Db, hΦ_pw⟩ :=
    swarmV5Seal_exists_disjoint_arc_ellipses (by norm_num : (0 : ℝ) < 7 / 16)
      hZ_fin D_body hDb_sub mW a b ha_mem hb_mem ha_inj hb_inj hab_disj
  let vOff := fun h => vFin (eH.symm h)
  refine ⟨vOff, fun _ => 1 / 2, fun h => xeF (eH.symm h), fun h => ugF (eH.symm h),
    fun h => ΦF (eH.symm h), fun h => xsF (eH.symm h), fun h => xeAF (eH.symm h),
    fun h h0 => by have := hv_norm (eH.symm h); rw [h0, norm_zero] at this; linarith [hsc_pos (eH.symm h)],
    fun h => by dsimp only [vOff]; rw [hv_norm]; exact (hsc_lt _).trans_le (min_le_left _ _),
    fun h₁ h₂ heq => by
      have := congrArg (fun v : ClosedD2 => ‖v.1‖) heq
      dsimp only [vOff] at this; rw [hv_norm, hv_norm] at this
      exact eH.symm.injective (hsc_inj this),
    fun _ => by norm_num,
    fun h => by dsimp only [vOff]; rw [hv_norm]; linarith [(hsc_lt (eH.symm h)).le.trans ((min_le_left _ _).trans (min_le_right _ _))],
    fun h => hHitF (eH.symm h),
    fun h => (hduF (eH.symm h)).trans_le (hδpt_le_1.trans (hδ₁_le_b.trans ((min_le_right _ _).trans (min_le_left _ _)))),
    fun h => htrF (eH.symm h),
    fun h => huniqF (eH.symm h),
    fun h => hΦ_cd (eH.symm h),
    fun h => hpts (eH.symm h),
    fun h => ⟨by simpa [a] using (hΦ_end (eH.symm h)).1, (hΦ_end (eH.symm h)).2⟩,
    fun h => hΦ_ball (eH.symm h),
    fun h => hΦ_Z (eH.symm h),
    fun h m => by
      rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hbp
      have hu_lt : ‖u‖ < 7 / 16 := mem_ball_zero_iff.mp (hΦ_ball (eH.symm h) hu)
      let x : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩
      rw [discCoreMap4D_eq_core (m2.W' l) x] at hbp
      by_cases hml : m = l
      · subst hml; exact Set.disjoint_left.mp (hΦ_Db (eH.symm h)) hu (hDb_cov x hu_lt hbp)
      · exact Set.disjoint_left.mp (m2.hW'_foreign_bodyPunc m l hml) ⟨x, rfl⟩ hbp,
    fun h₁ h₂ hne => hΦ_pw (fun he => hne (eH.symm.injective he))⟩

/-- **UNCONDITIONAL Global Voronoi-Separated Arc & Pushoff Plan on Amendment A1
(`swarmV5FinalM3_A1_exists_global_arc_plan`)**:
For EVERY `(fb, pre, m2 : SwarmV5FinalM2_A1 fb pre)` and ANY positive per-sphere tolerances
`ε_tol, δ_pole : κ → ℝ`, constructs pairwise-distinct nonzero constant-offset pushoffs, disjoint
guiding-arc ellipses avoiding double points and body/puncture discs, and globally pairwise-disjoint
Voronoi open neighborhoods `V_open l h` with tube radius caps `r_tube l h > 0`! -/
theorem swarmV5FinalM3_A1_exists_global_arc_plan
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre)
    (ε_tol δ_pole : fb.B.S3.S.κ → ℝ)
    (hε_tol : ∀ l, 0 < ε_tol l) (hδ_pole : ∀ l, 0 < δ_pole l) :
    Nonempty (SwarmV5FinalM3GlobalArcPlan_A1 fb pre m2 ε_tol δ_pole) := by
  classical
  choose vOff ρPush xe u_g Φ xs_arc xe_arc
    hv_ne hv_lt hv_inj hρ_pos hρ_sum hg_eq hug_cl hg_tr hg_uniq
    hΦ_cd hpts hΦ_end hΦ_ball hΦ_Z hΦ_bp hΦ_pw
    using fun l => swarmV5FinalM3_A1_exists_local_arc_plan fb pre m2 l (hε_tol l) (hδ_pole l)
  have hdisc_sub_core : ∀ l h,
      discCoreMap4D (m2.W' l) '' (Φ l h '' ClosedD2) ⊆ Set.range (m2.W' l).core := by
    rintro l h _ ⟨u, hu, rfl⟩
    let x : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp (hΦ_ball l h hu)])⟩
    exact ⟨x, (discCoreMap4D_eq_core (m2.W' l) x).symm⟩
  have hΦ_collar : ∀ l h m, Disjoint (discCoreMap4D (m2.W' l) '' (Φ l h '' ClosedD2))
      (Set.range (fb.B.S3.S.outerCollar m).collarMap) := by
    intro l h m; rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hcol
    have hu_lt : ‖u‖ < 7 / 16 := mem_ball_zero_iff.mp (hΦ_ball l h hu)
    let x : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩
    rw [discCoreMap4D_eq_core (m2.W' l) x] at hcol
    exact swarmV5FinalM3_A1_W'_int_avoid_all_collars m2 l m x hu_lt hcol
  have hΦ_forW : ∀ l h m, m ≠ l →
      Disjoint (discCoreMap4D (m2.W' l) '' (Φ l h '' ClosedD2)) (Set.range (m2.W' m).core) := by
    intro l h m hml; rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨z, hz⟩
    have hu_d2 : u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp (hΦ_ball l h hu)])
    rw [discCoreMap4D_eq_core (m2.W' l) ⟨u, hu_d2⟩] at hz
    exact Set.disjoint_left.mp (hΦ_Z l h) hu
      ⟨hu_d2, m, z, fun he => hml (congrArg Prod.fst he).symm, hz.symm⟩
  let α := Σ l : fb.B.S3.S.κ, swarmV5FinalM3HitsOnW'_A1 m2 l
  let A_set : α → Set M := fun p => discCoreMap4D (m2.W' p.1) '' (Φ p.1 p.2 '' ClosedD2)
  have hsmW : ∀ l, Continuous (discCoreMap4D (m2.W' l)) := fun l =>
    ((m2.W' l).contMDiff_extMap.comp
      (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff).continuous
  have hA_ne : ∀ p : α, (A_set p).Nonempty := fun p =>
    ⟨_, ⟨Φ p.1 p.2 0, ⟨0, mem_closedBall_self zero_le_one, rfl⟩, rfl⟩⟩
  have hA_cpt : ∀ p : α, IsCompact (A_set p) := fun p =>
    ((isCompact_closedBall (0 : Euc 2) 1).image (hΦ_cd p.1 p.2).1.continuous).image (hsmW p.1)
  have hA_lf : LocallyFinite A_set := fun x => by
    obtain ⟨U, hU, hfin⟩ := m2.hW'_lf x
    refine ⟨U, hU, (hfin.biUnion fun l _ =>
      (let _ : Fintype (swarmV5FinalM3HitsOnW'_A1 m2 l) := (swarmV5FinalM3_A1_hits_on_W'_finite m2 l).fintype
       Set.finite_univ.image (fun h : swarmV5FinalM3HitsOnW'_A1 m2 l => (⟨l, h⟩ : α)))).subset ?_⟩
    rintro ⟨l, h⟩ ⟨q, hqA, hqU⟩
    exact mem_iUnion₂.mpr ⟨l, ⟨q, (m2.W' l).range_core_subset (hdisc_sub_core l h hqA), hqU⟩,
      ⟨h, mem_univ h, rfl⟩⟩
  have hA_pw : Pairwise (fun p q : α => Disjoint (A_set p) (A_set q)) := by
    rintro ⟨l₁, h₁⟩ ⟨l₂, h₂⟩ hne
    by_cases hl : l₁ = l₂
    · subst hl
      have hh : h₁ ≠ h₂ := fun he => hne (by subst he; rfl)
      rw [Set.disjoint_left]; rintro _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, hEq⟩
      have hd1 : u₁ ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp (hΦ_ball l₁ h₁ hu₁)])
      have hd2 : u₂ ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp (hΦ_ball l₁ h₂ hu₂)])
      have hu_ne : u₁ ≠ u₂ := fun he => Set.disjoint_left.mp (hΦ_pw l₁ hh) hu₁ (he ▸ hu₂)
      rw [discCoreMap4D_eq_core (m2.W' l₁) ⟨u₁, hd1⟩, discCoreMap4D_eq_core (m2.W' l₁) ⟨u₂, hd2⟩] at hEq
      exact Set.disjoint_left.mp (hΦ_Z l₁ h₁) hu₁
        ⟨hd1, l₁, ⟨u₂, hd2⟩, fun he => hu_ne (congrArg (fun t => t.2.1) he), hEq.symm⟩
    · exact (hΦ_forW l₁ h₁ l₂ (Ne.symm hl)).mono_right (hdisc_sub_core l₂ h₂)
  obtain ⟨V, hV_open, hV_sub, hV_pw⟩ := swarmV5Seal_voronoi_open_sep A_set hA_ne hA_cpt hA_lf hA_pw
  have hr_ex : ∀ p : α, ∃ r_t : ℝ, 0 < r_t ∧
      (m2.W' p.1).extMap '' (euc2ProdToEuc4 '' ((Φ p.1 p.2 '' ClosedD2) ×ˢ Metric.ball (0 : Euc 2) r_t)) ⊆
        V p := fun p => by
    let fE : Euc 2 × Euc 2 → M := fun q => (m2.W' p.1).extMap (euc2ProdToEuc4 q)
    have hfE_cont : Continuous fE :=
      ((m2.W' p.1).contMDiff_extMap.comp contDiff_euc2ProdToEuc4.contMDiff).continuous
    have hK_cpt : IsCompact (Φ p.1 p.2 '' ClosedD2) :=
      (isCompact_closedBall (0 : Euc 2) 1).image (hΦ_cd p.1 p.2).1.continuous
    obtain ⟨_, W, _, hWo, hKsub, h0W, hKW⟩ := generalized_tube_lemma
      hK_cpt (isCompact_singleton (x := (0 : Euc 2))) ((hV_open p).preimage hfE_cont)
      (by rintro ⟨u, v⟩ ⟨hu, hv⟩; cases mem_singleton_iff.mp hv; exact hV_sub p ⟨u, hu, rfl⟩)
    obtain ⟨r_t, hrt_pos, hrt_sub⟩ := Metric.mem_nhds_iff.mp (hWo.mem_nhds (h0W rfl))
    exact ⟨r_t, hrt_pos, by rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩; exact hKW ⟨hKsub hu, hrt_sub hv⟩⟩
  choose r_t hrt_pos hrt_sub using hr_ex
  refine ⟨{
    vOff := vOff, vOff_ne_zero := hv_ne, vOff_lt := hv_lt, vOff_inj := hv_inj
    ρPush := ρPush, ρPush_pos := hρ_pos, ρPush_sum := hρ_sum
    xe := xe, u_g := u_g, gHit_eq := hg_eq, u_g_close := hug_cl, gHit_transv := hg_tr, gHit_uniq := hg_uniq
    Φ := Φ, Φ_cd := hΦ_cd, xs_arc := xs_arc, xe_arc := xe_arc, arc_pts_open := hpts
    Φ_xs := fun l h => (hΦ_end l h).1, Φ_xe := fun l h => (hΦ_end l h).2
    Φ_sub_band := hΦ_ball, Φ_avoid_dp := hΦ_Z, Φ_avoid_bodyPunc := hΦ_bp
    Φ_avoid_collar := hΦ_collar
    Φ_avoid_outer_meridian := fun l h m b' => (m2.hW'_outer_meridian_disj m l b').mono_left (hdisc_sub_core l h)
    Φ_avoid_foreign_W' := hΦ_forW
    Φ_avoid_foreign_sym := fun l h m hml => (m2.sym_off_diag m l hml).symm.mono_left (hdisc_sub_core l h)
    Φ_pw := hΦ_pw
    Φ_only_U := fun l h k b x ⟨u, hu, hEq⟩ => by
      let z : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp (hΦ_ball l h hu)])⟩
      let h' : swarmV5FinalM3HitsOnW'_A1 m2 l := ⟨((k, b), (x, z)), hEq.symm.trans (discCoreMap4D_eq_core (m2.W' l) z)⟩
      have hheq : h' = h := by
        by_contra hne
        exact Set.disjoint_left.mp (hΦ_pw l hne)
          ⟨xs_arc l h', Metric.ball_subset_closedBall (hpts l h').1, (hΦ_end l h').1⟩ hu
      have hval := congrArg Subtype.val hheq
      exact ⟨congrArg (fun t => t.1.1) hval, congrArg (fun t => t.1.2) hval, congrArg (fun t => t.2.1) hval⟩
    Φ_only_g := fun l h h' w ⟨u, hu, hEq⟩ => by
      let z : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp (hΦ_ball l h hu)])⟩
      obtain ⟨hz, hw⟩ := hg_uniq l h' z w ((discCoreMap4D_eq_core (m2.W' l) z).symm.trans hEq)
      have hheq : h' = h := by
        by_contra hne
        exact Set.disjoint_left.mp (hΦ_pw l hne)
          ⟨xe_arc l h', Metric.ball_subset_closedBall (hpts l h').2.1,
            (hΦ_end l h').2.trans (congrArg Subtype.val hz.symm)⟩ hu
      subst hheq; exact ⟨rfl, hw⟩
    V_open := fun l h => V ⟨l, h⟩, V_isOpen := fun l h => hV_open ⟨l, h⟩
    V_contains := fun l h => hV_sub ⟨l, h⟩, V_pw := hV_pw
    r_tube := fun l h => r_t ⟨l, h⟩, r_tube_pos := fun l h => hrt_pos ⟨l, h⟩
    r_tube_sub_V := fun l h => hrt_sub ⟨l, h⟩ }⟩

end GlobalVoronoiArcsA1

#print axioms swarmV5FinalM3_A1_exists_global_arc_plan

end Poincare4DModern.Core
