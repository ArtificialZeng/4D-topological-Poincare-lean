import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM3_04B3a_StabilityData4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm V5 Final M3 — Part 4B3: Transversality & Unconditional 28/30 Theorem

Proves full mutual and self transversality (`cap_transverse`) for piped, centrally-thinned
meridian caps built from `SwarmV5FinalM3StabData`, assembles `SwarmV5FinalM3Thinned28`
(covering **28 of 30** fields of `SwarmV5TubedCapsPackage m2.S3'`), and exports the
**100% unconditional** flagship theorem `swarmV5FinalM3_exists_28_of_30_uncond` on `#66`'s
frozen specification `(fb, pre, m2)`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section TransversalityAndThinned28

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

/-- Weaken a piped cap `CInfFramedDisc` from `stage3WhitneyObstacle` back to `K` (preserves
`.framing`, `.core`, `.extMap`, and `discCoreMap4D` definitionally). -/
def swarmV5FinalM3WeakenCapA
    {fb : SwarmV5FinalBase η_fill P A} (k : fb.B.S3.S.κ)
    (D : CInfFramedDisc (swarmV5FinalCapBdy fb k false)) :
    CInfFramedDisc (preparedWeakenBoundary
      ((fb.B.S3.pkg.lift k).model.toThickened.basisA
        ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle fb.B.S3.S)) :=
  { D with disjoint_K := D.disjoint_K.mono_right (swarmW05_K_subset_obstacle fb.B.S3.S) }

def swarmV5FinalM3WeakenCapB
    {fb : SwarmV5FinalBase η_fill P A} (k : fb.B.S3.S.κ)
    (D : CInfFramedDisc (swarmV5FinalCapBdy fb k true)) :
    CInfFramedDisc (preparedWeakenBoundary
      ((fb.B.S3.pkg.lift k).model.toThickened.basisB
        ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle fb.B.S3.S)) :=
  { D with disjoint_K := D.disjoint_K.mono_right (swarmW05_K_subset_obstacle fb.B.S3.S) }

/-- Helper: every tube-annulus point `x` on `(k, b)` is disjoint from every other cap core point
`(l, b', y) ≠ (k, b, x)`. -/
lemma swarmV5FinalM3_no_tube_inter
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2 fb pre} {ε_tol δ_pole : fb.B.S3.S.κ → ℝ}
    {plan : SwarmV5FinalM3GlobalArcPlan fb pre m2 ε_tol δ_pole}
    {dodge : SwarmV5FinalM3CapDodge fb pre m2}
    (caps : ∀ k b, SwarmV5FinalM3SingleCapData fb pre m2 plan dodge k b)
    {k l : fb.B.S3.S.κ} {b b' : Bool} {x y : ClosedD2}
    (hne : (k, b, x) ≠ (l, b', y))
    (h : swarmV5FinalM3HitsOnU m2 k b)
    (h1 : 1 / 2 * (caps k b).ρ_exc h ≤ ‖x.1 - (dodge.ψ k b).symm h.1.2.1.1‖)
    (h2 : ‖x.1 - (dodge.ψ k b).symm h.1.2.1.1‖ < (caps k b).ρ_exc h) :
    (caps k b).D_cap.core x ≠ (caps l b').D_cap.core y := by
  intro hEq
  have hmem : (caps k b).D_cap.core x ∈ (caps k b).imgBall h := (caps k b).core_tube_mem h x h1 h2
  by_cases yout : ∀ h' : swarmV5FinalM3HitsOnU m2 l b',
      (caps l b').ρ_exc h' ≤ ‖y.1 - (dodge.ψ l b').symm h'.1.2.1.1‖
  · by_cases hkb : (k, b) = (l, b')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkb
      exact (caps k b).core_tube_disj_own_outer h x y h1 h2 yout hEq
    · rw [(caps l b').core_outer y yout] at hEq
      exact Set.disjoint_left.mp ((caps k b).imgBall_avoid_other_U h l b' (Ne.symm hkb))
        hmem ⟨_, hEq.symm⟩
  · push Not at yout; obtain ⟨h', yh'⟩ := yout
    by_cases yt : 1 / 2 * (caps l b').ρ_exc h' ≤ ‖y.1 - (dodge.ψ l b').symm h'.1.2.1.1‖
    · by_cases hsame : (⟨h.1.1, swarmV5FinalM3HitUToW' h⟩ : Σ m, swarmV5FinalM3HitsOnW' m2 m) =
          ⟨h'.1.1, swarmV5FinalM3HitUToW' h'⟩
      · have hkb : (k, b) = (l, b') :=
          congrArg (fun p : Σ m, swarmV5FinalM3HitsOnW' m2 m => p.2.1.1) hsame
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkb
        have hheq : h = h' := Subtype.ext (Prod.ext (congrArg Sigma.fst hsame)
          (congrArg (fun p : Σ m, swarmV5FinalM3HitsOnW' m2 m => p.2.1.2) hsame))
        subst hheq
        exact hne (by rw [(caps k b).core_tube_inj h ⟨h1, h2⟩ ⟨yt, yh'⟩ hEq])
      · exact Set.disjoint_left.mp (plan.V_pw hsame)
          ((caps k b).imgBall_sub_V h hmem)
          ((caps l b').imgBall_sub_V h' (hEq ▸ (caps l b').core_tube_mem h' y yt yh'))
    · push Not at yt
      by_cases hll : h'.1.1 = h.1.1
      · let hW' : swarmV5FinalM3HitsOnW' m2 h.1.1 := ⟨((l, b'), h'.1.2), hll ▸ h'.2⟩
        by_cases hhh : hW' = swarmV5FinalM3HitUToW' h
        · have hkb : (l, b') = (k, b) := congrArg (fun t => t.1.1) hhh
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkb
          have hheq : h' = h := Subtype.ext (Prod.ext hll (congrArg (fun t => t.1.2) hhh))
          subst hheq
          exact (caps l b').core_tube_disj_own_inner h' x y h1 h2 yt hEq
        · rw [(caps l b').core_inner h' y yt.le] at hEq
          have htr : ∀ (m : fb.B.S3.S.κ) (hm : m = h.1.1) (hu : swarmV5FinalM3HitsOnW' m2 m) (w : SphereS2),
              (m2.sym m).sphere.parallelPushoff (plan.vOff m hu) w =
              (plan.gSphere h.1.1 ⟨hu.1, hm ▸ hu.2⟩).core w := by
            rintro _ rfl hu w; exact (plan.gSphere_core _ hu w).symm
          rw [htr h'.1.1 hll (swarmV5FinalM3HitUToW' h')] at hEq
          exact Set.disjoint_left.mp ((caps k b).imgBall_avoid_other_g h hW' hhh) hmem ⟨_, hEq.symm⟩
      · rw [(caps l b').core_inner h' y yt.le] at hEq
        exact Set.disjoint_left.mp ((caps k b).imgBall_avoid_foreign_sym h h'.1.1 hll) hmem ⟨_, hEq.symm⟩

/-- Any `u' : SphereS2` within `poleSep l / 4` of an unpushed hit `u` (at distance `≥ poleSep l`
from `symHitPole`) lifts into the STRICT interior `‖x.1 - ctr‖ < 1 / 2 * ρ_exc h`. -/
lemma swarmV5FinalM3_inner_hit_strict_lt
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2 fb pre} {ψ ψ_cd ψ_fix}
    (sd : SwarmV5FinalM3StabData fb pre m2 ψ ψ_cd ψ_fix)
    {plan : SwarmV5FinalM3GlobalArcPlan fb pre m2 sd.ε_tol sd.δ_pole}
    (caps : ∀ k b, SwarmV5FinalM3SingleCapData fb pre m2 plan sd.toCapDodge k b)
    {k : fb.B.S3.S.κ} {b : Bool} (h : swarmV5FinalM3HitsOnU m2 k b)
    {u u' : SphereS2}
    (hu_sep : sd.poleSep h.1.1 ≤ dist u symHitPole)
    (hu_close : dist u' u < sd.poleSep h.1.1 / 4) :
    let u₀ := plan.u_g h.1.1 (swarmV5FinalM3HitUToW' h)
    let off := swarmV5FinalM3InnerCapInv u₀ ((caps k b).flip_b h) ((caps k b).c_cap h) u'
    sd.poleSep h.1.1 / 2 ≤ dist u' u₀ ∧
    ‖off‖ < 1 / 2 * (caps k b).ρ_exc h ∧
    ‖(ψ k b).symm h.1.2.1.1 + off‖ < 1 / 2 := by
  intro u₀ off
  have hsep : sd.poleSep h.1.1 / 2 ≤ dist u' u₀ := by
    have hug := lt_of_lt_of_le (plan.u_g_close h.1.1 (swarmV5FinalM3HitUToW' h)) (sd.δ_pole_le_sep h.1.1)
    have htri1 := dist_triangle u u' symHitPole
    have htri2 := dist_triangle u' u₀ symHitPole
    rw [dist_comm u u'] at htri1; linarith
  have hsm : 2 / ((caps k b).c_cap h * (caps k b).ρ_exc h) < (sd.poleSep h.1.1 / 2) / 2 := by
    have := (caps k b).c_small h
    change 2 / ((caps k b).c_cap h * (caps k b).ρ_exc h) < sd.ρ_loc h.1.1 at this
    rw [sd.ρ_loc_eq] at this; linarith [sd.poleSep_pos h.1.1]
  have hoff : ‖off‖ < 1 / 2 * (caps k b).ρ_exc h :=
    swarmV5FinalM3_innerCapInv_norm_lt ((caps k b).c_pos h) ((caps k b).ρ_pos h)
      (by linarith [sd.poleSep_pos h.1.1]) hsm hsep
  have hhalf : ‖(ψ k b).symm h.1.2.1.1 + off‖ < 1 / 2 := by
    refine mem_ball_zero_iff.mp ((caps k b).in_half h (Metric.mem_closedBall.mpr ?_))
    change dist ((ψ k b).symm h.1.2.1.1 + off) ((ψ k b).symm h.1.2.1.1) ≤ (caps k b).ρ_exc h
    rw [dist_eq_norm, add_sub_cancel_left]; linarith [(caps k b).ρ_pos h]
  exact ⟨hsep, hoff, hhalf⟩

lemma swarmV5FinalM3_outer_UU_strict
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2 fb pre} {ψ ψ_cd ψ_fix}
    (sd : SwarmV5FinalM3StabData fb pre m2 ψ ψ_cd ψ_fix)
    {plan : SwarmV5FinalM3GlobalArcPlan fb pre m2 sd.ε_tol sd.δ_pole}
    (caps : ∀ k b, SwarmV5FinalM3SingleCapData fb pre m2 plan sd.toCapDodge k b)
    {k l : fb.B.S3.S.κ} {b b' : Bool} {x y : ClosedD2}
    (hne : (k, b, x) ≠ (l, b', y))
    (hEq : swarmV5FinalUCore fb k b ⟨ψ k b x.1, sd.toCapDodge.maps_closedD2 k b x⟩ =
           swarmV5FinalUCore fb l b' ⟨ψ l b' y.1, sd.toCapDodge.maps_closedD2 l b' y⟩) :
    ‖x.1‖ < 1 / 2 ∧ ∀ h : swarmV5FinalM3HitsOnU m2 k b,
      (caps k b).ρ_exc h < ‖x.1 - (ψ k b).symm h.1.2.1.1‖ := by
  have hne' : (k, b, (⟨ψ k b x.1, sd.toCapDodge.maps_closedD2 k b x⟩ : ClosedD2)) ≠
      (l, b', ⟨ψ l b' y.1, sd.toCapDodge.maps_closedD2 l b' y⟩) := fun he => by
    have hk := congrArg Prod.fst he
    have hb := congrArg (fun p => p.2.1) he
    subst hk; subst hb
    have hxy := congrArg (fun p => p.2.2.1) he
    exact hne (by have : x = y := Subtype.ext ((ψ k b).injective hxy); subst this; rfl)
  have hlt := (swarmV5FinalM3_U_inter_lt_half fb hne' hEq).1
  refine ⟨(sd.toCapDodge.norm_lt_half_iff k b x.1).mp hlt, fun h => ?_⟩
  have hseg := swarmV5FinalM3_U_dp_mem_segSet fb hne' hEq
  have hge := sd.UU_avoid_cap k b h _ hseg
  rw [(ψ k b).symm_apply_apply] at hge
  exact lt_of_lt_of_le ((caps k b).ρ_lt_max h) hge

lemma swarmV5FinalM3_outer_US_strict
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2 fb pre} {ψ ψ_cd ψ_fix}
    (sd : SwarmV5FinalM3StabData fb pre m2 ψ ψ_cd ψ_fix)
    {plan : SwarmV5FinalM3GlobalArcPlan fb pre m2 sd.ε_tol sd.δ_pole}
    (caps : ∀ k b, SwarmV5FinalM3SingleCapData fb pre m2 plan sd.toCapDodge k b)
    {l k : fb.B.S3.S.κ} {b : Bool} {x x_u : ClosedD2} {u : SphereS2}
    (hEq : swarmV5FinalUCore fb k b x_u = (m2.sym l).sphere.core u)
    (hdist : dist (⟨ψ k b x.1, sd.toCapDodge.maps_closedD2 k b x⟩ : ClosedD2) x_u < sd.δ_US l k b) :
    ‖x.1‖ < 1 / 2 ∧ ∀ h : swarmV5FinalM3HitsOnU m2 k b,
      (caps k b).ρ_exc h < ‖x.1 - (ψ k b).symm h.1.2.1.1‖ := by
  obtain ⟨hhalf, hcap⟩ := sd.US_avoid_cap l k b x_u ⟨ψ k b x.1, sd.toCapDodge.maps_closedD2 k b x⟩ u hEq hdist
  refine ⟨(sd.toCapDodge.norm_lt_half_iff k b x.1).mp hhalf, fun h => ?_⟩
  have hge := hcap h
  rw [(ψ k b).symm_apply_apply] at hge
  exact lt_of_lt_of_le ((caps k b).ρ_lt_max h) hge

/-- Full mutual and self transversality (`cap_transverse`) for ANY piped family built from
`SwarmV5FinalM3StabData`. -/
theorem swarmV5FinalM3_cap_transverse
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2 fb pre} {ψ ψ_cd ψ_fix}
    (sd : SwarmV5FinalM3StabData fb pre m2 ψ ψ_cd ψ_fix)
    {plan : SwarmV5FinalM3GlobalArcPlan fb pre m2 sd.ε_tol sd.δ_pole}
    (caps : ∀ k b, SwarmV5FinalM3SingleCapData fb pre m2 plan sd.toCapDodge k b)
    (k l : fb.B.S3.S.κ) (b b' : Bool) (x y : ClosedD2)
    (hne : (k, b, x) ≠ (l, b', y)) :
    IsManifoldTransverseAt 4
      (discCoreMap4D (caps k b).D_cap) (discCoreMap4D (caps l b').D_cap) x.1 y.1 := by
  by_cases hEq_m : discCoreMap4D (caps k b).D_cap x.1 = discCoreMap4D (caps l b').D_cap y.1
  · refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq_m).mp ?_
    have hEq_c : (caps k b).D_cap.core x = (caps l b').D_cap.core y := by
      rwa [discCoreMap4D_eq_core, discCoreMap4D_eq_core] at hEq_m
    have hUS_sgn : ∀ {k₁ l₁ : fb.B.S3.S.κ} {b₁ b₁' : Bool} {x₁ y₁ : ClosedD2}
        (xout : ∀ h, (caps k₁ b₁).ρ_exc h ≤ ‖x₁.1 - (ψ k₁ b₁).symm h.1.2.1.1‖)
        (h' : swarmV5FinalM3HitsOnU m2 l₁ b₁')
        (yin : ‖y₁.1 - (ψ l₁ b₁').symm h'.1.2.1.1‖ < 1 / 2 * (caps l₁ b₁').ρ_exc h')
        (hEc : (caps k₁ b₁).D_cap.core x₁ = (caps l₁ b₁').D_cap.core y₁),
        manifoldTransverseSign4D P.orient
          (discCoreMap4D (caps k₁ b₁).D_cap) (discCoreMap4D (caps l₁ b₁').D_cap) x₁.1 y₁.1 ≠ 0 := by
      intro k₁ l₁ b₁ b₁' x₁ y₁ xout h' yin hEc
      let m := h'.1.1
      let hW' := swarmV5FinalM3HitUToW' h'
      let x_u : ClosedD2 := ⟨ψ k₁ b₁ x₁.1, sd.toCapDodge.maps_closedD2 k₁ b₁ x₁⟩
      let u' : SphereS2 := swarmW12SphereFlipHomeo (plan.u_g m hW') ((caps l₁ b₁').flip_b h')
        (swarmW10StereoAtInv (plan.u_g m hW') ((caps l₁ b₁').c_cap h' • (y₁.1 - (ψ l₁ b₁').symm h'.1.2.1.1)))
      have hEc' : swarmV5FinalUCore fb k₁ b₁ x_u = (m2.sym m).sphere.parallelPushoff (plan.vOff m hW') u' := by
        rw [(caps k₁ b₁).core_outer x₁ xout, (caps l₁ b₁').core_inner h' y₁ yin.le] at hEc; exact hEc
      obtain ⟨e, he_d, he_s⟩ := sd.stab_US m k₁ b₁ (plan.vOff m hW')
        (lt_of_lt_of_le (plan.vOff_lt m hW') (min_le_left _ _))
      let p := e.symm ⟨(x_u, u'), hEc'⟩
      have hep : (e p).1 = (x_u, u') := congrArg Subtype.val (e.apply_symm_apply _)
      have hdx : dist x_u p.1.1 < sd.δ_US m k₁ b₁ := by have := (he_d p).1; rwa [hep] at this
      obtain ⟨hx_half, hx_str⟩ := swarmV5FinalM3_outer_US_strict sd caps p.2 hdx
      have hEvx := (caps k₁ b₁).coreMap_outer_ev x₁ (by linarith) hx_str
      have hEvy := (caps l₁ b₁').coreMap_inner_ev h' y₁ yin
      have hEm : discCoreMap4D (caps k₁ b₁).D_cap x₁.1 = discCoreMap4D (caps l₁ b₁').D_cap y₁.1 := by
        rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEc
      rw [swarmV5FinalM3_inner_cap_sign_right P.orient (plan.u_g m hW') ((caps l₁ b₁').flip_b h')
        (m2.sym m).sphere (plan.vOff m hW').1 ((caps l₁ b₁').c_pos h')
        ((ψ l₁ b₁').symm h'.1.2.1.1) _ _ x₁.1 y₁.1 hEm hEvy]
      refine mul_ne_zero (swarmV5FinalM3InnerSign_ne_zero _ _ _) ?_
      rw [swarmV5FinalM3_sign_congr_nhds P.orient hEvx Filter.EventuallyEq.rfl]
      have hEq_us : discCoreMap4D (swarmV5FinalUDisc fb k₁ b₁) (ψ k₁ b₁ x₁.1) =
          (m2.sym m).sphere.extMap (sphereLocalParam4D u' (sphereLocalCoord4D u'), (plan.vOff m hW').1) := by
        rw [sphereLocalParam4D_sphereLocalCoord4D u', (m2.sym m).sphere.extMap_eq u' (plan.vOff m hW')]
        change discCoreMap4D (swarmV5FinalUDisc fb k₁ b₁) x_u.1 = _
        rw [discCoreMap4D_eq_core, swarmV5FinalUDisc_core]; exact hEc'
      refine swarmV5FinalM3_transverse_precomp_left P.orient
        ((swarmV5FinalUDisc fb k₁ b₁).contMDiff_extMap.comp
          (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff)
        (ψ k₁ b₁) (ψ_cd k₁ b₁).1 (ψ_cd k₁ b₁).2 x₁.1 (sphereLocalCoord4D u') hEq_us
        ((manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq_us).mp ?_)
      have hs := he_s p
      rw [hep] at hs
      change manifoldTransverseSign4D P.orient (discCoreMap4D (swarmV5FinalUDisc fb k₁ b₁))
        (fun u => (m2.sym m).sphere.extMap (sphereLocalParam4D u' u, (plan.vOff m hW').1))
        x_u.1 (sphereLocalCoord4D u') ≠ 0
      rw [hs]
      exact swarmV5FinalM3_U_sym_local_sign_ne m2 m k₁ b₁ p.1.1 p.1.2 p.2
    by_cases xout : ∀ h, (caps k b).ρ_exc h ≤ ‖x.1 - (ψ k b).symm h.1.2.1.1‖
    · by_cases yout : ∀ h', (caps l b').ρ_exc h' ≤ ‖y.1 - (ψ l b').symm h'.1.2.1.1‖
      · -- Outer vs outer (`UU`)
        have hEqU : swarmV5FinalUCore fb k b ⟨ψ k b x.1, sd.toCapDodge.maps_closedD2 k b x⟩ =
            swarmV5FinalUCore fb l b' ⟨ψ l b' y.1, sd.toCapDodge.maps_closedD2 l b' y⟩ := by
          rw [(caps k b).core_outer x xout, (caps l b').core_outer y yout] at hEq_c; exact hEq_c
        obtain ⟨hx_h, hx_s⟩ := swarmV5FinalM3_outer_UU_strict sd caps hne hEqU
        obtain ⟨hy_h, hy_s⟩ := swarmV5FinalM3_outer_UU_strict sd caps hne.symm hEqU.symm
        rw [swarmV5FinalM3_sign_congr_nhds P.orient
          ((caps k b).coreMap_outer_ev x (by linarith) hx_s)
          ((caps l b').coreMap_outer_ev y (by linarith) hy_s)]
        have hsm1 : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (swarmV5FinalUDisc fb k b)) :=
          (swarmV5FinalUDisc fb k b).contMDiff_extMap.comp
            (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
        have hsm2 : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (swarmV5FinalUDisc fb l b')) :=
          (swarmV5FinalUDisc fb l b').contMDiff_extMap.comp
            (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
        have hEq_d : discCoreMap4D (swarmV5FinalUDisc fb k b) (ψ k b x.1) =
            discCoreMap4D (swarmV5FinalUDisc fb l b') (ψ l b' y.1) := by
          change discCoreMap4D (swarmV5FinalUDisc fb k b) (⟨ψ k b x.1, sd.toCapDodge.maps_closedD2 k b x⟩ : ClosedD2).1 =
            discCoreMap4D (swarmV5FinalUDisc fb l b') (⟨ψ l b' y.1, sd.toCapDodge.maps_closedD2 l b' y⟩ : ClosedD2).1
          rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core, swarmV5FinalUDisc_core, swarmV5FinalUDisc_core]
          exact hEqU
        let gComp : Euc 2 → M := fun z => discCoreMap4D (swarmV5FinalUDisc fb l b') (ψ l b' z)
        have hEq_d' : discCoreMap4D (swarmV5FinalUDisc fb k b) (ψ k b x.1) = gComp y.1 := hEq_d
        refine swarmV5FinalM3_transverse_precomp_left P.orient hsm1 (ψ k b)
          (ψ_cd k b).1 (ψ_cd k b).2 x.1 y.1 hEq_d'
          ((manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq_d').mp ?_)
        rw [manifoldTransverseSign4D_swap P.orient hEq_d'.symm]
        have hne' : (l, b', (⟨ψ l b' y.1, sd.toCapDodge.maps_closedD2 l b' y⟩ : ClosedD2)) ≠
            (k, b, ⟨ψ k b x.1, sd.toCapDodge.maps_closedD2 k b x⟩) := fun he => by
          have hk := congrArg Prod.fst he; have hb := congrArg (fun p => p.2.1) he
          subst hk; subst hb
          exact hne (by have : y = x := Subtype.ext ((ψ l b').injective (congrArg (fun p => p.2.2.1) he)); subst this; rfl)
        refine swarmV5FinalM3_transverse_precomp_left P.orient hsm2 (ψ l b')
          (ψ_cd l b').1 (ψ_cd l b').2 y.1 (ψ k b x.1) hEq_d.symm (by
            rw [swarmV5FinalUDisc_discCoreMap, swarmV5FinalUDisc_discCoreMap]
            exact fb.U.cap_transverse l k b' b
              ⟨ψ l b' y.1, sd.toCapDodge.maps_closedD2 l b' y⟩
              ⟨ψ k b x.1, sd.toCapDodge.maps_closedD2 k b x⟩ hne')
      · push Not at yout; obtain ⟨h', yh'⟩ := yout
        by_cases yt : 1 / 2 * (caps l b').ρ_exc h' ≤ ‖y.1 - (ψ l b').symm h'.1.2.1.1‖
        · exact (swarmV5FinalM3_no_tube_inter caps hne.symm h' yt yh' hEq_c.symm).elim
        · exact hUS_sgn xout h' (not_le.mp yt) hEq_c
    · push Not at xout; obtain ⟨h, xh⟩ := xout
      by_cases xt : 1 / 2 * (caps k b).ρ_exc h ≤ ‖x.1 - (ψ k b).symm h.1.2.1.1‖
      · exact (swarmV5FinalM3_no_tube_inter caps hne h xt xh hEq_c).elim
      · push Not at xt
        by_cases yout : ∀ h', (caps l b').ρ_exc h' ≤ ‖y.1 - (ψ l b').symm h'.1.2.1.1‖
        · rw [manifoldTransverseSign4D_swap P.orient hEq_m.symm]
          exact hUS_sgn yout h xt hEq_c.symm
        · push Not at yout; obtain ⟨h', yh'⟩ := yout
          by_cases yt : 1 / 2 * (caps l b').ρ_exc h' ≤ ‖y.1 - (ψ l b').symm h'.1.2.1.1‖
          · exact (swarmV5FinalM3_no_tube_inter caps hne.symm h' yt yh' hEq_c.symm).elim
          · -- Inner vs inner (`SS`)
            push Not at yt
            let m₁ := h.1.1; let m₂ := h'.1.1
            let hW₁ := swarmV5FinalM3HitUToW' h; let hW₂ := swarmV5FinalM3HitUToW' h'
            let u₁ := swarmW12SphereFlipHomeo (plan.u_g m₁ hW₁) ((caps k b).flip_b h)
              (swarmW10StereoAtInv (plan.u_g m₁ hW₁) ((caps k b).c_cap h • (x.1 - (ψ k b).symm h.1.2.1.1)))
            let u₂ := swarmW12SphereFlipHomeo (plan.u_g m₂ hW₂) ((caps l b').flip_b h')
              (swarmW10StereoAtInv (plan.u_g m₂ hW₂) ((caps l b').c_cap h' • (y.1 - (ψ l b').symm h'.1.2.1.1)))
            have hEs : (m2.sym m₁).sphere.parallelPushoff (plan.vOff m₁ hW₁) u₁ =
                (m2.sym m₂).sphere.parallelPushoff (plan.vOff m₂ hW₂) u₂ := by
              rw [(caps k b).core_inner h x xt.le, (caps l b').core_inner h' y yt.le] at hEq_c; exact hEq_c
            rw [swarmV5FinalM3_inner_cap_sign_both P.orient
              (plan.u_g m₁ hW₁) (plan.u_g m₂ hW₂) ((caps k b).flip_b h) ((caps l b').flip_b h')
              (m2.sym m₁).sphere (m2.sym m₂).sphere (plan.vOff m₁ hW₁).1 (plan.vOff m₂ hW₂).1
              ((caps k b).c_pos h) ((caps l b').c_pos h')
              ((ψ k b).symm h.1.2.1.1) ((ψ l b').symm h'.1.2.1.1) _ _ x.1 y.1 hEq_m
              ((caps k b).coreMap_inner_ev h x xt) ((caps l b').coreMap_inner_ev h' y yt)]
            refine mul_ne_zero (mul_ne_zero (swarmV5FinalM3InnerSign_ne_zero _ _ _)
              (swarmV5FinalM3InnerSign_ne_zero _ _ _)) ?_
            have hv1 := lt_of_lt_of_le (plan.vOff_lt m₁ hW₁) (min_le_left _ _)
            have hv2 := lt_of_lt_of_le (plan.vOff_lt m₂ hW₂) (min_le_left _ _)
            by_cases hmm : m₁ = m₂
            · have haux : ∀ (m : fb.B.S3.S.κ) (hm : m = m₂) (hw₁ : swarmV5FinalM3HitsOnW' m2 m)
                  (w₁ : SphereS2),
                  (m2.sym m).sphere.parallelPushoff (plan.vOff m hw₁) w₁ =
                    (m2.sym m₂).sphere.parallelPushoff (plan.vOff m₂ hW₂) u₂ →
                  ‖(plan.vOff m hw₁).1‖ < sd.ε_tol m →
                  (∀ (hhe : (⟨m, hw₁⟩ : Σ n, swarmV5FinalM3HitsOnW' m2 n) = ⟨m₂, hW₂⟩), w₁ ≠ u₂) →
                  manifoldTransverseSign4D P.orient
                    (fun u => (m2.sym m).sphere.extMap (sphereLocalParam4D w₁ u, (plan.vOff m hw₁).1))
                    (fun u => (m2.sym m₂).sphere.extMap (sphereLocalParam4D u₂ u, (plan.vOff m₂ hW₂).1))
                    (sphereLocalCoord4D w₁) (sphereLocalCoord4D u₂) ≠ 0 := by
                rintro _ rfl hw₁ w₁ hE hv1' hne_w
                by_cases hhh : hw₁ = hW₂
                · subst hhh
                  obtain ⟨e, _, he_s⟩ := sd.stab_SS_same_eq m₂ (plan.vOff m₂ hW₂) hv2
                  let p := e.symm ⟨(w₁, u₂), hne_w rfl, hE⟩
                  have hep : (e p).1 = (w₁, u₂) := congrArg Subtype.val (e.apply_symm_apply _)
                  have hs := he_s p; rw [hep] at hs
                  change manifoldTransverseSign4D P.orient
                    (fun u => (m2.sym m₂).sphere.extMap (sphereLocalParam4D w₁ u, (plan.vOff m₂ hW₂).1))
                    (fun u => (m2.sym m₂).sphere.extMap (sphereLocalParam4D u₂ u, (plan.vOff m₂ hW₂).1))
                    (sphereLocalCoord4D w₁) (sphereLocalCoord4D u₂) ≠ 0
                  rw [hs]
                  exact swarmV5FinalM3_sym_sym_local_sign_ne m2 m₂ m₂ p.1.1 p.1.2
                    (fun hp => p.2.1 (Prod.mk.inj hp).2) p.2.2
                · have hv_ne : plan.vOff m₂ hw₁ ≠ plan.vOff m₂ hW₂ := fun hv => hhh (plan.vOff_inj m₂ hv)
                  obtain ⟨e, _, he_s⟩ := sd.stab_SS_same_ne m₂ _ _ hv1' hv2 hv_ne
                  let p := e.symm ⟨(w₁, u₂), hE⟩
                  have hep : (e p).1 = (w₁, u₂) := congrArg Subtype.val (e.apply_symm_apply _)
                  have hs := he_s p; rw [hep] at hs
                  change manifoldTransverseSign4D P.orient
                    (fun u => (m2.sym m₂).sphere.extMap (sphereLocalParam4D w₁ u, (plan.vOff m₂ hw₁).1))
                    (fun u => (m2.sym m₂).sphere.extMap (sphereLocalParam4D u₂ u, (plan.vOff m₂ hW₂).1))
                    (sphereLocalCoord4D w₁) (sphereLocalCoord4D u₂) ≠ 0
                  rw [hs]
                  exact swarmV5FinalM3_sym_sym_local_sign_ne m2 m₂ m₂ p.1.1 p.1.2
                    (fun hp => p.2.1 (Prod.mk.inj hp).2) p.2.2
              refine haux m₁ hmm hW₁ u₁ hEs hv1 fun hsame hu => ?_
              have hkb : (k, b) = (l, b') :=
                congrArg (fun p : Σ n, swarmV5FinalM3HitsOnW' m2 n => p.2.1.1) hsame
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkb
              have hheq : h = h' := Subtype.ext (Prod.ext hmm
                (congrArg (fun p : Σ n, swarmV5FinalM3HitsOnW' m2 n => p.2.1.2) hsame))
              subst hheq
              have hli := congrArg (swarmV5FinalM3InnerCapInv (plan.u_g h.1.1 (swarmV5FinalM3HitUToW' h))
                ((caps k b).flip_b h) ((caps k b).c_cap h)) hu
              rw [swarmV5FinalM3_innerCap_left_inv _ _ ((caps k b).c_pos h),
                  swarmV5FinalM3_innerCap_left_inv _ _ ((caps k b).c_pos h)] at hli
              exact hne (by have : x = y := Subtype.ext (sub_left_injective hli); subst this; rfl)
            · obtain ⟨e, _, he_s⟩ := sd.stab_SS_ne m₁ m₂ hmm _ _ hv1 hv2
              let p := e.symm ⟨(u₁, u₂), hEs⟩
              have hep : (e p).1 = (u₁, u₂) := congrArg Subtype.val (e.apply_symm_apply _)
              have hs := he_s p; rw [hep] at hs
              change manifoldTransverseSign4D P.orient
                (fun u => (m2.sym m₁).sphere.extMap (sphereLocalParam4D u₁ u, (plan.vOff m₁ hW₁).1))
                (fun u => (m2.sym m₂).sphere.extMap (sphereLocalParam4D u₂ u, (plan.vOff m₂ hW₂).1))
                (sphereLocalCoord4D u₁) (sphereLocalCoord4D u₂) ≠ 0
              rw [hs]
              exact swarmV5FinalM3_sym_sym_local_sign_ne m2 m₁ m₂ p.1.1 p.1.2
                (fun hp => hmm (Prod.mk.inj hp).1) p.2
  · intro h; exact (hEq_m h).elim

/-- Assemble `SwarmV5FinalM3Thinned28` (all 28/30 non-Clause-6 fields of `SwarmV5TubedCapsPackage m2.S3'`)
from ANY `(sd, plan, caps)`. -/
def swarmV5FinalM3_toThinned28
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2 fb pre} {ψ ψ_cd ψ_fix}
    (sd : SwarmV5FinalM3StabData fb pre m2 ψ ψ_cd ψ_fix)
    {plan : SwarmV5FinalM3GlobalArcPlan fb pre m2 sd.ε_tol sd.δ_pole}
    (caps : ∀ k b, SwarmV5FinalM3SingleCapData fb pre m2 plan sd.toCapDodge k b) :
    SwarmV5FinalM3Thinned28 fb pre m2 where
  D_capA := fun k => swarmV5FinalM3WeakenCapA k (caps k false).D_cap
  D_capB := fun k => swarmV5FinalM3WeakenCapB k (caps k true).D_cap
  D_capA_bij := fun k => (caps k false).bij
  D_capB_bij := fun k => (caps k true).bij
  pipeSet := fun k b => ⋃ h : swarmV5FinalM3HitsOnU m2 k b, (caps k b).imgBall h
  hitIdx := fun k b => {l | ∃ h : swarmV5FinalM3HitsOnU m2 k b, h.1.1 = l}
  hitIdx_meets := fun k b l ⟨h, hl⟩ => by
    subst hl
    refine ⟨swarmV5FinalUCore fb k b h.1.2.1, ?_, (m2.W' h.1.1).range_core_subset ⟨h.1.2.2, h.2.symm⟩⟩
    cases b
    · exact (fb.U.meridianA_tubed k).range_core_subset ⟨h.1.2.1, rfl⟩
    · exact (fb.U.meridianB_tubed k).range_core_subset ⟨h.1.2.1, rfl⟩
  D_cap_outer_eq := fun k b p hp => by
    cases b
    · exact (caps k false).outer_eq p hp
    · exact (caps k true).outer_eq p hp
  D_cap_inner_sub := fun k b p hp => by
    have hin := (caps k b).inner_sub p hp
    have hfin : (if b then (swarmV5FinalM3WeakenCapB k (caps k true).D_cap).framing
        else (swarmV5FinalM3WeakenCapA k (caps k false).D_cap).framing) p = (caps k b).D_cap.framing p := by
      cases b <;> rfl
    rw [hfin]
    rcases hin with (⟨q, hq, hqEq⟩ | hP) | hS
    · left; left; refine ⟨q, hq, ?_⟩; cases b <;> exact hqEq
    · exact Or.inl (Or.inr hP)
    · rcases mem_iUnion.mp hS with ⟨h, hm⟩
      exact Or.inr (mem_iUnion₂.mpr ⟨h.1.1, ⟨h, rfl⟩, hm⟩)
  D_cap_inner_core_sub := fun k b x hx => by
    have hcin : (if b then (swarmV5FinalM3WeakenCapB k (caps k true).D_cap).core
        else (swarmV5FinalM3WeakenCapA k (caps k false).D_cap).core) x = (caps k b).D_cap.core x := by
      cases b <;> rfl
    rw [hcin]
    by_cases xout : ∀ h, (caps k b).ρ_exc h ≤ ‖x.1 - (ψ k b).symm h.1.2.1.1‖
    · left; left
      refine ⟨⟨ψ k b x.1, sd.toCapDodge.maps_closedD2 k b x⟩, ?_, ((caps k b).core_outer x xout).symm⟩
      exact (sd.toCapDodge.norm_lt_half_iff k b x.1).mpr hx
    · push Not at xout; obtain ⟨h, xh⟩ := xout
      by_cases xt : 1 / 2 * (caps k b).ρ_exc h ≤ ‖x.1 - (ψ k b).symm h.1.2.1.1‖
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨h, (caps k b).core_tube_mem h x xt xh⟩))
      · rw [(caps k b).core_inner h x (not_le.mp xt).le]
        exact Or.inr (mem_iUnion₂.mpr ⟨h.1.1, ⟨h, rfl⟩, ⟨_, rfl⟩⟩)
  pipeSet_sub_W' := fun k b => Set.iUnion_subset fun h =>
    ((caps k b).imgBall_sub_W' h).trans fun q hq => mem_iUnion₂.mpr ⟨h.1.1, ⟨h, rfl⟩, hq⟩
  pipeSet_avoid_bodyPunc := fun k b l =>
    Set.disjoint_iUnion_left.mpr fun h => (caps k b).imgBall_avoid_bodyPunc h l
  pipeSet_avoid_collar := fun k b l =>
    Set.disjoint_iUnion_left.mpr fun h => (caps k b).imgBall_avoid_collar h l
  pipeSet_avoid_outer_meridian := fun k b l b' =>
    Set.disjoint_iUnion_left.mpr fun h => (caps k b).imgBall_avoid_outer_meridian h l b'
  cap_whitney_clear := fun k b => by
    cases b; exact (caps k false).whitney_clear; exact (caps k true).whitney_clear
  cap_transverse := fun k l b b' x y hne => by
    have hf : (if b then discCoreMap4D (swarmV5FinalM3WeakenCapB k (caps k true).D_cap)
        else discCoreMap4D (swarmV5FinalM3WeakenCapA k (caps k false).D_cap)) =
        discCoreMap4D (caps k b).D_cap := by cases b <;> rfl
    have hg : (if b' then discCoreMap4D (swarmV5FinalM3WeakenCapB l (caps l true).D_cap)
        else discCoreMap4D (swarmV5FinalM3WeakenCapA l (caps l false).D_cap)) =
        discCoreMap4D (caps l b').D_cap := by cases b' <;> rfl
    rw [hf, hg]
    exact swarmV5FinalM3_cap_transverse sd caps k l b b' x y hne

/-- **UNCONDITIONAL 28/30 FLAGSHIP THEOREM**:
On `#66`'s exact frozen specification `(fb, pre, m2)` (no repair, no extra hypotheses!),
constructs `SwarmV5FinalM3Thinned28 fb pre m2`, discharging ALL 28 non-Clause-6 fields
of `SwarmV5TubedCapsPackage m2.S3'` (including M3.1 finite hit setup, M3.2 global Voronoi arc
routing + sub-disc-confined ambient piping + central normal-fiber thinning clearing all `W' l`,
and M3.3 full mutual & self `cap_transverse`). -/
theorem swarmV5FinalM3_exists_28_of_30_uncond
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2 fb pre) :
    Nonempty (SwarmV5FinalM3Thinned28 fb pre m2) := by
  obtain ⟨sd, _, _, _, _, _⟩ := swarmV5FinalM3_exists_stabData fb pre m2
    (fun _ _ => Homeomorph.refl (Euc 2)) (fun _ _ => ⟨contDiff_id, contDiff_id⟩)
    (fun _ _ _ _ => ⟨rfl, rfl⟩)
    (fun _ => 1) (fun _ => 1) (fun _ => zero_lt_one) (fun _ => zero_lt_one)
    (fun _ _ _ => 1) (fun _ _ _ => zero_lt_one)
    (fun _ _ => 1) (fun _ _ => zero_lt_one)
    (fun _ _ _ => 1) (fun _ _ _ => zero_lt_one)
  obtain ⟨plan⟩ := swarmV5FinalM3_exists_global_arc_plan fb pre m2
    sd.ε_tol sd.δ_pole sd.ε_tol_pos sd.δ_pole_pos
  exact ⟨swarmV5FinalM3_toThinned28 sd (swarmV5FinalM3_piped_caps_family fb pre m2 plan sd.toCapDodge)⟩

end TransversalityAndThinned28

end Poincare4DModern.Core
