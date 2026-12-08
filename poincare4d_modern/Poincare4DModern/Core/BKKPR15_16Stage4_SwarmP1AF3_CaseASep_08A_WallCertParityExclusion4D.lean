import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08A2_CrossingHomotopy4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_03B_GlobalFreshSepObstruction4D

/-!
# CaseASep Module 08A: Unconditional Even-Parity Exclusion of `Sub25BInjGlobalWallCrossingCert`
(`BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08A_WallCertParityExclusion4D`)

Directly answers `CLAUDE_LEAD_MSG_32.md` §2 on whether uncovered `Sub25BInjGlobalWallCrossingCert`
(used in `CaseASep_07`) can hold on actual legal Stage-4 inputs:

1. `caseASep_globalWallCrossing_forces_odd_transverse_hits`: on ANY smooth 4-manifold `M`, ANY
   `H : Sub25BInjGlobalWallCrossingCert b₁ b₂ Z_open` (with ONLY continuous `H.coords`!) forces
   every pair of smooth caps `C₁, C₂` avoiding `Z_open` on `OpenD2` whose cores intersect
   transversely in a finite set `S` to have **STRICTLY ODD** cardinality `Odd S.ncard`.
2. `caseASep_no_globalWallCrossing_of_even_transverse_caps`: ANY even-cardinality transverse cap
   pair in `M \ Z_open` proves `IsEmpty (Sub25BInjGlobalWallCrossingCert b₁ b₂ Z_open)`.
3. `caseASep_no_globalWallCrossing_of_paired_transverse_caps`: ANY fixed-point-free pairing of
   finite transverse intersections (e.g. `λ_M(C₁, C₂) = 0`) excludes `Sub25BInjGlobalWallCrossingCert`.
4. `caseASep_no_globalWallCrossing_stage4_of_even_parB`: Stage-4 specialization excluding
   `Sub25BInjGlobalWallCrossingCert` on Stage-1 parallel B-boundaries `(S1.T kx).basisB jx`,
   `(S1.T ky).basisB jy`, `s2bZopen Qv S1` whenever any `s2bZopen`-clear transverse cap pair has
   even intersection count (in particular `λ_M = 0` or disjoint!).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical BigOperators

section GlobalWallCrossingParityExclusion

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma caseASep08A_sum_pm_one_parity {ι : Type} [Fintype ι] (d : ι → ℤ)
    (hd : ∀ i, d i = 1 ∨ d i = -1) :
    (∑ i : ι, d i) % 2 = (Fintype.card ι : ℤ) % 2 := by
  classical
  have h (s : Finset ι) : (∑ i ∈ s, d i) % 2 = (s.card : ℤ) % 2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one,
        Int.add_emod, ih]
      rcases hd a with h1 | h1 <;> rw [h1] <;> omega
  exact h Finset.univ

private lemma caseASep08A_connected_lt_one (φ : C(ClosedD2, ℝ))
    (hBdy : ∀ u : ClosedD2, ‖(u : Euc 2)‖ = 1 → φ u = 0)
    (hInt : ∀ u : ClosedD2, ‖(u : Euc 2)‖ < 1 → φ u ≠ 1) :
    ∀ u : ClosedD2, φ u < 1 := by
  let S_open : Set ClosedD2 := {u : ClosedD2 | ‖(u : Euc 2)‖ < 1}
  have hS_preconn : IsPreconnected S_open := by
    have hB : IsPreconnected (Metric.ball (0 : Euc 2) 1) := (convex_ball (0 : Euc 2) 1).isPreconnected
    have hEq : S_open = (fun x : Euc 2 =>
        if hx : ‖x‖ ≤ 1 then ⟨x, mem_closedBall_zero_iff.mpr hx⟩
        else ⟨0, mem_closedBall_self zero_le_one⟩) '' Metric.ball (0 : Euc 2) 1 := by
      ext u; constructor
      · intro hu; refine ⟨u.1, mem_ball_zero_iff.mpr hu, ?_⟩
        dsimp only; rw [dite_eq_left (mem_closedBall_zero_iff.mp u.2)]
      · rintro ⟨x, hx, rfl⟩
        have hlt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
        change ‖(if hx : ‖x‖ ≤ 1 then (⟨x, mem_closedBall_zero_iff.mpr hx⟩ : ClosedD2)
          else ⟨0, mem_closedBall_self zero_le_one⟩).1‖ < 1
        rw [dite_eq_left hlt.le]; exact hlt
    rw [hEq]
    refine hB.image _ (continuousOn_iff_continuous_domRestrict.mpr
      (Continuous.subtype_mk (Continuous.congr continuous_subtype_val fun x => by
        change x.1 = (if hx : ‖x.1‖ ≤ 1 then (⟨x.1, mem_closedBall_zero_iff.mpr hx⟩ : ClosedD2)
          else ⟨0, mem_closedBall_self zero_le_one⟩).1
        rw [dite_eq_left (mem_ball_zero_iff.mp x.2).le]) _))
  have hb_norm : ‖(basePointS1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp basePointS1.2
  let ub : ClosedD2 := boundaryS1ToD2 basePointS1
  obtain ⟨r, hr_pos, hr_lt⟩ := Metric.continuousAt_iff.mp φ.continuous.continuousAt (1 / 2) (by norm_num)
  let t : ℝ := max (1 / 2) (1 - r / 2)
  have ht0 : 0 ≤ t := le_trans (by norm_num) (le_max_left _ _)
  have ht_lt1 : t < 1 := max_lt (by norm_num) (by linarith)
  let u_near : ClosedD2 := ⟨t • (basePointS1 : Euc 2), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht0, hb_norm, mul_one]; exact ht_lt1.le⟩
  have hun_open : u_near ∈ S_open := by
    change ‖t • (basePointS1 : Euc 2)‖ < 1
    rw [norm_smul, Real.norm_of_nonneg ht0, hb_norm, mul_one]; exact ht_lt1
  have hun_lt1 : φ u_near < 1 := by
    have hdist : dist u_near ub < r := by
      change ‖t • (basePointS1 : Euc 2) - (basePointS1 : Euc 2)‖ < r
      rw [show t • (basePointS1 : Euc 2) - (basePointS1 : Euc 2) = (t - 1) • (basePointS1 : Euc 2) by
          rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith), hb_norm, mul_one]
      linarith [le_max_right (1 / 2 : ℝ) (1 - r / 2)]
    have hdh := hr_lt hdist
    rw [hBdy ub hb_norm, Real.dist_eq, sub_zero] at hdh
    linarith [(abs_lt.mp hdh).2]
  intro u
  by_cases hu : ‖(u : Euc 2)‖ = 1
  · rw [hBdy u hu]; exact zero_lt_one
  · have hu_open : u ∈ S_open := lt_of_le_of_ne (mem_closedBall_zero_iff.mp u.2) hu
    by_contra hge; push Not at hge
    have hgt : 1 < φ u := lt_of_le_of_ne hge (Ne.symm (hInt u hu_open))
    have himg : IsPreconnected (φ '' S_open) := hS_preconn.image φ φ.continuous.continuousOn
    rcases himg.Icc_subset ⟨u_near, hun_open, rfl⟩ ⟨u, hu_open, rfl⟩ ⟨hun_lt1.le, hgt.le⟩ with
      ⟨w, hw_open, hw1⟩
    exact hInt w hw_open hw1

/-- **ODD INTERSECTION COUNT THEOREM (`caseASep_globalWallCrossing_forces_odd_transverse_hits`)**:
For ANY smooth 4-manifold `M`, ANY `H : Sub25BInjGlobalWallCrossingCert b₁ b₂ Z_open` (with ONLY
continuous `H.coords`!), and ANY two smooth caps `C₁ : SmoothCap4D b₁`, `C₂ : SmoothCap4D b₂`
whose open cores avoid `Z_open` and intersect transversely in a finite set `S`, the cardinality of
`S` is **STRICTLY ODD** (`Odd S.ncard`). -/
theorem caseASep_globalWallCrossing_forces_odd_transverse_hits
    {K_obs : Set M} {b₁ b₂ : FramedDiskBoundary M K_obs} {Z_open : Set M}
    (H : Sub25BInjGlobalWallCrossingCert b₁ b₂ Z_open)
    (C₁ : SmoothCap4D b₁) (C₂ : SmoothCap4D b₂)
    (hOpen₁ : ∀ u : ClosedD2, (u : Euc 2) ∈ OpenD2 → C₁.disc.core u ∉ Z_open)
    (hOpen₂ : ∀ v : ClosedD2, (v : Euc 2) ∈ OpenD2 → C₂.disc.core v ∉ Z_open)
    (hFin : {p : ClosedD2 × ClosedD2 | C₁.disc.core p.1 = C₂.disc.core p.2}.Finite)
    (hTransv : ∀ u v : ClosedD2, C₁.disc.core u = C₂.disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D C₁.disc) (discCoreMap4D C₂.disc) u.1 v.1) :
    Odd ({p : ClosedD2 × ClosedD2 | C₁.disc.core p.1 = C₂.disc.core p.2}.ncard) := by
  classical
  let f : C(ClosedD2, Euc2 × Euc2) := H.coords.comp C₁.disc.core
  let g : C(ClosedD2, Euc2 × Euc2) := H.coords.comp C₂.disc.core
  have hf_bdy : ∀ u : ClosedD2, ‖(u : Euc 2)‖ = 1 → f u = (u.1, 0) := fun u hu => by
    let z : BoundaryS1 := ⟨u.1, mem_sphere_zero_iff_norm.mpr hu⟩
    have hz : boundaryS1ToD2 z = u := Subtype.ext rfl
    change H.coords (C₁.disc.core u) = (u.1, 0)
    rw [← hz, C₁.disc.toFramedImmersedDisc.core_agrees_boundary z]
    exact H.hBdy1 z
  have hg_bdy : ∀ v : ClosedD2, ‖(v : Euc 2)‖ = 1 → g v = (0, v.1) := fun v hv => by
    let z : BoundaryS1 := ⟨v.1, mem_sphere_zero_iff_norm.mpr hv⟩
    have hz : boundaryS1ToD2 z = v := Subtype.ext rfl
    change H.coords (C₂.disc.core v) = (0, v.1)
    rw [← hz, C₂.disc.toFramedImmersedDisc.core_agrees_boundary z]
    exact H.hBdy2 z
  have hf_small : ∀ u : ClosedD2, ‖(f u).2‖ < 1 :=
    caseASep08A_connected_lt_one ⟨fun u => ‖(f u).2‖, (continuous_snd.comp f.continuous).norm⟩
      (fun u hu => by change ‖(f u).2‖ = 0; rw [hf_bdy u hu]; simp)
      (fun u hu => (H.hWall (C₁.disc.core u) (hOpen₁ u (mem_ball_zero_iff.mpr hu))).2)
  have hg_small : ∀ v : ClosedD2, ‖(g v).1‖ < 1 :=
    caseASep08A_connected_lt_one ⟨fun v => ‖(g v).1‖, (continuous_fst.comp g.continuous).norm⟩
      (fun v hv => by change ‖(g v).1‖ = 0; rw [hg_bdy v hv]; simp)
      (fun v hv => (H.hWall (C₂.disc.core v) (hOpen₂ v (mem_ball_zero_iff.mpr hv))).1)
  let S : Set (ClosedD2 × ClosedD2) := {p | C₁.disc.core p.1 = C₂.disc.core p.2}
  let _ : Fintype S := hFin.fintype
  let xPt : S → stdSphere 4 := fun p => stereoInv 4 (euc2ProdToEuc4 (p.1.1.1, p.1.2.1))
  have hStereo_inj : Function.Injective (stereoInv 4) := fun a b hab => by
    have h1 : (⟨stereoInv 4 a, stereoInv_ne_southPole 4 a⟩ : {z : stdSphere 4 // z ≠ southPole 4}) =
        ⟨stereoInv 4 b, stereoInv_ne_southPole 4 b⟩ := Subtype.ext hab
    simpa [stereoFwd_stereoInv] using congrArg (stereoFwd 4) h1
  have hxPt_inj : Function.Injective xPt := fun p q hEq => by
    have h2 := congrArg euc4ToEuc2Prod (hStereo_inj hEq)
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at h2
    exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst h2)) (Subtype.ext (congrArg Prod.snd h2)))
  have hPre_eq : (caseASep08A_sphereExt f g) ⁻¹' {northPole 4} = Set.range xPt := by
    ext z; constructor
    · intro hz
      have hneS : z ≠ southPole 4 := by
        intro hEq; subst hEq
        have : southPole 4 = northPole 4 := by
          have hz' : caseASep08A_sphereExt f g (southPole 4) = northPole 4 := hz
          rwa [caseASep08A_sphereExt_southPole] at hz'
        exact (northPole_ne_southPole 4) this.symm
      let w := stereoFwd 4 ⟨z, hneS⟩
      have hwz : stereoInv 4 w = z := stereoInv_stereoFwd 4 ⟨z, hneS⟩
      have hz' : caseASep08A_sphereExt f g (stereoInv 4 w) = northPole 4 := by
        change caseASep08A_sphereExt f g z = northPole 4 at hz; rwa [hwz]
      rw [caseASep08A_sphereExt_eq_stereoInv, ← stereoInv_zero 4] at hz'
      have h0 : caseASep08A_extMap f g w = 0 := hStereo_inj hz'
      have hrad : caseASep08A_boxRad w < 1 := by
        by_contra hge; push Not at hge
        exact caseASep08A_extMap_ne_zero_of_boxRad_ge_one f g hf_bdy hg_bdy hf_small hg_small hge h0
      let u : ClosedD2 := ⟨euc4FstCLM w, mem_closedBall_zero_iff.mpr ((le_max_left _ _).trans hrad.le)⟩
      let v : ClosedD2 := ⟨euc4SndCLM w, mem_closedBall_zero_iff.mpr ((le_max_right _ _).trans hrad.le)⟩
      have hw_eq : w = euc2ProdToEuc4 (u.1, v.1) := (euc2ProdToEuc4_euc4ToEuc2Prod w).symm
      rw [hw_eq, caseASep08A_extMap_on_box] at h0
      have hf1 : (f u).1 = (g v).1 := sub_eq_zero.mp (by
        have h1 := congrArg euc4FstCLM h0; rw [map_zero] at h1; simpa [euc4FstCLM] using h1)
      have hf2 : (f u).2 = (g v).2 := sub_eq_zero.mp (by
        have h2 := congrArg euc4SndCLM h0; rw [map_zero] at h2; simpa [euc4SndCLM] using h2)
      have hC_eq : C₁.disc.core u = C₂.disc.core v :=
        H.hInj_open ⟨hf1 ▸ hg_small v, hf_small u⟩ ⟨hg_small v, hf2 ▸ hf_small u⟩ (Prod.ext hf1 hf2)
      refine ⟨⟨(u, v), hC_eq⟩, ?_⟩
      change stereoInv 4 (euc2ProdToEuc4 (u.1, v.1)) = z
      rw [← hw_eq, hwz]
    · rintro ⟨p, rfl⟩
      change caseASep08A_sphereExt f g (stereoInv 4 (euc2ProdToEuc4 (p.1.1.1, p.1.2.1))) = northPole 4
      rw [caseASep08A_sphereExt_eq_stereoInv, caseASep08A_extMap_on_box,
        show f p.1.1 = g p.1.2 from congrArg H.coords p.2, sub_self, sub_self,
        show euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = (0 : Euc4) by
          ext i; fin_cases i <;> simp [euc2ProdToEuc4], stereoInv_zero]
  have hSep : ∃ U : S → Set (stdSphere 4),
      (∀ p, IsOpen (U p)) ∧ (∀ p, xPt p ∈ U p) ∧ (∀ p q, p ≠ q → Disjoint (U p) (U q)) := by
    by_cases hEmpty : IsEmpty S
    · exact ⟨fun p => hEmpty.elim p, fun p => hEmpty.elim p, fun p => hEmpty.elim p, fun p => hEmpty.elim p⟩
    · have hmin (p : S) : ∃ r > (0 : ℝ), ∀ q : S, q ≠ p → r ≤ dist (xPt p) (xPt q) := by
        let T := Finset.univ.erase p
        by_cases hT : T.Nonempty
        · obtain ⟨q₀, hq₀, hmin⟩ := T.exists_min_image (fun q => dist (xPt p) (xPt q)) hT
          have hne : q₀ ≠ p := (Finset.mem_erase.mp hq₀).1
          exact ⟨dist (xPt p) (xPt q₀), dist_pos.mpr fun h => hne (hxPt_inj h.symm),
            fun q hqp => hmin q (Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ q⟩)⟩
        · exact ⟨1, one_pos, fun q hqp => False.elim (hT ⟨q, Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ q⟩⟩)⟩
      choose r hr_pos hr_le using hmin
      refine ⟨fun p => Metric.ball (xPt p) (r p / 3), fun _ => isOpen_ball,
        fun p => Metric.mem_ball_self (div_pos (hr_pos p) (by norm_num)), fun p q hpq => ?_⟩
      rw [Set.disjoint_left]
      intro z hzp hzq
      have h1 : dist (xPt p) (xPt q) < r p / 3 + r q / 3 :=
        (dist_triangle (xPt p) z (xPt q)).trans_lt (add_lt_add (by simpa [dist_comm] using hzp) hzq)
      have h2 : r p ≤ dist (xPt p) (xPt q) := hr_le p q hpq.symm
      have h3 : r q ≤ dist (xPt p) (xPt q) := by rw [dist_comm]; exact hr_le q p hpq
      linarith [hr_pos p, hr_pos q]
  obtain ⟨U, hU_open, hxU, hU_disj⟩ := hSep
  have hLoc_pm_one : ∀ p : S,
      localSphereDegree 4 (by decide) (caseASep08A_sphereExt f g) (U p) (hU_open p) (xPt p) (hxU p)
        (northPole 4) (fun y hyU hfy => by
          have hy_mem : y ∈ Set.range xPt := by rw [← hPre_eq]; exact hfy
          obtain ⟨q, rfl⟩ := hy_mem
          by_cases hqp : q = p
          · rw [hqp]
          · exact False.elim ((hU_disj q p hqp).le_bot ⟨hxU q, hyU⟩)) = 1 ∨
      localSphereDegree 4 (by decide) (caseASep08A_sphereExt f g) (U p) (hU_open p) (xPt p) (hxU p)
        (northPole 4) (fun y hyU hfy => by
          have hy_mem : y ∈ Set.range xPt := by rw [← hPre_eq]; exact hfy
          obtain ⟨q, rfl⟩ := hy_mem
          by_cases hqp : q = p
          · rw [hqp]
          · exact False.elim ((hU_disj q p hqp).le_bot ⟨hxU q, hyU⟩)) = -1 := by
    intro p
    let u₀ : ClosedD2 := p.1.1
    let v₀ : ClosedD2 := p.1.2
    let m₀ : M := C₁.disc.core u₀
    have hm₀_eq : C₂.disc.core v₀ = m₀ := p.2.symm
    have hu₀_open : ‖(u₀ : Euc 2)‖ < 1 := by
      by_contra hge; push Not at hge
      have hnorm : ‖(u₀ : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u₀.2) hge
      have hfu := hf_bdy u₀ hnorm
      have hfg : f u₀ = g v₀ := congrArg H.coords p.2
      have hlt : ‖(g v₀).1‖ < 1 := hg_small v₀
      rw [← hfg, hfu] at hlt; simp [hnorm] at hlt
    have hv₀_open : ‖(v₀ : Euc 2)‖ < 1 := by
      by_contra hge; push Not at hge
      have hnorm : ‖(v₀ : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp v₀.2) hge
      have hgv := hg_bdy v₀ hnorm
      have hfg : f u₀ = g v₀ := congrArg H.coords p.2
      have hlt : ‖(f u₀).2‖ < 1 := hf_small u₀
      rw [hfg, hgv] at hlt; simp [hnorm] at hlt
    let e := chartAt Euc4 m₀
    let c₁ : Euc 2 → Euc4 := e ∘ discCoreMap4D C₁.disc
    let c₂ : Euc 2 → Euc4 := e ∘ discCoreMap4D C₂.disc
    let J : Euc4 → Euc4 := fun w => c₁ (u₀.1 + euc4FstCLM w) + c₂ (v₀.1 + euc4SndCLM w) - e m₀
    have hcore₁_cd : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D C₁.disc) :=
      C₁.disc.contMDiff_extMap.comp
        (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))).contDiff.contMDiff
    have hcore₂_cd : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D C₂.disc) :=
      C₂.disc.contMDiff_extMap.comp
        (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))).contDiff.contMDiff
    have h1_cd : ContDiffAt ℝ ∞ c₁ u₀.1 := by
      have hmd := contMDiffAt_iff.mp (hcore₁_cd u₀.1)
      have hcore_u : discCoreMap4D C₁.disc u₀.1 = m₀ := discCoreMap4D_eq_core C₁.disc u₀
      simpa [c₁, e, hcore_u, Function.comp_def, extChartAt, OpenPartialHomeomorph.extend_coe,
        OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using
        hmd.2.contDiffAt (by simp [modelWithCornersSelf_coe])
    have h2_cd : ContDiffAt ℝ ∞ c₂ v₀.1 := by
      have hmd := contMDiffAt_iff.mp (hcore₂_cd v₀.1)
      have hcore_v : discCoreMap4D C₂.disc v₀.1 = m₀ := (discCoreMap4D_eq_core C₂.disc v₀).trans hm₀_eq
      simpa [c₂, e, hcore_v, Function.comp_def, extChartAt, OpenPartialHomeomorph.extend_coe,
        OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using
        hmd.2.contDiffAt (by simp [modelWithCornersSelf_coe])
    have hJ_cd : ContDiffAt ℝ ∞ J 0 := by
      have hA : ContDiffAt ℝ ∞ (fun w : Euc4 => c₁ (u₀.1 + euc4FstCLM w)) 0 :=
        ContDiffAt.comp (g := c₁) (f := fun w : Euc4 => u₀.1 + euc4FstCLM w) 0
          (by simpa using h1_cd) (contDiffAt_const.add euc4FstCLM.contDiff.contDiffAt)
      have hB : ContDiffAt ℝ ∞ (fun w : Euc4 => c₂ (v₀.1 + euc4SndCLM w)) 0 :=
        ContDiffAt.comp (g := c₂) (f := fun w : Euc4 => v₀.1 + euc4SndCLM w) 0
          (by simpa using h2_cd) (contDiffAt_const.add euc4SndCLM.contDiff.contDiffAt)
      exact (hA.add hB).sub contDiffAt_const
    let DJ : Euc4 →L[ℝ] Euc4 := (fderiv ℝ c₁ u₀.1).comp euc4FstCLM + (fderiv ℝ c₂ v₀.1).comp euc4SndCLM
    have hJ_fd : HasFDerivAt J DJ 0 := by
      have hA : HasFDerivAt (fun w : Euc4 => c₁ (u₀.1 + euc4FstCLM w))
          ((fderiv ℝ c₁ u₀.1).comp euc4FstCLM) 0 := by
        have hlin : HasFDerivAt (fun w : Euc4 => u₀.1 + euc4FstCLM w) euc4FstCLM 0 := by
          convert (hasFDerivAt_const u₀.1 (0 : Euc4)).add euc4FstCLM.hasFDerivAt using 1
          simp
        have hc1_fd : HasFDerivAt c₁ (fderiv ℝ c₁ u₀.1) (u₀.1 + euc4FstCLM 0) := by
          simpa only [map_zero, add_zero] using (h1_cd.differentiableAt (by simp)).hasFDerivAt
        exact hc1_fd.comp 0 hlin
      have hB : HasFDerivAt (fun w : Euc4 => c₂ (v₀.1 + euc4SndCLM w))
          ((fderiv ℝ c₂ v₀.1).comp euc4SndCLM) 0 := by
        have hlin : HasFDerivAt (fun w : Euc4 => v₀.1 + euc4SndCLM w) euc4SndCLM 0 := by
          convert (hasFDerivAt_const v₀.1 (0 : Euc4)).add euc4SndCLM.hasFDerivAt using 1
          simp
        have hc2_fd : HasFDerivAt c₂ (fderiv ℝ c₂ v₀.1) (v₀.1 + euc4SndCLM 0) := by
          simpa only [map_zero, add_zero] using (h2_cd.differentiableAt (by simp)).hasFDerivAt
        exact hc2_fd.comp 0 hlin
      convert (hA.add hB).sub (hasFDerivAt_const (e m₀) 0) using 1
      simp [DJ]
    have hDJ_surj : Function.Surjective DJ := by
      have htr := hTransv u₀ v₀ p.2
      have hEqCore : discCoreMap4D C₁.disc u₀.1 = discCoreMap4D C₂.disc v₀.1 := by
        rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact p.2
      have hspan := htr hEqCore
      have hce : chartAt Euc4 (discCoreMap4D C₁.disc u₀.1) = e := by rw [discCoreMap4D_eq_core]
      rw [hce] at hspan
      intro z
      have hz_mem : z ∈ LinearMap.range (fderiv ℝ c₁ u₀.1).toLinearMap ⊔
          LinearMap.range (fderiv ℝ c₂ v₀.1).toLinearMap := by rw [hspan]; trivial
      rcases Submodule.mem_sup.mp hz_mem with ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      exact ⟨euc2ProdToEuc4 (a, b), by simp [DJ, euc4FstCLM, euc4SndCLM]⟩
    have hDJ_bij : Function.Bijective DJ := ⟨LinearMap.injective_iff_surjective.mpr hDJ_surj, hDJ_surj⟩
    let DJ_equiv : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective DJ
      (LinearMap.ker_eq_bot.mpr hDJ_bij.1) (LinearMap.range_eq_top.mpr hDJ_bij.2)
    have hfd_eq : HasFDerivAt J (DJ_equiv : Euc4 →L[ℝ] Euc4) 0 := hJ_fd
    let φJ := hJ_cd.toOpenPartialHomeomorph J hfd_eq (by simp)
    have h0_src : (0 : Euc4) ∈ φJ.source := hJ_cd.mem_toOpenPartialHomeomorph_source hfd_eq (by simp)
    have hφJ_coe : ∀ w, φJ w = J w := fun w => congrFun (hJ_cd.toOpenPartialHomeomorph_coe hfd_eq (by simp)) w
    have hJ0 : J 0 = e m₀ := by simp [J, c₁, c₂, discCoreMap4D_eq_core, hm₀_eq, m₀]
    let U_box : Set M := {z : M | ‖(H.coords z).1‖ < 1 ∧ ‖(H.coords z).2‖ < 1}
    have hUbox_open : IsOpen U_box :=
      (isOpen_lt (continuous_fst.comp H.coords.continuous).norm continuous_const).inter
        (isOpen_lt (continuous_snd.comp H.coords.continuous).norm continuous_const)
    have hm₀_box : m₀ ∈ U_box :=
      ⟨by change ‖(f u₀).1‖ < 1; rw [show f u₀ = g v₀ from congrArg H.coords p.2]; exact hg_small v₀,
       hf_small u₀⟩
    have hTgt_open : IsOpen (e.target ∩ e.symm ⁻¹' U_box) :=
      e.continuousOn_invFun.isOpen_inter_preimage e.open_target hUbox_open
    have hSrcPre_open : IsOpen (φJ.source ∩ φJ ⁻¹' (e.target ∩ e.symm ⁻¹' U_box)) :=
      φJ.continuousOn_toFun.isOpen_inter_preimage φJ.open_source hTgt_open
    let W_good : Set Euc4 :=
      (φJ.source ∩ φJ ⁻¹' (e.target ∩ e.symm ⁻¹' U_box)) ∩
        {w : Euc4 | ‖u₀.1 + euc4FstCLM w‖ < 1 ∧ ‖v₀.1 + euc4SndCLM w‖ < 1} ∩
        {w : Euc4 | discCoreMap4D C₁.disc (u₀.1 + euc4FstCLM w) ∈ e.source ∧
          discCoreMap4D C₂.disc (v₀.1 + euc4SndCLM w) ∈ e.source}
    have hW_open : IsOpen W_good :=
      (hSrcPre_open.inter
        ((isOpen_lt (continuous_const.add euc4FstCLM.continuous).norm continuous_const).inter
          (isOpen_lt (continuous_const.add euc4SndCLM.continuous).norm continuous_const))).inter
        ((e.open_source.preimage (hcore₁_cd.continuous.comp (continuous_const.add euc4FstCLM.continuous))).inter
          (e.open_source.preimage (hcore₂_cd.continuous.comp (continuous_const.add euc4SndCLM.continuous))))
    have h0_W : (0 : Euc4) ∈ W_good := by
      refine ⟨⟨⟨h0_src, ?_⟩, ?_⟩, ?_⟩
      · change φJ 0 ∈ e.target ∧ e.symm (φJ 0) ∈ U_box
        rw [hφJ_coe 0, hJ0, e.left_inv (mem_chart_source Euc4 m₀)]
        exact ⟨e.map_source (mem_chart_source Euc4 m₀), hm₀_box⟩
      · simpa using ⟨hu₀_open, hv₀_open⟩
      · simp only [Set.mem_ofPred_eq, map_zero, add_zero, discCoreMap4D_eq_core, hm₀_eq]
        exact ⟨mem_chart_source Euc4 m₀, mem_chart_source Euc4 m₀⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hW_open 0 h0_W
    let h_map : Euc4 → Euc4 := fun w => euc2ProdToEuc4 (H.coords (e.symm (J w)))
    have hh_cont : ContinuousOn h_map (Metric.ball (0 : Euc4) δ) := by
      refine continuous_euc2ProdToEuc4.comp_continuousOn (H.coords.continuous.comp_continuousOn ?_)
      have hJ_cont : ContinuousOn J (Metric.ball (0 : Euc4) δ) :=
        (φJ.continuousOn_toFun.mono fun w hw => (hδ_sub hw).1.1.1).congr fun w _ => hφJ_coe w
      exact e.continuousOn_invFun.comp hJ_cont fun w hw => by
        have hmem := (hδ_sub hw).1.1.2.1; rwa [hφJ_coe w] at hmem
    have hh_inj : Set.InjOn h_map (Metric.ball (0 : Euc4) δ) := by
      intro w₁ hw₁ w₂ hw₂ hEq
      have hC_eq : H.coords (e.symm (J w₁)) = H.coords (e.symm (J w₂)) := by
        have := congrArg euc4ToEuc2Prod hEq
        simpa [h_map, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      have hm_eq : e.symm (J w₁) = e.symm (J w₂) :=
        H.hInj_open (by have := (hδ_sub hw₁).1.1.2.2; rwa [hφJ_coe w₁] at this)
          (by have := (hδ_sub hw₂).1.1.2.2; rwa [hφJ_coe w₂] at this) hC_eq
      have hJ_eq : J w₁ = J w₂ :=
        e.symm.injOn (by have := (hδ_sub hw₁).1.1.2.1; rwa [hφJ_coe w₁] at this)
          (by have := (hδ_sub hw₂).1.1.2.1; rwa [hφJ_coe w₂] at this) hm_eq
      exact φJ.injOn (hδ_sub hw₁).1.1.1 (hδ_sub hw₂).1.1.1 (by rw [hφJ_coe w₁, hφJ_coe w₂]; exact hJ_eq)
    have hf_loc : ∀ w ∈ Metric.ball (0 : Euc4) δ,
        caseASep08A_sphereExt f g (stereoInv 4 (euc2ProdToEuc4 (u₀.1, v₀.1) + w)) =
          stereoInv 4 (h_map (euc2ProdToEuc4 (euc4FstCLM w, 0)) -
            h_map (euc2ProdToEuc4 (0, euc4SndCLM w))) := by
      intro w hw
      have hwW := hδ_sub hw
      let u_w : ClosedD2 := ⟨u₀.1 + euc4FstCLM w, mem_closedBall_zero_iff.mpr hwW.1.2.1.le⟩
      let v_w : ClosedD2 := ⟨v₀.1 + euc4SndCLM w, mem_closedBall_zero_iff.mpr hwW.1.2.2.le⟩
      have hadd_eq : euc2ProdToEuc4 (u₀.1, v₀.1) + w = euc2ProdToEuc4 (u_w.1, v_w.1) := by
        ext i; fin_cases i <;> simp [u_w, v_w, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod]
      rw [hadd_eq, caseASep08A_sphereExt_eq_stereoInv, caseASep08A_extMap_on_box]
      have hJ1 : e.symm (J (euc2ProdToEuc4 (euc4FstCLM w, 0))) = C₁.disc.core u_w := by
        have hEq1 : J (euc2ProdToEuc4 (euc4FstCLM w, 0)) = e (discCoreMap4D C₁.disc u_w.1) := by
          simp [J, c₁, c₂, u_w, euc4FstCLM, euc4SndCLM, discCoreMap4D_eq_core, hm₀_eq]
        rw [hEq1, e.left_inv hwW.2.1]; exact discCoreMap4D_eq_core C₁.disc u_w
      have hJ2 : e.symm (J (euc2ProdToEuc4 (0, euc4SndCLM w))) = C₂.disc.core v_w := by
        have hEq2 : J (euc2ProdToEuc4 (0, euc4SndCLM w)) = e (discCoreMap4D C₂.disc v_w.1) := by
          simp [J, c₁, c₂, v_w, euc4FstCLM, euc4SndCLM, discCoreMap4D_eq_core, m₀]
        rw [hEq2, e.left_inv hwW.2.2]; exact discCoreMap4D_eq_core C₂.disc v_w
      have hsub_eq : h_map (euc2ProdToEuc4 (euc4FstCLM w, 0)) -
          h_map (euc2ProdToEuc4 (0, euc4SndCLM w)) =
          euc2ProdToEuc4 ((f u_w).1 - (g v_w).1, (f u_w).2 - (g v_w).2) := by
        simp only [h_map, hJ1, hJ2]; ext i; fin_cases i <;> simp [f, g, euc2ProdToEuc4]
      rw [hsub_eq]
    exact caseASep08A_crossing_localDegree_pm_one (caseASep08A_sphereExt f g)
      (euc2ProdToEuc4 (u₀.1, v₀.1)) hδ_pos h_map hh_cont hh_inj hf_loc (U p) (hU_open p) (hxU p) _
  have hSum := sphereDegree_eq_sum_localDegrees 4 (by decide) (caseASep08A_sphereExt f g)
    (northPole 4) xPt U hU_open hxU hU_disj hPre_eq
  rw [caseASep08A_sphereExt_degree_one] at hSum
  have hMod : (1 : ℤ) % 2 = (Fintype.card S : ℤ) % 2 := by
    rw [hSum]; exact caseASep08A_sum_pm_one_parity _ hLoc_pm_one
  have hCard_eq : S.ncard = Fintype.card S :=
    (Set.ncard_eq_toFinset_card' S).trans (by rw [Set.toFinset_card])
  rw [hCard_eq, Nat.odd_iff]
  omega

/-- **UNCONDITIONAL EVEN-PARITY EXCLUSION OF `Sub25BInjGlobalWallCrossingCert`**:
On ANY smooth 4-manifold `M`, if `b₁, b₂` possess ANY two smooth caps `C₁, C₂` avoiding `Z_open` on
`OpenD2` whose cores intersect transversely in a finite set of **EVEN** cardinality, then
`IsEmpty (Sub25BInjGlobalWallCrossingCert b₁ b₂ Z_open)` (even for arbitrary continuous `H.coords`!). -/
theorem caseASep_no_globalWallCrossing_of_even_transverse_caps
    {K_obs : Set M} {b₁ b₂ : FramedDiskBoundary M K_obs} {Z_open : Set M}
    (C₁ : SmoothCap4D b₁) (C₂ : SmoothCap4D b₂)
    (hOpen₁ : ∀ u : ClosedD2, (u : Euc 2) ∈ OpenD2 → C₁.disc.core u ∉ Z_open)
    (hOpen₂ : ∀ v : ClosedD2, (v : Euc 2) ∈ OpenD2 → C₂.disc.core v ∉ Z_open)
    (hFin : {p : ClosedD2 × ClosedD2 | C₁.disc.core p.1 = C₂.disc.core p.2}.Finite)
    (hTransv : ∀ u v : ClosedD2, C₁.disc.core u = C₂.disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D C₁.disc) (discCoreMap4D C₂.disc) u.1 v.1)
    (hEven : Even ({p : ClosedD2 × ClosedD2 | C₁.disc.core p.1 = C₂.disc.core p.2}.ncard)) :
    IsEmpty (Sub25BInjGlobalWallCrossingCert b₁ b₂ Z_open) :=
  ⟨fun H => (Nat.not_odd_iff_even.mpr hEven)
    (caseASep_globalWallCrossing_forces_odd_transverse_hits H C₁ C₂ hOpen₁ hOpen₂ hFin hTransv)⟩

/-- **FIXED-POINT-FREE PAIRING (`λ_M = 0`) EXCLUSION OF `Sub25BInjGlobalWallCrossingCert`**:
Any fixed-point-free involution pairing the finite transverse intersections of `C₁, C₂` (as in
`SignedDeltaAlgebraicallyTrivial` / `λ_M(C₁, C₂) = 0`) unconditionally excludes
`Sub25BInjGlobalWallCrossingCert b₁ b₂ Z_open`! -/
theorem caseASep_no_globalWallCrossing_of_paired_transverse_caps
    {K_obs : Set M} {b₁ b₂ : FramedDiskBoundary M K_obs} {Z_open : Set M}
    (C₁ : SmoothCap4D b₁) (C₂ : SmoothCap4D b₂)
    (hOpen₁ : ∀ u : ClosedD2, (u : Euc 2) ∈ OpenD2 → C₁.disc.core u ∉ Z_open)
    (hOpen₂ : ∀ v : ClosedD2, (v : Euc 2) ∈ OpenD2 → C₂.disc.core v ∉ Z_open)
    (hFin : {p : ClosedD2 × ClosedD2 | C₁.disc.core p.1 = C₂.disc.core p.2}.Finite)
    (hTransv : ∀ u v : ClosedD2, C₁.disc.core u = C₂.disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D C₁.disc) (discCoreMap4D C₂.disc) u.1 v.1)
    (inv : {p : ClosedD2 × ClosedD2 | C₁.disc.core p.1 = C₂.disc.core p.2} →
      {p : ClosedD2 × ClosedD2 | C₁.disc.core p.1 = C₂.disc.core p.2})
    (hInv : Function.Involutive inv)
    (hNoFix : ∀ p, inv p ≠ p) :
    IsEmpty (Sub25BInjGlobalWallCrossingCert b₁ b₂ Z_open) := by
  classical
  let S := {p : ClosedD2 × ClosedD2 | C₁.disc.core p.1 = C₂.disc.core p.2}
  let _ : Fintype S := hFin.fintype
  have hEven_card : Even (Fintype.card S) := by
    have hAux : ∀ (T : Finset S), (∀ x ∈ T, inv x ∈ T) → Even T.card := by
      intro T
      induction T using Finset.strongInduction with
      | H T ih =>
        intro hClosed
        by_cases hEmp : T = ∅
        · rw [hEmp, Finset.card_empty]; exact ⟨0, rfl⟩
        · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
          let T' := (T.erase x).erase (inv x)
          have hT'_sub : T' ⊂ T :=
            Finset.ssubset_iff_subset_ne.mpr ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _),
              fun hEq => (Finset.notMem_erase x T) (Finset.mem_of_mem_erase (hEq ▸ hx))⟩
          have hT'_cl : ∀ y ∈ T', inv y ∈ T' := by
            intro y hy
            have hy1 := Finset.mem_erase.mp hy
            have hy2 := Finset.mem_erase.mp hy1.2
            refine Finset.mem_erase.mpr ⟨fun h => hy2.1 (by rw [← hInv y, h, hInv x]),
              Finset.mem_erase.mpr ⟨fun h => hy1.1 (by rw [← hInv y, h]), hClosed y hy2.2⟩⟩
          have hEv' : Even T'.card := ih T' hT'_sub hT'_cl
          have hix_mem : inv x ∈ T.erase x := Finset.mem_erase.mpr ⟨hNoFix x, hClosed x hx⟩
          have hCard : T.card = T'.card + 2 := by
            have h1 : (T.erase x).card + 1 = T.card := Finset.card_erase_add_one hx
            have h2 : T'.card + 1 = (T.erase x).card := Finset.card_erase_add_one hix_mem
            omega
          rw [hCard]; exact hEv'.add ⟨1, rfl⟩
    exact hAux Finset.univ (fun _ _ => Finset.mem_univ _)
  have hEven_ncard : Even S.ncard := by
    rwa [Set.ncard_eq_toFinset_card' S, Set.toFinset_card]
  exact caseASep_no_globalWallCrossing_of_even_transverse_caps C₁ C₂ hOpen₁ hOpen₂ hFin hTransv hEven_ncard

/-- **STAGE-4 SPECIALIZATION**: On ANY Stage-4 input `(Qv, hLift, S1)` admitting a pair of
`s2bZopen`-clear transverse smooth caps on `(S1.T kx).basisB jx`, `(S1.T ky).basisB jy` with even
intersection count (in particular `λ_M = 0` or disjoint!), `Sub25BInjGlobalWallCrossingCert`
is PROVABLY EMPTY! -/
theorem caseASep_no_globalWallCrossing_stage4_of_even_parB
    [SecondCountableTopology M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {kx ky : Qv.Q.S.κ}
    {jx : Fin (S1.T kx).stage.toThickened.genus}
    {jy : Fin (S1.T ky).stage.toThickened.genus}
    (C₁ : SmoothCap4D ((S1.T kx).stage.toThickened.basisB jx))
    (C₂ : SmoothCap4D ((S1.T ky).stage.toThickened.basisB jy))
    (hOpen₁ : ∀ u : ClosedD2, (u : Euc 2) ∈ OpenD2 → C₁.disc.core u ∉ s2bZopen Qv S1)
    (hOpen₂ : ∀ v : ClosedD2, (v : Euc 2) ∈ OpenD2 → C₂.disc.core v ∉ s2bZopen Qv S1)
    (hFin : {p : ClosedD2 × ClosedD2 | C₁.disc.core p.1 = C₂.disc.core p.2}.Finite)
    (hTransv : ∀ u v : ClosedD2, C₁.disc.core u = C₂.disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D C₁.disc) (discCoreMap4D C₂.disc) u.1 v.1)
    (hEven : Even ({p : ClosedD2 × ClosedD2 | C₁.disc.core p.1 = C₂.disc.core p.2}.ncard)) :
    IsEmpty (Sub25BInjGlobalWallCrossingCert
      ((S1.T kx).stage.toThickened.basisB jx)
      ((S1.T ky).stage.toThickened.basisB jy)
      (s2bZopen Qv S1)) :=
  caseASep_no_globalWallCrossing_of_even_transverse_caps C₁ C₂ hOpen₁ hOpen₂ hFin hTransv hEven

end GlobalWallCrossingParityExclusion

#print axioms caseASep_globalWallCrossing_forces_odd_transverse_hits
#print axioms caseASep_no_globalWallCrossing_of_even_transverse_caps
#print axioms caseASep_no_globalWallCrossing_of_paired_transverse_caps
#print axioms caseASep_no_globalWallCrossing_stage4_of_even_parB

end Poincare4DModern.Core
