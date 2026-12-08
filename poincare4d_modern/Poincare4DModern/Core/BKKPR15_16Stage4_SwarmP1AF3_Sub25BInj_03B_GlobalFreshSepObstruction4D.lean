import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_04_BBLinkingObstruction4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_01_OuterSlabAndStage0IO4D

/-!
# Sub25BInj Module 03B: Global Fresh-`sep'` Wall-Separated & Self-Plumbing Obstructions

Strictly extends `CaseASep_04` beyond fixed-`sep` (`G.sub`-confined) generic families and beyond
diameter-bounded bands:

1. **Global Wall-Separated Crossing Obstruction (`Sub25BInjGlobalWallCrossingCert`)**:
   Depends ONLY on two boundaries `b₁, b₂` and the global open-disk obstacle `Z_open` (with ZERO
   `G.sub` confinement and ZERO control-diameter budget!). Proves via connectedness of `OpenD2`
   + `CaseASep_04.caseASep_crossing_disks_intersect` that NO fresh `sep'` whatsoever can separate
   the cores of `b₁` and `b₂` in `M \ Z_open` (`sub25BInj_no_fresh_sep_of_globalWallCrossing`).
2. **Global Self-Plumbing Covering Obstruction (`Sub25BInjGlobalSelfPlumbingCert`)**:
   Obstacle-complement covering obstruction blocking ANY fresh `sep'` from making a single
   B-boundary core-injective in `M \ Z_open` (`sub25BInj_no_fresh_sep_of_globalSelfPlumbing`).
3. **Concrete Global Smooth Non-Vacuity (`sub25BInj_concrete_global_wallCrossing_obstruction`)**:
   In `M = Euc4`, exhibits explicit disjoint smooth framed boundaries `b₀, b₁` inside a closed wall
   `Z_open` that admit smooth embedded caps avoiding `Z_open` on `OpenD2`, yet admit NO disjoint
   smooth caps anywhere in `Euc4 \ Z_open`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section GlobalFreshSepObstructions

private lemma sub25BInj_connected_norm_lt_one_of_bdy_zero
    (h : C(ClosedD2, ℝ))
    (hBdy : ∀ u : ClosedD2, ‖(u : Euc 2)‖ = 1 → h u = 0)
    (hInt : ∀ u : ClosedD2, ‖(u : Euc 2)‖ < 1 → h u ≠ 1) :
    ∀ u : ClosedD2, h u < 1 := by
  let S_open : Set ClosedD2 := {u : ClosedD2 | ‖(u : Euc 2)‖ < 1}
  have hS_preconn : IsPreconnected S_open := by
    have hB : IsPreconnected (Metric.ball (0 : Euc 2) 1) := (convex_ball (0 : Euc 2) 1).isPreconnected
    have hEq : S_open = (fun x : Euc 2 =>
        if hx : ‖x‖ ≤ 1 then ⟨x, mem_closedBall_zero_iff.mpr hx⟩
        else ⟨0, mem_closedBall_self zero_le_one⟩) '' Metric.ball (0 : Euc 2) 1 := by
      ext u
      constructor
      · intro hu
        refine ⟨u.1, mem_ball_zero_iff.mpr hu, ?_⟩
        dsimp only
        rw [dite_eq_left (mem_closedBall_zero_iff.mp u.2)]
      · rintro ⟨x, hx, rfl⟩
        have hlt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
        change ‖(if hx : ‖x‖ ≤ 1 then (⟨x, mem_closedBall_zero_iff.mpr hx⟩ : ClosedD2)
          else ⟨0, mem_closedBall_self zero_le_one⟩).1‖ < 1
        rw [dite_eq_left hlt.le]
        exact hlt
    rw [hEq]
    refine hB.image _ ?_
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.subtype_mk ?_ _
    refine Continuous.congr continuous_subtype_val fun x => ?_
    change x.1 = (if hx : ‖x.1‖ ≤ 1 then (⟨x.1, mem_closedBall_zero_iff.mpr hx⟩ : ClosedD2)
      else ⟨0, mem_closedBall_self zero_le_one⟩).1
    rw [dite_eq_left (mem_ball_zero_iff.mp x.2).le]
  have hb_norm : ‖(basePointS1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp basePointS1.2
  let ub : ClosedD2 := boundaryS1ToD2 basePointS1
  have hub_zero : h ub = 0 := hBdy ub hb_norm
  obtain ⟨r, hr_pos, hr_lt⟩ := Metric.continuousAt_iff.mp h.continuous.continuousAt (1 / 2) (by norm_num)
  let t : ℝ := max (1 / 2) (1 - r / 2)
  have ht0 : 0 ≤ t := le_trans (by norm_num) (le_max_left _ _)
  have ht_lt1 : t < 1 := max_lt (by norm_num) (by linarith)
  have h1mt : 1 - t < r := by
    have h1 : 1 - r / 2 ≤ t := le_max_right _ _
    linarith
  let u_near : ClosedD2 := ⟨t • (basePointS1 : Euc 2), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht0, hb_norm, mul_one]; exact ht_lt1.le⟩
  have hun_open : u_near ∈ S_open := by
    change ‖t • (basePointS1 : Euc 2)‖ < 1
    rw [norm_smul, Real.norm_of_nonneg ht0, hb_norm, mul_one]; exact ht_lt1
  have hun_lt1 : h u_near < 1 := by
    have hdist : dist u_near ub < r := by
      change ‖t • (basePointS1 : Euc 2) - (basePointS1 : Euc 2)‖ < r
      have hsub : t • (basePointS1 : Euc 2) - (basePointS1 : Euc 2) = (t - 1) • (basePointS1 : Euc 2) := by
        rw [sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith), hb_norm, mul_one]
      linarith
    have hdh := hr_lt hdist
    rw [hub_zero, Real.dist_eq, sub_zero] at hdh
    linarith [(abs_lt.mp hdh).2]
  intro u
  by_cases hu : ‖(u : Euc 2)‖ = 1
  · rw [hBdy u hu]; exact zero_lt_one
  · have hu_open : u ∈ S_open := lt_of_le_of_ne (mem_closedBall_zero_iff.mp u.2) hu
    by_contra hge
    push Not at hge
    have hgt : 1 < h u := lt_of_le_of_ne hge (Ne.symm (hInt u hu_open))
    have himg : IsPreconnected (h '' S_open) := hS_preconn.image h h.continuous.continuousOn
    have h1_mem : (1 : ℝ) ∈ h '' S_open :=
      himg.Icc_subset ⟨u_near, hun_open, rfl⟩ ⟨u, hu_open, rfl⟩ ⟨hun_lt1.le, hgt.le⟩
    rcases h1_mem with ⟨w, hw_open, hw1⟩
    exact hInt w hw_open hw1

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Global Wall-Separated Crossing Obstruction Certificate (`Sub25BInjGlobalWallCrossingCert`)**:
Depends ONLY on two boundaries `b₁, b₂` and the global open-disk obstacle `Z_open` (with ZERO
`G.sub` confinement and ZERO control-diameter budget!). -/
structure Sub25BInjGlobalWallCrossingCert
    {K_obs : Set M} (b₁ b₂ : FramedDiskBoundary M K_obs) (Z_open : Set M) where
  coords : C(M, Euc2 × Euc2)
  hInj_open : Set.InjOn coords {z : M | ‖(coords z).1‖ < 1 ∧ ‖(coords z).2‖ < 1}
  hWall : ∀ z : M, z ∉ Z_open → ‖(coords z).1‖ ≠ 1 ∧ ‖(coords z).2‖ ≠ 1
  hBdy1 : ∀ z : BoundaryS1,
    coords (b₁.map ⟨(boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩), z.2⟩) = (z.1, 0)
  hBdy2 : ∀ z : BoundaryS1,
    coords (b₂.map ⟨(boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩), z.2⟩) = (0, z.1)

/-- **Global Wall-Separated Two-Cap Crossing Theorem**:
ANY two smooth caps `C₁ : SmoothCap4D b₁`, `C₂ : SmoothCap4D b₂` whose open cores avoid `Z_open`
MUST intersect (`∃ u v, C₁.disc.core u = C₂.disc.core v`) — with NO confinement to any prior cap
framing and NO diameter restriction! -/
theorem sub25BInj_global_caps_intersect_of_wallCrossing
    {K_obs : Set M} {b₁ b₂ : FramedDiskBoundary M K_obs} {Z_open : Set M}
    (H : Sub25BInjGlobalWallCrossingCert b₁ b₂ Z_open)
    (C₁ : SmoothCap4D b₁) (C₂ : SmoothCap4D b₂)
    (hOpen₁ : ∀ u : ClosedD2, (u : Euc 2) ∈ OpenD2 → C₁.disc.core u ∉ Z_open)
    (hOpen₂ : ∀ v : ClosedD2, (v : Euc 2) ∈ OpenD2 → C₂.disc.core v ∉ Z_open) :
    ∃ u v : ClosedD2, C₁.disc.core u = C₂.disc.core v := by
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
    sub25BInj_connected_norm_lt_one_of_bdy_zero
      ⟨fun u => ‖(f u).2‖, (continuous_snd.comp f.continuous).norm⟩
      (fun u hu => by change ‖(f u).2‖ = 0; rw [hf_bdy u hu]; simp)
      (fun u hu => (H.hWall (C₁.disc.core u) (hOpen₁ u (mem_ball_zero_iff.mpr hu))).2)
  have hg_small : ∀ v : ClosedD2, ‖(g v).1‖ < 1 :=
    sub25BInj_connected_norm_lt_one_of_bdy_zero
      ⟨fun v => ‖(g v).1‖, (continuous_fst.comp g.continuous).norm⟩
      (fun v hv => by change ‖(g v).1‖ = 0; rw [hg_bdy v hv]; simp)
      (fun v hv => (H.hWall (C₂.disc.core v) (hOpen₂ v (mem_ball_zero_iff.mpr hv))).1)
  obtain ⟨u, v, hEq⟩ := caseASep_crossing_disks_intersect f g hf_bdy hg_bdy hf_small hg_small
  have hu_open : ‖(H.coords (C₁.disc.core u)).1‖ < 1 ∧ ‖(H.coords (C₁.disc.core u)).2‖ < 1 :=
    ⟨hEq.symm ▸ hg_small v, hf_small u⟩
  have hv_open : ‖(H.coords (C₂.disc.core v)).1‖ < 1 ∧ ‖(H.coords (C₂.disc.core v)).2‖ < 1 :=
    ⟨hg_small v, hEq ▸ hf_small u⟩
  exact ⟨u, v, H.hInj_open hu_open hv_open hEq⟩

/-- **Global Fresh-`sep'` Self-Plumbing Covering Obstruction (`Sub25BInjGlobalSelfPlumbingCert`)**:
Obstacle-complement version of `CaseASep_04.CaseASepSelfPlumbingCert` with NO `Set.range C₀.framing`
confinement! -/
structure Sub25BInjGlobalSelfPlumbingCert
    {K_obs : Set M} (b : FramedDiskBoundary M K_obs) (Z_open : Set M) where
  W_cov : Type
  instTop : TopologicalSpace W_cov
  proj : @ContinuousMap W_cov M instTop inferInstance
  deck : @ContinuousMap W_cov W_cov instTop instTop
  hDeck_proj : ∀ w : W_cov, proj (deck w) = proj w
  hDeck_free : ∀ w : W_cov, deck w ≠ w
  baseBdy : BoundaryS1 → W_cov
  hLift : ∀ (f : C(ClosedD2, M)),
    (∀ u : ClosedD2, (u : Euc 2) ∈ OpenD2 → f u ∉ Z_open) →
    (∀ z : BoundaryS1, f (boundaryS1ToD2 z) =
      b.map ⟨(boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩), z.2⟩) →
    ∃ fhat : @ContinuousMap ClosedD2 W_cov inferInstance instTop,
      (∀ u : ClosedD2, proj (fhat u) = f u) ∧
      (∀ z : BoundaryS1, fhat (boundaryS1ToD2 z) = baseBdy z)
  embed : @ContinuousMap W_cov (Euc2 × Euc2) instTop inferInstance
  hEmbed_inj : Function.Injective embed
  hEmbed_bdy0 : ∀ z : BoundaryS1, embed (baseBdy z) = (z.1, 0)
  hEmbed_bdy1 : ∀ z : BoundaryS1, embed (deck (baseBdy z)) = (0, z.1)
  hWall : ∀ w : W_cov, proj w ∉ Z_open →
    ‖(embed w).1‖ ≠ 1 ∧ ‖(embed w).2‖ ≠ 1

/-- ANY smooth cap `C : SmoothCap4D b` whose open core avoids `Z_open` MUST have a self-intersection
`u ≠ v` under a `Sub25BInjGlobalSelfPlumbingCert b Z_open` — regardless of where `C` goes in
`M \ Z_open`! -/
theorem sub25BInj_global_cap_self_hits_of_selfPlumbing
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {Z_open : Set M}
    (H : Sub25BInjGlobalSelfPlumbingCert b Z_open)
    (C : SmoothCap4D b)
    (hOpen : ∀ u : ClosedD2, (u : Euc 2) ∈ OpenD2 → C.disc.core u ∉ Z_open) :
    ∃ u v : ClosedD2, u ≠ v ∧ C.disc.core u = C.disc.core v := by
  let _ : TopologicalSpace H.W_cov := H.instTop
  obtain ⟨fhat, hProj, hFhat_bdy⟩ :=
    H.hLift C.disc.core hOpen C.disc.toFramedImmersedDisc.core_agrees_boundary
  let F : C(ClosedD2, Euc2 × Euc2) := H.embed.comp fhat
  let G : C(ClosedD2, Euc2 × Euc2) := H.embed.comp (H.deck.comp fhat)
  have hF_bdy : ∀ u : ClosedD2, ‖(u : Euc 2)‖ = 1 → F u = (u.1, 0) := fun u hu => by
    let z : BoundaryS1 := ⟨u.1, mem_sphere_zero_iff_norm.mpr hu⟩
    have hz : boundaryS1ToD2 z = u := Subtype.ext rfl
    change H.embed (fhat u) = (u.1, 0)
    rw [← hz, hFhat_bdy z, H.hEmbed_bdy0 z]; rfl
  have hG_bdy : ∀ v : ClosedD2, ‖(v : Euc 2)‖ = 1 → G v = (0, v.1) := fun v hv => by
    let z : BoundaryS1 := ⟨v.1, mem_sphere_zero_iff_norm.mpr hv⟩
    have hz : boundaryS1ToD2 z = v := Subtype.ext rfl
    change H.embed (H.deck (fhat v)) = (0, v.1)
    rw [← hz, hFhat_bdy z, H.hEmbed_bdy1 z]; rfl
  have hF_small : ∀ u : ClosedD2, ‖(F u).2‖ < 1 :=
    sub25BInj_connected_norm_lt_one_of_bdy_zero
      ⟨fun u => ‖(F u).2‖, (continuous_snd.comp F.continuous).norm⟩
      (fun u hu => by change ‖(F u).2‖ = 0; rw [hF_bdy u hu]; simp)
      (fun u hu => (H.hWall (fhat u) (by rw [hProj u]; exact hOpen u (mem_ball_zero_iff.mpr hu))).2)
  have hG_small : ∀ v : ClosedD2, ‖(G v).1‖ < 1 :=
    sub25BInj_connected_norm_lt_one_of_bdy_zero
      ⟨fun v => ‖(G v).1‖, (continuous_fst.comp G.continuous).norm⟩
      (fun v hv => by change ‖(G v).1‖ = 0; rw [hG_bdy v hv]; simp)
      (fun v hv => (H.hWall (H.deck (fhat v))
        (by rw [H.hDeck_proj, hProj v]; exact hOpen v (mem_ball_zero_iff.mpr hv))).1)
  obtain ⟨u, v, hEq⟩ := caseASep_crossing_disks_intersect F G hF_bdy hG_bdy hF_small hG_small
  have hCovEq : fhat u = H.deck (fhat v) := H.hEmbed_inj hEq
  have huv_ne : u ≠ v := fun huv => H.hDeck_free (fhat v) (huv ▸ hCovEq).symm
  have hCoreEq : C.disc.core u = C.disc.core v := by
    rw [← hProj u, hCovEq, H.hDeck_proj, hProj v]
  exact ⟨u, v, huv_ne, hCoreEq⟩

/-- **Global Fresh-`sep'` Obstruction Theorem (Strictly Beyond `CaseASep_04`)**:
If two distinct Stage-1 parallel B-boundaries admit a `Sub25BInjGlobalWallCrossingCert` against
`extra05E_sub25_Zopen Qv S1`, then **NO** fresh `sep' : Extra05Round1SeparatedCapsV2Gen` (of ANY
kind, regardless of how far `sep'.C_parB` moves outside any prior cap framing!) can have
collectively injective B-cores! -/
theorem sub25BInj_no_fresh_sep_of_globalWallCrossing
    [SecondCountableTopology M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {kx ky : Qv.Q.S.κ}
    {jx : Fin (S1.T kx).stage.toThickened.genus}
    {jy : Fin (S1.T ky).stage.toThickened.genus}
    (hxy : (⟨kx, jx⟩ : Σ k, Fin (S1.T k).stage.toThickened.genus) ≠ ⟨ky, jy⟩)
    (H : Sub25BInjGlobalWallCrossingCert
      ((S1.T kx).stage.toThickened.basisB jx)
      ((S1.T ky).stage.toThickened.basisB jy)
      (extra05E_sub25_Zopen Qv S1))
    (sep' : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (hpx : S1.isParTorus kx (jx.cast (sep'.hG_eq kx)))
    (hpy : S1.isParTorus ky (jy.cast (sep'.hG_eq ky))) :
    ¬ (∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep'.hG_eq) (u v : ClosedD2),
      x.2.1.isRight = true → y.2.1.isRight = true →
      (extra05E_sub25_initCap sep' x).disc.core u =
        (extra05E_sub25_initCap sep' y).disc.core v → (x, u) = (y, v)) := by
  intro hB_core
  have hOpen_of_sep (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (hp : S1.isParTorus k (j.cast (sep'.hG_eq k))) (u : ClosedD2) (hu : (u : Euc 2) ∈ OpenD2) :
      (sep'.C_parB k j hp).disc.core u ∉ extra05E_sub25_Zopen Qv S1 := by
    rintro ((hT | hObs) | hCresc)
    · rcases Set.mem_iUnion.mp hT with ⟨l, hl⟩
      by_cases hlk : l = k
      · subst hlk
        exact Set.disjoint_left.mp (sep'.hCpar_open_disj_ownStage1 l j hp).2 ⟨u, hu, rfl⟩ hl
      · exact Set.disjoint_left.mp (sep'.hCpar_clear_ext k j hp).2 ⟨u, rfl⟩
          (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨⟨l, hlk⟩, hl⟩)))
    · exact Set.disjoint_left.mp (sep'.hCpar_open_clear_v0Stage4Obs k j hp).2 ⟨u, hu, rfl⟩ hObs
    · rcases Set.mem_iUnion.mp hCresc with ⟨m, hm⟩
      exact Set.disjoint_left.mp (sep'.hCpar_open_clear_crescent m k j hp).2 ⟨u, hu, rfl⟩ hm
  obtain ⟨u, v, hEq⟩ := sub25BInj_global_caps_intersect_of_wallCrossing H
    (sep'.C_parB kx jx hpx) (sep'.C_parB ky jy hpy)
    (hOpen_of_sep kx jx hpx) (hOpen_of_sep ky jy hpy)
  let bx : SwarmV5.SwarmOblig2BParBranchIdx S1 sep'.hG_eq := ⟨kx, ⟨Sum.inr jx, hpx⟩⟩
  let by_ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep'.hG_eq := ⟨ky, ⟨Sum.inr jy, hpy⟩⟩
  have hPair := hB_core bx by_ u v rfl rfl hEq
  have hb_eq : bx = by_ := congrArg Prod.fst hPair
  apply hxy
  have hk : kx = ky := congrArg Sigma.fst hb_eq
  subst hk
  have hsnd : (⟨Sum.inr jx, hpx⟩ : {i : Fin (S1.T kx).stage.toThickened.genus ⊕
      Fin (S1.T kx).stage.toThickened.genus //
      S1.isParTorus kx ((Sum.elim id id i).cast (sep'.hG_eq kx))}) = ⟨Sum.inr jy, hpy⟩ :=
    eq_of_heq (Sigma.mk.inj hb_eq).2
  have hj : jx = jy := Sum.inr.inj (congrArg Subtype.val hsnd)
  subst hj
  rfl

/-- **Global Fresh-`sep'` Single-Cap Self-Plumbing Obstruction**:
If a single Stage-1 parallel B-boundary admits a `Sub25BInjGlobalSelfPlumbingCert` against
`extra05E_sub25_Zopen Qv S1`, then **NO** fresh `sep'` can make its B-cores collectively injective! -/
theorem sub25BInj_no_fresh_sep_of_globalSelfPlumbing
    [SecondCountableTopology M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {kx : Qv.Q.S.κ} {jx : Fin (S1.T kx).stage.toThickened.genus}
    (H : Sub25BInjGlobalSelfPlumbingCert
      ((S1.T kx).stage.toThickened.basisB jx) (extra05E_sub25_Zopen Qv S1))
    (sep' : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (hpx : S1.isParTorus kx (jx.cast (sep'.hG_eq kx))) :
    ¬ (∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep'.hG_eq) (u v : ClosedD2),
      x.2.1.isRight = true → y.2.1.isRight = true →
      (extra05E_sub25_initCap sep' x).disc.core u =
        (extra05E_sub25_initCap sep' y).disc.core v → (x, u) = (y, v)) := by
  intro hB_core
  have hOpen : ∀ u : ClosedD2, (u : Euc 2) ∈ OpenD2 →
      (sep'.C_parB kx jx hpx).disc.core u ∉ extra05E_sub25_Zopen Qv S1 := by
    intro u hu hmem
    rcases hmem with (hT | hObs) | hCresc
    · rcases Set.mem_iUnion.mp hT with ⟨l, hl⟩
      by_cases hlk : l = kx
      · subst hlk
        exact Set.disjoint_left.mp (sep'.hCpar_open_disj_ownStage1 l jx hpx).2 ⟨u, hu, rfl⟩ hl
      · exact Set.disjoint_left.mp (sep'.hCpar_clear_ext kx jx hpx).2 ⟨u, rfl⟩
          (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨⟨l, hlk⟩, hl⟩)))
    · exact Set.disjoint_left.mp (sep'.hCpar_open_clear_v0Stage4Obs kx jx hpx).2 ⟨u, hu, rfl⟩ hObs
    · rcases Set.mem_iUnion.mp hCresc with ⟨m, hm⟩
      exact Set.disjoint_left.mp (sep'.hCpar_open_clear_crescent m kx jx hpx).2 ⟨u, hu, rfl⟩ hm
  obtain ⟨u, v, huv_ne, hEq⟩ := sub25BInj_global_cap_self_hits_of_selfPlumbing H
    (sep'.C_parB kx jx hpx) hOpen
  let bx : SwarmV5.SwarmOblig2BParBranchIdx S1 sep'.hG_eq := ⟨kx, ⟨Sum.inr jx, hpx⟩⟩
  exact huv_ne (congrArg Prod.snd (hB_core bx bx u v rfl rfl hEq))

end GlobalFreshSepObstructions

section ConcreteGlobalWitness

private def sub25BInjScaleDiffeo : SmoothEucDiffeo 4 where
  toEquiv := {
    toFun := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (1 / 4 : ℝ) • (euc4ToEuc2Prod z).2)
    invFun := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (4 : ℝ) • (euc4ToEuc2Prod z).2)
    left_inv := fun z => by
      simp [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
    right_inv := fun z => by
      simp [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, euc2ProdToEuc4_euc4ToEuc2Prod] }
  contDiff_toFun := contDiff_euc2ProdToEuc4.comp
    ((contDiff_fst.comp contDiff_euc4ToEuc2Prod).prodMk
      ((contDiff_const (c := (1 / 4 : ℝ))).smul (contDiff_snd.comp contDiff_euc4ToEuc2Prod)))
  contDiff_invFun := contDiff_euc2ProdToEuc4.comp
    ((contDiff_fst.comp contDiff_euc4ToEuc2Prod).prodMk
      ((contDiff_const (c := (4 : ℝ))).smul (contDiff_snd.comp contDiff_euc4ToEuc2Prod)))

private def sub25BInjSwapDiffeo : SmoothEucDiffeo 4 where
  toEquiv := {
    toFun := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).2, (euc4ToEuc2Prod z).1)
    invFun := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).2, (euc4ToEuc2Prod z).1)
    left_inv := fun z => by simp [euc4ToEuc2Prod_euc2ProdToEuc4, euc2ProdToEuc4_euc4ToEuc2Prod]
    right_inv := fun z => by simp [euc4ToEuc2Prod_euc2ProdToEuc4, euc2ProdToEuc4_euc4ToEuc2Prod] }
  contDiff_toFun := contDiff_euc2ProdToEuc4.comp
    ((contDiff_snd.comp contDiff_euc4ToEuc2Prod).prodMk (contDiff_fst.comp contDiff_euc4ToEuc2Prod))
  contDiff_invFun := contDiff_euc2ProdToEuc4.comp
    ((contDiff_snd.comp contDiff_euc4ToEuc2Prod).prodMk (contDiff_fst.comp contDiff_euc4ToEuc2Prod))

private def sub25BInjDiffeoBdy (F : SmoothEucDiffeo 4) : FramedDiskBoundary Euc4 ∅ where
  map p := F.toEquiv (handleToEuc4 p.1)
  isEmbedding := by
    let H : Euc4 ≃ₜ Euc4 := {
      toEquiv := F.toEquiv
      continuous_toFun := F.contDiff_toFun.continuous
      continuous_invFun := F.contDiff_invFun.continuous }
    exact H.isEmbedding.comp (isEmbedding_handleToEuc4.comp IsEmbedding.subtypeVal)
  disjoint_obstacle := disjoint_empty _

private def sub25BInjDiffeoCap (F : SmoothEucDiffeo 4) : SmoothCap4D (sub25BInjDiffeoBdy F) where
  disc := {
    framing := ⟨fun p => F.toEquiv (handleToEuc4 p),
      F.contDiff_toFun.continuous.comp isEmbedding_handleToEuc4.continuous⟩
    agrees_boundary := fun _ => rfl
    disjoint_K := disjoint_empty _
    locally_injective := fun _ => ⟨univ, Filter.univ_mem, fun _ _ _ _ he =>
      isEmbedding_handleToEuc4.injective (F.toEquiv.injective he)⟩
    extMap := F.toEquiv
    contMDiff_extMap := F.contDiff_toFun.contMDiff
    extMap_eq := fun _ => rfl }
  bij_fderiv p := by simpa [chartAt_self_eq] using F.bijective_fderiv (handleToEuc4 p)
  open_disj_bdy := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
    have hpeq := isEmbedding_handleToEuc4.injective (F.toEquiv.injective hq)
    have hq1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hp1 : ‖(p.1 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hp
    rw [← hpeq, hq1] at hp1
    exact lt_irrefl _ hp1

/-- **Concrete Global Smooth Obstruction Witness in `Euc4 \ Z_open`**:
Exhibits explicit disjoint smooth framed boundaries `b₀, b₁` inside a closed obstacle `Z_open`
in `Euc4` such that smooth embedded caps `C₀, C₁` EXIST avoiding `Z_open` on `OpenD2`, yet EVERY
pair of replacement smooth caps `C₀', C₁'` avoiding `Z_open` on `OpenD2` (with ZERO `G.sub` or
diameter restriction!) MUST intersect (`∃ u v, C₀'.disc.core u = C₁'.disc.core v`). -/
theorem sub25BInj_concrete_global_wallCrossing_obstruction :
    ∃ (b₀ b₁ : FramedDiskBoundary Euc4 ∅) (Z_open : Set Euc4)
      (C₀ : SmoothCap4D b₀) (C₁ : SmoothCap4D b₁),
      IsClosed Z_open ∧
      Set.range b₀.map ⊆ Z_open ∧ Set.range b₁.map ⊆ Z_open ∧
      Disjoint (Set.range b₀.map) (Set.range b₁.map) ∧
      (∀ u : ClosedD2, (u : Euc 2) ∈ OpenD2 → C₀.disc.core u ∉ Z_open) ∧
      (∀ v : ClosedD2, (v : Euc 2) ∈ OpenD2 → C₁.disc.core v ∉ Z_open) ∧
      ∀ (C₀' : SmoothCap4D b₀) (C₁' : SmoothCap4D b₁),
        (∀ u : ClosedD2, (u : Euc 2) ∈ OpenD2 → C₀'.disc.core u ∉ Z_open) →
        (∀ v : ClosedD2, (v : Euc 2) ∈ OpenD2 → C₁'.disc.core v ∉ Z_open) →
        ∃ u v : ClosedD2, C₀'.disc.core u = C₁'.disc.core v := by
  let F := sub25BInjScaleDiffeo
  let J := F.trans sub25BInjSwapDiffeo
  let b₀ := sub25BInjDiffeoBdy F
  let b₁ := sub25BInjDiffeoBdy J
  let C₀ := sub25BInjDiffeoCap F
  let C₁ := sub25BInjDiffeoCap J
  let Z_open : Set Euc4 :=
    {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∨ ‖(euc4ToEuc2Prod z).2‖ = 1}
  have hZ_cl : IsClosed Z_open :=
    (isClosed_eq euc4FstCLM.continuous.norm continuous_const).union
      (isClosed_eq euc4SndCLM.continuous.norm continuous_const)
  have hF_coord (p : StandardHandle) :
      euc4ToEuc2Prod (F.toEquiv (handleToEuc4 p)) = (p.1.1, (1 / 4 : ℝ) • p.2.1) := by
    simp [F, sub25BInjScaleDiffeo, handleToEuc4]
  have hJ_coord (q : StandardHandle) :
      euc4ToEuc2Prod (J.toEquiv (handleToEuc4 q)) = ((1 / 4 : ℝ) • q.2.1, q.1.1) := by
    simp [J, F, SmoothEucDiffeo.trans, sub25BInjScaleDiffeo, sub25BInjSwapDiffeo, handleToEuc4]
  have hb₀_sub : Set.range b₀.map ⊆ Z_open := by
    rintro _ ⟨p, rfl⟩
    left
    change ‖(euc4ToEuc2Prod (F.toEquiv (handleToEuc4 p.1))).1‖ = 1
    rw [hF_coord p.1]
    exact mem_sphere_zero_iff_norm.mp p.2
  have hb₁_sub : Set.range b₁.map ⊆ Z_open := by
    rintro _ ⟨q, rfl⟩
    right
    change ‖(euc4ToEuc2Prod (J.toEquiv (handleToEuc4 q.1))).2‖ = 1
    rw [hJ_coord q.1]
    exact mem_sphere_zero_iff_norm.mp q.2
  have hb_disj : Disjoint (Set.range b₀.map) (Set.range b₁.map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have h1 := congrArg (fun z => ‖(euc4ToEuc2Prod z).1‖) hq
    change ‖(euc4ToEuc2Prod (J.toEquiv (handleToEuc4 q.1))).1‖ =
      ‖(euc4ToEuc2Prod (F.toEquiv (handleToEuc4 p.1))).1‖ at h1
    rw [hJ_coord q.1, hF_coord p.1] at h1
    dsimp only at h1
    have hp1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hq2 : ‖(1 / 4 : ℝ) • (q.1.2 : Euc 2)‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      linarith [mem_closedBall_zero_iff.mp q.1.2.2]
    linarith
  have hC₀_open : ∀ u : ClosedD2, (u : Euc 2) ∈ OpenD2 → C₀.disc.core u ∉ Z_open := by
    intro u hu hmem
    have hu1 : ‖(u : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hu
    have hc : euc4ToEuc2Prod (C₀.disc.core u) = (u.1, 0) := by
      change euc4ToEuc2Prod (F.toEquiv (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩))) = _
      rw [hF_coord]; simp
    rcases hmem with h1 | h2
    · rw [hc] at h1; dsimp only at h1; linarith
    · rw [hc] at h2; simp at h2
  have hC₁_open : ∀ v : ClosedD2, (v : Euc 2) ∈ OpenD2 → C₁.disc.core v ∉ Z_open := by
    intro v hv hmem
    have hv1 : ‖(v : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hv
    have hc : euc4ToEuc2Prod (C₁.disc.core v) = (0, v.1) := by
      change euc4ToEuc2Prod (J.toEquiv (handleToEuc4 (v, ⟨0, mem_closedBall_self zero_le_one⟩))) = _
      rw [hJ_coord]; simp
    rcases hmem with h1 | h2
    · rw [hc] at h1; simp at h1
    · rw [hc] at h2; dsimp only at h2; linarith
  let H : Sub25BInjGlobalWallCrossingCert b₀ b₁ Z_open := {
    coords := ⟨euc4ToEuc2Prod, contDiff_euc4ToEuc2Prod.continuous⟩
    hInj_open := fun x _ y _ h => by
      have := congrArg euc2ProdToEuc4 h
      simpa [euc2ProdToEuc4_euc4ToEuc2Prod] using this
    hWall := fun z hz => ⟨fun h1 => hz (Or.inl h1), fun h2 => hz (Or.inr h2)⟩
    hBdy1 := fun z => by
      change euc4ToEuc2Prod (F.toEquiv (handleToEuc4 (boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩))) = (z.1, 0)
      rw [hF_coord]; simp [boundaryS1ToD2]
    hBdy2 := fun z => by
      change euc4ToEuc2Prod (J.toEquiv (handleToEuc4 (boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩))) = (0, z.1)
      rw [hJ_coord]; simp [boundaryS1ToD2] }
  exact ⟨b₀, b₁, Z_open, C₀, C₁, hZ_cl, hb₀_sub, hb₁_sub, hb_disj, hC₀_open, hC₁_open,
    fun C₀' C₁' h0 h1 => sub25BInj_global_caps_intersect_of_wallCrossing H C₀' C₁' h0 h1⟩

end ConcreteGlobalWitness

#print axioms sub25BInj_global_caps_intersect_of_wallCrossing
#print axioms sub25BInj_global_cap_self_hits_of_selfPlumbing
#print axioms sub25BInj_no_fresh_sep_of_globalWallCrossing
#print axioms sub25BInj_no_fresh_sep_of_globalSelfPlumbing
#print axioms sub25BInj_concrete_global_wallCrossing_obstruction

end Poincare4DModern.Core
