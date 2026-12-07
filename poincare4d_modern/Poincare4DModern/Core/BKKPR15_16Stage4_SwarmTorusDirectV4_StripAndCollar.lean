import Poincare4DModern.Core.BKKPR15_16Stage3DiscAvoidingArcs4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusDirectV4_CleanAndPairing
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusNeckDisj4D
import Poincare4DModern.Core.BKKPR17_18SeamCollarAndGlue4D

/-!
# Frontier #3 Direct V4 — Multi-Arc 2D Strip Routing, Collar Clearance, Transversality & Tube-Torus Gluing
(`BKKPR15_16Stage4_SwarmTorusDirectV4_StripAndCollar`)

Pure geometric & analytic engines for unconditional Stage-1 ambient neck insertion on ANY
`Qv : P1APreparedStage3Output_v4 η P` + `hLift : SwarmCliffordModelLiftEq Qv`:

1. **Multi-Arc 2D Strip Routing (`MultiArc2D`)**:
   - `directV4_exists_disjoint_2d_strips_in_ball`: routes `m` pairwise disjoint smooth 2D tubular
     strips `Φ i : Euc 2 ≃ₜ Euc 2` inside `ball (0 : Euc 2) R` connecting `(a i, b i)` while
     avoiding a finite forbidden set `Z`, with each thickened strip box lying strictly inside the
     open interior of its pairwise disjoint compact `EmbeddedDisc2D` envelope!
2. **Central Whitney Outer-Collar Clearance & Transversality Extraction (`CentralCollarClear`)**:
   - `directV4_whitney_central_avoids_all_collars`: for EVERY `l` and EVERY `x : ClosedD2` with
     `‖(x : Euc 2)‖ < 1 / 2`, `(Qv.Q.S.whitney l).core x` avoids EVERY outer collar
     `⋃ m, Set.range (Qv.Q.S.outerCollar m).collarMap` (both own and foreign!).
   - `directV4_transverse_to_fst_bij`: converts `IsManifoldTransverseAt 4` into the exact
     `hAs_bij`/`hAe_bij` bijectivity hypothesis of `exists_matched_tubeNeck4D_disj`.
3. **Parallel Torus Flip Identity & Model-Quarter Transversality (`ParTorusTransverse`)**:
   - `directV4_parTorus_flipV1_eq`: proves `swarmParTorusMap false α ρ (torusThickMap θ φ (tgReflY2D sgnV1 v))
     = swarmParTorusMap (!sgnV1) α ρ (torusThickMap θ φ v)` for `‖θ‖ = 1, ‖φ‖ = 1, |v 0| < 2, |v 1| < 2`.
   - `directV4_parTorus_transverse_own_whitney`: proves transversality of `(Qv.Q.S.whitney l).core`
     and `swarmLiftParTorus Qv hLift l false α ρ ∘ torusChordMap (·, 0)` at `z_of α`, plus
     punctured-chord disjointness from `Set.range (Qv.Q.S.whitney l).core`.
4. **Explicit 3-Chart Radial Collar Gluing of `exists_matched_tubeNeck4D_disj` onto `swarmLiftParTorus`
   (`TubeParTorusCollarGlue`)**:
   - `directV4_glue_tube_onto_parTorus`: glues a scaled tube neck `(u, v) ↦ E (φ_euc (tubeNeck4D 1 1 wScale (u, (ρ_k / ρ_i) • v)))`
     smoothly onto `T := swarmLiftParTorus Qv hLift l (!sgnV1) α ρ_par` across a 3-open-set cover
     of `modelPuncturedTorus4D`, preserving `basisA`/`basisB` identically (so they match
     `SmoothCap4D.swarmParSubCap (!sgnV1)` verbatim!), certifying `htor_open/cd/bij/dom/inj`,
     `hseam_glue`, `hseam_open`, and exact image containment in `TubeNeck ∪ T_out`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Multi-Arc Smooth 2D Strip Routing in `ball (0 : Euc 2) R` -/

section MultiArc2D

private def directV4StripAffToStd (y_arc : ℝ) (s : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![-(1 / 4 : ℝ) + (1 / 2 : ℝ) * s 0, y_arc + s 1]

private def directV4StripAffFromStd (y_arc : ℝ) (u : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![2 * (u 0 + 1 / 4), u 1 - y_arc]

private lemma contDiff_directV4StripAffToStd (y_arc : ℝ) :
    ContDiff ℝ ∞ (directV4StripAffToStd y_arc) := by
  unfold directV4StripAffToStd
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
  · exact contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff

private lemma contDiff_directV4StripAffFromStd (y_arc : ℝ) :
    ContDiff ℝ ∞ (directV4StripAffFromStd y_arc) := by
  unfold directV4StripAffFromStd
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.add contDiff_const)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const

private def directV4StripAffHomeo (y_arc : ℝ) : Euc 2 ≃ₜ Euc 2 where
  toFun := directV4StripAffToStd y_arc
  invFun := directV4StripAffFromStd y_arc
  left_inv := fun s => by ext i; fin_cases i <;> simp [directV4StripAffToStd, directV4StripAffFromStd]
  right_inv := fun u => by ext i; fin_cases i <;> simp [directV4StripAffToStd, directV4StripAffFromStd]
  continuous_toFun := (contDiff_directV4StripAffToStd y_arc).continuous
  continuous_invFun := (contDiff_directV4StripAffFromStd y_arc).continuous

private def directV4ScaleHomeo2D {R : ℝ} (hR : 0 < R) : Euc 2 ≃ₜ Euc 2 where
  toFun := fun u => R • u
  invFun := fun u => R⁻¹ • u
  left_inv := fun u => by dsimp only; rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  right_inv := fun u => by dsimp only; rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  continuous_toFun := continuous_id.const_smul R
  continuous_invFun := continuous_id.const_smul R⁻¹

/-- Step lemma: route `m` pairwise disjoint smooth 2D strips in `OpenD2` by induction on `m`,
placing every strip box `[-ε, 1+ε] × [-ε, ε]` strictly inside the **open interior** of its
compact `EmbeddedDisc2D` envelope! -/
private theorem directV4_exists_disjoint_2d_strips_openD2 :
    ∀ (m : ℕ) (a b : Fin m → Euc 2) {Z : Set (Euc 2)},
      Z.Finite →
      (∀ i, a i ∈ OpenD2 ∧ b i ∈ OpenD2) →
      (∀ i, a i ∉ Z ∧ b i ∉ Z) →
      (∀ i j, a i ≠ b j) →
      (∀ i j, i ≠ j → a i ≠ a j ∧ b i ≠ b j) →
      ∃ (Φ : Fin m → (Euc 2 ≃ₜ Euc 2)) (ε : ℝ) (D : Fin m → EmbeddedDisc2D),
        0 < ε ∧ ε ≤ 1 / 8 ∧
        (∀ i, ContDiff ℝ ∞ (Φ i)) ∧
        (∀ i, ContDiff ℝ ∞ (Φ i).symm) ∧
        (∀ i, Φ i (WithLp.toLp 2 ![0, 0]) = a i) ∧
        (∀ i, Φ i (WithLp.toLp 2 ![1, 0]) = b i) ∧
        (∀ i, (D i).disc ⊆ OpenD2) ∧
        (∀ i, Disjoint (D i).disc Z) ∧
        Pairwise (fun i j => Disjoint (D i).disc (D j).disc) ∧
        (∀ i (s : Euc 2), s 0 ∈ Set.Icc (-ε) (1 + ε) → |s 1| ≤ ε →
          Φ i s ∈ interior (D i).disc) := by
  intro m
  induction m with
  | zero =>
    intro a b Z _ _ _ _ _
    exact ⟨Fin.elim0, 1 / 8, Fin.elim0, by norm_num, le_rfl,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    intro a b Z hZ hab_open hab_Z hab_ne hab_inj
    let a' : Fin m → Euc 2 := fun i => a i.castSucc
    let b' : Fin m → Euc 2 := fun i => b i.castSucc
    let Z' : Set (Euc 2) := Z ∪ {a (Fin.last m), b (Fin.last m)}
    have hZ' : Z'.Finite := hZ.union ((Set.finite_singleton _).union (Set.finite_singleton _))
    have hab'_open : ∀ i : Fin m, a' i ∈ OpenD2 ∧ b' i ∈ OpenD2 := fun i => hab_open i.castSucc
    have hab'_Z : ∀ i : Fin m, a' i ∉ Z' ∧ b' i ∉ Z' := fun i => by
      have hne : i.castSucc ≠ Fin.last m := Fin.castSucc_ne_last i
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases h with hZ0 | hEq | hEq
        · exact (hab_Z i.castSucc).1 hZ0
        · exact (hab_inj _ _ hne).1 hEq
        · exact hab_ne i.castSucc (Fin.last m) hEq
      · rcases h with hZ0 | hEq | hEq
        · exact (hab_Z i.castSucc).2 hZ0
        · exact hab_ne (Fin.last m) i.castSucc hEq.symm
        · exact (hab_inj _ _ hne).2 hEq
    have hab'_ne : ∀ i j : Fin m, a' i ≠ b' j := fun i j => hab_ne i.castSucc j.castSucc
    have hab'_inj : ∀ i j : Fin m, i ≠ j → a' i ≠ a' j ∧ b' i ≠ b' j := fun i j hij =>
      hab_inj i.castSucc j.castSucc (fun h => hij (Fin.castSucc_inj.mp h))
    obtain ⟨Φ', ε', D', hε'0, hε'le, hΦ'_cd, hΦ'_inv, hΦ'_a, hΦ'_b, hD'_sub, hD'_Z', hD'_pw, hStrip'⟩ :=
      ih a' b' hZ' hab'_open hab'_Z hab'_ne hab'_inj
    have hD'_ab : ∀ i : Fin m, a (Fin.last m) ∉ (D' i).disc ∧ b (Fin.last m) ∉ (D' i).disc := fun i =>
      ⟨fun h => Set.disjoint_left.mp (hD'_Z' i) h (Or.inr (Or.inl rfl)),
       fun h => Set.disjoint_left.mp (hD'_Z' i) h (Or.inr (Or.inr rfl))⟩
    have hD'_Z : ∀ i : Fin m, Disjoint (D' i).disc Z := fun i =>
      (hD'_Z' i).mono_right subset_union_left
    obtain ⟨Ψ, y_arc, δ, hδ0, hΨ_cd, hΨinv_cd, _, hΨ_a, hΨ_b, hΨ_strip⟩ :=
      exists_arc_avoiding_disjoint_closedDiscs_openD2
        (a (Fin.last m)) (b (Fin.last m)) (hab_ne (Fin.last m) (Fin.last m))
        (hab_open (Fin.last m)).1 (hab_open (Fin.last m)).2 hZ
        (hab_Z (Fin.last m)).1 (hab_Z (Fin.last m)).2
        D' hD'_sub hD'_pw hD'_ab hD'_Z
    let a_ell : ℝ := 1 / 4 + δ
    let b_ell : ℝ := δ
    have ha_ell : 0 < a_ell := by dsimp only [a_ell]; linarith
    have hb_ell : 0 < b_ell := hδ0
    let c_ell : Euc 2 := WithLp.toLp 2 ![0, y_arc]
    let D_last : EmbeddedDisc2D :=
      EmbeddedDisc2D.ofGlobalDiffeoEllipse Ψ hΨ_cd hΨinv_cd c_ell ha_ell hb_ell
    have hDlast_box : ∀ u : Euc 2, u ∈ Metric.closedBall (0 : Euc 2) 1 →
        let w := c_ell + WithLp.toLp 2 ![a_ell * u 0, b_ell * u 1]
        |w 0| ≤ 1 / 4 + δ ∧ |w 1 - y_arc| ≤ δ := by
      intro u hu
      have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
      have hu0 : |u 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans hu1
      have hu1' : |u 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans hu1
      constructor
      · change |0 + a_ell * u 0| ≤ 1 / 4 + δ
        rw [zero_add, abs_mul, abs_of_pos ha_ell]
        exact mul_le_of_le_one_right ha_ell.le hu0
      · change |(y_arc + b_ell * u 1) - y_arc| ≤ δ
        rw [add_sub_cancel_left, abs_mul, abs_of_pos hb_ell]
        exact mul_le_of_le_one_right hb_ell.le hu1'
    have hDlast_sub : D_last.disc ⊆ OpenD2 := by
      rintro _ ⟨u, hu, rfl⟩
      have hb := hDlast_box u hu
      exact (hΨ_strip _ hb.1 hb.2).1
    have hDlast_Z : Disjoint D_last.disc Z := by
      rw [Set.disjoint_left]
      rintro _ ⟨u, hu, rfl⟩
      have hb := hDlast_box u hu
      exact (hΨ_strip _ hb.1 hb.2).2.1
    have hDlast_disj : ∀ i : Fin m, Disjoint D_last.disc (D' i).disc := fun i => by
      rw [Set.disjoint_left]
      rintro _ ⟨u, hu, rfl⟩
      have hb := hDlast_box u hu
      exact (hΨ_strip _ hb.1 hb.2).2.2 i
    let Φ_last : Euc 2 ≃ₜ Euc 2 := (directV4StripAffHomeo y_arc).trans Ψ
    have hΦlast_cd : ContDiff ℝ ∞ Φ_last := hΨ_cd.comp (contDiff_directV4StripAffToStd y_arc)
    have hΦlast_inv : ContDiff ℝ ∞ Φ_last.symm := (contDiff_directV4StripAffFromStd y_arc).comp hΨinv_cd
    have hΦlast_a : Φ_last (WithLp.toLp 2 ![0, 0]) = a (Fin.last m) := by
      change Ψ (directV4StripAffToStd y_arc (WithLp.toLp 2 ![0, 0])) = a (Fin.last m)
      have h1 : directV4StripAffToStd y_arc (WithLp.toLp 2 ![0, 0]) = WithLp.toLp 2 ![-(1 / 4 : ℝ), y_arc] := by
        ext i; fin_cases i <;> simp [directV4StripAffToStd]
      rw [h1, hΨ_a]
    have hΦlast_b : Φ_last (WithLp.toLp 2 ![1, 0]) = b (Fin.last m) := by
      change Ψ (directV4StripAffToStd y_arc (WithLp.toLp 2 ![1, 0])) = b (Fin.last m)
      have h1 : directV4StripAffToStd y_arc (WithLp.toLp 2 ![1, 0]) = WithLp.toLp 2 ![(1 / 4 : ℝ), y_arc] := by
        ext i; fin_cases i <;> simp [directV4StripAffToStd]; ring
      rw [h1, hΨ_b]
    -- Tight explicit `ε_last` guaranteeing `u0^2 + u1^2 < 1` strictly (so `Φ_last s ∈ interior D_last.disc`)!
    let ε_last : ℝ := min (δ / 4) (δ ^ 2 / (8 * a_ell))
    have hεlast0 : 0 < ε_last := lt_min (by positivity) (by positivity)
    let ε : ℝ := min ε' ε_last
    have hε0 : 0 < ε := lt_min hε'0 hεlast0
    have hεle : ε ≤ 1 / 8 := (min_le_left _ _).trans hε'le
    have hDlast_open_sub : D_last.φ '' OpenD2 ⊆ interior D_last.disc := by
      have hopen : IsOpen (D_last.φ '' OpenD2) := by
        have hEq : D_last.φ '' OpenD2 =
            (fun y : Euc 2 => WithLp.toLp 2 ![((Ψ.symm y - c_ell) 0) / a_ell,
              ((Ψ.symm y - c_ell) 1) / b_ell]) ⁻¹' OpenD2 := by
          ext y; simp only [Set.mem_image, Set.mem_preimage]
          constructor
          · rintro ⟨u, hu, rfl⟩
            have hinv : WithLp.toLp 2 ![((Ψ.symm (D_last.φ u) - c_ell) 0) / a_ell,
                ((Ψ.symm (D_last.φ u) - c_ell) 1) / b_ell] = u := by
              change WithLp.toLp 2 ![((Ψ.symm (Ψ (c_ell + WithLp.toLp 2 ![a_ell * u 0, b_ell * u 1])) - c_ell) 0) / a_ell,
                ((Ψ.symm (Ψ (c_ell + WithLp.toLp 2 ![a_ell * u 0, b_ell * u 1])) - c_ell) 1) / b_ell] = u
              rw [Ψ.symm_apply_apply, add_sub_cancel_left]
              ext i; fin_cases i <;> simp [mul_div_cancel_left₀ _ ha_ell.ne', mul_div_cancel_left₀ _ hb_ell.ne']
            rwa [hinv]
          · intro hy
            refine ⟨WithLp.toLp 2 ![((Ψ.symm y - c_ell) 0) / a_ell, ((Ψ.symm y - c_ell) 1) / b_ell], hy, ?_⟩
            change Ψ (c_ell + WithLp.toLp 2 ![a_ell * (((Ψ.symm y - c_ell) 0) / a_ell),
              b_ell * (((Ψ.symm y - c_ell) 1) / b_ell)]) = y
            have hadd : c_ell + WithLp.toLp 2 ![a_ell * (((Ψ.symm y - c_ell) 0) / a_ell),
                b_ell * (((Ψ.symm y - c_ell) 1) / b_ell)] = Ψ.symm y := by
              ext i; fin_cases i <;>
                simp [mul_div_cancel₀ _ ha_ell.ne', mul_div_cancel₀ _ hb_ell.ne']
            rw [hadd, Ψ.apply_symm_apply]
        rw [hEq]
        have hcont : Continuous (fun y : Euc 2 => WithLp.toLp 2 ![((Ψ.symm y - c_ell) 0) / a_ell,
            ((Ψ.symm y - c_ell) 1) / b_ell]) :=
          (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
            fin_cases i
            · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
                (Ψ.symm.continuous.sub continuous_const)).div_const a_ell
            · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
                (Ψ.symm.continuous.sub continuous_const)).div_const b_ell)
        exact Metric.isOpen_ball.preimage hcont
      exact interior_maximal (Set.image_mono Metric.ball_subset_closedBall) hopen
    have hStrip_last : ∀ s : Euc 2, s 0 ∈ Set.Icc (-ε) (1 + ε) → |s 1| ≤ ε →
        Φ_last s ∈ interior D_last.disc := by
      intro s hs0 hs1
      have hε_le_d : ε ≤ δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
      have hε_le_sq : ε ≤ δ ^ 2 / (8 * a_ell) := (min_le_right _ _).trans (min_le_right _ _)
      let w0 : ℝ := -(1 / 4 : ℝ) + (1 / 2 : ℝ) * s 0
      let u0 : ℝ := w0 / a_ell
      let u1 : ℝ := s 1 / b_ell
      let u : Euc 2 := WithLp.toLp 2 ![u0, u1]
      have hw0_abs : |w0| ≤ 1 / 4 + δ / 8 := by
        rw [abs_le]
        dsimp only [w0]
        constructor <;> linarith [hs0.1, hs0.2]
      have hu0_sq : u0 ^ 2 ≤ 1 - 3 * δ / (4 * a_ell) := by
        have h1 : 0 ≤ a_ell - |w0| := by dsimp only [a_ell]; linarith
        have h2 : 3 * δ / 4 ≤ a_ell - |w0| := by dsimp only [a_ell]; linarith
        have h3 : a_ell ≤ a_ell + |w0| := by linarith [abs_nonneg w0]
        have hmul : (3 * δ / 4) * a_ell ≤ (a_ell - |w0|) * (a_ell + |w0|) :=
          mul_le_mul h2 h3 ha_ell.le (by linarith)
        have hdiff : (a_ell - |w0|) * (a_ell + |w0|) = a_ell ^ 2 - w0 ^ 2 := by
          have : |w0| ^ 2 = w0 ^ 2 := sq_abs w0; nlinarith
        rw [hdiff] at hmul
        have hdiv : w0 ^ 2 / a_ell ^ 2 ≤ 1 - 3 * δ / (4 * a_ell) := by
          rw [div_le_iff₀ (sq_pos_of_pos ha_ell)]
          have : (1 - 3 * δ / (4 * a_ell)) * a_ell ^ 2 = a_ell ^ 2 - (3 * δ / 4) * a_ell := by
            field_simp [ha_ell.ne']
          linarith
        simpa only [u0, div_pow] using hdiv
      have hu1_sq : u1 ^ 2 ≤ δ / (64 * a_ell) := by
        have habs : |u1| ≤ δ / (8 * a_ell) := by
          dsimp only [u1, b_ell]
          rw [abs_div, abs_of_pos hδ0]
          calc |s 1| / δ ≤ ε / δ := div_le_div_of_nonneg_right hs1 hδ0.le
            _ ≤ (δ ^ 2 / (8 * a_ell)) / δ := div_le_div_of_nonneg_right hε_le_sq hδ0.le
            _ = δ / (8 * a_ell) := by field_simp [hδ0.ne', ha_ell.ne']
        have hsq1 : u1 ^ 2 ≤ (δ / (8 * a_ell)) ^ 2 := by
          rw [← sq_abs u1]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        have hda : δ / a_ell ≤ 1 := (div_le_one ha_ell).mpr (by dsimp only [a_ell]; linarith)
        have hsq2 : (δ / (8 * a_ell)) ^ 2 ≤ δ / (64 * a_ell) := by
          have : (δ / (8 * a_ell)) ^ 2 = (δ / a_ell) * (δ / (64 * a_ell)) := by
            field_simp [ha_ell.ne']; ring
          rw [this]
          exact mul_le_of_le_one_left (by positivity) hda
        exact hsq1.trans hsq2
      have hu_open : u ∈ OpenD2 := by
        rw [mem_ball_zero_iff]
        have hnsq : ‖u‖ ^ 2 = u0 ^ 2 + u1 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [u, Real.norm_eq_abs, sq_abs]
        have hlt1 : u0 ^ 2 + u1 ^ 2 < 1 := by
          have hpos : 0 < δ / a_ell := div_pos hδ0 ha_ell
          have hcomb : 3 * δ / (4 * a_ell) - δ / (64 * a_ell) = 47 / 64 * (δ / a_ell) := by
            field_simp [ha_ell.ne']; ring
          linarith
        nlinarith [norm_nonneg u]
      have hEq : Φ_last s = D_last.φ u := by
        change Ψ (directV4StripAffToStd y_arc s) = Ψ (c_ell + WithLp.toLp 2 ![a_ell * u 0, b_ell * u 1])
        congr 1
        ext i; fin_cases i
        · simp [directV4StripAffToStd, c_ell, u, u0, w0, mul_div_cancel₀ _ ha_ell.ne']
        · simp [directV4StripAffToStd, c_ell, u, u1, mul_div_cancel₀ _ hb_ell.ne']
      rw [hEq]
      exact hDlast_open_sub ⟨u, hu_open, rfl⟩
    let Φ_all : Fin (m + 1) → (Euc 2 ≃ₜ Euc 2) := Fin.snoc Φ' Φ_last
    let D_all : Fin (m + 1) → EmbeddedDisc2D := Fin.snoc D' D_last
    refine ⟨Φ_all, ε, D_all, hε0, hεle, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [Φ_all] using hΦlast_cd
      · simpa [Φ_all] using hΦ'_cd j
    · intro i; refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [Φ_all] using hΦlast_inv
      · simpa [Φ_all] using hΦ'_inv j
    · intro i; refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [Φ_all] using hΦlast_a
      · simpa [Φ_all] using hΦ'_a j
    · intro i; refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [Φ_all] using hΦlast_b
      · simpa [Φ_all] using hΦ'_b j
    · intro i; refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [D_all] using hDlast_sub
      · simpa [D_all] using hD'_sub j
    · intro i; refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [D_all] using hDlast_Z
      · simpa [D_all] using hD'_Z j
    · intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;> intro hij
      · exact (hij rfl).elim
      · simpa [D_all] using hDlast_disj j'
      · simpa [D_all] using (hDlast_disj i').symm
      · have hij' : i' ≠ j' := fun h => hij (by rw [h])
        simpa [D_all] using hD'_pw hij'
    · intro i s hs0 hs1
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [Φ_all, D_all] using hStrip_last s hs0 hs1
      · have hle : ε ≤ ε' := min_le_left _ _
        simpa [Φ_all, D_all] using hStrip' j s ⟨by linarith [hs0.1], by linarith [hs0.2]⟩ (hs1.trans hle)

/-- **Multi-Arc 2D Strip Routing in `ball (0 : Euc 2) R`**:
Routes `m` pairwise disjoint smooth 2D tubular strips `Φ i : Euc 2 ≃ₜ Euc 2` inside `ball 0 R`
connecting `a i` to `b i` while avoiding a finite forbidden set `Z`, with compact pairwise disjoint
discs `D i ⊆ ball 0 R` containing `Φ i '' ([-ε, 1+ε] × [-ε, ε])` strictly inside `interior (D i)`! -/
theorem directV4_exists_disjoint_2d_strips_in_ball
    {R : ℝ} (hR : 0 < R) (m : ℕ) (a b : Fin m → Euc 2) {Z : Set (Euc 2)}
    (hZ : Z.Finite)
    (hab_ball : ∀ i, a i ∈ Metric.ball (0 : Euc 2) R ∧ b i ∈ Metric.ball (0 : Euc 2) R)
    (hab_Z : ∀ i, a i ∉ Z ∧ b i ∉ Z)
    (hab_ne : ∀ i j, a i ≠ b j)
    (hab_inj : ∀ i j, i ≠ j → a i ≠ a j ∧ b i ≠ b j) :
    ∃ (Φ : Fin m → (Euc 2 ≃ₜ Euc 2)) (ε : ℝ) (D : Fin m → Set (Euc 2)),
      0 < ε ∧ ε ≤ 1 / 8 ∧
      (∀ i, ContDiff ℝ ∞ (Φ i)) ∧
      (∀ i, ContDiff ℝ ∞ (Φ i).symm) ∧
      (∀ i, Φ i (WithLp.toLp 2 ![0, 0]) = a i) ∧
      (∀ i, Φ i (WithLp.toLp 2 ![1, 0]) = b i) ∧
      (∀ i, IsCompact (D i)) ∧
      (∀ i, D i ⊆ Metric.ball (0 : Euc 2) R) ∧
      (∀ i, Disjoint (D i) Z) ∧
      Pairwise (fun i j => Disjoint (D i) (D j)) ∧
      (∀ i (s : Euc 2), s 0 ∈ Set.Icc (-ε) (1 + ε) → |s 1| ≤ ε →
        Φ i s ∈ interior (D i)) := by
  let S := directV4ScaleHomeo2D hR
  have hS_cd : ContDiff ℝ ∞ S := contDiff_id.const_smul R
  have hSinv_cd : ContDiff ℝ ∞ S.symm := contDiff_id.const_smul R⁻¹
  let a0 : Fin m → Euc 2 := fun i => S.symm (a i)
  let b0 : Fin m → Euc 2 := fun i => S.symm (b i)
  let Z0 : Set (Euc 2) := S.symm '' Z
  have hZ0 : Z0.Finite := hZ.image _
  have hab0_open : ∀ i, a0 i ∈ OpenD2 ∧ b0 i ∈ OpenD2 := fun i => by
    constructor
    · rw [mem_ball_zero_iff]
      change ‖R⁻¹ • a i‖ < 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_lt_iff₀ hR, mul_one]
      exact mem_ball_zero_iff.mp (hab_ball i).1
    · rw [mem_ball_zero_iff]
      change ‖R⁻¹ • b i‖ < 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_lt_iff₀ hR, mul_one]
      exact mem_ball_zero_iff.mp (hab_ball i).2
  have hab0_Z : ∀ i, a0 i ∉ Z0 ∧ b0 i ∉ Z0 := fun i =>
    ⟨fun ⟨z, hz, hEq⟩ => (hab_Z i).1 (S.symm.injective hEq ▸ hz),
     fun ⟨z, hz, hEq⟩ => (hab_Z i).2 (S.symm.injective hEq ▸ hz)⟩
  have hab0_ne : ∀ i j, a0 i ≠ b0 j := fun i j h => hab_ne i j (S.symm.injective h)
  have hab0_inj : ∀ i j, i ≠ j → a0 i ≠ a0 j ∧ b0 i ≠ b0 j := fun i j hij =>
    ⟨fun h => (hab_inj i j hij).1 (S.symm.injective h),
     fun h => (hab_inj i j hij).2 (S.symm.injective h)⟩
  obtain ⟨Φ0, ε, D0, hε0, hεle, hΦ0_cd, hΦ0_inv, hΦ0_a, hΦ0_b, hD0_sub, hD0_Z, hD0_pw, hStrip0⟩ :=
    directV4_exists_disjoint_2d_strips_openD2 m a0 b0 hZ0 hab0_open hab0_Z hab0_ne hab0_inj
  refine ⟨fun i => (Φ0 i).trans S, ε, fun i => S '' (D0 i).disc, hε0, hεle,
    fun i => hS_cd.comp (hΦ0_cd i), fun i => (hΦ0_inv i).comp hSinv_cd,
    fun i => by change S (Φ0 i (WithLp.toLp 2 ![0, 0])) = a i; rw [hΦ0_a i]; exact S.apply_symm_apply _,
    fun i => by change S (Φ0 i (WithLp.toLp 2 ![1, 0])) = b i; rw [hΦ0_b i]; exact S.apply_symm_apply _,
    fun i => ((isCompact_closedBall (0 : Euc 2) 1).image_of_continuousOn
      ((D0 i).cd_φ.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num)))).image S.continuous,
    fun i => by
      rintro _ ⟨u, hu, rfl⟩
      rw [mem_ball_zero_iff]
      change ‖R • u‖ < R
      rw [norm_smul, Real.norm_of_nonneg hR.le]
      have h1 : ‖u‖ < 1 := mem_ball_zero_iff.mp (hD0_sub i hu)
      nlinarith,
    fun i => by
      rw [Set.disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ hz
      exact Set.disjoint_left.mp (hD0_Z i) hu ⟨S u, hz, S.symm_apply_apply u⟩,
    fun i j hij => Set.disjoint_image_of_injective S.injective (hD0_pw hij),
    fun i s hs0 hs1 => by
      have hmem : Φ0 i s ∈ interior (D0 i).disc := hStrip0 i s hs0 hs1
      have hEq : interior (S '' (D0 i).disc) = S '' interior (D0 i).disc := S.image_interior _ |>.symm
      rw [hEq]
      exact ⟨Φ0 i s, hmem, rfl⟩⟩

end MultiArc2D

/-! ## Section 2: Central Whitney Outer-Collar Clearance & Transversality Extraction -/

section CentralCollarClear

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- **Unconditional Central Whitney Core Collar Clearance**:
For EVERY label `l` and EVERY `x : ClosedD2` with `‖(x : Euc 2)‖ < 1 / 2`, the Whitney core point
`(Qv.Q.S.whitney l).core x` avoids EVERY outer collar `Set.range (Qv.Q.S.outerCollar m).collarMap`
(both own `m = l` AND foreign `m ≠ l`)! -/
theorem directV4_whitney_central_avoids_all_collars
    (Qv : P1APreparedStage3Output_v4 η P) (l : Qv.Q.S.κ)
    (x : ClosedD2) (hx : ‖(x : Euc 2)‖ < 1 / 2) (m : Qv.Q.S.κ) :
    (Qv.Q.S.whitney l).core x ∉ Set.range (Qv.Q.S.outerCollar m).collarMap := by
  by_cases hlm : l = m
  · subst hlm
    rintro ⟨p, hp_eq⟩
    by_cases hp : (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖
    · exact Qv.Q.central_core_clear l x (hx.trans (by norm_num)) ⟨p, hp, hp_eq⟩
    · push Not at hp
      rw [Qv.Q.inner_match l p hp.le] at hp_eq
      let q : StandardHandle := preparedInnerHandle p hp.le
      have hq_norm : (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖ := by
        change (1 / 2 : ℝ) ≤ ‖(2 : ℝ) • (p.1.1 : Euc 2)‖
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have hp4 : (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := p.2
        linarith
      have hq_band : Qv.Q.bandStart l ≤ ‖(q.1 : Euc 2)‖ :=
        (Qv.Q.bandStart_lt_half l).le.trans hq_norm
      have hxq_ne : x ≠ q.1 := fun h => by rw [h] at hx; linarith
      by_cases hq2 : (q.2 : Euc 2) = 0
      · have hcore : (Qv.Q.S.whitney l).core q.1 = (Qv.Q.S.whitney l).core x := by
          have hq0 : q = (q.1, ⟨0, mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext hq2)
          rw [← hp_eq]
          change (Qv.Q.S.whitney l).framing (q.1, ⟨0, mem_closedBall_self zero_le_one⟩) =
            (Qv.Q.S.whitney l).framing q
          rw [← hq0]
        have hbad : q.1 ∈ Qv.Q.whitneyBad l :=
          ⟨l, x, fun h => hxq_ne (congrArg Prod.snd h).symm, hcore⟩
        have hlt := Qv.badCentral l q.1 hbad
        linarith
      · have heq := Qv.Q.band_regular_injective l q (x, ⟨0, mem_closedBall_self zero_le_one⟩)
          (Or.inr hq_band) (Or.inl rfl) (Or.inl hq2) hp_eq
        exact hxq_ne (congrArg Prod.fst heq).symm
  · exact fun h => Set.disjoint_left.mp (Qv.Q.foreign_core_clear l m hlm) ⟨x, rfl⟩ h

omit [SecondCountableTopology M] in
/-- Converts manifold transversality of two 2D sheets (`E (0, ·)` vs `G (·, 0)`) inside a local 4D
chart `E : Ω → M` into `Function.Bijective (euc4FstCLM ∘ fderiv ℝ H 0 ∘ ι₁)` for
`H = E_inv ∘ G` (the exact `hAs_bij`/`hAe_bij` hypothesis of `exists_matched_tubeNeck4D_disj`)! -/
theorem directV4_transverse_to_fst_bij
    {E : Euc4 → M} {E_inv : M → Euc4} {Ω : Set Euc4} {V : Set M}
    (hΩ_open : IsOpen Ω) (hV_open : IsOpen V)
    {s₀ : Euc 2} (hs₀ : euc2ProdToEuc4 (0, s₀) ∈ Ω)
    (hE_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E Ω)
    (hE_maps : MapsTo E Ω V)
    (hEinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_inv V)
    (hleft : ∀ z ∈ Ω, E_inv (E z) = z)
    (_hright : ∀ y ∈ V, E (E_inv y) = y)
    {G : Euc4 → M} {r_H : ℝ} (hrH : 0 < r_H)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G (Metric.ball (0 : Euc4) r_H))
    (_hG_maps : MapsTo G (Metric.ball (0 : Euc4) r_H) V)
    (hG0 : G 0 = E (euc2ProdToEuc4 (0, s₀)))
    (htr : IsManifoldTransverseAt 4
      (fun s : Euc 2 => E (euc2ProdToEuc4 (0, s)))
      (fun u : Euc 2 => G (euc2ProdToEuc4 (u, 0))) s₀ 0) :
    let H : Euc4 → Euc4 := fun z => E_inv (G z) - euc2ProdToEuc4 (0, s₀)
    Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))) := by
  intro H
  let ι₁ : Euc 2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
  let ι₂ : Euc 2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))
  let y₀ : M := E (euc2ProdToEuc4 (0, s₀))
  let e := chartAt Euc4 y₀
  have hy₀_src : y₀ ∈ e.source := mem_chart_source Euc4 y₀
  have hy₀_V : y₀ ∈ V := hE_maps hs₀
  let α : Euc 2 → M := fun s => E (euc2ProdToEuc4 (0, s))
  let β : Euc 2 → M := fun u => G (euc2ProdToEuc4 (u, 0))
  have h0_eq : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = (0 : Euc4) := by
    ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  have hα_cd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α s₀ :=
    (hE_cd.contMDiffAt (hΩ_open.mem_nhds hs₀)).comp s₀ ι₂.contDiff.contMDiff.contMDiffAt
  have hβ_cd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ β 0 :=
    (hG_cd.contMDiffAt (Metric.isOpen_ball.mem_nhds (by rw [h0_eq]; exact Metric.mem_ball_self hrH))).comp (0 : Euc 2)
      ι₁.contDiff.contMDiff.contMDiffAt
  have hβ0_eq : β 0 = y₀ := by
    change G (euc2ProdToEuc4 (0, 0)) = y₀
    rw [h0_eq, hG0]
  have htr_e := (isManifoldTransverseAt_iff_chart hα_cd hβ_cd
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) y₀)
    hy₀_src (by rw [hβ0_eq]; exact hy₀_src)).mp htr
    (by simp only [Function.comp_apply, hβ0_eq]; rfl)
  -- Local chart coordinate map `Φ := E_inv ∘ e.symm : Euc4 → Euc4` near `e y₀`:
  let Φ : Euc4 → Euc4 := fun w => E_inv (e.symm w)
  have hΦ_cd : ContDiffAt ℝ ∞ Φ (e y₀) :=
    contMDiffAt_iff_contDiffAt.mp
      ((hEinv_cd.contMDiffAt (hV_open.mem_nhds (by rw [e.left_inv hy₀_src]; exact hy₀_V))).comp (e y₀)
        ((contMDiffOn_symm_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) y₀)).contMDiffAt
          (e.open_target.mem_nhds (e.map_source hy₀_src))))
  -- Show `Φ` is a local diffeomorphism (in particular `fderiv ℝ Φ (e y₀)` is surjective!):
  have hΦ_surj : Function.Surjective (fderiv ℝ Φ (e y₀)) := by
    let Ψ : Euc4 → Euc4 := fun z => e (E z)
    have hΨ_cd : ContDiffAt ℝ ∞ Ψ (euc2ProdToEuc4 (0, s₀)) :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) y₀)).contMDiffAt
          (e.open_source.mem_nhds hy₀_src)).comp _ (hE_cd.contMDiffAt (hΩ_open.mem_nhds hs₀)))
    have hcomp_ev : (Φ ∘ Ψ) =ᶠ[𝓝 (euc2ProdToEuc4 (0, s₀))] id := by
      have h1 : E ⁻¹' e.source ∈ 𝓝 (euc2ProdToEuc4 (0, s₀)) :=
        (hE_cd.continuousOn.continuousAt (hΩ_open.mem_nhds hs₀)).preimage_mem_nhds
          (e.open_source.mem_nhds hy₀_src)
      filter_upwards [hΩ_open.mem_nhds hs₀, h1] with z hzΩ hze
      simp only [Function.comp_apply, Φ, Ψ, id_eq]
      rw [e.left_inv hze, hleft z hzΩ]
    have hfd_comp : (fderiv ℝ Φ (e y₀)).comp (fderiv ℝ Ψ (euc2ProdToEuc4 (0, s₀))) =
        ContinuousLinearMap.id ℝ Euc4 := by
      have hΨ0 : Ψ (euc2ProdToEuc4 (0, s₀)) = e y₀ := rfl
      rw [← hΨ0, ← fderiv_comp _ (by rw [hΨ0]; exact hΦ_cd.differentiableAt (by simp))
        (hΨ_cd.differentiableAt (by simp)), hcomp_ev.fderiv_eq, fderiv_id]
    intro w
    refine ⟨fderiv ℝ Ψ (euc2ProdToEuc4 (0, s₀)) w, ?_⟩
    have h := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w) hfd_comp
    simpa [ContinuousLinearMap.comp_apply] using h
  -- `euc4FstCLM ∘ Φ ∘ (e ∘ α) = 0` near `s₀`:
  have hα_zero : ∀ v : Euc 2, euc4FstCLM (fderiv ℝ Φ (e y₀) (fderiv ℝ (e ∘ α) s₀ v)) = 0 := by
    have hev : (euc4FstCLM ∘ Φ ∘ (e ∘ α)) =ᶠ[𝓝 s₀] (fun _ => (0 : Euc 2)) := by
      have h1 : α ⁻¹' e.source ∈ 𝓝 s₀ :=
        hα_cd.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hy₀_src)
      have h2 : ι₂ ⁻¹' Ω ∈ 𝓝 s₀ := ι₂.continuous.continuousAt.preimage_mem_nhds (hΩ_open.mem_nhds hs₀)
      filter_upwards [h1, h2] with s hs1 hs2
      change euc4FstCLM (E_inv (e.symm (e (E (ι₂ s))))) = 0
      rw [e.left_inv (show E (ι₂ s) ∈ e.source from hs1), hleft _ hs2]
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, s))).1 = 0
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hα_diff : DifferentiableAt ℝ (e ∘ α) s₀ :=
      (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) y₀)).contMDiffAt
        (e.open_source.mem_nhds hy₀_src)).comp s₀ hα_cd)).differentiableAt (by simp)
    have hfd : HasFDerivAt (euc4FstCLM ∘ Φ ∘ (e ∘ α))
        (euc4FstCLM.comp ((fderiv ℝ Φ (e y₀)).comp (fderiv ℝ (e ∘ α) s₀))) s₀ :=
      euc4FstCLM.hasFDerivAt.comp s₀
        ((hΦ_cd.differentiableAt (by simp)).hasFDerivAt.comp s₀ hα_diff.hasFDerivAt)
    have huniq := hfd.unique ((hasFDerivAt_const (0 : Euc 2) s₀).congr_of_eventuallyEq hev)
    intro v
    exact congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v) huniq
  -- `Φ ∘ (e ∘ β) = H ∘ ι₁ + (0, s₀)` near `0`:
  have hβ_eq : ∀ u : Euc 2, fderiv ℝ Φ (e y₀) (fderiv ℝ (e ∘ β) 0 u) = fderiv ℝ H 0 (ι₁ u) := by
    have hι₁_0 : ι₁ 0 = 0 := map_zero ι₁
    have hβ0_y : β 0 = y₀ := by change G (ι₁ 0) = y₀; rw [hι₁_0, hG0]
    have hev : (Φ ∘ (e ∘ β)) =ᶠ[𝓝 (0 : Euc 2)] (fun u => H (ι₁ u) + euc2ProdToEuc4 (0, s₀)) := by
      have h1 : β ⁻¹' e.source ∈ 𝓝 (0 : Euc 2) :=
        hβ_cd.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (hβ0_y ▸ hy₀_src))
      filter_upwards [h1] with u hu
      simp only [Function.comp_apply, Φ, β, H, ι₁, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply]
      rw [e.left_inv hu, sub_add_cancel]
      rfl
    have hβ_diff : DifferentiableAt ℝ (e ∘ β) 0 :=
      (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) y₀)).contMDiffAt
        (e.open_source.mem_nhds (hβ0_y ▸ hy₀_src))).comp (0 : Euc 2) hβ_cd)).differentiableAt (by simp)
    have hH_cd : ContDiffAt ℝ ∞ H 0 := by
      have hEG : ContDiffAt ℝ ∞ (E_inv ∘ G) 0 :=
        contMDiffAt_iff_contDiffAt.mp
          ((hEinv_cd.contMDiffAt (hV_open.mem_nhds (by rw [hG0]; exact hy₀_V))).comp (0 : Euc4)
            (hG_cd.contMDiffAt (Metric.isOpen_ball.mem_nhds (by simpa using hrH))))
      exact hEG.sub contDiffAt_const
    have hfd1 : HasFDerivAt (Φ ∘ (e ∘ β)) ((fderiv ℝ Φ (e y₀)).comp (fderiv ℝ (e ∘ β) 0)) 0 := by
      have hβ0 : (e ∘ β) 0 = e y₀ := congrArg e hβ0_y
      have hΦ_at : HasFDerivAt Φ (fderiv ℝ Φ (e y₀)) ((e ∘ β) 0) := by
        rw [hβ0]; exact (hΦ_cd.differentiableAt (by simp)).hasFDerivAt
      exact hΦ_at.comp (0 : Euc 2) hβ_diff.hasFDerivAt
    have hfd2 : HasFDerivAt (fun u => H (ι₁ u) + euc2ProdToEuc4 (0, s₀))
        ((fderiv ℝ H 0).comp ι₁) 0 := by
      have hH_at : HasFDerivAt H (fderiv ℝ H 0) (ι₁ 0) := by
        rw [hι₁_0]; exact (hH_cd.differentiableAt (by simp)).hasFDerivAt
      have h := (hH_at.comp (0 : Euc 2) ι₁.hasFDerivAt).add_const (euc2ProdToEuc4 (0, s₀))
      simpa using h
    have huniq := hfd1.unique (hfd2.congr_of_eventuallyEq hev)
    intro u
    exact congrArg (fun L : Euc 2 →L[ℝ] Euc4 => L u) huniq
  -- Prove surjectivity of `euc4FstCLM ∘ fderiv H 0 ∘ ι₁`!
  have hsurj : Function.Surjective (euc4FstCLM.comp ((fderiv ℝ H 0).comp ι₁)) := by
    intro w
    obtain ⟨z, hz⟩ := hΦ_surj (euc2ProdToEuc4 (w, 0))
    have hmem : z ∈ LinearMap.range (fderiv ℝ (e ∘ α) s₀).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (e ∘ β) 0).toLinearMap := by rw [htr_e]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨a, ⟨v, rfl⟩, b, ⟨u, rfl⟩, hab⟩
    refine ⟨u, ?_⟩
    have h1 := congrArg (fun x : Euc4 => euc4FstCLM (fderiv ℝ Φ (e y₀) x)) hab
    rw [map_add, map_add, hz] at h1
    change euc4FstCLM (fderiv ℝ Φ (e y₀) (fderiv ℝ (e ∘ α) s₀ v)) +
      euc4FstCLM (fderiv ℝ Φ (e y₀) (fderiv ℝ (e ∘ β) 0 u)) =
      euc4FstCLM (euc2ProdToEuc4 (w, 0)) at h1
    rw [hα_zero v, zero_add, hβ_eq u] at h1
    change euc4FstCLM (fderiv ℝ H 0 (ι₁ u)) = w
    rw [h1]
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (w, 0))).1 = w
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩

end CentralCollarClear

/-! ## Section 3: Parallel Torus Flip Identity & Model-Quarter Transversality -/

section ParTorusTransverse

/-- Exact `tgReflY2D` ↔ `swarmParFlipV1` sign identity! -/
lemma directV4_tgReflY2D_eq_swarmParFlipV1 (sgnV1 : Bool) (v : Euc 2) :
    tgReflY2D sgnV1 v = swarmParFlipV1 (!sgnV1) v := by
  cases sgnV1 <;> (ext i; fin_cases i <;> simp [tgReflY2D, swarmParFlipV1])

/-- **Exact `v`-Reflection Identity for `swarmParTorusMap`**:
Composing `swarmParTorusMap false α ρ` with `tgReflY2D sgnV1` on the normal coordinate equals
`swarmParTorusMap (!sgnV1) α ρ` IDENTICALLY on the open box `|v 0| < 2, |v 1| < 2`! -/
lemma directV4_parTorus_flipV1_eq (sgnV1 : Bool) (α ρ : ℝ)
    {θ φ v : Euc 2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1)
    (hv0 : |v 0| < 2) (hv1 : |v 1| < 2) :
    swarmParTorusMap false α ρ (torusThickMap θ φ (tgReflY2D sgnV1 v)) =
      swarmParTorusMap (!sgnV1) α ρ (torusThickMap θ φ v) := by
  have hv0' : |(tgReflY2D sgnV1 v) 0| < 2 := by simpa [tgReflY2D] using hv0
  have hv1' : |(tgReflY2D sgnV1 v) 1| < 2 := by
    cases sgnV1 <;> simpa [tgReflY2D] using hv1
  obtain ⟨h1, h2, h3, _⟩ := torusThickInv_leftInverse_open hθ hφ hv0' hv1'
  obtain ⟨k1, k2, k3, _⟩ := torusThickInv_leftInverse_open hθ hφ hv0 hv1
  unfold swarmParTorusMap swarmParStrip4D swarmParPreMap
  rw [h1, h2, h3, k1, k2, k3]
  simp only [swarmParFlipV1, Bool.false_eq_true, ↓reduceIte]
  rw [directV4_tgReflY2D_eq_swarmParFlipV1 sgnV1 v]
  simp only [swarmParFlipV1]

/-- Exact cancellation `tgReflX2D false (tgReflY2D sgnV1 (tgReflX2D false v)) = tgReflY2D sgnV1 v`! -/
lemma directV4_tgReflX_Y_X (sgnV1 : Bool) (v : Euc 2) :
    tgReflX2D false (tgReflY2D sgnV1 (tgReflX2D false v)) = tgReflY2D sgnV1 v := by
  cases sgnV1 <;> (ext i; fin_cases i <;> simp [tgReflX2D, tgReflY2D])

/-- Involutive property of `tgReflX2D b`! -/
lemma directV4_tgReflX2D_invol (b : Bool) (u : Euc 2) :
    tgReflX2D b (tgReflX2D b u) = u := by
  cases b <;> (ext i; fin_cases i <;> simp [tgReflX2D])

lemma directV4_norm_tgReflX2D (b : Bool) (u : Euc 2) :
    ‖tgReflX2D b u‖ = ‖u‖ := by
  cases b
  · have hsq : ‖tgReflX2D false u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [tgReflX2D, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (tgReflX2D false u), norm_nonneg u]
  · have hEq : tgReflX2D true u = u := by ext i; fin_cases i <;> simp [tgReflX2D]
    rw [hEq]

lemma directV4_norm_tgReflY2D (b : Bool) (v : Euc 2) :
    ‖tgReflY2D b v‖ = ‖v‖ := by
  cases b
  · have hsq : ‖tgReflY2D false v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [tgReflY2D, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (tgReflY2D false v), norm_nonneg v]
  · have hEq : tgReflY2D true v = v := by ext i; fin_cases i <;> simp [tgReflY2D]
    rw [hEq]

/-- Public chord-coordinate domain `{z | ‖fst z‖ < 1 ∧ ‖snd z‖ < 5/4}` and smooth inverse `directV4ChordInv`. -/
def directV4ChordDom : Set Euc4 :=
  {z : Euc4 | ‖euc4FstCLM z‖ < 1 ∧ ‖euc4SndCLM z‖ < 5 / 4}

lemma isOpen_directV4ChordDom : IsOpen directV4ChordDom :=
  (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
    (isOpen_lt euc4SndCLM.continuous.norm continuous_const)

/-- Extracts the 2D chord coordinate `(chordInv θ, chordInv φ)` from `z ∈ torusThickOpenDom`. -/
def directV4ChordQ (z : Euc4) : Euc 2 :=
  WithLp.toLp 2 ![chordInv (torusThickInvTheta z), chordInv (torusThickInvPhi z)]

/-- Smooth inverse `z ↦ (directV4ChordQ z, torusThickInvV z)` of `torusChordMap`. -/
def directV4ChordInv (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (directV4ChordQ z, torusThickInvV z)

lemma directV4_chordMap_bounds {q v : Euc 2} (hq : ‖q‖ < 1) (hv : ‖v‖ < 5 / 4) :
    let w := torusChordMap (euc2ProdToEuc4 (q, v))
    w ∈ torusThickOpenDom ∧ torusThickInvTheta w = chordS1 (q 0) ∧
      torusThickInvPhi w = chordS1 (q 1) ∧ torusThickInvV w = v := by
  have hq0 : |q 0| < 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans_lt hq
  have hq1 : |q 1| < 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans_lt hq
  have hv0 : |v 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt hv).trans (by norm_num)
  have hv1 : |v 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt hv).trans (by norm_num)
  have hθ : ‖chordS1 (q 0)‖ = 1 := norm_chordS1 (by linarith [(abs_lt.mp hq0).1, (abs_lt.mp hq0).2])
  have hφ : ‖chordS1 (q 1)‖ = 1 := norm_chordS1 (by linarith [(abs_lt.mp hq1).1, (abs_lt.mp hq1).2])
  obtain ⟨h1, h2, h3, hdom⟩ := torusThickInv_leftInverse_open hθ hφ hv0 hv1
  have hw : torusChordMap (euc2ProdToEuc4 (q, v)) = torusThickMap (chordS1 (q 0)) (chordS1 (q 1)) v := by
    simp [torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [hw]
  exact ⟨hdom, h1, h2, h3⟩

lemma directV4_chordMap_leftInverse {z : Euc4} (hz : z ∈ directV4ChordDom) :
    directV4ChordInv (torusChordMap z) = z := by
  let q := euc4FstCLM z
  let v := euc4SndCLM z
  have hzEq : euc2ProdToEuc4 (q, v) = z := euc2ProdToEuc4_euc4ToEuc2Prod z
  obtain ⟨_, hθ, hφ, hv⟩ := directV4_chordMap_bounds hz.1 hz.2
  change torusThickInvTheta (torusChordMap (euc2ProdToEuc4 (q, v))) = _ at hθ
  change torusThickInvPhi (torusChordMap (euc2ProdToEuc4 (q, v))) = _ at hφ
  change torusThickInvV (torusChordMap (euc2ProdToEuc4 (q, v))) = _ at hv
  rw [hzEq] at hθ hφ hv
  unfold directV4ChordInv directV4ChordQ
  rw [hθ, hφ, hv, chordInv_chordS1, chordInv_chordS1]
  · rw [← hzEq]; congr 1
  · exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans_lt hz.1).trans (by norm_num)
  · exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans_lt hz.1).trans (by norm_num)

lemma directV4_chordMap_rightInverse {z : Euc4} (hz : z ∈ torusThickOpenDom)
    (hθ0 : -1 < (torusThickInvTheta z) 0) (hφ0 : -1 < (torusThickInvPhi z) 0) :
    torusChordMap (directV4ChordInv z) = z := by
  have hn1 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
  have hn2 : 0 < ‖(euc4ToEuc2Prod z).2‖ := by linarith [hz.2.2.1]
  have hθ : ‖torusThickInvTheta z‖ = 1 := by
    unfold torusThickInvTheta
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn1, inv_mul_cancel₀ hn1.ne']
  have hφ : ‖torusThickInvPhi z‖ = 1 := by
    unfold torusThickInvPhi
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn2, inv_mul_cancel₀ hn2.ne']
  unfold torusChordMap directV4ChordInv directV4ChordQ
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [chordS1_chordInv hθ hθ0, chordS1_chordInv hφ hφ0]
  unfold torusThickMap torusThickInvTheta torusThickInvPhi torusThickInvV
  have hc1 : (1 : ℝ) + 1 / 4 * (4 * (‖(euc4ToEuc2Prod z).1‖ - 1)) = ‖(euc4ToEuc2Prod z).1‖ := by ring
  have hc2 : (1 : ℝ) + 1 / 4 * (4 * (‖(euc4ToEuc2Prod z).2‖ - 1)) = ‖(euc4ToEuc2Prod z).2‖ := by ring
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hc1, hc2,
    smul_smul, mul_inv_cancel₀ hn1.ne', mul_inv_cancel₀ hn2.ne', one_smul]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

lemma directV4_norm_sq_chordQ {z : Euc4} (hz : z ∈ torusThickOpenDom)
    (hθ0 : -1 < (torusThickInvTheta z) 0) (hφ0 : -1 < (torusThickInvPhi z) 0) :
    ‖directV4ChordQ z‖ ^ 2 =
      ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 := by
  have hn1 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
  have hn2 : 0 < ‖(euc4ToEuc2Prod z).2‖ := by linarith [hz.2.2.1]
  have hθ : ‖torusThickInvTheta z‖ = 1 := by
    unfold torusThickInvTheta
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn1, inv_mul_cancel₀ hn1.ne']
  have hφ : ‖torusThickInvPhi z‖ = 1 := by
    unfold torusThickInvPhi
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn2, inv_mul_cancel₀ hn2.ne']
  have hc (u : Euc 2) (hu : ‖u‖ = 1) (hu0 : -1 < u 0) :
      chordInv u ^ 2 = ‖u - torusBaseE0‖ ^ 2 := by
    have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two, hu] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    have hsub : ‖u - torusBaseE0‖ ^ 2 = 2 * (1 - u 0) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
        sub_zero, Real.norm_eq_abs, sq_abs]
      nlinarith
    have hpos : 0 < (1 + u 0) / 2 := by linarith
    unfold chordInv
    rw [div_pow, Real.sq_sqrt hpos.le, hsub]
    have h1 : u 1 ^ 2 = (1 - u 0) * (1 + u 0) := by nlinarith
    rw [h1]
    field_simp [show (1 : ℝ) + u 0 ≠ 0 by linarith]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [directV4ChordQ, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  rw [hc _ hθ hθ0, hc _ hφ hφ0]

lemma directV4_contDiffOn_chordMap : ContDiffOn ℝ ∞ torusChordMap directV4ChordDom := by
  have h0 (i : Fin 2) : ContDiffOn ℝ ∞ (fun z => chordS1 (euc4FstCLM z i)) directV4ChordDom :=
    contDiffOn_chordS1.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp euc4FstCLM.contDiff).contDiffOn)
      (fun z hz => abs_lt.mp (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4FstCLM z) i).trans_lt hz.1).trans (by norm_num)))
  have h1 (i : Fin 2) : ContDiff ℝ ∞ (fun z => 1 + (1 / 4 : ℝ) * euc4SndCLM z i) :=
    contDiff_const.add (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp euc4SndCLM.contDiff))
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
    (((h1 0).contDiffOn.smul (h0 0)).prodMk ((h1 1).contDiffOn.smul (h0 1)))

lemma directV4_contDiffOn_chordInv :
    ContDiffOn ℝ ∞ directV4ChordInv
      (torusThickOpenDom ∩ {z | -1 < (torusThickInvTheta z) 0 ∧ -1 < (torusThickInvPhi z) 0}) := by
  let S : Set Euc4 := torusThickOpenDom ∩ {z | -1 < (torusThickInvTheta z) 0 ∧ -1 < (torusThickInvPhi z) 0}
  have hInv : ContDiffOn ℝ ∞ (fun z => (torusThickInvTheta z, torusThickInvPhi z, torusThickInvV z)) S :=
    contDiffOn_torusThickInv.mono inter_subset_left
  have hθ : ContDiffOn ℝ ∞ (chordInv ∘ torusThickInvTheta) S :=
    contDiffOn_chordInv.comp (contDiff_fst.comp_contDiffOn hInv) (fun z hz => hz.2.1)
  have hφ : ContDiffOn ℝ ∞ (chordInv ∘ torusThickInvPhi) S :=
    contDiffOn_chordInv.comp ((contDiff_fst.comp contDiff_snd).comp_contDiffOn hInv) (fun z hz => hz.2.2)
  have hQ : ContDiffOn ℝ ∞ directV4ChordQ S :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun i => by fin_cases i; exact hθ; exact hφ)
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
    (hQ.prodMk ((contDiff_snd.comp contDiff_snd).comp_contDiffOn hInv))

lemma directV4_chordMap_bijective_fderiv {z : Euc4} (hz : z ∈ directV4ChordDom) :
    Function.Bijective (fderiv ℝ torusChordMap z) := by
  let q := euc4FstCLM z
  let v := euc4SndCLM z
  have hzEq : euc2ProdToEuc4 (q, v) = z := euc2ProdToEuc4_euc4ToEuc2Prod z
  obtain ⟨hw, hθ, hφ, _⟩ := directV4_chordMap_bounds hz.1 hz.2
  change torusChordMap (euc2ProdToEuc4 (q, v)) ∈ torusThickOpenDom at hw
  change torusThickInvTheta (torusChordMap (euc2ProdToEuc4 (q, v))) = _ at hθ
  change torusThickInvPhi (torusChordMap (euc2ProdToEuc4 (q, v))) = _ at hφ
  rw [hzEq] at hw hθ hφ
  have hchord (i : Fin 2) : -1 < chordS1 (q i) 0 := by
    have hi : |q i| < 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q i).trans_lt hz.1
    change -1 < 1 - (q i) ^ 2 / 2
    nlinarith [(abs_lt.mp hi).1, (abs_lt.mp hi).2]
  let U_inv := torusThickOpenDom ∩ {w | -1 < (torusThickInvTheta w) 0 ∧ -1 < (torusThickInvPhi w) 0}
  have hUinv_open : IsOpen U_inv := by
    have hcont := contDiffOn_torusThickInv.continuousOn
    exact (hcont.isOpen_inter_preimage isOpen_torusThickOpenDom
      ((isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_fst)).inter
       (isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
         (continuous_fst.comp continuous_snd)))))
  have hw_mem : torusChordMap z ∈ U_inv := ⟨hw, by rw [hθ]; exact hchord 0, by rw [hφ]; exact hchord 1⟩
  exact bijective_fderiv_of_local_leftInverse_A3
    ((directV4_contDiffOn_chordMap.contDiffAt (isOpen_directV4ChordDom.mem_nhds hz)).differentiableAt (by simp))
    ((directV4_contDiffOn_chordInv.contDiffAt (hUinv_open.mem_nhds hw_mem)).differentiableAt (by simp))
    (Filter.eventually_of_mem (isOpen_directV4ChordDom.mem_nhds hz) fun w hw' => directV4_chordMap_leftInverse hw')

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Any lifted parallel torus `T = swarmLiftParTorus l sgn α ρ` avoids ALL Whitney cores away from
its single puncture center `torusThickMap e₀ e₀ 0` (`θ ≠ e₀ ∨ φ ≠ e₀`)! -/
theorem directV4_parTorus_punctured_disjoint_all_whitney
    (Qv : P1APreparedStage3Output_v4 η P) (hLift : SwarmCliffordModelLiftEq Qv)
    (l : Qv.Q.S.κ) (sgnV1 : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    {θ φ v : Euc 2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ ≤ 1)
    (hne : θ ≠ torusBaseE0 ∨ φ ≠ torusBaseE0) (m : Qv.Q.S.κ) :
    (swarmLiftParTorus Qv hLift l sgnV1 hα hρ0 hρ).torusMap (torusThickMap θ φ v) ∉
      Set.range (Qv.Q.S.whitney m).core := by
  let T := swarmLiftParTorus Qv hLift l sgnV1 hα hρ0 hρ
  have hz_full : torusThickMap θ φ v ∈ swarmFullThickTorus4D := ⟨θ, φ, v, hθ, hφ, hv, rfl⟩
  by_cases hml : m = l
  · subst hml
    intro hyW
    have hyBP : T.torusMap (torusThickMap θ φ v) ∈
        (Qv.Q.transverseSurface m).body.thickening ∪ Set.range (Qv.Q.torusPuncture m).framing :=
      T.subset_body_union_puncture ⟨_, hz_full, rfl⟩
    rcases Qv.body_own_whitney_model m ⟨hyW, hyBP⟩ with ⟨w, ⟨hwQ, hw4⟩, hEq⟩
    have hz4 : swarmParTorusMap sgnV1 α ρ (torusThickMap θ φ v) ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (swarmParTorusMap_mem_ball4 sgnV1 hα hρ0 hρ hz_full)
    have hInj4 := (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
    have hzw : w = swarmParTorusMap sgnV1 α ρ (torusThickMap θ φ v) := hInj4 hw4 hz4 hEq
    have hmemQ : swarmParTorusMap sgnV1 α ρ (torusThickMap θ φ v) ∈ DiffTop.ModelWhitneyQuarter :=
      hzw ▸ hwQ
    have ⟨h1, h2⟩ := (swarmParTorusMap_mem_whitneyQuarter_iff sgnV1 hα hρ0 hρ hθ hφ hv).mp hmemQ
    rcases hne with h | h
    · exact h h1
    · exact h h2
  · exact Set.disjoint_left.mp (T.disjoint_foreign_whitney m hml) ⟨_, hz_full, rfl⟩

private lemma directV4_comp_contDiffAt_zero {g : Euc4 → Euc4} {f : Euc 2 → Euc4} {y₀ : Euc4}
    (hg : ContDiffAt ℝ ∞ g y₀) (hf : ContDiffAt ℝ ∞ f 0) (hf0 : f 0 = y₀) :
    ContDiffAt ℝ ∞ (fun u => g (f u)) 0 :=
  ContDiffAt.comp (0 : Euc 2) (hf0 ▸ hg) hf

private lemma directV4_fderiv_comp_zero {g : Euc4 → Euc4} {f : Euc 2 → Euc4}
    (hg : DifferentiableAt ℝ g (f 0)) (hf : DifferentiableAt ℝ f 0) :
    fderiv ℝ (fun u => g (f u)) 0 = (fderiv ℝ g (f 0)).comp (fderiv ℝ f 0) :=
  (hg.hasFDerivAt.comp (0 : Euc 2) hf.hasFDerivAt).fderiv

set_option maxHeartbeats 800000 in
/-- **Exact Transversality of `(Qv.Q.S.whitney l).core` and `swarmLiftParTorus l sgn α ρ` at `z_of α`**:
At ANY point `z : ClosedD2` where `(Qv.Q.S.whitney l).core z = T.torusMap (torusThickMap e₀ e₀ 0)`
and `T.torusMap (torusThickMap e₀ e₀ 0) ∈ interior (Qv.swarmClosedTorusCarrier l)`, the two 2D
surfaces `(Qv.Q.S.whitney l).core` and `u ↦ T.torusMap (torusChordMap (u, 0))` intersect
**TRANSVERSELY**! -/
theorem directV4_parTorus_transverse_own_whitney
    (Qv : P1APreparedStage3Output_v4 η P) (hLift : SwarmCliffordModelLiftEq Qv)
    (l : Qv.Q.S.κ) (sgnV1 : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (z : ClosedD2) (hz_lt : ‖(z : Euc 2)‖ < 1)
    (hz_hit : (Qv.Q.S.whitney l).core z =
      (swarmLiftParTorus Qv hLift l sgnV1 hα hρ0 hρ).torusMap (torusThickMap torusBaseE0 torusBaseE0 0)) :
    IsManifoldTransverseAt 4
      (discCoreMap4D (Qv.Q.S.whitney l))
      (fun u : Euc 2 => (swarmLiftParTorus Qv hLift l sgnV1 hα hρ0 hρ).torusMap
        (torusChordMap (euc2ProdToEuc4 (u, 0)))) z.1 0 := by
  let T := swarmLiftParTorus Qv hLift l sgnV1 hα hρ0 hρ
  let W := Qv.Q.S.whitney l
  let ch := (Qv.Q.cornerChart l).chart
  have hR4 : 4 * ch.scale < ch.radius := (Qv.Q.cornerChart l).scale_four
  let p₀ : Euc4 := WithLp.toLp 2 ![1 + Real.sin α / 64, 0, 1 - Real.sin α / 64, 0]
  have hp₀_eq : T.torusMap (torusThickMap torusBaseE0 torusBaseE0 0) = ch.scaledEmbed p₀ :=
    T.puncture_center_eq
  have hp₀_ball4 : p₀ ∈ Metric.ball (0 : Euc4) 4 := by
    have hfull : torusThickMap torusBaseE0 torusBaseE0 0 ∈ swarmFullThickTorus4D :=
      ⟨torusBaseE0, torusBaseE0, 0, norm_torusBaseE0, norm_torusBaseE0, by simp, rfl⟩
    have h1 := swarmParTorusMap_mem_ball4 sgnV1 hα hρ0 hρ hfull
    rwa [swarmParTorusMap_puncture_center sgnV1 hα hρ0 hρ] at h1
  have hq₀_src : ch.scaledEmbed p₀ ∈ ch.e.source :=
    ch.e.map_target (ch.closedBall_subset_target (by
      rw [Metric.mem_closedBall, dist_eq_norm, SmoothChart4D.scaledAffine, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg ch.scale_pos.le]
      have hp4 : ‖p₀‖ < 4 := mem_ball_zero_iff.mp hp₀_ball4
      nlinarith [ch.scale_pos]))
  have hInt_mem : ch.scaledEmbed p₀ ∈ interior (Qv.swarmClosedTorusCarrier l) := by
    let U0 : Set Euc4 := torusThickOpenDom ∩ {w : Euc4 | ‖torusThickInvV w‖ < 1}
    have hU0_open : IsOpen U0 :=
      (((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn.norm).isOpen_inter_preimage
        isOpen_torusThickOpenDom (isOpen_lt continuous_id continuous_const)
    have hU0_sub_full : U0 ⊆ swarmFullThickTorus4D := by
      intro w ⟨hwDom, hwv⟩
      have hn1 : 0 < ‖(euc4ToEuc2Prod w).1‖ := by linarith [hwDom.1]
      have hn2 : 0 < ‖(euc4ToEuc2Prod w).2‖ := by linarith [hwDom.2.2.1]
      have hθ : ‖torusThickInvTheta w‖ = 1 := by
        unfold torusThickInvTheta
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn1, inv_mul_cancel₀ hn1.ne']
      have hφ : ‖torusThickInvPhi w‖ = 1 := by
        unfold torusThickInvPhi
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn2, inv_mul_cancel₀ hn2.ne']
      have hrec : w = torusThickMap (torusThickInvTheta w) (torusThickInvPhi w) (torusThickInvV w) := by
        unfold torusThickMap torusThickInvTheta torusThickInvPhi torusThickInvV
        have hc1 : (1 : ℝ) + 1 / 4 * (4 * (‖(euc4ToEuc2Prod w).1‖ - 1)) = ‖(euc4ToEuc2Prod w).1‖ := by ring
        have hc2 : (1 : ℝ) + 1 / 4 * (4 * (‖(euc4ToEuc2Prod w).2‖ - 1)) = ‖(euc4ToEuc2Prod w).2‖ := by ring
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hc1, hc2,
          smul_smul, mul_inv_cancel₀ hn1.ne', mul_inv_cancel₀ hn2.ne', one_smul]
        exact (euc2ProdToEuc4_euc4ToEuc2Prod w).symm
      exact ⟨torusThickInvTheta w, torusThickInvPhi w, torusThickInvV w, hθ, hφ, hwv.le, hrec⟩
    have hOpen_img : IsOpen (T.torusMap '' U0) :=
      isOpen_image_of_contMDiffOn_bijective_fderiv T.htor_open T.htor_cd T.htor_bij hU0_open
        (hU0_sub_full.trans T.htor_dom_full)
    have hImg_sub : T.torusMap '' U0 ⊆ Qv.swarmClosedTorusCarrier l :=
      (Set.image_mono hU0_sub_full).trans T.subset_body_union_puncture
    obtain ⟨_, _, h3, hdom⟩ := torusThickInv_leftInverse_open (v := (0 : Euc 2))
      norm_torusBaseE0 norm_torusBaseE0 (by simp) (by simp)
    exact mem_interior.mpr ⟨T.torusMap '' U0, hImg_sub, hOpen_img,
      ⟨torusThickMap torusBaseE0 torusBaseE0 0, ⟨hdom, by
        change ‖torusThickInvV (torusThickMap torusBaseE0 torusBaseE0 0)‖ < 1
        rw [h3, norm_zero]; norm_num⟩, hp₀_eq⟩⟩
  let α_map : Euc 2 → M := discCoreMap4D W
  let β_map : Euc 2 → M := fun u => T.torusMap (torusChordMap (euc2ProdToEuc4 (u, 0)))
  have hα_cd : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α_map :=
    W.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have h0_chord : torusChordMap (euc2ProdToEuc4 ((0 : Euc 2), 0)) = torusThickMap torusBaseE0 torusBaseE0 0 := by
    simp only [torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.zero_apply]
    congr 1 <;> (ext i; fin_cases i <;> simp [chordS1, torusBaseE0])
  let ι₁ : Euc 2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
  have hι₁_apply : ∀ u : Euc 2, ι₁ u = euc2ProdToEuc4 (u, 0) := fun _ => rfl
  have hι₁_inj : Function.Injective ι₁ := fun u₁ u₂ hu => by
    have h := congrArg euc4FstCLM hu
    simpa [hι₁_apply, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using h
  have hβ_cd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ β_map 0 := by
    have hmemT : torusThickMap torusBaseE0 torusBaseE0 0 ∈ T.torusOpenDom :=
      T.htor_dom_full ⟨torusBaseE0, torusBaseE0, 0, norm_torusBaseE0, norm_torusBaseE0, by simp, rfl⟩
    have h0_dom : ι₁ 0 ∈ directV4ChordDom := by
      rw [hι₁_apply]
      refine ⟨?_, ?_⟩ <;> simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hch_cd : ContDiffAt ℝ ∞ (fun u : Euc 2 => torusChordMap (ι₁ u)) 0 :=
      (directV4_contDiffOn_chordMap.contDiffAt (isOpen_directV4ChordDom.mem_nhds h0_dom)).comp (0 : Euc 2)
        ι₁.contDiff.contDiffAt
    exact (T.htor_cd.contMDiffAt (T.htor_open.mem_nhds (h0_chord.symm ▸ hmemT))).comp (0 : Euc 2)
      hch_cd.contMDiffAt
  have hαz : α_map z.1 = ch.scaledEmbed p₀ :=
    (W.extMap_eq (z, ⟨0, mem_closedBall_self zero_le_one⟩)).trans (hz_hit.trans hp₀_eq)
  have hβ0 : β_map 0 = ch.scaledEmbed p₀ := by
    change T.torusMap (torusChordMap (euc2ProdToEuc4 (0, 0))) = ch.scaledEmbed p₀
    rw [h0_chord, hp₀_eq]
  rw [isManifoldTransverseAt_iff_chart hα_cd.contMDiffAt hβ_cd ch.e_mem_atlas
    (hαz ▸ hq₀_src) (hβ0 ▸ hq₀_src)]
  intro _
  -- Switch to scaled chart coordinates via `toScaled w = ch.scale⁻¹ • (w - ch.center)`:
  let toScaled : Euc4 → Euc4 := fun w => ch.scale⁻¹ • (w - ch.center)
  let ψW : Euc 2 → Euc4 := fun u => toScaled (ch.e (α_map u))
  let ψT : Euc 2 → Euc4 := fun u => toScaled (ch.e (β_map u))
  have hα_diff : DifferentiableAt ℝ (ch.e ∘ α_map) z.1 :=
    (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas ch.e_mem_atlas).contMDiffAt
      (ch.e.open_source.mem_nhds (hαz ▸ hq₀_src))).comp z.1 hα_cd.contMDiffAt)).differentiableAt (by simp)
  have hβ_diff : DifferentiableAt ℝ (ch.e ∘ β_map) 0 :=
    (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas ch.e_mem_atlas).contMDiffAt
      (ch.e.open_source.mem_nhds (hβ0 ▸ hq₀_src))).comp (0 : Euc 2) hβ_cd)).differentiableAt (by simp)
  -- 1. `fderiv ℝ ψW z.1` is injective and lands in `{w | w 1 = 0 ∧ w 3 = 0}`!
  have hψW_inj : Function.Injective (fderiv ℝ ψW z.1) := by
    have hfd : fderiv ℝ ψW z.1 = ch.scale⁻¹ • fderiv ℝ (ch.e ∘ α_map) z.1 :=
      ((hα_diff.hasFDerivAt.sub_const ch.center).const_smul ch.scale⁻¹).fderiv
    rw [hfd]
    let eW := chartAt Euc4 (α_map z.1)
    have hW_bij : Function.Bijective (fderiv ℝ (eW ∘ W.extMap) (euc2ProdToEuc4 (z.1, 0))) :=
      Qv.Q.S.whitney_bij_fderiv l (z, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hα_src_ch : α_map z.1 ∈ ch.e.source := by rw [hαz]; exact hq₀_src
    have hα_src_eW : α_map z.1 ∈ eW.source := mem_chart_source Euc4 (α_map z.1)
    have htr_cd : ContDiffAt ℝ ∞ (ch.e ∘ eW.symm) (eW (α_map z.1)) :=
      contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas ch.e_mem_atlas).contMDiffAt
        (ch.e.open_source.mem_nhds (by rw [eW.left_inv hα_src_eW]; exact hα_src_ch))).comp _
        ((contMDiffOn_symm_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (α_map z.1))).contMDiffAt
          (eW.open_target.mem_nhds (eW.map_source hα_src_eW))))
    have hinv_cd : ContDiffAt ℝ ∞ (eW ∘ ch.e.symm) (ch.e (α_map z.1)) :=
      contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (α_map z.1))).contMDiffAt
        (eW.open_source.mem_nhds (by rw [ch.e.left_inv hα_src_ch]; exact hα_src_eW))).comp _
        ((contMDiffOn_symm_of_mem_maximalAtlas ch.e_mem_atlas).contMDiffAt
          (ch.e.open_target.mem_nhds (ch.e.map_source hα_src_ch))))
    have hev_tr : (eW ∘ ch.e.symm) ∘ (ch.e ∘ eW.symm) =ᶠ[𝓝 (eW (α_map z.1))] id := by
      have h1 : eW.symm ⁻¹' ch.e.source ∈ 𝓝 (eW (α_map z.1)) :=
        (eW.continuousOn_symm.continuousAt (eW.open_target.mem_nhds (eW.map_source hα_src_eW))).preimage_mem_nhds
          (ch.e.open_source.mem_nhds (by rw [eW.left_inv hα_src_eW]; exact hα_src_ch))
      have h2 : eW.target ∈ 𝓝 (eW (α_map z.1)) := eW.open_target.mem_nhds (eW.map_source hα_src_eW)
      filter_upwards [h1, h2] with w hw1 hw2
      simp only [Function.comp_apply, id_eq]; rw [ch.e.left_inv hw1, eW.right_inv hw2]
    have htr_inj : Function.Injective (fderiv ℝ (ch.e ∘ eW.symm) (eW (α_map z.1))) := by
      have hval : (ch.e ∘ eW.symm) (eW (α_map z.1)) = ch.e (α_map z.1) := by
        simp only [Function.comp_apply, eW.left_inv hα_src_eW]
      have hcomp : (fderiv ℝ (eW ∘ ch.e.symm) (ch.e (α_map z.1))).comp
          (fderiv ℝ (ch.e ∘ eW.symm) (eW (α_map z.1))) = ContinuousLinearMap.id ℝ Euc4 := by
        rw [← hval, ← fderiv_comp _ (by rw [hval]; exact hinv_cd.differentiableAt (by simp))
          (htr_cd.differentiableAt (by simp)), hev_tr.fderiv_eq, fderiv_id]
      intro v₁ v₂ hv
      have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hcomp
      have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, ← h2, hv]
    have hev_W : (ch.e ∘ W.extMap) =ᶠ[𝓝 (euc2ProdToEuc4 (z.1, 0))] ((ch.e ∘ eW.symm) ∘ (eW ∘ W.extMap)) := by
      filter_upwards [W.contMDiff_extMap.continuous.continuousAt.preimage_mem_nhds
        (eW.open_source.mem_nhds hα_src_eW)] with w hw
      simp only [Function.comp_apply, eW.left_inv hw]
    have heW_diff : DifferentiableAt ℝ (eW ∘ W.extMap) (euc2ProdToEuc4 (z.1, 0)) :=
      (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (α_map z.1))).contMDiffAt
        (eW.open_source.mem_nhds hα_src_eW)).comp (euc2ProdToEuc4 (z.1, 0))
        W.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hchW_inj : Function.Injective (fderiv ℝ (ch.e ∘ W.extMap) (euc2ProdToEuc4 (z.1, 0))) := by
      rw [hev_W.fderiv_eq, fderiv_comp (euc2ProdToEuc4 (z.1, 0)) (htr_cd.differentiableAt (by simp)) heW_diff]
      exact htr_inj.comp hW_bij.1
    have hchW_diff : DifferentiableAt ℝ (ch.e ∘ W.extMap) (euc2ProdToEuc4 (z.1, 0)) :=
      (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas ch.e_mem_atlas).contMDiffAt
        (ch.e.open_source.mem_nhds hα_src_ch)).comp (euc2ProdToEuc4 (z.1, 0))
        W.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hα_eq : fderiv ℝ (ch.e ∘ α_map) z.1 = (fderiv ℝ (ch.e ∘ W.extMap) (euc2ProdToEuc4 (z.1, 0))).comp ι₁ :=
      (hchW_diff.hasFDerivAt.comp z.1 ι₁.hasFDerivAt).fderiv
    intro u₁ u₂ hu
    simp only [smul_apply] at hu
    have hu' := smul_right_injective Euc4 (inv_ne_zero ch.scale_pos.ne') hu
    rw [hα_eq] at hu'
    exact hι₁_inj (hchW_inj hu')
  have hψW_sub : ∀ u : Euc 2, (fderiv ℝ ψW z.1 u) 1 = 0 ∧ (fderiv ℝ ψW z.1 u) 3 = 0 := by
    have hU_open : IsOpen (Metric.ball (0 : Euc 2) 1 ∩
        α_map ⁻¹' (interior (Qv.swarmClosedTorusCarrier l) ∩ ch.e.source)) :=
      Metric.isOpen_ball.inter ((isOpen_interior.inter ch.e.open_source).preimage hα_cd.continuous)
    have hz_U : z.1 ∈ Metric.ball (0 : Euc 2) 1 ∩
        α_map ⁻¹' (interior (Qv.swarmClosedTorusCarrier l) ∩ ch.e.source) :=
      ⟨mem_ball_zero_iff.mpr hz_lt, by
        change α_map z.1 ∈ interior (Qv.swarmClosedTorusCarrier l) ∩ ch.e.source
        rw [hαz]; exact ⟨hInt_mem, hq₀_src⟩⟩
    have hψW_Q : ∀ᶠ u in 𝓝 z.1, ψW u ∈ DiffTop.ModelWhitneyQuarter := by
      filter_upwards [hU_open.mem_nhds hz_U] with u hu
      let ud : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hu.1).le⟩
      have hcore : W.core ud = α_map u := (W.extMap_eq (ud, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      rcases Qv.body_own_whitney_model l ⟨⟨ud, hcore⟩, interior_subset hu.2.1⟩ with ⟨w, ⟨hwQ, hw4⟩, hwEq⟩
      have hw_tgt : ch.scaledAffine w ∈ ch.e.target := ch.closedBall_subset_target (by
        rw [Metric.mem_closedBall, dist_eq_norm, SmoothChart4D.scaledAffine, add_sub_cancel_left,
          norm_smul, Real.norm_of_nonneg ch.scale_pos.le]
        have : ‖w‖ ≤ 4 := mem_closedBall_zero_iff.mp hw4
        nlinarith [ch.scale_pos])
      have hψ_w : ψW u = w := by
        dsimp only [ψW, toScaled]
        rw [← hwEq, SmoothChart4D.scaledEmbed, ch.e.right_inv hw_tgt, SmoothChart4D.scaledAffine,
          add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ch.scale_pos.ne', one_smul]
      rwa [hψ_w]
    have hψW_diff : DifferentiableAt ℝ ψW z.1 :=
      (hα_diff.hasFDerivAt.sub_const ch.center).const_smul ch.scale⁻¹ |>.differentiableAt
    have hcoord (i : Fin 4) (hi : ∀ᶠ u in 𝓝 z.1, (ψW u) i = 0) (u : Euc 2) :
        (fderiv ℝ ψW z.1 u) i = 0 := by
      have hfd1 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z.1 hψW_diff.hasFDerivAt
      have hfd2 := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z.1).congr_of_eventuallyEq hi
      exact congrArg (fun L : Euc 2 →L[ℝ] ℝ => L u) (hfd1.unique hfd2)
    intro u
    exact ⟨hcoord 1 (hψW_Q.mono fun _ h => h.2.1) u, hcoord 3 (hψW_Q.mono fun _ h => h.2.2.2) u⟩
  -- 2. `ψT` equals `u ↦ swarmParTorusMap sgnV1 α ρ (torusChordMap (u, 0))` near `0`,
  --    so `fderiv ℝ ψT 0` is injective and lands in `{w | w 0 = 0 ∧ w 2 = 0}`!
  let fT : Euc 2 → Euc4 := fun u => swarmParTorusMap sgnV1 α ρ (torusChordMap (ι₁ u))
  have h0_dom : ι₁ 0 ∈ directV4ChordDom := by
    rw [hι₁_apply]
    refine ⟨?_, ?_⟩ <;> simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hf_ch0 : torusChordMap (ι₁ 0) = torusThickMap torusBaseE0 torusBaseE0 0 := by
    rw [hι₁_apply, h0_chord]
  have hmem0_base : torusThickMap torusBaseE0 torusBaseE0 0 ∈ swarmParTorusOpenDom :=
    torusThickMap_mem_swarmParTorusOpenDom norm_torusBaseE0 norm_torusBaseE0 (by simp)
  have hmem0 : torusChordMap (ι₁ 0) ∈ swarmParTorusOpenDom := hf_ch0 ▸ hmem0_base
  have hch_cd : ContDiffAt ℝ ∞ (fun u : Euc 2 => torusChordMap (ι₁ u)) 0 :=
    (directV4_contDiffOn_chordMap.contDiffAt (isOpen_directV4ChordDom.mem_nhds h0_dom)).comp
      (0 : Euc 2) ι₁.contDiff.contDiffAt
  have hP_cd0 : ContDiffAt ℝ ∞ (swarmParTorusMap sgnV1 α ρ) (torusThickMap torusBaseE0 torusBaseE0 0) :=
    (contDiffOn_swarmParTorusMap sgnV1 hα hρ0 hρ).contDiffAt (isOpen_swarmParTorusOpenDom.mem_nhds hmem0_base)
  have hfT_cd : ContDiffAt ℝ ∞ fT 0 :=
    directV4_comp_contDiffAt_zero hP_cd0 hch_cd hf_ch0
  have hfT0 : fT 0 = p₀ := by
    dsimp only [fT]; rw [hf_ch0, swarmParTorusMap_puncture_center sgnV1 hα hρ0 hρ]
  have hψT_ev : ψT =ᶠ[𝓝 (0 : Euc 2)] fT := by
    have h1 : fT ⁻¹' Metric.ball (0 : Euc4) 4 ∈ 𝓝 (0 : Euc 2) :=
      hfT_cd.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (hfT0 ▸ hp₀_ball4))
    filter_upwards [h1] with u hu
    have hu_tgt : ch.scaledAffine (fT u) ∈ ch.e.target := ch.closedBall_subset_target (by
      rw [Metric.mem_closedBall, dist_eq_norm, SmoothChart4D.scaledAffine, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg ch.scale_pos.le]
      have : ‖fT u‖ < 4 := mem_ball_zero_iff.mp hu
      nlinarith [ch.scale_pos])
    dsimp only [ψT, toScaled, β_map]
    rw [T.torusMap_eq]
    have hβeq : ch.scaledEmbed (swarmParTorusMap sgnV1 α ρ (torusChordMap (euc2ProdToEuc4 (u, 0)))) =
        ch.scaledEmbed (fT u) := by
      dsimp only [fT]; rw [hι₁_apply]
    change ch.scale⁻¹ • (ch.e (ch.scaledEmbed (swarmParTorusMap sgnV1 α ρ (torusChordMap (euc2ProdToEuc4 (u, 0))))) - ch.center) = fT u
    rw [hβeq, SmoothChart4D.scaledEmbed, ch.e.right_inv hu_tgt, SmoothChart4D.scaledAffine,
      add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ch.scale_pos.ne', one_smul]
  have hψT_inj : Function.Injective (fderiv ℝ ψT 0) := by
    rw [hψT_ev.fderiv_eq]
    have hP_diff : DifferentiableAt ℝ (swarmParTorusMap sgnV1 α ρ) (torusChordMap (ι₁ 0)) :=
      (hf_ch0 ▸ hP_cd0).differentiableAt (by simp)
    have hC_diff : DifferentiableAt ℝ torusChordMap (ι₁ 0) :=
      (directV4_contDiffOn_chordMap.contDiffAt (isOpen_directV4ChordDom.mem_nhds h0_dom)).differentiableAt (by simp)
    have hch_fd : fderiv ℝ (fun u : Euc 2 => torusChordMap (ι₁ u)) 0 =
        (fderiv ℝ torusChordMap (ι₁ 0)).comp ι₁ :=
      (hC_diff.hasFDerivAt.comp (0 : Euc 2) ι₁.hasFDerivAt).fderiv
    have hfd : fderiv ℝ fT 0 =
        (fderiv ℝ (swarmParTorusMap sgnV1 α ρ) (torusChordMap (ι₁ 0))).comp
          ((fderiv ℝ torusChordMap (ι₁ 0)).comp ι₁) := by
      rw [← hch_fd]
      exact directV4_fderiv_comp_zero hP_diff (hch_cd.differentiableAt (by simp))
    rw [hfd]
    exact (swarmParTorusMap_bijective_fderiv sgnV1 hα hρ0 hρ hmem0).1.comp
      ((directV4_chordMap_bijective_fderiv h0_dom).1.comp hι₁_inj)
  have hψT_sub : ∀ u : Euc 2, (fderiv ℝ ψT 0 u) 0 = 0 ∧ (fderiv ℝ ψT 0 u) 2 = 0 := by
    rw [hψT_ev.fderiv_eq]
    have hfT_diff : DifferentiableAt ℝ fT 0 := hfT_cd.differentiableAt (by simp)
    -- Norms of `fst (fT u)` and `snd (fT u)` are constant for `‖u‖ < 1`!
    have hconst : ∀ᶠ u in 𝓝 (0 : Euc 2),
        (fT u 0) ^ 2 + (fT u 1) ^ 2 = (1 + Real.sin α / 64) ^ 2 ∧
        (fT u 2) ^ 2 + (fT u 3) ^ 2 = (1 - Real.sin α / 64) ^ 2 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (zero_lt_one : (0 : ℝ) < 1))] with u hu
      have hu0 : |u 0| < 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans_lt (mem_ball_zero_iff.mp hu)
      have hu1 : |u 1| < 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans_lt (mem_ball_zero_iff.mp hu)
      have hθ : ‖chordS1 (u 0)‖ = 1 := norm_chordS1 (by linarith [(abs_lt.mp hu0).1, (abs_lt.mp hu0).2])
      have hφ : ‖chordS1 (u 1)‖ = 1 := norm_chordS1 (by linarith [(abs_lt.mp hu1).1, (abs_lt.mp hu1).2])
      have hEq : fT u = swarmParTorusMap sgnV1 α ρ (torusThickMap (chordS1 (u 0)) (chordS1 (u 1)) 0) := by
        dsimp only [fT]; rw [hι₁_apply]; simp [torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4]
      obtain ⟨hn1, hn2⟩ := swarmParTorusMap_norms sgnV1 hα hρ0 hρ hθ hφ (by simp : ‖(0 : Euc 2)‖ ≤ 1)
      have hflip0 : swarmParFlipV1 sgnV1 0 = 0 := by cases sgnV1 <;> (ext i; fin_cases i <;> simp [swarmParFlipV1])
      have hvn0 : normalStripMap α ρ (swarmParFlipV1 sgnV1 0) = WithLp.toLp 2 ![0, Real.sin α] := by
        rw [hflip0]; unfold normalStripMap; simp [stripAngle]
      rw [← hEq, hvn0] at hn1 hn2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, zero_sub] at hn1 hn2
      have h1sq : ‖euc4FstCLM (fT u)‖ ^ 2 = (fT u 0) ^ 2 + (fT u 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [euc4FstCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
      have h2sq : ‖euc4SndCLM (fT u)‖ ^ 2 = (fT u 2) ^ 2 + (fT u 3) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
      constructor
      · rw [← h1sq, hn1]
      · rw [← h2sq, hn2]; ring
    have hdiff_i (i : Fin 4) : HasFDerivAt (fun u => fT u i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ fT 0)) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (0 : Euc 2) hfT_diff.hasFDerivAt
    have hsin_le : |Real.sin α| ≤ 1 := Real.abs_sin_le_one α
    have hp0_pos : 1 + Real.sin α / 64 ≠ 0 := by linarith [(abs_le.mp hsin_le).1]
    have hp2_pos : 1 - Real.sin α / 64 ≠ 0 := by linarith [(abs_le.mp hsin_le).2]
    have hpair (i j : Fin 4) (c : ℝ) (hc : fT 0 i ≠ 0) (hj0 : fT 0 j = 0)
        (hev : ∀ᶠ u in 𝓝 (0 : Euc 2), (fT u i) ^ 2 + (fT u j) ^ 2 = c) :
        ∀ u : Euc 2, (fderiv ℝ fT 0 u) i = 0 := by
      have hsq_i := (hdiff_i i).pow 2
      have hsq_j := (hdiff_i j).pow 2
      have hsum := hsq_i.add hsq_j
      have huniq := hsum.unique ((hasFDerivAt_const c (0 : Euc 2)).congr_of_eventuallyEq hev)
      intro u
      have hu := congrArg (fun L : Euc 2 →L[ℝ] ℝ => L u) huniq
      have hproj : ∀ (k : Fin 4) (w : Euc4), EuclideanSpace.proj (𝕜 := ℝ) k w = w k := fun _ _ => rfl
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        zero_apply, hproj, hj0] at hu
      have hmul : (2 * fT 0 i) * (fderiv ℝ fT 0 u i) = 0 := by
        simpa [smul_eq_mul, pow_one, mul_assoc] using hu
      rcases mul_eq_zero.mp hmul with h2 | h0
      · exact (mul_ne_zero two_ne_zero hc h2).elim
      · exact h0
    intro u
    refine ⟨hpair 0 1 ((1 + Real.sin α / 64) ^ 2)
      (by rw [hfT0]; simpa [p₀] using hp0_pos)
      (by rw [hfT0]; simp [p₀])
      (hconst.mono fun _ h => h.1) u,
      hpair 2 3 ((1 - Real.sin α / 64) ^ 2)
      (by rw [hfT0]; simpa [p₀] using hp2_pos)
      (by rw [hfT0]; simp [p₀])
      (hconst.mono fun _ h => h.2) u⟩
  -- 3. `range (fderiv ψW z.1) ⊔ range (fderiv ψT 0) = ⊤` by dimension count in `ℝ⁴`, hence same for `ch.e`!
  have hsup_ψ : LinearMap.range (fderiv ℝ ψW z.1).toLinearMap ⊔
      LinearMap.range (fderiv ℝ ψT 0).toLinearMap = ⊤ := by
    have hdisj : Disjoint (LinearMap.range (fderiv ℝ ψW z.1).toLinearMap)
        (LinearMap.range (fderiv ℝ ψT 0).toLinearMap) := by
      rw [Submodule.disjoint_def]
      rintro w ⟨u, rfl⟩ ⟨v, hv⟩
      have h13 := hψW_sub u
      have h02 := hψT_sub v
      change fderiv ℝ ψT 0 v = fderiv ℝ ψW z.1 u at hv
      ext i; fin_cases i
      · change (fderiv ℝ ψW z.1 u) 0 = 0; rw [← hv]; exact h02.1
      · change (fderiv ℝ ψW z.1 u) 1 = 0; exact h13.1
      · change (fderiv ℝ ψW z.1 u) 2 = 0; rw [← hv]; exact h02.2
      · change (fderiv ℝ ψW z.1 u) 3 = 0; exact h13.2
    have hr1 : Module.finrank ℝ (LinearMap.range (fderiv ℝ ψW z.1).toLinearMap) = 2 := by
      rw [LinearMap.finrank_range_of_inj hψW_inj, finrank_euclideanSpace_fin]
    have hr2 : Module.finrank ℝ (LinearMap.range (fderiv ℝ ψT 0).toLinearMap) = 2 := by
      rw [LinearMap.finrank_range_of_inj hψT_inj, finrank_euclideanSpace_fin]
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range (fderiv ℝ ψW z.1).toLinearMap) (LinearMap.range (fderiv ℝ ψT 0).toLinearMap)
    rw [hdisj.eq_bot, finrank_bot, add_zero, hr1, hr2] at hdim
    exact Submodule.eq_top_of_finrank_eq (by rw [hdim, finrank_euclideanSpace_fin])
  have hfdW : fderiv ℝ ψW z.1 = ch.scale⁻¹ • fderiv ℝ (ch.e ∘ α_map) z.1 :=
    ((hα_diff.hasFDerivAt.sub_const ch.center).const_smul ch.scale⁻¹).fderiv
  have hfdT : fderiv ℝ ψT 0 = ch.scale⁻¹ • fderiv ℝ (ch.e ∘ β_map) 0 :=
    ((hβ_diff.hasFDerivAt.sub_const ch.center).const_smul ch.scale⁻¹).fderiv
  rw [eq_top_iff]
  intro w _
  have hmem : ch.scale⁻¹ • w ∈ LinearMap.range (fderiv ℝ ψW z.1).toLinearMap ⊔
      LinearMap.range (fderiv ℝ ψT 0).toLinearMap := by rw [hsup_ψ]; trivial
  rcases Submodule.mem_sup.mp hmem with ⟨a, ⟨u, rfl⟩, b, ⟨v, rfl⟩, hab⟩
  change fderiv ℝ ψW z.1 u + fderiv ℝ ψT 0 v = ch.scale⁻¹ • w at hab
  rw [hfdW, hfdT] at hab
  refine Submodule.mem_sup.mpr ⟨(fderiv ℝ (ch.e ∘ α_map) z.1) u, ⟨u, rfl⟩,
    (fderiv ℝ (ch.e ∘ β_map) 0) v, ⟨v, rfl⟩, ?_⟩
  have hsc := congrArg (fun x : Euc4 => ch.scale • x) hab
  simp only [smul_add, smul_apply, smul_smul, mul_inv_cancel₀ ch.scale_pos.ne', one_smul] at hsc
  exact hsc

end ParTorusTransverse

/-! ## Section 4: Explicit 3-Chart Radial Collar Gluing (`directV4_glue_tube_onto_parTorus`) -/

section TubeParTorusCollarGlue

/-- Smooth radial bump transitioning from `0` on `t ≤ 193/512` to `1` on `t ≥ 7/16`. -/
def directV4CollarBetaQ (t : ℝ) : ℝ :=
  Real.smoothTransition ((t - 193 / 512) / (7 / 16 - 193 / 512))

/-- Smooth radial bump transitioning from `0` on `t ≤ 7/16` to `1` on `t ≥ 1/2`. -/
def directV4CollarBetaV (t : ℝ) : ℝ :=
  Real.smoothTransition ((t - 7 / 16) / (1 / 2 - 7 / 16))

/-- Strictly increasing radial profile `s_q(t)` matching `r_i * (4 * t - 1 / 2)` on `t ≤ 193/512`
and `t` on `t ≥ 7/16`! -/
def directV4CollarSQ (r_i t : ℝ) : ℝ :=
  (1 - directV4CollarBetaQ t) * (r_i * (4 * t - 1 / 2)) + directV4CollarBetaQ t * t

/-- Positive normal-scale profile `s_v(t)` equal to `ρ_k` on `t ≤ 7/16` and `1` on `t ≥ 1/2`! -/
def directV4CollarSV (ρ_k t : ℝ) : ℝ :=
  (1 - directV4CollarBetaV t) * ρ_k + directV4CollarBetaV t

private lemma contDiff_directV4CollarBetaQ : ContDiff ℝ ∞ directV4CollarBetaQ :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

private lemma contDiff_directV4CollarBetaV : ContDiff ℝ ∞ directV4CollarBetaV :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

private lemma contDiff_directV4CollarSQ (r_i : ℝ) : ContDiff ℝ ∞ (directV4CollarSQ r_i) :=
  ((contDiff_const.sub contDiff_directV4CollarBetaQ).mul
    (contDiff_const.mul ((contDiff_const.mul contDiff_id).sub contDiff_const))).add
    (contDiff_directV4CollarBetaQ.mul contDiff_id)

private lemma contDiff_directV4CollarSV (ρ_k : ℝ) : ContDiff ℝ ∞ (directV4CollarSV ρ_k) :=
  ((contDiff_const.sub contDiff_directV4CollarBetaV).mul contDiff_const).add
    contDiff_directV4CollarBetaV

private lemma directV4CollarSQ_eq_left {r_i t : ℝ} (ht : t ≤ 193 / 512) :
    directV4CollarSQ r_i t = r_i * (4 * t - 1 / 2) := by
  have hb : directV4CollarBetaQ t = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
  simp [directV4CollarSQ, hb]

private lemma directV4CollarSQ_eq_right {r_i t : ℝ} (ht : 7 / 16 ≤ t) :
    directV4CollarSQ r_i t = t := by
  have hb : directV4CollarBetaQ t = 1 :=
    Real.smoothTransition.one_of_one_le (by
      rw [one_le_div (by norm_num : (0 : ℝ) < 7 / 16 - 193 / 512)]; linarith)
  simp [directV4CollarSQ, hb]

private lemma directV4CollarSV_eq_left {ρ_k t : ℝ} (ht : t ≤ 7 / 16) :
    directV4CollarSV ρ_k t = ρ_k := by
  have hb : directV4CollarBetaV t = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
  simp [directV4CollarSV, hb]

private lemma directV4CollarSV_eq_right {ρ_k t : ℝ} (ht : 1 / 2 ≤ t) :
    directV4CollarSV ρ_k t = 1 := by
  have hb : directV4CollarBetaV t = 1 :=
    Real.smoothTransition.one_of_one_le (by
      rw [one_le_div (by norm_num : (0 : ℝ) < 1 / 2 - 7 / 16)]; linarith)
  simp [directV4CollarSV, hb]

private lemma directV4CollarSV_bounds {ρ_k : ℝ} (_hρ0 : 0 < ρ_k) (hρ1 : ρ_k ≤ 1) (t : ℝ) :
    ρ_k ≤ directV4CollarSV ρ_k t ∧ directV4CollarSV ρ_k t ≤ 1 := by
  have hb0 : 0 ≤ directV4CollarBetaV t := Real.smoothTransition.nonneg _
  have hb1 : directV4CollarBetaV t ≤ 1 := Real.smoothTransition.le_one _
  unfold directV4CollarSV
  constructor <;> nlinarith

private lemma directV4CollarSQ_pos_and_deriv {r_i : ℝ} (hr0 : 0 < r_i) (hr8 : r_i ≤ 1 / 8)
    {t : ℝ} (ht : 191 / 512 ≤ t) :
    0 < directV4CollarSQ r_i t ∧ directV4CollarSQ r_i t ≤ t ∧
    0 < deriv (directV4CollarSQ r_i) t := by
  have hb0 : 0 ≤ directV4CollarBetaQ t := Real.smoothTransition.nonneg _
  have hb1 : directV4CollarBetaQ t ≤ 1 := Real.smoothTransition.le_one _
  have hL0_pos : 0 < r_i * (4 * t - 1 / 2) := mul_pos hr0 (by linarith)
  have hL0_lt_t : r_i * (4 * t - 1 / 2) < t := by nlinarith
  have hpos : 0 < directV4CollarSQ r_i t := by
    unfold directV4CollarSQ; nlinarith
  have hle : directV4CollarSQ r_i t ≤ t := by
    unfold directV4CollarSQ; nlinarith
  let d_beta : ℝ := deriv Real.smoothTransition ((t - 193 / 512) / (7 / 16 - 193 / 512)) * (7 / 16 - 193 / 512)⁻¹
  have hd_beta : HasDerivAt directV4CollarBetaQ d_beta t := by
    have h1 : HasDerivAt (fun x : ℝ => (x - 193 / 512) / (7 / 16 - 193 / 512)) (7 / 16 - 193 / 512)⁻¹ t := by
      have := ((hasDerivAt_id t).sub_const (193 / 512 : ℝ)).div_const (7 / 16 - 193 / 512 : ℝ)
      simpa [one_div] using this
    exact (Real.smoothTransition.contDiff.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) _).hasDerivAt.comp t h1
  have hd_L0 : HasDerivAt (fun x : ℝ => r_i * (4 * x - 1 / 2)) (4 * r_i) t := by
    have h1 := (((hasDerivAt_id t).const_mul (4 : ℝ)).sub_const (1 / 2 : ℝ)).const_mul r_i
    exact h1.congr_deriv (by ring)
  have hd_sq : HasDerivAt (directV4CollarSQ r_i)
      ((1 - directV4CollarBetaQ t) * (4 * r_i) + directV4CollarBetaQ t +
        d_beta * (t - r_i * (4 * t - 1 / 2))) t := by
    have hA := ((hasDerivAt_const t (1 : ℝ)).sub hd_beta).mul hd_L0
    have hB := hd_beta.mul (hasDerivAt_id t)
    exact (hA.add hB).congr_deriv (by simp only [id_eq, Pi.sub_apply]; ring)
  have hdn : 0 ≤ deriv Real.smoothTransition ((t - 193 / 512) / (7 / 16 - 193 / 512)) :=
    deriv_smoothTransition_nonneg _
  have hinv_pos : (0 : ℝ) < (7 / 16 - 193 / 512)⁻¹ := by norm_num
  have hterm3 : 0 ≤ d_beta * (t - r_i * (4 * t - 1 / 2)) :=
    mul_nonneg (mul_nonneg hdn hinv_pos.le) (by linarith)
  refine ⟨hpos, hle, ?_⟩
  rw [hd_sq.deriv]
  nlinarith

private lemma directV4CollarSQ_strictMono {r_i : ℝ} (hr0 : 0 < r_i) (hr8 : r_i ≤ 1 / 8) :
    StrictMonoOn (directV4CollarSQ r_i) (Set.Ici (191 / 512)) :=
  strictMonoOn_of_deriv_pos (convex_Ici _)
    (contDiff_directV4CollarSQ r_i).continuous.continuousOn
    (fun _t ht => (directV4CollarSQ_pos_and_deriv hr0 hr8 (interior_subset ht)).2.2)

/-- 4D radial collar transition `(q, v) ↦ ((s_q(‖q‖)/‖q‖) • q, s_v(‖q‖) • v)` on `‖q‖ > 191/512`. -/
def directV4CollarTransition (r_i ρ_k : ℝ) (z : Euc4) : Euc4 :=
  let q := euc4FstCLM z
  let v := euc4SndCLM z
  euc2ProdToEuc4 ((directV4CollarSQ r_i ‖q‖ / ‖q‖) • q, directV4CollarSV ρ_k ‖q‖ • v)

private lemma contDiffOn_directV4CollarTransition (r_i ρ_k : ℝ) :
    ContDiffOn ℝ ∞ (directV4CollarTransition r_i ρ_k) {z : Euc4 | 191 / 512 < ‖euc4FstCLM z‖} := by
  have hnorm : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖euc4FstCLM z‖) {z : Euc4 | 191 / 512 < ‖euc4FstCLM z‖} := by
    intro z hz
    have hnz : euc4FstCLM z ≠ 0 := norm_pos_iff.mp (by linarith [show 191 / 512 < ‖euc4FstCLM z‖ from hz])
    exact (contDiffAt_norm ℝ hnz).comp z euc4FstCLM.contDiff.contDiffAt |>.contDiffWithinAt
  have hsq : ContDiffOn ℝ ∞ (fun z : Euc4 => directV4CollarSQ r_i ‖euc4FstCLM z‖ / ‖euc4FstCLM z‖) _ :=
    ((contDiff_directV4CollarSQ r_i).comp_contDiffOn hnorm).div hnorm
      (fun z hz => ne_of_gt (by linarith [show 191 / 512 < ‖euc4FstCLM z‖ from hz]))
  have hsv : ContDiffOn ℝ ∞ (fun z : Euc4 => directV4CollarSV ρ_k ‖euc4FstCLM z‖) _ :=
    (contDiff_directV4CollarSV ρ_k).comp_contDiffOn hnorm
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
    ((hsq.smul euc4FstCLM.contDiff.contDiffOn).prodMk (hsv.smul euc4SndCLM.contDiff.contDiffOn))

private lemma directV4CollarTransition_bijective_fderiv
    {r_i ρ_k : ℝ} (hr0 : 0 < r_i) (hr8 : r_i ≤ 1 / 8) (hρ0 : 0 < ρ_k) (hρ1 : ρ_k ≤ 1)
    {z : Euc4} (hz : 191 / 512 < ‖euc4FstCLM z‖) :
    Function.Bijective (fderiv ℝ (directV4CollarTransition r_i ρ_k) z) := by
  have hq0 : euc4FstCLM z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hqn : 0 < ‖euc4FstCLM z‖ := norm_pos_iff.mpr hq0
  have hsq_p := directV4CollarSQ_pos_and_deriv hr0 hr8 hz.le
  have hsv_p : 0 < directV4CollarSV ρ_k ‖euc4FstCLM z‖ :=
    hρ0.trans_le (directV4CollarSV_bounds hρ0 hρ1 _).1
  let q₀ := euc4FstCLM z
  let v₀ := euc4SndCLM z
  have hqn' : 0 < ‖q₀‖ := hqn
  let F : Euc 2 → Euc 2 := fun q => (directV4CollarSQ r_i ‖q‖ / ‖q‖) • q
  have hnorm_cd : ContDiffAt ℝ ∞ (fun q : Euc 2 => ‖q‖) q₀ := contDiffAt_norm ℝ hq0
  let p0 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let L_n : Euc 2 →L[ℝ] ℝ := (q₀ 0 / ‖q₀‖) • p0 + (q₀ 1 / ‖q₀‖) • p1
  have hnsq_eq : ∀ q : Euc 2, q 0 ^ 2 + q 1 ^ 2 = ‖q‖ ^ 2 := fun q => by
    have h := EuclideanSpace.norm_sq_eq q; rw [Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hnorm_hd : HasFDerivAt (fun q : Euc 2 => ‖q‖) L_n q₀ := by
    have h0 : HasFDerivAt (fun q : Euc 2 => q 0 ^ 2) ((2 * q₀ 0) • p0) q₀ := by
      have h := (p0.hasFDerivAt (x := q₀)).pow 2
      exact h.congr_fderiv (by ext v; simp [p0])
    have h1 : HasFDerivAt (fun q : Euc 2 => q 1 ^ 2) ((2 * q₀ 1) • p1) q₀ := by
      have h := (p1.hasFDerivAt (x := q₀)).pow 2
      exact h.congr_fderiv (by ext v; simp [p1])
    have hsum : HasFDerivAt (fun q : Euc 2 => q 0 ^ 2 + q 1 ^ 2)
        ((2 * q₀ 0) • p0 + (2 * q₀ 1) • p1) q₀ := h0.add h1
    have hsqrt := (Real.hasDerivAt_sqrt (by rw [hnsq_eq q₀]; exact (sq_pos_of_pos hqn').ne')).comp_hasFDerivAt q₀ hsum
    have heq_f : ((fun x : ℝ => Real.sqrt x) ∘ fun q : Euc 2 => q 0 ^ 2 + q 1 ^ 2) = (fun q : Euc 2 => ‖q‖) := by
      funext q; simp only [Function.comp_apply, hnsq_eq q, Real.sqrt_sq (norm_nonneg q)]
    rw [heq_f] at hsqrt
    convert hsqrt using 1
    ext v
    change (q₀ 0 / ‖q₀‖) * v 0 + (q₀ 1 / ‖q₀‖) * v 1 =
      (1 / (2 * Real.sqrt (q₀ 0 ^ 2 + q₀ 1 ^ 2))) * ((2 * q₀ 0) * v 0 + (2 * q₀ 1) * v 1)
    rw [hnsq_eq q₀, Real.sqrt_sq hqn'.le]
    field_simp [hqn'.ne']
  have hsq_hd : HasFDerivAt (fun q : Euc 2 => directV4CollarSQ r_i ‖q‖)
      (deriv (directV4CollarSQ r_i) ‖q₀‖ • L_n) q₀ :=
    ((contDiff_directV4CollarSQ r_i).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt q₀ hnorm_hd
  have hinv_hd : HasFDerivAt (fun q : Euc 2 => ‖q‖⁻¹) (-(‖q₀‖ ^ 2)⁻¹ • L_n) q₀ :=
    (hasDerivAt_inv hqn'.ne').comp_hasFDerivAt q₀ hnorm_hd
  have hdiv_hd : HasFDerivAt (fun q : Euc 2 => directV4CollarSQ r_i ‖q‖ / ‖q‖)
      (((deriv (directV4CollarSQ r_i) ‖q₀‖ * ‖q₀‖ - directV4CollarSQ r_i ‖q₀‖) / ‖q₀‖ ^ 2) • L_n) q₀ := by
    have hmul := hsq_hd.mul hinv_hd
    have heq : ((fun q : Euc 2 => directV4CollarSQ r_i ‖q‖) * (fun q : Euc 2 => ‖q‖⁻¹)) =
        (fun q : Euc 2 => directV4CollarSQ r_i ‖q‖ / ‖q‖) := by
      funext q; change directV4CollarSQ r_i ‖q‖ * ‖q‖⁻¹ = _; rw [div_eq_mul_inv]
    rw [heq] at hmul
    convert hmul using 1
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    field_simp [hqn'.ne']; ring
  have hF_hd : HasFDerivAt F
      ((directV4CollarSQ r_i ‖q₀‖ / ‖q₀‖) • ContinuousLinearMap.id ℝ (Euc 2) +
        (((deriv (directV4CollarSQ r_i) ‖q₀‖ * ‖q₀‖ - directV4CollarSQ r_i ‖q₀‖) / ‖q₀‖ ^ 2) • L_n).smulRight q₀) q₀ :=
    hdiv_hd.smul (hasFDerivAt_id q₀)
  have hF_diff : DifferentiableAt ℝ F q₀ := hF_hd.differentiableAt
  -- Show `fderiv ℝ F q₀` is injective using coordinate gradient `L_n`!
  have hF_inj : Function.Injective (fderiv ℝ F q₀) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    rw [hF_hd.fderiv] at hw
    let α_w : ℝ := L_n w
    have hEq_w :
        (directV4CollarSQ r_i ‖q₀‖ / ‖q₀‖) • w +
        ((deriv (directV4CollarSQ r_i) ‖q₀‖ * ‖q₀‖ - directV4CollarSQ r_i ‖q₀‖) / ‖q₀‖ ^ 2 * α_w) • q₀ = 0 := by
      simpa only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, smul_eq_mul, α_w] using hw
    have hLn_q0 : L_n q₀ = ‖q₀‖ := by
      change q₀ 0 / ‖q₀‖ * q₀ 0 + q₀ 1 / ‖q₀‖ * q₀ 1 = ‖q₀‖
      have hqsq := hnsq_eq q₀
      field_simp [hqn'.ne']; linarith
    have hinn := congrArg L_n hEq_w
    rw [map_add, map_smul, map_smul, map_zero, hLn_q0] at hinn
    change (directV4CollarSQ r_i ‖q₀‖ / ‖q₀‖) * α_w +
      ((deriv (directV4CollarSQ r_i) ‖q₀‖ * ‖q₀‖ - directV4CollarSQ r_i ‖q₀‖) / ‖q₀‖ ^ 2 * α_w) * ‖q₀‖ = 0 at hinn
    have hsimp : deriv (directV4CollarSQ r_i) ‖q₀‖ * α_w = 0 := by
      have hsq_ne : ‖q₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 hqn'.ne'
      have h1 : (directV4CollarSQ r_i ‖q₀‖ / ‖q₀‖) * α_w +
          ((deriv (directV4CollarSQ r_i) ‖q₀‖ * ‖q₀‖ - directV4CollarSQ r_i ‖q₀‖) / ‖q₀‖ ^ 2 * α_w) * ‖q₀‖ =
          (directV4CollarSQ r_i ‖q₀‖ * ‖q₀‖ * α_w +
            (deriv (directV4CollarSQ r_i) ‖q₀‖ * ‖q₀‖ - directV4CollarSQ r_i ‖q₀‖) * α_w * ‖q₀‖) / ‖q₀‖ ^ 2 := by
        field_simp [hqn'.ne', hsq_ne]
      have h2 : (directV4CollarSQ r_i ‖q₀‖ * ‖q₀‖ * α_w +
            (deriv (directV4CollarSQ r_i) ‖q₀‖ * ‖q₀‖ - directV4CollarSQ r_i ‖q₀‖) * α_w * ‖q₀‖) / ‖q₀‖ ^ 2 =
          deriv (directV4CollarSQ r_i) ‖q₀‖ * α_w := by
        rw [div_eq_iff hsq_ne]; ring
      linarith
    have hα0 : α_w = 0 := (mul_eq_zero.mp hsimp).resolve_left hsq_p.2.2.ne'
    rw [hα0, mul_zero, zero_smul, add_zero] at hEq_w
    exact (smul_eq_zero.mp hEq_w).resolve_left (div_ne_zero hsq_p.1.ne' hqn'.ne')
  -- Now prove `fderiv ℝ (directV4CollarTransition r_i ρ_k) z` is injective!
  have hTr_cd := contDiffOn_directV4CollarTransition r_i ρ_k
  have hTr_open : IsOpen {w : Euc4 | 191 / 512 < ‖euc4FstCLM w‖} :=
    isOpen_lt continuous_const euc4FstCLM.continuous.norm
  have hTr_diff : DifferentiableAt ℝ (directV4CollarTransition r_i ρ_k) z :=
    (hTr_cd.contDiffAt (hTr_open.mem_nhds hz)).differentiableAt (by simp)
  have hfst_hd : HasFDerivAt (fun w => euc4FstCLM (directV4CollarTransition r_i ρ_k w))
      ((fderiv ℝ F q₀).comp euc4FstCLM) z := by
    have hEq : (fun w => euc4FstCLM (directV4CollarTransition r_i ρ_k w)) = F ∘ euc4FstCLM := by
      funext w; simp [directV4CollarTransition, F, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hEq]; exact hF_diff.hasFDerivAt.comp z euc4FstCLM.hasFDerivAt
  have hsv_q_diff : DifferentiableAt ℝ (fun q : Euc 2 => directV4CollarSV ρ_k ‖q‖) q₀ :=
    (((contDiff_directV4CollarSV ρ_k).contDiffAt (x := ‖q₀‖)).comp q₀ hnorm_cd).differentiableAt (by simp)
  have hs_hd : HasFDerivAt (fun w => directV4CollarSV ρ_k ‖euc4FstCLM w‖)
      ((fderiv ℝ (fun q : Euc 2 => directV4CollarSV ρ_k ‖q‖) q₀).comp euc4FstCLM) z := by
    change HasFDerivAt ((fun q : Euc 2 => directV4CollarSV ρ_k ‖q‖) ∘ euc4FstCLM) _ z
    exact hsv_q_diff.hasFDerivAt.comp z euc4FstCLM.hasFDerivAt
  have hsnd_hd : HasFDerivAt (fun w => euc4SndCLM (directV4CollarTransition r_i ρ_k w))
      (directV4CollarSV ρ_k ‖q₀‖ • euc4SndCLM +
        ((fderiv ℝ (fun q : Euc 2 => directV4CollarSV ρ_k ‖q‖) q₀).comp euc4FstCLM).smulRight v₀) z := by
    have hEq : (fun w => euc4SndCLM (directV4CollarTransition r_i ρ_k w)) =
        fun w => directV4CollarSV ρ_k ‖euc4FstCLM w‖ • euc4SndCLM w := by
      funext w; simp [directV4CollarTransition, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hEq]
    exact hs_hd.smul euc4SndCLM.hasFDerivAt
  have hinj : Function.Injective (fderiv ℝ (directV4CollarTransition r_i ρ_k) z) := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    have h1 := congrArg euc4FstCLM hd
    have h1' : euc4FstCLM (fderiv ℝ (directV4CollarTransition r_i ρ_k) z d) = fderiv ℝ F q₀ (euc4FstCLM d) := by
      have hu := (euc4FstCLM.hasFDerivAt.comp z hTr_diff.hasFDerivAt).unique hfst_hd
      exact congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L d) hu
    rw [h1', map_zero] at h1
    have hd1 : euc4FstCLM d = 0 := hF_inj (by rwa [map_zero])
    have h2 := congrArg euc4SndCLM hd
    have h2' : euc4SndCLM (fderiv ℝ (directV4CollarTransition r_i ρ_k) z d) =
        directV4CollarSV ρ_k ‖q₀‖ • euc4SndCLM d +
          (fderiv ℝ (fun q : Euc 2 => directV4CollarSV ρ_k ‖q‖) q₀ (euc4FstCLM d)) • v₀ := by
      have hu := (euc4SndCLM.hasFDerivAt.comp z hTr_diff.hasFDerivAt).unique hsnd_hd
      exact congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L d) hu
    rw [h2', hd1, map_zero, zero_smul, add_zero, map_zero] at h2
    have hd2 : euc4SndCLM d = 0 := (smul_eq_zero.mp h2).resolve_left hsv_p.ne'
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod d]
    change euc2ProdToEuc4 (euc4FstCLM d, euc4SndCLM d) = 0
    rw [hd1, hd2]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private lemma directV4CollarTransition_injOn
    {r_i ρ_k : ℝ} (hr0 : 0 < r_i) (hr8 : r_i ≤ 1 / 8) (hρ0 : 0 < ρ_k) (hρ1 : ρ_k ≤ 1) :
    Set.InjOn (directV4CollarTransition r_i ρ_k) {z : Euc4 | 191 / 512 < ‖euc4FstCLM z‖} := by
  intro z₁ hz₁ z₂ hz₂ hEq
  have hz1_gt : 191 / 512 < ‖euc4FstCLM z₁‖ := hz₁
  have hz2_gt : 191 / 512 < ‖euc4FstCLM z₂‖ := hz₂
  have hq1 : 0 < ‖euc4FstCLM z₁‖ := by linarith
  have hq2 : 0 < ‖euc4FstCLM z₂‖ := by linarith
  have h1 : (directV4CollarSQ r_i ‖euc4FstCLM z₁‖ / ‖euc4FstCLM z₁‖) • euc4FstCLM z₁ =
      (directV4CollarSQ r_i ‖euc4FstCLM z₂‖ / ‖euc4FstCLM z₂‖) • euc4FstCLM z₂ := by
    have := congrArg euc4FstCLM hEq
    simpa [directV4CollarTransition, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
  have h2 : directV4CollarSV ρ_k ‖euc4FstCLM z₁‖ • euc4SndCLM z₁ =
      directV4CollarSV ρ_k ‖euc4FstCLM z₂‖ • euc4SndCLM z₂ := by
    have := congrArg euc4SndCLM hEq
    simpa [directV4CollarTransition, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
  have hn1 : ‖(directV4CollarSQ r_i ‖euc4FstCLM z₁‖ / ‖euc4FstCLM z₁‖) • euc4FstCLM z₁‖ =
      directV4CollarSQ r_i ‖euc4FstCLM z₁‖ := by
    have hsp := (directV4CollarSQ_pos_and_deriv hr0 hr8 hz1_gt.le).1
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hsp.le hq1.le), div_mul_cancel₀ _ hq1.ne']
  have hn2 : ‖(directV4CollarSQ r_i ‖euc4FstCLM z₂‖ / ‖euc4FstCLM z₂‖) • euc4FstCLM z₂‖ =
      directV4CollarSQ r_i ‖euc4FstCLM z₂‖ := by
    have hsp := (directV4CollarSQ_pos_and_deriv hr0 hr8 hz2_gt.le).1
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hsp.le hq2.le), div_mul_cancel₀ _ hq2.ne']
  have hsq_eq : directV4CollarSQ r_i ‖euc4FstCLM z₁‖ = directV4CollarSQ r_i ‖euc4FstCLM z₂‖ := by
    rw [← hn1, ← hn2, h1]
  have hnorm_eq : ‖euc4FstCLM z₁‖ = ‖euc4FstCLM z₂‖ :=
    (directV4CollarSQ_strictMono hr0 hr8).injOn hz1_gt.le hz2_gt.le hsq_eq
  have hsp1 := (directV4CollarSQ_pos_and_deriv hr0 hr8 hz1_gt.le).1
  rw [hnorm_eq] at h1 h2
  have hfst_eq : euc4FstCLM z₁ = euc4FstCLM z₂ :=
    smul_right_injective (Euc 2) (div_ne_zero (by rw [← hnorm_eq]; exact hsp1.ne') hq2.ne') h1
  have hsv_pos : 0 < directV4CollarSV ρ_k ‖euc4FstCLM z₂‖ :=
    hρ0.trans_le (directV4CollarSV_bounds hρ0 hρ1 _).1
  have hsnd_eq : euc4SndCLM z₁ = euc4SndCLM z₂ :=
    smul_right_injective (Euc 2) hsv_pos.ne' h2
  rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
  change euc2ProdToEuc4 (euc4FstCLM z₁, euc4SndCLM z₁) = euc2ProdToEuc4 (euc4FstCLM z₂, euc4SndCLM z₂)
  rw [hfst_eq, hsnd_eq]

/-- Inner radial reflection map `u(q) = tgReflX2D b_q (((2 - 4 * ‖q‖) / ‖q‖) • q)` sending
`‖q‖ = 1/4 ↦ ‖u‖ = 1` and `‖q‖ = 3/8 ↦ ‖u‖ = 1/2`. -/
def directV4InnerRadial (b_q : Bool) (q : Euc 2) : Euc 2 :=
  tgReflX2D b_q (((2 - 4 * ‖q‖) / ‖q‖) • q)

private lemma directV4InnerRadial_norm (b_q : Bool) {q : Euc 2} (hq0 : 0 < ‖q‖) (hq2 : ‖q‖ < 1 / 2) :
    ‖directV4InnerRadial b_q q‖ = 2 - 4 * ‖q‖ := by
  unfold directV4InnerRadial
  rw [directV4_norm_tgReflX2D, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hq0.le),
    div_mul_cancel₀ _ hq0.ne']

private lemma directV4InnerRadial_invol_on_annulus (b_q : Bool) {q : Euc 2}
    (hq0 : 0 < ‖q‖) (hq2 : ‖q‖ < 1 / 2) :
    let u := directV4InnerRadial b_q q
    tgReflX2D b_q (((2 - ‖u‖) / (4 * ‖u‖)) • u) = q := by
  intro u
  have hu_n : ‖u‖ = 2 - 4 * ‖q‖ := directV4InnerRadial_norm b_q hq0 hq2
  rw [hu_n]
  dsimp only [u, directV4InnerRadial]
  rw [map_smul, directV4_tgReflX2D_invol, smul_smul]
  have hc : (2 - (2 - 4 * ‖q‖)) / (4 * (2 - 4 * ‖q‖)) * ((2 - 4 * ‖q‖) / ‖q‖) = 1 := by
    field_simp [hq0.ne', (show (2 : ℝ) - 4 * ‖q‖ ≠ 0 by linarith)]
    ring
  rw [hc, one_smul]

private lemma contDiffOn_directV4InnerRadial (b_q : Bool) :
    ContDiffOn ℝ ∞ (directV4InnerRadial b_q) {q : Euc 2 | 0 < ‖q‖} := by
  have hnorm : ContDiffOn ℝ ∞ (fun q : Euc 2 => ‖q‖) {q : Euc 2 | 0 < ‖q‖} := fun q hq =>
    (contDiffAt_norm ℝ (norm_pos_iff.mp hq)).contDiffWithinAt
  have hsc : ContDiffOn ℝ ∞ (fun q : Euc 2 => (2 - 4 * ‖q‖) / ‖q‖) {q : Euc 2 | 0 < ‖q‖} :=
    (contDiffOn_const.sub (contDiffOn_const.mul hnorm)).div hnorm (fun q hq => ne_of_gt hq)
  exact (tgReflX2D b_q).contDiff.comp_contDiffOn (hsc.smul contDiffOn_id)

private lemma directV4InnerRadial_bijective_fderiv (b_q : Bool) {q : Euc 2}
    (hq0 : 0 < ‖q‖) (hq2 : ‖q‖ < 1 / 2) :
    Function.Bijective (fderiv ℝ (directV4InnerRadial b_q) q) := by
  let invR : Euc 2 → Euc 2 := fun u => tgReflX2D b_q (((2 - ‖u‖) / (4 * ‖u‖)) • u)
  have hu_pos : 0 < ‖directV4InnerRadial b_q q‖ := by
    rw [directV4InnerRadial_norm b_q hq0 hq2]; linarith
  have hinv_cd : ContDiffAt ℝ ∞ invR (directV4InnerRadial b_q q) := by
    have hnorm : ContDiffAt ℝ ∞ (fun u : Euc 2 => ‖u‖) (directV4InnerRadial b_q q) :=
      contDiffAt_norm ℝ (norm_pos_iff.mp hu_pos)
    have hsc : ContDiffAt ℝ ∞ (fun u : Euc 2 => (2 - ‖u‖) / (4 * ‖u‖)) (directV4InnerRadial b_q q) :=
      (contDiffAt_const.sub hnorm).div (contDiffAt_const.mul hnorm) (by positivity)
    exact (tgReflX2D b_q).contDiff.contDiffAt.comp _ (hsc.smul contDiffAt_id)
  have hopen : IsOpen {x : Euc 2 | 0 < ‖x‖ ∧ ‖x‖ < 1 / 2} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hdiff : DifferentiableAt ℝ (directV4InnerRadial b_q) q :=
    ((contDiffOn_directV4InnerRadial b_q).contDiffAt
      ((isOpen_lt continuous_const continuous_norm).mem_nhds hq0)).differentiableAt (by simp)
  have hev : (invR ∘ directV4InnerRadial b_q) =ᶠ[𝓝 q] id :=
    Filter.eventually_of_mem (hopen.mem_nhds ⟨hq0, hq2⟩) fun x hx =>
      directV4InnerRadial_invol_on_annulus b_q hx.1 hx.2
  have hcomp : (fderiv ℝ invR (directV4InnerRadial b_q q)).comp (fderiv ℝ (directV4InnerRadial b_q) q) =
      ContinuousLinearMap.id ℝ (Euc 2) := by
    rw [← fderiv_comp q (hinv_cd.differentiableAt (by simp)) hdiff, hev.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (directV4InnerRadial b_q) q) := fun v₁ v₂ hv => by
    have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v₁) hcomp
    have h2 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v₂) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, ← h2, hv]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

set_option maxHeartbeats 1200000 in
/-- **Master Single-Neck Tube-to-Parallel-Torus Gluing Theorem (`directV4_glue_tube_onto_parTorus`)**:
Given:
- A scaled matched tube neck `ψ_tube (u, v)` defined on an open `U_psi ⊇ {63/128 ≤ ‖u‖ ≤ 129/128, ‖v‖ ≤ 9/8}`
  (built directly from `exists_matched_tubeNeck4D_disj` with `v ↦ (ρ_k / ρ_i) • v`!),
- The lifted parallel torus `T := swarmLiftParTorus Qv hLift l (!sgnV1) hα16 hρp0 hρp32`,
- Start-collar matching with `F_base (u_k + r_i • u, v)` on `63/64 ≤ ‖u‖ ≤ 129/128, ‖v‖ ≤ 9/8`,
- End-collar matching with `T.torusMap (torusChordMap (r_i • tgReflX2D b_q (((3/2 - ‖u‖)/‖u‖) • u), ρ_k • v))`
  on `63/128 ≤ ‖u‖ ≤ 65/128, ‖v‖ ≤ 9/8`,
- Disjointness of `ψ_tube '' {1/2 < ‖u‖ ≤ 1, ‖v‖ ≤ 1}` from `T.torusMap '' {z ∈ swarmFullThickTorus4D | (z ∈ torusChordMap '' (ball 0 (r_H / 2) × closedBall 0 1) → r_i ≤ ‖q‖ ∧ ‖v‖ ≤ ρ_k) ∧ (z ∉ torusChordMap '' (ball 0 r_i × closedBall 0 1))}`,

constructs a SINGLE `C^∞`, everywhere-regular, globally injective `torusMap : torusOpenDom → M`
with `modelPuncturedTorus4D ⊆ torusOpenDom` and `seamParam : BoundaryS1 ≃ₜ torusPuncturedBdry`
satisfying:
1. Exact start-seam gluing `hseam_glue` with `F_base` at `(u_k, r_i)`,
2. Exact open seam neighborhood `hseam_open` with `F_base`,
3. Exact `basisA` / `basisB` matching with `T.torusMap` (hence with `SmoothCap4D.swarmParSubCap (!sgnV1)`!),
4. Exact image containment inside `ψ_tube '' {1/2 ≤ ‖u‖ ≤ 1, ‖v‖ ≤ 1} ∪ T.torusMap '' {z ∈ swarmFullThickTorus4D | z ∉ torusChordMap '' (ball 0 r_i × closedBall 0 1)}`! -/
theorem directV4_glue_tube_onto_parTorus
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v4 η P) (hLift : SwarmCliffordModelLiftEq Qv)
    (l : Qv.Q.S.κ) (b_q sgnV1 : Bool)
    {α ρ_par : ℝ} (hα16 : |α| ≤ 1 / 16) (hρp0 : 0 < ρ_par) (hρp32 : ρ_par ≤ 1 / 32)
    {r_i r_H ρ_k : ℝ} (hr0 : 0 < r_i) (hr8 : r_i ≤ 1 / 8)
    (hrH_le : r_H ≤ 1 / 2) (_hr_lt_rH : r_i < r_H / 4)
    (hρk0 : 0 < ρ_k) (hρk1 : ρ_k ≤ 1)
    {u_k : Euc 2} (hu_k_in : ‖u_k‖ + r_i < 1)
    {F_base : Euc4 → M}
    {U_psi : Set Euc4} {ψ_tube : Euc4 → M}
    (hUpsi_open : IsOpen U_psi)
    (hUpsi_sub : ∀ u v : Euc 2, 63 / 128 ≤ ‖u‖ → ‖u‖ ≤ 129 / 128 → ‖v‖ ≤ 9 / 8 →
      euc2ProdToEuc4 (u, v) ∈ U_psi)
    (hψ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ψ_tube U_psi)
    (hψ_bij : ∀ w ∈ U_psi, Function.Bijective (fderiv ℝ (chartAt Euc4 (ψ_tube w) ∘ ψ_tube) w))
    (hψ_inj : Set.InjOn ψ_tube U_psi)
    (hψ_start : ∀ u v : Euc 2, 63 / 64 ≤ ‖u‖ → ‖u‖ ≤ 129 / 128 → ‖v‖ ≤ 9 / 8 →
      ψ_tube (euc2ProdToEuc4 (u, v)) = F_base (euc2ProdToEuc4 (u_k + r_i • u, v)))
    (hψ_end : ∀ u v : Euc 2, 63 / 128 ≤ ‖u‖ → ‖u‖ ≤ 65 / 128 → ‖v‖ ≤ 9 / 8 →
      ψ_tube (euc2ProdToEuc4 (u, v)) =
        (swarmLiftParTorus Qv hLift l (!sgnV1) hα16 hρp0 hρp32).torusMap
          (torusChordMap (euc2ProdToEuc4
            (r_i • tgReflX2D b_q (((3 / 2 - ‖u‖) * ‖u‖⁻¹) • u), ρ_k • v))))
    (hψ_disj_end_near : ∀ u v u_e w_e : Euc 2, 1 / 2 < ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      r_i ≤ ‖u_e‖ → ‖u_e‖ ≤ r_H / 2 → ‖w_e‖ ≤ ρ_k →
      ψ_tube (euc2ProdToEuc4 (u, v)) ≠
        (swarmLiftParTorus Qv hLift l (!sgnV1) hα16 hρp0 hρp32).torusMap
          (torusChordMap (euc2ProdToEuc4 (u_e, w_e))))
    (hψ_disj_end_far : ∀ u v : Euc 2, 1 / 2 < ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      ∀ z ∈ swarmFullThickTorus4D,
        (∀ q w : Euc 2, ‖q‖ < r_H / 2 → ‖w‖ ≤ 1 → z ≠ torusChordMap (euc2ProdToEuc4 (q, w))) →
        ψ_tube (euc2ProdToEuc4 (u, v)) ≠
          (swarmLiftParTorus Qv hLift l (!sgnV1) hα16 hρp0 hρp32).torusMap z) :
    let T := swarmLiftParTorus Qv hLift l (!sgnV1) hα16 hρp0 hρp32
    ∃ (torusMap : Euc4 → M) (torusOpenDom : Set Euc4) (seamParam : BoundaryS1 ≃ₜ torusPuncturedBdry),
      IsOpen torusOpenDom ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ torusMap torusOpenDom ∧
      (∀ z ∈ torusOpenDom, Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap z) ∘ torusMap) z)) ∧
      modelPuncturedTorus4D ⊆ torusOpenDom ∧
      Set.InjOn torusMap modelPuncturedTorus4D ∧
      (∀ p : attachingRegion,
        F_base (handleToEuc4 (⟨u_k + r_i • (p.1.1 : Euc 2), by
          rw [mem_closedBall_zero_iff]
          calc ‖u_k + r_i • (p.1.1 : Euc 2)‖ ≤ ‖u_k‖ + ‖r_i • (p.1.1 : Euc 2)‖ := norm_add_le _ _
            _ = ‖u_k‖ + r_i := by rw [norm_smul, Real.norm_of_nonneg hr0.le, mem_sphere_zero_iff_norm.mp p.2, mul_one]
            _ ≤ 1 := hu_k_in.le⟩, p.1.2)) =
        torusMap (torusThickMap
          (seamParam ⟨p.1.1.1, p.2⟩).1.1.1
          (seamParam ⟨p.1.1.1, p.2⟩).1.2.1
          p.1.2.1)) ∧
      (∀ p : attachingRegion, torusMap (torusBasisAMap p) = T.torusMap (torusBasisAMap p)) ∧
      (∀ p : attachingRegion, torusMap (torusBasisBMap p) = T.torusMap (torusBasisBMap p)) ∧
      (torusMap '' modelPuncturedTorus4D ⊆
        (ψ_tube '' {w : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ 1 ∧
          ‖(euc4ToEuc2Prod w).2‖ ≤ 1}) ∪
        (T.torusMap '' {z ∈ swarmFullThickTorus4D |
          (∀ q w : Euc 2, ‖q‖ < r_i → ‖w‖ ≤ 1 → z ≠ torusChordMap (euc2ProdToEuc4 (q, w))) ∧
          (∀ q w : Euc 2, ‖q‖ < 7 / 16 → ‖w‖ ≤ 1 → z = torusChordMap (euc2ProdToEuc4 (q, w)) → ‖w‖ ≤ ρ_k)})) ∧
      (∀ u v : Euc 2, 127 / 512 < ‖u‖ → ‖u‖ < 65 / 256 → ‖v‖ < 9 / 8 →
        torusChordMap (euc2ProdToEuc4 (u, v)) ∈ torusOpenDom ∧
        torusMap (torusChordMap (euc2ProdToEuc4 (u, v))) =
          F_base (euc2ProdToEuc4 (u_k + r_i • directV4InnerRadial b_q u, v))) := by
  classical
  intro T
  -- Define the 3 open sets covering `modelPuncturedTorus4D`!
  let U_ch : Set Euc4 :=
    torusThickOpenDom ∩ {z | -1 < (torusThickInvTheta z) 0 ∧ -1 < (torusThickInvPhi z) 0}
  have hUch_open : IsOpen U_ch :=
    contDiffOn_torusThickInv.continuousOn.isOpen_inter_preimage isOpen_torusThickOpenDom
      ((isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_fst)).inter
       (isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
         (continuous_fst.comp continuous_snd))))
  let U_inner : Set Euc4 :=
    U_ch ∩ {z | 127 / 512 < ‖directV4ChordQ z‖ ∧ ‖directV4ChordQ z‖ < 193 / 512 ∧ ‖torusThickInvV z‖ < 9 / 8}
  let f_inner : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (directV4InnerRadial b_q (directV4ChordQ z), torusThickInvV z)
  let f_mid : Euc4 → Euc4 := fun z => torusChordMap (directV4CollarTransition r_i ρ_k (directV4ChordInv z))
  let U_mid_base : Set Euc4 :=
    U_ch ∩ {z | 191 / 512 < ‖directV4ChordQ z‖ ∧ ‖directV4ChordQ z‖ < 3 / 4 ∧ ‖torusThickInvV z‖ < 9 / 8}
  let U_mid : Set Euc4 := U_mid_base ∩ f_mid ⁻¹' T.torusOpenDom
  let U_far : Set Euc4 :=
    T.torusOpenDom ∩
      (torusThickOpenDom ∩
        {z | (3 / 8 : ℝ) < ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2})
  have hUinner_open : IsOpen U_inner := by
    have hEq : U_inner = U_ch ∩ directV4ChordInv ⁻¹'
        {w : Euc4 | (127 / 512 < ‖euc4FstCLM w‖ ∧ ‖euc4FstCLM w‖ < 193 / 512) ∧ ‖euc4SndCLM w‖ < 9 / 8} := by
      ext z; simp [U_inner, directV4ChordInv, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, and_assoc]
    rw [hEq]
    exact directV4_contDiffOn_chordInv.continuousOn.isOpen_inter_preimage hUch_open
      (((isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
        (isOpen_lt euc4FstCLM.continuous.norm continuous_const)).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hUmid_base_open : IsOpen U_mid_base := by
    have hEq : U_mid_base = U_ch ∩ directV4ChordInv ⁻¹'
        {w : Euc4 | (191 / 512 < ‖euc4FstCLM w‖ ∧ ‖euc4FstCLM w‖ < 3 / 4) ∧ ‖euc4SndCLM w‖ < 9 / 8} := by
      ext z; simp [U_mid_base, directV4ChordInv, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, and_assoc]
    rw [hEq]
    exact directV4_contDiffOn_chordInv.continuousOn.isOpen_inter_preimage hUch_open
      (((isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
        (isOpen_lt euc4FstCLM.continuous.norm continuous_const)).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hfmid_cd : ContDiffOn ℝ ∞ f_mid U_mid_base := by
    have h1 : ContDiffOn ℝ ∞ (fun z => directV4CollarTransition r_i ρ_k (directV4ChordInv z)) U_mid_base :=
      (contDiffOn_directV4CollarTransition r_i ρ_k).comp
        (directV4_contDiffOn_chordInv.mono (inter_subset_left : U_mid_base ⊆ U_ch))
        (fun z hz => by
          change 191 / 512 < ‖euc4FstCLM (directV4ChordInv z)‖
          simpa [directV4ChordInv, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hz.2.1)
    exact directV4_contDiffOn_chordMap.comp h1 (fun z hz => by
      have hq_lo : 191 / 512 < ‖directV4ChordQ z‖ := hz.2.1
      have hq_hi : ‖directV4ChordQ z‖ < 3 / 4 := hz.2.2.1
      have hv_hi : ‖torusThickInvV z‖ < 9 / 8 := hz.2.2.2
      have hsp := directV4CollarSQ_pos_and_deriv hr0 hr8 hq_lo.le
      have hsv := directV4CollarSV_bounds hρk0 hρk1 ‖directV4ChordQ z‖
      have hqn : 0 < ‖directV4ChordQ z‖ := by linarith
      have hA : euc4FstCLM (directV4ChordInv z) = directV4ChordQ z := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (directV4ChordQ z, torusThickInvV z))).1 = _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hB : euc4SndCLM (directV4ChordInv z) = torusThickInvV z := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (directV4ChordQ z, torusThickInvV z))).2 = _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      constructor
      · change ‖(euc4ToEuc2Prod (directV4CollarTransition r_i ρ_k (directV4ChordInv z))).1‖ < 1
        unfold directV4CollarTransition
        rw [hA, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hsp.1.le hqn.le), div_mul_cancel₀ _ hqn.ne']
        linarith [hsp.2.1]
      · change ‖(euc4ToEuc2Prod (directV4CollarTransition r_i ρ_k (directV4ChordInv z))).2‖ < 5 / 4
        unfold directV4CollarTransition
        rw [hA, hB, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [norm_smul, Real.norm_of_nonneg (hρk0.le.trans hsv.1)]
        nlinarith [norm_nonneg (torusThickInvV z)])
  have hUmid_open : IsOpen U_mid :=
    hfmid_cd.continuousOn.isOpen_inter_preimage hUmid_base_open T.htor_open
  have hUfar_open : IsOpen U_far := by
    have hcont : ContinuousOn (fun z => ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi z - torusBaseE0‖ ^ 2) torusThickOpenDom :=
      (((contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn.sub continuousOn_const).norm.pow 2).add
        ((((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn.sub
          continuousOn_const).norm.pow 2)
    exact T.htor_open.inter (hcont.isOpen_inter_preimage isOpen_torusThickOpenDom
      (isOpen_lt continuous_const continuous_id))
  let torusOpenDom : Set Euc4 := U_inner ∪ U_mid ∪ U_far
  have hdom_open : IsOpen torusOpenDom := (hUinner_open.union hUmid_open).union hUfar_open
  let torusMap : Euc4 → M := fun z =>
    if z ∈ U_inner then ψ_tube (f_inner z)
    else if z ∈ U_mid then T.torusMap (f_mid z)
    else T.torusMap z
  -- Overlap Agreement 1: `U_inner ∩ U_mid` (`191/512 < ‖q‖ < 193/512`)!
  have hoverlap_12 : ∀ z ∈ U_inner ∩ U_mid, ψ_tube (f_inner z) = T.torusMap (f_mid z) := by
    intro z ⟨hz1, hz2⟩
    have hq_lo : 191 / 512 < ‖directV4ChordQ z‖ := hz2.1.2.1
    have hq_hi : ‖directV4ChordQ z‖ < 193 / 512 := hz1.2.2.1
    have hv_hi : ‖torusThickInvV z‖ < 9 / 8 := hz1.2.2.2
    have hq0 : 0 < ‖directV4ChordQ z‖ := by linarith
    have hq2 : ‖directV4ChordQ z‖ < 1 / 2 := by linarith
    have hu_n : ‖directV4InnerRadial b_q (directV4ChordQ z)‖ = 2 - 4 * ‖directV4ChordQ z‖ :=
      directV4InnerRadial_norm b_q hq0 hq2
    have h1 := hψ_end (directV4InnerRadial b_q (directV4ChordQ z)) (torusThickInvV z)
      (by rw [hu_n]; linarith) (by rw [hu_n]; linarith) hv_hi.le
    change ψ_tube (euc2ProdToEuc4 (directV4InnerRadial b_q (directV4ChordQ z), torusThickInvV z)) = _
    rw [h1]
    congr 2
    have hA : euc4FstCLM (directV4ChordInv z) = directV4ChordQ z := by
      simp [directV4ChordInv, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hB : euc4SndCLM (directV4ChordInv z) = torusThickInvV z := by
      simp [directV4ChordInv, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    dsimp only [f_mid, directV4CollarTransition]
    rw [hA, hB, directV4CollarSQ_eq_left hq_hi.le, directV4CollarSV_eq_left (by linarith)]
    congr 1; refine Prod.ext ?_ rfl
    rw [hu_n]
    dsimp only [directV4InnerRadial]
    rw [map_smul, directV4_tgReflX2D_invol, smul_smul, smul_smul]
    congr 1
    field_simp [hq0.ne', (show (2 : ℝ) - 4 * ‖directV4ChordQ z‖ ≠ 0 by linarith)]
    ring
  -- Overlap Agreement 2: `U_mid ∩ U_far` (`‖q‖ ≥ 1/2`)!
  have hoverlap_23 : ∀ z ∈ U_mid ∩ U_far, T.torusMap (f_mid z) = T.torusMap z := by
    intro z ⟨hz2, hz3⟩
    have hsq : ‖directV4ChordQ z‖ ^ 2 =
        ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 :=
      directV4_norm_sq_chordQ hz2.1.1.1 hz2.1.1.2.1 hz2.1.1.2.2
    have hq_ge : (1 / 2 : ℝ) ≤ ‖directV4ChordQ z‖ := by
      have hgt : (3 / 8 : ℝ) < ‖directV4ChordQ z‖ ^ 2 := hsq ▸ hz3.2.2
      nlinarith [norm_nonneg (directV4ChordQ z)]
    have hf_eq : f_mid z = z := by
      dsimp only [f_mid, directV4CollarTransition]
      have h1 : euc4FstCLM (directV4ChordInv z) = directV4ChordQ z := by
        simp [directV4ChordInv, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      have h2 : euc4SndCLM (directV4ChordInv z) = torusThickInvV z := by
        simp [directV4ChordInv, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [h1, h2, directV4CollarSQ_eq_right (by linarith), directV4CollarSV_eq_right hq_ge,
        div_self (by linarith : ‖directV4ChordQ z‖ ≠ 0), one_smul, one_smul]
      exact directV4_chordMap_rightInverse hz2.1.1.1 hz2.1.1.2.1 hz2.1.1.2.2
    rw [hf_eq]
  -- Disjointness `U_inner ∩ U_far = ∅`!
  have hdisj_13 : Disjoint U_inner U_far := by
    rw [Set.disjoint_left]
    intro z hz1 hz3
    have hsq := directV4_norm_sq_chordQ hz1.1.1 hz1.1.2.1 hz1.1.2.2
    have hlt : ‖directV4ChordQ z‖ < 193 / 512 := hz1.2.2.1
    have hgt : (3 / 8 : ℝ) < ‖directV4ChordQ z‖ ^ 2 := hsq ▸ hz3.2.2
    nlinarith [norm_nonneg (directV4ChordQ z)]
  -- Piece equalities on the 3 open sets:
  have heq_inner : ∀ z ∈ U_inner, torusMap z = ψ_tube (f_inner z) := fun z hz => by
    dsimp only [torusMap]; rw [ite_eq_left hz]
  have heq_mid : ∀ z ∈ U_mid, torusMap z = T.torusMap (f_mid z) := fun z hz => by
    dsimp only [torusMap]
    by_cases h1 : z ∈ U_inner
    · rw [ite_eq_left h1]; exact hoverlap_12 z ⟨h1, hz⟩
    · rw [ite_eq_right h1, ite_eq_left hz]
  have heq_far : ∀ z ∈ U_far, torusMap z = T.torusMap z := fun z hz => by
    dsimp only [torusMap]
    have h1 : z ∉ U_inner := fun h => Set.disjoint_left.mp hdisj_13 h hz
    by_cases h2 : z ∈ U_mid
    · rw [ite_eq_right h1, ite_eq_left h2]; exact hoverlap_23 z ⟨h2, hz⟩
    · rw [ite_eq_right h1, ite_eq_right h2]
  -- Smoothness & bijective `fderiv` on each of the 3 open sets:
  have hfinner_cd : ContDiffOn ℝ ∞ f_inner U_inner := by
    have hQ_cd : ContDiffOn ℝ ∞ directV4ChordQ U_inner :=
      euc4FstCLM.contDiff.comp_contDiffOn (directV4_contDiffOn_chordInv.mono (inter_subset_left : U_inner ⊆ U_ch))
    have hV_cd : ContDiffOn ℝ ∞ torusThickInvV U_inner :=
      euc4SndCLM.contDiff.comp_contDiffOn (directV4_contDiffOn_chordInv.mono (inter_subset_left : U_inner ⊆ U_ch))
    exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
      (((contDiffOn_directV4InnerRadial b_q).comp hQ_cd (fun z hz => by
        change 0 < ‖directV4ChordQ z‖; linarith [hz.2.1])).prodMk hV_cd)
  have hfinner_maps : MapsTo f_inner U_inner U_psi := fun z hz => by
    have hq0 : 0 < ‖directV4ChordQ z‖ := by linarith [hz.2.1]
    have hq2 : ‖directV4ChordQ z‖ < 1 / 2 := by linarith [hz.2.2.1]
    have hu_n := directV4InnerRadial_norm b_q hq0 hq2
    exact hUpsi_sub _ _ (by rw [hu_n]; linarith [hz.2.2.1]) (by rw [hu_n]; linarith [hz.2.1]) hz.2.2.2.le
  have hfinner_bij : ∀ z ∈ U_inner, Function.Bijective (fderiv ℝ f_inner z) := fun z hz => by
    let F_in : Euc4 → Euc4 := fun w => euc2ProdToEuc4 (directV4InnerRadial b_q (euc4FstCLM w), euc4SndCLM w)
    have hEq : f_inner = F_in ∘ directV4ChordInv := by
      funext w; simp [f_inner, F_in, directV4ChordInv, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hch_bij : Function.Bijective (fderiv ℝ directV4ChordInv z) := by
      have hinv_mem : directV4ChordInv z ∈ directV4ChordDom := by
        refine ⟨?_, ?_⟩
        · simpa [directV4ChordInv, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hz.2.2.1.trans (by norm_num)
        · simpa [directV4ChordInv, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hz.2.2.2.trans (by norm_num)
      exact bijective_fderiv_of_local_leftInverse_A3
        ((directV4_contDiffOn_chordInv.contDiffAt (hUch_open.mem_nhds hz.1)).differentiableAt (by simp))
        ((directV4_contDiffOn_chordMap.contDiffAt (isOpen_directV4ChordDom.mem_nhds hinv_mem)).differentiableAt (by simp))
        (Filter.eventually_of_mem (hUch_open.mem_nhds hz.1) fun w hw => directV4_chordMap_rightInverse hw.1 hw.2.1 hw.2.2)
    have hq0 : 0 < ‖directV4ChordQ z‖ := by linarith [hz.2.1]
    have hq2 : ‖directV4ChordQ z‖ < 1 / 2 := by linarith [hz.2.2.1]
    have hR_bij := directV4InnerRadial_bijective_fderiv b_q hq0 hq2
    have hFin_bij : Function.Bijective (fderiv ℝ F_in (directV4ChordInv z)) := by
      have hFin_cd : ContDiffAt ℝ ∞ F_in (directV4ChordInv z) :=
        euc2ProdToEuc4CLM.contDiff.contDiffAt.comp _
          ((((contDiffOn_directV4InnerRadial b_q).contDiffAt
            ((isOpen_lt continuous_const continuous_norm).mem_nhds (by
              simpa [directV4ChordInv, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hq0))).comp _
            euc4FstCLM.contDiff.contDiffAt).prodMk euc4SndCLM.contDiff.contDiffAt)
      have hFin_diff := hFin_cd.differentiableAt (by simp)
      have hR_diff : DifferentiableAt ℝ (directV4InnerRadial b_q) (directV4ChordQ z) :=
        ((contDiffOn_directV4InnerRadial b_q).contDiffAt
          ((isOpen_lt continuous_const continuous_norm).mem_nhds hq0)).differentiableAt (by simp)
      have hfst : HasFDerivAt (fun w => euc4FstCLM (F_in w))
          ((fderiv ℝ (directV4InnerRadial b_q) (directV4ChordQ z)).comp euc4FstCLM) (directV4ChordInv z) := by
        have hE : (fun w => euc4FstCLM (F_in w)) = directV4InnerRadial b_q ∘ euc4FstCLM := by
          funext w; simp [F_in, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hE]
        exact (by simpa [directV4ChordInv, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hR_diff.hasFDerivAt :
          HasFDerivAt (directV4InnerRadial b_q) (fderiv ℝ (directV4InnerRadial b_q) (directV4ChordQ z))
            (euc4FstCLM (directV4ChordInv z))).comp _ euc4FstCLM.hasFDerivAt
      have hsnd : HasFDerivAt (fun w => euc4SndCLM (F_in w)) euc4SndCLM (directV4ChordInv z) := by
        have hE : (fun w => euc4SndCLM (F_in w)) = euc4SndCLM := by
          funext w; simp [F_in, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hE]; exact euc4SndCLM.hasFDerivAt
      have hinj : Function.Injective (fderiv ℝ F_in (directV4ChordInv z)) := by
        rw [injective_iff_map_eq_zero]; intro d hd
        have h1 : fderiv ℝ (directV4InnerRadial b_q) (directV4ChordQ z) (euc4FstCLM d) = 0 := by
          have hu := (euc4FstCLM.hasFDerivAt.comp _ hFin_diff.hasFDerivAt).unique hfst
          have := congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L d) hu
          simpa [hd] using this.symm
        have h2 : euc4SndCLM d = 0 := by
          have hu := (euc4SndCLM.hasFDerivAt.comp _ hFin_diff.hasFDerivAt).unique hsnd
          have := congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L d) hu
          simpa [hd] using this.symm
        have hd1 : euc4FstCLM d = 0 := hR_bij.1 (by rwa [map_zero])
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod d]
        change euc2ProdToEuc4 (euc4FstCLM d, euc4SndCLM d) = 0
        rw [hd1, h2]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hFin_diff : DifferentiableAt ℝ F_in (directV4ChordInv z) :=
      (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp _
        ((((contDiffOn_directV4InnerRadial b_q).contDiffAt
          ((isOpen_lt continuous_const continuous_norm).mem_nhds (by
            simpa [directV4ChordInv, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hq0))).comp _
          euc4FstCLM.contDiff.contDiffAt).prodMk euc4SndCLM.contDiff.contDiffAt)).differentiableAt (by simp)
    have hch_diff : DifferentiableAt ℝ directV4ChordInv z :=
      (directV4_contDiffOn_chordInv.contDiffAt (hUch_open.mem_nhds hz.1)).differentiableAt (by simp)
    rw [hEq, fderiv_comp z hFin_diff hch_diff]
    exact hFin_bij.comp hch_bij
  have hfmid_bij : ∀ z ∈ U_mid, Function.Bijective (fderiv ℝ f_mid z) := fun z hz => by
    have hq_lo : 191 / 512 < ‖directV4ChordQ z‖ := hz.1.2.1
    have hq_hi : ‖directV4ChordQ z‖ < 3 / 4 := hz.1.2.2.1
    have hv_hi : ‖torusThickInvV z‖ < 9 / 8 := hz.1.2.2.2
    have hinv_mem : directV4ChordInv z ∈ directV4ChordDom := by
      refine ⟨?_, ?_⟩
      · simpa [directV4ChordInv, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hq_hi.trans (by norm_num)
      · simpa [directV4ChordInv, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hv_hi.trans (by norm_num)
    have hch_bij : Function.Bijective (fderiv ℝ directV4ChordInv z) :=
      bijective_fderiv_of_local_leftInverse_A3
        ((directV4_contDiffOn_chordInv.contDiffAt (hUch_open.mem_nhds hz.1.1)).differentiableAt (by simp))
        ((directV4_contDiffOn_chordMap.contDiffAt (isOpen_directV4ChordDom.mem_nhds hinv_mem)).differentiableAt (by simp))
        (Filter.eventually_of_mem (hUch_open.mem_nhds hz.1.1) fun w hw => directV4_chordMap_rightInverse hw.1 hw.2.1 hw.2.2)
    have htr_mem : 191 / 512 < ‖euc4FstCLM (directV4ChordInv z)‖ := by
      simpa [directV4ChordInv, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hq_lo
    have htr_bij := directV4CollarTransition_bijective_fderiv hr0 hr8 hρk0 hρk1 htr_mem
    have htr_cd_dom : directV4CollarTransition r_i ρ_k (directV4ChordInv z) ∈ directV4ChordDom := by
      have hsp := directV4CollarSQ_pos_and_deriv hr0 hr8 hq_lo.le
      have hsv := directV4CollarSV_bounds hρk0 hρk1 ‖directV4ChordQ z‖
      have hqn : 0 < ‖directV4ChordQ z‖ := by linarith
      have hA : euc4FstCLM (directV4ChordInv z) = directV4ChordQ z := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (directV4ChordQ z, torusThickInvV z))).1 = _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hB : euc4SndCLM (directV4ChordInv z) = torusThickInvV z := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (directV4ChordQ z, torusThickInvV z))).2 = _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      constructor
      · change ‖(euc4ToEuc2Prod (directV4CollarTransition r_i ρ_k (directV4ChordInv z))).1‖ < 1
        unfold directV4CollarTransition
        rw [hA, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hsp.1.le hqn.le), div_mul_cancel₀ _ hqn.ne']
        linarith [hsp.2.1]
      · change ‖(euc4ToEuc2Prod (directV4CollarTransition r_i ρ_k (directV4ChordInv z))).2‖ < 5 / 4
        unfold directV4CollarTransition
        rw [hA, hB, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [norm_smul, Real.norm_of_nonneg (hρk0.le.trans hsv.1)]
        nlinarith [norm_nonneg (torusThickInvV z)]
    have hcm_bij := directV4_chordMap_bijective_fderiv htr_cd_dom
    have hch_diff : DifferentiableAt ℝ directV4ChordInv z :=
      (directV4_contDiffOn_chordInv.contDiffAt (hUch_open.mem_nhds hz.1.1)).differentiableAt (by simp)
    have htr_diff : DifferentiableAt ℝ (directV4CollarTransition r_i ρ_k) (directV4ChordInv z) :=
      ((contDiffOn_directV4CollarTransition r_i ρ_k).contDiffAt
        ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds htr_mem)).differentiableAt (by simp)
    have hcm_diff : DifferentiableAt ℝ torusChordMap (directV4CollarTransition r_i ρ_k (directV4ChordInv z)) :=
      (directV4_contDiffOn_chordMap.contDiffAt (isOpen_directV4ChordDom.mem_nhds htr_cd_dom)).differentiableAt (by simp)
    have hEq : f_mid = torusChordMap ∘ directV4CollarTransition r_i ρ_k ∘ directV4ChordInv := rfl
    rw [hEq, fderiv_comp z hcm_diff (htr_diff.comp z hch_diff), fderiv_comp z htr_diff hch_diff]
    exact hcm_bij.comp (htr_bij.comp hch_bij)
  -- `htor_cd` and `htor_bij` on `torusOpenDom`:
  have htor_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ torusMap torusOpenDom := by
    intro z hz
    rcases hz with (hz1 | hz2) | hz3
    · have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (ψ_tube ∘ f_inner) z :=
        (hψ_cd.contMDiffAt (hUpsi_open.mem_nhds (hfinner_maps hz1))).comp z
          (hfinner_cd.contDiffAt (hUinner_open.mem_nhds hz1)).contMDiffAt
      exact (h1.congr_of_eventuallyEq (Filter.eventually_of_mem (hUinner_open.mem_nhds hz1) heq_inner)).contMDiffWithinAt
    · have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (T.torusMap ∘ f_mid) z :=
        (T.htor_cd.contMDiffAt (T.htor_open.mem_nhds hz2.2)).comp z
          (hfmid_cd.contDiffAt (hUmid_base_open.mem_nhds hz2.1)).contMDiffAt
      exact (h2.congr_of_eventuallyEq (Filter.eventually_of_mem (hUmid_open.mem_nhds hz2) heq_mid)).contMDiffWithinAt
    · have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ T.torusMap z :=
        T.htor_cd.contMDiffAt (T.htor_open.mem_nhds hz3.1)
      exact (h3.congr_of_eventuallyEq (Filter.eventually_of_mem (hUfar_open.mem_nhds hz3) heq_far)).contMDiffWithinAt
  have htor_bij : ∀ z ∈ torusOpenDom,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap z) ∘ torusMap) z) := by
    intro z hz
    rcases hz with (hz1 | hz2) | hz3
    · have hev : (chartAt Euc4 (torusMap z) ∘ torusMap) =ᶠ[𝓝 z]
          ((chartAt Euc4 (ψ_tube (f_inner z)) ∘ ψ_tube) ∘ f_inner) := by
        rw [heq_inner z hz1]
        exact Filter.eventually_of_mem (hUinner_open.mem_nhds hz1) fun w hw => by simp only [Function.comp_apply, heq_inner w hw]
      have hψ_diff : DifferentiableAt ℝ (chartAt Euc4 (ψ_tube (f_inner z)) ∘ ψ_tube) (f_inner z) :=
        (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)).contMDiffAt
          (mem_chart_source Euc4 _ |> (chartAt Euc4 _).open_source.mem_nhds)).comp _
          (hψ_cd.contMDiffAt (hUpsi_open.mem_nhds (hfinner_maps hz1))))).differentiableAt (by simp)
      have hfi_diff : DifferentiableAt ℝ f_inner z :=
        (hfinner_cd.contDiffAt (hUinner_open.mem_nhds hz1)).differentiableAt (by simp)
      rw [hev.fderiv_eq, fderiv_comp z hψ_diff hfi_diff]
      exact (hψ_bij _ (hfinner_maps hz1)).comp (hfinner_bij z hz1)
    · have hev : (chartAt Euc4 (torusMap z) ∘ torusMap) =ᶠ[𝓝 z]
          ((chartAt Euc4 (T.torusMap (f_mid z)) ∘ T.torusMap) ∘ f_mid) := by
        rw [heq_mid z hz2]
        exact Filter.eventually_of_mem (hUmid_open.mem_nhds hz2) fun w hw => by simp only [Function.comp_apply, heq_mid w hw]
      have hT_diff : DifferentiableAt ℝ (chartAt Euc4 (T.torusMap (f_mid z)) ∘ T.torusMap) (f_mid z) :=
        (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)).contMDiffAt
          (mem_chart_source Euc4 _ |> (chartAt Euc4 _).open_source.mem_nhds)).comp _
          (T.htor_cd.contMDiffAt (T.htor_open.mem_nhds hz2.2)))).differentiableAt (by simp)
      have hfm_diff : DifferentiableAt ℝ f_mid z :=
        (hfmid_cd.contDiffAt (hUmid_base_open.mem_nhds hz2.1)).differentiableAt (by simp)
      rw [hev.fderiv_eq, fderiv_comp z hT_diff hfm_diff]
      exact (T.htor_bij _ hz2.2).comp (hfmid_bij z hz2)
    · have hev : (chartAt Euc4 (torusMap z) ∘ torusMap) =ᶠ[𝓝 z]
          (chartAt Euc4 (T.torusMap z) ∘ T.torusMap) := by
        rw [heq_far z hz3]
        exact Filter.eventually_of_mem (hUfar_open.mem_nhds hz3) fun w hw => by simp only [Function.comp_apply, heq_far w hw]
      rw [hev.fderiv_eq]
      exact T.htor_bij z hz3.1
  -- Helper: every `z ∈ modelPuncturedTorus4D` splits cleanly into Case I (`U_inner`, `1/4 ≤ ‖q‖ < 3/8`)
  -- or Case II (`U_mid` with `3/8 ≤ ‖q‖ < 3/4` OR `U_far` with `3/8 < ‖θ - e₀‖^2 + ‖φ - e₀‖^2`)!
  have hpunc_decomp : ∀ z ∈ modelPuncturedTorus4D,
      (z ∈ U_inner ∧ 1 / 4 ≤ ‖directV4ChordQ z‖ ∧ ‖directV4ChordQ z‖ < 3 / 8 ∧ ‖torusThickInvV z‖ ≤ 1) ∨
      (z ∈ U_mid ∧ 3 / 8 ≤ ‖directV4ChordQ z‖ ∧ ‖directV4ChordQ z‖ < 3 / 4 ∧ ‖torusThickInvV z‖ ≤ 1) ∨
      (z ∈ U_far ∧ (∀ q w : Euc 2, ‖q‖ < 1 / 2 → ‖w‖ ≤ 1 → z ≠ torusChordMap (euc2ProdToEuc4 (q, w)))) := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hpq, -⟩, rfl⟩
    have hθ : ‖(θ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hφ : ‖(φ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp φ.2
    have hv : ‖(v : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    have hv0 : |(v : Euc 2) 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v : Euc 2) 0).trans hv).trans_lt (by norm_num)
    have hv1 : |(v : Euc 2) 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v : Euc 2) 1).trans hv).trans_lt (by norm_num)
    obtain ⟨h1, h2, h3, hdom⟩ := torusThickInv_leftInverse_open hθ hφ hv0 hv1
    have hge16 : (1 / 16 : ℝ) ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 := hpq
    by_cases hgt38 : (3 / 8 : ℝ) < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2
    · right; right
      refine ⟨⟨T.htor_dom_full ⟨θ.1, φ.1, v.1, hθ, hφ, hv, rfl⟩, hdom, by
        change 3 / 8 < ‖torusThickInvTheta (torusThickMap θ.1 φ.1 v.1) - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi (torusThickMap θ.1 φ.1 v.1) - torusBaseE0‖ ^ 2
        rwa [h1, h2]⟩, ?_⟩
      intro q w hq hw hEq
      obtain ⟨_, hθ', hφ', _⟩ := directV4_chordMap_bounds (hq.trans (by norm_num)) (hw.trans_lt (by norm_num))
      rw [← hEq] at hθ' hφ'
      dsimp only at hθ' hφ'
      rw [h1] at hθ'
      rw [h2] at hφ'
      have hq0 : |q 0| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans hq.le).trans (by norm_num)
      have hq1 : |q 1| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans hq.le).trans (by norm_num)
      have hsq : ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 = ‖q‖ ^ 2 := by
        rw [hθ', hφ', norm_sq_chordS1_sub_e0 hq0, norm_sq_chordS1_sub_e0 hq1,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg q]
    · push Not at hgt38
      have hθ0 : -1 < (θ : Euc 2) 0 := by
        have hsq : ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 = 2 * (1 - (θ : Euc 2) 0) := by
          have hn : (θ : Euc 2) 0 ^ 2 + (θ : Euc 2) 1 ^ 2 = 1 := by
            have h := EuclideanSpace.norm_sq_eq (θ : Euc 2); rw [Fin.sum_univ_two, hθ] at h
            simpa [Real.norm_eq_abs, sq_abs] using h.symm
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
            sub_zero, Real.norm_eq_abs, sq_abs]; nlinarith
        nlinarith [sq_nonneg ‖(φ : Euc 2) - torusBaseE0‖]
      have hφ0 : -1 < (φ : Euc 2) 0 := by
        have hsq : ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 = 2 * (1 - (φ : Euc 2) 0) := by
          have hn : (φ : Euc 2) 0 ^ 2 + (φ : Euc 2) 1 ^ 2 = 1 := by
            have h := EuclideanSpace.norm_sq_eq (φ : Euc 2); rw [Fin.sum_univ_two, hφ] at h
            simpa [Real.norm_eq_abs, sq_abs] using h.symm
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
            sub_zero, Real.norm_eq_abs, sq_abs]; nlinarith
        nlinarith [sq_nonneg ‖(θ : Euc 2) - torusBaseE0‖]
      have hzUch : torusThickMap θ.1 φ.1 v.1 ∈ U_ch := ⟨hdom, by rwa [h1], by rwa [h2]⟩
      have hqsq := directV4_norm_sq_chordQ hzUch.1 hzUch.2.1 hzUch.2.2
      rw [h1, h2] at hqsq
      have hq_ge : 1 / 4 ≤ ‖directV4ChordQ (torusThickMap θ.1 φ.1 v.1)‖ := by
        nlinarith [norm_nonneg (directV4ChordQ (torusThickMap θ.1 φ.1 v.1))]
      have hq_lt : ‖directV4ChordQ (torusThickMap θ.1 φ.1 v.1)‖ < 3 / 4 := by
        nlinarith [norm_nonneg (directV4ChordQ (torusThickMap θ.1 φ.1 v.1))]
      have hv_le : ‖torusThickInvV (torusThickMap θ.1 φ.1 v.1)‖ ≤ 1 := by rwa [h3]
      by_cases hq38 : ‖directV4ChordQ (torusThickMap θ.1 φ.1 v.1)‖ < 3 / 8
      · left
        exact ⟨⟨hzUch, by linarith, by linarith, hv_le.trans_lt (by norm_num)⟩, hq_ge, hq38, hv_le⟩
      · push Not at hq38
        right; left
        have hf_full : f_mid (torusThickMap θ.1 φ.1 v.1) ∈ swarmFullThickTorus4D := by
          let q := directV4ChordQ (torusThickMap θ.1 φ.1 v.1)
          have hsp := directV4CollarSQ_pos_and_deriv hr0 hr8 (by linarith : 191 / 512 ≤ ‖q‖)
          have hsv := directV4CollarSV_bounds hρk0 hρk1 ‖q‖
          let q' := (directV4CollarSQ r_i ‖q‖ / ‖q‖) • q
          let v' := directV4CollarSV ρ_k ‖q‖ • torusThickInvV (torusThickMap θ.1 φ.1 v.1)
          have hq'_norm : ‖q'‖ < 3 / 4 := by
            dsimp only [q']
            rw [norm_smul, Real.norm_of_nonneg (div_nonneg hsp.1.le (by linarith)),
              div_mul_cancel₀ _ (by linarith)]
            exact hsp.2.1.trans_lt hq_lt
          have hv'_norm : ‖v'‖ ≤ 1 := by
            dsimp only [v']
            rw [norm_smul, Real.norm_of_nonneg (hρk0.le.trans hsv.1)]
            nlinarith [norm_nonneg (torusThickInvV (torusThickMap θ.1 φ.1 v.1))]
          have hq'0 : |q' 0| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q' 0).trans hq'_norm.le).trans (by norm_num)
          have hq'1 : |q' 1| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q' 1).trans hq'_norm.le).trans (by norm_num)
          refine ⟨chordS1 (q' 0), chordS1 (q' 1), v', norm_chordS1 hq'0, norm_chordS1 hq'1, hv'_norm, ?_⟩
          simp [f_mid, directV4CollarTransition, directV4ChordInv, torusChordMap,
            euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, q', v', q]
        exact ⟨⟨⟨hzUch, by linarith, hq_lt, hv_le.trans_lt (by norm_num)⟩,
          T.htor_dom_full hf_full⟩, hq38, hq_lt, hv_le⟩
  have htor_dom : modelPuncturedTorus4D ⊆ torusOpenDom := fun z hz => by
    rcases hpunc_decomp z hz with h1 | h2 | h3
    · exact Or.inl (Or.inl h1.1)
    · exact Or.inl (Or.inr h2.1)
    · exact Or.inr h3.1
  -- Auxiliary helper for Case II (`z ∈ U_mid` with `3/8 ≤ ‖q‖ < 3/4` OR `z ∈ U_far`):
  have hmid_full : ∀ z, z ∈ U_mid → 3 / 8 ≤ ‖directV4ChordQ z‖ → ‖directV4ChordQ z‖ < 3 / 4 →
      ‖torusThickInvV z‖ ≤ 1 →
      f_mid z ∈ swarmFullThickTorus4D ∧
      directV4CollarTransition r_i ρ_k (directV4ChordInv z) ∈ directV4ChordDom ∧
      r_i ≤ ‖euc4FstCLM (directV4CollarTransition r_i ρ_k (directV4ChordInv z))‖ ∧
      (∀ q w : Euc 2, ‖q‖ < r_i → ‖w‖ ≤ 1 → f_mid z ≠ torusChordMap (euc2ProdToEuc4 (q, w))) := by
    intro z hz hq38 hq34 hv1
    let q := directV4ChordQ z
    have hsp := directV4CollarSQ_pos_and_deriv hr0 hr8 (by linarith : 191 / 512 ≤ ‖q‖)
    have hsv := directV4CollarSV_bounds hρk0 hρk1 ‖q‖
    let q' := (directV4CollarSQ r_i ‖q‖ / ‖q‖) • q
    let v' := directV4CollarSV ρ_k ‖q‖ • torusThickInvV z
    have hq'_norm : ‖q'‖ = directV4CollarSQ r_i ‖q‖ := by
      dsimp only [q']
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hsp.1.le (by linarith)), div_mul_cancel₀ _ (by linarith)]
    have hq'_ge : r_i ≤ ‖q'‖ := by
      rw [hq'_norm]
      have h38 : directV4CollarSQ r_i (3 / 8) = r_i := by
        rw [directV4CollarSQ_eq_left (by norm_num)]; ring
      have hq_ge : (191 / 512 : ℝ) ≤ ‖q‖ := by linarith
      calc r_i = directV4CollarSQ r_i (3 / 8) := h38.symm
        _ ≤ directV4CollarSQ r_i ‖q‖ :=
          (directV4CollarSQ_strictMono hr0 hr8).monotoneOn (by norm_num : (191 / 512 : ℝ) ≤ 3 / 8) hq_ge hq38
    have hq'_lt : ‖q'‖ < 3 / 4 := by rw [hq'_norm]; exact hsp.2.1.trans_lt hq34
    have hv'_le : ‖v'‖ ≤ 1 := by
      dsimp only [v']
      rw [norm_smul, Real.norm_of_nonneg (hρk0.le.trans hsv.1)]
      nlinarith [norm_nonneg (torusThickInvV z)]
    have htr_eq : directV4CollarTransition r_i ρ_k (directV4ChordInv z) = euc2ProdToEuc4 (q', v') := by
      simp [directV4CollarTransition, directV4ChordInv, euc4FstCLM, euc4SndCLM,
        euc4ToEuc2Prod_euc2ProdToEuc4, q', v', q]
    have htr_dom : directV4CollarTransition r_i ρ_k (directV4ChordInv z) ∈ directV4ChordDom := by
      rw [htr_eq]
      refine ⟨?_, ?_⟩
      · simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hq'_lt.trans (by norm_num)
      · simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hv'_le.trans_lt (by norm_num)
    have hq'0 : |q' 0| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q' 0).trans hq'_lt.le).trans (by norm_num)
    have hq'1 : |q' 1| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q' 1).trans hq'_lt.le).trans (by norm_num)
    refine ⟨⟨chordS1 (q' 0), chordS1 (q' 1), v', norm_chordS1 hq'0, norm_chordS1 hq'1, hv'_le, ?_⟩,
      htr_dom, ?_, ?_⟩
    · simp [f_mid, htr_eq, torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4]
    · rw [htr_eq]; simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hq'_ge
    · intro q0 w0 hq0 hw0 hEq
      have h0_dom : euc2ProdToEuc4 (q0, w0) ∈ directV4ChordDom := by
        refine ⟨?_, ?_⟩
        · simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hq0.trans (hr8.trans_lt (by norm_num))
        · simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hw0.trans_lt (by norm_num)
      have hinv := congrArg directV4ChordInv hEq
      rw [directV4_chordMap_leftInverse htr_dom, directV4_chordMap_leftInverse h0_dom, htr_eq] at hinv
      have hf : q' = q0 := by
        have := congrArg (fun w => (euc4ToEuc2Prod w).1) hinv
        simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using this
      rw [hf] at hq'_ge
      linarith
  -- Cross-disjointness of Case I (`U_inner`, `1/4 ≤ ‖q‖ < 3/8`) vs Case II (`U_mid`/`U_far`)!
  have hcross_12 : ∀ z₁ ∈ modelPuncturedTorus4D, ∀ z₂ ∈ modelPuncturedTorus4D,
      (z₁ ∈ U_inner ∧ 1 / 4 ≤ ‖directV4ChordQ z₁‖ ∧ ‖directV4ChordQ z₁‖ < 3 / 8 ∧ ‖torusThickInvV z₁‖ ≤ 1) →
      ((z₂ ∈ U_mid ∧ 3 / 8 ≤ ‖directV4ChordQ z₂‖ ∧ ‖directV4ChordQ z₂‖ < 3 / 4 ∧ ‖torusThickInvV z₂‖ ≤ 1) ∨
       (z₂ ∈ U_far ∧ (∀ q w : Euc 2, ‖q‖ < 1 / 2 → ‖w‖ ≤ 1 → z₂ ≠ torusChordMap (euc2ProdToEuc4 (q, w))))) →
      torusMap z₁ ≠ torusMap z₂ := by
    intro z₁ _ z₂ hz₂ h1 h2 hEq
    have hu1_n : ‖directV4InnerRadial b_q (directV4ChordQ z₁)‖ = 2 - 4 * ‖directV4ChordQ z₁‖ :=
      directV4InnerRadial_norm b_q (by linarith [h1.2.1]) (by linarith [h1.2.2.1])
    have hu1_lo : 1 / 2 < ‖directV4InnerRadial b_q (directV4ChordQ z₁)‖ := by rw [hu1_n]; linarith [h1.2.2.1]
    have hu1_hi : ‖directV4InnerRadial b_q (directV4ChordQ z₁)‖ ≤ 1 := by rw [hu1_n]; linarith [h1.2.1]
    rw [heq_inner z₁ h1.1] at hEq
    rcases h2 with h2m | h2f
    · rw [heq_mid z₂ h2m.1] at hEq
      obtain ⟨hfm_full, htr_dom, hge_ri, _⟩ := hmid_full z₂ h2m.1 h2m.2.1 h2m.2.2.1 h2m.2.2.2
      by_cases hnear : ∃ q' w' : Euc 2, ‖q'‖ < r_H / 2 ∧ ‖w'‖ ≤ 1 ∧
          f_mid z₂ = torusChordMap (euc2ProdToEuc4 (q', w'))
      · rcases hnear with ⟨q', w', hq'lt, hw'le, hfeq⟩
        have hdom' : euc2ProdToEuc4 (q', w') ∈ directV4ChordDom := by
          refine ⟨?_, ?_⟩
          · simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hq'lt.trans (by linarith)
          · simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hw'le.trans_lt (by norm_num)
        have hinv := congrArg directV4ChordInv hfeq
        rw [directV4_chordMap_leftInverse htr_dom, directV4_chordMap_leftInverse hdom'] at hinv
        have hq'_eq : q' = euc4FstCLM (directV4CollarTransition r_i ρ_k (directV4ChordInv z₂)) := by
          have := congrArg euc4FstCLM hinv
          simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this.symm
        have hw'_eq : w' = euc4SndCLM (directV4CollarTransition r_i ρ_k (directV4ChordInv z₂)) := by
          have := congrArg euc4SndCLM hinv
          simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this.symm
        have hq2_ge191 : (191 / 512 : ℝ) ≤ ‖directV4ChordQ z₂‖ := by linarith [h2m.2.1]
        have hsq_lt : directV4CollarSQ r_i ‖directV4ChordQ z₂‖ < 7 / 16 := by
          have hsp := (directV4CollarSQ_pos_and_deriv hr0 hr8 hq2_ge191).1
          have hA : euc4FstCLM (directV4ChordInv z₂) = directV4ChordQ z₂ := by
            change (euc4ToEuc2Prod (euc2ProdToEuc4 (directV4ChordQ z₂, torusThickInvV z₂))).1 = _
            rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          have hn : ‖q'‖ = directV4CollarSQ r_i ‖directV4ChordQ z₂‖ := by
            rw [hq'_eq]
            change ‖(euc4ToEuc2Prod (directV4CollarTransition r_i ρ_k (directV4ChordInv z₂))).1‖ = _
            unfold directV4CollarTransition
            rw [hA, euc4ToEuc2Prod_euc2ProdToEuc4,
              norm_smul, Real.norm_of_nonneg (div_nonneg hsp.le (by linarith [h2m.2.1])),
              div_mul_cancel₀ _ (by linarith [h2m.2.1])]
          linarith
        have hq2_lt : ‖directV4ChordQ z₂‖ < 7 / 16 := by
          by_contra hge; push Not at hge
          have hge191 : (191 / 512 : ℝ) ≤ 7 / 16 := by norm_num
          have := (directV4CollarSQ_strictMono hr0 hr8).monotoneOn hge191 hq2_ge191 hge
          rw [directV4CollarSQ_eq_right le_rfl] at this
          linarith
        have hw'_le_ρk : ‖w'‖ ≤ ρ_k := by
          have hA : euc4FstCLM (directV4ChordInv z₂) = directV4ChordQ z₂ := by
            change (euc4ToEuc2Prod (euc2ProdToEuc4 (directV4ChordQ z₂, torusThickInvV z₂))).1 = _
            rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          have hB : euc4SndCLM (directV4ChordInv z₂) = torusThickInvV z₂ := by
            change (euc4ToEuc2Prod (euc2ProdToEuc4 (directV4ChordQ z₂, torusThickInvV z₂))).2 = _
            rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          rw [hw'_eq]
          change ‖(euc4ToEuc2Prod (directV4CollarTransition r_i ρ_k (directV4ChordInv z₂))).2‖ ≤ ρ_k
          unfold directV4CollarTransition
          rw [hA, hB, euc4ToEuc2Prod_euc2ProdToEuc4,
            directV4CollarSV_eq_left hq2_lt.le, norm_smul, Real.norm_of_nonneg hρk0.le]
          exact mul_le_of_le_one_right hρk0.le h2m.2.2.2
        rw [hfeq] at hEq
        exact hψ_disj_end_near _ _ q' w' hu1_lo hu1_hi h1.2.2.2 (hq'_eq ▸ hge_ri) hq'lt.le hw'_le_ρk hEq
      · push Not at hnear
        exact hψ_disj_end_far _ _ hu1_lo hu1_hi h1.2.2.2 (f_mid z₂) hfm_full hnear hEq
    · rw [heq_far z₂ h2f.1] at hEq
      exact hψ_disj_end_far _ _ hu1_lo hu1_hi h1.2.2.2 z₂
        (modelPuncturedTorus4D_subset_swarmFullThickTorus4D hz₂)
        (fun q w hq hw => h2f.2 q w (hq.trans (by linarith)) hw) hEq
  -- Global injectivity `htor_inj` on `modelPuncturedTorus4D`!
  have htor_inj : Set.InjOn torusMap modelPuncturedTorus4D := by
    intro z₁ hz₁ z₂ hz₂ hEq
    rcases hpunc_decomp z₁ hz₁ with h1 | h1m | h1f <;>
    rcases hpunc_decomp z₂ hz₂ with h2 | h2m | h2f
    · rw [heq_inner z₁ h1.1, heq_inner z₂ h2.1] at hEq
      have hf_eq := hψ_inj (hfinner_maps h1.1) (hfinner_maps h2.1) hEq
      have hu_eq : directV4InnerRadial b_q (directV4ChordQ z₁) = directV4InnerRadial b_q (directV4ChordQ z₂) := by
        have := congrArg euc4FstCLM hf_eq
        simpa [f_inner, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      have hv_eq : torusThickInvV z₁ = torusThickInvV z₂ := by
        have := congrArg euc4SndCLM hf_eq
        simpa [f_inner, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      have hq_eq : directV4ChordQ z₁ = directV4ChordQ z₂ := by
        have h1_0 : 0 < ‖directV4ChordQ z₁‖ := by linarith [h1.2.1]
        have h1_2 : ‖directV4ChordQ z₁‖ < 1 / 2 := by linarith [h1.2.2.1]
        have h2_0 : 0 < ‖directV4ChordQ z₂‖ := by linarith [h2.2.1]
        have h2_2 : ‖directV4ChordQ z₂‖ < 1 / 2 := by linarith [h2.2.2.1]
        have hA := directV4InnerRadial_invol_on_annulus b_q h1_0 h1_2
        have hB := directV4InnerRadial_invol_on_annulus b_q h2_0 h2_2
        dsimp only at hA hB
        rw [← hA, ← hB, hu_eq]
      rw [← directV4_chordMap_rightInverse h1.1.1.1 h1.1.1.2.1 h1.1.1.2.2,
          ← directV4_chordMap_rightInverse h2.1.1.1 h2.1.1.2.1 h2.1.1.2.2]
      unfold directV4ChordInv; rw [hq_eq, hv_eq]
    · exact (hcross_12 z₁ hz₁ z₂ hz₂ h1 (Or.inl h2m) hEq).elim
    · exact (hcross_12 z₁ hz₁ z₂ hz₂ h1 (Or.inr h2f) hEq).elim
    · exact (hcross_12 z₂ hz₂ z₁ hz₁ h2 (Or.inl h1m) hEq.symm).elim
    · rw [heq_mid z₁ h1m.1, heq_mid z₂ h2m.1] at hEq
      obtain ⟨hf1_full, htr1_dom, _, _⟩ := hmid_full z₁ h1m.1 h1m.2.1 h1m.2.2.1 h1m.2.2.2
      obtain ⟨hf2_full, htr2_dom, _, _⟩ := hmid_full z₂ h2m.1 h2m.2.1 h2m.2.2.1 h2m.2.2.2
      have hfm_eq := T.htor_inj_full hf1_full hf2_full hEq
      have hinv_eq := congrArg directV4ChordInv hfm_eq
      rw [directV4_chordMap_leftInverse htr1_dom, directV4_chordMap_leftInverse htr2_dom] at hinv_eq
      have hch_eq := directV4CollarTransition_injOn hr0 hr8 hρk0 hρk1
        (by simpa [directV4ChordInv, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using h1m.1.1.2.1)
        (by simpa [directV4ChordInv, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using h2m.1.1.2.1) hinv_eq
      rw [← directV4_chordMap_rightInverse h1m.1.1.1.1 h1m.1.1.1.2.1 h1m.1.1.1.2.2,
          ← directV4_chordMap_rightInverse h2m.1.1.1.1 h2m.1.1.1.2.1 h2m.1.1.1.2.2, hch_eq]
    · rw [heq_mid z₁ h1m.1, heq_far z₂ h2f.1] at hEq
      obtain ⟨hf1_full, _, _, _⟩ := hmid_full z₁ h1m.1 h1m.2.1 h1m.2.2.1 h1m.2.2.2
      have hfm_eq := T.htor_inj_full hf1_full (modelPuncturedTorus4D_subset_swarmFullThickTorus4D hz₂) hEq
      -- Here `f_mid z₁ = z₂`, so `‖q'(z₁)‖ ≥ 1/2` (by `h2f.2`), hence `‖q(z₁)‖ ≥ 1/2`, so `f_mid z₁ = z₁`!
      have hq1_ge : 1 / 2 ≤ ‖directV4ChordQ z₁‖ := by
        by_contra hlt; push Not at hlt
        have hq1_191 : (191 / 512 : ℝ) ≤ ‖directV4ChordQ z₁‖ := by linarith [h1m.2.1]
        have hsp := directV4CollarSQ_pos_and_deriv hr0 hr8 hq1_191
        have hsv := directV4CollarSV_bounds hρk0 hρk1 ‖directV4ChordQ z₁‖
        let q' := (directV4CollarSQ r_i ‖directV4ChordQ z₁‖ / ‖directV4ChordQ z₁‖) • directV4ChordQ z₁
        let v' := directV4CollarSV ρ_k ‖directV4ChordQ z₁‖ • torusThickInvV z₁
        have hq'lt : ‖q'‖ < 1 / 2 := by
          dsimp only [q']
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hsp.1.le (by linarith [h1m.2.1])),
            div_mul_cancel₀ _ (by linarith [h1m.2.1])]
          exact hsp.2.1.trans_lt hlt
        have hv'le : ‖v'‖ ≤ 1 := by
          dsimp only [v']; rw [norm_smul, Real.norm_of_nonneg (hρk0.le.trans hsv.1)]
          nlinarith [norm_nonneg (torusThickInvV z₁), h1m.2.2.2]
        exact h2f.2 q' v' hq'lt hv'le (by
          rw [← hfm_eq]; simp [f_mid, directV4CollarTransition, directV4ChordInv,
            euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, q', v'])
      have hfid : f_mid z₁ = z₁ := by
        dsimp only [f_mid, directV4CollarTransition]
        have hA : euc4FstCLM (directV4ChordInv z₁) = directV4ChordQ z₁ := by
          simp [directV4ChordInv, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
        have hB : euc4SndCLM (directV4ChordInv z₁) = torusThickInvV z₁ := by
          simp [directV4ChordInv, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hA, hB, directV4CollarSQ_eq_right (by linarith), directV4CollarSV_eq_right hq1_ge,
          div_self (by linarith), one_smul, one_smul]
        exact directV4_chordMap_rightInverse h1m.1.1.1.1 h1m.1.1.1.2.1 h1m.1.1.1.2.2
      exact hfid.symm.trans hfm_eq
    · exact (hcross_12 z₂ hz₂ z₁ hz₁ h2 (Or.inr h1f) hEq.symm).elim
    · rw [heq_far z₁ h1f.1, heq_mid z₂ h2m.1] at hEq
      obtain ⟨hf2_full, _, _, _⟩ := hmid_full z₂ h2m.1 h2m.2.1 h2m.2.2.1 h2m.2.2.2
      have hfm_eq := T.htor_inj_full (modelPuncturedTorus4D_subset_swarmFullThickTorus4D hz₁) hf2_full hEq
      have hq2_ge : 1 / 2 ≤ ‖directV4ChordQ z₂‖ := by
        by_contra hlt; push Not at hlt
        have hq2_191 : (191 / 512 : ℝ) ≤ ‖directV4ChordQ z₂‖ := by linarith [h2m.2.1]
        have hsp := directV4CollarSQ_pos_and_deriv hr0 hr8 hq2_191
        have hsv := directV4CollarSV_bounds hρk0 hρk1 ‖directV4ChordQ z₂‖
        let q' := (directV4CollarSQ r_i ‖directV4ChordQ z₂‖ / ‖directV4ChordQ z₂‖) • directV4ChordQ z₂
        let v' := directV4CollarSV ρ_k ‖directV4ChordQ z₂‖ • torusThickInvV z₂
        have hq'lt : ‖q'‖ < 1 / 2 := by
          dsimp only [q']
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hsp.1.le (by linarith [h2m.2.1])),
            div_mul_cancel₀ _ (by linarith [h2m.2.1])]
          exact hsp.2.1.trans_lt hlt
        have hv'le : ‖v'‖ ≤ 1 := by
          dsimp only [v']; rw [norm_smul, Real.norm_of_nonneg (hρk0.le.trans hsv.1)]
          nlinarith [norm_nonneg (torusThickInvV z₂), h2m.2.2.2]
        exact h1f.2 q' v' hq'lt hv'le (by
          rw [hfm_eq]; simp [f_mid, directV4CollarTransition, directV4ChordInv,
            euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, q', v'])
      have hfid : f_mid z₂ = z₂ := by
        dsimp only [f_mid, directV4CollarTransition]
        have hA : euc4FstCLM (directV4ChordInv z₂) = directV4ChordQ z₂ := by
          simp [directV4ChordInv, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
        have hB : euc4SndCLM (directV4ChordInv z₂) = torusThickInvV z₂ := by
          simp [directV4ChordInv, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hA, hB, directV4CollarSQ_eq_right (by linarith), directV4CollarSV_eq_right hq2_ge,
          div_self (by linarith), one_smul, one_smul]
        exact directV4_chordMap_rightInverse h2m.1.1.1.1 h2m.1.1.1.2.1 h2m.1.1.1.2.2
      exact hfm_eq.trans hfid
    · rw [heq_far z₁ h1f.1, heq_far z₂ h2f.1] at hEq
      exact T.htor_inj_full (modelPuncturedTorus4D_subset_swarmFullThickTorus4D hz₁)
        (modelPuncturedTorus4D_subset_swarmFullThickTorus4D hz₂) hEq
  -- Construct `seamParam : BoundaryS1 ≃ₜ torusPuncturedBdry`!
  let seamFwd : BoundaryS1 → torusPuncturedBdry := fun u =>
    let q : Euc 2 := (1 / 4 : ℝ) • tgReflX2D b_q u.1
    have hqn : ‖q‖ = 1 / 4 := by
      dsimp only [q]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), directV4_norm_tgReflX2D,
        mem_sphere_zero_iff_norm.mp u.2, mul_one]
    have hq0 : |q 0| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans hqn.le).trans (by norm_num)
    have hq1 : |q 1| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans hqn.le).trans (by norm_num)
    ⟨(⟨chordS1 (q 0), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hq0)⟩,
      ⟨chordS1 (q 1), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hq1)⟩), by
      change ‖chordS1 (q 0) - torusBaseE0‖ ^ 2 + ‖chordS1 (q 1) - torusBaseE0‖ ^ 2 = 1 / 16
      rw [norm_sq_chordS1_sub_e0 hq0, norm_sq_chordS1_sub_e0 hq1]
      have hsq : q 0 ^ 2 + q 1 ^ 2 = 1 / 16 := by
        have h := EuclideanSpace.norm_sq_eq q; rw [Fin.sum_univ_two, hqn] at h
        have : (1 / 4 : ℝ) ^ 2 = 1 / 16 := by norm_num
        rw [this] at h; simpa [Real.norm_eq_abs, sq_abs] using h.symm
      exact hsq⟩
  let seamInv : torusPuncturedBdry → BoundaryS1 := fun x =>
    ⟨(4 : ℝ) • tgReflX2D b_q (WithLp.toLp 2 ![chordInv x.1.1.1, chordInv x.1.2.1]), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by norm_num), directV4_norm_tgReflX2D]
      have hθ : ‖(x.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp x.1.1.2
      have hφ : ‖(x.1.2 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp x.1.2.2
      have hx : ‖(x.1.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(x.1.2 : Euc 2) - torusBaseE0‖ ^ 2 = 1 / 16 := x.2
      have hc (v : Euc 2) (hv : ‖v‖ = 1) (hsub : ‖v - torusBaseE0‖ ^ 2 ≤ 1 / 16) :
          chordInv v ^ 2 = ‖v - torusBaseE0‖ ^ 2 := by
        have hn : v 0 ^ 2 + v 1 ^ 2 = 1 := by
          have h := EuclideanSpace.norm_sq_eq v; rw [Fin.sum_univ_two, hv] at h
          simpa [Real.norm_eq_abs, sq_abs] using h.symm
        have hs : ‖v - torusBaseE0‖ ^ 2 = 2 * (1 - v 0) := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
            sub_zero, Real.norm_eq_abs, sq_abs]; nlinarith
        have hv0 : -1 < v 0 := by linarith
        have hpos : 0 < (1 + v 0) / 2 := by linarith
        unfold chordInv; rw [div_pow, Real.sq_sqrt hpos.le, hs]
        have : v 1 ^ 2 = (1 - v 0) * (1 + v 0) := by nlinarith
        rw [this]; field_simp [show (1 : ℝ) + v 0 ≠ 0 by linarith]
      have hsq : ‖(WithLp.toLp 2 ![chordInv x.1.1.1, chordInv x.1.2.1] : Euc 2)‖ ^ 2 = 1 / 16 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        rw [hc _ hθ (by linarith [sq_nonneg ‖(x.1.2 : Euc 2) - torusBaseE0‖]),
            hc _ hφ (by linarith [sq_nonneg ‖(x.1.1 : Euc 2) - torusBaseE0‖]), hx]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![chordInv x.1.1.1, chordInv x.1.2.1] : Euc 2)]⟩
  have hseam_left : Function.LeftInverse seamInv seamFwd := fun u => by
    apply Subtype.ext
    change (4 : ℝ) • tgReflX2D b_q (WithLp.toLp 2
      ![chordInv (chordS1 (((1 / 4 : ℝ) • tgReflX2D b_q u.1) 0)),
        chordInv (chordS1 (((1 / 4 : ℝ) • tgReflX2D b_q u.1) 1))]) = u.1
    have hqn : ‖(1 / 4 : ℝ) • tgReflX2D b_q u.1‖ = 1 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), directV4_norm_tgReflX2D,
        mem_sphere_zero_iff_norm.mp u.2, mul_one]
    have h0 : |((1 / 4 : ℝ) • tgReflX2D b_q u.1) 0| < 2 :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 / 4 : ℝ) • tgReflX2D b_q u.1) (0 : Fin 2)).trans hqn.le).trans_lt (by norm_num)
    have h1 : |((1 / 4 : ℝ) • tgReflX2D b_q u.1) 1| < 2 :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 / 4 : ℝ) • tgReflX2D b_q u.1) (1 : Fin 2)).trans hqn.le).trans_lt (by norm_num)
    rw [chordInv_chordS1 h0, chordInv_chordS1 h1]
    have hvec : (WithLp.toLp 2 ![((1 / 4 : ℝ) • tgReflX2D b_q u.1) 0,
        ((1 / 4 : ℝ) • tgReflX2D b_q u.1) 1] : Euc 2) = (1 / 4 : ℝ) • tgReflX2D b_q u.1 := by
      ext i; fin_cases i <;> simp
    rw [hvec, map_smul, directV4_tgReflX2D_invol, smul_smul]; norm_num
  have hseam_right : Function.RightInverse seamInv seamFwd := fun x => by
    apply Subtype.ext
    have hθ : ‖(x.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp x.1.1.2
    have hφ : ‖(x.1.2 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp x.1.2.2
    have hx : ‖(x.1.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(x.1.2 : Euc 2) - torusBaseE0‖ ^ 2 = 1 / 16 := x.2
    have hgt (v : Euc 2) (hv : ‖v‖ = 1) (hsub : ‖v - torusBaseE0‖ ^ 2 ≤ 1 / 16) : -1 < v 0 := by
      have hn : v 0 ^ 2 + v 1 ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq v; rw [Fin.sum_univ_two, hv] at h
        simpa [Real.norm_eq_abs, sq_abs] using h.symm
      have hs : ‖v - torusBaseE0‖ ^ 2 = 2 * (1 - v 0) := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
          sub_zero, Real.norm_eq_abs, sq_abs]; nlinarith
      linarith
    have hq_eq : (1 / 4 : ℝ) • tgReflX2D b_q (seamInv x).1 =
        WithLp.toLp 2 ![chordInv x.1.1.1, chordInv x.1.2.1] := by
      dsimp only [seamInv]
      rw [map_smul, directV4_tgReflX2D_invol, smul_smul]; norm_num
    apply Prod.ext <;> apply Subtype.ext
    · change chordS1 (((1 / 4 : ℝ) • tgReflX2D b_q (seamInv x).1) 0) = x.1.1.1
      rw [hq_eq]; simp only [Matrix.cons_val_zero]
      exact chordS1_chordInv hθ (hgt _ hθ (by linarith [sq_nonneg ‖(x.1.2 : Euc 2) - torusBaseE0‖]))
    · change chordS1 (((1 / 4 : ℝ) • tgReflX2D b_q (seamInv x).1) 1) = x.1.2.1
      rw [hq_eq]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      exact chordS1_chordInv hφ (hgt _ hφ (by linarith [sq_nonneg ‖(x.1.1 : Euc 2) - torusBaseE0‖]))
  have hseam_cont_fwd : Continuous seamFwd := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · refine Continuous.subtype_mk ?_ _
      have h0 : Continuous (fun u : BoundaryS1 => ((1 / 4 : ℝ) • tgReflX2D b_q u.1) 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (((tgReflX2D b_q).continuous.comp continuous_subtype_val).const_smul (1 / 4 : ℝ))
      exact contDiffOn_chordS1.continuousOn.comp_continuous h0 fun u => by
        have hqn : ‖(1 / 4 : ℝ) • tgReflX2D b_q u.1‖ = 1 / 4 := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), directV4_norm_tgReflX2D,
            mem_sphere_zero_iff_norm.mp u.2, mul_one]
        exact abs_lt.mp (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 / 4 : ℝ) • tgReflX2D b_q u.1) (0 : Fin 2)).trans hqn.le).trans_lt (by norm_num))
    · refine Continuous.subtype_mk ?_ _
      have h1 : Continuous (fun u : BoundaryS1 => ((1 / 4 : ℝ) • tgReflX2D b_q u.1) 1) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (((tgReflX2D b_q).continuous.comp continuous_subtype_val).const_smul (1 / 4 : ℝ))
      exact contDiffOn_chordS1.continuousOn.comp_continuous h1 fun u => by
        have hqn : ‖(1 / 4 : ℝ) • tgReflX2D b_q u.1‖ = 1 / 4 := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), directV4_norm_tgReflX2D,
            mem_sphere_zero_iff_norm.mp u.2, mul_one]
        exact abs_lt.mp (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 / 4 : ℝ) • tgReflX2D b_q u.1) (1 : Fin 2)).trans hqn.le).trans_lt (by norm_num))
  have hseam_cont_inv : Continuous seamInv := by
    have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
    let e : BoundaryS1 ≃ torusPuncturedBdry :=
      { toFun := seamFwd, invFun := seamInv, left_inv := hseam_left, right_inv := hseam_right }
    exact (hseam_cont_fwd.homeoOfEquivCompactToT2 (f := e)).continuous_symm
  let seamParam : BoundaryS1 ≃ₜ torusPuncturedBdry :=
    { toFun := seamFwd, invFun := seamInv, left_inv := hseam_left, right_inv := hseam_right,
      continuous_toFun := hseam_cont_fwd, continuous_invFun := hseam_cont_inv }
  -- Seam collar identity on `127/512 < ‖u‖ < 65/256, ‖v‖ < 9/8`:
  have hcollar_eq : ∀ u v : Euc 2, 127 / 512 < ‖u‖ → ‖u‖ < 65 / 256 → ‖v‖ < 9 / 8 →
      torusChordMap (euc2ProdToEuc4 (u, v)) ∈ torusOpenDom ∧
      torusMap (torusChordMap (euc2ProdToEuc4 (u, v))) =
        F_base (euc2ProdToEuc4 (u_k + r_i • directV4InnerRadial b_q u, v)) := by
    intro u v hu_lo hu_hi hv_hi
    have hu_lt1 : ‖u‖ < 1 := hu_hi.trans (by norm_num)
    have hv_lt54 : ‖v‖ < 5 / 4 := hv_hi.trans (by norm_num)
    obtain ⟨hdom, hθ, hφ, hv⟩ := directV4_chordMap_bounds hu_lt1 hv_lt54
    have hu0 : |u 0| < 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans_lt hu_lt1
    have hu1 : |u 1| < 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans_lt hu_lt1
    have hθ0 : -1 < (chordS1 (u 0)) 0 := by
      change -1 < 1 - (u 0) ^ 2 / 2; nlinarith [(abs_lt.mp hu0).1, (abs_lt.mp hu0).2]
    have hφ0 : -1 < (chordS1 (u 1)) 0 := by
      change -1 < 1 - (u 1) ^ 2 / 2; nlinarith [(abs_lt.mp hu1).1, (abs_lt.mp hu1).2]
    have hinv : directV4ChordInv (torusChordMap (euc2ProdToEuc4 (u, v))) = euc2ProdToEuc4 (u, v) :=
      directV4_chordMap_leftInverse ⟨by simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hu_lt1,
        by simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hv_lt54⟩
    have hQ : directV4ChordQ (torusChordMap (euc2ProdToEuc4 (u, v))) = u := by
      have := congrArg euc4FstCLM hinv
      simpa [directV4ChordInv, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
    have hz_in : torusChordMap (euc2ProdToEuc4 (u, v)) ∈ U_inner :=
      ⟨⟨hdom, by rwa [hθ], by rwa [hφ]⟩, by rw [hQ]; exact hu_lo,
        by rw [hQ]; linarith, by rwa [hv]⟩
    refine ⟨Or.inl (Or.inl hz_in), ?_⟩
    rw [heq_inner _ hz_in]
    dsimp only [f_inner]; rw [hQ, hv]
    have hu_0 : 0 < ‖u‖ := by linarith
    have hu_2 : ‖u‖ < 1 / 2 := by linarith
    have hun := directV4InnerRadial_norm b_q hu_0 hu_2
    exact hψ_start _ _ (by rw [hun]; linarith) (by rw [hun]; linarith) hv_hi.le
  -- `basisA` and `basisB` land in `U_far`!
  have hbasis_far (t : ℝ) (ht : |t| ≤ 1 / 8) : (3 / 8 : ℝ) < ‖rotAngle2D t torusAntiE0 - torusBaseE0‖ ^ 2 := by
    have hcos : (1 / 2 : ℝ) < Real.cos t := by
      have h1 : -(Real.pi / 3) < t ∧ t < Real.pi / 3 := by
        have hpi := Real.two_le_pi
        exact ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
      have hcos_eq : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
      rw [← hcos_eq]
      by_cases ht0 : 0 ≤ t
      · exact Real.strictAntiOn_cos ⟨ht0, by linarith [Real.two_le_pi]⟩
          ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩ h1.2
      · push Not at ht0
        rw [← Real.cos_neg t]
        exact Real.strictAntiOn_cos ⟨by linarith, by linarith [Real.two_le_pi]⟩
          ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩ (by linarith)
    have hnorm : ‖rotAngle2D t torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
    have hsq : ‖rotAngle2D t torusAntiE0 - torusBaseE0‖ ^ 2 = 2 * (1 - (rotAngle2D t torusAntiE0) 0) := by
      have hn : (rotAngle2D t torusAntiE0) 0 ^ 2 + (rotAngle2D t torusAntiE0) 1 ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq (rotAngle2D t torusAntiE0); rw [Fin.sum_univ_two, hnorm] at h
        simpa [Real.norm_eq_abs, sq_abs] using h.symm
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
        sub_zero, Real.norm_eq_abs, sq_abs]; nlinarith
    rw [hsq, rotAngle2D_torusAntiE0]
    simp only [Matrix.cons_val_zero]
    linarith
  refine ⟨torusMap, torusOpenDom, seamParam, hdom_open, htor_cd, htor_bij, htor_dom, htor_inj,
    ?_, ?_, ?_, ?_, hcollar_eq⟩
  · -- `hseam_glue`:
    intro p
    let q : Euc 2 := (1 / 4 : ℝ) • tgReflX2D b_q p.1.1.1
    have hqn : ‖q‖ = 1 / 4 := by
      dsimp only [q]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), directV4_norm_tgReflX2D,
        mem_sphere_zero_iff_norm.mp p.2, mul_one]
    have hv_lt : ‖(p.1.2 : Euc 2)‖ < 9 / 8 :=
      (mem_closedBall_zero_iff.mp p.1.2.2).trans_lt (by norm_num)
    have hcol := (hcollar_eq q p.1.2.1 (by linarith) (by linarith) hv_lt).2
    have hrad : directV4InnerRadial b_q q = p.1.1.1 := by
      dsimp only [directV4InnerRadial, q]
      rw [hqn, map_smul, map_smul, directV4_tgReflX2D_invol, smul_smul]; norm_num
    rw [hrad] at hcol
    have hEq_ch : torusThickMap (seamParam ⟨p.1.1.1, p.2⟩).1.1.1 (seamParam ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1 =
        torusChordMap (euc2ProdToEuc4 (q, p.1.2.1)) := by
      simp [seamParam, seamFwd, torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4, q]
    rw [hEq_ch, hcol]
    rfl
  · -- `hbasisA`:
    intro p
    have hA_far : torusBasisAMap p ∈ U_far := by
      unfold torusBasisAMap
      have hθ : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
      have hφ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by
        rw [norm_rotAngle2D, norm_torusAntiE0]
      have hv : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0‖ = 1 := by
        rw [norm_rotAngle2D, norm_torusBaseE0]
      have hv0 : |(rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0) 0| < 2 :=
        ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0) (0 : Fin 2)).trans hv.le).trans_lt (by norm_num)
      have hv1 : |(rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0) 1| < 2 :=
        ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0) (1 : Fin 2)).trans hv.le).trans_lt (by norm_num)
      obtain ⟨h1, h2, _, hdom⟩ := torusThickInv_leftInverse_open hθ hφ hv0 hv1
      refine ⟨T.htor_dom_full ⟨_, _, _, hθ, hφ, hv.le, rfl⟩, hdom, ?_⟩
      change 3 / 8 < ‖torusThickInvTheta _ - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi _ - torusBaseE0‖ ^ 2
      rw [h1, h2]
      have ht : |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 0| ≤ 1 / 8 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
        exact mul_le_of_le_one_right (by norm_num)
          ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) 0).trans (mem_closedBall_zero_iff.mp p.1.2.2))
      linarith [hbasis_far _ ht, sq_nonneg ‖(p.1.1 : Euc 2) - torusBaseE0‖]
    exact heq_far _ hA_far
  · -- `hbasisB`:
    intro p
    have hB_far : torusBasisBMap p ∈ U_far := by
      unfold torusBasisBMap
      have hθ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by
        rw [norm_rotAngle2D, norm_torusAntiE0]
      have hφ : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
      have hv : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0‖ = 1 := by
        rw [norm_rotAngle2D, norm_torusAntiE0]
      have hv0 : |(rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0) 0| < 2 :=
        ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0) (0 : Fin 2)).trans hv.le).trans_lt (by norm_num)
      have hv1 : |(rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0) 1| < 2 :=
        ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0) (1 : Fin 2)).trans hv.le).trans_lt (by norm_num)
      obtain ⟨h1, h2, _, hdom⟩ := torusThickInv_leftInverse_open hθ hφ hv0 hv1
      refine ⟨T.htor_dom_full ⟨_, _, _, hθ, hφ, hv.le, rfl⟩, hdom, ?_⟩
      change 3 / 8 < ‖torusThickInvTheta _ - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi _ - torusBaseE0‖ ^ 2
      rw [h1, h2]
      have ht : |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 0| ≤ 1 / 8 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
        exact mul_le_of_le_one_right (by norm_num)
          ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) 0).trans (mem_closedBall_zero_iff.mp p.1.2.2))
      linarith [hbasis_far _ ht, sq_nonneg ‖(p.1.1 : Euc 2) - torusBaseE0‖]
    exact heq_far _ hB_far
  · -- Exact image containment:
    rintro _ ⟨z, hz, rfl⟩
    rcases hpunc_decomp z hz with h1 | h2 | h3
    · left
      rw [heq_inner z h1.1]
      have hq_0 : 0 < ‖directV4ChordQ z‖ := by linarith [h1.2.1]
      have hq_2 : ‖directV4ChordQ z‖ < 1 / 2 := by linarith [h1.2.2.1]
      have hun := directV4InnerRadial_norm b_q hq_0 hq_2
      refine ⟨f_inner z, ⟨?_, ?_, ?_⟩, rfl⟩
      · simp only [f_inner, euc4ToEuc2Prod_euc2ProdToEuc4]; rw [hun]; linarith [h1.2.2.1]
      · simp only [f_inner, euc4ToEuc2Prod_euc2ProdToEuc4]; rw [hun]; linarith [h1.2.1]
      · simp only [f_inner, euc4ToEuc2Prod_euc2ProdToEuc4]; exact h1.2.2.2
    · right
      rw [heq_mid z h2.1]
      obtain ⟨hfm_full, htr_dom, _, hfm_out⟩ := hmid_full z h2.1 h2.2.1 h2.2.2.1 h2.2.2.2
      refine ⟨f_mid z, ⟨hfm_full, hfm_out, fun q0 w0 hq0 hw0 hEq => ?_⟩, rfl⟩
      have h0_dom : euc2ProdToEuc4 (q0, w0) ∈ directV4ChordDom := by
        refine ⟨?_, ?_⟩
        · simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hq0.trans (by norm_num)
        · simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hw0.trans_lt (by norm_num)
      have hinv := congrArg directV4ChordInv hEq
      rw [directV4_chordMap_leftInverse htr_dom, directV4_chordMap_leftInverse h0_dom] at hinv
      have hA : euc4FstCLM (directV4ChordInv z) = directV4ChordQ z := by
        simp [directV4ChordInv, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hB : euc4SndCLM (directV4ChordInv z) = torusThickInvV z := by
        simp [directV4ChordInv, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      dsimp only [directV4CollarTransition] at hinv
      rw [hA, hB] at hinv
      have hq_eq : (directV4CollarSQ r_i ‖directV4ChordQ z‖ / ‖directV4ChordQ z‖) • directV4ChordQ z = q0 := by
        have := congrArg (fun w => (euc4ToEuc2Prod w).1) hinv
        simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using this
      have hv_eq : directV4CollarSV ρ_k ‖directV4ChordQ z‖ • torusThickInvV z = w0 := by
        have := congrArg (fun w => (euc4ToEuc2Prod w).2) hinv
        simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using this
      have hsp := directV4CollarSQ_pos_and_deriv hr0 hr8 (by linarith [h2.2.1] : 191 / 512 ≤ ‖directV4ChordQ z‖)
      have hsq_lt : directV4CollarSQ r_i ‖directV4ChordQ z‖ < 7 / 16 := by
        have hn : ‖q0‖ = directV4CollarSQ r_i ‖directV4ChordQ z‖ := by
          rw [← hq_eq, norm_smul, Real.norm_of_nonneg (div_nonneg hsp.1.le (by linarith [h2.2.1])),
            div_mul_cancel₀ _ (by linarith [h2.2.1])]
        linarith
      have hqz_le : ‖directV4ChordQ z‖ ≤ 7 / 16 := by
        by_contra hgt; push Not at hgt
        rw [directV4CollarSQ_eq_right hgt.le] at hsq_lt; linarith
      rw [← hv_eq, directV4CollarSV_eq_left hqz_le, norm_smul, Real.norm_of_nonneg hρk0.le]
      exact mul_le_of_le_one_right hρk0.le h2.2.2.2
    · right
      rw [heq_far z h3.1]
      exact ⟨z, ⟨modelPuncturedTorus4D_subset_swarmFullThickTorus4D hz,
        fun q w hq hw => h3.2 q w (hq.trans (hr8.trans_lt (by norm_num))) hw,
        fun q w hq hw hEq => (h3.2 q w (hq.trans (by norm_num)) hw hEq).elim⟩, rfl⟩

/-- **Seam-Openness Helper (`directV4_seam_open_of_collar_match`)**:
Turns the start-collar matching conclusion of `directV4_glue_tube_onto_parTorus` directly into the
exact `P1ATorusChartPieces_piece.hseam_open` condition! -/
theorem directV4_seam_open_of_collar_match
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {g : ℕ} (u_c : Fin g → Euc 2) (r_c : Fin g → ℝ)
    (hr_pos : ∀ l, 0 < r_c l) (hu_in : ∀ l, ‖u_c l‖ + r_c l < 1)
    (hu_gap : Pairwise fun l₁ l₂ => r_c l₁ + r_c l₂ < ‖u_c l₁ - u_c l₂‖)
    {F_base : Euc4 → M} {UF : Set Euc4}
    (hUF_open : IsOpen UF)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_base UF)
    (hF_bij : ∀ z ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_base z) ∘ F_base) z))
    (hF_dom : handleToEuc4 '' {p : StandardHandle | ∀ l, r_c l ≤ ‖(p.1 : Euc 2) - u_c l‖} ⊆ UF)
    (j : Fin g) (b_q : Bool) {torusMap : Euc4 → M} {torusOpenDom : Set Euc4}
    (hcollar_eq : ∀ u v : Euc 2, 127 / 512 < ‖u‖ → ‖u‖ < 65 / 256 → ‖v‖ < 9 / 8 →
      torusChordMap (euc2ProdToEuc4 (u, v)) ∈ torusOpenDom ∧
      torusMap (torusChordMap (euc2ProdToEuc4 (u, v))) =
        F_base (euc2ProdToEuc4 (u_c j + r_c j • directV4InnerRadial b_q u, v)))
    (p : StandardHandle) (hp : ‖(p.1 : Euc 2) - u_c j‖ = r_c j) (hpv : (p.2 : Euc 2) ∈ OpenD2) :
    ∃ W : Set M, IsOpen W ∧ F_base (handleToEuc4 p) ∈ W ∧
      W ⊆ F_base '' (handleToEuc4 '' (handleInterior ∩
            {q : StandardHandle | ∀ l, r_c l < ‖(q.1 : Euc 2) - u_c l‖})) ∪
          (torusMap '' modelPuncturedTorus4DInt) ∪
          F_base '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc 2) - u_c j‖ = r_c j} ∩
            {q : StandardHandle | (q.2 : Euc 2) ∈ OpenD2})) := by
  have hp_norm : ‖(p.1 : Euc 2)‖ < 1 := by
    have htri := norm_add_le (u_c j) ((p.1 : Euc 2) - u_c j)
    rw [add_sub_cancel] at htri
    linarith [hu_in j]
  have hp_other : ∀ l : Fin g, l ≠ j → r_c l < ‖(p.1 : Euc 2) - u_c l‖ := fun l hlj => by
    have hgap := hu_gap hlj
    have htri := norm_sub_le ((p.1 : Euc 2) - u_c l) ((p.1 : Euc 2) - u_c j)
    rw [show ((p.1 : Euc 2) - u_c l) - ((p.1 : Euc 2) - u_c j) = u_c j - u_c l by abel,
      norm_sub_rev (u_c j) (u_c l)] at htri
    linarith
  have hp_UF : handleToEuc4 p ∈ UF := hF_dom ⟨p, fun l => by
    by_cases hlj : l = j
    · subst hlj; exact hp.ge
    · exact (hp_other l hlj).le, rfl⟩
  let Up : Set Euc4 :=
    UF ∩ ({z : Euc4 | ‖euc4FstCLM z‖ < 1} ∩
      ({z : Euc4 | ‖euc4SndCLM z‖ < 1} ∩
        ((⋂ l : {l : Fin g // l ≠ j}, {z : Euc4 | r_c l.1 < ‖euc4FstCLM z - u_c l.1‖}) ∩
          {z : Euc4 | (63 / 64 : ℝ) * r_c j < ‖euc4FstCLM z - u_c j‖ ∧
            ‖euc4FstCLM z - u_c j‖ < (65 / 64 : ℝ) * r_c j})))
  have hUp_open : IsOpen Up :=
    hUF_open.inter ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      ((isOpen_lt euc4SndCLM.continuous.norm continuous_const).inter
        ((isOpen_iInter_of_finite fun l =>
          isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm).inter
          ((isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm).inter
            (isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const)))))
  have hp_Up : handleToEuc4 p ∈ Up := by
    refine ⟨hp_UF, ?_, ?_, ?_, ?_, ?_⟩
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).1‖ < 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp_norm
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).2‖ < 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_ball_zero_iff.mp hpv
    · refine mem_iInter.mpr fun l => ?_
      change r_c l.1 < ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).1 - u_c l.1‖
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp_other l.1 l.2
    · change (63 / 64 : ℝ) * r_c j < ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).1 - u_c j‖
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, hp]; linarith [hr_pos j]
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).1 - u_c j‖ < (65 / 64 : ℝ) * r_c j
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, hp]; linarith [hr_pos j]
  refine ⟨F_base '' Up,
    isOpen_image_of_contMDiffOn_bijective_fderiv hUF_open hF_cd hF_bij hUp_open inter_subset_left,
    ⟨handleToEuc4 p, hp_Up, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  let x : Euc 2 := euc4FstCLM z
  let v : Euc 2 := euc4SndCLM z
  have hx1 : ‖x‖ < 1 := hz.2.1
  have hv1 : ‖v‖ < 1 := hz.2.2.1
  have hoth : ∀ l : Fin g, l ≠ j → r_c l < ‖x - u_c l‖ := fun l hlj =>
    (mem_iInter.mp hz.2.2.2.1) ⟨l, hlj⟩
  have hlo : (63 / 64 : ℝ) * r_c j < ‖x - u_c j‖ := hz.2.2.2.2.1
  let q_h : StandardHandle := (⟨x, mem_closedBall_zero_iff.mpr hx1.le⟩, ⟨v, mem_closedBall_zero_iff.mpr hv1.le⟩)
  have hqh_eq : handleToEuc4 q_h = z := euc2ProdToEuc4_euc4ToEuc2Prod z
  rcases lt_trichotomy ‖x - u_c j‖ (r_c j) with hlt | heq | hgt
  · left; right
    let w : Euc 2 := (r_c j)⁻¹ • (x - u_c j)
    have hw_norm : ‖w‖ = ‖x - u_c j‖ / r_c j := by
      dsimp only [w]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr_pos j).le), div_eq_inv_mul]
    have hw_lo : 63 / 64 < ‖w‖ := by
      rw [hw_norm, lt_div_iff₀ (hr_pos j)]; exact hlo
    have hw_lt1 : ‖w‖ < 1 := by
      rw [hw_norm, div_lt_one (hr_pos j)]; exact hlt
    have hw_pos : 0 < ‖w‖ := by linarith
    let u : Euc 2 := tgReflX2D b_q (((2 - ‖w‖) / (4 * ‖w‖)) • w)
    have hu_norm : ‖u‖ = (2 - ‖w‖) / 4 := by
      dsimp only [u]
      rw [directV4_norm_tgReflX2D, norm_smul,
        Real.norm_of_nonneg (div_nonneg (by linarith) (by positivity))]
      field_simp [hw_pos.ne']
    have hu_gt : 1 / 4 < ‖u‖ := by rw [hu_norm]; linarith
    have hu_lt : ‖u‖ < 65 / 256 := by rw [hu_norm]; linarith
    have hrad : directV4InnerRadial b_q u = w := by
      dsimp only [directV4InnerRadial, u]
      rw [hu_norm, map_smul, map_smul, map_smul, directV4_tgReflX2D_invol, smul_smul]
      have hc : (2 - 4 * ((2 - ‖w‖) / 4)) / ((2 - ‖w‖) / 4) * ((2 - ‖w‖) / (4 * ‖w‖)) = 1 := by
        field_simp [hw_pos.ne', (show (2 : ℝ) - ‖w‖ ≠ 0 by linarith)]; ring
      rw [hc, one_smul]
    have hx_eq : u_c j + r_c j • directV4InnerRadial b_q u = x := by
      rw [hrad]; dsimp only [w]
      rw [smul_smul, mul_inv_cancel₀ (hr_pos j).ne', one_smul, add_sub_cancel]
    have hcol := (hcollar_eq u v (by linarith) hu_lt (hv1.trans (by norm_num))).2
    rw [hx_eq] at hcol
    have hz_eq : euc2ProdToEuc4 (x, v) = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    rw [hz_eq] at hcol
    refine ⟨torusChordMap (euc2ProdToEuc4 (u, v)), ?_, hcol⟩
    have hu0 : |u 0| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u (0 : Fin 2)).trans hu_lt.le).trans (by norm_num)
    have hu1 : |u 1| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u (1 : Fin 2)).trans hu_lt.le).trans (by norm_num)
    refine ⟨((⟨chordS1 (u 0), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hu0)⟩,
      ⟨chordS1 (u 1), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hu1)⟩),
      ⟨v, mem_closedBall_zero_iff.mpr hv1.le⟩), ⟨?_, mem_ball_zero_iff.mpr hv1⟩, ?_⟩
    · change (1 / 16 : ℝ) < ‖chordS1 (u 0) - torusBaseE0‖ ^ 2 + ‖chordS1 (u 1) - torusBaseE0‖ ^ 2
      rw [norm_sq_chordS1_sub_e0 hu0, norm_sq_chordS1_sub_e0 hu1]
      have hsq : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
        have h := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two] at h
        simpa [Real.norm_eq_abs, sq_abs] using h.symm
      rw [hsq]; nlinarith
    · simp [torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4]
  · right
    exact ⟨z, ⟨q_h, ⟨heq, mem_ball_zero_iff.mpr hv1⟩, hqh_eq⟩, rfl⟩
  · left; left
    refine ⟨z, ⟨q_h, ⟨⟨mem_ball_zero_iff.mpr hx1, mem_ball_zero_iff.mpr hv1⟩, fun l => ?_⟩, hqh_eq⟩, rfl⟩
    by_cases hlj : l = j
    · subst hlj; exact hgt
    · exact hoth l hlj

end TubeParTorusCollarGlue

#print axioms directV4_exists_disjoint_2d_strips_in_ball
#print axioms directV4_whitney_central_avoids_all_collars
#print axioms directV4_transverse_to_fst_bij
#print axioms directV4_parTorus_flipV1_eq
#print axioms directV4_parTorus_punctured_disjoint_all_whitney
#print axioms directV4_parTorus_transverse_own_whitney
#print axioms directV4_glue_tube_onto_parTorus
#print axioms directV4_seam_open_of_collar_match

end Poincare4DModern.Core
