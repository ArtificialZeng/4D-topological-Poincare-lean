import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_ShrinkLowerSlabControl5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Initial transverse perturbation with slab control on both actual cobordisms -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold
set_option maxHeartbeats 1600000 in
/-- The initial transverse construction on the same actual cylinder, with control on
both the shifted and the shrunk cobordisms. Before shrinking, only the outer extension
of the shifted tube is tightened. The actual attaching and belt tube relations are
unchanged at normal radius ≤1, which includes every argument used in the final shrink. -/
theorem exists_initial_transverse_upperHalf_isotopy_controlled_5d
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    {Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ}
    {M_mid M₁ : Type} [MetricSpace M_mid] [ChartedSpace Euc4 M_mid]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    {c₂ c₃ : ℕ → ℕ}
    (R : Regular23HandleCobordism5D (CappedCylinder U) P M_mid M₁ (Σ n : ℕ, Fin (c₂ n)) (Σ n : ℕ, Fin (c₃ n)))
    (ctrl : Regular23SlabControl5D Wctrl R)
    (belt : (Σ n : ℕ, Fin (c₂ n)) → AnnularCInfFramedSphere M_mid ∅)
    (att : (Σ n : ℕ, Fin (c₃ n)) → AnnularCInfFramedSphere M_mid ∅)
    (hatt_reg : ∀ j, (att j).IsRegular)
    (cS : (Σ n : ℕ, Fin (c₂ n)) → ℝ) (hcS_pos : ∀ i, 0 < cS i) (hcS_le : ∀ i, cS i ≤ 1 / 2)
    (cT : (Σ n : ℕ, Fin (c₃ n)) → ℝ) (hcT_pos : ∀ j, 0 < cT j) (hcT_le : ∀ j, cT j ≤ 1 / 2)
    (hloTube_eq : ∀ (i : (Σ n : ℕ, Fin (c₂ n))) (u : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3),
      R.loTube i (u, θ) = (belt i).framing (θ, ⟨cS i • u.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcS_pos i)]
        have hu : ‖u.1‖ ≤ 2 := mem_closedBall_zero_iff.mp u.2
        nlinarith only [hu, hcS_pos i, hcS_le i]⟩))
    (hhiTube_eq : ∀ (j : (Σ n : ℕ, Fin (c₃ n))) (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2),
      R.hiTube j (θ, w) = (att j).framing (θ, ⟨cT j • w.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcT_pos j)]
        have hw : ‖w.1‖ ≤ 2 := mem_closedBall_zero_iff.mp w.2
        nlinarith only [hw, hcT_pos j, hcT_le j]⟩)) :
    ∃ (R_slid R' : Regular23HandleCobordism5D (CappedCylinder U) P M_mid M₁ (Σ n : ℕ, Fin (c₂ n)) (Σ n : ℕ, Fin (c₃ n)))
      (att' : (Σ n : ℕ, Fin (c₃ n)) → AnnularCInfFramedSphere M_mid ∅)
      (hR_slid_C : R_slid.C = R.C)
      (hR'_C : R'.C = R.C)
      (ctrl_slid : Regular23SlabControl5D Wctrl R_slid)
      (ctrl_small : Regular23SlabControl5D Wctrl R'),

      -- `R_slid` properties (exact `Regular23SlabControl5D` preservation with ZERO loss in `K`!)
      R_slid.lo = hR_slid_C ▸ R.lo ∧
      R_slid.loTube = R.loTube ∧
      (∀ (m₁ : M₁) (s : unitInterval),
        (R_slid.hi.collarHiHomeo.symm (m₁, s)).1.1 = (R.hi.collarHiHomeo.symm (m₁, s)).1.1) ∧
      (∀ (j : (Σ n : ℕ, Fin (c₃ n))) (q : ModelH3),
        ∃ q₀ : ModelH3, ((R_slid.hi.h3Chart j).symm q).1.1 = ((R.hi.h3Chart j).symm q₀).1.1) ∧
      (∀ (j : (Σ n : ℕ, Fin (c₃ n))) (θ : unitSphere 3),
        R_slid.hiTube j (θ, ⟨0, mem_closedBall_self (by norm_num)⟩) = (att' j).core θ) ∧
      -- `R'` properties (uniform `cT' = 1 / 2` and `Set.range (R'.hiTube j) ⊆ Set.range (R.hiTube j)`)
      R'.lo = hR'_C ▸ R.lo ∧
      R'.loTube = R.loTube ∧
      (∀ j, Set.range (R'.hiTube j) ⊆ Set.range (R.hiTube j)) ∧
      (∀ (j : (Σ n : ℕ, Fin (c₃ n))) (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2),
        R'.hiTube j (θ, w) = (att' j).framing (θ, ⟨(1 / 2 : ℝ) • w.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          have hw : ‖w.1‖ ≤ 2 := mem_closedBall_zero_iff.mp w.2; linarith⟩)) ∧
      -- `att'` regularity, injectivity, local finiteness, disjointness, and transversality to ALL `belt i`!
      (∀ j, Function.Injective (att' j).framing) ∧
      LocallyFinite (fun j => Set.range (att' j).framing) ∧
      Pairwise (Disjoint on fun j => Set.range (att' j).framing) ∧
      (∀ (j : (Σ n : ℕ, Fin (c₃ n))) (θ : SphereS2) (v : ClosedD2),
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 ((att' j).framing (θ, v)) ∘ annularSphereLocalFramedMap4D (att' j) θ)
            (euc2ProdToEuc4 (sphereLocalCoord4D θ, v.1)))) ∧
      (∀ i j, {q : SphereS2 × SphereS2 | (belt i).core q.1 = (att' j).core q.2}.Finite) ∧
      (∀ i j (q : SphereS2 × SphereS2), (belt i).core q.1 = (att' j).core q.2 →
        IsManifoldTransverseAt 4
          (annularSphereLocalCoreMap4D (belt i) q.1)
          (annularSphereLocalCoreMap4D (att' j) q.2)
          (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2)) ∧
      (∀ (orient : SmoothOrientation4D M_mid) i j (q : SphereS2 × SphereS2),
        (belt i).core q.1 = (att' j).core q.2 →
        manifoldTransverseSign4D orient
          (annularSphereLocalCoreMap4D (belt i) q.1)
          (annularSphereLocalCoreMap4D (att' j) q.2)
          (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
      (∀ m : M_mid, (R_slid.hi.botEmb m).1 = (R.hi.botEmb m).1) ∧
      (∀ m : M_mid, (R'.hi.botEmb m).1 = (R.hi.botEmb m).1) := by
  classical
  have : CompactSpace (unitSphere 3) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace (Metric.closedBall (0 : Euc 2) 2) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 2)
  -- Step 1: For each `j`, pick all-`v` bijectivity radius `ρ_max j ≤ 1 / 2`, set `ρ_j := min (ρ_max j) (cT j / 2)`,
  -- and apply 2D Sard pushoff inside the finite set `F_j` of lower tubes meeting `Set.range (R.hiTube j)`!
  choose ρ_max hρ_pos hρ_half hρ_bij using fun j => (att j).exists_allV_bijective_radius (hatt_reg j)
  let ρ : (Σ n : ℕ, Fin (c₃ n)) → ℝ := fun j => min (ρ_max j) (cT j / 2)
  have hρ_j_pos : ∀ j, 0 < ρ j := fun j => lt_min (hρ_pos j) (half_pos (hcT_pos j))
  have hρ_j_le_max : ∀ j, ρ j ≤ ρ_max j := fun j => min_le_left _ _
  have hρ_j_le_half_cT : ∀ j, ρ j ≤ cT j / 2 := fun j => min_le_right _ _
  -- Shrunk intermediate sphere `g_base j := (att j).shiftFrameStep2 0 (ρ j)`: injective AND all-`v` bijective!
  let g_base : (Σ n : ℕ, Fin (c₃ n)) → AnnularCInfFramedSphere M_mid ∅ := fun j =>
    (att j).shiftFrameStep2 0 (ρ j) (hρ_j_pos j)
      (by rw [norm_zero, zero_add]; linarith [hρ_j_le_max j, hρ_half j])
  have hg_base_inj : ∀ j, Function.Injective (g_base j).framing := fun j p₁ p₂ hEq => by
    let w₁ : Metric.closedBall (0 : Euc 2) 2 := ⟨((cT j)⁻¹ * ρ j) • p₁.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos (inv_pos.mpr (hcT_pos j)) (hρ_j_pos j))]
      have h1 : (cT j)⁻¹ * ρ j ≤ 1 / 2 := by
        rw [inv_mul_le_iff₀ (hcT_pos j)]; linarith [hρ_j_le_half_cT j]
      nlinarith [mem_closedBall_zero_iff.mp p₁.2.2, norm_nonneg p₁.2.1]⟩
    let w₂ : Metric.closedBall (0 : Euc 2) 2 := ⟨((cT j)⁻¹ * ρ j) • p₂.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos (inv_pos.mpr (hcT_pos j)) (hρ_j_pos j))]
      have h1 : (cT j)⁻¹ * ρ j ≤ 1 / 2 := by
        rw [inv_mul_le_iff₀ (hcT_pos j)]; linarith [hρ_j_le_half_cT j]
      nlinarith [mem_closedBall_zero_iff.mp p₂.2.2, norm_nonneg p₂.2.1]⟩
    have ht1 : R.hiTube j (p₁.1, w₁) = (g_base j).framing p₁ := by
      refine (hhiTube_eq j p₁.1 w₁).trans ?_
      change (att j).framing (p₁.1, ⟨cT j • (((cT j)⁻¹ * ρ j) • p₁.2.1), _⟩) =
        (att j).framing (p₁.1, ⟨0 + ρ j • p₁.2.1, _⟩)
      congr 2; apply Subtype.ext; dsimp only
      rw [zero_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ (hcT_pos j).ne', one_mul]
    have ht2 : R.hiTube j (p₂.1, w₂) = (g_base j).framing p₂ := by
      refine (hhiTube_eq j p₂.1 w₂).trans ?_
      change (att j).framing (p₂.1, ⟨cT j • (((cT j)⁻¹ * ρ j) • p₂.2.1), _⟩) =
        (att j).framing (p₂.1, ⟨0 + ρ j • p₂.2.1, _⟩)
      congr 2; apply Subtype.ext; dsimp only
      rw [zero_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ (hcT_pos j).ne', one_mul]
    have h := R.injective_hiTube j (ht1.trans (hEq.trans ht2.symm))
    exact Prod.ext (Prod.mk.inj h).1
      (Subtype.ext (smul_right_injective (Euc 2)
        (mul_ne_zero (inv_ne_zero (hcT_pos j).ne') (hρ_j_pos j).ne')
        (congrArg Subtype.val (Prod.mk.inj h).2)))
  have hg_base_bij : ∀ j (θ : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((g_base j).framing (θ, v)) ∘ annularSphereLocalFramedMap4D (g_base j) θ)
          (euc2ProdToEuc4 (sphereLocalCoord4D θ, v.1))) := fun j θ v =>
    hρ_bij j 0 (ρ j) (hρ_j_pos j) (by simpa using hρ_j_le_max j) θ v
  -- For each `j`, only finitely many `i : (Σ n : ℕ, Fin (c₂ n))` have `Set.range (R.loTube i)` meeting `Set.range (R.hiTube j)`!
  have hF_fin : ∀ j : (Σ n : ℕ, Fin (c₃ n)), {i : (Σ n : ℕ, Fin (c₂ n)) | (Set.range (R.loTube i) ∩ Set.range (R.hiTube j)).Nonempty}.Finite := fun j =>
    R.locallyFinite_loTube.finite_nonempty_inter_compact (isCompact_range (R.continuous_hiTube j))
  -- Choose `u₀ j : Euc 2` with `‖u₀ j‖ < 1 / 4` (in `g_base j` normal coordinates) by 2D Sard!
  have hchoose_u : ∀ j : (Σ n : ℕ, Fin (c₃ n)),
      ∃ u₀ : Euc 2, ‖u₀‖ < 1 / 4 ∧
        ∀ (r_sub : ℝ) (hr_sub : 0 < r_sub) (hball : ‖u₀‖ + r_sub ≤ 1),
          let g' := (g_base j).shiftFrameStep2 u₀ r_sub hr_sub hball
          (∀ i : (Σ n : ℕ, Fin (c₂ n)), {q : SphereS2 × SphereS2 | (belt i).core q.1 = g'.core q.2}.Finite) ∧
          (∀ (i : (Σ n : ℕ, Fin (c₂ n))) (q : SphereS2 × SphereS2), (belt i).core q.1 = g'.core q.2 →
            IsManifoldTransverseAt 4
              (annularSphereLocalCoreMap4D (belt i) q.1)
              (annularSphereLocalCoreMap4D g' q.2)
              (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2)) ∧
          (∀ (orient : SmoothOrientation4D M_mid) (i : (Σ n : ℕ, Fin (c₂ n))) (q : SphereS2 × SphereS2),
            (belt i).core q.1 = g'.core q.2 →
            manifoldTransverseSign4D orient
              (annularSphereLocalCoreMap4D (belt i) q.1)
              (annularSphereLocalCoreMap4D g' q.2)
              (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) := by
    intro j
    let : Fintype ↥{i : (Σ n : ℕ, Fin (c₂ n)) | (Set.range (R.loTube i) ∩ Set.range (R.hiTube j)).Nonempty} :=
      (hF_fin j).fintype
    obtain ⟨u₀, hu₀_norm, hspec⟩ := exists_sard_normal_pushoff_transverse_4d
      (g_base j) (hg_base_inj j) (hg_base_bij j)
      (fun i : ↥{i : (Σ n : ℕ, Fin (c₂ n)) | (Set.range (R.loTube i) ∩ Set.range (R.hiTube j)).Nonempty} => belt i.1)
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
    refine ⟨u₀, hu₀_norm, fun r_sub hr_sub hball => ?_⟩
    let g' := (g_base j).shiftFrameStep2 u₀ r_sub hr_sub hball
    have hcore_in_hi : ∀ y : SphereS2, g'.core y ∈ Set.range (R.hiTube j) := fun y => by
      have hu₀_le : ‖u₀‖ ≤ 1 := by linarith
      let w_y : Metric.closedBall (0 : Euc 2) 2 := ⟨((cT j)⁻¹ * ρ j) • u₀, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (mul_pos (inv_pos.mpr (hcT_pos j)) (hρ_j_pos j))]
        have h1 : (cT j)⁻¹ * ρ j ≤ 1 / 2 := by
          rw [inv_mul_le_iff₀ (hcT_pos j)]; linarith [hρ_j_le_half_cT j]
        nlinarith [norm_nonneg u₀]⟩
      refine ⟨(y, w_y), ?_⟩
      refine (hhiTube_eq j y w_y).trans ?_
      change (att j).framing (y, ⟨cT j • (((cT j)⁻¹ * ρ j) • u₀), _⟩) =
        (att j).framing (y, ⟨0 + ρ j • (u₀ + r_sub • 0), _⟩)
      congr 2; apply Subtype.ext; dsimp only
      rw [smul_zero, add_zero, zero_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ (hcT_pos j).ne', one_mul]
    have hbelt_in_lo : ∀ (i : (Σ n : ℕ, Fin (c₂ n))) (x : SphereS2), (belt i).core x ∈ Set.range (R.loTube i) := fun i x => by
      refine ⟨(⟨0, mem_closedBall_self (by norm_num)⟩, x), ?_⟩
      refine (hloTube_eq i ⟨0, mem_closedBall_self (by norm_num)⟩ x).trans ?_
      change (belt i).framing (x, ⟨cS i • 0, _⟩) = (belt i).framing (x, ⟨0, _⟩)
      congr 2; apply Subtype.ext; dsimp only; simp
    have hmemF : ∀ (i : (Σ n : ℕ, Fin (c₂ n))) (q : SphereS2 × SphereS2), (belt i).core q.1 = g'.core q.2 →
        i ∈ {k : (Σ n : ℕ, Fin (c₂ n)) | (Set.range (R.loTube k) ∩ Set.range (R.hiTube j)).Nonempty} := fun i q hq =>
      ⟨(belt i).core q.1, hbelt_in_lo i q.1, hq ▸ hcore_in_hi q.2⟩
    obtain ⟨hfinF, htrF, hsgnF⟩ := hspec r_sub hr_sub hball
    refine ⟨fun i => ?_, fun i q hq => htrF ⟨i, hmemF i q hq⟩ q hq,
      fun orient i q hq => hsgnF orient ⟨i, hmemF i q hq⟩ q hq⟩
    by_cases hi : i ∈ {k : (Σ n : ℕ, Fin (c₂ n)) | (Set.range (R.loTube k) ∩ Set.range (R.hiTube j)).Nonempty}
    · exact hfinF ⟨i, hi⟩
    · have hemp : {q : SphereS2 × SphereS2 | (belt i).core q.1 = g'.core q.2} = ∅ := by
        ext q; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hq; exact hi (hmemF i q hq)
      rw [hemp]; exact Set.finite_empty
  choose u₀ hu₀_lt hSard using hchoose_u
  -- Step 2: Translate into `R.hiTube j` coordinates: `w₀ j := ((cT j)⁻¹ * ρ j) • u₀ j` has `‖w₀ j‖ < 1 / 8 ≤ 1 / 4`!
  let w₀ : (Σ n : ℕ, Fin (c₃ n)) → Euc 2 := fun j => ((cT j)⁻¹ * ρ j) • u₀ j
  have hw₀_le : ∀ j, ‖w₀ j‖ ≤ 1 / 4 := fun j => by
    dsimp only [w₀]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (inv_pos.mpr (hcT_pos j)) (hρ_j_pos j))]
    have h1 : (cT j)⁻¹ * ρ j ≤ 1 / 2 := by
      rw [inv_mul_le_iff₀ (hcT_pos j)]; linarith [hρ_j_le_half_cT j]
    nlinarith [hu₀_lt j, norm_nonneg (u₀ j)]
  -- Step 3: Realize `w₀` on `R` via `exists_shiftUpper3Handles45_5d` (preserving `Regular23SlabControl5D` with exact `K`!)
  obtain ⟨R_slid, hR_slid_C, hR_slid_lo, hR_slid_loTube, hR_slid_hiTube, hR_slid_col, hR_slid_H3⟩ :=
    exists_shiftUpper3Handles45_5d R w₀ hw₀_le
  have hmid_slid : ∀ m : M_mid, (R_slid.hi.botEmb m).1 = (R.hi.botEmb m).1 := by
    intro m
    rw [R_slid.hi_bot_eq m, R_slid.U_bot.uCol_zero_mem_collar m,
      R.hi_bot_eq m, R.U_bot.uCol_zero_mem_collar m, hR_slid_C]
  let ctrl_slid := regular23SlabControl_transfer_of_hiCollar_eq_and_H3_sub
    ctrl hR_slid_C hR_slid_lo hR_slid_col hR_slid_H3
  obtain ⟨ε, hε, htube_rad⟩ := exists_extendTightUpper3Handles_radius_bound ctrl_slid
  let R_tight := extendTightUpper3Handles_5d R_slid ε hε
  let ctrl_tight := regular23SlabControl_extendTightUpper3Handles_5d ctrl_slid ε hε
  have htube_tight : ∀ j ∈ (Set.univ : Set (Σ n : ℕ, Fin (c₃ n))), ∀ q,
      |(Wctrl.r (R_tight.hi.botEmb (R_tight.hiTube j q)).1).1 - (j.1 : ℝ)| ≤
        ((ctrl_slid.K + 1 : ℕ) : ℝ) := by
    intro j _ q
    simpa only [Nat.cast_add, Nat.cast_one] using htube_rad j q
  -- Step 4: Shrink `R_slid` by `s j := min (1 / 8) (ρ j / (4 * cT j))` so `R'.hiTube j (θ, w) = (att' j).framing (θ, (1/2) • w)`!
  let s : (Σ n : ℕ, Fin (c₃ n)) → ℝ := fun j => min (1 / 8) (ρ j / (4 * cT j))
  have hs_pos : ∀ j, 0 < s j := fun j => lt_min (by norm_num) (div_pos (hρ_j_pos j) (by linarith [hcT_pos j]))
  have hs_le_eighth : ∀ j, s j ≤ 1 / 8 := fun j => min_le_left _ _
  have hs_le_half : ∀ j, s j ≤ 1 / 2 := fun j => le_trans (hs_le_eighth j) (by norm_num)
  let r_sub : (Σ n : ℕ, Fin (c₃ n)) → ℝ := fun j => 2 * cT j * s j / ρ j
  have hr_sub_pos : ∀ j, 0 < r_sub j := fun j =>
    div_pos (mul_pos (by linarith [hcT_pos j]) (hs_pos j)) (hρ_j_pos j)
  have hr_sub_le_half : ∀ j, r_sub j ≤ 1 / 2 := fun j => by
    have hle : s j ≤ ρ j / (4 * cT j) := min_le_right _ _
    have h4c : 0 < 4 * cT j := by linarith [hcT_pos j]
    have hmul : s j * (4 * cT j) ≤ ρ j := (le_div_iff₀ h4c).mp hle
    dsimp only [r_sub]
    rw [div_le_iff₀ (hρ_j_pos j)]
    linarith
  have hball_sub : ∀ j, ‖u₀ j‖ + r_sub j ≤ 1 := fun j => by linarith [hu₀_lt j, hr_sub_le_half j]
  let att' : (Σ n : ℕ, Fin (c₃ n)) → AnnularCInfFramedSphere M_mid ∅ := fun j =>
    (g_base j).shiftFrameStep2 (u₀ j) (r_sub j) (hr_sub_pos j) (hball_sub j)
  let R' := shrinkUpper3Handles_5d R_tight Set.univ s hs_pos hs_le_half
  let ctrl_small := regular23SlabControl_shrinkUpper3Handles_5d ctrl_tight Set.univ s hs_pos hs_le_half
    (ctrl_slid.K + 1) htube_tight
  -- Check `R_slid.hiTube j (θ, 0) = (att' j).core θ`!
  have hR_slid_core : ∀ (j : (Σ n : ℕ, Fin (c₃ n))) (θ : unitSphere 3),
      R_slid.hiTube j (θ, ⟨0, mem_closedBall_self (by norm_num)⟩) = (att' j).core θ := fun j θ => by
    rw [hR_slid_hiTube j θ ⟨0, mem_closedBall_self (by norm_num)⟩]
    have h0 : ((ballShiftIsotopy45 (w₀ j) (hw₀_le j)).homeo 1 ⟨0, mem_closedBall_self (by norm_num)⟩).1 = w₀ j := by
      rw [ballShiftIsotopy45_apply_inner (w₀ j) (hw₀_le j) _ (by simp)]; simp
    refine (hhiTube_eq j θ _).trans ?_
    change (att j).framing (θ, ⟨cT j • ((ballShiftIsotopy45 (w₀ j) (hw₀_le j)).homeo 1 _).1, _⟩) =
      (att j).framing (θ, ⟨0 + ρ j • (u₀ j + r_sub j • 0), _⟩)
    congr 2; apply Subtype.ext; dsimp only
    rw [h0, smul_zero, add_zero, zero_add]
    dsimp only [w₀]; rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ (hcT_pos j).ne', one_mul]
  -- Check `R'.hiTube j (θ, w) = (att' j).framing (θ, (1/2) • w)`!
  have hR'_hiTube : ∀ (j : (Σ n : ℕ, Fin (c₃ n))) (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2),
      R'.hiTube j (θ, w) = (att' j).framing (θ, ⟨(1 / 2 : ℝ) • w.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hw : ‖w.1‖ ≤ 2 := mem_closedBall_zero_iff.mp w.2; linarith⟩) := fun j θ w => by
    rw [shrinkUpper3Handles_5d_hiTube_mem R_tight Set.univ s hs_pos hs_le_half (mem_univ j) θ w]
    let sw : Metric.closedBall (0 : Euc 2) 2 := ⟨s j • w.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hs_pos j)]
      nlinarith [hs_le_eighth j, mem_closedBall_zero_iff.mp w.2, norm_nonneg w.1]⟩
    have hsw_le : ‖sw.1‖ ≤ 1 / 4 := by
      change ‖s j • w.1‖ ≤ 1 / 4
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs_pos j)]
      nlinarith [hs_le_eighth j, mem_closedBall_zero_iff.mp w.2, norm_nonneg w.1]
    have htight : R_tight.hiTube j (θ, sw) = R_slid.hiTube j (θ, sw) :=
      extendTightUpper3Handles_5d_hiTube_of_le_one R_slid ε hε j (θ, sw) (hsw_le.trans (by norm_num))
    change R_tight.hiTube j (θ, sw) = _
    rw [htight, hR_slid_hiTube j θ sw]
    have hshift : ((ballShiftIsotopy45 (w₀ j) (hw₀_le j)).homeo 1 sw).1 = s j • w.1 + w₀ j :=
      ballShiftIsotopy45_apply_inner (w₀ j) (hw₀_le j) sw hsw_le
    refine (hhiTube_eq j θ _).trans ?_
    change (att j).framing (θ, ⟨cT j • ((ballShiftIsotopy45 (w₀ j) (hw₀_le j)).homeo 1 sw).1, _⟩) =
      (att j).framing (θ, ⟨0 + ρ j • (u₀ j + r_sub j • ((1 / 2 : ℝ) • w.1)), _⟩)
    congr 2; apply Subtype.ext; dsimp only
    rw [hshift, zero_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    dsimp only [w₀, r_sub]
    rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ (hcT_pos j).ne', one_mul, add_comm]
    congr 1; congr 1
    field_simp [(hρ_j_pos j).ne']
  -- Check `Set.range (att' j).framing = Set.range (R'.hiTube j)`!
  have hrange_att' : ∀ j, Set.range (att' j).framing = Set.range (R'.hiTube j) := fun j => by
    ext m; constructor
    · rintro ⟨⟨θ, v⟩, rfl⟩
      let w : Metric.closedBall (0 : Euc 2) 2 := ⟨(2 : ℝ) • v.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [mem_closedBall_zero_iff.mp v.2]⟩
      refine ⟨(θ, w), ?_⟩
      rw [hR'_hiTube j θ w]
      congr 2; apply Subtype.ext; change (1 / 2 : ℝ) • ((2 : ℝ) • v.1) = v.1
      rw [smul_smul]; norm_num
    · rintro ⟨⟨θ, w⟩, rfl⟩
      rw [hR'_hiTube j θ w]; exact ⟨_, rfl⟩
  -- Check all-`v` bijectivity of `att' j` (from `hρ_bij j` since `att' j` is `att j` shifted by `ρ j • u₀ j` and scaled by `ρ j * r_sub j`)!
  have hatt'_bij : ∀ (j : (Σ n : ℕ, Fin (c₃ n))) (θ : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((att' j).framing (θ, v)) ∘ annularSphereLocalFramedMap4D (att' j) θ)
          (euc2ProdToEuc4 (sphereLocalCoord4D θ, v.1))) := fun j θ v => by
    let v_tot : Euc 2 := ρ j • u₀ j
    let r_tot : ℝ := ρ j * r_sub j
    have hr_tot_pos : 0 < r_tot := mul_pos (hρ_j_pos j) (hr_sub_pos j)
    have hsum_le : ‖v_tot‖ + r_tot ≤ ρ_max j := by
      have h1 : ‖v_tot‖ = ρ j * ‖u₀ j‖ := by
        dsimp only [v_tot]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρ_j_pos j)]
      rw [h1]
      have h2 : ρ j * ‖u₀ j‖ + ρ j * r_sub j = ρ j * (‖u₀ j‖ + r_sub j) := by ring
      rw [show r_tot = ρ j * r_sub j from rfl, h2]
      have h3 : ρ j * (‖u₀ j‖ + r_sub j) ≤ ρ j * 1 :=
        mul_le_mul_of_nonneg_left (hball_sub j) (hρ_j_pos j).le
      linarith [hρ_j_le_max j]
    let g_tot := (att j).shiftFrameStep2 v_tot r_tot hr_tot_pos (by linarith [hρ_half j])
    have hfr_eq : (att' j).framing (θ, v) = g_tot.framing (θ, v) := by
      change (att j).framing (θ, ⟨0 + ρ j • (u₀ j + r_sub j • v.1), _⟩) =
        (att j).framing (θ, ⟨v_tot + r_tot • v.1, _⟩)
      congr 2; apply Subtype.ext; dsimp only
      rw [zero_add, smul_add, smul_smul]
    have hmap_eq : annularSphereLocalFramedMap4D (att' j) θ = annularSphereLocalFramedMap4D g_tot θ := by
      funext z
      change (att j).extMap (_, 0 + ρ j • (u₀ j + r_sub j • (euc4ToEuc2Prod z).2)) =
        (att j).extMap (_, v_tot + r_tot • (euc4ToEuc2Prod z).2)
      congr 1; apply Prod.ext
      · rfl
      · dsimp only; rw [zero_add, smul_add, smul_smul]
    rw [hfr_eq, hmap_eq]
    exact hρ_bij j v_tot r_tot hr_tot_pos hsum_le θ v
  refine ⟨R_slid, R', att', hR_slid_C, hR_slid_C, ctrl_slid, ctrl_small,
    hR_slid_lo, hR_slid_loTube, hR_slid_col, hR_slid_H3,
    hR_slid_core, hR_slid_lo, hR_slid_loTube, ?_, hR'_hiTube,
    fun j => (g_base j).shiftFrame_framing_injStep2 (hg_base_inj j) (u₀ j) (r_sub j) (hr_sub_pos j) (hball_sub j),
    R'.locallyFinite_hiTube.subset fun j => (hrange_att' j).le,
    fun j₁ j₂ hne => by
      change Disjoint (Set.range (att' j₁).framing) (Set.range (att' j₂).framing)
      rw [hrange_att' j₁, hrange_att' j₂]; exact R'.disjoint_hiTube hne,
    hatt'_bij,
    fun i j => (hSard j (r_sub j) (hr_sub_pos j) (hball_sub j)).1 i,
    fun i j q hq => (hSard j (r_sub j) (hr_sub_pos j) (hball_sub j)).2.1 i q hq,
    fun orient i j q hq => (hSard j (r_sub j) (hr_sub_pos j) (hball_sub j)).2.2 orient i q hq,
    hmid_slid, fun m => hmid_slid m⟩
  · intro j; rintro _ ⟨⟨θ, w⟩, rfl⟩
    rw [shrinkUpper3Handles_5d_hiTube_mem R_tight Set.univ s hs_pos hs_le_half (mem_univ j) θ w]
    let sw : Metric.closedBall (0 : Euc 2) 2 := ⟨s j • w.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hs_pos j)]
      nlinarith [hs_le_eighth j, mem_closedBall_zero_iff.mp w.2, norm_nonneg w.1]⟩
    have hsw_le : ‖sw.1‖ ≤ 1 := by
      change ‖s j • w.1‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs_pos j)]
      nlinarith [hs_le_eighth j, mem_closedBall_zero_iff.mp w.2, norm_nonneg w.1]
    have htight : R_tight.hiTube j (θ, sw) = R_slid.hiTube j (θ, sw) :=
      extendTightUpper3Handles_5d_hiTube_of_le_one R_slid ε hε j (θ, sw) hsw_le
    change R_tight.hiTube j (θ, sw) ∈ Set.range (R.hiTube j)
    rw [htight, hR_slid_hiTube j θ sw]
    exact ⟨_, rfl⟩

#print axioms exists_initial_transverse_upperHalf_isotopy_controlled_5d
end Poincare4DModern.Outer
