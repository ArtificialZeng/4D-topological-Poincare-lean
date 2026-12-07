import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalAttack_01A_SignJump4D

/-!
# AGY #67 — Adversarial `IsEmpty` / `¬` Obstructions on Frozen `SwarmV5BaseR3`

Builds on `SwarmV5FinalAttack_01A_SignJump4D` (`swarmV5Final_reflect_vs_local_sign`) to prove:
- `swarmV5Final_m2_sym_U_local_sign_sum_eq_two_northPole`
- `swarmV5Final_m2_sym_U_local_sign_sum_mod4_of_odd_northPole`
- `swarmV5Final_m2_isEmpty_of_northPole_odd_and_balanced` (**`IsEmpty (SwarmV5FinalM2 fb pre)`**)
- `swarmV5Final_m2_isEmpty_of_unique_northPole_fiber_hit` (**`IsEmpty (SwarmV5FinalM2 fb pre)`**)
- `swarmV5Final_m2_sym_sym_local_sign_sum_eq_two_xor_northPole`
- `swarmV5Final_m2_self_sym_local_sign_sum_eq_four_northPole`
- `swarmV5Final_m2_isEmpty_of_self_sym_northPole_odd_balanced` (**`IsEmpty (SwarmV5FinalM2 fb pre)`**)
- `swarmV5Final_m3_piped_punctured_sphere_no_involution` (downstream M3 obstruction)
- `swarmV5Final_northPole_four_hit_no_involution` (concrete 4-hit finite non-vacuity check)

All results depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

/-! ## Section 2: Sign-Sum Arithmetic, Finiteness, & `IsEmpty (SwarmV5FinalM2 fb pre)` Obstructions -/

section SignSumAndObstructions

private lemma atk_manifoldSign_pm_one_or_zero
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) (α β : Euc 2 → M) (x y : Euc 2) :
    manifoldTransverseSign4D orient α β x y = 1 ∨
    manifoldTransverseSign4D orient α β x y = -1 ∨
    manifoldTransverseSign4D orient α β x y = 0 := by
  unfold manifoldTransverseSign4D transverseSign; dsimp only
  rcases orient.chartSign_eq_pm_one (chartAt Euc4 (α x))
      (IsManifold.chart_mem_maximalAtlas (α x)) (α x) (mem_chart_source Euc4 (α x)) with hc | hc <;>
    rw [hc] <;> split_ifs <;> simp

private lemma atk_sum_zero_of_sign_flip_inv {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℤ) (hf : ∀ x ∈ s, f x = 1 ∨ f x = -1)
    (inv : {x // x ∈ s} → {x // x ∈ s})
    (hinv : Function.Involutive inv)
    (hflip : ∀ x, decide (0 < f (inv x).1) = !(decide (0 < f x.1))) :
    ∑ x ∈ s, f x = 0 := by
  have hneg : ∀ x : {x // x ∈ s}, f (inv x).1 = -f x.1 := fun x => by
    have hfl := hflip x
    rcases hf x.1 x.2 with hx | hx <;> rcases hf (inv x).1 (inv x).2 with hi | hi <;>
      simp [hx, hi] at hfl ⊢
  have heq : ∑ x ∈ s.attach, f x.1 = ∑ x ∈ s.attach, f (inv x).1 :=
    Fintype.sum_equiv hinv.toPerm (fun x => f x.1) (fun x => f (inv x).1) fun x => by
      simp [Function.Involutive.toPerm, hinv x]
  have hsum : ∑ x ∈ s.attach, f x.1 = -(∑ x ∈ s.attach, f x.1) := by
    conv_lhs => rw [heq]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => hneg x
  rw [Finset.sum_attach s f] at hsum; linarith

private lemma atk_odd_sum_pm_one {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℤ) (hf : ∀ x ∈ s, f x = 1 ∨ f x = -1)
    (hodd : Odd s.card) :
    (∑ x ∈ s, f x) % 2 = 1 := by
  have hmod : ∀ t : Finset α, (∀ x ∈ t, f x = 1 ∨ f x = -1) →
      (∑ x ∈ t, f x) % 2 = (t.card : ℤ) % 2 := fun t => by
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert a t ha ih =>
      intro ht
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      have hih := ih fun x hx => ht x (Finset.mem_insert_of_mem hx)
      rcases ht a (Finset.mem_insert_self a t) with h1 | h1 <;> rw [h1] <;> omega
  rw [hmod s hf]; obtain ⟨m, hm⟩ := hodd; rw [hm]; push_cast; omega

private lemma atk_northPole_v_mem {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    (WithLp.toLp 2 ![(0 : ℝ), t] : Euc 2) ∈ ClosedD2 := by
  rw [mem_closedBall_zero_iff]
  have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), t] : Euc 2)‖ ^ 2 = t ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), t] : Euc 2)]

private lemma atk_sphere_core_at_northPole
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {C : SmoothChart4D M K} {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (hε0 : 0 < ε) (hηM : 0 < η_M) (hεM : ε ≤ η_M / 2)
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M) :
    S.sphere.core northPoleS2 =
      M_B.framing (⟨0, mem_closedBall_self zero_le_one⟩,
        ⟨WithLp.toLp 2 ![0, ε / η_M],
          atk_northPole_v_mem (div_pos hε0 hηM) ((div_le_iff₀ hηM).mpr (by linarith))⟩) := by
  have hax : symAxisB (northPoleS2.1 2) = 0 := by
    have : northPoleS2.1 2 = 1 := by simp [northPoleS2]
    rw [this, symAxisB, symB2_eq_one (by norm_num : (7 / 8 : ℝ) ≤ |1|)]; ring
  have hB : symRadSqB northPoleS2.1 ≤ 1 / 64 := by
    unfold symRadSqB; rw [hax]; simp [northPoleS2]
  have hsgn : symSignSmooth (northPoleS2.1 2) = 1 := by
    have : northPoleS2.1 2 = 1 := by simp [northPoleS2]
    rw [this, symSignSmooth_eq_symSign (by norm_num : (1 / 2 : ℝ) ≤ |1|), symSign_pos (by norm_num)]
  have hcl : swarmClamp2D (0 : Euc 2) = 0 := swarmClamp2D_eq_self (by simp)
  change S.sphere.framing (northPoleS2, ⟨0, mem_closedBall_self zero_le_one⟩) = _
  rw [S.capB_agree northPoleS2 ⟨0, mem_closedBall_self zero_le_one⟩ hB, ← M_B.extMap_eq]
  congr 1; unfold symCapArgB handleToEuc4
  simp only [hcl, hax, hsgn, PiLp.zero_apply, mul_zero, add_zero, one_mul, sub_zero]
  congr 1; apply Prod.ext
  · ext i; fin_cases i <;> simp [northPoleS2]
  · rfl

/-- Finiteness of transverse `SphereS2 × ClosedD2` hits directly from `sym_transverse_U_caps`. -/
lemma swarmV5Final_sym_disc_hits_finite
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} (S : CInfFramedSphere M K)
    {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    (htr : ∀ (q : SphereS2) (x : ClosedD2),
      IsManifoldTransverseAt 4 (swarmV5SphereCoreAt S q) (discCoreMap4D D) 0 x.1) :
    {p : SphereS2 × ClosedD2 | S.core p.1 = D.core p.2}.Finite := by
  classical
  have hD_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D) :=
    D.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hcoord_sq : ∀ u : Euc 2, u ∈ ClosedD2 → u 0 ^ 2 + u 1 ^ 2 ≤ 1 := fun u hu => by
    have h := EuclideanSpace.norm_sq_eq u
    rw [Fin.sum_univ_two] at h; simp only [Real.norm_eq_abs, sq_abs] at h
    have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
    nlinarith [norm_nonneg u]
  let αN : Euc 2 → M := fun u => S.extMap (sphereS2HemispherePlus u, 0)
  have hαN_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ αN :=
    S.contMDiff_extMap.comp (contDiff_sphereS2HemispherePlus.prodMk contDiff_const).contMDiff
  have hN_fin : {p : Euc 2 × Euc 2 | p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2 ∧
      αN p.1 = discCoreMap4D D p.2}.Finite :=
    finite_manifold_transverse_intersections (by norm_num)
      (isCompact_closedBall _ _) isOpen_univ (Set.subset_univ _) hαN_sm.contMDiffOn
      (isCompact_closedBall _ _) isOpen_univ (Set.subset_univ _) hD_sm.contMDiffOn
      fun u hu x hx hEq => by
        let q : SphereS2 := ⟨sphereS2HemispherePlus u, sphereS2HemispherePlus_mem_sphere u⟩
        have hq2 : (0 : ℝ) ≤ q.1 2 :=
          div_nonneg (by linarith [hcoord_sq u hu]) (stereoDenom_pos u).le
        have hu_eq : WithLp.toLp 2 ![q.1 0 / (1 + q.1 2), q.1 1 / (1 + q.1 2)] = u := by
          have hd : stereoDenom u ≠ 0 := (stereoDenom_pos u).ne'
          have h1z : 1 + q.1 2 = 2 / stereoDenom u := by
            change 1 + (1 - u 0 ^ 2 - u 1 ^ 2) / stereoDenom u = 2 / stereoDenom u
            unfold stereoDenom; field_simp [hd]; ring
          ext i; fin_cases i
          · change (2 * u 0 / stereoDenom u) / (1 + q.1 2) = u 0; rw [h1z]; field_simp [hd]
          · change (2 * u 1 / stereoDenom u) / (1 + q.1 2) = u 1; rw [h1z]; field_simp [hd]
        have hq_eq : swarmV5SphereCoreAt S q 0 = discCoreMap4D D x := by
          rw [atk_reflectCore_eval]
          change S.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = _
          rw [← S.extMap_eq]; exact hEq
        have hne_ref := (manifoldTransverseSign4D_ne_zero_iff_transverse orient hq_eq).mpr (htr q ⟨x, hx⟩)
        have hne_loc : manifoldTransverseSign4D orient αN (discCoreMap4D D) u x ≠ 0 := by
          have hs := swarmV5Final_reflect_vs_local_sign orient S q (discCoreMap4D D) x
          unfold sphereLocalCoreMap4D sphereLocalParam4D sphereLocalCoord4D at hs
          simp only [hq2, ↓reduceIte, hu_eq] at hs
          rw [hs] at hne_ref; exact right_ne_zero_of_mul hne_ref
        exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mp hne_loc hEq
  let αS : Euc 2 → M := fun u => S.extMap (sphereS2HemisphereMinusOriented u, 0)
  have hflip_cd : ContDiff ℝ ∞ (fun u : Euc 2 => (WithLp.toLp 2 ![u 0, -u 1] : Euc 2)) :=
    (LinearMap.toContinuousLinearMap
      { toFun := fun u => WithLp.toLp 2 ![u 0, -u 1]
        map_add' := fun a b => by ext i; fin_cases i <;> simp; ring
        map_smul' := fun c a => by ext i; fin_cases i <;> simp } : Euc 2 →L[ℝ] Euc 2).contDiff
  have hαS_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ αS :=
    S.contMDiff_extMap.comp ((contDiff_sphereS2HemisphereMinus.comp hflip_cd).prodMk contDiff_const).contMDiff
  have hS_fin : {p : Euc 2 × Euc 2 | p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2 ∧
      αS p.1 = discCoreMap4D D p.2}.Finite :=
    finite_manifold_transverse_intersections (by norm_num)
      (isCompact_closedBall _ _) isOpen_univ (Set.subset_univ _) hαS_sm.contMDiffOn
      (isCompact_closedBall _ _) isOpen_univ (Set.subset_univ _) hD_sm.contMDiffOn
      fun u hu x hx hEq => by
        let q : SphereS2 := ⟨sphereS2HemisphereMinusOriented u, sphereS2HemisphereMinus_mem_sphere _⟩
        have hq2 : q.1 2 ≤ 0 := by
          change (u 0 ^ 2 + (-u 1) ^ 2 - 1) / stereoDenom _ ≤ 0
          exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [hcoord_sq u hu]) (stereoDenom_pos _).le
        have hnp : q.1 ≠ northPoleS2.1 := fun h => by
          have : q.1 2 = 1 := by rw [h]; simp [northPoleS2]
          linarith
        have hu_eq : WithLp.toLp 2 ![q.1 0 / (1 - q.1 2), -(q.1 1 / (1 - q.1 2))] = u := by
          have hd : stereoDenom (WithLp.toLp 2 ![u 0, -u 1]) ≠ 0 := (stereoDenom_pos _).ne'
          have hden_eq : stereoDenom (WithLp.toLp 2 ![u 0, -u 1]) = 1 + u 0 ^ 2 + u 1 ^ 2 := by
            simp [stereoDenom]
          have h1z : 1 - q.1 2 = 2 / (1 + u 0 ^ 2 + u 1 ^ 2) := by
            change 1 - (u 0 ^ 2 + (-u 1) ^ 2 - 1) / stereoDenom _ = _
            rw [hden_eq]; have hpos : (0 : ℝ) < 1 + u 0 ^ 2 + u 1 ^ 2 := by positivity
            field_simp [hpos.ne']; ring
          have hpos : (0 : ℝ) < 1 + u 0 ^ 2 + u 1 ^ 2 := by positivity
          ext i; fin_cases i
          · change (2 * u 0 / stereoDenom _) / (1 - q.1 2) = u 0
            rw [hden_eq, h1z]; field_simp [hpos.ne']
          · change -((2 * (-u 1) / stereoDenom _) / (1 - q.1 2)) = u 1
            rw [hden_eq, h1z]; field_simp [hpos.ne']
        have hq_eq : swarmV5SphereCoreAt S q 0 = discCoreMap4D D x := by
          rw [atk_reflectCore_eval]
          change S.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = _
          rw [← S.extMap_eq]; exact hEq
        have hne_ref := (manifoldTransverseSign4D_ne_zero_iff_transverse orient hq_eq).mpr (htr q ⟨x, hx⟩)
        have hne_loc : manifoldTransverseSign4D orient αS (discCoreMap4D D) u x ≠ 0 := by
          have hs := swarmV5Final_sign_reflect_vs_hemiMinusOr orient S hnp (discCoreMap4D D) x
          rw [hu_eq] at hs; rw [hs] at hne_ref; exact neg_ne_zero.mp hne_ref
        exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mp hne_loc hEq
  let mkX : Euc 2 → ClosedD2 := fun v =>
    if h : v ∈ ClosedD2 then ⟨v, h⟩ else ⟨0, mem_closedBall_self zero_le_one⟩
  refine ((hN_fin.image fun p : Euc 2 × Euc 2 =>
      (⟨sphereS2HemispherePlus p.1, sphereS2HemispherePlus_mem_sphere p.1⟩, mkX p.2)).union
    (hS_fin.image fun p : Euc 2 × Euc 2 =>
      (⟨sphereS2HemisphereMinusOriented p.1, sphereS2HemisphereMinus_mem_sphere _⟩, mkX p.2))).subset ?_
  rintro ⟨q, x⟩ hqx
  have hsq := atk_sphere_coord_sq q.2
  by_cases hq2 : (0 : ℝ) ≤ q.1 2
  · left
    let u : Euc 2 := WithLp.toLp 2 ![q.1 0 / (1 + q.1 2), q.1 1 / (1 + q.1 2)]
    have hu_mem : u ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff]
      have hu_sq : ‖u‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [u, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hp : 0 < 1 + q.1 2 := by linarith
        field_simp [hp.ne']; nlinarith
      nlinarith [norm_nonneg u]
    have hinv := atk_hemiPlus_stereo_inv q.2 (by linarith)
    refine ⟨(u, x.1), ⟨hu_mem, x.2, ?_⟩, Prod.ext (Subtype.ext hinv) (by simp only [mkX, dif_pos x.2])⟩
    change S.extMap (sphereS2HemispherePlus u, 0) = discCoreMap4D D x.1
    rw [hinv, S.extMap_eq q ⟨0, mem_closedBall_self zero_le_one⟩, discCoreMap4D_eq_core]; exact hqx
  · right; push Not at hq2
    let u : Euc 2 := WithLp.toLp 2 ![q.1 0 / (1 - q.1 2), -(q.1 1 / (1 - q.1 2))]
    have hu_mem : u ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff]
      have hu_sq : ‖u‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [u, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hp : 0 < 1 - q.1 2 := by linarith
        field_simp [hp.ne']; nlinarith
      nlinarith [norm_nonneg u]
    have hinv := atk_hemiMinusOr_stereo_inv q.2 (by linarith)
    refine ⟨(u, x.1), ⟨hu_mem, x.2, ?_⟩, Prod.ext (Subtype.ext hinv) (by simp only [mkX, dif_pos x.2])⟩
    change S.extMap (sphereS2HemisphereMinusOriented u, 0) = discCoreMap4D D x.1
    rw [hinv, S.extMap_eq q ⟨0, mem_closedBall_self zero_le_one⟩, discCoreMap4D_eq_core]; exact hqx

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Global Sign-Sum Identity for `SwarmV5FinalM2.sym_pair_fill_U`**:
For ANY `m2 : SwarmV5FinalM2 fb pre` and `(k, l, b)`, the true continuously-oriented intersection
sign sum of `(m2.sym k).sphere` with `U l b` equals **TWICE** its contribution at `northPoleS2`. -/
theorem swarmV5Final_m2_sym_U_local_sign_sum_eq_two_northPole
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) (k l : fb.B.S3.S.κ) (b : Bool)
    (hfin : {p : SphereS2 × ClosedD2 | (m2.sym k).sphere.core p.1 = swarmV5FinalUCore fb l b p.2}.Finite) :
    ∑ p ∈ hfin.toFinset, manifoldTransverseSign4D P.orient
        (sphereLocalCoreMap4D (m2.sym k).sphere p.1)
        (if b then discCoreMap4D (fb.U.meridianB_tubed l) else discCoreMap4D (fb.U.meridianA_tubed l))
        (sphereLocalCoord4D p.1) p.2.1 =
      2 * ∑ p ∈ hfin.toFinset.filter (fun p => p.1.1 = northPoleS2.1),
        manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (m2.sym k).sphere p.1)
          (if b then discCoreMap4D (fb.U.meridianB_tubed l) else discCoreMap4D (fb.U.meridianA_tubed l))
          (sphereLocalCoord4D p.1) p.2.1 := by
  classical
  let gMap : Euc 2 → M := if b then discCoreMap4D (fb.U.meridianB_tubed l)
    else discCoreMap4D (fb.U.meridianA_tubed l)
  let refSgn : SphereS2 × ClosedD2 → ℤ := fun p =>
    manifoldTransverseSign4D P.orient (swarmV5SphereCoreAt (m2.sym k).sphere p.1) gMap 0 p.2.1
  let locSgn : SphereS2 × ClosedD2 → ℤ := fun p =>
    manifoldTransverseSign4D P.orient
      (sphereLocalCoreMap4D (m2.sym k).sphere p.1) gMap (sphereLocalCoord4D p.1) p.2.1
  have hpm : ∀ p ∈ hfin.toFinset, refSgn p = 1 ∨ refSgn p = -1 := fun p hp => by
    have hEq_map : swarmV5SphereCoreAt (m2.sym k).sphere p.1 0 = gMap p.2.1 :=
      (atk_reflectCore_eval (m2.sym k).sphere p.1).trans ((hfin.mem_toFinset.mp hp).trans
        (by cases b <;> exact (discCoreMap4D_eq_core _ p.2).symm))
    have hne := (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq_map).mpr
      (m2.sym_transverse_U_caps k l b p.1 p.2)
    rcases atk_manifoldSign_pm_one_or_zero P.orient
      (swarmV5SphereCoreAt (m2.sym k).sphere p.1) gMap 0 p.2.1 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (hne h)
  obtain ⟨inv, hinv, _, hflip, _⟩ := m2.sym_pair_fill_U k l b
  let eSub : {x // x ∈ hfin.toFinset} ≃
      {p : SphereS2 × ClosedD2 | (m2.sym k).sphere.core p.1 = swarmV5FinalUCore fb l b p.2} :=
    { toFun := fun x => ⟨x.1, hfin.mem_toFinset.mp x.2⟩
      invFun := fun x => ⟨x.1, hfin.mem_toFinset.mpr x.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have href_zero : ∑ p ∈ hfin.toFinset, refSgn p = 0 :=
    atk_sum_zero_of_sign_flip_inv hfin.toFinset refSgn hpm
      (fun x => eSub.symm (inv (eSub x)))
      (fun x => by
        show eSub.symm (inv (eSub (eSub.symm (inv (eSub x))))) = x
        rw [eSub.apply_symm_apply, hinv, eSub.symm_apply_apply])
      (fun x => hflip (eSub x))
  have hsplit : ∀ p : SphereS2 × ClosedD2,
      refSgn p = -locSgn p + if p.1.1 = northPoleS2.1 then 2 * locSgn p else 0 := fun p => by
    have h := swarmV5Final_reflect_vs_local_sign P.orient (m2.sym k).sphere p.1 gMap p.2.1
    change refSgn p = _ at h; rw [h]; split_ifs <;> ring
  have hsum_eq : ∑ p ∈ hfin.toFinset, refSgn p =
      -(∑ p ∈ hfin.toFinset, locSgn p) +
        2 * ∑ p ∈ hfin.toFinset.filter (fun p => p.1.1 = northPoleS2.1), locSgn p := by
    rw [Finset.sum_congr rfl (fun p _ => hsplit p), Finset.sum_add_distrib,
      Finset.sum_neg_distrib, ← Finset.sum_filter, Finset.mul_sum]
  change ∑ p ∈ hfin.toFinset, locSgn p =
    2 * ∑ p ∈ hfin.toFinset.filter (fun p => p.1.1 = northPoleS2.1), locSgn p
  linarith

/-- Whenever `m2.sym k` meets `U l b` an ODD number of times at `northPoleS2`, the true
continuously-oriented algebraic intersection number is `≡ 2 (mod 4)`, hence `≠ 0`! -/
theorem swarmV5Final_m2_sym_U_local_sign_sum_mod4_of_odd_northPole
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) (k l : fb.B.S3.S.κ) (b : Bool)
    (hfin : {p : SphereS2 × ClosedD2 | (m2.sym k).sphere.core p.1 = swarmV5FinalUCore fb l b p.2}.Finite)
    (hodd : Odd (hfin.toFinset.filter (fun p => p.1.1 = northPoleS2.1)).card) :
    (∑ p ∈ hfin.toFinset, manifoldTransverseSign4D P.orient
      (sphereLocalCoreMap4D (m2.sym k).sphere p.1)
      (if b then discCoreMap4D (fb.U.meridianB_tubed l) else discCoreMap4D (fb.U.meridianA_tubed l))
      (sphereLocalCoord4D p.1) p.2.1) % 4 = 2 := by
  classical
  let gMap : Euc 2 → M := if b then discCoreMap4D (fb.U.meridianB_tubed l)
    else discCoreMap4D (fb.U.meridianA_tubed l)
  let locSgn : SphereS2 × ClosedD2 → ℤ := fun p =>
    manifoldTransverseSign4D P.orient
      (sphereLocalCoreMap4D (m2.sym k).sphere p.1) gMap (sphereLocalCoord4D p.1) p.2.1
  have hsum : ∑ p ∈ hfin.toFinset, locSgn p =
      2 * ∑ p ∈ hfin.toFinset.filter (fun p => p.1.1 = northPoleS2.1), locSgn p :=
    swarmV5Final_m2_sym_U_local_sign_sum_eq_two_northPole m2 k l b hfin
  have hpm : ∀ p ∈ hfin.toFinset.filter (fun p => p.1.1 = northPoleS2.1),
      locSgn p = 1 ∨ locSgn p = -1 := fun p hp => by
    have hEq_map : swarmV5SphereCoreAt (m2.sym k).sphere p.1 0 = gMap p.2.1 :=
      (atk_reflectCore_eval (m2.sym k).sphere p.1).trans
        ((hfin.mem_toFinset.mp (Finset.mem_filter.mp hp).1).trans
          (by cases b <;> exact (discCoreMap4D_eq_core _ p.2).symm))
    have hne := (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq_map).mpr
      (m2.sym_transverse_U_caps k l b p.1 p.2)
    rw [swarmV5Final_reflect_vs_local_sign P.orient (m2.sym k).sphere p.1 gMap p.2.1] at hne
    have hneL : locSgn p ≠ 0 := right_ne_zero_of_mul hne
    rcases atk_manifoldSign_pm_one_or_zero P.orient
      (sphereLocalCoreMap4D (m2.sym k).sphere p.1) gMap (sphereLocalCoord4D p.1) p.2.1 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (hneL h)
  have hm2 := atk_odd_sum_pm_one _ locSgn hpm hodd
  change (∑ p ∈ hfin.toFinset, locSgn p) % 4 = 2
  omega

/-- **HARD `IsEmpty` OBSTRUCTION #1 (`swarmV5Final_m2_isEmpty_of_northPole_odd_and_balanced`)**:
For ANY `(fb, pre)` and `(k, l, b)`, if `(pre.MB_par k).framing (0, (0, t))` meets `U l b` an odd
number of times for every `t ∈ (0, 1/2]` while `S.sphere` has balanced true local sign sum `0`
with `U l b` (as induced by `pre.U_M_par_pair_fill`), then **`IsEmpty (SwarmV5FinalM2 fb pre)`**! -/
theorem swarmV5Final_m2_isEmpty_of_northPole_odd_and_balanced
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (k l : fb.B.S3.S.κ) (b : Bool)
    (hbal : ∀ (ε : ℝ), 0 < ε → ε ≤ 1 / 64 → ε ≤ pre.ηM_sym k / 2 →
      ∀ (S : SwarmW13SymContractionSphere (pre.C_par k) (pre.MA_par k) (pre.MB_par k) ε (pre.ηM_sym k))
        (hfin : {p : SphereS2 × ClosedD2 | S.sphere.core p.1 = swarmV5FinalUCore fb l b p.2}.Finite),
      (∀ (q : SphereS2) (x : ClosedD2), IsManifoldTransverseAt 4 (swarmV5SphereCoreAt S.sphere q)
        (if b then discCoreMap4D (fb.U.meridianB_tubed l) else discCoreMap4D (fb.U.meridianA_tubed l)) 0 x.1) →
      ∑ p ∈ hfin.toFinset, manifoldTransverseSign4D P.orient
        (sphereLocalCoreMap4D S.sphere p.1)
        (if b then discCoreMap4D (fb.U.meridianB_tubed l) else discCoreMap4D (fb.U.meridianA_tubed l))
        (sphereLocalCoord4D p.1) p.2.1 = 0)
    (hodd : ∀ (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2)
      (hft : {x : ClosedD2 | (pre.MB_par k).framing (⟨0, mem_closedBall_self zero_le_one⟩,
        ⟨WithLp.toLp 2 ![0, t], atk_northPole_v_mem ht0 ht1⟩) = swarmV5FinalUCore fb l b x}.Finite),
      Odd hft.toFinset.card) :
    IsEmpty (SwarmV5FinalM2 fb pre) := by
  classical
  refine ⟨fun m2 => ?_⟩
  have hfin : {p : SphereS2 × ClosedD2 |
      (m2.sym k).sphere.core p.1 = swarmV5FinalUCore fb l b p.2}.Finite := by
    cases b
    · exact swarmV5Final_sym_disc_hits_finite P.orient (m2.sym k).sphere
        (fb.U.meridianA_tubed l) (m2.sym_transverse_U_caps k l false)
    · exact swarmV5Final_sym_disc_hits_finite P.orient (m2.sym k).sphere
        (fb.U.meridianB_tubed l) (m2.sym_transverse_U_caps k l true)
  set t : ℝ := m2.ε_sym k / pre.ηM_sym k
  have ht0 : 0 < t := div_pos (m2.hε_pos k) (pre.hηM_pos k)
  have ht1 : t ≤ 1 / 2 := (div_le_iff₀ (pre.hηM_pos k)).mpr (by linarith [m2.hε_le_ηM k])
  have hnp_eq := atk_sphere_core_at_northPole (m2.hε_pos k) (pre.hηM_pos k) (m2.hε_le_ηM k) (m2.sym k)
  let Sx : Set ClosedD2 := {x : ClosedD2 | (pre.MB_par k).framing
    (⟨0, mem_closedBall_self zero_le_one⟩, ⟨WithLp.toLp 2 ![0, t], atk_northPole_v_mem ht0 ht1⟩) =
    swarmV5FinalUCore fb l b x}
  have hSx_fin : Sx.Finite :=
    (hfin.image Prod.snd).subset fun x hx => ⟨(northPoleS2, x), hnp_eq.trans hx, rfl⟩
  have hcard_eq : (hfin.toFinset.filter (fun p => p.1.1 = northPoleS2.1)).card = hSx_fin.toFinset.card := by
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpm, hpnp⟩ := Finset.mem_filter.mp hp
      have hp1 : p.1 = northPoleS2 := Subtype.ext hpnp
      have hcore : (m2.sym k).sphere.core northPoleS2 = swarmV5FinalUCore fb l b p.2 := by
        rw [← hp1]; exact hfin.mem_toFinset.mp hpm
      exact hSx_fin.mem_toFinset.mpr (hnp_eq.symm.trans hcore)
    · intro p₁ hp₁ p₂ hp₂ heq
      exact Prod.ext (Subtype.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)) heq
    · intro x hx
      exact ⟨(northPoleS2, x), Finset.mem_filter.mpr
        ⟨hfin.mem_toFinset.mpr (hnp_eq.trans (hSx_fin.mem_toFinset.mp hx)), rfl⟩, rfl⟩
  have hodd_np : Odd (hfin.toFinset.filter (fun p => p.1.1 = northPoleS2.1)).card :=
    hcard_eq ▸ hodd t ht0 ht1 hSx_fin
  have hmod4 := swarmV5Final_m2_sym_U_local_sign_sum_mod4_of_odd_northPole m2 k l b hfin hodd_np
  have hzero := hbal (m2.ε_sym k) (m2.hε_pos k) (m2.hε_le k) (m2.hε_le_ηM k) (m2.sym k) hfin
    (m2.sym_transverse_U_caps k l b)
  rw [hzero] at hmod4; norm_num at hmod4

/-- **Sharp `∃!` Normal-Fiber Corollary (`swarmV5Final_m2_isEmpty_of_unique_northPole_fiber_hit`)**:
Whenever `U l b` contains the canonical transverse normal fiber `t ↦ (pre.MB_par k).framing (0, (0, t))`
(`0 < t ≤ 1/2`) at unique preimages and `S.sphere` has balanced local intersection number `0`,
NO choice of `ε_sym k > 0` can escape `northPoleS2`, and **`IsEmpty (SwarmV5FinalM2 fb pre)`**! -/
theorem swarmV5Final_m2_isEmpty_of_unique_northPole_fiber_hit
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (k l : fb.B.S3.S.κ) (b : Bool)
    (hbal : ∀ (ε : ℝ), 0 < ε → ε ≤ 1 / 64 → ε ≤ pre.ηM_sym k / 2 →
      ∀ (S : SwarmW13SymContractionSphere (pre.C_par k) (pre.MA_par k) (pre.MB_par k) ε (pre.ηM_sym k))
        (hfin : {p : SphereS2 × ClosedD2 | S.sphere.core p.1 = swarmV5FinalUCore fb l b p.2}.Finite),
      (∀ (q : SphereS2) (x : ClosedD2), IsManifoldTransverseAt 4 (swarmV5SphereCoreAt S.sphere q)
        (if b then discCoreMap4D (fb.U.meridianB_tubed l) else discCoreMap4D (fb.U.meridianA_tubed l)) 0 x.1) →
      ∑ p ∈ hfin.toFinset, manifoldTransverseSign4D P.orient
        (sphereLocalCoreMap4D S.sphere p.1)
        (if b then discCoreMap4D (fb.U.meridianB_tubed l) else discCoreMap4D (fb.U.meridianA_tubed l))
        (sphereLocalCoord4D p.1) p.2.1 = 0)
    (huniq : ∀ (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 2),
      ∃! x : ClosedD2, (pre.MB_par k).framing (⟨0, mem_closedBall_self zero_le_one⟩,
        ⟨WithLp.toLp 2 ![0, t], atk_northPole_v_mem ht0 ht1⟩) = swarmV5FinalUCore fb l b x) :
    IsEmpty (SwarmV5FinalM2 fb pre) := by
  refine swarmV5Final_m2_isEmpty_of_northPole_odd_and_balanced k l b hbal fun t ht0 ht1 hft => ?_
  obtain ⟨x₀, hx₀, hux⟩ := huniq t ht0 ht1
  have hsing : hft.toFinset = {x₀} := by
    ext x; simp only [Set.Finite.mem_toFinset, Finset.mem_singleton]
    exact ⟨fun hx => hux x hx, fun h => h ▸ hx₀⟩
  rw [hsing, Finset.card_singleton]; exact odd_one

/-- **Two-Sphere Sign-Sum Identity for `SwarmV5FinalM2.sym_pair_fill_sym`**. -/
theorem swarmV5Final_m2_sym_sym_local_sign_sum_eq_two_xor_northPole
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) (k l : fb.B.S3.S.κ)
    (hfin : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧
      (m2.sym k).sphere.core p.1 = (m2.sym l).sphere.core p.2}.Finite) :
    ∑ p ∈ hfin.toFinset, manifoldTransverseSign4D P.orient
        (sphereLocalCoreMap4D (m2.sym k).sphere p.1)
        (sphereLocalCoreMap4D (m2.sym l).sphere p.2)
        (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) =
      2 * ∑ p ∈ hfin.toFinset.filter (fun p => ¬ (p.1.1 = northPoleS2.1 ↔ p.2.1 = northPoleS2.1)),
        manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (m2.sym k).sphere p.1)
          (sphereLocalCoreMap4D (m2.sym l).sphere p.2)
          (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) := by
  classical
  let refSgn : SphereS2 × SphereS2 → ℤ := fun p =>
    manifoldTransverseSign4D P.orient
      (swarmV5SphereCoreAt (m2.sym k).sphere p.1)
      (swarmV5SphereCoreAt (m2.sym l).sphere p.2) 0 0
  let locSgn : SphereS2 × SphereS2 → ℤ := fun p =>
    manifoldTransverseSign4D P.orient
      (sphereLocalCoreMap4D (m2.sym k).sphere p.1)
      (sphereLocalCoreMap4D (m2.sym l).sphere p.2)
      (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2)
  have hpm : ∀ p ∈ hfin.toFinset, refSgn p = 1 ∨ refSgn p = -1 := fun p hp => by
    obtain ⟨hne_kl, hEq_core⟩ := hfin.mem_toFinset.mp hp
    have hEq_map := (atk_reflectCore_eval (m2.sym k).sphere p.1).trans
      (hEq_core.trans (atk_reflectCore_eval (m2.sym l).sphere p.2).symm)
    have hne := (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq_map).mpr
      (m2.sym_transverse_sym k l p.1 p.2 hne_kl)
    rcases atk_manifoldSign_pm_one_or_zero P.orient
      (swarmV5SphereCoreAt (m2.sym k).sphere p.1)
      (swarmV5SphereCoreAt (m2.sym l).sphere p.2) 0 0 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (hne h)
  obtain ⟨inv, hinv, _, hflip, _⟩ := m2.sym_pair_fill_sym k l
  let eSub : {x // x ∈ hfin.toFinset} ≃
      {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧
        (m2.sym k).sphere.core p.1 = (m2.sym l).sphere.core p.2} :=
    { toFun := fun x => ⟨x.1, hfin.mem_toFinset.mp x.2⟩
      invFun := fun x => ⟨x.1, hfin.mem_toFinset.mpr x.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have href_zero : ∑ p ∈ hfin.toFinset, refSgn p = 0 :=
    atk_sum_zero_of_sign_flip_inv hfin.toFinset refSgn hpm
      (fun x => eSub.symm (inv (eSub x)))
      (fun x => by
        show eSub.symm (inv (eSub (eSub.symm (inv (eSub x))))) = x
        rw [eSub.apply_symm_apply, hinv, eSub.symm_apply_apply])
      (fun x => hflip (eSub x))
  have hsplit : ∀ p ∈ hfin.toFinset,
      refSgn p = locSgn p -
        if ¬ (p.1.1 = northPoleS2.1 ↔ p.2.1 = northPoleS2.1) then 2 * locSgn p else 0 := fun p hp => by
    have h := swarmV5Final_reflect_vs_local_sign_pair P.orient (m2.sym k).sphere (m2.sym l).sphere
      (hfin.mem_toFinset.mp hp).2
    change refSgn p = _ at h; rw [h]; split_ifs <;> ring
  have hsum_eq : ∑ p ∈ hfin.toFinset, refSgn p =
      (∑ p ∈ hfin.toFinset, locSgn p) -
        2 * ∑ p ∈ hfin.toFinset.filter (fun p => ¬ (p.1.1 = northPoleS2.1 ↔ p.2.1 = northPoleS2.1)),
          locSgn p := by
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.mul_sum]
  change ∑ p ∈ hfin.toFinset, locSgn p =
    2 * ∑ p ∈ hfin.toFinset.filter (fun p => ¬ (p.1.1 = northPoleS2.1 ↔ p.2.1 = northPoleS2.1)), locSgn p
  linarith

/-- **Diagonal (`k = l`) `sym_pair_fill_sym` 4× Identity (`≡ 4 mod 8` for odd `northPoleS2` self-hits!)**. -/
theorem swarmV5Final_m2_self_sym_local_sign_sum_eq_four_northPole
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) (k : fb.B.S3.S.κ)
    (hfin : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (k, p.2) ∧
      (m2.sym k).sphere.core p.1 = (m2.sym k).sphere.core p.2}.Finite) :
    ∑ p ∈ hfin.toFinset, manifoldTransverseSign4D P.orient
        (sphereLocalCoreMap4D (m2.sym k).sphere p.1)
        (sphereLocalCoreMap4D (m2.sym k).sphere p.2)
        (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) =
      4 * ∑ p ∈ hfin.toFinset.filter (fun p => p.1.1 = northPoleS2.1),
        manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (m2.sym k).sphere p.1)
          (sphereLocalCoreMap4D (m2.sym k).sphere p.2)
          (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) := by
  classical
  let locSgn : SphereS2 × SphereS2 → ℤ := fun p =>
    manifoldTransverseSign4D P.orient
      (sphereLocalCoreMap4D (m2.sym k).sphere p.1)
      (sphereLocalCoreMap4D (m2.sym k).sphere p.2)
      (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2)
  have h2 : ∑ p ∈ hfin.toFinset, locSgn p =
      2 * ∑ p ∈ hfin.toFinset.filter (fun p => ¬ (p.1.1 = northPoleS2.1 ↔ p.2.1 = northPoleS2.1)),
        locSgn p :=
    swarmV5Final_m2_sym_sym_local_sign_sum_eq_two_xor_northPole m2 k k hfin
  let Aset := hfin.toFinset.filter (fun p => p.1.1 = northPoleS2.1)
  let Bset := hfin.toFinset.filter (fun p => p.2.1 = northPoleS2.1)
  have hdisj : Disjoint Aset Bset := Finset.disjoint_left.mpr fun p hA hB =>
    (hfin.mem_toFinset.mp (Finset.mem_filter.mp hA).1).1
      (congrArg (k, ·) (Subtype.ext ((Finset.mem_filter.mp hA).2.trans (Finset.mem_filter.mp hB).2.symm)))
  have hunion : hfin.toFinset.filter (fun p => ¬ (p.1.1 = northPoleS2.1 ↔ p.2.1 = northPoleS2.1)) =
      Aset ∪ Bset := by
    ext p; simp only [Aset, Bset, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hp, hxor⟩
      by_cases h1 : p.1.1 = northPoleS2.1
      · exact Or.inl ⟨hp, h1⟩
      · refine Or.inr ⟨hp, ?_⟩
        by_contra h2; exact hxor ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    · rintro (⟨hp, h1⟩ | ⟨hp, h2⟩)
      · exact ⟨hp, fun hiff => (hfin.mem_toFinset.mp hp).1
          (congrArg (k, ·) (Subtype.ext (h1.trans (hiff.mp h1).symm)))⟩
      · exact ⟨hp, fun hiff => (hfin.mem_toFinset.mp hp).1
          (congrArg (k, ·) (Subtype.ext ((hiff.mpr h2).trans h2.symm)))⟩
  have hswap_sum : ∑ p ∈ Bset, locSgn p = ∑ p ∈ Aset, locSgn p := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpm, hp2⟩ := Finset.mem_filter.mp hp
      obtain ⟨hne, heq⟩ := hfin.mem_toFinset.mp hpm
      exact Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr ⟨hne.symm, heq.symm⟩, hp2⟩
    · intro _ _ _ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      obtain ⟨hpm, hp1⟩ := Finset.mem_filter.mp hp
      obtain ⟨hne, heq⟩ := hfin.mem_toFinset.mp hpm
      exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr ⟨hne.symm, heq.symm⟩, hp1⟩, rfl⟩
    · intro p hp
      have heq := (hfin.mem_toFinset.mp (Finset.mem_filter.mp hp).1).2
      exact (manifoldTransverseSign4D_swap P.orient
        ((atk_localCore_eval _ p.1).trans (heq.trans (atk_localCore_eval _ p.2).symm))).symm
  rw [hunion, Finset.sum_union hdisj, hswap_sum] at h2
  change ∑ p ∈ hfin.toFinset, locSgn p = 4 * ∑ p ∈ Aset, locSgn p; linarith

/-- **HARD `IsEmpty` OBSTRUCTION #2 (`sym_pair_fill_sym` diagonal `k = l`)**:
If every allowable `S` for index `k` has finite balanced self-intersection set (`∑ locSgn = 0`)
and an odd number of self-hits involving `northPoleS2`, then **`IsEmpty (SwarmV5FinalM2 fb pre)`**! -/
theorem swarmV5Final_m2_isEmpty_of_self_sym_northPole_odd_balanced
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (k : fb.B.S3.S.κ)
    (hspec : ∀ (ε : ℝ), 0 < ε → ε ≤ 1 / 64 → ε ≤ pre.ηM_sym k / 2 →
      ∀ (S : SwarmW13SymContractionSphere (pre.C_par k) (pre.MA_par k) (pre.MB_par k) ε (pre.ηM_sym k)),
      (∀ u v : SphereS2, u ≠ v → IsManifoldTransverseAt 4
        (swarmV5SphereCoreAt S.sphere u) (swarmV5SphereCoreAt S.sphere v) 0 0) →
      ∃ (hfin : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (k, p.2) ∧ S.sphere.core p.1 = S.sphere.core p.2}.Finite),
        Odd (hfin.toFinset.filter (fun p => p.1.1 = northPoleS2.1)).card ∧
        ∑ p ∈ hfin.toFinset, manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D S.sphere p.1) (sphereLocalCoreMap4D S.sphere p.2)
          (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) = 0) :
    IsEmpty (SwarmV5FinalM2 fb pre) := by
  classical
  refine ⟨fun m2 => ?_⟩
  obtain ⟨hfin, hodd, hzero⟩ := hspec (m2.ε_sym k) (m2.hε_pos k) (m2.hε_le k) (m2.hε_le_ηM k) (m2.sym k)
    (fun u v huv => m2.sym_transverse_sym k k u v (fun h => huv (Prod.mk.inj h).2))
  let locSgn : SphereS2 × SphereS2 → ℤ := fun p =>
    manifoldTransverseSign4D P.orient
      (sphereLocalCoreMap4D (m2.sym k).sphere p.1) (sphereLocalCoreMap4D (m2.sym k).sphere p.2)
      (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2)
  have h4 := swarmV5Final_m2_self_sym_local_sign_sum_eq_four_northPole m2 k hfin
  have hpm : ∀ p ∈ hfin.toFinset.filter (fun p => p.1.1 = northPoleS2.1),
      locSgn p = 1 ∨ locSgn p = -1 := fun p hp => by
    obtain ⟨hne_kl, heq⟩ := hfin.mem_toFinset.mp (Finset.mem_filter.mp hp).1
    have hEq_map := (atk_reflectCore_eval (m2.sym k).sphere p.1).trans
      (heq.trans (atk_reflectCore_eval (m2.sym k).sphere p.2).symm)
    have hne := (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq_map).mpr
      (m2.sym_transverse_sym k k p.1 p.2 hne_kl)
    rw [swarmV5Final_reflect_vs_local_sign_pair P.orient (m2.sym k).sphere (m2.sym k).sphere heq] at hne
    have hneL : locSgn p ≠ 0 := right_ne_zero_of_mul hne
    rcases atk_manifoldSign_pm_one_or_zero P.orient
      (sphereLocalCoreMap4D (m2.sym k).sphere p.1) (sphereLocalCoreMap4D (m2.sym k).sphere p.2)
      (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (hneL h)
  have hm2 := atk_odd_sum_pm_one _ locSgn hpm hodd
  change ∑ p ∈ hfin.toFinset, locSgn p = 0 at hzero
  change ∑ p ∈ hfin.toFinset, locSgn p =
    4 * ∑ p ∈ hfin.toFinset.filter (fun p => p.1.1 = northPoleS2.1), locSgn p at h4
  omega

/-- **DOWNSTREAM M3 OBSTRUCTION (`swarmV5Final_m3_piped_punctured_sphere_no_involution`)**:
Even if an adversarial `m2 : SwarmV5FinalM2 fb pre` exists with an odd number of hits between
`(m2.sym k).sphere` and `U l b` at `northPoleS2`, ANY continuously-oriented punctured-sphere
parametrization around `symHitPole` (used by M3's framed piping engine!) inherits total transverse
sign sum `≡ 2 (mod 4) ≠ 0`, admitting **NO sign-reversing involution** on its hit set with `U l b`! -/
theorem swarmV5Final_m3_piped_punctured_sphere_no_involution
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) (k l : fb.B.S3.S.κ) (b : Bool)
    (x₀ : Euc 2) {c : ℝ} (hc : 0 < c)
    (hfin : {p : SphereS2 × ClosedD2 |
      (m2.sym k).sphere.core p.1 = swarmV5FinalUCore fb l b p.2}.Finite)
    (hodd : Odd (hfin.toFinset.filter (fun p => p.1.1 = northPoleS2.1)).card) :
    let α : Euc 2 → M := fun u =>
      (m2.sym k).sphere.extMap (sphereReflectTo symHitPole (sphereS2HemisphereMinus (c • (u - x₀))), 0)
    let gMap : Euc 2 → M := if b then discCoreMap4D (fb.U.meridianB_tubed l)
      else discCoreMap4D (fb.U.meridianA_tubed l)
    ¬ ∃ inv : {p : Euc 2 × ClosedD2 | α p.1 = swarmV5FinalUCore fb l b p.2} →
        {p : Euc 2 × ClosedD2 | α p.1 = swarmV5FinalUCore fb l b p.2},
      Function.Involutive inv ∧
      (∀ p, decide (0 < manifoldTransverseSign4D P.orient α gMap (inv p).1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient α gMap p.1.1 p.1.2.1))) := by
  classical
  intro α gMap ⟨inv, hinv, hflip⟩
  obtain ⟨ε_tub, hε_pm, hε_eq⟩ := sphere_punctured_param_constant_sign symHitPole x₀ hc
  let ψS : Euc 2 → SphereS2 := fun u =>
    ⟨sphereReflectTo symHitPole (sphereS2HemisphereMinus (c • (u - x₀))),
      sphereReflectTo_mem_sphere symHitPole (sphereS2HemisphereMinus_mem_sphere _)⟩
  let ψInv : SphereS2 → Euc 2 := fun q =>
    let r := sphereReflectTo symHitPole q.1
    x₀ + c⁻¹ • (WithLp.toLp 2 ![r 0 / (1 - r 2), r 1 / (1 - r 2)])
  have hψ_left : ∀ u : Euc 2, ψInv (ψS u) = u := fun u => by
    dsimp only [ψInv, ψS]; rw [sphereReflectTo_involutive]
    set v := c • (u - x₀)
    have hd : stereoDenom v ≠ 0 := (stereoDenom_pos v).ne'
    have h1z : 1 - (sphereS2HemisphereMinus v) 2 = 2 / stereoDenom v := by
      change 1 - (v 0 ^ 2 + v 1 ^ 2 - 1) / stereoDenom v = 2 / stereoDenom v
      unfold stereoDenom; field_simp [hd]; ring
    have hv : (WithLp.toLp 2 ![(sphereS2HemisphereMinus v) 0 / (1 - (sphereS2HemisphereMinus v) 2),
        (sphereS2HemisphereMinus v) 1 / (1 - (sphereS2HemisphereMinus v) 2)] : Euc 2) = v := by
      ext i; fin_cases i
      · change (2 * v 0 / stereoDenom v) / (1 - (sphereS2HemisphereMinus v) 2) = v 0; rw [h1z]; field_simp [hd]
      · change (2 * v 1 / stereoDenom v) / (1 - (sphereS2HemisphereMinus v) 2) = v 1; rw [h1z]; field_simp [hd]
    rw [hv, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, add_sub_cancel]
  have hψ_right : ∀ q : SphereS2, q ≠ symHitPole → ψS (ψInv q) = q := fun q hq => by
    apply Subtype.ext; dsimp only [ψS, ψInv]
    rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    set r := sphereReflectTo symHitPole q.1
    have hrS : r ∈ SphereS2 := sphereReflectTo_mem_sphere symHitPole q.2
    have hr_ne : r ≠ northPoleS2.1 := fun h => hq (Subtype.ext <| by
      have := congrArg (sphereReflectTo symHitPole) h
      rwa [sphereReflectTo_involutive, sphereReflectTo_northPole] at this)
    have hpos : 0 < 1 - r 2 := sub_pos.mpr (atk_c_lt_one_of_ne_north (q := ⟨r, hrS⟩) hr_ne)
    have hsq := atk_sphere_coord_sq hrS
    set u : Euc 2 := WithLp.toLp 2 ![r 0 / (1 - r 2), r 1 / (1 - r 2)]
    have hden : stereoDenom u = 2 / (1 - r 2) := by
      simp only [stereoDenom, u, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hpos.ne']; linarith
    have hmin : sphereS2HemisphereMinus u = r := by
      ext i; fin_cases i
      · change 2 * (r 0 / (1 - r 2)) / stereoDenom u = r 0; rw [hden]; field_simp [hpos.ne']
      · change 2 * (r 1 / (1 - r 2)) / stereoDenom u = r 1; rw [hden]; field_simp [hpos.ne']
      · change ((r 0 / (1 - r 2)) ^ 2 + (r 1 / (1 - r 2)) ^ 2 - 1) / stereoDenom u = r 2
        rw [hden]; field_simp [hpos.ne']; linarith
    rw [hmin, sphereReflectTo_involutive]
  have hhit_ne : ∀ p ∈ hfin.toFinset, p.1 ≠ symHitPole := fun p hp h => by
    have heq : (m2.sym k).sphere.core p.1 = swarmV5FinalUCore fb l b p.2 := hfin.mem_toFinset.mp hp
    rw [h, (m2.sym k).hit_eq] at heq
    exact pre.U_cap_avoid_sym_q l k b p.2 heq.symm
  have hα_eq_core : ∀ u : Euc 2, α u = (m2.sym k).sphere.core (ψS u) := fun u => by
    change (m2.sym k).sphere.extMap ((ψS u).1, 0) = _
    rw [(m2.sym k).sphere.extMap_eq (ψS u) ⟨0, mem_closedBall_self zero_le_one⟩]; rfl
  let fwd : {p // p ∈ hfin.toFinset} → {p : Euc 2 × ClosedD2 | α p.1 = swarmV5FinalUCore fb l b p.2} :=
    fun p => ⟨(ψInv p.1.1, p.1.2), show α (ψInv p.1.1) = swarmV5FinalUCore fb l b p.1.2 by
      rw [hα_eq_core, hψ_right p.1.1 (hhit_ne p.1 p.2)]; exact hfin.mem_toFinset.mp p.2⟩
  let bwd : {p : Euc 2 × ClosedD2 | α p.1 = swarmV5FinalUCore fb l b p.2} → {p // p ∈ hfin.toFinset} :=
    fun p => ⟨(ψS p.1.1, p.1.2), hfin.mem_toFinset.mpr ((hα_eq_core p.1.1).symm.trans p.2)⟩
  have hfb : ∀ z, fwd (bwd z) = z := fun z => Subtype.ext (Prod.ext (hψ_left z.1.1) rfl)
  let locSgn : SphereS2 × ClosedD2 → ℤ := fun p =>
    manifoldTransverseSign4D P.orient
      (sphereLocalCoreMap4D (m2.sym k).sphere p.1) gMap (sphereLocalCoord4D p.1) p.2.1
  have hpm : ∀ p ∈ hfin.toFinset, ε_tub * locSgn p = 1 ∨ ε_tub * locSgn p = -1 := fun p hp => by
    have hR : swarmV5FinalUCore fb l b p.2 = gMap p.2.1 := by
      cases b <;> exact (discCoreMap4D_eq_core _ p.2).symm
    have hEq_map : swarmV5SphereCoreAt (m2.sym k).sphere p.1 0 = gMap p.2.1 :=
      (atk_reflectCore_eval (m2.sym k).sphere p.1).trans ((hfin.mem_toFinset.mp hp).trans hR)
    have hne := (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq_map).mpr
      (m2.sym_transverse_U_caps k l b p.1 p.2)
    rw [swarmV5Final_reflect_vs_local_sign P.orient (m2.sym k).sphere p.1 gMap p.2.1] at hne
    have hneL : locSgn p ≠ 0 := right_ne_zero_of_mul hne
    rcases atk_manifoldSign_pm_one_or_zero P.orient
      (sphereLocalCoreMap4D (m2.sym k).sphere p.1) gMap (sphereLocalCoord4D p.1) p.2.1 with h | h | h
    · rcases hε_pm with hε | hε <;> [left; right] <;> dsimp only [locSgn] <;> rw [hε, h] <;> norm_num
    · rcases hε_pm with hε | hε <;> [right; left] <;> dsimp only [locSgn] <;> rw [hε, h] <;> norm_num
    · exact False.elim (hneL h)
  have hsgn_eq : ∀ p : {p // p ∈ hfin.toFinset},
      manifoldTransverseSign4D P.orient α gMap (fwd p).1.1 (fwd p).1.2.1 = ε_tub * locSgn p.1 := fun p => by
    have hR : gMap p.1.2.1 = swarmV5FinalUCore fb l b p.1.2 := by
      cases b <;> exact discCoreMap4D_eq_core _ p.1.2
    have hq_eq : ψS (ψInv p.1.1) = p.1.1 := hψ_right p.1.1 (hhit_ne p.1 p.2)
    have hc_eq : (m2.sym k).sphere.core (ψS (ψInv p.1.1)) = gMap p.1.2.1 := by
      rw [hq_eq, hR]; exact hfin.mem_toFinset.mp p.2
    have h := hε_eq P.orient (m2.sym k).sphere gMap (ψInv p.1.1) p.1.2.1 hc_eq
    change manifoldTransverseSign4D P.orient α gMap (fwd p).1.1 (fwd p).1.2.1 =
      ε_tub * manifoldTransverseSign4D P.orient
        (sphereLocalCoreMap4D (m2.sym k).sphere (ψS (ψInv p.1.1))) gMap
        (sphereLocalCoord4D (ψS (ψInv p.1.1))) p.1.2.1 at h
    rw [hq_eq] at h; exact h
  have hsum0 : ∑ p ∈ hfin.toFinset, ε_tub * locSgn p = 0 :=
    atk_sum_zero_of_sign_flip_inv hfin.toFinset (fun p => ε_tub * locSgn p) hpm
      (fun p => bwd (inv (fwd p)))
      (fun p => Subtype.ext <| by
        change (bwd (inv (fwd (bwd (inv (fwd p)))))).1 = p.1
        rw [hfb, hinv]; exact Prod.ext (hψ_right p.1.1 (hhit_ne p.1 p.2)) rfl)
      (fun p => by
        rw [← hsgn_eq p, ← hsgn_eq (bwd (inv (fwd p))), hfb]; exact hflip (fwd p))
  rw [← Finset.mul_sum] at hsum0
  have hloc0 : ∑ p ∈ hfin.toFinset, locSgn p = 0 := by
    rcases hε_pm with hε | hε <;> rw [hε] at hsum0 <;> linarith
  have hmod4 : (∑ p ∈ hfin.toFinset, locSgn p) % 4 = 2 :=
    swarmV5Final_m2_sym_U_local_sign_sum_mod4_of_odd_northPole m2 k l b hfin hodd
  rw [hloc0] at hmod4; norm_num at hmod4

/-- Concrete finite 4-hit non-vacuity check (`+Cap B` at `northPoleS2` & `u₂ ≠ 0`, `-Cap B` at
`southPoleS2` & `u₂ ≠ 0`): local signs `[+1, -1, -1, +1]` sum to `0`, while `swarmV5SphereCoreAt`
reflected signs `[+1, +1, +1, -1]` sum to `+2` (3 positive, 1 negative) — **NO** involution! -/
theorem swarmV5Final_northPole_four_hit_no_involution :
    let isNorth : Fin 4 → Bool := ![true, false, false, false]
    let localSigns : Fin 4 → ℤ := ![1, -1, -1, 1]
    let reflectSigns : Fin 4 → ℤ := fun i => (if isNorth i then (1 : ℤ) else -1) * localSigns i
    (∑ i : Fin 4, localSigns i = 0) ∧
    (∑ i : Fin 4, reflectSigns i = 2) ∧
    IsEmpty {inv : Fin 4 → Fin 4 //
      Function.Involutive inv ∧
      ∀ i, decide (0 < reflectSigns (inv i)) = !(decide (0 < reflectSigns i))} := by
  refine ⟨by decide, by decide, ⟨fun ⟨inv, hinv, hflip⟩ => ?_⟩⟩
  let reflectSigns : Fin 4 → ℤ := fun i =>
    (if (![true, false, false, false] : Fin 4 → Bool) i then 1 else -1) *
      (![1, -1, -1, 1] : Fin 4 → ℤ) i
  have h0 : ∑ i ∈ (Finset.univ : Finset (Fin 4)), reflectSigns i = 0 :=
    atk_sum_zero_of_sign_flip_inv Finset.univ reflectSigns
      (fun i _ => by fin_cases i <;> decide)
      (fun x => ⟨inv x.1, Finset.mem_univ _⟩)
      (fun x => Subtype.ext (hinv x.1))
      (fun x => hflip x.1)
  have h2 : ∑ i ∈ (Finset.univ : Finset (Fin 4)), reflectSigns i = 2 := by decide
  linarith

end SignSumAndObstructions

#print axioms swarmV5Final_m2_sym_U_local_sign_sum_eq_two_northPole
#print axioms swarmV5Final_m2_sym_U_local_sign_sum_mod4_of_odd_northPole
#print axioms swarmV5Final_m2_isEmpty_of_northPole_odd_and_balanced
#print axioms swarmV5Final_m2_isEmpty_of_unique_northPole_fiber_hit
#print axioms swarmV5Final_m2_sym_sym_local_sign_sum_eq_two_xor_northPole
#print axioms swarmV5Final_m2_self_sym_local_sign_sum_eq_four_northPole
#print axioms swarmV5Final_m2_isEmpty_of_self_sym_northPole_odd_balanced
#print axioms swarmV5Final_m3_piped_punctured_sphere_no_involution
#print axioms swarmV5Final_northPole_four_hit_no_involution

end Poincare4DModern.Core
