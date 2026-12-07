import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5BaseR3_02_UnifiedBaseAndM14D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5Seal_03B1_M3StabilityAndRibbon4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_04HToFinalSeal_Part2B2a_CutoffCrossGenericEngine4D

/-!
# Swarm Whitney 09C (Part 6C1) — Final M2 Seam Audit (`northPoleS2` Sign-Jump Obstruction), Uniform `03B1` 2-Parameter Stability Threshold, & 1D Curve-Avoidance Collar-Shear Engine

Three self-contained results atop `#66`'s frozen consolidated specification
(`SwarmV5BaseR3_02_UnifiedBaseAndM14D`), `#61 v2`'s compiled `03B1` analytic engine
(`SwarmV5Seal_03B1_M3StabilityAndRibbon4D`), and `#48`'s compiled `Part2B2a` cutoff engine:

1. **Section 1 — Exact `northPoleS2` Orientation Jump of `swarmV5SphereCoreAt` & Formal `IsEmpty (SwarmV5FinalM2 fb pre)` Obstruction**:
   - `swarmW09C_swarmV5SphereCoreAt_capB_sign_eq`: proves that for ANY `SwarmW13SymContractionSphere`,
     `manifoldTransverseSign4D orient (swarmV5SphereCoreAt S.sphere (symCapBPoint u signPos)) β 0 y`
     equals `(+1) * sign(M_B(·, w), β)` at the SINGLE point `northPoleS2 = symCapBPoint 0 true`,
     but equals `(if signPos then -1 else 1) * sign(M_B(·, w), β)` everywhere else (exact 2×2
     Jacobian determinant `-256 * p.1 2` from the Householder reflection `sphereReflectTo`).
   - `swarmW09C_isEmpty_finalM2_of_northPole_normalFiber_hit`: proves **`IsEmpty (SwarmV5FinalM2 fb pre)`**
     whenever `U l b` meets `(pre.MB_par k).framing` (`‖w‖ ≤ 1/2`) along two opposite-sign normal fibers
     at `u = 0` and `u₁ ≠ 0` (and avoids `MA_par k` and `C_par k '' swarmW09CSymCoreUnivBox`), yielding
     3 hits of one sign and 1 hit of the opposite sign (`3 ≠ 1`, violating `sym_pair_fill_U`).
2. **Section 2 — Uniform `03B1` 2-Parameter Stability Bundle (`SwarmW09CFinalM2EpsStab`)**:
   - `swarmW09C_exists_finalM2_epsStab`: for ANY `(fb, pre)` and ANY positive upper bound `ε_req`,
     unconditionally produces `ε_max : κ → ℝ` (`0 < ε_max k ≤ min (1/64) (min (pre.ηM_sym k / 2) (ε_req k))`)
     with simultaneous `03B1` 2-parameter constant-offset stability (`2 * ε_max k / pre.ηM_sym k < δ_off`)
     for EVERY pair `(M_par k s, U l b)` and `(M_par k₁ s₁, M_par k₂ s₂)` (`≠` and `=`) at
     `η_loc := chainControlRadius (stage4PieceRadius_A3 η_fill) 3`.
3. **Section 3 — 1D Smooth-Curve Avoidance Cutoff Collar-Shear Engine (`swarmW09C_cutoff_avoid_curves`)**:
   - Lifts each smooth 1D curve `γ j : ℝ → M` to a rank-`≤ 1` degenerate 2D surface `w ↦ γ j (w 0)`,
     proving `¬ IsManifoldTransverseAt 4 _ (fun w => γ j (w 0)) u w` everywhere (`2 + 1 = 3 < 4`),
     and applies ONE call to `exists_small_normal_shift_transverse_and_avoiding` with a smooth
     cutoff freezing `U_fix ⊇ K_prot` and `{R ≤ ‖p.1‖}` to clear ALL finitely many smooth curves
     while preserving transversality, `Z_avoid`, `ClosedAvoidAll`/`Int`, `BandRadialScaled`,
     and triple-point / `(self-dp) ∩ E j` freedom!

All results depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

/-! ## Section 1: Exact `northPoleS2` Orientation Jump & `IsEmpty (SwarmV5FinalM2 fb pre)` Obstruction -/

section NorthPoleObstruction

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [SecondCountableTopology M] in
private lemma p6c1_euc2_det_of_hasFDerivAt
    {τ : Euc 2 → Euc 2} {x : Euc 2} {d00 d01 d10 d11 : ℝ}
    (h0 : HasFDerivAt (fun z : Euc 2 => τ z 0)
      (d00 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
       d01 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x)
    (h1 : HasFDerivAt (fun z : Euc 2 => τ z 1)
      (d10 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
       d11 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x) :
    DifferentiableAt ℝ τ x ∧
    LinearMap.det (fderiv ℝ τ x).toLinearMap = d00 * d11 - d01 * d10 := by
  let L0 : Euc 2 →L[ℝ] ℝ :=
    d00 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
    d01 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let L1 : Euc 2 →L[ℝ] ℝ :=
    d10 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
    d11 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let L : Euc 2 →L[ℝ] Euc 2 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![L0, L1])
  have hτ : HasFDerivAt τ L x := by
    have hpi : HasFDerivAt (fun z : Euc 2 => (fun i : Fin 2 => τ z i))
        (ContinuousLinearMap.pi ![L0, L1]) x :=
      hasFDerivAt_pi.mpr fun i => by fin_cases i; exact h0; exact h1
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x hpi
  refine ⟨hτ.differentiableAt, ?_⟩
  rw [hτ.fderiv]
  have hmat : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis L.toLinearMap =
      Matrix.of ![![d00, d01], ![d10, d11]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, L0, L1, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, hmat, Matrix.det_fin_two]
  simp

private lemma p6c1_hemiPlus_hasFDerivAt_zero (i : Fin 3) :
    HasFDerivAt (fun v : Euc 2 => sphereS2HemispherePlus v i)
      (match i with
        | ⟨0, _⟩ => (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
        | ⟨1, _⟩ => (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
        | ⟨2, _⟩ => 0) (0 : Euc 2) := by
  have hp0 : HasFDerivAt (fun v : Euc 2 => v 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hp1 : HasFDerivAt (fun v : Euc 2 => v 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hsq0 : HasFDerivAt (fun v : Euc 2 => v 0 ^ 2) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
    simpa using hp0.pow 2
  have hsq1 : HasFDerivAt (fun v : Euc 2 => v 1 ^ 2) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
    simpa using hp1.pow 2
  have hden : HasFDerivAt stereoDenom (0 : Euc 2 →L[ℝ] ℝ) 0 := by
    have h1 : HasFDerivAt (fun v : Euc 2 => 1 + v 0 ^ 2 + v 1 ^ 2) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
      convert ((hasFDerivAt_const (1 : ℝ) (0 : Euc 2)).add hsq0).add hsq1 using 1
      simp
    exact h1
  have hden0 : stereoDenom (0 : Euc 2) = 1 := by simp [stereoDenom]
  have hden_inv : HasFDerivAt (fun v : Euc 2 => (stereoDenom v)⁻¹) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
    have hinv := (hasFDerivAt_inv (x := stereoDenom (0 : Euc 2)) (by rw [hden0]; exact one_ne_zero)).comp (0 : Euc 2) hden
    convert hinv using 1
    · rfl
    · ext v; simp
  fin_cases i
  · change HasFDerivAt (fun v : Euc 2 => 2 * v 0 / stereoDenom v)
      ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0
    have hnum : HasFDerivAt (fun v : Euc 2 => 2 * v 0) ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 :=
      hp0.const_mul 2
    have hmul := hnum.mul hden_inv
    convert hmul using 1
    · funext v; exact div_eq_mul_inv _ _
    · simp [hden0]
  · change HasFDerivAt (fun v : Euc 2 => 2 * v 1 / stereoDenom v)
      ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0
    have hnum : HasFDerivAt (fun v : Euc 2 => 2 * v 1) ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 :=
      hp1.const_mul 2
    have hmul := hnum.mul hden_inv
    convert hmul using 1
    · funext v; exact div_eq_mul_inv _ _
    · simp [hden0]
  · change HasFDerivAt (fun v : Euc 2 => (1 - v 0 ^ 2 - v 1 ^ 2) / stereoDenom v) 0 0
    have hnum : HasFDerivAt (fun v : Euc 2 => 1 - v 0 ^ 2 - v 1 ^ 2) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
      convert ((hasFDerivAt_const (1 : ℝ) (0 : Euc 2)).sub hsq0).sub hsq1 using 1
      simp
    have hmul := hnum.mul hden_inv
    convert hmul using 1
    · funext v; exact div_eq_mul_inv _ _
    · simp [hden0]

private lemma p6c1_symCapBPoint_eq_northPole_iff (u : ClosedD2) (signPos : Bool) :
    symCapBPoint u signPos = northPoleS2 ↔ signPos = true ∧ u.1 = 0 := by
  constructor
  · intro h
    have h0 : u.1 0 / 8 = 0 := by simpa [symCapBPoint, northPoleS2] using congrArg (fun q : SphereS2 => q.1 0) h
    have h1 : u.1 1 / 8 = 0 := by simpa [symCapBPoint, northPoleS2] using congrArg (fun q : SphereS2 => q.1 1) h
    have hu0 : u.1 = 0 := by ext i; fin_cases i <;> simp <;> linarith
    have h2 := congrArg (fun q : SphereS2 => q.1 2) h
    have hpos : signPos = true := by
      cases signPos
      · simp [symCapBPoint, northPoleS2, hu0] at h2; norm_num at h2
      · rfl
    exact ⟨hpos, hu0⟩
  · rintro ⟨rfl, hu0⟩
    apply Subtype.ext; ext i; fin_cases i <;> simp [symCapBPoint, northPoleS2, hu0]

omit [SecondCountableTopology M] in
/-- **Exact Orientation Sign of `swarmV5SphereCoreAt` on Cap B (`swarmW09C_swarmV5SphereCoreAt_capB_sign_eq`)**:
Proves the exact discontinuity at `northPoleS2 = symCapBPoint 0 true`:
- At `p = northPoleS2` (`signPos = true ∧ u.1 = 0`): multiplier is **`+1`** (`sphereReflectTo northPoleS2 = id`, `det = +256`).
- At EVERY `p = symCapBPoint u signPos ≠ northPoleS2`: multiplier is **`if signPos then -1 else 1`**
  (exact 2×2 Jacobian determinant `-256 * p.1 2` from the Householder reflection `sphereReflectTo p`)! -/
theorem swarmW09C_swarmV5SphereCoreAt_capB_sign_eq
    (orient : SmoothOrientation4D M)
    {K : Set M} {C : SmoothChart4D M K} {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    (hε0 : 0 < ε) (hηM : 0 < η_M)
    (u : ClosedD2) (hu_lt : ‖(u : Euc 2)‖ < 1) (signPos : Bool)
    (β : Euc 2 → M) (y : Euc 2) :
    let p : SphereS2 := symCapBPoint u signPos
    let w : ClosedD2 := swarmV5SealSymPushSheetB S hε0 hηM ⟨0, mem_closedBall_self zero_le_one⟩ signPos
    manifoldTransverseSign4D orient (swarmV5SphereCoreAt S.sphere p) β 0 y =
      (if p = northPoleS2 then (1 : ℤ) else if signPos then -1 else 1) *
        manifoldTransverseSign4D orient
          (fun x : Euc 2 => M_B.extMap (euc2ProdToEuc4 (x, w.1))) β u.1 y := by
  dsimp only
  set p : SphereS2 := symCapBPoint u signPos
  set w0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  set w : ClosedD2 := swarmV5SealSymPushSheetB S hε0 hηM w0 signPos
  let α : Euc 2 → M := fun x => M_B.extMap (euc2ProdToEuc4 (x, w.1))
  let ψ : Euc 2 → Euc 3 := fun v => sphereReflectTo p (sphereS2HemispherePlus v)
  let τ : Euc 2 → Euc 2 := fun v => WithLp.toLp 2 ![8 * ψ v 0, 8 * ψ v 1]
  have hu_sq : u.1 0 ^ 2 + u.1 1 ^ 2 < 1 := by
    have h1 : ‖u.1‖ ^ 2 < 1 := by nlinarith [norm_nonneg u.1]
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
  have hrad_pos : 0 < 1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2 := by nlinarith
  have hs_pos : 0 < Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2) := Real.sqrt_pos.mpr hrad_pos
  have hp_sq := sphereS2_coord_sq_sum p
  have hp2_val : p.1 2 = (if signPos then (1 : ℝ) else -1) * Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2) := rfl
  have hp2_sgn : (signPos = true → 0 < p.1 2) ∧ (signPos = false → p.1 2 < 0) := by
    constructor <;> intro hs <;> simp [hp2_val, hs, hs_pos]
  have hp2_gt78 : 7 / 8 < |p.1 2| := by
    have h63 : 63 / 64 < 1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2 := by nlinarith
    have hsq : (7 / 8 : ℝ) ^ 2 < p.1 2 ^ 2 := by
      rw [hp2_val, mul_pow]
      have h1 : (if signPos then (1 : ℝ) else -1) ^ 2 = 1 := by cases signPos <;> norm_num
      rw [h1, one_mul, Real.sq_sqrt hrad_pos.le]; linarith
    have hsq' : (7 / 8 : ℝ) ^ 2 < |p.1 2| ^ 2 := by simpa [sq_abs] using hsq
    nlinarith [abs_nonneg (p.1 2)]
  have hψ0 : ψ 0 = p.1 := by
    dsimp only [ψ]
    have hh0 : sphereS2HemispherePlus (0 : Euc 2) = northPoleS2.1 := by
      ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]
    rw [hh0, sphereReflectTo_northPole]
  have hτ0 : τ 0 = u.1 := by
    ext i; fin_cases i <;> simp [τ, hψ0, p, symCapBPoint] <;> ring
  have hψ_cont : Continuous ψ := (continuous_sphereReflectTo p).comp contDiff_sphereS2HemispherePlus.continuous
  have hτ_cont : Continuous τ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
      fin_cases i
      · exact continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hψ_cont)
      · exact continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp hψ_cont))
  have hU_open : IsOpen {v : Euc 2 | ‖τ v‖ < 1 ∧ 0 < (if signPos then (1 : ℝ) else -1) * ψ v 2} :=
    (isOpen_lt hτ_cont.norm continuous_const).inter
      (isOpen_lt continuous_const (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hψ_cont)))
  have h0_mem : (0 : Euc 2) ∈ {v : Euc 2 | ‖τ v‖ < 1 ∧ 0 < (if signPos then (1 : ℝ) else -1) * ψ v 2} := by
    refine ⟨by rwa [hτ0], ?_⟩
    rw [hψ0]; cases signPos
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, Left.neg_pos_iff]; exact hp2_sgn.2 rfl
    · simp only [↓reduceIte, one_mul]; exact hp2_sgn.1 rfl
  have hev : swarmV5SphereCoreAt S.sphere p =ᶠ[𝓝 (0 : Euc 2)] α ∘ τ := by
    filter_upwards [hU_open.mem_nhds h0_mem] with v hv
    let qv : SphereS2 := ⟨ψ v, sphereReflectTo_mem_sphere p (sphereS2HemispherePlus_mem_sphere v)⟩
    let uv : ClosedD2 := ⟨τ v, mem_closedBall_zero_iff.mpr hv.1.le⟩
    have hqv_eq : qv = symCapBPoint uv signPos := by
      apply Subtype.ext; ext i; fin_cases i
      · simp [qv, symCapBPoint, uv, τ]
      · simp [qv, symCapBPoint, uv, τ]
      · have hsqv := sphereS2_coord_sq_sum qv
        have hrad_v : 1 - (uv.1 0 / 8) ^ 2 - (uv.1 1 / 8) ^ 2 = ψ v 2 ^ 2 := by
          simp only [uv, τ, Matrix.cons_val_zero, Matrix.cons_val_one]
          have : qv.1 0 ^ 2 + qv.1 1 ^ 2 + qv.1 2 ^ 2 = 1 := hsqv
          change ψ v 0 ^ 2 + ψ v 1 ^ 2 + ψ v 2 ^ 2 = 1 at this
          linarith
        change ψ v 2 = (if signPos then (1 : ℝ) else -1) * Real.sqrt (1 - (uv.1 0 / 8) ^ 2 - (uv.1 1 / 8) ^ 2)
        rw [hrad_v, Real.sqrt_sq_eq_abs]
        cases signPos
        · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hv ⊢
          rw [abs_of_neg (by linarith [hv.2]), neg_neg]
        · simp only [↓reduceIte, one_mul] at hv ⊢
          rw [abs_of_pos hv.2]
    change S.sphere.extMap (qv.1, w0.1) = M_B.extMap (handleToEuc4 (uv, w))
    rw [S.sphere.extMap_eq qv w0, M_B.extMap_eq (uv, w), hqv_eq]
    exact swarmV5Seal_symCapB_framing_eq S hε0 hηM uv w0 signPos
  have hα_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α :=
    M_B.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hα_diff : DifferentiableAt ℝ (chartAt Euc4 (α (τ 0)) ∘ α) (τ 0) :=
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        ((chartAt Euc4 (α (τ 0))).open_source.mem_nhds (mem_chart_source _ _))).comp
        (τ 0) hα_sm.contMDiffAt)).differentiableAt (by simp)
  have hcongr : manifoldTransverseSign4D orient (swarmV5SphereCoreAt S.sphere p) β 0 y =
      manifoldTransverseSign4D orient (α ∘ τ) β 0 y := by
    have hpt : swarmV5SphereCoreAt S.sphere p 0 = (α ∘ τ) 0 := hev.eq_of_nhds
    unfold manifoldTransverseSign4D; dsimp only
    rw [hpt]
    unfold transverseSign
    have hfd : fderiv ℝ (chartAt Euc4 ((α ∘ τ) 0) ∘ swarmV5SphereCoreAt S.sphere p) 0 =
        fderiv ℝ (chartAt Euc4 ((α ∘ τ) 0) ∘ (α ∘ τ)) 0 :=
      (hev.fun_comp (chartAt Euc4 ((α ∘ τ) 0))).fderiv_eq
    simp only [transverseDiffMap, hfd]; rfl
  by_cases hpN : p = northPoleS2
  · have hψ_id : ψ = sphereS2HemispherePlus := by
      funext v; simp [ψ, sphereReflectTo, hpN]
    have hfd0 : HasFDerivAt (fun v : Euc 2 => τ v 0)
        ((16 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
         (0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 := by
      have h := (p6c1_hemiPlus_hasFDerivAt_zero 0).const_mul 8
      have hfun : (fun v : Euc 2 => τ v 0) = fun v => 8 * sphereS2HemispherePlus v 0 := by
        funext v; simp [τ, hψ_id]
      rw [hfun]; convert h using 1; ext v; simp; ring
    have hfd1 : HasFDerivAt (fun v : Euc 2 => τ v 1)
        ((0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
         (16 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 := by
      have h := (p6c1_hemiPlus_hasFDerivAt_zero 1).const_mul 8
      have hfun : (fun v : Euc 2 => τ v 1) = fun v => 8 * sphereS2HemispherePlus v 1 := by
        funext v; simp [τ, hψ_id]
      rw [hfun]; convert h using 1; ext v; simp; ring
    obtain ⟨hτ_diff, hdet⟩ := p6c1_euc2_det_of_hasFDerivAt hfd0 hfd1
    have hdet_pos : 0 < LinearMap.det (fderiv ℝ τ 0).toLinearMap := by rw [hdet]; norm_num
    have hcomp := manifoldTransverseSign4D_comp_diffeo_left orient (α := α) (β := β) (h := τ)
      hα_diff hτ_diff hdet_pos.ne' (y := y)
    rw [hcongr, hcomp, hτ0]
    simp only [hdet_pos, hpN, ↓reduceIte]
    rfl
  · have hpN_val : p.1 ≠ northPoleS2.1 := fun h => hpN (Subtype.ext h)
    let wv : Euc 3 := p.1 - northPoleS2.1
    have hN0 : northPoleS2.1 0 = 0 := rfl
    have hN1 : northPoleS2.1 1 = 0 := rfl
    have hN2 : northPoleS2.1 2 = 1 := rfl
    have hnw2_eq : ‖wv‖ ^ 2 = 2 * (1 - p.1 2) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [wv, PiLp.sub_apply, hN0, hN1, hN2, Real.norm_eq_abs, sq_abs, sub_zero]
      linarith
    have hp2_lt1 : p.1 2 < 1 := by
      by_contra hge; push Not at hge
      have hle1 : p.1 2 ≤ 1 := by nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1)]
      have heq1 : p.1 2 = 1 := le_antisymm hle1 hge
      have h0 : p.1 0 = 0 := by nlinarith [sq_nonneg (p.1 1)]
      have h1 : p.1 1 = 0 := by nlinarith [sq_nonneg (p.1 0)]
      exact hpN_val (by ext i; fin_cases i <;> simp [northPoleS2, h0, h1, heq1])
    have hnw2_pos : 0 < ‖wv‖ ^ 2 := by rw [hnw2_eq]; linarith
    have hψ_eq : ∀ v : Euc 2, ψ v =
        sphereS2HemispherePlus v - (2 * inner ℝ (sphereS2HemispherePlus v) wv / ‖wv‖ ^ 2) • wv :=
      fun v => by simp [ψ, sphereReflectTo, hpN_val, wv]
    have hinner_eq : ∀ v : Euc 2,
        inner ℝ (sphereS2HemispherePlus v) wv =
          p.1 0 * sphereS2HemispherePlus v 0 + p.1 1 * sphereS2HemispherePlus v 1 +
            (p.1 2 - 1) * sphereS2HemispherePlus v 2 := fun v => by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [wv, PiLp.sub_apply, hN0, hN1, hN2, RCLike.inner_apply, conj_trivial, sub_zero]
    have hfd_in : HasFDerivAt (fun v : Euc 2 => inner ℝ (sphereS2HemispherePlus v) wv)
        ((2 * p.1 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
         (2 * p.1 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 := by
      have h0 := (p6c1_hemiPlus_hasFDerivAt_zero 0).const_mul (p.1 0)
      have h1 := (p6c1_hemiPlus_hasFDerivAt_zero 1).const_mul (p.1 1)
      have h2 := (p6c1_hemiPlus_hasFDerivAt_zero 2).const_mul (p.1 2 - 1)
      have hsum := (h0.add h1).add h2
      have heq_f : (fun v : Euc 2 => inner ℝ (sphereS2HemispherePlus v) wv) =
          fun v => p.1 0 * sphereS2HemispherePlus v 0 + p.1 1 * sphereS2HemispherePlus v 1 +
            (p.1 2 - 1) * sphereS2HemispherePlus v 2 := funext hinner_eq
      rw [heq_f]
      convert hsum using 1
      ext v; simp; ring
    have hwv0 : wv 0 = p.1 0 := by simp [wv, hN0]
    have hwv1 : wv 1 = p.1 1 := by simp [wv, hN1]
    let d00 : ℝ := 16 * (1 - 2 * p.1 0 ^ 2 / ‖wv‖ ^ 2)
    let d01 : ℝ := 16 * (-(2 * p.1 0 * p.1 1 / ‖wv‖ ^ 2))
    let d10 : ℝ := 16 * (-(2 * p.1 1 * p.1 0 / ‖wv‖ ^ 2))
    let d11 : ℝ := 16 * (1 - 2 * p.1 1 ^ 2 / ‖wv‖ ^ 2)
    have hfd0 : HasFDerivAt (fun v : Euc 2 => τ v 0)
        (d00 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
         d01 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 := by
      have hfun : (fun v : Euc 2 => τ v 0) =
          fun v => 8 * (sphereS2HemispherePlus v 0 - ((2 / ‖wv‖ ^ 2) * inner ℝ (sphereS2HemispherePlus v) wv) * p.1 0) := by
        funext v; simp only [τ, hψ_eq v, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hwv0, Matrix.cons_val_zero]; ring
      rw [hfun]
      have hsub := (p6c1_hemiPlus_hasFDerivAt_zero 0).sub ((hfd_in.const_mul (2 / ‖wv‖ ^ 2)).mul_const (p.1 0))
      convert hsub.const_mul 8 using 1
      ext v; simp [d00, d01]; ring
    have hfd1 : HasFDerivAt (fun v : Euc 2 => τ v 1)
        (d10 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
         d11 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 := by
      have hfun : (fun v : Euc 2 => τ v 1) =
          fun v => 8 * (sphereS2HemispherePlus v 1 - ((2 / ‖wv‖ ^ 2) * inner ℝ (sphereS2HemispherePlus v) wv) * p.1 1) := by
        funext v; simp only [τ, hψ_eq v, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hwv1, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
      rw [hfun]
      have hsub := (p6c1_hemiPlus_hasFDerivAt_zero 1).sub ((hfd_in.const_mul (2 / ‖wv‖ ^ 2)).mul_const (p.1 1))
      convert hsub.const_mul 8 using 1
      ext v; simp [d10, d11]; ring
    obtain ⟨hτ_diff, hdet⟩ := p6c1_euc2_det_of_hasFDerivAt hfd0 hfd1
    have hdet_exact : LinearMap.det (fderiv ℝ τ 0).toLinearMap = -256 * p.1 2 := by
      have halg : ∀ x y z : ℝ, x ^ 2 + y ^ 2 = (1 - z) * (1 + z) → 1 - z ≠ 0 →
          16 * (1 - 2 * x ^ 2 / (2 * (1 - z))) * (16 * (1 - 2 * y ^ 2 / (2 * (1 - z)))) -
          16 * -(2 * x * y / (2 * (1 - z))) * (16 * -(2 * y * x / (2 * (1 - z)))) = -256 * z := by
        intro x y z hxy h12
        have hc : ∀ u : ℝ, 2 * u / (2 * (1 - z)) = u / (1 - z) := fun u => mul_div_mul_left u (1 - z) two_ne_zero
        have hc2 : 2 * x * y / (2 * (1 - z)) = x * y / (1 - z) := by rw [mul_assoc, hc]
        have hc3 : 2 * y * x / (2 * (1 - z)) = y * x / (1 - z) := by rw [mul_assoc, hc]
        rw [hc (x ^ 2), hc (y ^ 2), hc2, hc3]
        field_simp [h12]
        linear_combination -256 * (1 - z) * hxy
      have h12 : 1 - p.1 2 ≠ 0 := by linarith
      have hsum_sq : p.1 0 ^ 2 + p.1 1 ^ 2 = (1 - p.1 2) * (1 + p.1 2) := by linarith
      rw [hdet]
      dsimp only [d00, d01, d10, d11]
      rw [hnw2_eq]
      exact halg (p.1 0) (p.1 1) (p.1 2) hsum_sq h12
    have hdet_ne : LinearMap.det (fderiv ℝ τ 0).toLinearMap ≠ 0 := by
      rw [hdet_exact]; cases signPos
      · linarith [hp2_sgn.2 rfl]
      · linarith [hp2_sgn.1 rfl]
    have hcomp := manifoldTransverseSign4D_comp_diffeo_left orient (α := α) (β := β) (h := τ)
      hα_diff hτ_diff hdet_ne (y := y)
    rw [hcongr, hcomp, hdet_exact, hτ0]
    simp only [hpN, ↓reduceIte]
    cases signPos
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hpos : (0 : ℝ) < -256 * p.1 2 := by linarith [hp2_sgn.2 rfl]
      simp only [hpos, ↓reduceIte]
      rfl
    · simp only [↓reduceIte]
      have hneg : ¬ ((0 : ℝ) < -256 * p.1 2) := by linarith [hp2_sgn.1 rfl]
      simp only [hneg, ↓reduceIte]
      rfl

/-- **Formal `IsEmpty (SwarmV5FinalM2 fb pre)` Obstruction (`swarmW09C_isEmpty_finalM2_of_northPole_normalFiber_hit`)**:
Whenever a cap `U l b` meets `(pre.MB_par k).framing` (`‖w‖ ≤ 1/2`) strictly on two normal fibers
at `u = 0` (`northPoleS2` on the `+`-sheet!) and `u₁ ≠ 0` (`‖u₁‖ < 1`) with opposite transverse signs
(and avoids `pre.MA_par k` and `(pre.C_par k).scaledEmbed '' swarmW09CSymCoreUnivBox`),
`SwarmV5FinalM2 fb pre` is **EMPTY**!
Indeed, for EVERY `m2 : SwarmV5FinalM2 fb pre` (regardless of `m2.ε_sym k ∈ (0, pre.ηM_sym k / 2]`),
`(m2.sym k).sphere.core` meets `U l b` at exactly 4 points, of which 3 share one `swarmV5SphereCoreAt`
sign and only 1 has the opposite sign (`inv p₁ = p₄ = inv p₂ → p₁ = p₂`, contradiction!). -/
theorem swarmW09C_isEmpty_finalM2_of_northPole_normalFiber_hit
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (k l : fb.B.S3.S.κ) (b : Bool)
    (u₁ : ClosedD2) (hu₁_ne : u₁.1 ≠ 0) (hu₁_lt : ‖(u₁ : Euc 2)‖ < 1)
    (x₀ x₁ : ClosedD2 → ClosedD2)
    (hHits_B : ∀ (u w x : ClosedD2), ‖(w : Euc 2)‖ ≤ 1 / 2 →
      ((pre.MB_par k).framing (u, w) = swarmV5FinalUCore fb l b x ↔
        (u.1 = 0 ∧ x = x₀ w) ∨ (u = u₁ ∧ x = x₁ w)))
    (hDisj_A : Disjoint (Set.range (pre.MA_par k).framing) (Set.range (swarmV5FinalUCore fb l b)))
    (hDisj_mod : Disjoint ((pre.C_par k).scaledEmbed '' swarmW09CSymCoreUnivBox)
      (Set.range (swarmV5FinalUCore fb l b)))
    (hSign_nz : ∀ w : ClosedD2, ‖(w : Euc 2)‖ ≤ 1 / 2 →
      let gMap : Euc 2 → M := if b then discCoreMap4D (fb.U.meridianB_tubed l) else discCoreMap4D (fb.U.meridianA_tubed l)
      manifoldTransverseSign4D P.orient (fun x => (pre.MB_par k).extMap (euc2ProdToEuc4 (x, w.1))) gMap 0 (x₀ w).1 ≠ 0 ∧
      manifoldTransverseSign4D P.orient (fun x => (pre.MB_par k).extMap (euc2ProdToEuc4 (x, w.1))) gMap u₁.1 (x₁ w).1 ≠ 0)
    (hSign_const : ∀ (w w' : ClosedD2), ‖(w : Euc 2)‖ ≤ 1 / 2 → ‖(w' : Euc 2)‖ ≤ 1 / 2 →
      let gMap : Euc 2 → M := if b then discCoreMap4D (fb.U.meridianB_tubed l) else discCoreMap4D (fb.U.meridianA_tubed l)
      decide (0 < manifoldTransverseSign4D P.orient (fun x => (pre.MB_par k).extMap (euc2ProdToEuc4 (x, w.1))) gMap 0 (x₀ w).1) =
        decide (0 < manifoldTransverseSign4D P.orient (fun x => (pre.MB_par k).extMap (euc2ProdToEuc4 (x, w'.1))) gMap 0 (x₀ w').1) ∧
      decide (0 < manifoldTransverseSign4D P.orient (fun x => (pre.MB_par k).extMap (euc2ProdToEuc4 (x, w.1))) gMap u₁.1 (x₁ w).1) =
        !(decide (0 < manifoldTransverseSign4D P.orient (fun x => (pre.MB_par k).extMap (euc2ProdToEuc4 (x, w'.1))) gMap 0 (x₀ w').1))) :
    IsEmpty (SwarmV5FinalM2 fb pre) := by
  refine ⟨fun m2 => ?_⟩
  let S := m2.sym k
  let ε := m2.ε_sym k
  let ηM := pre.ηM_sym k
  have hε0 : 0 < ε := m2.hε_pos k
  have hε1 : ε ≤ 1 / 64 := m2.hε_le k
  have hηM : 0 < ηM := pre.hηM_pos k
  have hεM : ε ≤ ηM / 2 := m2.hε_le_ηM k
  let w0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  let wp : ClosedD2 := swarmV5SealSymPushSheetB S hε0 hηM w0 true
  let wm : ClosedD2 := swarmV5SealSymPushSheetB S hε0 hηM w0 false
  have hwp_le : ‖(wp : Euc 2)‖ ≤ 1 / 2 := by
    have hnorm : ‖(wp : Euc 2)‖ = ε / ηM := by
      have hsq : ‖(wp : Euc 2)‖ ^ 2 = (ε / ηM) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [wp, swarmV5SealSymPushSheetB, w0, ε, ηM, abs_of_pos hε0, abs_of_pos hηM]
      nlinarith [norm_nonneg (wp : Euc 2), div_nonneg hε0.le hηM.le]
    rw [hnorm, div_le_iff₀ hηM]; linarith
  have hwm_le : ‖(wm : Euc 2)‖ ≤ 1 / 2 := by
    have hnorm : ‖(wm : Euc 2)‖ = ε / ηM := by
      have hsq : ‖(wm : Euc 2)‖ ^ 2 = (ε / ηM) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [wm, swarmV5SealSymPushSheetB, w0, ε, ηM, abs_of_pos hε0, abs_of_pos hηM]
      nlinarith [norm_nonneg (wm : Euc 2), div_nonneg hε0.le hηM.le]
    rw [hnorm, div_le_iff₀ hηM]; linarith
  let gMap : Euc 2 → M := if b then discCoreMap4D (fb.U.meridianB_tubed l) else discCoreMap4D (fb.U.meridianA_tubed l)
  let u0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  -- Build the exact 4 coincidence points in `S_set := {p | S.sphere.core p.1 = U l b p.2}`:
  let p1 : {p : SphereS2 × ClosedD2 | S.sphere.core p.1 = swarmV5FinalUCore fb l b p.2} :=
    ⟨(symCapBPoint u0 true, x₀ wp), by
      change S.sphere.framing (symCapBPoint u0 true, w0) = swarmV5FinalUCore fb l b (x₀ wp)
      rw [swarmV5Seal_symCapB_framing_eq S hε0 hηM u0 w0 true]
      exact (hHits_B u0 wp (x₀ wp) hwp_le).mpr (Or.inl ⟨rfl, rfl⟩)⟩
  let p2 : {p : SphereS2 × ClosedD2 | S.sphere.core p.1 = swarmV5FinalUCore fb l b p.2} :=
    ⟨(symCapBPoint u0 false, x₀ wm), by
      change S.sphere.framing (symCapBPoint u0 false, w0) = swarmV5FinalUCore fb l b (x₀ wm)
      rw [swarmV5Seal_symCapB_framing_eq S hε0 hηM u0 w0 false]
      exact (hHits_B u0 wm (x₀ wm) hwm_le).mpr (Or.inl ⟨rfl, rfl⟩)⟩
  let p3 : {p : SphereS2 × ClosedD2 | S.sphere.core p.1 = swarmV5FinalUCore fb l b p.2} :=
    ⟨(symCapBPoint u₁ true, x₁ wp), by
      change S.sphere.framing (symCapBPoint u₁ true, w0) = swarmV5FinalUCore fb l b (x₁ wp)
      rw [swarmV5Seal_symCapB_framing_eq S hε0 hηM u₁ w0 true]
      exact (hHits_B u₁ wp (x₁ wp) hwp_le).mpr (Or.inr ⟨rfl, rfl⟩)⟩
  let p4 : {p : SphereS2 × ClosedD2 | S.sphere.core p.1 = swarmV5FinalUCore fb l b p.2} :=
    ⟨(symCapBPoint u₁ false, x₁ wm), by
      change S.sphere.framing (symCapBPoint u₁ false, w0) = swarmV5FinalUCore fb l b (x₁ wm)
      rw [swarmV5Seal_symCapB_framing_eq S hε0 hηM u₁ w0 false]
      exact (hHits_B u₁ wm (x₁ wm) hwm_le).mpr (Or.inr ⟨rfl, rfl⟩)⟩
  have hmem_4 : ∀ p : {p : SphereS2 × ClosedD2 | S.sphere.core p.1 = swarmV5FinalUCore fb l b p.2},
      p = p1 ∨ p = p2 ∨ p = p3 ∨ p = p4 := by
    intro p
    by_cases hB : symRadSqB p.1.1.1 ≤ 1 / 128
    · obtain ⟨u, sp, hq⟩ := swarmV5Seal_symCapB_decomp (hB.trans (by norm_num))
      have hEq : (pre.MB_par k).framing (u, swarmV5SealSymPushSheetB S hε0 hηM w0 sp) = swarmV5FinalUCore fb l b p.1.2 := by
        rw [← swarmV5Seal_symCapB_framing_eq S hε0 hηM u w0 sp, ← hq]; exact p.2
      cases sp
      · rcases (hHits_B u wm p.1.2 hwm_le).mp hEq with ⟨hu, hx⟩ | ⟨rfl, hx⟩
        · right; left; apply Subtype.ext; exact Prod.ext (by rw [hq, show u = u0 from Subtype.ext hu]) hx
        · right; right; right; apply Subtype.ext; exact Prod.ext hq hx
      · rcases (hHits_B u wp p.1.2 hwp_le).mp hEq with ⟨hu, hx⟩ | ⟨rfl, hx⟩
        · left; apply Subtype.ext; exact Prod.ext (by rw [hq, show u = u0 from Subtype.ext hu]) hx
        · right; right; left; apply Subtype.ext; exact Prod.ext hq hx
    · by_cases hA : symRadSqA p.1.1.1 ≤ 1 / 128
      · obtain ⟨u, sp, hq⟩ := swarmV5Seal_symCapA_decomp (hA.trans (by norm_num))
        exfalso
        have hmemA : S.sphere.core p.1.1 ∈ Set.range (pre.MA_par k).framing := by
          change S.sphere.framing (p.1.1, w0) ∈ _
          rw [hq, swarmV5Seal_symCapA_framing_eq S hε0 hηM u w0 sp]
          exact ⟨_, rfl⟩
        exact Set.disjoint_left.mp hDisj_A hmemA ⟨p.1.2, p.2.symm⟩
      · exfalso
        have hmod : S.sphere.core p.1.1 ∈ (pre.C_par k).scaledEmbed '' swarmW09CSymCoreUnivBox := by
          change S.sphere.framing (p.1.1, w0) ∈ _
          rw [S.model_agree p.1.1 w0 (lt_of_not_ge hB) (lt_of_not_ge hA)]
          have hη128 : S.η ≤ 1 / 128 := S.η_le.trans ((min_le_left _ _).trans (by linarith))
          exact ⟨_, swarmW09C_symModel_mem_symCoreUnivBox hε0 hε1 S.η_pos.le hη128 p.1.1
            (le_of_not_ge hB) (le_of_not_ge hA) (by simp [w0]), rfl⟩
        exact Set.disjoint_left.mp hDisj_mod hmod ⟨p.1.2, p.2.symm⟩
  -- Compute `sgnVal p := decide (0 < manifoldTransverseSign4D P.orient (swarmV5SphereCoreAt S.sphere p.1.1) gMap 0 p.1.2.1)`:
  let sgnVal : {p : SphereS2 × ClosedD2 | S.sphere.core p.1 = swarmV5FinalUCore fb l b p.2} → Bool := fun p =>
    decide (0 < manifoldTransverseSign4D P.orient (swarmV5SphereCoreAt S.sphere p.1.1) gMap 0 p.1.2.1)
  let b0 : Bool := decide (0 < manifoldTransverseSign4D P.orient
    (fun x => (pre.MB_par k).extMap (euc2ProdToEuc4 (x, wp.1))) gMap 0 (x₀ wp).1)
  have hdec_neg : ∀ z : ℤ, z ≠ 0 → decide (0 < -z) = !(decide (0 < z)) := fun z hz => by
    by_cases h : 0 < z
    · rw [decide_eq_false (by omega), decide_eq_true h]; rfl
    · rw [decide_eq_true (by omega), decide_eq_false h]; rfl
  have hs1 : sgnVal p1 = b0 := by
    dsimp only [sgnVal, p1, b0]
    rw [swarmW09C_swarmV5SphereCoreAt_capB_sign_eq P.orient S hε0 hηM u0 (by simp [u0]) true gMap (x₀ wp).1]
    have hN : symCapBPoint u0 true = northPoleS2 := (p6c1_symCapBPoint_eq_northPole_iff u0 true).mpr ⟨rfl, rfl⟩
    simp only [hN, ↓reduceIte, one_mul, u0]
    rfl
  have hs2 : sgnVal p2 = b0 := by
    dsimp only [sgnVal, p2, b0]
    rw [swarmW09C_swarmV5SphereCoreAt_capB_sign_eq P.orient S hε0 hηM u0 (by simp [u0]) false gMap (x₀ wm).1]
    have hN : symCapBPoint u0 false ≠ northPoleS2 := by
      intro h; exact Bool.false_ne_true ((p6c1_symCapBPoint_eq_northPole_iff u0 false).mp h).1
    simp only [hN, Bool.false_eq_true, ↓reduceIte, one_mul]
    exact (hSign_const wm wp hwm_le hwp_le).1
  have hs3 : sgnVal p3 = b0 := by
    dsimp only [sgnVal, p3, b0]
    rw [swarmW09C_swarmV5SphereCoreAt_capB_sign_eq P.orient S hε0 hηM u₁ hu₁_lt true gMap (x₁ wp).1]
    have hN : symCapBPoint u₁ true ≠ northPoleS2 := by
      intro h; exact hu₁_ne ((p6c1_symCapBPoint_eq_northPole_iff u₁ true).mp h).2
    simp only [hN, ↓reduceIte, neg_one_mul]
    rw [hdec_neg _ (hSign_nz wp hwp_le).2, (hSign_const wp wp hwp_le hwp_le).2, Bool.not_not]
  have hs4 : sgnVal p4 = !b0 := by
    dsimp only [sgnVal, p4, b0]
    rw [swarmW09C_swarmV5SphereCoreAt_capB_sign_eq P.orient S hε0 hηM u₁ hu₁_lt false gMap (x₁ wm).1]
    have hN : symCapBPoint u₁ false ≠ northPoleS2 := by
      intro h; exact Bool.false_ne_true ((p6c1_symCapBPoint_eq_northPole_iff u₁ false).mp h).1
    simp only [hN, Bool.false_eq_true, ↓reduceIte, one_mul]
    exact (hSign_const wm wp hwm_le hwp_le).2
  have hp1_ne_p2 : p1 ≠ p2 := fun h => by
    have hq := congrArg (fun p => p.1.1.1 2) h
    simp [p1, p2, symCapBPoint, u0] at hq
    norm_num at hq
  -- Contradict `m2.sym_pair_fill_U k l b`: both `inv p1` and `inv p2` must equal `p4`!
  obtain ⟨inv, hinv_invol, _, hinv_sgn, _⟩ := m2.sym_pair_fill_U k l b
  have h1_eq_p4 : inv p1 = p4 := by
    have hs : sgnVal (inv p1) = !b0 := by rw [← hs1]; exact hinv_sgn p1
    rcases hmem_4 (inv p1) with h | h | h | h
    · rw [h, hs1] at hs; exact absurd hs (by cases b0 <;> decide)
    · rw [h, hs2] at hs; exact absurd hs (by cases b0 <;> decide)
    · rw [h, hs3] at hs; exact absurd hs (by cases b0 <;> decide)
    · exact h
  have h2_eq_p4 : inv p2 = p4 := by
    have hs : sgnVal (inv p2) = !b0 := by rw [← hs2]; exact hinv_sgn p2
    rcases hmem_4 (inv p2) with h | h | h | h
    · rw [h, hs1] at hs; exact absurd hs (by cases b0 <;> decide)
    · rw [h, hs2] at hs; exact absurd hs (by cases b0 <;> decide)
    · rw [h, hs3] at hs; exact absurd hs (by cases b0 <;> decide)
    · exact h
  exact hp1_ne_p2 (hinv_invol.injective (h1_eq_p4.trans h2_eq_p4.symm))

end NorthPoleObstruction

/-! ## Section 2: Uniform `03B1` 2-Parameter Constant-Offset Stability Threshold on `(fb, pre)` -/

section UniformStabilityThreshold

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Packaged `03B1` 2-parameter constant-offset stability predicate for two distinct framed discs
`D₁, D₂` at threshold `δ_req` and local homotopy radius `η_loc`. -/
def SwarmW09CStabNe
    (orient : SmoothOrientation4D M) (r : M → HalfLine) (η_loc : ControlRadius) (Obs : Set M)
    {b₁ b₂ : FramedDiskBoundary M K} (D₁ : CInfFramedDisc b₁) (D₂ : CInfFramedDisc b₂)
    (r₁ r₂ δ_req : ℝ) : Prop :=
  let S_core : Set (ClosedD2 × ClosedD2) := {p | D₁.core p.1 = D₂.core p.2}
  S_core.Finite ∧
  ∃ (r_box r_in : ℝ), 0 < r_box ∧ 0 < r_in ∧ r_in ≤ r_box / 256 ∧ r_in ≤ 1 / 256 ∧
    (∀ p ∈ S_core, ‖(p.1 : Euc 2)‖ + r_box < r₁ ∧ ‖(p.2 : Euc 2)‖ + r_box < r₂) ∧
    (∀ p₁ ∈ S_core, ∀ p₂ ∈ S_core, p₁ ≠ p₂ →
      Disjoint (Metric.closedBall p₁.1.1 r_box ×ˢ Metric.closedBall p₁.2.1 r_box)
               (Metric.closedBall p₂.1.1 r_box ×ˢ Metric.closedBall p₂.2.1 r_box)) ∧
    (∀ (w₁ w₂ : ClosedD2), ‖(w₁ : Euc 2)‖ < δ_req → ‖(w₂ : Euc 2)‖ < δ_req →
      (∀ (u₁ u₂ : ClosedD2), ‖(u₁ : Euc 2)‖ ≤ r₁ → ‖(u₂ : Euc 2)‖ ≤ r₂ →
        D₁.framing (u₁, w₁) = D₂.framing (u₂, w₂) →
        ∃ p ∈ S_core, u₁.1 ∈ Metric.ball p.1.1 r_in ∧ u₂.1 ∈ Metric.ball p.2.1 r_in) ∧
      (∀ p ∈ S_core, ∃ (u₁ u₂ : ClosedD2),
        u₁.1 ∈ Metric.ball p.1.1 r_in ∧ u₂.1 ∈ Metric.ball p.2.1 r_in ∧
        D₁.framing (u₁, w₁) = D₂.framing (u₂, w₂) ∧
        manifoldTransverseSign4D orient
          (fun x => D₁.extMap (euc2ProdToEuc4 (x, w₁.1)))
          (fun y => D₂.extMap (euc2ProdToEuc4 (y, w₂.1))) u₁.1 u₂.1 =
        manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₂) p.1.1 p.2.1 ∧
        ∀ (v₁ v₂ : ClosedD2),
          v₁.1 ∈ Metric.closedBall p.1.1 r_box → v₂.1 ∈ Metric.closedBall p.2.1 r_box →
          D₁.framing (v₁, w₁) = D₂.framing (v₂, w₂) → v₁ = u₁ ∧ v₂ = u₂)) ∧
    (∀ p ∈ S_core, ∀ (w₁p w₁m w₂ : ClosedD2),
      ‖(w₁p : Euc 2)‖ < δ_req → ‖(w₁m : Euc 2)‖ < δ_req → ‖(w₂ : Euc 2)‖ < δ_req →
      ∀ (u₁p u₁m : ClosedD2) (u₂ : C(Set.Icc (0 : ℝ) 1, ClosedD2)),
      u₁p.1 ∈ Metric.closedBall p.1.1 r_box → u₁m.1 ∈ Metric.closedBall p.1.1 r_box →
      (∀ t : Set.Icc (0 : ℝ) 1, (u₂ t).1 ∈ Metric.closedBall p.2.1 r_box) →
      D₁.framing (u₁p, w₁p) = D₂.framing (u₂ swarmUnitI0, w₂) →
      D₁.framing (u₁m, w₁m) = D₂.framing (u₂ swarmUnitI1, w₂) →
      ∃ H : SwarmW09BSegHomotopy M
        (D₁.framing.comp ((closedD2SegPath u₁p u₁m).prodMk (closedD2SegPath w₁p w₁m)))
        (D₂.framing.comp (u₂.prodMk (ContinuousMap.const _ w₂))),
        Disjoint (Set.range H.toContinuousMap) Obs ∧
        HasControlDiameter r η_loc (Set.range H.toContinuousMap))

/-- Packaged `03B1` 2-parameter constant-offset stability predicate for self-intersections of `D`
at threshold `δ_req` and local homotopy radius `η_loc`. -/
def SwarmW09CStabSelf
    (orient : SmoothOrientation4D M) (r : M → HalfLine) (η_loc : ControlRadius) (Obs : Set M)
    {b : FramedDiskBoundary M K} (D : CInfFramedDisc b) (r₀ δ_req : ℝ) : Prop :=
  let S_self : Set (ClosedD2 × ClosedD2) := {p | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2}
  S_self.Finite ∧
  ∃ (r_box r_in : ℝ), 0 < r_box ∧ 0 < r_in ∧ r_in ≤ r_box / 256 ∧ r_in ≤ 1 / 256 ∧
    (∀ p ∈ S_self, ‖(p.1 : Euc 2)‖ + r_box < r₀ ∧ ‖(p.2 : Euc 2)‖ + r_box < r₀ ∧
      Disjoint (Metric.closedBall p.1.1 r_box) (Metric.closedBall p.2.1 r_box)) ∧
    (∀ p₁ ∈ S_self, ∀ p₂ ∈ S_self, p₁ ≠ p₂ →
      Disjoint (Metric.closedBall p₁.1.1 r_box ×ˢ Metric.closedBall p₁.2.1 r_box)
               (Metric.closedBall p₂.1.1 r_box ×ˢ Metric.closedBall p₂.2.1 r_box)) ∧
    (∀ (w₁ w₂ : ClosedD2), ‖(w₁ : Euc 2)‖ < δ_req → ‖(w₂ : Euc 2)‖ < δ_req →
      (∀ (u₁ u₂ : ClosedD2), ‖(u₁ : Euc 2)‖ ≤ r₀ → ‖(u₂ : Euc 2)‖ ≤ r₀ →
        (u₁ ≠ u₂ ∨ w₁ ≠ w₂) → D.framing (u₁, w₁) = D.framing (u₂, w₂) →
        ∃ p ∈ S_self, u₁.1 ∈ Metric.ball p.1.1 r_in ∧ u₂.1 ∈ Metric.ball p.2.1 r_in) ∧
      (∀ p ∈ S_self, ∃ (u₁ u₂ : ClosedD2),
        u₁.1 ∈ Metric.ball p.1.1 r_in ∧ u₂.1 ∈ Metric.ball p.2.1 r_in ∧ u₁ ≠ u₂ ∧
        D.framing (u₁, w₁) = D.framing (u₂, w₂) ∧
        manifoldTransverseSign4D orient
          (fun x => D.extMap (euc2ProdToEuc4 (x, w₁.1)))
          (fun y => D.extMap (euc2ProdToEuc4 (y, w₂.1))) u₁.1 u₂.1 =
        manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.1.1 p.2.1 ∧
        ∀ (v₁ v₂ : ClosedD2),
          v₁.1 ∈ Metric.closedBall p.1.1 r_box → v₂.1 ∈ Metric.closedBall p.2.1 r_box →
          D.framing (v₁, w₁) = D.framing (v₂, w₂) → v₁ = u₁ ∧ v₂ = u₂)) ∧
    (∀ p ∈ S_self, ∀ (w₁p w₁m w₂ : ClosedD2),
      ‖(w₁p : Euc 2)‖ < δ_req → ‖(w₁m : Euc 2)‖ < δ_req → ‖(w₂ : Euc 2)‖ < δ_req →
      ∀ (u₁p u₁m : ClosedD2) (u₂ : C(Set.Icc (0 : ℝ) 1, ClosedD2)),
      u₁p.1 ∈ Metric.closedBall p.1.1 r_box → u₁m.1 ∈ Metric.closedBall p.1.1 r_box →
      (∀ t : Set.Icc (0 : ℝ) 1, (u₂ t).1 ∈ Metric.closedBall p.2.1 r_box) →
      D.framing (u₁p, w₁p) = D.framing (u₂ swarmUnitI0, w₂) →
      D.framing (u₁m, w₁m) = D.framing (u₂ swarmUnitI1, w₂) →
      ∃ H : SwarmW09BSegHomotopy M
        (D.framing.comp ((closedD2SegPath u₁p u₁m).prodMk (closedD2SegPath w₁p w₁m)))
        (D.framing.comp (u₂.prodMk (ContinuousMap.const _ w₂))),
        Disjoint (Set.range H.toContinuousMap) Obs ∧
        HasControlDiameter r η_loc (Set.range H.toContinuousMap))

omit [SecondCountableTopology M] in
private lemma p6c1_stabNe_of_disjoint
    (orient : SmoothOrientation4D M) (r : M → HalfLine) (η_loc : ControlRadius) (Obs : Set M)
    {b₁ b₂ : FramedDiskBoundary M K} (D₁ : CInfFramedDisc b₁) (D₂ : CInfFramedDisc b₂)
    (hdisj : Disjoint (Set.range D₁.framing) (Set.range D₂.framing)) (r₁ r₂ δ_req : ℝ) :
    SwarmW09CStabNe orient r η_loc Obs D₁ D₂ r₁ r₂ δ_req := by
  have hempty : {p : ClosedD2 × ClosedD2 | D₁.core p.1 = D₂.core p.2} = ∅ := by
    ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hEq
    exact Set.disjoint_left.mp hdisj ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
      ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), hEq.symm⟩
  refine ⟨by rw [hempty]; exact Set.finite_empty, 1, 1 / 256, zero_lt_one, by norm_num, by norm_num, le_rfl,
    fun p hp => by rw [hempty] at hp; exact hp.elim,
    fun p₁ hp₁ => by rw [hempty] at hp₁; exact hp₁.elim,
    fun w₁ w₂ _ _ => ⟨fun u₁ u₂ _ _ hEq =>
        False.elim (Set.disjoint_left.mp hdisj ⟨(u₁, w₁), rfl⟩ ⟨(u₂, w₂), hEq.symm⟩),
      fun p hp => by rw [hempty] at hp; exact hp.elim⟩,
    fun p hp => by rw [hempty] at hp; exact hp.elim⟩

omit [SecondCountableTopology M] in
private lemma p6c1_stabNe_mono
    {orient : SmoothOrientation4D M} {r : M → HalfLine} {η_loc : ControlRadius} {Obs : Set M}
    {b₁ b₂ : FramedDiskBoundary M K} {D₁ : CInfFramedDisc b₁} {D₂ : CInfFramedDisc b₂}
    {r₁ r₂ δ₁ δ₂ : ℝ} (hle : δ₁ ≤ δ₂) (h : SwarmW09CStabNe orient r η_loc Obs D₁ D₂ r₁ r₂ δ₂) :
    SwarmW09CStabNe orient r η_loc Obs D₁ D₂ r₁ r₂ δ₁ := by
  rcases h with ⟨hfin, r_box, r_in, hrb, hri, h1, h2, h3, h4, h5, h6⟩
  exact ⟨hfin, r_box, r_in, hrb, hri, h1, h2, h3, h4,
    fun w₁ w₂ hw₁ hw₂ => h5 w₁ w₂ (lt_of_lt_of_le hw₁ hle) (lt_of_lt_of_le hw₂ hle),
    fun p hp w₁p w₁m w₂ hp1 hm1 hw2 => h6 p hp w₁p w₁m w₂
      (lt_of_lt_of_le hp1 hle) (lt_of_lt_of_le hm1 hle) (lt_of_lt_of_le hw2 hle)⟩

omit [SecondCountableTopology M] in
private lemma p6c1_stabSelf_mono
    {orient : SmoothOrientation4D M} {r : M → HalfLine} {η_loc : ControlRadius} {Obs : Set M}
    {b : FramedDiskBoundary M K} {D : CInfFramedDisc b}
    {r₀ δ₁ δ₂ : ℝ} (hle : δ₁ ≤ δ₂) (h : SwarmW09CStabSelf orient r η_loc Obs D r₀ δ₂) :
    SwarmW09CStabSelf orient r η_loc Obs D r₀ δ₁ := by
  rcases h with ⟨hfin, r_box, r_in, hrb, hri, h1, h2, h3, h4, h5, h6⟩
  exact ⟨hfin, r_box, r_in, hrb, hri, h1, h2, h3, h4,
    fun w₁ w₂ hw₁ hw₂ => h5 w₁ w₂ (lt_of_lt_of_le hw₁ hle) (lt_of_lt_of_le hw₂ hle),
    fun p hp w₁p w₁m w₂ hp1 hm1 hw2 => h6 p hp w₁p w₁m w₂
      (lt_of_lt_of_le hp1 hle) (lt_of_lt_of_le hm1 hle) (lt_of_lt_of_le hw2 hle)⟩

/-- Helper extracting the boundary record of a `CInfFramedDisc`. -/
abbrev swarmW09CDiscBdy {b : FramedDiskBoundary M K} (_ : CInfFramedDisc b) : FramedDiskBoundary M K := b

/-- Side-indexed parallel meridian boundary (`false = MA_par`, `true = MB_par`). -/
abbrev swarmW09CMParBdy
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} (pre : SwarmV5FinalM1Pre fb)
    (k : fb.B.S3.S.κ) (s : Bool) : FramedDiskBoundary M K :=
  match s with
  | true => pre.b_MB_par k
  | false => pre.b_MA_par k

/-- Side-indexed parallel meridian disc (`false = MA_par`, `true = MB_par`). -/
def swarmW09CMPar
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} (pre : SwarmV5FinalM1Pre fb)
    (k : fb.B.S3.S.κ) (s : Bool) : CInfFramedDisc (swarmW09CMParBdy pre k s) :=
  match s with
  | true => pre.MB_par k
  | false => pre.MA_par k

/-- Side-indexed `fb.U` cap boundary (`false = meridianA_tubed`, `true = meridianB_tubed`). -/
abbrev swarmW09CUCapBdy
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (l : fb.B.S3.S.κ) (b : Bool) : FramedDiskBoundary M K :=
  match b with
  | true => swarmW09CDiscBdy (fb.U.meridianB_tubed l)
  | false => swarmW09CDiscBdy (fb.U.meridianA_tubed l)

/-- Side-indexed `fb.U` cap disc (`false = meridianA_tubed`, `true = meridianB_tubed`). -/
def swarmW09CUCap
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (l : fb.B.S3.S.κ) (b : Bool) :
    CInfFramedDisc (swarmW09CUCapBdy fb l b) :=
  match b with
  | true => fb.U.meridianB_tubed l
  | false => fb.U.meridianA_tubed l

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma p6c1_locallyFinite_finite_inter_compact {α : Type*} {f : α → Set M}
    (hlf : LocallyFinite f) {C : Set M} (hC : IsCompact C) :
    {i : α | (C ∩ f i).Nonempty}.Finite := by
  choose U hU hfin using hlf
  obtain ⟨t, _, ht_sub⟩ := hC.elim_nhds_subcover U (fun x _ => hU x)
  refine (t.finite_toSet.biUnion fun x _ => hfin x).subset ?_
  intro i ⟨y, hyC, hyi⟩
  obtain ⟨x, hxt, hyU⟩ := Set.mem_iUnion₂.mp (ht_sub hyC)
  exact Set.mem_iUnion₂.mpr ⟨x, hxt, ⟨y, hyi, hyU⟩⟩

/-- Uniform `03B1` 2-parameter stability threshold bundle on `(fb, pre)` at local homotopy radius
`η_loc := chainControlRadius (stage4PieceRadius_A3 η_fill) 3`. For EVERY `0 < ε k ≤ ε_max k`
and EVERY pushoff `off : ClosedD2`, the induced cap-sheet normal offset satisfies
`‖swarmV5SealSymPushSheet{B,A} (S k) off signPos‖ ≤ 2 * ε k / pre.ηM_sym k < 3 * ε_max k / pre.ηM_sym k`! -/
structure SwarmW09CFinalM2EpsStab
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb) where
  ε_max : fb.B.S3.S.κ → ℝ
  hε_pos : ∀ k, 0 < ε_max k
  hε_le64 : ∀ k, ε_max k ≤ 1 / 64
  hε_le_ηM : ∀ k, ε_max k ≤ pre.ηM_sym k / 2
  hStab_MU : ∀ (k l : fb.B.S3.S.κ) (s b : Bool),
    SwarmW09CStabNe P.orient r
      (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega))
      fb.B.S3.pkg.bodyObstacle_v4
      (swarmW09CMPar pre k s)
      (swarmW09CUCap fb l b)
      1 (1 / 2) (3 * ε_max k / pre.ηM_sym k)
  hStab_MM_ne : ∀ (k l : fb.B.S3.S.κ) (s₁ s₂ : Bool), (k, s₁) ≠ (l, s₂) →
    SwarmW09CStabNe P.orient r
      (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega))
      fb.B.S3.pkg.bodyObstacle_v4
      (swarmW09CMPar pre k s₁)
      (swarmW09CMPar pre l s₂)
      1 1 (max (3 * ε_max k / pre.ηM_sym k) (3 * ε_max l / pre.ηM_sym l))
  hStab_MM_self : ∀ (k : fb.B.S3.S.κ) (s : Bool),
    SwarmW09CStabSelf P.orient r
      (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega))
      fb.B.S3.pkg.bodyObstacle_v4
      (swarmW09CMPar pre k s)
      1 (3 * ε_max k / pre.ηM_sym k)

set_option maxHeartbeats 1600000 in
/-- **Unconditional `03B1` Stability Threshold Builder (`swarmW09C_exists_finalM2_epsStab`)**:
For EVERY `(fb, pre)` and ANY positive per-index upper bound `ε_req`, constructs
`SwarmW09CFinalM2EpsStab fb pre` with `ε_max k ≤ ε_req k`! -/
theorem swarmW09C_exists_finalM2_epsStab
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (ε_req : fb.B.S3.S.κ → ℝ) (hε_req : ∀ k, 0 < ε_req k) :
    ∃ st : SwarmW09CFinalM2EpsStab fb pre, ∀ k, st.ε_max k ≤ ε_req k := by
  classical
  let κ := fb.B.S3.S.κ
  let S := fb.B.S3.S
  let pkg := fb.B.S3.pkg
  let η_loc : ControlRadius := chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega)
  let Obs : Set M := pkg.bodyObstacle_v4
  have hObs_cl : IsClosed Obs := by
    unfold Obs SwarmW07CliffordPackage.bodyObstacle_v4
    refine ((P.isClosed_K_union_bdy.union
      ((S.FG'_lf.subset fun i => (S.F' i).range_core_subset.trans Set.subset_union_left).isClosed_iUnion
        fun i => (isCompact_range (S.F' i).core.continuous).isClosed)).union ?_).union ?_
    · refine (S.outerCollar_lf.subset fun l => Set.image_subset_range _ _).isClosed_iUnion fun l => ?_
      exact (isCompact_outerCollarClosedHalf.image (S.outerCollar l).isEmbedding.continuous).isClosed
    · refine (pkg.CC.locally_finite.subset fun l => pkg.body_and_puncture_subset_imgBall l).isClosed_iUnion fun l => ?_
      exact ((pkg.lift l).model.toThickened.isCompact_thickening.union
        (isCompact_range (pkg.lift l).punctureCap.disc.framing.continuous)).isClosed
  have hM_avoid_Obs : ∀ (k : κ) (s : Bool),
      Disjoint (Set.range (swarmW09CMPar pre k s).framing) Obs := fun k s => by
    have hsub : Set.range (swarmW09CMPar pre k s).framing ⊆
        Set.range (pre.MA_par k).framing ∪ Set.range (pre.MB_par k).framing := by
      cases s; exact Set.subset_union_left; exact Set.subset_union_right
    unfold Obs SwarmW07CliffordPackage.bodyObstacle_v4
    refine Disjoint.mono_left hsub (Disjoint.union_right (Disjoint.union_right (pre.M_par_avoid_obs k) ?_) ?_)
    · exact Set.disjoint_iUnion_right.mpr fun m => (pre.M_par_avoid_collar k m).mono_right (Set.image_subset_range _ _)
    · exact Set.disjoint_iUnion_right.mpr fun m => pre.M_par_avoid_orig_body_punc k m
  have hlt1_of_sq_half : ∀ u : ClosedD2, ‖(u : Euc 2)‖ ^ 2 < 1 / 2 → ‖(u : Euc 2)‖ < 1 := fun u hu => by
    nlinarith [norm_nonneg (u : Euc 2)]
  -- 1. Extract per-pair `03B1` stability thresholds `(δ_MU, δ_MM_ne, δ_MM_self)`:
  have hMU_ex : ∀ (k l : κ) (s b : Bool), ∃ δ > 0,
      SwarmW09CStabNe P.orient r η_loc Obs
        (swarmW09CMPar pre k s) (swarmW09CUCap fb l b) 1 (1 / 2) δ := fun k l s b => by
    have hbij : ∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((swarmW09CMPar pre k s).extMap (handleToEuc4 p)) ∘
          (swarmW09CMPar pre k s).extMap) (handleToEuc4 p)) := by
      cases s; exact pre.MA_par_bij k; exact pre.MB_par_bij k
    obtain ⟨hfin, r_box, r_in, δ, hrb, hri, h1, h2, hδ, _, h3, h4, h5, h6⟩ :=
      swarmV5Seal_twoDisc_constOffset_stability_ne P.orient P.continuous_r (η_loc := η_loc) hObs_cl
        (swarmW09CMPar pre k s) (swarmW09CUCap fb l b) hbij
        (r₁ := 1) (r₂ := 1 / 2) zero_lt_one le_rfl (by norm_num) (by norm_num)
        (fun x y hEq => by
          have hi := pre.U_M_par_hit_interior l k b s y x (by cases b <;> cases s <;> exact hEq.symm)
          exact ⟨hlt1_of_sq_half x hi.2, hi.1⟩)
        (fun x y hEq => by
          have ht := pre.U_transverse_M_par l k b s y x
          have ht' : (fderiv ℝ (chartAt Euc4 (discCoreMap4D (swarmW09CUCap fb l b) y.1) ∘
              discCoreMap4D (swarmW09CUCap fb l b)) y.1).toLinearMap.range ⊔
            (fderiv ℝ (chartAt Euc4 (discCoreMap4D (swarmW09CUCap fb l b) y.1) ∘
              discCoreMap4D (swarmW09CMPar pre k s)) x.1).toLinearMap.range = ⊤ := by
            cases b <;> cases s <;> exact ht hEq.symm
          rw [hEq.symm] at ht'
          simpa [sup_comm] using ht')
        (fun x y _ => Set.disjoint_left.mp (hM_avoid_Obs k s)
          ((swarmW09CMPar pre k s).range_core_subset ⟨x, rfl⟩))
    exact ⟨δ, hδ, hfin, r_box, r_in, hrb, hri, h1, h2, h3, h4, h5, h6⟩
  choose δ_MU hδMU_pos hStab_MU_raw using hMU_ex
  have hMM_ne_ex : ∀ (k l : κ) (s₁ s₂ : Bool), (k, s₁) ≠ (l, s₂) → ∃ δ > 0,
      SwarmW09CStabNe P.orient r η_loc Obs
        (swarmW09CMPar pre k s₁) (swarmW09CMPar pre l s₂) 1 1 δ := fun k l s₁ s₂ hne => by
    have hbij : ∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((swarmW09CMPar pre k s₁).extMap (handleToEuc4 p)) ∘
          (swarmW09CMPar pre k s₁).extMap) (handleToEuc4 p)) := by
      cases s₁; exact pre.MA_par_bij k; exact pre.MB_par_bij k
    obtain ⟨hfin, r_box, r_in, δ, hrb, hri, h1, h2, hδ, _, h3, h4, h5, h6⟩ :=
      swarmV5Seal_twoDisc_constOffset_stability_ne P.orient P.continuous_r (η_loc := η_loc) hObs_cl
        (swarmW09CMPar pre k s₁) (swarmW09CMPar pre l s₂) hbij
        zero_lt_one le_rfl zero_lt_one le_rfl
        (fun x y hEq => by
          have hi := pre.M_par_hit_interior k l s₁ s₂ x y (fun h => hne (by
            have h1 := congrArg Prod.fst h; have h2 := congrArg (fun t => t.2.1) h
            exact Prod.ext h1 h2)) (by cases s₁ <;> cases s₂ <;> exact hEq)
          exact ⟨hlt1_of_sq_half x hi.1, hlt1_of_sq_half y hi.2⟩)
        (fun x y => by
          have ht := pre.M_par_transverse k l s₁ s₂ x y (fun h => hne (by
            have h1 := congrArg Prod.fst h; have h2 := congrArg (fun t => t.2.1) h
            exact Prod.ext h1 h2))
          cases s₁ <;> cases s₂ <;> exact ht)
        (fun x y _ => Set.disjoint_left.mp (hM_avoid_Obs k s₁)
          ((swarmW09CMPar pre k s₁).range_core_subset ⟨x, rfl⟩))
    exact ⟨δ, hδ, hfin, r_box, r_in, hrb, hri, h1, h2, h3, h4, h5, h6⟩
  choose δ_MM_ne hδMMne_pos hStab_MMne_raw using hMM_ne_ex
  have hMM_self_ex : ∀ (k : κ) (s : Bool), ∃ δ > 0,
      SwarmW09CStabSelf P.orient r η_loc Obs
        (swarmW09CMPar pre k s) 1 δ := fun k s => by
    have hbij : ∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((swarmW09CMPar pre k s).extMap (handleToEuc4 p)) ∘
          (swarmW09CMPar pre k s).extMap) (handleToEuc4 p)) := by
      cases s; exact pre.MA_par_bij k; exact pre.MB_par_bij k
    obtain ⟨hfin, r_box, r_in, δ, hrb, hri, h1, h2, hδ, _, h3, h4, h5, h6⟩ :=
      swarmV5Seal_twoDisc_constOffset_stability_self P.orient P.continuous_r (η_loc := η_loc) hObs_cl
        (swarmW09CMPar pre k s) hbij zero_lt_one le_rfl
        (fun x y hne hEq => by
          have hi := pre.M_par_hit_interior k k s s x y (fun h => hne (by
            exact congrArg (fun t => t.2.2) h)) (by cases s <;> exact hEq)
          exact ⟨hlt1_of_sq_half x hi.1, hlt1_of_sq_half y hi.2⟩)
        (fun x y hne => by
          have ht := pre.M_par_transverse k k s s x y (fun h => hne (congrArg (fun t => t.2.2) h))
          cases s <;> exact ht)
        (fun x y _ _ => Set.disjoint_left.mp (hM_avoid_Obs k s)
          ((swarmW09CMPar pre k s).range_core_subset ⟨x, rfl⟩))
    exact ⟨δ, hδ, hfin, r_box, r_in, hrb, hri, h1, h2, h3, h4, h5, h6⟩
  choose δ_MM_self hδMMself_pos hStab_MMself_raw using hMM_self_ex
  -- 2. By local finiteness of `fb.U.transverse_lf` and `pre.env_lf`, each `k` interacts with only finitely many `l`:
  have hNearU_fin : ∀ k : κ,
      {l : κ | ((Set.range (pre.MA_par k).framing ∪ Set.range (pre.MB_par k).framing) ∩
        ((pkg.lift l).model.toThickened.thickening ∪
          Set.range (fb.U.meridianA_tubed l).framing ∪ Set.range (fb.U.meridianB_tubed l).framing)).Nonempty}.Finite := fun k =>
    p6c1_locallyFinite_finite_inter_compact fb.U.transverse_lf
      ((isCompact_range (pre.MA_par k).framing.continuous).union (isCompact_range (pre.MB_par k).framing.continuous))
  have hNearM_fin : ∀ k : κ,
      {l : κ | ((Set.range (pre.MA_par k).framing ∪ Set.range (pre.MB_par k).framing) ∩ pre.closedEnvelope l).Nonempty}.Finite := fun k =>
    p6c1_locallyFinite_finite_inter_compact pre.env_lf
      ((isCompact_range (pre.MA_par k).framing.continuous).union (isCompact_range (pre.MB_par k).framing.continuous))
  -- Symmetrized `δ_sym k l s₁ s₂ > 0` for `(k, s₁) ≠ (l, s₂)`:
  let δ_sym : ∀ (k l : κ) (s₁ s₂ : Bool), ℝ := fun k l s₁ s₂ =>
    if h : (k, s₁) ≠ (l, s₂) then min (δ_MM_ne k l s₁ s₂ h) (δ_MM_ne l k s₂ s₁ h.symm) else 1
  have hδsym_pos : ∀ k l s₁ s₂, 0 < δ_sym k l s₁ s₂ := fun k l s₁ s₂ => by
    dsimp only [δ_sym]; split_ifs with h
    · exact lt_min (hδMMne_pos k l s₁ s₂ h) (hδMMne_pos l k s₂ s₁ h.symm)
    · exact zero_lt_one
  have hδsym_le : ∀ k l s₁ s₂ (h : (k, s₁) ≠ (l, s₂)), δ_sym k l s₁ s₂ ≤ δ_MM_ne k l s₁ s₂ h := fun k l s₁ s₂ h => by
    dsimp only [δ_sym]; split_ifs; exact min_le_left _ _
  have hδsym_comm : ∀ k l s₁ s₂, δ_sym k l s₁ s₂ = δ_sym l k s₂ s₁ := fun k l s₁ s₂ => by
    dsimp only [δ_sym]; split_ifs with h1 h2 h2
    · exact min_comm _ _
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  -- Fold finite positive minima at each `k`:
  let δ_U_k : κ → ℝ := fun k =>
    (hNearU_fin k).toFinset.fold min (1 : ℝ) (fun l =>
      min (min (δ_MU k l false false) (δ_MU k l false true))
          (min (δ_MU k l true false) (δ_MU k l true true)))
  let δ_M_k : κ → ℝ := fun k =>
    (hNearM_fin k).toFinset.fold min (1 : ℝ) (fun l =>
      min (min (δ_sym k l false false) (δ_sym k l false true))
          (min (δ_sym k l true false) (δ_sym k l true true)))
  have hδUk_spec := fun k => swarmW13_finset_fold_min_mem (hNearU_fin k).toFinset (1 : ℝ)
    (fun l => min (min (δ_MU k l false false) (δ_MU k l false true))
      (min (δ_MU k l true false) (δ_MU k l true true))) zero_lt_one
    (fun l => lt_min (lt_min (hδMU_pos k l false false) (hδMU_pos k l false true))
      (lt_min (hδMU_pos k l true false) (hδMU_pos k l true true)))
  have hδMk_spec := fun k => swarmW13_finset_fold_min_mem (hNearM_fin k).toFinset (1 : ℝ)
    (fun l => min (min (δ_sym k l false false) (δ_sym k l false true))
      (min (δ_sym k l true false) (δ_sym k l true true))) zero_lt_one
    (fun l => lt_min (lt_min (hδsym_pos k l false false) (hδsym_pos k l false true))
      (lt_min (hδsym_pos k l true false) (hδsym_pos k l true true)))
  let δ_tot : κ → ℝ := fun k =>
    min (min (δ_U_k k) (δ_M_k k)) (min (δ_MM_self k false) (δ_MM_self k true))
  have hδtot_pos : ∀ k, 0 < δ_tot k := fun k =>
    lt_min (lt_min (hδUk_spec k).1 (hδMk_spec k).1) (lt_min (hδMMself_pos k false) (hδMMself_pos k true))
  let ε_max : κ → ℝ := fun k =>
    min (min (1 / 64) (pre.ηM_sym k / 2)) (min (ε_req k) (pre.ηM_sym k * δ_tot k / 3))
  have hεmax_pos : ∀ k, 0 < ε_max k := fun k =>
    lt_min (lt_min (by norm_num) (half_pos (pre.hηM_pos k)))
      (lt_min (hε_req k) (div_pos (mul_pos (pre.hηM_pos k) (hδtot_pos k)) (by norm_num)))
  have h3ε_le_tot : ∀ k, 3 * ε_max k / pre.ηM_sym k ≤ δ_tot k := fun k => by
    rw [div_le_iff₀ (pre.hηM_pos k)]
    have h1 : ε_max k ≤ pre.ηM_sym k * δ_tot k / 3 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  refine ⟨{
    ε_max := ε_max
    hε_pos := hεmax_pos
    hε_le64 := fun k => (min_le_left _ _).trans (min_le_left _ _)
    hε_le_ηM := fun k => (min_le_left _ _).trans (min_le_right _ _)
    hStab_MU := fun k l s b => by
      by_cases hmem : l ∈ (hNearU_fin k).toFinset
      · have hle : 3 * ε_max k / pre.ηM_sym k ≤ δ_MU k l s b := by
          have h1 : 3 * ε_max k / pre.ηM_sym k ≤ δ_U_k k :=
            (h3ε_le_tot k).trans ((min_le_left _ _).trans (min_le_left _ _))
          have h2 := (hδUk_spec k).2.2 l hmem
          cases s <;> cases b
          · exact h1.trans (h2.trans ((min_le_left _ _).trans (min_le_left _ _)))
          · exact h1.trans (h2.trans ((min_le_left _ _).trans (min_le_right _ _)))
          · exact h1.trans (h2.trans ((min_le_right _ _).trans (min_le_left _ _)))
          · exact h1.trans (h2.trans ((min_le_right _ _).trans (min_le_right _ _)))
        exact p6c1_stabNe_mono hle (hStab_MU_raw k l s b)
      · refine p6c1_stabNe_of_disjoint P.orient r η_loc Obs _ _ ?_ 1 (1 / 2) _
        rw [Set.disjoint_left]; intro y hyM hyU
        apply hmem; rw [Set.Finite.mem_toFinset]
        refine ⟨y, ?_, ?_⟩
        · cases s; exact Or.inl hyM; exact Or.inr hyM
        · cases b; exact Or.inl (Or.inr hyU); exact Or.inr hyU
    hStab_MM_ne := fun k l s₁ s₂ hne => by
      by_cases hdisj : Disjoint
          (Set.range (swarmW09CMPar pre k s₁).framing)
          (Set.range (swarmW09CMPar pre l s₂).framing)
      · exact p6c1_stabNe_of_disjoint P.orient r η_loc Obs _ _ hdisj 1 1 _
      · rw [Set.not_disjoint_iff] at hdisj
        obtain ⟨y, hy1, hy2⟩ := hdisj
        have hkl_mem : l ∈ (hNearM_fin k).toFinset := by
          rw [Set.Finite.mem_toFinset]
          refine ⟨y, ?_, ?_⟩
          · cases s₁; exact Or.inl hy1; exact Or.inr hy1
          · cases s₂; exact Or.inl (Or.inl hy2); exact Or.inl (Or.inr hy2)
        have hlk_mem : k ∈ (hNearM_fin l).toFinset := by
          rw [Set.Finite.mem_toFinset]
          refine ⟨y, ?_, ?_⟩
          · cases s₂; exact Or.inl hy2; exact Or.inr hy2
          · cases s₁; exact Or.inl (Or.inl hy1); exact Or.inl (Or.inr hy1)
        have hle_k : 3 * ε_max k / pre.ηM_sym k ≤ δ_MM_ne k l s₁ s₂ hne := by
          have h1 : 3 * ε_max k / pre.ηM_sym k ≤ δ_M_k k :=
            (h3ε_le_tot k).trans ((min_le_left _ _).trans (min_le_right _ _))
          have h2 := (hδMk_spec k).2.2 l hkl_mem
          have h3 : δ_M_k k ≤ δ_sym k l s₁ s₂ := by
            cases s₁ <;> cases s₂
            · exact h2.trans ((min_le_left _ _).trans (min_le_left _ _))
            · exact h2.trans ((min_le_left _ _).trans (min_le_right _ _))
            · exact h2.trans ((min_le_right _ _).trans (min_le_left _ _))
            · exact h2.trans ((min_le_right _ _).trans (min_le_right _ _))
          exact h1.trans (h3.trans (hδsym_le k l s₁ s₂ hne))
        have hle_l : 3 * ε_max l / pre.ηM_sym l ≤ δ_MM_ne k l s₁ s₂ hne := by
          have h1 : 3 * ε_max l / pre.ηM_sym l ≤ δ_M_k l :=
            (h3ε_le_tot l).trans ((min_le_left _ _).trans (min_le_right _ _))
          have h2 := (hδMk_spec l).2.2 k hlk_mem
          have h3 : δ_M_k l ≤ δ_sym l k s₂ s₁ := by
            cases s₂ <;> cases s₁
            · exact h2.trans ((min_le_left _ _).trans (min_le_left _ _))
            · exact h2.trans ((min_le_left _ _).trans (min_le_right _ _))
            · exact h2.trans ((min_le_right _ _).trans (min_le_left _ _))
            · exact h2.trans ((min_le_right _ _).trans (min_le_right _ _))
          rw [hδsym_comm l k s₂ s₁] at h3
          exact h1.trans (h3.trans (hδsym_le k l s₁ s₂ hne))
        exact p6c1_stabNe_mono (max_le hle_k hle_l) (hStab_MMne_raw k l s₁ s₂ hne)
    hStab_MM_self := fun k s => by
      have hle : 3 * ε_max k / pre.ηM_sym k ≤ δ_MM_self k s := by
        have h1 : 3 * ε_max k / pre.ηM_sym k ≤ min (δ_MM_self k false) (δ_MM_self k true) :=
          (h3ε_le_tot k).trans (min_le_right _ _)
        cases s
        · exact h1.trans (min_le_left _ _)
        · exact h1.trans (min_le_right _ _)
      exact p6c1_stabSelf_mono hle (hStab_MMself_raw k s)
  }, fun k => (min_le_right _ _).trans (min_le_left _ _)⟩

end UniformStabilityThreshold

/-! ## Section 3: 1D Smooth-Curve Avoidance Cutoff Collar-Shear Engine -/

section CurveAvoidanceEngine

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- **Rank-`≤ 1` Degenerate-2D-Lift Non-Transversality**:
For ANY smooth curve `γ : ℝ → M`, lifting it to `g(w) := γ(w 0)` on `Euc 2` has 1D image in
tangent space (`fderiv` kills `e₁`), so `g` is NEVER transverse in 4D to ANY map `f : Euc 2 → M`
at ANY coincidence `f u = g w`! -/
lemma swarmW09C_not_transverse_curve_lift
    {f : Euc 2 → M} {γ : ℝ → M} {u w : Euc 2}
    (hEq : f u = γ (w 0)) :
    ¬ IsManifoldTransverseAt 4 f (fun z : Euc 2 => γ (z 0)) u w := by
  intro htr
  have htop := htr hEq
  let e := chartAt Euc4 (f u)
  let A : Euc 2 →L[ℝ] Euc4 := fderiv ℝ (e ∘ f) u
  let B : Euc 2 →L[ℝ] Euc4 := fderiv ℝ (e ∘ fun z : Euc 2 => γ (z 0)) w
  -- Show `B (WithLp.toLp 2 ![0, 1]) = 0`:
  have hB_e1 : B (WithLp.toLp 2 ![(0 : ℝ), 1]) = 0 := by
    by_cases hdiff : DifferentiableAt ℝ (e ∘ fun z : Euc 2 => γ (z 0)) w
    · let line : ℝ → Euc 2 := fun t => w + t • WithLp.toLp 2 ![(0 : ℝ), 1]
      have hconst : (e ∘ fun z : Euc 2 => γ (z 0)) ∘ line = fun _ : ℝ => e (γ (w 0)) := by
        funext t; simp [Function.comp_apply, line]
      have hline_fd : HasDerivAt line (WithLp.toLp 2 ![(0 : ℝ), 1]) 0 := by
        simpa [line] using (hasDerivAt_id (0 : ℝ)).smul_const (WithLp.toLp 2 ![(0 : ℝ), 1]) |>.const_add w
      have hline0 : line 0 = w := by simp [line]
      have hcomp := ((hline0.symm ▸ hdiff.hasFDerivAt).comp_hasDerivAt 0 hline_fd).deriv
      have hzero : deriv ((e ∘ fun z : Euc 2 => γ (z 0)) ∘ line) 0 = 0 := by
        rw [hconst, deriv_const]
      simpa [B, line, hzero] using hcomp.symm
    · rw [show B = 0 from fderiv_zero_of_not_differentiableAt hdiff]; simp
  have hker_pos : 1 ≤ Module.finrank ℝ (LinearMap.ker B.toLinearMap) := by
    have hne : (WithLp.toLp 2 ![(0 : ℝ), 1] : Euc 2) ≠ 0 := by
      intro h; have := congrArg (fun z : Euc 2 => z 1) h; norm_num at this
    have hmem : (WithLp.toLp 2 ![(0 : ℝ), 1] : Euc 2) ∈ LinearMap.ker B.toLinearMap := hB_e1
    have hsub : Submodule.span ℝ {(WithLp.toLp 2 ![(0 : ℝ), 1] : Euc 2)} ≤ LinearMap.ker B.toLinearMap :=
      Submodule.span_singleton_le_iff_mem _ _ |>.mpr hmem
    have h1 : Module.finrank ℝ (Submodule.span ℝ {(WithLp.toLp 2 ![(0 : ℝ), 1] : Euc 2)}) = 1 :=
      finrank_span_singleton hne
    exact h1 ▸ Submodule.finrank_mono hsub
  have hrB : Module.finrank ℝ (LinearMap.range B.toLinearMap) ≤ 1 := by
    have hnull := LinearMap.finrank_range_add_finrank_ker B.toLinearMap
    have h2 : Module.finrank ℝ (Euc 2) = 2 := finrank_euclideanSpace_fin
    omega
  have hrA : Module.finrank ℝ (LinearMap.range A.toLinearMap) ≤ 2 := by
    have hnull := LinearMap.finrank_range_add_finrank_ker A.toLinearMap
    have h2 : Module.finrank ℝ (Euc 2) = 2 := finrank_euclideanSpace_fin
    omega
  have hsup : Module.finrank ℝ ↥(LinearMap.range A.toLinearMap ⊔ LinearMap.range B.toLinearMap) ≤ 3 := by
    have hle := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A.toLinearMap) (LinearMap.range B.toLinearMap)
    omega
  have h4 : Module.finrank ℝ ↥(LinearMap.range A.toLinearMap ⊔ LinearMap.range B.toLinearMap) = 4 := by
    rw [htop, finrank_top, finrank_euclideanSpace_fin]
  omega

private lemma p6c1_c0_dist_lt
    {K : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    {ε_dist : ℝ} (hε_dist : 0 < ε_dist) :
    ∃ ε > 0, ∀ (x : ClosedD2) (v : Euc 2), ‖v‖ < ε →
      dist (D.extMap (euc2ProdToEuc4 (x.1, v))) (D.core x) < ε_dist := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hF_cont : Continuous (fun zv : ClosedD2 × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1, zv.2))) :=
    D.contMDiff_extMap.continuous.comp (contDiff_euc2ProdToEuc4.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  let K1 : Set (ClosedD2 × Euc 2) := Set.univ ×ˢ Metric.closedBall (0 : Euc 2) 1
  have hK1_cpt : IsCompact K1 := isCompact_univ.prod (isCompact_closedBall 0 1)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hK1_cpt.uniformContinuousOn_of_continuous hF_cont.continuousOn) ε_dist hε_dist
  refine ⟨min 1 δ, lt_min zero_lt_one hδ_pos, fun x v hv => ?_⟩
  have h1 : (x, v) ∈ K1 := ⟨trivial, mem_closedBall_zero_iff.mpr (lt_of_lt_of_le hv (min_le_left _ _)).le⟩
  have h0 : (x, (0 : Euc 2)) ∈ K1 := ⟨trivial, mem_closedBall_self zero_le_one⟩
  have hd : dist (x, v) (x, (0 : Euc 2)) < δ := by
    rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg v)]
    exact lt_of_lt_of_le hv (min_le_right _ _)
  simpa [swarmW13_disc_extMap_core D x] using hδ (x, v) h1 (x, 0) h0 hd

private lemma p6c1_no_triple_c0
    {K : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    (hD_no_triple : ∀ x₁ x₂ x₃ : ClosedD2, x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      D.core x₁ = D.core x₂ → D.core x₁ ≠ D.core x₃)
    {δ_inj : ℝ} (hδinj_pos : 0 < δ_inj) :
    ∃ ε > 0, ∀ (x₁ x₂ x₃ : ClosedD2),
      δ_inj ≤ ‖(x₁ : Euc 2) - x₂.1‖ → δ_inj ≤ ‖(x₁ : Euc 2) - x₃.1‖ → δ_inj ≤ ‖(x₂ : Euc 2) - x₃.1‖ →
      ∀ v₁ v₂ v₃ : Euc 2, ‖v₁‖ < ε → ‖v₂‖ < ε → ‖v₃‖ < ε →
        ¬ (D.extMap (euc2ProdToEuc4 (x₁.1, v₁)) = D.extMap (euc2ProdToEuc4 (x₂.1, v₂)) ∧
           D.extMap (euc2ProdToEuc4 (x₁.1, v₁)) = D.extMap (euc2ProdToEuc4 (x₃.1, v₃))) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let K_tri : Set (ClosedD2 × ClosedD2 × ClosedD2) :=
    {t | δ_inj ≤ ‖(t.1 : Euc 2) - t.2.1.1‖ ∧ δ_inj ≤ ‖(t.1 : Euc 2) - t.2.2.1‖ ∧ δ_inj ≤ ‖(t.2.1 : Euc 2) - t.2.2.1‖}
  have hKtri_cpt : IsCompact K_tri :=
    ((isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).norm)).inter
     ((isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).norm)).inter
      (isClosed_le continuous_const (((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).sub
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).norm)))).isCompact
  by_cases hne : K_tri.Nonempty
  swap
  · exact ⟨1, zero_lt_one, fun x₁ x₂ x₃ h12 h13 h23 _ _ _ _ _ _ _ => hne ⟨(x₁, x₂, x₃), h12, h13, h23⟩⟩
  let f : ClosedD2 × ClosedD2 × ClosedD2 → ℝ := fun t =>
    max (dist (D.core t.1) (D.core t.2.1)) (dist (D.core t.1) (D.core t.2.2))
  have hf_cont : Continuous f :=
    (continuous_dist.comp ((D.core.continuous.comp continuous_fst).prodMk
      (D.core.continuous.comp (continuous_fst.comp continuous_snd)))).max
    (continuous_dist.comp ((D.core.continuous.comp continuous_fst).prodMk
      (D.core.continuous.comp (continuous_snd.comp continuous_snd))))
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := hKtri_cpt.exists_isMinOn hne hf_cont.continuousOn
  have hδ0_pos : 0 < f t₀ := by
    by_contra hle; push Not at hle
    have h1 : dist (D.core t₀.1) (D.core t₀.2.1) = 0 :=
      le_antisymm ((le_max_left _ _).trans hle) dist_nonneg
    have h2 : dist (D.core t₀.1) (D.core t₀.2.2) = 0 :=
      le_antisymm ((le_max_right _ _).trans hle) dist_nonneg
    have hne12 : t₀.1 ≠ t₀.2.1 := fun h => by have := ht₀_mem.1; rw [h, sub_self, norm_zero] at this; linarith
    have hne13 : t₀.1 ≠ t₀.2.2 := fun h => by have := ht₀_mem.2.1; rw [h, sub_self, norm_zero] at this; linarith
    have hne23 : t₀.2.1 ≠ t₀.2.2 := fun h => by have := ht₀_mem.2.2; rw [h, sub_self, norm_zero] at this; linarith
    exact hD_no_triple t₀.1 t₀.2.1 t₀.2.2 hne12 hne13 hne23 (dist_eq_zero.mp h1) (dist_eq_zero.mp h2)
  obtain ⟨ε, hε_pos, hε⟩ := p6c1_c0_dist_lt D (half_pos hδ0_pos)
  refine ⟨ε, hε_pos, fun x₁ x₂ x₃ h12 h13 h23 v₁ v₂ v₃ hv₁ hv₂ hv₃ ⟨hEq12, hEq13⟩ => ?_⟩
  have hle : f t₀ ≤ f (x₁, x₂, x₃) := ht₀_min ⟨h12, h13, h23⟩
  have hd12 : dist (D.core x₁) (D.core x₂) < f t₀ := by
    calc dist (D.core x₁) (D.core x₂)
        ≤ dist (D.core x₁) (D.extMap (euc2ProdToEuc4 (x₁.1, v₁))) +
          dist (D.extMap (euc2ProdToEuc4 (x₁.1, v₁))) (D.core x₂) := dist_triangle _ _ _
      _ = dist (D.extMap (euc2ProdToEuc4 (x₁.1, v₁))) (D.core x₁) +
          dist (D.extMap (euc2ProdToEuc4 (x₂.1, v₂))) (D.core x₂) := by rw [dist_comm, hEq12]
      _ < f t₀ / 2 + f t₀ / 2 := add_lt_add (hε x₁ v₁ hv₁) (hε x₂ v₂ hv₂)
      _ = f t₀ := add_halves _
  have hd13 : dist (D.core x₁) (D.core x₃) < f t₀ := by
    calc dist (D.core x₁) (D.core x₃)
        ≤ dist (D.core x₁) (D.extMap (euc2ProdToEuc4 (x₁.1, v₁))) +
          dist (D.extMap (euc2ProdToEuc4 (x₁.1, v₁))) (D.core x₃) := dist_triangle _ _ _
      _ = dist (D.extMap (euc2ProdToEuc4 (x₁.1, v₁))) (D.core x₁) +
          dist (D.extMap (euc2ProdToEuc4 (x₃.1, v₃))) (D.core x₃) := by rw [dist_comm, hEq13]
      _ < f t₀ / 2 + f t₀ / 2 := add_lt_add (hε x₁ v₁ hv₁) (hε x₃ v₃ hv₃)
      _ = f t₀ := add_halves _
  exact not_lt_of_ge hle (max_lt hd12 hd13)

private lemma p6c1_no_selfE_c0
    {K KE : Set M} {b : FramedDiskBoundary M K} {bE : FramedDiskBoundary M KE}
    (D : CInfFramedDisc b) (Ej : CInfFramedDisc bE)
    (hD_no_selfE : ∀ (x₁ x₂ y : ClosedD2), x₁ ≠ x₂ → D.core x₁ = D.core x₂ → D.core x₁ ≠ Ej.core y)
    {δ_inj : ℝ} (hδinj_pos : 0 < δ_inj) :
    ∃ ε > 0, ∀ (x₁ x₂ y : ClosedD2), δ_inj ≤ ‖(x₁ : Euc 2) - x₂.1‖ →
      ∀ v₁ v₂ : Euc 2, ‖v₁‖ < ε → ‖v₂‖ < ε →
        ¬ (D.extMap (euc2ProdToEuc4 (x₁.1, v₁)) = D.extMap (euc2ProdToEuc4 (x₂.1, v₂)) ∧
           D.extMap (euc2ProdToEuc4 (x₁.1, v₁)) = Ej.core y) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let K_sE : Set (ClosedD2 × ClosedD2 × ClosedD2) := {t | δ_inj ≤ ‖(t.1 : Euc 2) - t.2.1.1‖}
  have hKsE_cpt : IsCompact K_sE :=
    (isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).norm)).isCompact
  by_cases hne : K_sE.Nonempty
  swap
  · exact ⟨1, zero_lt_one, fun x₁ x₂ y hsep _ _ _ _ _ => hne ⟨(x₁, x₂, y), hsep⟩⟩
  let f : ClosedD2 × ClosedD2 × ClosedD2 → ℝ := fun t =>
    max (dist (D.core t.1) (D.core t.2.1)) (dist (D.core t.1) (Ej.core t.2.2))
  have hf_cont : Continuous f :=
    (continuous_dist.comp ((D.core.continuous.comp continuous_fst).prodMk
      (D.core.continuous.comp (continuous_fst.comp continuous_snd)))).max
    (continuous_dist.comp ((D.core.continuous.comp continuous_fst).prodMk
      (Ej.core.continuous.comp (continuous_snd.comp continuous_snd))))
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := hKsE_cpt.exists_isMinOn hne hf_cont.continuousOn
  have hδ0_pos : 0 < f t₀ := by
    by_contra hle; push Not at hle
    have h1 : dist (D.core t₀.1) (D.core t₀.2.1) = 0 :=
      le_antisymm ((le_max_left _ _).trans hle) dist_nonneg
    have h2 : dist (D.core t₀.1) (Ej.core t₀.2.2) = 0 :=
      le_antisymm ((le_max_right _ _).trans hle) dist_nonneg
    have hne12 : t₀.1 ≠ t₀.2.1 := fun h => by have : δ_inj ≤ ‖t₀.1.1 - t₀.2.1.1‖ := ht₀_mem; rw [h, sub_self, norm_zero] at this; linarith
    exact hD_no_selfE t₀.1 t₀.2.1 t₀.2.2 hne12 (dist_eq_zero.mp h1) (dist_eq_zero.mp h2)
  obtain ⟨ε, hε_pos, hε⟩ := p6c1_c0_dist_lt D (half_pos hδ0_pos)
  refine ⟨ε, hε_pos, fun x₁ x₂ y hsep v₁ v₂ hv₁ hv₂ ⟨hEq12, hEqE⟩ => ?_⟩
  have hle : f t₀ ≤ f (x₁, x₂, y) := ht₀_min hsep
  have hd12 : dist (D.core x₁) (D.core x₂) < f t₀ := by
    calc dist (D.core x₁) (D.core x₂)
        ≤ dist (D.core x₁) (D.extMap (euc2ProdToEuc4 (x₁.1, v₁))) +
          dist (D.extMap (euc2ProdToEuc4 (x₁.1, v₁))) (D.core x₂) := dist_triangle _ _ _
      _ = dist (D.extMap (euc2ProdToEuc4 (x₁.1, v₁))) (D.core x₁) +
          dist (D.extMap (euc2ProdToEuc4 (x₂.1, v₂))) (D.core x₂) := by rw [dist_comm, hEq12]
      _ < f t₀ / 2 + f t₀ / 2 := add_lt_add (hε x₁ v₁ hv₁) (hε x₂ v₂ hv₂)
      _ = f t₀ := add_halves _
  have hd1E : dist (D.core x₁) (Ej.core y) < f t₀ := by
    rw [← hEqE, dist_comm]; exact (hε x₁ v₁ hv₁).trans (half_lt_self hδ0_pos)
  exact not_lt_of_ge hle (max_lt hd12 hd1E)

set_option maxHeartbeats 1600000 in
/-- **1D Smooth-Curve Avoidance Cutoff Collar-Shear Engine (`swarmW09C_cutoff_avoid_curves`)**:
Given a regular, self-transverse, `E`-transverse, triple-point-free framed disc `D` already
avoiding `Z_avoid`, `ClosedAvoidAll`, `ClosedAvoidInt`, and `W₀`-band, plus finitely many
smooth 1D curves `γ j : ℝ → M` (on `Icc 0 1`) disjoint from `D.core '' (K_prot ∪ {R ≤ ‖x‖})`,
performs ONE cutoff collar-shear perturbation freezing open `U_fix ⊇ K_prot` and `{R ≤ ‖p.1‖}`
to make `Set.range D'.core` COMPLETELY DISJOINT from `⋃ j, γ j '' Set.Icc 0 1` while preserving
ALL regularity, transversality, triple-point freedom, clearances, and `ε_dist` proximity! -/
theorem swarmW09C_cutoff_avoid_curves
    (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K}
    {mE mC : ℕ} {KE : Fin mE → Set M} {bE : ∀ j : Fin mE, FramedDiskBoundary M (KE j)}
    (E : ∀ j : Fin mE, CInfFramedDisc (bE j))
    (γ : Fin mC → ℝ → M)
    (hγ_sm : ∀ j, ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ (γ j) (Set.Ioo (-(1 / 2 : ℝ)) (3 / 2)))
    {Z_avoid : Set M} (hZ_fin : Z_avoid.Finite)
    (W₀ D : CInfFramedDisc b)
    {R : ℝ} (hR_pos : 0 < R) (hR_le : R ≤ 1)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hD_band_eq : ∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → D.framing p = W₀.framing p)
    (hD_band_avoid : ∀ x : ClosedD2, ‖(x : Euc 2)‖ < R →
      D.core x ∉ W₀.framing '' {q : StandardHandle | R ≤ ‖(q.1 : Euc 2)‖})
    (hW0_self_band : ∀ x y : ClosedD2, x ≠ y → W₀.core x = W₀.core y →
      ‖(x : Euc 2)‖ < R ∧ ‖(y : Euc 2)‖ < R)
    (hD_self_central : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R)
    (hD_E_central : ∀ (j : Fin mE) (x y : ClosedD2), D.core x = (E j).core y → ‖x.1‖ < R ∧ ‖y.1‖ < 1)
    (hD_core_bdy_E : ∀ j : Fin mE, Disjoint (Set.range D.core) (Set.range (bE j).map))
    (hD_self_tr : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) x.1 y.1 ≠ 0)
    (hD_E_tr : ∀ (j : Fin mE) (x y : ClosedD2), D.core x = (E j).core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D (E j)) x.1 y.1 ≠ 0)
    (hD_Z : Disjoint (Set.range D.core) Z_avoid)
    (hD_no_triple : ∀ x₁ x₂ x₃ : ClosedD2, x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      D.core x₁ = D.core x₂ → D.core x₁ ≠ D.core x₃)
    (hD_no_selfE : ∀ (j : Fin mE) (x₁ x₂ y : ClosedD2), x₁ ≠ x₂ →
      D.core x₁ = D.core x₂ → D.core x₁ ≠ (E j).core y)
    {ClosedAvoidAll ClosedAvoidInt ClosedAvoidOut : Set M}
    (hClAll_cl : IsClosed ClosedAvoidAll) (hClAll_av : ∀ x : ClosedD2, D.core x ∉ ClosedAvoidAll)
    (hClInt_cl : IsClosed ClosedAvoidInt)
    (hClInt_av : ∀ x : ClosedD2, ‖x.1‖ < R → D.core x ∉ ClosedAvoidInt)
    (hClOut_cl : IsClosed ClosedAvoidOut)
    {K_prot : Set (Euc 2)} (hKprot_cpt : IsCompact K_prot)
    (hClOut_prot : ∀ x : ClosedD2, D.core x ∈ ClosedAvoidOut → x.1 ∈ K_prot)
    (hKprot_av_C : ∀ (j : Fin mC) (x : ClosedD2) (t : ℝ), x.1 ∈ K_prot → t ∈ Set.Icc (0 : ℝ) 1 → D.core x ≠ γ j t)
    (hBand_av_C : ∀ (j : Fin mC) (x : ClosedD2) (t : ℝ), R ≤ ‖(x : Euc 2)‖ → t ∈ Set.Icc (0 : ℝ) 1 → D.core x ≠ γ j t)
    {ε_dist : ℝ} (hε_dist : 0 < ε_dist) :
    ∃ (U_fix : Set (Euc 2)) (D' : CInfFramedDisc b),
      IsOpen U_fix ∧ K_prot ⊆ U_fix ∧
      Set.range D'.framing ⊆ Set.range D.framing ∧
      (∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → D'.framing p = D.framing p) ∧
      (∀ x : ClosedD2, ‖(x : Euc 2)‖ < R →
        D'.core x ∉ W₀.framing '' {q : StandardHandle | R ≤ ‖(q.1 : Euc 2)‖}) ∧
      (∀ u ∈ U_fix, discCoreMap4D D' u = discCoreMap4D D u) ∧
      (∀ x : ClosedD2, D'.core x ∈ ClosedAvoidOut → x.1 ∈ U_fix ∧ D'.core x = D.core x) ∧
      (∀ x : ClosedD2, dist (D'.core x) (D.core x) < ε_dist) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
      (∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R) ∧
      (∀ (j : Fin mE) (x y : ClosedD2), D'.core x = (E j).core y → ‖x.1‖ < R ∧ ‖y.1‖ < 1) ∧
      (∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y →
        manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') x.1 y.1 ≠ 0) ∧
      (∀ (j : Fin mE) (x y : ClosedD2), D'.core x = (E j).core y →
        manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D (E j)) x.1 y.1 ≠ 0) ∧
      Disjoint (Set.range D'.core) Z_avoid ∧
      (∀ x : ClosedD2, D'.core x ∉ ClosedAvoidAll) ∧
      (∀ x : ClosedD2, ‖x.1‖ < R → D'.core x ∉ ClosedAvoidInt) ∧
      (∀ x₁ x₂ x₃ : ClosedD2, x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
        D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ D'.core x₃) ∧
      (∀ (j : Fin mE) (x₁ x₂ y : ClosedD2), x₁ ≠ x₂ →
        D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ (E j).core y) ∧
      (∀ (j : Fin mC) (x : ClosedD2) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → D'.core x ≠ γ j t) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hAtt_cpt : CompactSpace attachingRegion := swarmW13_compactSpace_attachingRegion
  -- 1. Compact curve union `C_img` and compact hit locus `K_hit ⊆ ball 0 R \ K_prot`:
  have hγ_contOn : ∀ j : Fin mC, ContinuousOn (γ j) (Set.Icc (0 : ℝ) 1) := fun j =>
    (hγ_sm j).continuousOn.mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let C_img : Set M := ⋃ j : Fin mC, γ j '' Set.Icc (0 : ℝ) 1
  have hC_cpt : IsCompact C_img := isCompact_iUnion fun j => isCompact_Icc.image_of_continuousOn (hγ_contOn j)
  let K_hit : Set (Euc 2) := Subtype.val '' (D.core ⁻¹' C_img)
  have hKhit_cpt : IsCompact K_hit := (hC_cpt.isClosed.preimage D.core.continuous).isCompact.image continuous_subtype_val
  -- Quick exit if `K_hit = ∅`:
  by_cases hne_hit : K_hit.Nonempty
  swap
  · refine ⟨Set.univ, D, isOpen_univ, Set.subset_univ _, Set.Subset.rfl, fun _ _ => rfl, hD_band_avoid,
      fun _ _ => rfl, fun x _ => ⟨trivial, rfl⟩, fun x => by simpa using hε_dist, hD_bij,
      hD_self_central, hD_E_central, hD_self_tr, hD_E_tr, hD_Z, hClAll_av, hClInt_av,
      hD_no_triple, hD_no_selfE, fun j x t ht hEq => hne_hit ⟨x.1, ⟨x, Set.mem_iUnion.mpr ⟨j, t, ht, hEq.symm⟩, rfl⟩⟩⟩
  -- 2. Separate `K_hit` from `K_prot` and `{R ≤ ‖u‖}` via `swarmW13_exists_compact_cutoff` + `discInteriorBump`:
  have hKhit_sub_R : ∀ u ∈ K_hit, ‖u‖ < R := by
    rintro _ ⟨x, hx, rfl⟩
    by_contra hge; push Not at hge
    obtain ⟨j, t, ht, hEq⟩ := Set.mem_iUnion.mp hx
    exact hBand_av_C j x t hge ht hEq.symm
  have hKhit_disj_prot : Disjoint K_hit K_prot := by
    rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hprot
    obtain ⟨j, t, ht, hEq⟩ := Set.mem_iUnion.mp hx
    exact hKprot_av_C j x t hprot ht hEq.symm
  obtain ⟨u_max, hu_max_mem, hu_max_ge⟩ := hKhit_cpt.exists_isMaxOn hne_hit continuous_norm.continuousOn
  let r₁ : ℝ := (‖u_max‖ + R) / 2
  let r₂ : ℝ := (r₁ + R) / 2
  have hr₁_pos : 0 < r₁ := by dsimp only [r₁]; linarith [norm_nonneg u_max, hKhit_sub_R u_max hu_max_mem]
  have hr₁_lt_r₂ : r₁ < r₂ := by dsimp only [r₁, r₂]; linarith [hKhit_sub_R u_max hu_max_mem]
  have hr₂_lt_R : r₂ < R := by dsimp only [r₁, r₂]; linarith [hKhit_sub_R u_max hu_max_mem]
  have hKhit_in_r1 : K_hit ⊆ Metric.ball (0 : Euc 2) r₁ := fun u hu => by
    rw [mem_ball_zero_iff]; have hle : ‖u‖ ≤ ‖u_max‖ := hu_max_ge hu; dsimp only [r₁]; linarith [hKhit_sub_R u_max hu_max_mem]
  obtain ⟨U_fix, K_cut, χ, B_χ, hUfix_open, hKprot_sub, hKcut_cpt, hUfix_sub_Kcut, hKcut_sub,
      hχ_cd, hχ_Icc, hχ_zero, hχ_one, hBχ_pos, hBχ_le⟩ :=
    swarmW13_exists_compact_cutoff hKprot_cpt hKhit_cpt.isClosed.isOpen_compl hKhit_disj_prot.subset_compl_left
  let β : Euc 2 → ℝ := fun u => χ u * discInteriorBump r₁ r₂ u
  have hβ_cd : ContDiff ℝ ∞ β := hχ_cd.mul (discInteriorBump_contDiff r₁ r₂)
  have hβ_Icc : ∀ u : Euc 2, 0 ≤ β u ∧ β u ≤ 1 := fun u => by
    have h1 := hχ_Icc u; have h2 := discInteriorBump_mem_Icc r₁ r₂ u
    exact ⟨mul_nonneg h1.1 h2.1, (mul_le_of_le_one_left h2.1 h1.2).trans h2.2⟩
  have hβ_zero_Ufix : ∀ u ∈ U_fix, β u = 0 := fun u hu => by simp [β, hχ_zero u hu]
  have hβ_zero_out : ∀ u : Euc 2, r₂ < ‖u‖ → β u = 0 := fun u hu => by
    simp [β, discInteriorBump_zero_of_ge hr₁_pos hr₁_lt_r₂ hu.le]
  obtain ⟨B_d, hBd_pos, hBd_le⟩ := discInteriorBump_fderiv_bounded hr₁_pos hr₁_lt_r₂
  let B_β : ℝ := B_χ + B_d + 1
  have hBβ_pos : 0 < B_β := by dsimp only [B_β]; linarith
  have hBβ_le : ∀ u : Euc 2, ‖fderiv ℝ β u‖ ≤ B_β := fun u => by
    have h1 := (hχ_cd.differentiable (by simp) u).hasFDerivAt
    have h2 := ((discInteriorBump_contDiff r₁ r₂).differentiable (by simp) u).hasFDerivAt
    have hfd := (h1.mul h2).fderiv
    have hχb := hχ_Icc u; have hdb := discInteriorBump_mem_Icc r₁ r₂ u
    change ‖fderiv ℝ (χ * discInteriorBump r₁ r₂) u‖ ≤ B_β
    rw [hfd]
    calc ‖χ u • fderiv ℝ (discInteriorBump r₁ r₂) u + discInteriorBump r₁ r₂ u • fderiv ℝ χ u‖
        ≤ ‖χ u • fderiv ℝ (discInteriorBump r₁ r₂) u‖ + ‖discInteriorBump r₁ r₂ u • fderiv ℝ χ u‖ := norm_add_le _ _
      _ = |χ u| * ‖fderiv ℝ (discInteriorBump r₁ r₂) u‖ + |discInteriorBump r₁ r₂ u| * ‖fderiv ℝ χ u‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 1 * B_d + 1 * B_χ := by
          rw [abs_of_nonneg hχb.1, abs_of_nonneg hdb.1]
          exact add_le_add (mul_le_mul hχb.2 (hBd_le u) (norm_nonneg _) zero_le_one)
            (mul_le_mul hdb.2 (hBχ_le u) (norm_nonneg _) zero_le_one)
      _ ≤ B_β := by dsimp only [B_β]; linarith
  -- Compact region `K₀ := (Metric.closedBall 0 r₁) \ interior K_cut`? Better: pick `K₀ := ClosedD2 ∩ (closedBall 0 r₁) \ U_sep`!
  -- Actually `K_hit ⊆ K_cutᶜ ∩ ball 0 r₁` which is OPEN! Shrink `K_hit` to a compact subset `K₀` inside `K_cutᶜ ∩ closedBall 0 r₁`?
  -- Even simpler: `K₀ := (Metric.closedBall 0 r₁) ∩ (Metric.thickening δ_sep K_cut)ᶜ` where `δ_sep > 0` keeps `K_hit ⊆ interior K₀`!
  have hKhit_in_open : K_hit ⊆ K_cutᶜ ∩ Metric.ball (0 : Euc 2) r₁ := fun u hu =>
    ⟨fun hKc => hKcut_sub hKc hu, hKhit_in_r1 hu⟩
  have hK0_ex : ∃ K₀ : Set (Euc 2), IsCompact K₀ ∧ K_hit ⊆ interior K₀ ∧ K₀ ⊆ K_cutᶜ ∩ Metric.closedBall (0 : Euc 2) r₁ := by
    have hcov : ∀ u ∈ K_hit, ∃ ρ > 0, Metric.closedBall u ρ ⊆ K_cutᶜ ∩ Metric.ball (0 : Euc 2) r₁ := fun u hu => by
      obtain ⟨ρ₀, hρ₀, hsub⟩ := Metric.isOpen_iff.mp (hKcut_cpt.isClosed.isOpen_compl.inter Metric.isOpen_ball) u (hKhit_in_open hu)
      exact ⟨ρ₀ / 2, half_pos hρ₀, (Metric.closedBall_subset_ball (by linarith)).trans hsub⟩
    choose ρ hρ_pos hρ_sub using fun u : K_hit => hcov u.1 u.2
    obtain ⟨s, hs⟩ := hKhit_cpt.elim_finite_subcover (fun u : K_hit => Metric.ball u.1 (ρ u))
      (fun _ => Metric.isOpen_ball) (fun u hu => Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (hρ_pos ⟨u, hu⟩)⟩)
    refine ⟨⋃ u ∈ s, Metric.closedBall u.1 (ρ u), s.isCompact_biUnion fun _ _ => isCompact_closedBall _ _, ?_, ?_⟩
    · intro u hu
      obtain ⟨v, hvs, huv⟩ := Set.mem_iUnion₂.mp (hs hu)
      exact interior_mono (Set.subset_biUnion_of_mem hvs)
        (Metric.isOpen_ball.subset_interior_iff.mpr Metric.ball_subset_closedBall huv)
    · exact Set.iUnion₂_subset fun v _ => (hρ_sub v).trans (Set.inter_subset_inter_right _ Metric.ball_subset_closedBall)
  obtain ⟨K₀, hK₀_cpt, hKhit_intK₀, hK₀_sub⟩ := hK0_ex
  have hβ_one_K₀ : ∀ u ∈ K₀, β u = 1 := fun u hu => by
    have h1 : χ u = 1 := hχ_one u (hK₀_sub hu).1
    have h2 : discInteriorBump r₁ r₂ u = 1 :=
      discInteriorBump_one_of_le hr₁_pos hr₁_lt_r₂ (mem_closedBall_zero_iff.mp (hK₀_sub hu).2)
    simp [β, h1, h2]
  -- 3. Collect all `C⁰` and `C¹` stability tolerances on `D`:
  have hF_cont : Continuous (fun zv : ClosedD2 × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1, zv.2))) :=
    D.contMDiff_extMap.continuous.comp (contDiff_euc2ProdToEuc4.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  -- (a) Avoid `C_img` outside `interior K₀`:
  let K_outC : Set ClosedD2 := {x : ClosedD2 | x.1 ∉ interior K₀}
  have hKoutC_cpt : IsCompact K_outC := (isOpen_interior.isClosed_compl.preimage continuous_subtype_val).isCompact
  have : CompactSpace K_outC := isCompact_iff_compactSpace.mp hKoutC_cpt
  obtain ⟨ε_outC, hεoutC_pos, hεoutC⟩ := swarmW13_c0_avoid_closed
    (F := fun zv : K_outC × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1.1, zv.2)))
    (hF_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    hC_cpt.isClosed fun x hmem => by
      rw [swarmW13_disc_extMap_core D x.1] at hmem
      exact x.2 (hKhit_intK₀ ⟨x.1, hmem, rfl⟩)
  -- (b) `ε_dist`, `ClosedAvoidAll`, `ClosedAvoidInt`, `ClosedAvoidOut`, `Z_avoid`, `W₀`-band:
  obtain ⟨ε_dist_φ, hεdist_pos, hεdist⟩ := p6c1_c0_dist_lt D hε_dist
  obtain ⟨ε_all, hεall_pos, hεall⟩ := swarmW13_c0_avoid_closed hF_cont hClAll_cl
    fun x => by rw [swarmW13_disc_extMap_core D x]; exact hClAll_av x
  obtain ⟨ε_Z, hεZ_pos, hεZ⟩ := swarmW13_c0_avoid_closed hF_cont hZ_fin.isClosed
    fun x => by rw [swarmW13_disc_extMap_core D x]; exact Set.disjoint_left.mp hD_Z ⟨x, rfl⟩
  let K_r2 : Set ClosedD2 := {x : ClosedD2 | ‖(x : Euc 2)‖ ≤ r₂}
  have hKr2_cpt : IsCompact K_r2 := (isClosed_le continuous_subtype_val.norm continuous_const).isCompact
  have : CompactSpace K_r2 := isCompact_iff_compactSpace.mp hKr2_cpt
  obtain ⟨ε_int, hεint_pos, hεint⟩ := swarmW13_c0_avoid_closed
    (F := fun zv : K_r2 × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1.1, zv.2)))
    (hF_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    hClInt_cl fun x => by
      rw [swarmW13_disc_extMap_core D x.1]
      exact hClInt_av x.1 (lt_of_le_of_lt x.2 hr₂_lt_R)
  let K_outU : Set ClosedD2 := {x : ClosedD2 | x.1 ∉ U_fix}
  have hKoutU_cpt : IsCompact K_outU := (hUfix_open.isClosed_compl.preimage continuous_subtype_val).isCompact
  have : CompactSpace K_outU := isCompact_iff_compactSpace.mp hKoutU_cpt
  obtain ⟨ε_outU, hεoutU_pos, hεoutU⟩ := swarmW13_c0_avoid_closed
    (F := fun zv : K_outU × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1.1, zv.2)))
    (hF_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    hClOut_cl fun x hmem => by
      rw [swarmW13_disc_extMap_core D x.1] at hmem
      exact x.2 (hKprot_sub (hClOut_prot x.1 hmem))
  have hBand_cl : IsClosed (W₀.framing '' {q : StandardHandle | R ≤ ‖(q.1 : Euc 2)‖}) := by
    have : CompactSpace StandardHandle := instCompactSpaceProd
    have hcl : IsCompact {q : StandardHandle | R ≤ ‖(q.1 : Euc 2)‖} :=
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
    exact (hcl.image W₀.framing.continuous).isClosed
  obtain ⟨ε_band, hεband_pos, hεband⟩ := swarmW13_c0_avoid_closed
    (F := fun zv : K_r2 × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1.1, zv.2)))
    (hF_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    hBand_cl fun x => by
      rw [swarmW13_disc_extMap_core D x.1]
      exact hD_band_avoid x.1 (lt_of_le_of_lt x.2 hr₂_lt_R)
  -- (c) `C¹` stability of self-transversality, `E j`-transversality, boundary avoidance, and triple-point / `(self-dp) ∩ E j` freedom!
  obtain ⟨hDP_fin, ε_self, hεself_pos, hstab_self⟩ :=
    disc_pert_transverse_stability_self orient orient.chartSign_locallyConstant D hD_bij
      (fun x y hne hEq => ⟨(hD_self_central x y hne hEq).1.trans_le hR_le, (hD_self_central x y hne hEq).2.trans_le hR_le⟩)
      hD_self_tr
  have hE_stab_ex : ∀ j : Fin mE, ∃ ε > 0,
      (∀ (x : ClosedD2) (v : Euc 2), ‖v‖ < ε → D.extMap (euc2ProdToEuc4 (x.1, v)) ∉ Set.range (bE j).map) ∧
      (∀ {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀1 : r₀ < 1) (φ : Euc 2 → Euc 2) (hφ : ContDiff ℝ ∞ φ)
        (hsupp : ∀ u, r₀ < ‖u‖ → φ u = 0) (hbd : ∀ u, ‖φ u‖ ≤ 1 / 4),
        (∀ u, ‖φ u‖ < ε ∧ ‖fderiv ℝ φ u‖ < ε) →
        let D' := normalShearDisc D hr₀ hr₀1 φ hφ hsupp hbd hD_bij
        ∃ e : {p : ClosedD2 × ClosedD2 | D.core p.1 = (E j).core p.2} ≃
            {p : ClosedD2 × ClosedD2 | D'.core p.1 = (E j).core p.2},
          ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D (E j)) (e p).1.1.1 (e p).1.2.1 =
            manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D (E j)) p.1.1.1 p.1.2.1) ∧
      {p : ClosedD2 × ClosedD2 | D.core p.1 = (E j).core p.2}.Finite := fun j => by
    have hbE_cl : IsClosed (Set.range (bE j).map) := (isCompact_range (bE j).isEmbedding.continuous).isClosed
    obtain ⟨ε₁, hε₁, h1⟩ := swarmW13_c0_avoid_closed hF_cont hbE_cl fun x => by
      rw [swarmW13_disc_extMap_core D x]; exact Set.disjoint_left.mp (hD_core_bdy_E j) ⟨x, rfl⟩
    let bDe : FramedDiskBoundary M (∅ : Set M) :=
      { map := b.map, isEmbedding := b.isEmbedding, disjoint_obstacle := Set.disjoint_empty _ }
    let De : CInfFramedDisc bDe :=
      { framing := D.framing, agrees_boundary := D.agrees_boundary, disjoint_K := Set.disjoint_empty _,
        locally_injective := D.locally_injective, extMap := D.extMap,
        contMDiff_extMap := D.contMDiff_extMap, extMap_eq := D.extMap_eq }
    let bEe : FramedDiskBoundary M (∅ : Set M) :=
      { map := (bE j).map, isEmbedding := (bE j).isEmbedding, disjoint_obstacle := Set.disjoint_empty _ }
    let Ee : CInfFramedDisc bEe :=
      { framing := (E j).framing, agrees_boundary := (E j).agrees_boundary, disjoint_K := Set.disjoint_empty _,
        locally_injective := (E j).locally_injective, extMap := (E j).extMap,
        contMDiff_extMap := (E j).contMDiff_extMap, extMap_eq := (E j).extMap_eq }
    obtain ⟨hfin, ε₂, hε₂, hst⟩ := disc_pert_transverse_stability_disc orient orient.chartSign_locallyConstant
      De hD_bij Ee (fun x y hEq => ⟨(hD_E_central j x y hEq).1.trans_le hR_le, (hD_E_central j x y hEq).2⟩) (hD_E_tr j)
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun x v hv => h1 x v (lt_of_lt_of_le hv (min_le_left _ _)),
      fun hr₀ hr₀1 φ hφ hsupp hbd hsm => ?_, hfin⟩
    obtain ⟨e, he⟩ := hst hr₀ hr₀1 φ hφ hsupp hbd fun u _ =>
      ⟨lt_of_lt_of_le (hsm u).1 (min_le_right _ _), lt_of_lt_of_le (hsm u).2 (min_le_right _ _)⟩
    exact ⟨e, he⟩
  choose ε_E hεE_pos hεE_bdy hεE_stab hE_fin using hE_stab_ex
  obtain ⟨hεE_all_pos, _, hεE_all_le⟩ := swarmW13_finset_fold_min (1 : ℝ) ε_E zero_lt_one hεE_pos
  -- (d) Compact separation preserving NO triple self-hits and NO `(self-dp) ∩ E j`!
  obtain ⟨δ_inj, hδinj_pos, ε_inj, hεinj_pos, hinj⟩ := disc_uniform_local_inj D hD_bij
  obtain ⟨ε_tri, hεtri_pos, hεtri⟩ := p6c1_no_triple_c0 D hD_no_triple hδinj_pos
  choose ε_sE hεsE_pos hεsE using fun j : Fin mE => p6c1_no_selfE_c0 D (E j) (hD_no_selfE j) hδinj_pos
  obtain ⟨hεsE_all_pos, _, hεsE_all_le⟩ := swarmW13_finset_fold_min (1 : ℝ) ε_sE zero_lt_one hεsE_pos
  -- Combine all tolerances (opaque existential to keep kernel `whnf` fast!):
  obtain ⟨ε_lim, hεlim_pos, hle_outC, hle_dist, hle_all, hle_Z, hle_int, hle_outU, hle_band, hle_q4,
      hle_self, hle_inj, hle_Eall, hle_tri, hle_sEall⟩ :
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε_outC ∧ ε ≤ ε_dist_φ ∧ ε ≤ ε_all ∧ ε ≤ ε_Z ∧ ε ≤ ε_int ∧ ε ≤ ε_outU ∧
        ε ≤ ε_band ∧ ε ≤ 1 / 4 ∧ ε ≤ ε_self ∧ ε ≤ ε_inj ∧
        ε ≤ Finset.univ.fold min (1 : ℝ) ε_E ∧ ε ≤ ε_tri ∧ ε ≤ Finset.univ.fold min (1 : ℝ) ε_sE :=
    ⟨min (min (min ε_outC ε_dist_φ) (min ε_all ε_Z))
      (min (min (min ε_int ε_outU) (min ε_band (1 / 4)))
        (min (min ε_self ε_inj) (min (Finset.univ.fold min (1 : ℝ) ε_E) (min ε_tri (Finset.univ.fold min (1 : ℝ) ε_sE))))),
      lt_min (lt_min (lt_min hεoutC_pos hεdist_pos) (lt_min hεall_pos hεZ_pos))
        (lt_min (lt_min (lt_min hεint_pos hεoutU_pos) (lt_min hεband_pos (by norm_num)))
          (lt_min (lt_min hεself_pos hεinj_pos) (lt_min hεE_all_pos (lt_min hεtri_pos hεsE_all_pos)))),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
      (min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))),
      (min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      (min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))⟩
  let η : ℝ := min ε_lim (ε_lim / (B_β + 1))
  have hη_pos : 0 < η := lt_min hεlim_pos (div_pos hεlim_pos (by linarith))
  -- 4. Apply ONE call to `exists_small_normal_shift_transverse_and_avoiding` with rank-≤1 degenerate curve lifts!
  let V_c : Set (Euc 2) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ⁻¹' Set.Ioo (-(1 / 2 : ℝ)) (3 / 2)
  have hVc_open : IsOpen V_c := isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  let surfC : Fin mC → Euc 2 → M := fun j z => γ j (z 0)
  have hsurfC_sm : ∀ j : Fin mC, ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surfC j) V_c := fun j =>
    (hγ_sm j).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contMDiff.contMDiffOn fun z hz => hz
  have hK₀_D2 : ∀ u ∈ K₀, u ∈ ClosedD2 := fun u hu =>
    Metric.closedBall_subset_closedBall (hr₁_lt_r₂.le.trans (hr₂_lt_R.le.trans hR_le)) (hK₀_sub hu).2
  obtain ⟨cv, hcv_lt, hcv_tr, _⟩ := exists_small_normal_shift_transverse_and_avoiding
    D.contMDiff_extMap hK₀_cpt
    (fun u hu => hD_bij (⟨u, hK₀_D2 u hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩))
    (m := mC) (V := fun _ => V_c) (surf := surfC) (fun _ => hVc_open) hsurfC_sm
    Set.finite_empty hη_pos
  -- 5. Build cutoff shear `φ u := β u • cv` and `D' := collarShearDisc D ...`!
  let φ : Euc 2 → Euc 2 := fun u => β u • cv
  have hφ_cd : ContDiff ℝ ∞ φ := hβ_cd.smul contDiff_const
  have hφ_supp : ∀ u : Euc 2, r₂ < ‖u‖ → φ u = 0 := fun u hu => by simp [φ, hβ_zero_out u hu]
  have hφ_norm : ∀ u : Euc 2, ‖φ u‖ < ε_lim := fun u => by
    have hI := hβ_Icc u; rw [show ‖φ u‖ = |β u| * ‖cv‖ from by simp [φ, norm_smul, Real.norm_eq_abs]]
    rw [abs_of_nonneg hI.1]
    have h1 : ‖cv‖ < ε_lim := lt_of_lt_of_le hcv_lt (min_le_left _ _)
    nlinarith [norm_nonneg cv]
  have hφ_fd : ∀ u : Euc 2, ‖fderiv ℝ φ u‖ < ε_lim := fun u => by
    have h1 := swarmW13_fderiv_smul_const_norm_le hβ_cd cv u
    have h2 : ‖cv‖ < ε_lim / (B_β + 1) := lt_of_lt_of_le hcv_lt (min_le_right _ _)
    have hB1 : 0 < B_β + 1 := by linarith
    calc ‖fderiv ℝ φ u‖ ≤ ‖fderiv ℝ β u‖ * ‖cv‖ := h1
      _ ≤ B_β * ‖cv‖ := mul_le_mul_of_nonneg_right (hBβ_le u) (norm_nonneg cv)
      _ ≤ (B_β + 1) * ‖cv‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg cv)
      _ < (B_β + 1) * (ε_lim / (B_β + 1)) := mul_lt_mul_of_pos_left h2 hB1
      _ = ε_lim := mul_div_cancel₀ _ hB1.ne'
  have hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4 := fun u => (hφ_norm u).le.trans hle_q4
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans hr₁_lt_r₂
  let D' := collarShearDisc D hr₂_pos hr₂_lt_R hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
  have hD'_core := collarShearDisc_core_eq D hr₂_pos hr₂_lt_R hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
  have hD'_map := collarShearDisc_discCoreMap4D_eq D hr₂_pos hr₂_lt_R hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
  have hD'_eq_norm := collarShearDisc_core_eq_normalShearDisc D hr₂_pos hr₂_lt_R hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
  have hD'_map_norm := collarShearDisc_discCoreMap4D_eq_normalShearDisc D hr₂_pos hr₂_lt_R hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
  have hr₂_lt1 : r₂ < 1 := hr₂_lt_R.trans_le hR_le
  -- Shorthand tolerance projections:
  have hε_outC : ∀ u, ‖φ u‖ < ε_outC := fun u => lt_of_lt_of_le (hφ_norm u) hle_outC
  have hε_dist' : ∀ u, ‖φ u‖ < ε_dist_φ := fun u => lt_of_lt_of_le (hφ_norm u) hle_dist
  have hε_all' : ∀ u, ‖φ u‖ < ε_all := fun u => lt_of_lt_of_le (hφ_norm u) hle_all
  have hε_Z' : ∀ u, ‖φ u‖ < ε_Z := fun u => lt_of_lt_of_le (hφ_norm u) hle_Z
  have hε_int' : ∀ u, ‖φ u‖ < ε_int := fun u => lt_of_lt_of_le (hφ_norm u) hle_int
  have hε_outU' : ∀ u, ‖φ u‖ < ε_outU := fun u => lt_of_lt_of_le (hφ_norm u) hle_outU
  have hε_band' : ∀ u, ‖φ u‖ < ε_band := fun u => lt_of_lt_of_le (hφ_norm u) hle_band
  have hε_self' : ∀ u, ‖φ u‖ < ε_self ∧ ‖fderiv ℝ φ u‖ < ε_self := fun u =>
    ⟨lt_of_lt_of_le (hφ_norm u) hle_self, lt_of_lt_of_le (hφ_fd u) hle_self⟩
  have hε_inj' : ∀ u, ‖φ u‖ < ε_inj ∧ ‖fderiv ℝ φ u‖ < ε_inj := fun u =>
    ⟨lt_of_lt_of_le (hφ_norm u) hle_inj, lt_of_lt_of_le (hφ_fd u) hle_inj⟩
  have hε_E' : ∀ j u, ‖φ u‖ < ε_E j ∧ ‖fderiv ℝ φ u‖ < ε_E j := fun j u =>
    ⟨lt_of_lt_of_le (hφ_norm u) (hle_Eall.trans (hεE_all_le j)),
     lt_of_lt_of_le (hφ_fd u) (hle_Eall.trans (hεE_all_le j))⟩
  have hε_tri' : ∀ u, ‖φ u‖ < ε_tri := fun u => lt_of_lt_of_le (hφ_norm u) hle_tri
  have hε_sE' : ∀ j u, ‖φ u‖ < ε_sE j := fun j u => lt_of_lt_of_le (hφ_norm u) (hle_sEall.trans (hεsE_all_le j))
  have hD'_band_av : ∀ x : ClosedD2, ‖(x : Euc 2)‖ < R →
      D'.core x ∉ W₀.framing '' {q : StandardHandle | R ≤ ‖(q.1 : Euc 2)‖} := fun x hx => by
    by_cases hle : ‖(x : Euc 2)‖ ≤ r₂
    · rw [hD'_core x]; exact hεband ⟨x, hle⟩ (φ x.1) (hε_band' x.1)
    · rw [hD'_core x, hφ_supp x.1 (lt_of_not_ge hle), swarmW13_disc_extMap_core D x]; exact hD_band_avoid x hx
  have hD'_col : ∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → D'.framing p = D.framing p :=
    fun p hp => collarShearDisc_framing_eq_of_norm_ge D hr₂_pos hr₂_lt_R hR_le φ hφ_cd hφ_supp hφ_bd hD_bij hp
  have hD'_band_W0 : ∀ x : ClosedD2, R ≤ ‖(x : Euc 2)‖ → D'.core x = W₀.core x := fun x hx =>
    (hD'_col (x, ⟨0, mem_closedBall_self zero_le_one⟩) hx).trans (hD_band_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩) hx)
  obtain ⟨e_self, he_self⟩ := hstab_self hr₂_pos hr₂_lt1 φ hφ_cd hφ_supp hφ_bd fun u _ => hε_self' u
  have hD'_sep : ∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y → δ_inj ≤ ‖(x : Euc 2) - y.1‖ := fun x y hne hEq => by
    by_contra hlt; push Not at hlt
    rw [hD'_core x, hD'_core y] at hEq
    exact hinj φ hφ_cd (fun u _ => (hε_inj' u).1) (fun u _ => (hε_inj' u).2) x y hlt hne hEq
  refine ⟨U_fix, D', hUfix_open, hKprot_sub,
    collarShearDisc_range_subset D hr₂_pos hr₂_lt_R hR_le φ hφ_cd hφ_supp hφ_bd hD_bij,
    hD'_col, hD'_band_av,
    fun u hu => by rw [hD'_map]; simp [φ, hβ_zero_Ufix u hu]; rfl,
    fun x hx => by
      by_cases hu : x.1 ∈ U_fix
      · exact ⟨hu, by rw [hD'_core x]; simp [φ, hβ_zero_Ufix x.1 hu, swarmW13_disc_extMap_core D x]⟩
      · exfalso; rw [hD'_core x] at hx; exact hεoutU ⟨x, hu⟩ (φ x.1) (hε_outU' x.1) hx,
    fun x => by rw [hD'_core x]; exact hεdist x (φ x.1) (hε_dist' x.1),
    collarShearDisc_bijective_fderiv D hr₂_pos hr₂_lt_R hR_le φ hφ_cd hφ_supp hφ_bd hD_bij,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- self-double points inside `ball 0 R`:
    intro x y hne hEq
    by_contra hnot
    have hlt_both : ‖(x : Euc 2)‖ < R ∧ ‖(y : Euc 2)‖ < R := by
      by_cases hx : ‖(x : Euc 2)‖ < R
      · by_cases hy : ‖(y : Euc 2)‖ < R
        · exact ⟨hx, hy⟩
        · exfalso; push Not at hy
          rw [hD'_band_W0 y hy] at hEq
          exact hD'_band_av x hx ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), hy, hEq.symm⟩
      · push Not at hx
        by_cases hy : ‖(y : Euc 2)‖ < R
        · exfalso; rw [hD'_band_W0 x hx] at hEq
          exact hD'_band_av y hy ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hx, hEq⟩
        · exfalso; push Not at hy
          rw [hD'_band_W0 x hx, hD'_band_W0 y hy] at hEq
          linarith [(hW0_self_band x y hne hEq).1]
    exact hnot hlt_both
  · -- `D' ∩ E j` central:
    intro j x y hEq
    refine ⟨?_, ?_⟩
    · by_contra hge; push Not at hge
      rw [hD'_core x, hφ_supp x.1 (lt_of_lt_of_le hr₂_lt_R hge), swarmW13_disc_extMap_core D x] at hEq
      linarith [(hD_E_central j x y hEq).1]
    · by_contra hge; push Not at hge
      have h1 : ‖(y : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp y.2) hge
      rw [hD'_core x] at hEq
      let p_att : attachingRegion :=
        ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
      exact hεE_bdy j x (φ x.1) (hε_E' j x.1).1
        (hEq ▸ ⟨p_att, ((E j).agrees_boundary p_att).symm⟩)
  · -- self-transversality:
    intro x y hne hEq
    let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (normalShearDisc D hr₂_pos hr₂_lt1 φ hφ_cd hφ_supp hφ_bd hD_bij).core p.1 =
        (normalShearDisc D hr₂_pos hr₂_lt1 φ hφ_cd hφ_supp hφ_bd hD_bij).core p.2} :=
      ⟨(x, y), hne, by change (normalShearDisc D hr₂_pos hr₂_lt1 φ hφ_cd hφ_supp hφ_bd hD_bij).core x = _; rw [← hD'_eq_norm]; exact hEq⟩
    have h0 := he_self (e_self.symm q)
    rw [e_self.apply_symm_apply, ← hD'_map_norm] at h0
    rw [h0]
    exact hD_self_tr _ _ (e_self.symm q).2.1 (e_self.symm q).2.2
  · -- `E j`-transversality:
    intro j x y hEq
    obtain ⟨e_E, he_E⟩ := hεE_stab j hr₂_pos hr₂_lt1 φ hφ_cd hφ_supp hφ_bd (hε_E' j)
    let q : {p : ClosedD2 × ClosedD2 | (normalShearDisc D hr₂_pos hr₂_lt1 φ hφ_cd hφ_supp hφ_bd hD_bij).core p.1 = (E j).core p.2} :=
      ⟨(x, y), by change (normalShearDisc D hr₂_pos hr₂_lt1 φ hφ_cd hφ_supp hφ_bd hD_bij).core x = _; rw [← hD'_eq_norm]; exact hEq⟩
    have h0 := he_E (e_E.symm q)
    rw [e_E.apply_symm_apply, ← hD'_map_norm] at h0
    rw [h0]
    exact hD_E_tr j _ _ (e_E.symm q).2
  · -- `Z_avoid`:
    rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hz; rw [hD'_core x] at hz; exact hεZ x (φ x.1) (hε_Z' x.1) hz
  · -- `ClosedAvoidAll`:
    intro x; rw [hD'_core x]; exact hεall x (φ x.1) (hε_all' x.1)
  · -- `ClosedAvoidInt`:
    intro x hx
    by_cases hle : ‖(x : Euc 2)‖ ≤ r₂
    · rw [hD'_core x]; exact hεint ⟨x, hle⟩ (φ x.1) (hε_int' x.1)
    · rw [hD'_core x, hφ_supp x.1 (lt_of_not_ge hle), swarmW13_disc_extMap_core D x]; exact hClInt_av x hx
  · -- no triple self-hits:
    intro x₁ x₂ x₃ h12 h13 h23 hEq12 hEq13
    have hsep12 := hD'_sep x₁ x₂ h12 hEq12
    have hsep13 := hD'_sep x₁ x₃ h13 hEq13
    have hsep23 := hD'_sep x₂ x₃ h23 (hEq12.symm.trans hEq13)
    rw [hD'_core x₁, hD'_core x₂] at hEq12
    rw [hD'_core x₁, hD'_core x₃] at hEq13
    exact hεtri x₁ x₂ x₃ hsep12 hsep13 hsep23 (φ x₁.1) (φ x₂.1) (φ x₃.1)
      (hε_tri' x₁.1) (hε_tri' x₂.1) (hε_tri' x₃.1) ⟨hEq12, hEq13⟩
  · -- no `(self-dp) ∩ E j`:
    intro j x₁ x₂ y h12 hEq12 hEqE
    have hsep12 := hD'_sep x₁ x₂ h12 hEq12
    rw [hD'_core x₁, hD'_core x₂] at hEq12
    rw [hD'_core x₁] at hEqE
    exact hεsE j x₁ x₂ y hsep12 (φ x₁.1) (φ x₂.1) (hε_sE' j x₁.1) (hε_sE' j x₂.1) ⟨hEq12, hEqE⟩
  · -- **Curve avoidance** (`∀ j x t, t ∈ Icc 0 1 → D'.core x ≠ γ j t`):
    intro j x t ht hEq
    by_cases hx : x.1 ∈ interior K₀
    · have hxK0 : x.1 ∈ K₀ := interior_subset hx
      rw [hD'_core x] at hEq
      have hφx : φ x.1 = cv := by simp [φ, hβ_one_K₀ x.1 hxK0]
      rw [hφx] at hEq
      let z : Euc 2 := WithLp.toLp 2 ![t, 0]
      have hz_mem : z ∈ V_c := by
        change t ∈ Set.Ioo (-(1 / 2 : ℝ)) (3 / 2); exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have htr := hcv_tr j x.1 hxK0 z hz_mem
      exact swarmW09C_not_transverse_curve_lift (f := fun u' => D.extMap (euc2ProdToEuc4 (u', cv)))
        (γ := γ j) (u := x.1) (w := z) hEq htr
    · rw [hD'_core x] at hEq
      exact hεoutC ⟨x, hx⟩ (φ x.1) (hε_outC x.1) (hEq ▸ Set.mem_iUnion.mpr ⟨j, t, ht, rfl⟩)

end CurveAvoidanceEngine

#print axioms swarmW09C_swarmV5SphereCoreAt_capB_sign_eq
#print axioms swarmW09C_isEmpty_finalM2_of_northPole_normalFiber_hit
#print axioms swarmW09C_exists_finalM2_epsStab
#print axioms swarmW09C_not_transverse_curve_lift
#print axioms swarmW09C_cutoff_avoid_curves

end Poincare4DModern.Core
