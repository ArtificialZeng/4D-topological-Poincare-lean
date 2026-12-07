import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_Part2C2b_Stage2Sweep4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5BaseR3_02_UnifiedBaseAndM14D

/-!
# Swarm Whitney 13 — Part 2C2: Final Consolidated M2 Seam Closure (`SwarmV5FinalM2Hyp`)

Assembles our guarded Stage-1 push-off + small-`ε` stability package (`Part2C1`), Stage-2 inductive
`CrossGeneric_v4` + 1D segment avoidance sweep (`Part2C2b`), and fiberwise normal thinning
(`Part2A.swarmW13_thin_symContractionSphere`, preserving `sym_model_disj_own_caps` in 1 line!) to
prove:

- **Flagship A (`swarmW13_part2C_finalM2_consistent_of_neck0`)**:
  For EVERY `(fb, pre)` satisfying the 1-line `ε = 0` neck clearance `SwarmW13Part2CNeck0Clear fb pre`
  (R5 gap in `SwarmV5BaseR3_02A:515`), constructs `Nonempty (SwarmV5FinalM2Consistent fb pre)` —
  all 38 fields of `SwarmV5FinalM2 fb pre` with globally orientation-consistent
  `sphereLocalCoreMap4D` in `sym_pair_fill_U` and `sym_pair_fill_sym` (matching R4 fix in
  `SwarmV5BaseR3_02A:759,774`!).
- **Flagship B (`swarmW13_part2C_finalM2_of_neck0_and_northPoleClear`)**:
  Under `SwarmW13Part2CNeck0Clear fb pre` and the 1-point `SwarmW13Part2CNorthPoleClear fb pre`,
  constructs **LITERAL** `Nonempty (SwarmV5FinalM2 fb pre)`!
- **Corollary (`swarmW13_part2C_p1a_of_M3_and_neck0_northPoleClear`)**:
  Deduces **LITERAL** `P1AWhitneyCompletionHyp_v5_canon` from `SwarmV5FinalM3Hyp` plus the two
  named seam predicates!
- (Re-exported from `Part2C0c1`: **Flagship C** `swarmW13_part2C_northPole_sign_obstruction`,
  formally proving the R4 sign obstruction for `swarmV5SphereCoreAt` at `northPoleS2`.)

All results depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

section FinalM2Closure

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Orientation-consistent counterpart of `SwarmV5FinalM2 fb pre` replacing `swarmV5SphereCoreAt`
(which flips orientation at the single point `northPoleS2`, formally obstructed in
`swarmW13_part2C_northPole_sign_obstruction`) with globally orientation-consistent
`sphereLocalCoreMap4D` at `sphereLocalCoord4D` in `sym_pair_fill_U` and `sym_pair_fill_sym`.
All other 36 fields are character-for-character identical to `SwarmV5FinalM2 fb pre`. -/
structure SwarmV5FinalM2Consistent
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb) where
  ε_sym : fb.B.S3.S.κ → ℝ
  hε_pos : ∀ k, 0 < ε_sym k
  hε_le : ∀ k, ε_sym k ≤ 1 / 64
  hε_le_ηM : ∀ k, ε_sym k ≤ pre.ηM_sym k / 2
  sym : ∀ k, SwarmW13SymContractionSphere (pre.C_par k) (pre.MA_par k) (pre.MB_par k)
    (ε_sym k) (pre.ηM_sym k)
  sym_framing_sub_env : ∀ k, Set.range (sym k).sphere.framing ⊆ pre.closedEnvelope k
  sym_avoid_bodyObs : ∀ k, Disjoint (Set.range (sym k).sphere.framing) fb.B.S3.pkg.bodyObstacle_v4
  sym_avoid_collar : ∀ k l,
    Disjoint (Set.range (sym k).sphere.framing) (Set.range (fb.B.S3.S.outerCollar l).collarMap)
  sym_avoid_outer_meridian : ∀ k l (b : Bool),
    Disjoint (Set.range (sym k).sphere.framing)
      (fb.B.S3.pkg.rawMeridianFraming l b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  W' : ∀ k, CInfFramedDisc (fb.B.S3.S.b_W k)
  hW'_bij : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((W' k).extMap (handleToEuc4 p)) ∘ (W' k).extMap) (handleToEuc4 p))
  hW'_band_eq : ∀ k (p : StandardHandle), fb.B.S3.bandStart k ≤ ‖(p.1 : Euc 2)‖ →
    (W' k).framing p = (fb.B.S3.S.whitney k).framing p
  hW'_band_core_clear : ∀ k (x : ClosedD2) (q : StandardHandle),
    ‖(x : Euc 2)‖ < fb.B.S3.bandStart k → fb.B.S3.bandStart k ≤ ‖(q.1 : Euc 2)‖ →
    (q.2 : Euc 2) ≠ 0 → (W' k).core x ≠ (fb.B.S3.S.whitney k).framing q
  hW'_dp_open : ∀ k (x y : ClosedD2), x ≠ y → (W' k).core x = (W' k).core y →
    (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2
  hW'_finite_dp : ∀ k, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (W' k).core p.1 = (W' k).core p.2}.Finite
  hW'_small : ∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range (W' k).framing)
  hW'_lf : LocallyFinite fun k => Set.range (W' k).framing
  hW'_central_collar : ∀ k (x : ClosedD2), ‖(x : Euc 2)‖ < 1 →
    (W' k).core x ∉ (fb.B.S3.S.outerCollar k).collarMap '' outerCollarClosedHalf
  hW'_foreign_collar : ∀ k l, k ≠ l →
    Disjoint (Set.range (W' k).core) (Set.range (fb.B.S3.S.outerCollar l).collarMap)
  hW'_q_ev : ∀ k (x : ClosedD2), (fb.B.S3.S.whitney k).core x = fb.B.S3.pkg.q k →
    discCoreMap4D (W' k) =ᶠ[𝓝 x.1] discCoreMap4D (fb.B.S3.S.whitney k)
  hW'_own_bodyPunc : ∀ k (x : ClosedD2),
    (W' k).core x ∈ (fb.B.S3.pkg.lift k).model.toThickened.thickening ∪
      Set.range (fb.B.S3.pkg.lift k).punctureCap.disc.framing →
    (W' k).core x = (fb.B.S3.S.whitney k).core x
  hW'_foreign_bodyPunc : ∀ k l, k ≠ l →
    Disjoint (Set.range (W' l).core)
      ((fb.B.S3.pkg.lift k).model.toThickened.thickening ∪
        Set.range (fb.B.S3.pkg.lift k).punctureCap.disc.framing)
  hW'_transverse : ∀ (k l : fb.B.S3.S.κ) (x y : ClosedD2), (k, x) ≠ (l, y) →
    IsManifoldTransverseAt 4 (discCoreMap4D (W' k)) (discCoreMap4D (W' l)) x.1 y.1
  hW'_no_triple : ∀ (k l m : fb.B.S3.S.κ) (x y z : ClosedD2),
    (k, x) ≠ (l, y) → (k, x) ≠ (m, z) → (l, y) ≠ (m, z) →
    (W' k).core x = (W' l).core y → (W' k).core x ≠ (W' m).core z
  hW'_outer_meridian_disj : ∀ k l (b : Bool),
    Disjoint (Set.range (W' l).core)
      (fb.B.S3.pkg.rawMeridianFraming k b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  sym_hit_unique : ∀ k, ∃ x : ClosedD2,
    (W' k).core x = pre.sym_q k ∧
    IsManifoldTransverseAt 4 (discCoreMap4D (W' k))
      (swarmV5SphereCoreAt (sym k).sphere symHitPole) x.1 0 ∧
    (∀ (u : SphereS2) (y : ClosedD2),
      (sym k).sphere.core u = (W' k).core y → u = symHitPole ∧ y = x)
  sym_off_diag : ∀ k l, k ≠ l →
    Disjoint (Set.range (sym k).sphere.framing) (Set.range (W' l).core)
  cap_whitney_transverse : ∀ k l (b : Bool) (x y : ClosedD2),
    IsManifoldTransverseAt 4
      (if b then discCoreMap4D (fb.U.meridianB_tubed k) else discCoreMap4D (fb.U.meridianA_tubed k))
      (discCoreMap4D (W' l)) x.1 y.1
  hW'_env_small_fine : ∀ l, HasControlDiameter r
    (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega))
    (Set.range (W' l).framing ∪ pre.closedEnvelope l)
  hW'_band_self_avoid : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < fb.B.S3.bandStart l →
    (W' l).core x ∉
      (fb.B.S3.S.whitney l).framing '' {p : StandardHandle | fb.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖}
  hW'_bodyDisc_eq : ∀ l (x : ClosedD2),
    (fb.B.S3.S.whitney l).core x ∈ (fb.B.S3.pkg.CC.chart l).chart.scaledEmbed '' swarmV5SealBodyModelDisc →
    (W' l).core x = (fb.B.S3.S.whitney l).core x
  cap_avoid_W'_dp : ∀ k b (x : ClosedD2) (l₁ l₂ : fb.B.S3.S.κ) (y₁ y₂ : ClosedD2),
    (l₁, y₁) ≠ (l₂, y₂) → (W' l₁).core y₁ = (W' l₂).core y₂ →
    swarmV5FinalUCore fb k b x ≠ (W' l₁).core y₁
  W'_avoid_U_segs : ∀ k l (b : Bool) (x : ClosedD2),
    x ∈ swarmV5FinalUSegSet fb k b → swarmV5FinalUCore fb k b x ∉ Set.range (W' l).core
  W'_avoid_U_M_par_hits : ∀ k l m (b s : Bool) (x u : ClosedD2),
    swarmV5FinalUCore fb k b x = (if s then (pre.MB_par m).core else (pre.MA_par m).core) u →
    swarmV5FinalUCore fb k b x ∉ Set.range (W' l).core
  sym_model_disj_own_caps : ∀ l (q q' : SphereS2) (w w' : ClosedD2),
    1 / 128 < symRadSqB q.1 → 1 / 128 < symRadSqA q.1 →
    (symRadSqB q'.1 ≤ 1 / 128 ∨ symRadSqA q'.1 ≤ 1 / 128) →
    (sym l).sphere.framing (q, w) ≠ (sym l).sphere.framing (q', w')
  sym_transverse_U_caps : ∀ k l (b : Bool) (u : SphereS2) (x : ClosedD2),
    IsManifoldTransverseAt 4 (swarmV5SphereCoreAt (sym k).sphere u)
      (if b then discCoreMap4D (fb.U.meridianB_tubed l) else discCoreMap4D (fb.U.meridianA_tubed l)) 0 x.1
  sym_transverse_sym : ∀ k l (u v : SphereS2), (k, u) ≠ (l, v) →
    IsManifoldTransverseAt 4 (swarmV5SphereCoreAt (sym k).sphere u)
      (swarmV5SphereCoreAt (sym l).sphere v) 0 0
  sym_pair_fill_U : ∀ k l (b : Bool),
    let f : C(SphereS2, M) := (sym k).sphere.core
    let g : C(ClosedD2, M) := swarmV5FinalUCore fb l b
    let gMap : Euc 2 → M := if b then discCoreMap4D (fb.U.meridianB_tubed l) else discCoreMap4D (fb.U.meridianA_tubed l)
    ∃ inv : {p : SphereS2 × ClosedD2 | f p.1 = g p.2} → {p : SphereS2 × ClosedD2 | f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (sym k).sphere (inv p).1.1) gMap
          (sphereLocalCoord4D (inv p).1.1) (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (sym k).sphere p.1.1) gMap
          (sphereLocalCoord4D p.1.1) p.1.2.1))) ∧
      (∀ p : {p : SphereS2 × ClosedD2 | f p.1 = g p.2}, ∃ (γS : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γS ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧ γS ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        (∀ t, γS t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then f (γS (swarmV5FinalBdyParam z)) else g (closedD2SegPath p.1.2 (inv p).1.2 (swarmV5FinalBdyParam z))) ∧
        Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧ HasControlDiameter r η_fill (Set.range D))
  sym_pair_fill_sym : ∀ k l,
    let f : C(SphereS2, M) := (sym k).sphere.core
    let g : C(SphereS2, M) := (sym l).sphere.core
    ∃ inv : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2} →
        {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (sym k).sphere (inv p).1.1)
          (sphereLocalCoreMap4D (sym l).sphere (inv p).1.2)
          (sphereLocalCoord4D (inv p).1.1) (sphereLocalCoord4D (inv p).1.2)) =
        !(decide (0 < manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (sym k).sphere p.1.1)
          (sphereLocalCoreMap4D (sym l).sphere p.1.2)
          (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)))) ∧
      (∀ p : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2},
        ∃ (γ1 γ2 : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γ1 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧ γ1 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        γ2 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.2 ∧ γ2 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.2 ∧
        (∀ t, γ1 t ≠ symHitPole) ∧ (∀ t, γ2 t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then f (γ1 (swarmV5FinalBdyParam z)) else g (γ2 (swarmV5FinalBdyParam z))) ∧
        Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧ HasControlDiameter r η_fill (Set.range D))

/-- Transported `SwarmW09Stage3Package` built from `m2 : SwarmV5FinalM2Consistent fb pre`. -/
def SwarmV5FinalM2Consistent.S3'
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2Consistent fb pre) : SwarmW09Stage3Package η_fill P :=
  swarmW13_transport_stage3Package_of_localPatches fb.B m2.W'
    m2.hW'_bij m2.hW'_band_eq m2.hW'_band_core_clear m2.hW'_dp_open m2.hW'_finite_dp
    m2.hW'_small m2.hW'_lf m2.hW'_central_collar m2.hW'_foreign_collar
    m2.hW'_q_ev m2.hW'_own_bodyPunc m2.hW'_foreign_bodyPunc m2.hW'_transverse m2.hW'_no_triple

omit [SecondCountableTopology M] in
private lemma thin_sym_fiberwise_avoid_closed
    {C : SmoothChart4D M K} (hR : 4 * C.scale < C.radius)
    {b_A b_B : FramedDiskBoundary M K} {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B}
    {ε η_M : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hηM : 0 < η_M)
    (hMA_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_A.framing p = C.scaledEmbed (symFlatMeridianA η_M p))
    (hMB_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_B.framing p = C.scaledEmbed (symFlatMeridianB η_M p))
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    {Z : Set M} (hZ_cl : IsClosed Z) (hZ_disj : Disjoint (Set.range S.sphere.core) Z) :
    ∃ (S' : SwarmW13SymContractionSphere C M_A M_B ε η_M) (sc : ClosedD2 → ClosedD2),
      (∀ q : SphereS2, S'.sphere.extMap (q.1, 0) = S.sphere.extMap (q.1, 0)) ∧
      (∀ q w, S'.sphere.framing (q, w) = S.sphere.framing (q, sc w)) ∧
      Set.range S'.sphere.framing ⊆ Set.range S.sphere.framing ∧
      Disjoint (Set.range S'.sphere.framing) Z := by
  classical
  have hS_cpt : IsCompact (Set.univ : Set SphereS2) :=
    isCompact_iff_isCompact_univ.mp (isCompact_sphere (0 : Euc 3) 1)
  have hopen : IsOpen (S.sphere.framing ⁻¹' Zᶜ) :=
    hZ_cl.isOpen_compl.preimage S.sphere.framing.continuous
  have htube : ∀ q : SphereS2, ∃ (U : Set SphereS2) (δ : ℝ),
      IsOpen U ∧ q ∈ U ∧ 0 < δ ∧
      ∀ q' ∈ U, ∀ w : ClosedD2, ‖(w : Euc 2)‖ < δ → S.sphere.framing (q', w) ∉ Z := fun q => by
    obtain ⟨U, V, hUo, hVo, hqU, h0V, hUV⟩ :=
      isOpen_prod_iff.mp hopen q ⟨0, mem_closedBall_self zero_le_one⟩
        (fun hZ => Set.disjoint_left.mp hZ_disj ⟨q, rfl⟩ hZ)
    obtain ⟨δ, hδ, hB⟩ := Metric.isOpen_iff.mp hVo _ h0V
    exact ⟨U, δ, hUo, hqU, hδ, fun q' hq' w hw => hUV ⟨hq', hB (by
      simpa [Metric.mem_ball, Subtype.dist_eq, dist_zero_right] using hw)⟩⟩
  choose U δ hUo hqU hδ hU_cl using htube
  obtain ⟨t, ht⟩ := hS_cpt.elim_finite_subcover U hUo fun q _ => Set.mem_iUnion.mpr ⟨q, hqU q⟩
  have hf := swarmW13_part2C_fold_min t 1 δ zero_lt_one hδ
  let s : ℝ := t.fold min 1 δ / 2
  have hs0 : 0 < s := half_pos hf.1
  have hs1 : s ≤ 1 := by dsimp only [s]; linarith [hf.2.1]
  obtain ⟨S', -, hS'_core, hS'_fram⟩ :=
    swarmW13_thin_symContractionSphere hR hε0 hε1 hηM hMA_col hMB_col S hs0 hs1
  let sc : ClosedD2 → ClosedD2 := fun w => ⟨s • w.1, mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_of_nonneg hs0.le]
    exact (mul_le_of_le_one_right hs0.le (norm_le_one_of_closedD2 w)).trans hs1)⟩
  refine ⟨S', sc, fun q => by
    rw [S'.sphere.extMap_eq q ⟨0, mem_closedBall_self zero_le_one⟩,
        S.sphere.extMap_eq q ⟨0, mem_closedBall_self zero_le_one⟩]
    exact congrArg (fun f : C(SphereS2, M) => f q) hS'_core,
    fun q w => hS'_fram q w,
    by rintro _ ⟨⟨q, w⟩, rfl⟩; rw [hS'_fram q w]; exact ⟨_, rfl⟩,
    Set.disjoint_left.mpr (by
      rintro _ ⟨⟨q, w⟩, rfl⟩ hZ; rw [hS'_fram q w] at hZ
      obtain ⟨q₀, hq₀t, hqq₀⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ q))
      have hs_lt : s < δ q₀ := by dsimp only [s]; linarith [hf.2.2 q₀ hq₀t, hδ q₀]
      have hnorm : ‖(sc w : Euc 2)‖ < δ q₀ := by
        change ‖s • w.1‖ < δ q₀; rw [norm_smul, Real.norm_of_nonneg hs0.le]
        exact (mul_le_of_le_one_right hs0.le (norm_le_one_of_closedD2 w)).trans_lt hs_lt
      exact hU_cl q₀ q hqq₀ (sc w) hnorm hZ)⟩

private theorem build_core_and_stab
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    (hNeck0 : SwarmW13Part2CNeck0Clear fb pre) :
    ∃ (st1 : SwarmW13Part2CStage1Data fb pre) (st2 : SwarmW13Part2CStage2Output st1)
      (sym : ∀ k, SwarmW13SymContractionSphere (pre.C_par k) (pre.MA_par k) (pre.MB_par k)
        (st1.ε_sym k) (pre.ηM_sym k)),
      SwarmW13Part2CSymStabilityOutput fb pre st1.ε_sym sym ∧
      (∀ k, Set.range (sym k).sphere.framing ⊆ Set.range (st1.symFam.sph k).sphere.framing) ∧
      (∀ k (q : SphereS2), (sym k).sphere.extMap (q.1, 0) = (st1.symFam.sph k).sphere.extMap (q.1, 0)) ∧
      (∀ k l, k ≠ l → Disjoint (Set.range (sym k).sphere.framing) (Set.range (st2.W' l).core)) ∧
      (∀ l (q q' : SphereS2) (w w' : ClosedD2),
        1 / 128 < symRadSqB q.1 → 1 / 128 < symRadSqA q.1 →
        (symRadSqB q'.1 ≤ 1 / 128 ∨ symRadSqA q'.1 ≤ 1 / 128) →
        (sym l).sphere.framing (q, w) ≠ (sym l).sphere.framing (q', w')) := by
  classical
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  obtain ⟨st1⟩ := swarmW13_part2C_exists_stage1_with_epsStability fb pre hNeck0
  obtain ⟨st2⟩ := swarmW13_part2C_stage2_sweep st1
  have hThin_ex : ∀ k : fb.B.S3.S.κ,
      ∃ (S : SwarmW13SymContractionSphere (pre.C_par k) (pre.MA_par k) (pre.MB_par k)
          (st1.ε_sym k) (pre.ηM_sym k)) (sc : ClosedD2 → ClosedD2),
        (∀ q : SphereS2, S.sphere.extMap (q.1, 0) = (st1.symFam.sph k).sphere.extMap (q.1, 0)) ∧
        (∀ q w, S.sphere.framing (q, w) = (st1.symFam.sph k).sphere.framing (q, sc w)) ∧
        Set.range S.sphere.framing ⊆ Set.range (st1.symFam.sph k).sphere.framing ∧
        Disjoint (Set.range S.sphere.framing)
          (⋃ l : {l : fb.B.S3.S.κ // l ≠ k}, Set.range (st2.W' l.1).core) := fun k => by
    have hZ_cl : IsClosed (⋃ l : {l : fb.B.S3.S.κ // l ≠ k}, Set.range (st2.W' l.1).core) :=
      ((st2.hW'_lf.subset fun l => (st2.W' l).range_core_subset).comp_injective
        Subtype.val_injective).isClosed_iUnion fun l =>
          (isCompact_range (st2.W' l.1).core.continuous).isClosed
    have hZ_disj : Disjoint (Set.range (st1.symFam.sph k).sphere.core)
        (⋃ l : {l : fb.B.S3.S.κ // l ≠ k}, Set.range (st2.W' l.1).core) :=
      Set.disjoint_left.mpr (by
        rintro _ hu hm; obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hm
        exact Set.disjoint_left.mp (st2.hW'_sym_core_off_diag k l.1 l.2.symm) hu hl)
    exact thin_sym_fiberwise_avoid_closed (pre.hR_par k) (st1.hε_pos k)
      ((st1.hε_le k).trans (by norm_num)) (pre.hηM_pos k)
      (fun p hp => pre.hMA_col k p (by linarith)) (fun p hp => pre.hMB_col k p (by linarith))
      (st1.symFam.sph k) hZ_cl hZ_disj
  choose sym sc hExt hFram hSub hDisj using hThin_ex
  exact ⟨st1, st2, sym, st1.hSymStab.ofCoreEq hExt, hSub, hExt,
    fun k l hkl => (hDisj k).mono_right (Set.subset_iUnion (fun m : {m // m ≠ k} => Set.range (st2.W' m.1).core) ⟨l, hkl.symm⟩),
    fun l q q' w w' hB hA hq' => by
      rw [hFram l q w, hFram l q' w']; exact st1.symFam.model_disj_own_caps l q q' (sc l w) (sc l w') hB hA hq'⟩

private lemma hemiPlus_mem_s2 (v : Euc 2) : sphereS2HemispherePlus v ∈ SphereS2 := by
  rw [SphereS2, mem_sphere_zero_iff_norm]; have hd := stereoDenom_ne_zero v
  have hsq : ‖sphereS2HemispherePlus v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [sphereS2HemispherePlus, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    unfold stereoDenom at hd ⊢; field_simp [hd]; ring
  nlinarith [norm_nonneg (sphereS2HemispherePlus v)]

/-- **Flagship Theorem A (`swarmW13_part2C_finalM2_consistent_of_neck0`)**:
Constructs the full 38-field orientation-consistent M2 package `SwarmV5FinalM2Consistent fb pre`
(all 11 linear M2→M3 fields discharged!) assuming ONLY the 1-line `ε = 0` neck clearance
`SwarmW13Part2CNeck0Clear fb pre` (no avoidable rib-box or north-pole assumptions!). -/
theorem swarmW13_part2C_finalM2_consistent_of_neck0
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    (hNeck0 : SwarmW13Part2CNeck0Clear fb pre) :
    Nonempty (SwarmV5FinalM2Consistent fb pre) := by
  obtain ⟨st1, st2, sym, hStab, hSub, hExt, hOff, hOwn⟩ := build_core_and_stab fb pre hNeck0
  have hcp : ∀ k q, (sym k).sphere.core q = (st1.symFam.sph k).sphere.core q := fun k q => by
    change (sym k).sphere.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) =
      (st1.symFam.sph k).sphere.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [← (sym k).sphere.extMap_eq, ← (st1.symFam.sph k).sphere.extMap_eq]; exact hExt k q
  have hrefl : ∀ k, swarmV5SphereCoreAt (sym k).sphere symHitPole =
      swarmV5SphereCoreAt (st1.symFam.sph k).sphere symHitPole := fun k => funext fun v =>
    hExt k ⟨sphereReflectTo symHitPole (sphereS2HemispherePlus v),
      sphereReflectTo_mem_sphere symHitPole (hemiPlus_mem_s2 v)⟩
  exact ⟨{
    ε_sym := st1.ε_sym, hε_pos := st1.hε_pos, hε_le := st1.hε_le, hε_le_ηM := st1.hε_leη, sym
    sym_framing_sub_env := fun k => (hSub k).trans (st1.symFam.framing_sub_env k)
    sym_avoid_bodyObs := fun k => (st1.symFam.framing_disj_bodyObs k).mono_left (hSub k)
    sym_avoid_collar := fun k l => (st1.symFam.framing_disj_outerCollar k l).mono_left (hSub k)
    sym_avoid_outer_meridian := fun k l b => (st1.symFam.framing_disj_outer_rawMer k l b).mono_left (hSub k)
    W' := st2.W', hW'_bij := st2.hW'_bij, hW'_band_eq := st2.hW'_band_eq
    hW'_band_core_clear := fun k x q hx hq _ hEq => st2.hW'_band_self_avoid k x hx ⟨q, hq, hEq.symm⟩
    hW'_dp_open := fun k x y hxy hEq =>
      ⟨mem_ball_zero_iff.mpr ((st2.hW'_self_central k x y hxy hEq).1.trans ((fb.B.S3.bandStart_lt_half k).trans (by norm_num))),
       mem_ball_zero_iff.mpr ((st2.hW'_self_central k x y hxy hEq).2.trans ((fb.B.S3.bandStart_lt_half k).trans (by norm_num)))⟩
    hW'_finite_dp := fun k =>
      (disc_pert_transverse_stability_self P.orient P.orient.chartSign_locallyConstant (st2.W' k) (st2.hW'_bij k)
        (fun x y hxy hEq => ⟨(st2.hW'_self_central k x y hxy hEq).1.trans ((fb.B.S3.bandStart_lt_half k).trans (by norm_num)),
          (st2.hW'_self_central k x y hxy hEq).2.trans ((fb.B.S3.bandStart_lt_half k).trans (by norm_num))⟩)
        (fun x y hxy hEq => (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          (by simpa only [discCoreMap4D_eq_core] using hEq)).mpr
          (st2.hW'_transverse k k x y (fun h => hxy (congrArg Prod.snd h))))).1
    hW'_small := st2.hW'_small, hW'_lf := st2.hW'_lf
    hW'_central_collar := st2.hW'_central_collar, hW'_foreign_collar := st2.hW'_foreign_collar
    hW'_q_ev := st2.hW'_q_ev, hW'_own_bodyPunc := st2.hW'_own_bodyPunc
    hW'_foreign_bodyPunc := st2.hW'_foreign_bodyPunc, hW'_transverse := st2.hW'_transverse
    hW'_no_triple := st2.hW'_no_triple, hW'_outer_meridian_disj := st2.hW'_outer_meridian_disj
    sym_hit_unique := fun k => ⟨pre.x_sym k, st2.hW'_sym_hit k,
      by rw [hrefl k]; exact st2.hW'_sym_tr k,
      fun u y hEq => st2.hW'_sym_uniq_own k u y ((hcp k u).symm.trans hEq)⟩
    sym_off_diag := hOff, cap_whitney_transverse := st2.cap_whitney_transverse
    hW'_env_small_fine := st2.hW'_env_small_fine, hW'_band_self_avoid := st2.hW'_band_self_avoid
    hW'_bodyDisc_eq := st2.hW'_bodyDisc_eq, cap_avoid_W'_dp := st2.cap_avoid_W'_dp
    W'_avoid_U_segs := st2.W'_avoid_U_segs, W'_avoid_U_M_par_hits := st2.W'_avoid_U_M_par_hits
    sym_model_disj_own_caps := hOwn
    sym_transverse_U_caps := hStab.sym_transverse_U_caps
    sym_transverse_sym := hStab.sym_transverse_sym
    sym_pair_fill_U := hStab.sym_pair_fill_U_local
    sym_pair_fill_sym := hStab.sym_pair_fill_sym_local }⟩

/-- **Flagship Theorem B (`swarmW13_part2C_finalM2_of_neck0_and_northPoleClear`)**:
Constructs **LITERAL** `Nonempty (SwarmV5FinalM2 fb pre)` (all 38 fields, matching frozen
`SwarmV5BaseR3_02A` verbatim!) assuming `SwarmW13Part2CNeck0Clear fb pre` (R5) and the 1-point
`SwarmW13Part2CNorthPoleClear fb pre` (R4). -/
theorem swarmW13_part2C_finalM2_of_neck0_and_northPoleClear
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    (hNeck0 : SwarmW13Part2CNeck0Clear fb pre)
    (hNP : SwarmW13Part2CNorthPoleClear fb pre) :
    Nonempty (SwarmV5FinalM2 fb pre) := by
  obtain ⟨st1, st2, sym, hStab, hSub, hExt, hOff, hOwn⟩ := build_core_and_stab fb pre hNeck0
  have hcp : ∀ k q, (sym k).sphere.core q = (st1.symFam.sph k).sphere.core q := fun k q => by
    change (sym k).sphere.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) =
      (st1.symFam.sph k).sphere.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [← (sym k).sphere.extMap_eq, ← (st1.symFam.sph k).sphere.extMap_eq]; exact hExt k q
  have hrefl : ∀ k, swarmV5SphereCoreAt (sym k).sphere symHitPole =
      swarmV5SphereCoreAt (st1.symFam.sph k).sphere symHitPole := fun k => funext fun v =>
    hExt k ⟨sphereReflectTo symHitPole (sphereS2HemispherePlus v),
      sphereReflectTo_mem_sphere symHitPole (hemiPlus_mem_s2 v)⟩
  exact ⟨{
    ε_sym := st1.ε_sym, hε_pos := st1.hε_pos, hε_le := st1.hε_le, hε_le_ηM := st1.hε_leη, sym
    sym_framing_sub_env := fun k => (hSub k).trans (st1.symFam.framing_sub_env k)
    sym_avoid_bodyObs := fun k => (st1.symFam.framing_disj_bodyObs k).mono_left (hSub k)
    sym_avoid_collar := fun k l => (st1.symFam.framing_disj_outerCollar k l).mono_left (hSub k)
    sym_avoid_outer_meridian := fun k l b => (st1.symFam.framing_disj_outer_rawMer k l b).mono_left (hSub k)
    W' := st2.W', hW'_bij := st2.hW'_bij, hW'_band_eq := st2.hW'_band_eq
    hW'_band_core_clear := fun k x q hx hq _ hEq => st2.hW'_band_self_avoid k x hx ⟨q, hq, hEq.symm⟩
    hW'_dp_open := fun k x y hxy hEq =>
      ⟨mem_ball_zero_iff.mpr ((st2.hW'_self_central k x y hxy hEq).1.trans ((fb.B.S3.bandStart_lt_half k).trans (by norm_num))),
       mem_ball_zero_iff.mpr ((st2.hW'_self_central k x y hxy hEq).2.trans ((fb.B.S3.bandStart_lt_half k).trans (by norm_num)))⟩
    hW'_finite_dp := fun k =>
      (disc_pert_transverse_stability_self P.orient P.orient.chartSign_locallyConstant (st2.W' k) (st2.hW'_bij k)
        (fun x y hxy hEq => ⟨(st2.hW'_self_central k x y hxy hEq).1.trans ((fb.B.S3.bandStart_lt_half k).trans (by norm_num)),
          (st2.hW'_self_central k x y hxy hEq).2.trans ((fb.B.S3.bandStart_lt_half k).trans (by norm_num))⟩)
        (fun x y hxy hEq => (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          (by simpa only [discCoreMap4D_eq_core] using hEq)).mpr
          (st2.hW'_transverse k k x y (fun h => hxy (congrArg Prod.snd h))))).1
    hW'_small := st2.hW'_small, hW'_lf := st2.hW'_lf
    hW'_central_collar := st2.hW'_central_collar, hW'_foreign_collar := st2.hW'_foreign_collar
    hW'_q_ev := st2.hW'_q_ev, hW'_own_bodyPunc := st2.hW'_own_bodyPunc
    hW'_foreign_bodyPunc := st2.hW'_foreign_bodyPunc, hW'_transverse := st2.hW'_transverse
    hW'_no_triple := st2.hW'_no_triple, hW'_outer_meridian_disj := st2.hW'_outer_meridian_disj
    sym_hit_unique := fun k => ⟨pre.x_sym k, st2.hW'_sym_hit k,
      by rw [hrefl k]; exact st2.hW'_sym_tr k,
      fun u y hEq => st2.hW'_sym_uniq_own k u y ((hcp k u).symm.trans hEq)⟩
    sym_off_diag := hOff, cap_whitney_transverse := st2.cap_whitney_transverse
    hW'_env_small_fine := st2.hW'_env_small_fine, hW'_band_self_avoid := st2.hW'_band_self_avoid
    hW'_bodyDisc_eq := st2.hW'_bodyDisc_eq, cap_avoid_W'_dp := st2.cap_avoid_W'_dp
    W'_avoid_U_segs := st2.W'_avoid_U_segs, W'_avoid_U_M_par_hits := st2.W'_avoid_U_M_par_hits
    sym_model_disj_own_caps := hOwn
    sym_transverse_U_caps := hStab.sym_transverse_U_caps
    sym_transverse_sym := hStab.sym_transverse_sym
    sym_pair_fill_U := hStab.sym_pair_fill_U_reflect hNP
    sym_pair_fill_sym := hStab.sym_pair_fill_sym_reflect hNP }⟩

/-- **Literal `P1AWhitneyCompletionHyp_v5_canon` Corollary**:
Closes Frontier #2 from `SwarmV5FinalM3Hyp` alone given any `(fb, pre)` witness satisfying the
two 1-line named seam conditions (`SwarmW13Part2CNeck0Clear` + `SwarmW13Part2CNorthPoleClear`). -/
theorem swarmW13_part2C_p1a_of_M3_and_neck0_northPoleClear
    (hBaseM1 : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
      (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))),
      ∃ (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb),
        SwarmW13Part2CNeck0Clear fb pre ∧ SwarmW13Part2CNorthPoleClear fb pre)
    (hM3 : SwarmV5FinalM3Hyp) :
    P1AWhitneyCompletionHyp_v5_canon := by
  apply swarmV5_p1aWhitneyCompletionHyp_v5_canon_of_caps
  intro η_fill M _ _ _ _ r K ι P A
  obtain ⟨fb, pre, hNeck0, hNP⟩ := hBaseM1 η_fill P A
  obtain ⟨m2⟩ := swarmW13_part2C_finalM2_of_neck0_and_northPoleClear fb pre hNeck0 hNP
  obtain ⟨caps⟩ := hM3 η_fill P A fb pre m2
  exact ⟨m2.S3', fb.B.hcoreF, fun i => by change (fb.B.S3.S.G' i).core = _; rw [fb.B.hG_eq], ⟨caps⟩⟩

end FinalM2Closure

end Poincare4DModern.Core
