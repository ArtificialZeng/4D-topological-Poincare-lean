import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_04HToFinalSeal_Part2A_LocalPatchTransportAndR2Audit4D

/-!
# Frontier #2 Final Seal — Part 2B1: Multi-Sphere Ribbon Push-Off Engine (`SwarmW13M2Stage1Push`)

Given `base : SwarmV5PreparedBase_R2 η_fill P A` and ANY audited pre-contraction family
`pre : SwarmW13M1PreSymFamily base`, unconditionally constructs (`swarmW13_exists_m2_stage1Push`):
1. Uniformly small `ε_sym k ∈ (0, min (1/4) (pre.ηM_sym k / 2)]` across all `k : base.B.S3.S.κ`,
2. Regular manifold symmetric contraction 2-spheres
   `sym₀ k : SwarmW13SymContractionSphere (pre.C_par k) (pre.MA_par k) (pre.MB_par k) (ε_sym k) (pre.ηM_sym k)`,
3. Globally `C^∞`, everywhere-regular domain-localized pushed Whitney discs
   `W₁ l : CInfFramedDisc (base.B.S3.S.b_W l)` obtained via `Part1E` (`swarmW13_exists_singleHit_stage01`,
   `swarmW13_thin_disc_in_balls`, `swarmW13_piecewise_diffeo_disc`) and `Part1F`
   (`swarmW13_singleHit_finishB`, `swarmW13_singleHit_finishA`), satisfying:
   - Exact framing preservation on `{base.B.S3.bandStart l ≤ ‖p.1‖}` AND on open balls around
     `x_q l` (`pkg.q l`) and `pre.x_sym l` (`pre.sym_q l`),
   - Exact star-union containment `Set.range (W₁ l).framing ⊆ Set.range (W₀ l).framing ∪ ⋃ env`,
     giving `HasControlDiameter r (stage4PieceRadius_A3 η_fill)` and global `LocallyFinite`,
   - Exact unique transverse hit `(W₁ k).core (pre.x_sym k) = pre.sym_q k` and global core clearance
     `∀ l k x u, (sym₀ k).sphere.core u = (W₁ l).core x → l = k ∧ x = pre.x_sym k ∧ u = symHitPole`,
   - Complete clearances from `stage3WhitneyObstacle`, all `outerCollar`, all `orig_body_punc`,
     all raw outer meridians `{1/2 ≤ ‖p.1‖}`, and all protected Whitney bands.

Part 2B2 applies cutoff collar-preserving general position (`09B1`) + full-framing sphere thinning
(`Part2A`) to close `SwarmW13M2Hyp` unconditionally.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Stage1PushHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
lemma swarmW13_locallyFinite_finite_inter_compact {ι : Type*}
    {f : ι → Set M} (hf : LocallyFinite f) {C : Set M} (hC : IsCompact C) :
    {i : ι | (C ∩ f i).Nonempty}.Finite := by
  classical
  have hcov : ∀ x ∈ C, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ {i : ι | (U ∩ f i).Nonempty}.Finite := by
    intro x _
    obtain ⟨U, hU_nhds, hU_fin⟩ := hf x
    obtain ⟨V, hVU, hVo, hxV⟩ := _root_.mem_nhds_iff.mp hU_nhds
    exact ⟨V, hVo, hxV, hU_fin.subset fun i hi => hi.mono fun z hz => ⟨hz.2, hVU hz.1⟩⟩
  choose U hVo hxU hUfin using fun x : C => hcov x.1 x.2
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun x : C => U x) (fun x => hVo x)
    fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  refine (s.finite_toSet.biUnion fun x _ => hUfin x).subset ?_
  rintro i ⟨y, hyC, hyf⟩
  obtain ⟨x, hxs, hyU⟩ := Set.mem_iUnion₂.mp (hs hyC)
  exact Set.mem_iUnion₂.mpr ⟨x, hxs, y, hyU, hyf⟩

omit [SecondCountableTopology M] in
/-- Transverse intersections of two compact regular framed discs whose hits lie in `OpenD2 × OpenD2`
form a finite set. -/
lemma swarmW13_finite_transverse_disc_hits (orient : SmoothOrientation4D M)
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (D : CInfFramedDisc b₁) (E : CInfFramedDisc b₂)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hint : ∀ x y : ClosedD2, D.core x = E.core y → ‖(x : Euc 2)‖ < 1 ∧ ‖(y : Euc 2)‖ < 1)
    (htr : ∀ x y : ClosedD2, IsManifoldTransverseAt 4 (discCoreMap4D D) (discCoreMap4D E) x.1 y.1) :
    {p : ClosedD2 × ClosedD2 | D.core p.1 = E.core p.2}.Finite := by
  let b₁e : FramedDiskBoundary M (∅ : Set M) := {
    map := b₁.map
    isEmbedding := b₁.isEmbedding
    disjoint_obstacle := disjoint_empty _ }
  let b₂e : FramedDiskBoundary M (∅ : Set M) := {
    map := b₂.map
    isEmbedding := b₂.isEmbedding
    disjoint_obstacle := disjoint_empty _ }
  let De : CInfFramedDisc b₁e := {
    framing := D.framing
    agrees_boundary := D.agrees_boundary
    disjoint_K := disjoint_empty _
    locally_injective := D.locally_injective
    extMap := D.extMap
    contMDiff_extMap := D.contMDiff_extMap
    extMap_eq := D.extMap_eq }
  let Ee : CInfFramedDisc b₂e := {
    framing := E.framing
    agrees_boundary := E.agrees_boundary
    disjoint_K := disjoint_empty _
    locally_injective := E.locally_injective
    extMap := E.extMap
    contMDiff_extMap := E.contMDiff_extMap
    extMap_eq := E.extMap_eq }
  exact (disc_pert_transverse_stability_disc orient orient.chartSign_locallyConstant
    De hD_bij Ee hint (fun x y hEq =>
      (manifoldTransverseSign4D_ne_zero_iff_transverse orient
        (by simpa only [discCoreMap4D_eq_core] using hEq)).mpr (htr x y))).1

lemma swarmW13_symCore_eq_zero_of_abs_le (ε : ℝ) {q : Euc 3}
    (hq1 : |q 1| ≤ 3 / 4) (hq2 : |q 2| ≤ 3 / 4) :
    symCore ε q = symCore 0 q := by
  have h1 := symB2_eq_zero (show |q 1| ≤ 13 / 16 by linarith)
  have h2 := symB2_eq_zero (show |q 2| ≤ 13 / 16 by linarith)
  ext i; fin_cases i <;> simp [symCore, h1, h2]

lemma swarmW13_symCore_zero_mem_closedBall2 (q : SphereS2) :
    symCore 0 q.1 ∈ Metric.closedBall (0 : Euc4) 2 := by
  rw [mem_closedBall_zero_iff]
  have hsq := sphereS2_coord_sq_sum q
  have hq0 : |q.1 0| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 1), sq_nonneg (q.1 2)])
  have hq1 : |q.1 1| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 2)])
  have hq2 : |q.1 2| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1)])
  have hb1z := symB1_bounds (q.1 2); have hb1y := symB1_bounds (q.1 1)
  have hb2z := symB2_bounds (q.1 2); have hb2y := symB2_bounds (q.1 1)
  have hc0 : |symCore 0 q.1 0| ≤ 1 := by
    change |(1 - symB1 (q.1 2)) * q.1 0 - symB1 (q.1 2)| ≤ 1
    calc _ ≤ |(1 - symB1 (q.1 2)) * q.1 0| + |symB1 (q.1 2)| := abs_sub _ _
      _ = (1 - symB1 (q.1 2)) * |q.1 0| + symB1 (q.1 2) := by
          rw [abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hb1z.1]
      _ ≤ 1 := by nlinarith
  have hc1 : |symCore 0 q.1 1| ≤ 1 := by
    change |(1 - symB2 (q.1 2)) * q.1 2 + 0 * (symB2 (q.1 2) * symSign (q.1 2))| ≤ 1
    rw [zero_mul, add_zero, abs_mul, abs_of_nonneg (by linarith)]; nlinarith
  have hc2 : |symCore 0 q.1 2| ≤ 1 := by
    change |(1 - symB1 (q.1 1)) * q.1 0 - symB1 (q.1 1)| ≤ 1
    calc _ ≤ |(1 - symB1 (q.1 1)) * q.1 0| + |symB1 (q.1 1)| := abs_sub _ _
      _ = (1 - symB1 (q.1 1)) * |q.1 0| + symB1 (q.1 1) := by
          rw [abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hb1y.1]
      _ ≤ 1 := by nlinarith
  have hc3 : |symCore 0 q.1 3| ≤ 1 := by
    change |(1 - symB2 (q.1 1)) * q.1 1 + 0 * (symB2 (q.1 1) * symSign (q.1 1))| ≤ 1
    rw [zero_mul, add_zero, abs_mul, abs_of_nonneg (by linarith)]; nlinarith
  have hnsq : ‖symCore 0 q.1‖ ^ 2 ≤ 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_le_sq_of_abs_le hc0, sq_le_sq_of_abs_le hc1,
      sq_le_sq_of_abs_le hc2, sq_le_sq_of_abs_le hc3]
  nlinarith [norm_nonneg (symCore 0 q.1)]

/-- Open neighborhood of `symHitPole = (1, 0, 0)` on `SphereS2` where `symCore ε = symCore 0`
identically for ALL `ε` and `S.sphere.core q = C.scaledEmbed (symCore 0 q.1)`! -/
def symPoleOpenNbhd : Set SphereS2 :=
  {q : SphereS2 | |q.1 1| < 3 / 4 ∧ |q.1 2| < 3 / 4 ∧ 1 / 128 < symRadSqB q.1 ∧ 1 / 128 < symRadSqA q.1}

lemma isOpen_symPoleOpenNbhd : IsOpen symPoleOpenNbhd :=
  (isOpen_lt ((contDiff_euc3_coord 1).continuous.comp continuous_subtype_val).abs continuous_const).inter <|
    (isOpen_lt ((contDiff_euc3_coord 2).continuous.comp continuous_subtype_val).abs continuous_const).inter <|
      (isOpen_lt continuous_const (contDiff_symRadSqB.continuous.comp continuous_subtype_val)).inter
        (isOpen_lt continuous_const (contDiff_symRadSqA.continuous.comp continuous_subtype_val))

lemma symHitPole_mem_symPoleOpenNbhd : symHitPole ∈ symPoleOpenNbhd := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [symHitPole]
  · simp [symHitPole]
  · simp [symRadSqB, symHitPole, symAxisB, symB2_eq_zero (by norm_num : |(0 : ℝ)| ≤ 13 / 16)]; norm_num
  · simp [symRadSqA, symHitPole, symAxisA, symB2_eq_zero (by norm_num : |(0 : ℝ)| ≤ 13 / 16)]; norm_num

lemma symHitPole_radSq_ge : 1 / 64 ≤ symRadSqB symHitPole.1 ∧ 1 / 64 ≤ symRadSqA symHitPole.1 := by
  constructor
  · simp [symRadSqB, symHitPole, symAxisB, symB2_eq_zero (by norm_num : |(0 : ℝ)| ≤ 13 / 16)]; norm_num
  · simp [symRadSqA, symHitPole, symAxisA, symB2_eq_zero (by norm_num : |(0 : ℝ)| ≤ 13 / 16)]; norm_num

omit [SecondCountableTopology M] in
/-- For ANY `SwarmW13SymContractionSphere` (at ANY `ε`), `swarmV5SphereCoreAt S.sphere symHitPole`
agrees identically on a neighborhood of `0 : Euc 2` with the `ε`-independent `symCore 0` map! -/
lemma swarmW13_sphereCoreAt_symHitPole_evEq
    {K : Set M} {C : SmoothChart4D M K} {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M) :
    swarmV5SphereCoreAt S.sphere symHitPole =ᶠ[𝓝 (0 : Euc 2)]
      (fun v : Euc 2 => C.scaledEmbed (symCore 0 (sphereReflectTo symHitPole (sphereS2HemispherePlus v)))) := by
  let ψ : Euc 2 → SphereS2 := fun v =>
    ⟨sphereReflectTo symHitPole (sphereS2HemispherePlus v),
      sphereReflectTo_mem_sphere symHitPole (sphereS2HemispherePlus_mem_sphere v)⟩
  have hψ_cont : Continuous ψ :=
    ((continuous_sphereReflectTo symHitPole).comp contDiff_sphereS2HemispherePlus.continuous).subtype_mk _
  have hψ0 : ψ 0 = symHitPole := by
    apply Subtype.ext
    change sphereReflectTo symHitPole (sphereS2HemispherePlus 0) = symHitPole.1
    have h0 : sphereS2HemispherePlus 0 = northPoleS2.1 := by
      ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]
    rw [h0, sphereReflectTo_northPole]
  have hnhds : ψ ⁻¹' symPoleOpenNbhd ∈ 𝓝 (0 : Euc 2) :=
    hψ_cont.continuousAt.preimage_mem_nhds
      (isOpen_symPoleOpenNbhd.mem_nhds (by rw [hψ0]; exact symHitPole_mem_symPoleOpenNbhd))
  filter_upwards [hnhds] with v hv
  change S.sphere.extMap ((ψ v).1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2).1) = _
  rw [S.sphere.extMap_eq (ψ v) ⟨0, mem_closedBall_self zero_le_one⟩,
    S.model_agree (ψ v) ⟨0, mem_closedBall_self zero_le_one⟩ hv.2.2.1 hv.2.2.2,
    symModel_zero, swarmW13_symCore_eq_zero_of_abs_le ε hv.1.le hv.2.1.le]

omit [SecondCountableTopology M] in
/-- Every point `S.sphere.core q` lies in either the A-cap, the B-cap (at normal radius `ε / η_M`),
or `C.scaledEmbed (symCore ε q.1)` with `1/128 < symRadSqB q.1 ∧ 1/128 < symRadSqA q.1`. -/
lemma swarmW13_symSphere_core_cases
    {K : Set M} {C : SmoothChart4D M K} {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (hε0 : 0 < ε) (hηM : 0 < η_M)
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M) (q : SphereS2) :
    S.sphere.core q ∈ M_A.framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / η_M} ∨
    S.sphere.core q ∈ M_B.framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / η_M} ∨
    (1 / 128 < symRadSqB q.1 ∧ 1 / 128 < symRadSqA q.1 ∧
      S.sphere.core q = C.scaledEmbed (symCore ε q.1)) := by
  by_cases hB : symRadSqB q.1 ≤ 1 / 128
  · right; left
    have hB64 : symRadSqB q.1 ≤ 1 / 64 := hB.trans (by norm_num)
    obtain ⟨hz, hax0, hrad⟩ := sphereS2_of_symRadSqB_le (hB64.trans (by norm_num))
    have hss : symSignSmooth (q.1 2) = symSign (q.1 2) := symSignSmooth_eq_symSign (by linarith)
    have hcl0 : swarmClamp2D (0 : Euc 2) = 0 := swarmClamp2D_eq_self (by simp)
    let u : Euc 2 := WithLp.toLp 2 ![8 * q.1 0, 8 * q.1 1]
    let v : Euc 2 := WithLp.toLp 2 ![0, symSign (q.1 2) * (ε / η_M)]
    have hu_sq : ‖u‖ ^ 2 = 64 * symRadSqB q.1 := by rw [norm_sq_toLp2, hrad]; ring
    have hu_le : ‖u‖ ≤ 1 := by nlinarith [norm_nonneg u]
    have hv_norm : ‖v‖ = ε / η_M := by
      have hs : symSign (q.1 2) ^ 2 = 1 := by rw [← sq_abs (symSign (q.1 2)), abs_symSign, one_pow]
      have hsq : ‖v‖ ^ 2 = (ε / η_M) ^ 2 := by rw [norm_sq_toLp2]; nlinarith
      nlinarith [norm_nonneg v, div_nonneg hε0.le hηM.le]
    have hv_le : ‖v‖ ≤ 1 := by
      rw [hv_norm]; exact (div_le_one hηM).mpr (by linarith [S.ε_bound, S.η_pos])
    let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_le⟩, ⟨v, mem_closedBall_zero_iff.mpr hv_le⟩)
    refine ⟨p, hv_norm.le, ?_⟩
    change M_B.framing p = S.sphere.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [S.capB_agree q ⟨0, mem_closedBall_self zero_le_one⟩ hB64, ← M_B.extMap_eq p]
    congr 1; ext i; fin_cases i <;>
      simp [symCapArgB, handleToEuc4, euc2ProdToEuc4, mkEuc4, p, u, v, hcl0, hax0, hss]
  · push Not at hB
    by_cases hA : symRadSqA q.1 ≤ 1 / 128
    · left
      have hA64 : symRadSqA q.1 ≤ 1 / 64 := hA.trans (by norm_num)
      obtain ⟨hy, hax0, hrad⟩ := sphereS2_of_symRadSqA_le (hA64.trans (by norm_num))
      have hss : symSignSmooth (q.1 1) = symSign (q.1 1) := symSignSmooth_eq_symSign (by linarith)
      have hcl0 : swarmClamp2D (0 : Euc 2) = 0 := swarmClamp2D_eq_self (by simp)
      let u : Euc 2 := WithLp.toLp 2 ![8 * q.1 0, 8 * q.1 2]
      let v : Euc 2 := WithLp.toLp 2 ![0, symSign (q.1 1) * (ε / η_M)]
      have hu_sq : ‖u‖ ^ 2 = 64 * symRadSqA q.1 := by rw [norm_sq_toLp2, hrad]; ring
      have hu_le : ‖u‖ ≤ 1 := by nlinarith [norm_nonneg u]
      have hv_norm : ‖v‖ = ε / η_M := by
        have hs : symSign (q.1 1) ^ 2 = 1 := by rw [← sq_abs (symSign (q.1 1)), abs_symSign, one_pow]
        have hsq : ‖v‖ ^ 2 = (ε / η_M) ^ 2 := by rw [norm_sq_toLp2]; nlinarith
        nlinarith [norm_nonneg v, div_nonneg hε0.le hηM.le]
      have hv_le : ‖v‖ ≤ 1 := by
        rw [hv_norm]; exact (div_le_one hηM).mpr (by linarith [S.ε_bound, S.η_pos])
      let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_le⟩, ⟨v, mem_closedBall_zero_iff.mpr hv_le⟩)
      refine ⟨p, hv_norm.le, ?_⟩
      change M_A.framing p = S.sphere.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [S.capA_agree q ⟨0, mem_closedBall_self zero_le_one⟩ hA64, ← M_A.extMap_eq p]
      congr 1; ext i; fin_cases i <;>
        simp [symCapArgA, handleToEuc4, euc2ProdToEuc4, mkEuc4, p, u, v, hcl0, hax0, hss]
    · push Not at hA
      right; right
      refine ⟨hB, hA, ?_⟩
      change S.sphere.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = _
      rw [S.model_agree q ⟨0, mem_closedBall_self zero_le_one⟩ hB hA, symModel_zero]

omit [SecondCountableTopology M] in
/-- Universal `ε`-threshold avoiding `C.scaledEmbed '' ((fun q => symCore ε q.1) '' Q)` for ANY
compact `Q ⊆ SphereS2` and closed `A ⊂ M` disjoint from the `ε = 0` image. -/
lemma swarmW13_exists_eps_avoid_symCore_on_compact
    {K : Set M} (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    {Q : Set SphereS2} (hQ_cpt : IsCompact Q)
    {A : Set M} (hA_cl : IsClosed A)
    (hA_disj : Disjoint A (C.scaledEmbed '' ((fun q : SphereS2 => symCore 0 q.1) '' Q))) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
        Disjoint A (C.scaledEmbed '' ((fun q : SphereS2 => symCore ε q.1) '' Q)) := by
  let U : Set Euc4 := Metric.ball (0 : Euc4) 4 ∩ C.scaledEmbed ⁻¹' Aᶜ
  have hC_cont : ContinuousOn C.scaledEmbed (Metric.ball (0 : Euc4) 4) :=
    (OpenChart4D_A4.ofSmoothChart4D C hR).smooth_on.continuousOn
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]
    intro z ⟨hz4, hzA⟩
    have hcont : ContinuousAt C.scaledEmbed z := hC_cont.continuousAt (Metric.isOpen_ball.mem_nhds hz4)
    exact Metric.mem_nhds_iff.mp (Filter.inter_mem (Metric.isOpen_ball.mem_nhds hz4)
      (hcont.preimage_mem_nhds (hA_cl.isOpen_compl.mem_nhds hzA)))
  let S0 : Set Euc4 := (fun q : SphereS2 => symCore 0 q.1) '' Q
  have hS0_cpt : IsCompact S0 :=
    hQ_cpt.image ((contDiff_symCore 0).continuous.comp continuous_subtype_val)
  have hS0_sub : S0 ⊆ U := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) (symCore_mem_ball3 le_rfl (by norm_num) q), ?_⟩
    exact fun hA => Set.disjoint_left.mp hA_disj hA ⟨symCore 0 q.1, ⟨q, hq, rfl⟩, rfl⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hS0_cpt.exists_thickening_subset_open hU_open hS0_sub
  refine ⟨min (δ / 4) (1 / 4), lt_min (by positivity) (by norm_num), fun {ε} hε0 hεle => ?_⟩
  rw [Set.disjoint_right]
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ hA
  have hmem : symCore ε q.1 ∈ Metric.thickening δ S0 := by
    refine Metric.mem_thickening_iff.mpr ⟨symCore 0 q.1, ⟨q, hq, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have h1 := symCore_sub_zero_norm_le hε0.le q.1
    have h2 : ε ≤ δ / 4 := hεle.trans (min_le_left _ _)
    linarith
  exact (hδ_sub hmem).2 hA

/-- Pure Euclidean algebra: on `‖u‖ < 15/16`, `symFlatMeridianB η_M (u, 0)` avoids `symNeckSet 0`,
`symRibBoxA`, and `cliffordParam 1 (0, 0)`. -/
lemma swarmW13_symFlatB_core_avoid_neck0_ribA_pole {η_M : ℝ} {u : ClosedD2}
    (hu_lt : ‖(u : Euc 2)‖ < 15 / 16) :
    let z : Euc4 := symFlatMeridianB η_M (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    z ∉ symNeckSet 0 ∧ z ∉ symRibBoxA ∧ z ≠ DiffTop.cliffordParam 1 (0, 0) := by
  intro z
  have hu0 : |u.1 0| < 15 / 16 := lt_of_le_of_lt (PiLp.norm_apply_le u.1 (0 : Fin 2)) hu_lt
  have hu1 : |u.1 1| < 15 / 16 := lt_of_le_of_lt (PiLp.norm_apply_le u.1 (1 : Fin 2)) hu_lt
  have hz0 : z 0 = -1 := by simp [z, symFlatMeridianB]
  have hz2 : z 2 = (1 / 8 : ℝ) * u.1 0 := by simp [z, symFlatMeridianB]
  have hz3 : z 3 = (1 / 8 : ℝ) * u.1 1 := by simp [z, symFlatMeridianB]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨q, ⟨hBq, _⟩, hEq⟩
    have hqy : |q.1 1| ≤ 3 / 4 := by
      by_contra hgt; push Not at hgt
      by_cases h13 : |q.1 1| ≤ 13 / 16
      · have h3 : symCore 0 q.1 3 = q.1 1 := by simp [symCore, symB2_eq_zero h13]
        have := congrArg (fun w : Euc4 => w 3) hEq; rw [h3, hz3] at this
        have hab : |q.1 1| = (1 / 8 : ℝ) * |u.1 1| := by
          rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
        linarith
      · push Not at h13
        have h2 : symCore 0 q.1 2 = -1 := by simp [symCore, symB1_eq_one h13.le]
        have := congrArg (fun w : Euc4 => w 2) hEq; rw [h2, hz2] at this
        linarith [(abs_lt.mp hu0).1]
    have hq0 : q.1 0 = (1 / 8 : ℝ) * u.1 0 := by
      have h2 : symCore 0 q.1 2 = q.1 0 := by simp [symCore, symB1_eq_zero hqy]
      have := congrArg (fun w : Euc4 => w 2) hEq; rw [h2, hz2] at this; exact this
    have hq1 : q.1 1 = (1 / 8 : ℝ) * u.1 1 := by
      have h3 : symCore 0 q.1 3 = q.1 1 := by
        simp [symCore, symB2_eq_zero (show |q.1 1| ≤ 13 / 16 by linarith)]
      have := congrArg (fun w : Euc4 => w 3) hEq; rw [h3, hz3] at this; exact this
    have hsum_sq : q.1 0 ^ 2 + q.1 1 ^ 2 < 1 / 64 := by
      have hu_sq : u.1 0 ^ 2 + u.1 1 ^ 2 = ‖(u : Euc 2)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have hlt : ‖(u : Euc 2)‖ ^ 2 < (15 / 16 : ℝ) ^ 2 := by nlinarith [norm_nonneg (u : Euc 2)]
      rw [hq0, hq1]; nlinarith
    have hq2_gt : 7 / 8 < |q.1 2| := by
      have hsq := sphereS2_coord_sq_sum q
      have h2sq : (7 / 8 : ℝ) ^ 2 < q.1 2 ^ 2 := by linarith
      rw [← sq_abs (q.1 2)] at h2sq; nlinarith [abs_nonneg (q.1 2)]
    have hax : symAxisB (q.1 2) = 0 := by simp [symAxisB, symB2_eq_one hq2_gt.le]
    have hrB : symRadSqB q.1 = q.1 0 ^ 2 + q.1 1 ^ 2 := by simp [symRadSqB, hax]
    linarith
  · intro hA
    have h2 := hA.2.1
    rw [hz2] at h2; linarith [(abs_lt.mp hu0).1]
  · intro hEq
    have h0 := congrArg (fun w : Euc4 => w 0) hEq
    rw [hz0] at h0; simp [DiffTop.cliffordParam] at h0; norm_num at h0

/-- Symmetric twin for `symFlatMeridianA η_M (u, 0)` on `‖u‖ < 15/16`. -/
lemma swarmW13_symFlatA_core_avoid_neck0_ribB_pole {η_M : ℝ} {u : ClosedD2}
    (hu_lt : ‖(u : Euc 2)‖ < 15 / 16) :
    let z : Euc4 := symFlatMeridianA η_M (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    z ∉ symNeckSet 0 ∧ z ∉ symRibBoxB ∧ z ≠ DiffTop.cliffordParam 1 (0, 0) := by
  intro z
  have hu0 : |u.1 0| < 15 / 16 := lt_of_le_of_lt (PiLp.norm_apply_le u.1 (0 : Fin 2)) hu_lt
  have hu1 : |u.1 1| < 15 / 16 := lt_of_le_of_lt (PiLp.norm_apply_le u.1 (1 : Fin 2)) hu_lt
  have hz0 : z 0 = (1 / 8 : ℝ) * u.1 0 := by simp [z, symFlatMeridianA]
  have hz1 : z 1 = (1 / 8 : ℝ) * u.1 1 := by simp [z, symFlatMeridianA]
  have hz2 : z 2 = -1 := by simp [z, symFlatMeridianA]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨q, ⟨_, hAq⟩, hEq⟩
    have hqz : |q.1 2| ≤ 3 / 4 := by
      by_contra hgt; push Not at hgt
      by_cases h13 : |q.1 2| ≤ 13 / 16
      · have h1 : symCore 0 q.1 1 = q.1 2 := by simp [symCore, symB2_eq_zero h13]
        have := congrArg (fun w : Euc4 => w 1) hEq; rw [h1, hz1] at this
        have hab : |q.1 2| = (1 / 8 : ℝ) * |u.1 1| := by
          rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
        linarith
      · push Not at h13
        have h0 : symCore 0 q.1 0 = -1 := by simp [symCore, symB1_eq_one h13.le]
        have := congrArg (fun w : Euc4 => w 0) hEq; rw [h0, hz0] at this
        linarith [(abs_lt.mp hu0).1]
    have hq0 : q.1 0 = (1 / 8 : ℝ) * u.1 0 := by
      have h0 : symCore 0 q.1 0 = q.1 0 := by simp [symCore, symB1_eq_zero hqz]
      have := congrArg (fun w : Euc4 => w 0) hEq; rw [h0, hz0] at this; exact this
    have hq2 : q.1 2 = (1 / 8 : ℝ) * u.1 1 := by
      have h1 : symCore 0 q.1 1 = q.1 2 := by
        simp [symCore, symB2_eq_zero (show |q.1 2| ≤ 13 / 16 by linarith)]
      have := congrArg (fun w : Euc4 => w 1) hEq; rw [h1, hz1] at this; exact this
    have hsum_sq : q.1 0 ^ 2 + q.1 2 ^ 2 < 1 / 64 := by
      have hu_sq : u.1 0 ^ 2 + u.1 1 ^ 2 = ‖(u : Euc 2)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have hlt : ‖(u : Euc 2)‖ ^ 2 < (15 / 16 : ℝ) ^ 2 := by nlinarith [norm_nonneg (u : Euc 2)]
      rw [hq0, hq2]; nlinarith
    have hq1_gt : 7 / 8 < |q.1 1| := by
      have hsq := sphereS2_coord_sq_sum q
      have h1sq : (7 / 8 : ℝ) ^ 2 < q.1 1 ^ 2 := by linarith
      rw [← sq_abs (q.1 1)] at h1sq; nlinarith [abs_nonneg (q.1 1)]
    have hax : symAxisA (q.1 1) = 0 := by simp [symAxisA, symB2_eq_one hq1_gt.le]
    have hrA : symRadSqA q.1 = q.1 0 ^ 2 + q.1 2 ^ 2 := by simp [symRadSqA, hax]
    linarith
  · intro hB
    have h0 := hB.2.1
    rw [hz0] at h0; linarith [(abs_lt.mp hu0).1]
  · intro hEq
    have h2 := congrArg (fun w : Euc4 => w 2) hEq
    rw [hz2] at h2; simp [DiffTop.cliffordParam] at h2; norm_num at h2

lemma swarmW13_symFlat_core_mem_ball4 (η_M : ℝ) (u : ClosedD2) :
    symFlatMeridianB η_M (u, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ Metric.ball (0 : Euc4) 4 ∧
    symFlatMeridianA η_M (u, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ Metric.ball (0 : Euc4) 4 := by
  have hu0 : |u.1 0| ≤ 1 := (PiLp.norm_apply_le u.1 (0 : Fin 2)).trans (norm_le_one_of_closedD2 u)
  have hu1 : |u.1 1| ≤ 1 := (PiLp.norm_apply_le u.1 (1 : Fin 2)).trans (norm_le_one_of_closedD2 u)
  have h0sq : u.1 0 ^ 2 ≤ 1 := by simpa using sq_le_sq_of_abs_le hu0
  have h1sq : u.1 1 ^ 2 ≤ 1 := by simpa using sq_le_sq_of_abs_le hu1
  constructor <;> rw [mem_ball_zero_iff]
  · have hnsq : ‖symFlatMeridianB η_M (u, ⟨0, mem_closedBall_self zero_le_one⟩)‖ ^ 2 < 16 := by
      simp only [symFlatMeridianB, norm_sq_toLp4, PiLp.zero_apply, mul_zero, add_zero]; nlinarith
    nlinarith [norm_nonneg (symFlatMeridianB η_M (u, ⟨0, mem_closedBall_self zero_le_one⟩))]
  · have hnsq : ‖symFlatMeridianA η_M (u, ⟨0, mem_closedBall_self zero_le_one⟩)‖ ^ 2 < 16 := by
      simp only [symFlatMeridianA, norm_sq_toLp4, PiLp.zero_apply, mul_zero, add_zero]; nlinarith
    nlinarith [norm_nonneg (symFlatMeridianA η_M (u, ⟨0, mem_closedBall_self zero_le_one⟩))]

end Stage1PushHelpers

/-! ## Section 2: Packaged Multi-Sphere Ribbon Push-Off (`SwarmW13M2Stage1Push`) -/

section Stage1PushBuilder

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Dependently typed selector for `pre.MB_par k` (`true`) and `pre.MA_par k` (`false`). -/
def SwarmW13M1PreSymFamily.Mdisc
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {base : SwarmV5PreparedBase_R2 η_fill P A}
    (pre : SwarmW13M1PreSymFamily base) (k : base.B.S3.S.κ) :
    (side : Bool) → CInfFramedDisc (if side then pre.b_MB_par k else pre.b_MA_par k)
  | true => pre.MB_par k
  | false => pre.MA_par k

/-- Output of Part 2B1 (Multi-Sphere Ribbon Push-Off, before Part 2B2's cutoff `CrossGeneric_v4`
and full-framing sphere thinning): carries `ε_sym`, `sym₀`, and regular domain-localized pushed
Whitney discs `W₁` clearing ALL `sym₀ k.sphere.core` (off `pre.x_sym k` for `l = k`) while keeping
`{bandStart l ≤ ‖p.1‖}`, `ball (x_q l) r_q`, and `ball (pre.x_sym l) r_s` verbatim! -/
structure SwarmW13M2Stage1Push
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    (pre : SwarmW13M1PreSymFamily base) where
  ε_sym : base.B.S3.S.κ → ℝ
  hε_pos : ∀ k, 0 < ε_sym k
  hε_le : ∀ k, ε_sym k ≤ 1 / 4
  hε_le_ηM : ∀ k, ε_sym k ≤ pre.ηM_sym k / 2
  sym₀ : ∀ k, SwarmW13SymContractionSphere (pre.C_par k) (pre.MA_par k) (pre.MB_par k)
    (ε_sym k) (pre.ηM_sym k)
  W₁ : ∀ l, CInfFramedDisc (base.B.S3.S.b_W l)
  x_q : base.B.S3.S.κ → ClosedD2
  hx_q_hit : ∀ l, (base.B.S3.S.whitney l).core (x_q l) = base.B.S3.pkg.q l
  hx_q_lt_band : ∀ l, ‖(x_q l : Euc 2)‖ < base.B.S3.bandStart l
  hx_q_uniq : ∀ l m y, (base.B.S3.S.whitney m).core y = base.B.S3.pkg.q l → (m, y) = (l, x_q l)
  r_q : base.B.S3.S.κ → ℝ
  r_s : base.B.S3.S.κ → ℝ
  hr_q_pos : ∀ l, 0 < r_q l
  hr_s_pos : ∀ l, 0 < r_s l
  hW₁_bij : ∀ l (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((W₁ l).extMap (handleToEuc4 p)) ∘ (W₁ l).extMap) (handleToEuc4 p))
  hW₁_band_eq : ∀ l (p : StandardHandle), base.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖ →
    (W₁ l).framing p = (base.B.S3.S.whitney l).framing p
  hW₁_band_inner : ∀ l, ∃ R_in : ℝ, R_in < base.B.S3.bandStart l ∧
    ∀ p : StandardHandle, R_in ≤ ‖(p.1 : Euc 2)‖ →
      (W₁ l).framing p = (base.B.S3.S.whitney l).framing p
  hW₁_q_ball : ∀ l (p : StandardHandle), ‖(p.1 : Euc 2) - (x_q l).1‖ < r_q l →
    (W₁ l).framing p = (base.B.S3.S.whitney l).framing p
  hW₁_sym_ball : ∀ l (p : StandardHandle), ‖(p.1 : Euc 2) - (pre.x_sym l).1‖ < r_s l →
    (W₁ l).framing p = (base.B.S3.S.whitney l).framing p
  hW₁_rng_sub : ∀ l, Set.range (W₁ l).framing ⊆
    Set.range (base.B.S3.S.whitney l).framing ∪
      ⋃ k ∈ {k : base.B.S3.S.κ | (Set.range (base.B.S3.S.whitney l).framing ∩ pre.closedEnvelope k).Nonempty},
        pre.closedEnvelope k
  hW₁_small : ∀ l, HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range (W₁ l).framing)
  hW₁_lf : LocallyFinite fun l => Set.range (W₁ l).framing
  hW₁_sym_clear : ∀ l k (x : ClosedD2) (u : SphereS2),
    (sym₀ k).sphere.core u = (W₁ l).core x → l = k ∧ x = pre.x_sym k ∧ u = symHitPole
  hW₁_sym_hit : ∀ k, (W₁ k).core (pre.x_sym k) = pre.sym_q k
  hW₁_sym_tr : ∀ k, IsManifoldTransverseAt 4 (discCoreMap4D (W₁ k))
    (swarmV5SphereCoreAt (sym₀ k).sphere symHitPole) (pre.x_sym k).1 0
  hW₁_central_collar : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < 1 →
    (W₁ l).core x ∉ (base.B.S3.S.outerCollar l).collarMap '' outerCollarClosedHalf
  hW₁_foreign_collar : ∀ l m, l ≠ m →
    Disjoint (Set.range (W₁ l).core) (Set.range (base.B.S3.S.outerCollar m).collarMap)
  hW₁_own_bodyPunc : ∀ l (x : ClosedD2),
    (W₁ l).core x ∈ (base.B.S3.pkg.lift l).model.toThickened.thickening ∪
      Set.range (base.B.S3.pkg.lift l).punctureCap.disc.framing →
    (W₁ l).core x = (base.B.S3.S.whitney l).core x
  hW₁_foreign_bodyPunc : ∀ k l, k ≠ l →
    Disjoint (Set.range (W₁ l).core)
      ((base.B.S3.pkg.lift k).model.toThickened.thickening ∪
        Set.range (base.B.S3.pkg.lift k).punctureCap.disc.framing)
  hW₁_outer_meridian_disj : ∀ k l (b : Bool),
    Disjoint (Set.range (W₁ l).core)
      (base.B.S3.pkg.rawMeridianFraming k b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  hW₁_band_self_avoid : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < base.B.S3.bandStart l →
    (W₁ l).core x ∉ (base.B.S3.S.whitney l).framing '' {p : StandardHandle | base.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖}
  hW₁_outer_clear : ∀ k l, k ≠ l →
    Disjoint ((W₁ k).core '' {x : ClosedD2 | base.B.S3.bandStart k ≤ ‖(x : Euc 2)‖})
      (Set.range (W₁ l).framing)
  hW₁_self_central : ∀ l (x y : ClosedD2), x ≠ y → (W₁ l).core x = (W₁ l).core y →
    ‖(x : Euc 2)‖ < base.B.S3.bandStart l ∧ ‖(y : Euc 2)‖ < base.B.S3.bandStart l

set_option maxHeartbeats 3200000 in
/-- **Unconditional Multi-Sphere Ribbon Push-Off (`swarmW13_exists_m2_stage1Push`)**:
Given `base : SwarmV5PreparedBase_R2 η_fill P A` and ANY `pre : SwarmW13M1PreSymFamily base`,
executes Stages 0–2 across all finite hits of all Whitney discs against all parallel-copy
symmetric contraction spheres and produces a complete `SwarmW13M2Stage1Push base pre`! -/
theorem swarmW13_exists_m2_stage1Push
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    (pre : SwarmW13M1PreSymFamily base) :
    Nonempty (SwarmW13M2Stage1Push base pre) := by
  classical
  let κ := base.B.S3.S.κ
  let W₀ : ∀ l : κ, CInfFramedDisc (base.B.S3.S.b_W l) := base.B.S3.S.whitney
  let bS : κ → ℝ := base.B.S3.bandStart
  let Mcore : κ → Bool → ClosedD2 → M := fun k s u => (pre.Mdisc k s).core u
  -- 0. Basic compactness, closedness, and pole facts:
  have hCpar_cl2_cpt : ∀ k : κ, IsCompact ((pre.C_par k).scaledEmbed '' Metric.closedBall (0 : Euc4) 2) := fun k =>
    (isCompact_closedBall (0 : Euc4) 2).image_of_continuousOn
      ((OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)).smooth_on.continuousOn.mono
        (Metric.closedBall_subset_ball (by norm_num)))
  have hEnv_cpt : ∀ k : κ, IsCompact (pre.closedEnvelope k) := fun k =>
    ((isCompact_range (pre.MA_par k).framing.continuous).union
      (isCompact_range (pre.MB_par k).framing.continuous)).union (hCpar_cl2_cpt k)
  let CoreEnv : κ → Set M := fun k =>
    Set.range (pre.MA_par k).core ∪ Set.range (pre.MB_par k).core ∪
      (pre.C_par k).scaledEmbed '' Metric.closedBall (0 : Euc4) 2
  have hCoreEnv_sub : ∀ k, CoreEnv k ⊆ pre.closedEnvelope k := fun k => by
    refine Set.union_subset_union_left _ (Set.union_subset_union ?_ ?_)
    · rintro _ ⟨u, rfl⟩; exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
    · rintro _ ⟨u, rfl⟩; exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  have hCoreEnv_cl : ∀ k, IsClosed (CoreEnv k) := fun k =>
    (((isCompact_range (pre.MA_par k).core.continuous).union
      (isCompact_range (pre.MB_par k).core.continuous)).union (hCpar_cl2_cpt k)).isClosed
  have hCoreEnv_lf : LocallyFinite CoreEnv := pre.env_lf.subset hCoreEnv_sub
  have hObs_cl : IsClosed (stage3WhitneyObstacle P base.B.S3.S.F') := by
    refine P.isClosed_K_union_bdy.union ?_
    exact (base.B.hF_lf.subset fun i => by
      rintro _ ⟨x, rfl⟩; exact ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩).isClosed_iUnion
        fun i => (isCompact_range (base.B.S3.S.F' i).core.continuous).isClosed
  have hColAll_cl : IsClosed (⋃ m : κ, Set.range (base.B.S3.S.outerCollar m).collarMap) := by
    have : CompactSpace outerCollarAnnulus :=
      isCompact_iff_compactSpace.mp ((isCompact_univ : IsCompact (Set.univ : Set StandardHandle)).of_isClosed_subset
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm) (Set.subset_univ _))
    exact base.B.S3.S.outerCollar_lf.isClosed_iUnion fun m =>
      (isCompact_range (base.B.S3.S.outerCollar m).isEmbedding.continuous).isClosed
  have hBodyPunc_cpt : ∀ m : κ, IsCompact
      ((base.B.S3.pkg.lift m).model.toThickened.thickening ∪
        Set.range (base.B.S3.pkg.lift m).punctureCap.disc.framing) := fun m => by
    refine IsCompact.union ?_ (isCompact_range (base.B.S3.pkg.lift m).punctureCap.disc.framing.continuous)
    exact (base.B.S3.pkg.lift m).model.toThickened.isCompact_thickening
  have hBodyPunc_lf : LocallyFinite (fun m : κ =>
      (base.B.S3.pkg.lift m).model.toThickened.thickening ∪
        Set.range (base.B.S3.pkg.lift m).punctureCap.disc.framing) := by
    refine base.B.S3.pkg.CC.locally_finite.subset fun m => Set.union_subset ?_ ?_
    · exact (base.B.S3.pkg.lift m).body_in_ball2.trans
        ((Set.image_mono (Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4)))).trans
          ((base.B.S3.pkg.CC.chart m).chart.scaledEmbed_subset_imgBall (base.B.S3.pkg.CC.chart m).scale_four.le))
    · exact (base.B.S3.pkg.lift m).puncture_in_ball2.trans
        ((Set.image_mono (Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4)))).trans
          ((base.B.S3.pkg.CC.chart m).chart.scaledEmbed_subset_imgBall (base.B.S3.pkg.CC.chart m).scale_four.le))
  have hBodyPuncAll_cl : IsClosed (⋃ m : κ, (base.B.S3.pkg.lift m).model.toThickened.thickening ∪
      Set.range (base.B.S3.pkg.lift m).punctureCap.disc.framing) :=
    hBodyPunc_lf.isClosed_iUnion fun m => (hBodyPunc_cpt m).isClosed
  have hOuterMer_cpt : ∀ (m : κ) (b : Bool), IsCompact
      (base.B.S3.pkg.rawMeridianFraming m b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) := fun m b => by
    have hdom : IsCompact {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖} :=
      (isCompact_univ : IsCompact (Set.univ : Set StandardHandle)).of_isClosed_subset
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm) (Set.subset_univ _)
    cases b
    · exact hdom.image (base.B.S3.pkg.lift m).meridianA.framing.continuous
    · exact hdom.image (base.B.S3.pkg.lift m).meridianB.framing.continuous
  have hOuterMerAll_cl : IsClosed (⋃ m : κ, ⋃ b : Bool,
      base.B.S3.pkg.rawMeridianFraming m b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) := by
    have hlf : LocallyFinite (fun m : κ => ⋃ b : Bool,
        base.B.S3.pkg.rawMeridianFraming m b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) := by
      refine base.U.transverse_lf.subset fun m => Set.iUnion_subset fun b => ?_
      rintro _ ⟨p, hp, rfl⟩
      cases b
      · left; right; exact ⟨p, base.U.meridianA_tubed_outer_eq m p hp⟩
      · right; exact ⟨p, base.U.meridianB_tubed_outer_eq m p hp⟩
    exact hlf.isClosed_iUnion fun m =>
      isClosed_iUnion_of_finite fun b => (hOuterMer_cpt m b).isClosed
  have hWBand_cpt : ∀ m : κ, IsCompact
      ((W₀ m).framing '' {p : StandardHandle | bS m ≤ ‖(p.1 : Euc 2)‖}) := fun m =>
    ((isCompact_univ : IsCompact (Set.univ : Set StandardHandle)).of_isClosed_subset
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm) (Set.subset_univ _)).image
      (W₀ m).framing.continuous
  have hWBandAll_cl : IsClosed (⋃ m : κ, (W₀ m).framing '' {p : StandardHandle | bS m ≤ ‖(p.1 : Euc 2)‖}) :=
    (base.B.S3.S.whitney_lf.subset fun m => Set.image_subset_range _ _).isClosed_iUnion fun m =>
      (hWBand_cpt m).isClosed
  -- Extract private `x_q l` for each `l`:
  choose x_q hx_q_hit hx_q_pos hx_q_lt_band hx_q_uniq using base.B.S3.private_hit_room
  have hq_mem_body : ∀ l : κ, base.B.S3.pkg.q l ∈ (base.B.S3.pkg.lift l).model.toThickened.thickening := fun l => by
    have h1 : base.B.S3.pkg.q l ∈ ({base.B.S3.pkg.q l} : Set M) := Set.mem_singleton _
    rw [← base.B.S3.pkg.body_hit l] at h1
    exact (base.B.S3.pkg.lift l).model.toThickened.coreSurface_subset h1.1
  have hsymq_mem_cl2 : ∀ k : κ, pre.sym_q k ∈ (pre.C_par k).scaledEmbed '' Metric.closedBall (0 : Euc4) 2 := fun k => by
    refine ⟨DiffTop.cliffordParam 1 (0, 0), mem_closedBall_zero_iff.mpr ?_, rfl⟩
    have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [DiffTop.cliffordParam, Real.cos_zero, Real.sin_zero]; norm_num
    nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
  have hsymq_not_M : ∀ k l (side : Bool) (u : ClosedD2), pre.sym_q k ≠ Mcore l side u := by
    intro k l side u hEq
    by_cases hkl : k = l
    · subst hkl
      by_cases hu : ‖(u : Euc 2)‖ ≤ 1 / 2
      · apply pre.M_int_avoid_neck_rib k side u hu
        have hEq' : (if side then (pre.MB_par k).core else (pre.MA_par k).core) u = pre.sym_q k := by
          cases side <;> exact hEq.symm
        rw [hEq']
        refine ⟨symCore 0 symHitPole.1, Or.inl (Or.inl ⟨symHitPole, symHitPole_radSq_ge, rfl⟩), ?_⟩
        rw [symCore_at_hitPole]
      · push Not at hu
        let p0 : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hM_col : Mcore k side u = (pre.C_par k).scaledEmbed
            (if side then symFlatMeridianB (pre.ηM_sym k) p0 else symFlatMeridianA (pre.ηM_sym k) p0) := by
          cases side
          · exact pre.hMA_col k p0 hu.le
          · exact pre.hMB_col k p0 hu.le
        rw [hM_col] at hEq
        let oc := OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)
        have hcp_b4 : DiffTop.cliffordParam 1 (0, 0) ∈ Metric.ball (0 : Euc4) 4 := by
          rw [mem_ball_zero_iff]
          have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
            simp [DiffTop.cliffordParam, Real.cos_zero, Real.sin_zero]; norm_num
          nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
        have hfl_b4 : (if side then symFlatMeridianB (pre.ηM_sym k) p0 else symFlatMeridianA (pre.ηM_sym k) p0) ∈
            Metric.ball (0 : Euc4) 4 := by
          cases side
          · exact (swarmW13_symFlat_core_mem_ball4 (pre.ηM_sym k) u).2
          · exact (swarmW13_symFlat_core_mem_ball4 (pre.ηM_sym k) u).1
        have hzeq := oc.injective hcp_b4 hfl_b4 hEq
        cases side
        · have h2 := congrArg (fun w : Euc4 => w 2) hzeq
          simp [p0, DiffTop.cliffordParam, symFlatMeridianA] at h2; norm_num at h2
        · have h0 := congrArg (fun w : Euc4 => w 0) hzeq
          simp [p0, DiffTop.cliffordParam, symFlatMeridianB] at h0; norm_num at h0
    · refine Set.disjoint_left.mp (pre.sym_cap_avoid_foreign_chart l k (Ne.symm hkl)) ?_ (hsymq_mem_cl2 k)
      cases side
      · exact Or.inl ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hEq.symm⟩
      · exact Or.inr ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hEq.symm⟩
  -- 1. Finite hit set `Hits l` for every Whitney disc `W₀ l`:
  let Hits (l : κ) : Set (κ × Bool × ClosedD2 × ClosedD2) :=
    {h | (W₀ l).core h.2.2.1 = Mcore h.1 h.2.1 h.2.2.2}
  have hHit_bounds : ∀ l h, h ∈ Hits l →
      ‖(h.2.2.1 : Euc 2)‖ < bS l ∧ ‖(h.2.2.2 : Euc 2)‖ < 1 / 2 ∧
      h.2.2.1 ≠ x_q l ∧ h.2.2.1 ≠ pre.x_sym l := by
    intro l ⟨k, side, x, u⟩ hMem
    change (W₀ l).core x = Mcore k side u at hMem
    have hx_lt : ‖(x : Euc 2)‖ < bS l := by
      by_contra hge; push Not at hge
      refine Set.disjoint_left.mp (pre.env_avoid_whitney_band k l) ?_
        ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hge, rfl⟩
      change (W₀ l).core x ∈ _
      rw [hMem]
      cases side
      · exact Or.inl (Or.inl ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
      · exact Or.inl (Or.inr ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
    have hu_lt : ‖(u : Euc 2)‖ < 1 / 2 := by
      by_contra hge; push Not at hge
      exact (pre.W_avoid_chart_rib_and_Mcollar k l x).2 side u hge (by cases side <;> exact hMem)
    have hne_q : x ≠ x_q l := by
      rintro rfl
      refine Set.disjoint_left.mp (pre.env_avoid_orig_body_punc k l) ?_ (Or.inl (hq_mem_body l))
      rw [← hx_q_hit l, hMem]
      cases side
      · exact Or.inl (Or.inl ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
      · exact Or.inl (Or.inr ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
    have hne_s : x ≠ pre.x_sym l := by
      rintro rfl
      exact hsymq_not_M l k side u ((pre.x_sym_hit l).symm.trans hMem)
    exact ⟨hx_lt, hu_lt, hne_q, hne_s⟩
  have hHit_x_inj : ∀ l h₁ h₂, h₁ ∈ Hits l → h₂ ∈ Hits l → h₁.2.2.1 = h₂.2.2.1 → h₁ = h₂ := by
    intro l ⟨k₁, s₁, x₁, u₁⟩ ⟨k₂, s₂, x₂, u₂⟩ h₁ h₂ hxEq
    dsimp only at hxEq; subst hxEq
    have hEqM : Mcore k₁ s₁ u₁ = Mcore k₂ s₂ u₂ := h₁.symm.trans h₂
    have hcl := (pre.W_M_hit_clean l k₁ s₁ x₁ u₁ (by cases s₁ <;> exact h₁)).1
    by_cases hks : (k₁, s₁) = (k₂, s₂)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hks
      by_cases hu : u₁ = u₂
      · subst hu; rfl
      · exact absurd (pre.M_self_dp_in_bad k₁ s₁ u₁ u₂ hu (by cases s₁ <;> exact hEqM)).1 hcl
    · exact absurd (pre.M_cross_in_bad k₁ k₂ s₁ s₂ u₁ u₂ hks (by cases s₁ <;> cases s₂ <;> exact hEqM)) hcl
  have hHits_fin : ∀ l : κ, (Hits l).Finite := fun l => by
    let NearK : Set κ := {k : κ | (Set.range (W₀ l).core ∩ pre.closedEnvelope k).Nonempty}
    have hNearK_fin : NearK.Finite :=
      swarmW13_locallyFinite_finite_inter_compact pre.env_lf (isCompact_range (W₀ l).core.continuous)
    have hPair_fin : ∀ (k : κ) (s : Bool), {p : ClosedD2 × ClosedD2 | (W₀ l).core p.1 = Mcore k s p.2}.Finite := by
      intro k s
      have hint : ∀ x u : ClosedD2, (W₀ l).core x = Mcore k s u → ‖(x : Euc 2)‖ < 1 ∧ ‖(u : Euc 2)‖ < 1 := by
        intro x u hEq
        have hb := hHit_bounds l (k, s, x, u) hEq
        exact ⟨hb.1.trans ((base.B.S3.bandStart_lt_half l).trans (by norm_num)), hb.2.1.trans (by norm_num)⟩
      cases s
      · exact swarmW13_finite_transverse_disc_hits P.orient (W₀ l) (pre.MA_par k)
          (base.B.S3.S.whitney_bij_fderiv l) hint (pre.W_transverse_M l k false)
      · exact swarmW13_finite_transverse_disc_hits P.orient (W₀ l) (pre.MB_par k)
          (base.B.S3.S.whitney_bij_fderiv l) hint (pre.W_transverse_M l k true)
    have hU_fin : (⋃ k ∈ NearK, ⋃ s : Bool,
        (fun p : ClosedD2 × ClosedD2 => (k, s, p.1, p.2)) ''
          {p : ClosedD2 × ClosedD2 | (W₀ l).core p.1 = Mcore k s p.2}).Finite :=
      hNearK_fin.biUnion fun k _ => Set.finite_iUnion fun s => (hPair_fin k s).image _
    refine hU_fin.subset ?_
    rintro ⟨k, s, x, u⟩ hMem
    refine Set.mem_iUnion₂.mpr ⟨k, ⟨(W₀ l).core x, ⟨x, rfl⟩, ?_⟩,
      Set.mem_iUnion.mpr ⟨s, ⟨(x, u), hMem, rfl⟩⟩⟩
    rw [hMem]
    cases s
    · exact Or.inl (Or.inl ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
    · exact Or.inl (Or.inr ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
  -- 2. Positive separation radii `r_sep l h` and protected radii `r_q l`, `r_s l`:
  have hSep_ex : ∀ l : κ, ∃ (r_q_l r_s_l : ℝ) (r_sep : Hits l → ℝ),
      0 < r_q_l ∧ 0 < r_s_l ∧ (∀ h, 0 < r_sep h) ∧ (∀ h, r_sep h < 1) ∧
      (∀ h, ‖(h.1.2.2.1 : Euc 2)‖ + r_sep h < bS l) ∧
      (∀ h, r_sep h + r_q_l ≤ dist (h.1.2.2.1 : Euc 2) (x_q l).1) ∧
      (∀ h, r_sep h + r_s_l ≤ dist (h.1.2.2.1 : Euc 2) (pre.x_sym l).1) ∧
      (∀ h₁ h₂ : Hits l, h₁ ≠ h₂ → r_sep h₁ + r_sep h₂ ≤ dist (h₁.1.2.2.1 : Euc 2) (h₂.1.2.2.1 : Euc 2)) := by
    intro l
    let F : Finset (κ × Bool × ClosedD2 × ClosedD2) := (hHits_fin l).toFinset
    let Pts : Finset (Euc 2) := F.image (fun h => h.2.2.1.1) ∪ {(x_q l).1, (pre.x_sym l).1}
    let Dists : Finset ℝ :=
      ((Pts ×ˢ Pts).filter fun p => p.1 ≠ p.2).image (fun p => dist p.1 p.2) ∪
      F.image (fun h => bS l - ‖(h.2.2.1 : Euc 2)‖) ∪ {1 / 2}
    have hDists_ne : Dists.Nonempty := ⟨1 / 2, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
    have hDists_pos : ∀ d ∈ Dists, 0 < d := by
      intro d hd
      rcases Finset.mem_union.mp hd with hd1 | hd3
      · rcases Finset.mem_union.mp hd1 with hd_pair | hd_band
        · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hd_pair
          exact dist_pos.mpr (Finset.mem_filter.mp hab).2
        · obtain ⟨h, hhF, rfl⟩ := Finset.mem_image.mp hd_band
          exact sub_pos.mpr (hHit_bounds l h ((hHits_fin l).mem_toFinset.mp hhF)).1
      · rw [Finset.mem_singleton.mp hd3]; norm_num
    let δ : ℝ := (Dists.inf' hDists_ne id) / 4
    have hδ_pos : 0 < δ := by
      have : 0 < Dists.inf' hDists_ne id := (Finset.lt_inf'_iff hDists_ne).mpr hDists_pos
      dsimp only [δ]; linarith
    have hδ_le : ∀ d ∈ Dists, 4 * δ ≤ d := fun d hd => by
      have : Dists.inf' hDists_ne id ≤ d := Finset.inf'_le id hd
      dsimp only [δ]; linarith
    have hδ_lt1 : δ < 1 := by
      have := hδ_le (1 / 2) (Finset.mem_union_right _ (Finset.mem_singleton_self _)); linarith
    refine ⟨δ, δ, fun _ => δ, hδ_pos, hδ_pos, fun _ => hδ_pos, fun _ => hδ_lt1, ?_, ?_, ?_, ?_⟩
    · intro h
      have hmem : bS l - ‖(h.1.2.2.1 : Euc 2)‖ ∈ Dists :=
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨h.1, (hHits_fin l).mem_toFinset.mpr h.2, rfl⟩))
      linarith [hδ_le _ hmem]
    · intro h
      have hne : (h.1.2.2.1 : Euc 2) ≠ (x_q l).1 := fun heq =>
        (hHit_bounds l h.1 h.2).2.2.1 (Subtype.ext heq)
      have hmem : dist (h.1.2.2.1 : Euc 2) (x_q l).1 ∈ Dists := by
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨((h.1.2.2.1 : Euc 2), (x_q l).1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hne⟩, rfl⟩))
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨h.1, (hHits_fin l).mem_toFinset.mpr h.2, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      linarith [hδ_le _ hmem]
    · intro h
      have hne : (h.1.2.2.1 : Euc 2) ≠ (pre.x_sym l).1 := fun heq =>
        (hHit_bounds l h.1 h.2).2.2.2 (Subtype.ext heq)
      have hmem : dist (h.1.2.2.1 : Euc 2) (pre.x_sym l).1 ∈ Dists := by
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨((h.1.2.2.1 : Euc 2), (pre.x_sym l).1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hne⟩, rfl⟩))
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨h.1, (hHits_fin l).mem_toFinset.mpr h.2, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      linarith [hδ_le _ hmem]
    · intro h₁ h₂ hne
      have hxne : (h₁.1.2.2.1 : Euc 2) ≠ (h₂.1.2.2.1 : Euc 2) := fun heq =>
        hne (Subtype.ext (hHit_x_inj l h₁.1 h₂.1 h₁.2 h₂.2 (Subtype.ext heq)))
      have hmem : dist (h₁.1.2.2.1 : Euc 2) (h₂.1.2.2.1 : Euc 2) ∈ Dists := by
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨((h₁.1.2.2.1 : Euc 2), (h₂.1.2.2.1 : Euc 2)), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hxne⟩, rfl⟩))
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨h₁.1, (hHits_fin l).mem_toFinset.mpr h₁.2, rfl⟩)
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨h₂.1, (hHits_fin l).mem_toFinset.mpr h₂.2, rfl⟩)
      linarith [hδ_le _ hmem]
  choose r_q r_s r_sep hr_q_pos hr_s_pos hr_sep_pos hr_sep_lt1 hr_sep_band hr_sep_q hr_sep_s hr_sep_pw
    using hSep_ex
  -- 3. Run Stage 0–1 (`swarmW13_exists_singleHit_stage01`) at every hit `(l, h)`!
  let AvoidExtra (k : κ) (side : Bool) : Set M :=
    (⋃ k' ∈ {k' : κ | k' ≠ k}, CoreEnv k') ∪
    Set.range (Mcore k (!side)) ∪
    (pre.C_par k).scaledEmbed '' (symNeckSet 0 ∪ (if side then symRibBoxA else symRibBoxB)) ∪
    stage3WhitneyObstacle P base.B.S3.S.F' ∪
    (⋃ m : κ, Set.range (base.B.S3.S.outerCollar m).collarMap) ∪
    (⋃ m : κ, (base.B.S3.pkg.lift m).model.toThickened.thickening ∪
      Set.range (base.B.S3.pkg.lift m).punctureCap.disc.framing) ∪
    (⋃ m : κ, ⋃ b : Bool, base.B.S3.pkg.rawMeridianFraming m b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) ∪
    (⋃ m : κ, (W₀ m).framing '' {p : StandardHandle | bS m ≤ ‖(p.1 : Euc 2)‖})
  have hAvoidExtra_cl : ∀ k side, IsClosed (AvoidExtra k side) := fun k side => by
    have h1 : IsClosed (⋃ k' ∈ {k' : κ | k' ≠ k}, CoreEnv k') := by
      have : (⋃ k' ∈ {k' : κ | k' ≠ k}, CoreEnv k') = ⋃ k' : {k' : κ // k' ≠ k}, CoreEnv k'.1 := by
        ext x; simp
      rw [this]
      exact (hCoreEnv_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun k' => hCoreEnv_cl k'.1
    have h2 : IsClosed (Set.range (Mcore k (!side))) :=
      (isCompact_range (pre.Mdisc k (!side)).core.continuous).isClosed
    have h3 : IsClosed ((pre.C_par k).scaledEmbed '' (symNeckSet 0 ∪ (if side then symRibBoxA else symRibBoxB))) := by
      have hcpt : IsCompact (symNeckSet 0 ∪ (if side then symRibBoxA else symRibBoxB)) := by
        refine (isCompact_symNeckSet 0).union ?_
        cases side
        · exact isCompact_symRibBoxB
        · exact isCompact_symRibBoxA
      have hsub : symNeckSet 0 ∪ (if side then symRibBoxA else symRibBoxB) ⊆ Metric.ball (0 : Euc4) 4 := by
        refine Set.union_subset ?_ ?_
        · rintro _ ⟨q, _, rfl⟩
          exact Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) (symCore_mem_ball3 le_rfl (by norm_num) q)
        · cases side
          · exact symRibBoxB_subset_ball4
          · exact symRibBoxA_subset_ball4
      exact (hcpt.image_of_continuousOn
        ((OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)).smooth_on.continuousOn.mono hsub)).isClosed
    exact ((((((h1.union h2).union h3).union hObs_cl).union hColAll_cl).union hBodyPuncAll_cl).union
      hOuterMerAll_cl).union hWBandAll_cl
  have hAvoidExtra_disj : ∀ (k : κ) (side : Bool) (u : Euc 2) (hu : ‖u‖ < 15 / 16),
      u ∉ pre.M_bad k side →
      Mcore k side ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩ ∉ AvoidExtra k side := by
    intro k side u hu hnotB hmem
    let uD : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩
    have hM_in_env : Mcore k side uD ∈ pre.closedEnvelope k := by
      cases side
      · exact Or.inl (Or.inl ⟨(uD, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
      · exact Or.inl (Or.inr ⟨(uD, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
    rcases hmem with (((((((hFor | hOpp) | hMod) | hObs) | hCol) | hBP) | hOM) | hWB)
    · obtain ⟨k', hk'ne, hk'mem⟩ := Set.mem_iUnion₂.mp hFor
      rcases hk'mem with (⟨a, ha⟩ | ⟨a, ha⟩) | hCh
      · exact hnotB (pre.M_cross_in_bad k k' side false uD a (fun h => hk'ne (congrArg Prod.fst h).symm)
          (by cases side <;> exact ha.symm))
      · exact hnotB (pre.M_cross_in_bad k k' side true uD a (fun h => hk'ne (congrArg Prod.fst h).symm)
          (by cases side <;> exact ha.symm))
      · refine Set.disjoint_left.mp (pre.sym_cap_avoid_foreign_chart k k' hk'ne.symm) ?_ hCh
        cases side
        · exact Or.inl ⟨(uD, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
        · exact Or.inr ⟨(uD, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
    · obtain ⟨a, ha⟩ := hOpp
      have hne : (k, side) ≠ (k, !side) := by cases side <;> simp
      exact hnotB (pre.M_cross_in_bad k k side (!side) uD a hne (by cases side <;> exact ha.symm))
    · by_cases hu_half : ‖u‖ ≤ 1 / 2
      · refine pre.M_int_avoid_neck_rib k side uD hu_half ?_
        obtain ⟨z, hz, hzEq⟩ := hMod
        have hEq' : (if side then (pre.MB_par k).core else (pre.MA_par k).core) uD = (pre.C_par k).scaledEmbed z := by
          cases side <;> exact hzEq.symm
        refine ⟨z, ?_, hEq'.symm⟩
        rcases hz with hzN | hzR
        · exact Or.inl (Or.inl hzN)
        · cases side
          · exact Or.inl (Or.inr hzR)
          · exact Or.inr hzR
      · push Not at hu_half
        obtain ⟨z, hz, hzEq⟩ := hMod
        let p0 : StandardHandle := (uD, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hM_col : Mcore k side uD = (pre.C_par k).scaledEmbed
            (if side then symFlatMeridianB (pre.ηM_sym k) p0 else symFlatMeridianA (pre.ηM_sym k) p0) := by
          cases side
          · exact pre.hMA_col k p0 hu_half.le
          · exact pre.hMB_col k p0 hu_half.le
        rw [hM_col] at hzEq
        let oc := OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)
        have hz_b4 : z ∈ Metric.ball (0 : Euc4) 4 := by
          rcases hz with ⟨q, _, rfl⟩ | hzR
          · exact Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) (symCore_mem_ball3 le_rfl (by norm_num) q)
          · cases side
            · exact symRibBoxB_subset_ball4 hzR
            · exact symRibBoxA_subset_ball4 hzR
        have hfl_b4 : (if side then symFlatMeridianB (pre.ηM_sym k) p0 else symFlatMeridianA (pre.ηM_sym k) p0) ∈
            Metric.ball (0 : Euc4) 4 := by
          cases side
          · exact (swarmW13_symFlat_core_mem_ball4 (pre.ηM_sym k) uD).2
          · exact (swarmW13_symFlat_core_mem_ball4 (pre.ηM_sym k) uD).1
        have hzeq := oc.injective hz_b4 hfl_b4 hzEq
        rw [hzeq] at hz
        cases side
        · have hav := swarmW13_symFlatA_core_avoid_neck0_ribB_pole (η_M := pre.ηM_sym k) (u := uD) hu
          exact hz.elim hav.1 hav.2.1
        · have hav := swarmW13_symFlatB_core_avoid_neck0_ribA_pole (η_M := pre.ηM_sym k) (u := uD) hu
          exact hz.elim hav.1 hav.2.1
    · exact Set.disjoint_left.mp (pre.env_avoid_obs k) hM_in_env hObs
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hCol
      exact Set.disjoint_left.mp (pre.env_avoid_collar k m) hM_in_env hm
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hBP
      exact Set.disjoint_left.mp (pre.env_avoid_orig_body_punc k m) hM_in_env hm
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hOM
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hm
      exact Set.disjoint_left.mp (pre.env_avoid_outer_meridian k m b) hM_in_env hb
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hWB
      exact Set.disjoint_left.mp (pre.env_avoid_whitney_band k m) hM_in_env hm
  let AvoidInt (k : κ) (side : Bool) : Set M :=
    (pre.C_par k).scaledEmbed '' (symRibBoxB ∪ symRibBoxA ∪ symNeckSet 0) ∪
    Set.range (Mcore k (!side)) ∪
    (⋃ k' ∈ {k' : κ | k' ≠ k}, CoreEnv k')
  have hAvoidInt_cl : ∀ k side, IsClosed (AvoidInt k side) := fun k side => by
    have h1 : IsClosed ((pre.C_par k).scaledEmbed '' (symRibBoxB ∪ symRibBoxA ∪ symNeckSet 0)) := by
      have hcpt : IsCompact (symRibBoxB ∪ symRibBoxA ∪ symNeckSet 0) :=
        (isCompact_symRibBoxB.union isCompact_symRibBoxA).union (isCompact_symNeckSet 0)
      have hsub : symRibBoxB ∪ symRibBoxA ∪ symNeckSet 0 ⊆ Metric.ball (0 : Euc4) 4 :=
        Set.union_subset (Set.union_subset symRibBoxB_subset_ball4 symRibBoxA_subset_ball4)
          (by rintro _ ⟨q, _, rfl⟩
              exact Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) (symCore_mem_ball3 le_rfl (by norm_num) q))
      exact (hcpt.image_of_continuousOn
        ((OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)).smooth_on.continuousOn.mono hsub)).isClosed
    have h2 : IsClosed (Set.range (Mcore k (!side))) :=
      (isCompact_range (pre.Mdisc k (!side)).core.continuous).isClosed
    have h3 : IsClosed (⋃ k' ∈ {k' : κ | k' ≠ k}, CoreEnv k') := by
      have : (⋃ k' ∈ {k' : κ | k' ≠ k}, CoreEnv k') = ⋃ k' : {k' : κ // k' ≠ k}, CoreEnv k'.1 := by
        ext x; simp
      rw [this]
      exact (hCoreEnv_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun k' => hCoreEnv_cl k'.1
    exact (h1.union h2).union h3
  have hAvoidInt_disj : ∀ (k : κ) (side : Bool) (u : Euc 2) (hu : ‖u‖ ≤ 1 / 2),
      u ∉ pre.M_bad k side →
      Mcore k side ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩ ∉ AvoidInt k side := by
    intro k side u hu hnotB hIn
    let uD : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩
    rcases hIn with (hMod | hOpp) | hFor
    · refine pre.M_int_avoid_neck_rib k side uD hu ?_
      obtain ⟨z, hz, hzEq⟩ := hMod
      have hEq' : (if side then (pre.MB_par k).core else (pre.MA_par k).core) uD = (pre.C_par k).scaledEmbed z := by
        cases side <;> exact hzEq.symm
      refine ⟨z, ?_, hEq'.symm⟩
      rcases hz with (hzB | hzA) | hzN
      · exact Or.inl (Or.inr hzB)
      · exact Or.inr hzA
      · exact Or.inl (Or.inl hzN)
    · obtain ⟨a, ha⟩ := hOpp
      have hne : (k, side) ≠ (k, !side) := by cases side <;> simp
      exact hnotB (pre.M_cross_in_bad k k side (!side) uD a hne (by cases side <;> exact ha.symm))
    · obtain ⟨k', hk'ne, hk'mem⟩ := Set.mem_iUnion₂.mp hFor
      rcases hk'mem with (⟨a, ha⟩ | ⟨a, ha⟩) | hCh
      · exact hnotB (pre.M_cross_in_bad k k' side false uD a (fun h => hk'ne (congrArg Prod.fst h).symm)
          (by cases side <;> exact ha.symm))
      · exact hnotB (pre.M_cross_in_bad k k' side true uD a (fun h => hk'ne (congrArg Prod.fst h).symm)
          (by cases side <;> exact ha.symm))
      · refine Set.disjoint_left.mp (pre.sym_cap_avoid_foreign_chart k k' hk'ne.symm) ?_ hCh
        cases side
        · exact Or.inl ⟨(uD, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
        · exact Or.inr ⟨(uD, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  let W₀K (l : κ) :
      CInfFramedDisc (preparedWeakenBoundary (base.B.S3.S.b_W l) (swarmW05_K_subset_obstacle base.B.S3.S)) := {
    framing := (W₀ l).framing
    agrees_boundary := (W₀ l).agrees_boundary
    disjoint_K := (W₀ l).disjoint_K.mono_right (swarmW05_K_subset_obstacle base.B.S3.S)
    locally_injective := (W₀ l).locally_injective
    extMap := (W₀ l).extMap
    contMDiff_extMap := (W₀ l).contMDiff_extMap
    extMap_eq := (W₀ l).extMap_eq }
  have hStage01_ex : ∀ (l : κ) (h : Hits l),
      ∃ D : SwarmW13SingleHitStage01 (W₀K l) (pre.Mdisc h.1.1 h.1.2.1) h.1.2.2.1.1 h.1.2.2.2.1 (bS l),
        D.r_h ≤ r_sep l h / 3 ∧
        Disjoint D.Supp01 (AvoidExtra h.1.1 h.1.2.1) ∧
        Disjoint ((pre.Mdisc h.1.1 h.1.2.1).framing ''
            {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube})
          (AvoidExtra h.1.1 h.1.2.1) ∧
        Disjoint D.K_u_big (pre.M_bad h.1.1 h.1.2.1) ∧
        Disjoint ((W₀ l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ D.r_h})
          (AvoidInt h.1.1 h.1.2.1) ∧
        Disjoint ((pre.Mdisc h.1.1 h.1.2.1).framing ''
            {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube})
          (AvoidInt h.1.1 h.1.2.1) ∧
        (∀ u v : Euc 2, D.r_h / 2 < ‖u - h.1.2.2.1.1‖ → ‖u - h.1.2.2.1.1‖ < D.r_h → ‖v‖ < 3 / 2 →
          (W₀ l).extMap (euc2ProdToEuc4 (u, D.s_thin • v)) ∉ AvoidInt h.1.1 h.1.2.1) := by
    intro l ⟨⟨k, side, x, u⟩, hMem⟩
    have hb := hHit_bounds l (k, side, x, u) hMem
    have hcl := pre.W_M_hit_clean l k side x u (by cases side <;> exact hMem)
    have hR_le1 : bS l ≤ 1 := (base.B.S3.bandStart_lt_half l).le.trans (by norm_num)
    have hseg_notF : ∀ t : ℝ, -(7 / 8 : ℝ) ≤ t → t ≤ -(1 / 2 : ℝ) →
        (WithLp.toLp 2 ![t, 0] : Euc 2) ∉ pre.M_bad k side := fun t htl hth hF => by
      have hlt := pre.M_bad_sub_half k side _ hF
      have hsq : ‖(WithLp.toLp 2 ![t, 0] : Euc 2)‖ ^ 2 = t ^ 2 := by rw [norm_sq_toLp2]; ring
      nlinarith [norm_nonneg (WithLp.toLp 2 ![t, 0] : Euc 2)]
    have hM_bij : ∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((pre.Mdisc k side).extMap (handleToEuc4 p)) ∘
          (pre.Mdisc k side).extMap) (handleToEuc4 p)) := by
      cases side
      · exact pre.MA_par_bij k
      · exact pre.MB_par_bij k
    have hTr : IsManifoldTransverseAt 4 (discCoreMap4D (W₀ l)) (discCoreMap4D (pre.Mdisc k side)) x.1 u.1 := by
      cases side
      · exact pre.W_transverse_M l k false x u
      · exact pre.W_transverse_M l k true x u
    exact swarmW13_exists_singleHit_stage01 (W₀K l) (pre.Mdisc k side)
      (base.B.S3.S.whitney_bij_fderiv l) hM_bij hb.1 hR_le1 (hb.2.1.trans (by norm_num))
      (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hMem)
      hTr (pre.M_bad_fin k side) hcl.1 hseg_notF
      (fun a b hab hEq => pre.M_self_dp_in_bad k side a b hab (by cases side <;> exact hEq))
      (hAvoidExtra_cl k side) (hAvoidExtra_disj k side)
      (hAvoidInt_cl k side) (hAvoidInt_disj k side)
      (hAvoidInt_disj k side u.1 hb.2.1.le hcl.1)
      (div_pos (hr_sep_pos l ⟨(k, side, x, u), hMem⟩) (by norm_num))
  choose D_hit hD_rh hD_avExtra hD_McoreAvExtra hD_KbigF hD_avInt hD_MintAvInt hD_annInt using hStage01_ex
  -- 4. Choose uniform `ε_sym k > 0` for every `k : κ`!
  have hEps_ex : ∀ k : κ, ∃ ε : ℝ,
      0 < ε ∧ ε ≤ 1 / 4 ∧ ε ≤ pre.ηM_sym k / 2 ∧
      (∀ (l : κ) (h : Hits l), h.1.1 = k →
        4 * ε ≤ min (pre.ηM_sym k * (D_hit l h).ρ_cap) (1 / 4) ∧
        Disjoint ((W₀ l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (D_hit l h).r_h})
          ((pre.C_par k).scaledEmbed '' symNeckSet ε) ∧
        Disjoint ((W₀ l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (D_hit l h).r_h})
          ((pre.Mdisc k (!h.1.2.1)).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k}) ∧
        Disjoint ((pre.Mdisc k h.1.2.1).framing ''
            {p : StandardHandle | p.1.1 ∈ (D_hit l h).K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧
              ‖(p.2 : Euc 2)‖ ≤ (D_hit l h).ρ_tube})
          ((pre.C_par k).scaledEmbed '' symNeckSet ε) ∧
        Disjoint ((pre.Mdisc k h.1.2.1).framing ''
            {p : StandardHandle | p.1.1 ∈ (D_hit l h).K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ (D_hit l h).ρ_tube})
          ((pre.Mdisc k (!h.1.2.1)).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k}) ∧
        Disjoint ((pre.Mdisc k h.1.2.1).framing ''
            {p : StandardHandle | p.1.1 ∈ (D_hit l h).K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ (D_hit l h).ρ_tube})
          ((pre.Mdisc k h.1.2.1).framing ''
            {p : StandardHandle | p.1.1 ∉ (D_hit l h).K_u_big ∧ ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k})) ∧
      Disjoint ((pre.MB_par k).framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k})
        ((pre.C_par k).scaledEmbed '' symRibBoxB) ∧
      Disjoint ((pre.MA_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k})
        ((pre.C_par k).scaledEmbed '' symRibBoxB) ∧
      Disjoint ((pre.MA_par k).framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k})
        ((pre.C_par k).scaledEmbed '' symRibBoxA) ∧
      Disjoint ((pre.MB_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k})
        ((pre.C_par k).scaledEmbed '' symRibBoxA) ∧
      (∀ (l : κ) (h : Hits l), h.1.1 ≠ k →
        Disjoint ((D_hit l h).Supp01 ∪ (W₀ l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (D_hit l h).r_h})
          ((pre.MA_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
           (pre.MB_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
           (pre.C_par k).scaledEmbed '' ((fun q : SphereS2 => symCore ε q.1) '' Set.univ))) ∧
      (∀ (l : κ),
        Disjoint ((W₀ l).core '' {x : ClosedD2 | ∀ h : Hits l, (D_hit l h).r_h ≤ ‖(x : Euc 2) - h.1.2.2.1.1‖})
          ((pre.MA_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
           (pre.MB_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
           (pre.C_par k).scaledEmbed '' ((fun q : SphereS2 => symCore ε q.1) '' symPoleOpenNbhdᶜ))) := by
    intro k
    let NearL : Set κ := {l : κ | (Set.range (W₀ l).framing ∩ pre.closedEnvelope k).Nonempty}
    have hNearL_fin : NearL.Finite :=
      (swarmW13_locallyFinite_finite_inter_compact base.B.S3.S.whitney_lf (hEnv_cpt k)).subset
        fun _ ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩
    let NearK' : Set κ := {k' : κ | (pre.closedEnvelope k' ∩ pre.closedEnvelope k).Nonempty}
    have hNearK'_fin : NearK'.Finite :=
      (swarmW13_locallyFinite_finite_inter_compact pre.env_lf (hEnv_cpt k)).subset
        fun _ ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩
    let RelL : Set κ := NearL ∪ ⋃ k' ∈ NearK', {l : κ | (Set.range (W₀ l).framing ∩ pre.closedEnvelope k').Nonempty}
    have hRelL_fin : RelL.Finite := hNearL_fin.union
      (hNearK'_fin.biUnion fun k' _ =>
        (swarmW13_locallyFinite_finite_inter_compact base.B.S3.S.whitney_lf (hEnv_cpt k')).subset
          fun _ ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩)
    -- Part (b) threshold `ε_b > 0`:
    have hRibB_cl : IsClosed ((pre.C_par k).scaledEmbed '' symRibBoxB) :=
      (isCompact_symRibBoxB.image_of_continuousOn
        ((OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)).smooth_on.continuousOn.mono
          symRibBoxB_subset_ball4)).isClosed
    have hRibA_cl : IsClosed ((pre.C_par k).scaledEmbed '' symRibBoxA) :=
      (isCompact_symRibBoxA.image_of_continuousOn
        ((OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)).smooth_on.continuousOn.mono
          symRibBoxA_subset_ball4)).isClosed
    have hHalf_cpt : IsCompact {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 1 / 2} :=
      (isCompact_univ : IsCompact (Set.univ : Set ClosedD2)).of_isClosed_subset
        (isClosed_le continuous_subtype_val.norm continuous_const) (Set.subset_univ _)
    obtain ⟨ρ_b1, hρb1_pos, _, hρb1⟩ := swarmW13_disc_tube_avoid_closed_on_closedD2 (pre.MB_par k)
      hHalf_cpt hRibB_cl fun u hu hmem =>
        pre.M_int_avoid_neck_rib k true u hu (by obtain ⟨z, hz, hEq⟩ := hmem; exact ⟨z, Or.inl (Or.inr hz), hEq⟩)
    obtain ⟨ρ_b2, hρb2_pos, _, hρb2⟩ := swarmW13_disc_tube_avoid_closed_on_closedD2 (pre.MA_par k)
      isCompact_univ hRibB_cl fun u _ hmem => by
      by_cases hu : ‖(u : Euc 2)‖ ≤ 1 / 2
      · exact pre.M_int_avoid_neck_rib k false u hu (by obtain ⟨z, hz, hEq⟩ := hmem; exact ⟨z, Or.inl (Or.inr hz), hEq⟩)
      · push Not at hu
        obtain ⟨z, hz, hEq⟩ := hmem
        let p0 : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hcol : (pre.MA_par k).core u = (pre.C_par k).scaledEmbed (symFlatMeridianA (pre.ηM_sym k) p0) :=
          pre.hMA_col k p0 hu.le
        rw [hcol] at hEq
        let oc := OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)
        have hzeq := oc.injective (symRibBoxB_subset_ball4 hz)
          (swarmW13_symFlat_core_mem_ball4 (pre.ηM_sym k) u).2 hEq
        have h0 := hz.2.1; rw [hzeq] at h0
        have hu0 : |u.1 0| ≤ 1 := (PiLp.norm_apply_le u.1 (0 : Fin 2)).trans (norm_le_one_of_closedD2 u)
        simp [symFlatMeridianA] at h0; linarith [(abs_le.mp hu0).1]
    obtain ⟨ρ_b3, hρb3_pos, _, hρb3⟩ := swarmW13_disc_tube_avoid_closed_on_closedD2 (pre.MA_par k)
      hHalf_cpt hRibA_cl fun u hu hmem =>
        pre.M_int_avoid_neck_rib k false u hu (by obtain ⟨z, hz, hEq⟩ := hmem; exact ⟨z, Or.inr hz, hEq⟩)
    obtain ⟨ρ_b4, hρb4_pos, _, hρb4⟩ := swarmW13_disc_tube_avoid_closed_on_closedD2 (pre.MB_par k)
      isCompact_univ hRibA_cl fun u _ hmem => by
      by_cases hu : ‖(u : Euc 2)‖ ≤ 1 / 2
      · exact pre.M_int_avoid_neck_rib k true u hu (by obtain ⟨z, hz, hEq⟩ := hmem; exact ⟨z, Or.inr hz, hEq⟩)
      · push Not at hu
        obtain ⟨z, hz, hEq⟩ := hmem
        let p0 : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hcol : (pre.MB_par k).core u = (pre.C_par k).scaledEmbed (symFlatMeridianB (pre.ηM_sym k) p0) :=
          pre.hMB_col k p0 hu.le
        rw [hcol] at hEq
        let oc := OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)
        have hzeq := oc.injective (symRibBoxA_subset_ball4 hz)
          (swarmW13_symFlat_core_mem_ball4 (pre.ηM_sym k) u).1 hEq
        have h2 := hz.2.1; rw [hzeq] at h2
        have hu0 : |u.1 0| ≤ 1 := (PiLp.norm_apply_le u.1 (0 : Fin 2)).trans (norm_le_one_of_closedD2 u)
        simp [symFlatMeridianB] at h2; linarith [(abs_le.mp hu0).1]
    let ε_b : ℝ := min (min (1 / 4) (pre.ηM_sym k / 2))
      (pre.ηM_sym k * min (min ρ_b1 ρ_b2) (min ρ_b3 ρ_b4))
    have hεb_pos : 0 < ε_b :=
      lt_min (lt_min (by norm_num) (half_pos (pre.hηM_pos k)))
        (mul_pos (pre.hηM_pos k) (lt_min (lt_min hρb1_pos hρb2_pos) (lt_min hρb3_pos hρb4_pos)))
    -- Per-`l` threshold `ε_l > 0` covering (a), (c), and (d) for that `l`:
    have hεL_ex : ∀ l : κ, ∃ ε_l : ℝ, 0 < ε_l ∧
        ∀ {ε : ℝ}, 0 < ε → ε ≤ ε_l →
          (∀ h : Hits l, h.1.1 = k →
            4 * ε ≤ min (pre.ηM_sym k * (D_hit l h).ρ_cap) (1 / 4) ∧
            Disjoint ((W₀ l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (D_hit l h).r_h})
              ((pre.C_par k).scaledEmbed '' symNeckSet ε) ∧
            Disjoint ((W₀ l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (D_hit l h).r_h})
              ((pre.Mdisc k (!h.1.2.1)).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k}) ∧
            Disjoint ((pre.Mdisc k h.1.2.1).framing ''
                {p : StandardHandle | p.1.1 ∈ (D_hit l h).K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧
                  ‖(p.2 : Euc 2)‖ ≤ (D_hit l h).ρ_tube})
              ((pre.C_par k).scaledEmbed '' symNeckSet ε) ∧
            Disjoint ((pre.Mdisc k h.1.2.1).framing ''
                {p : StandardHandle | p.1.1 ∈ (D_hit l h).K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ (D_hit l h).ρ_tube})
              ((pre.Mdisc k (!h.1.2.1)).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k}) ∧
            Disjoint ((pre.Mdisc k h.1.2.1).framing ''
                {p : StandardHandle | p.1.1 ∈ (D_hit l h).K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ (D_hit l h).ρ_tube})
              ((pre.Mdisc k h.1.2.1).framing ''
                {p : StandardHandle | p.1.1 ∉ (D_hit l h).K_u_big ∧ ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k})) ∧
          (∀ h : Hits l, h.1.1 ≠ k →
            Disjoint ((D_hit l h).Supp01 ∪ (W₀ l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (D_hit l h).r_h})
              ((pre.MA_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
               (pre.MB_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
               (pre.C_par k).scaledEmbed '' ((fun q : SphereS2 => symCore ε q.1) '' Set.univ))) ∧
          Disjoint ((W₀ l).core '' {x : ClosedD2 | ∀ h : Hits l, (D_hit l h).r_h ≤ ‖(x : Euc 2) - h.1.2.2.1.1‖})
            ((pre.MA_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
             (pre.MB_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
             (pre.C_par k).scaledEmbed '' ((fun q : SphereS2 => symCore ε q.1) '' symPoleOpenNbhdᶜ)) := by
      intro l
      -- Part (d) for `l`:
      let K_out_dom : Set ClosedD2 := {x : ClosedD2 | ∀ h : Hits l, (D_hit l h).r_h ≤ ‖(x : Euc 2) - h.1.2.2.1.1‖}
      have hKout_cl : IsClosed K_out_dom := by
        have : K_out_dom = ⋂ h : Hits l, {x : ClosedD2 | (D_hit l h).r_h ≤ ‖(x : Euc 2) - h.1.2.2.1.1‖} := by
          ext x; simp [K_out_dom]
        rw [this]
        exact isClosed_iInter fun h => isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm
      have hKout_img_cl : IsClosed ((W₀ l).core '' K_out_dom) :=
        (((isCompact_univ : IsCompact (Set.univ : Set ClosedD2)).of_isClosed_subset hKout_cl (Set.subset_univ _)).image
          (W₀ l).core.continuous).isClosed
      obtain ⟨ρ_dA, hρdA_pos, _, hρdA⟩ := swarmW13_disc_tube_avoid_closed_on_closedD2 (pre.MA_par k)
        isCompact_univ hKout_img_cl fun u _ ⟨x, hxOut, hxEq⟩ => by
          have hmem : (k, false, x, u) ∈ Hits l := hxEq
          have hle := hxOut ⟨(k, false, x, u), hmem⟩
          simp only [sub_self, norm_zero] at hle
          linarith [(D_hit l ⟨(k, false, x, u), hmem⟩).r_h_pos]
      obtain ⟨ρ_dB, hρdB_pos, _, hρdB⟩ := swarmW13_disc_tube_avoid_closed_on_closedD2 (pre.MB_par k)
        isCompact_univ hKout_img_cl fun u _ ⟨x, hxOut, hxEq⟩ => by
          have hmem : (k, true, x, u) ∈ Hits l := hxEq
          have hle := hxOut ⟨(k, true, x, u), hmem⟩
          simp only [sub_self, norm_zero] at hle
          linarith [(D_hit l ⟨(k, true, x, u), hmem⟩).r_h_pos]
      have hPc_cpt : IsCompact (symPoleOpenNbhdᶜ : Set SphereS2) :=
        (isCompact_iff_isCompact_univ.mp (isCompact_sphere (0 : Euc 3) 1)).of_isClosed_subset
          isOpen_symPoleOpenNbhd.isClosed_compl (Set.subset_univ _)
      obtain ⟨ε_dP, hεdP_pos, hεdP⟩ := swarmW13_exists_eps_avoid_symCore_on_compact
        (pre.C_par k) (pre.hR_par k) hPc_cpt hKout_img_cl (by
          rw [Set.disjoint_left]
          rintro _ ⟨x, _, rfl⟩ ⟨_, ⟨q, hqnot, rfl⟩, hEq⟩
          have huniq := pre.x_sym_unique_chart k l x q hEq.symm
          exact hqnot (huniq.2.2 ▸ symHitPole_mem_symPoleOpenNbhd))
      -- Per-hit threshold `ε_h` for each `h : Hits l`:
      have hPerHit : ∀ h : Hits l, ∃ ε_h : ℝ, 0 < ε_h ∧
          ∀ {ε : ℝ}, 0 < ε → ε ≤ ε_h →
            (h.1.1 = k →
              4 * ε ≤ min (pre.ηM_sym k * (D_hit l h).ρ_cap) (1 / 4) ∧
              Disjoint ((W₀ l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (D_hit l h).r_h})
                ((pre.C_par k).scaledEmbed '' symNeckSet ε) ∧
              Disjoint ((W₀ l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (D_hit l h).r_h})
                ((pre.Mdisc k (!h.1.2.1)).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k}) ∧
              Disjoint ((pre.Mdisc k h.1.2.1).framing ''
                  {p : StandardHandle | p.1.1 ∈ (D_hit l h).K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧
                    ‖(p.2 : Euc 2)‖ ≤ (D_hit l h).ρ_tube})
                ((pre.C_par k).scaledEmbed '' symNeckSet ε) ∧
              Disjoint ((pre.Mdisc k h.1.2.1).framing ''
                  {p : StandardHandle | p.1.1 ∈ (D_hit l h).K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ (D_hit l h).ρ_tube})
                ((pre.Mdisc k (!h.1.2.1)).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k}) ∧
              Disjoint ((pre.Mdisc k h.1.2.1).framing ''
                  {p : StandardHandle | p.1.1 ∈ (D_hit l h).K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ (D_hit l h).ρ_tube})
                ((pre.Mdisc k h.1.2.1).framing ''
                  {p : StandardHandle | p.1.1 ∉ (D_hit l h).K_u_big ∧ ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k})) ∧
            (h.1.1 ≠ k →
              Disjoint ((D_hit l h).Supp01 ∪ (W₀ l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (D_hit l h).r_h})
                ((pre.MA_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
                 (pre.MB_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
                 (pre.C_par k).scaledEmbed '' ((fun q : SphereS2 => symCore ε q.1) '' Set.univ))) := by
        intro h
        let Wball : Set M := (W₀ l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (D_hit l h).r_h}
        have hWball_cl : IsClosed Wball :=
          (((isCompact_univ : IsCompact (Set.univ : Set ClosedD2)).of_isClosed_subset
            (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const) (Set.subset_univ _)).image
            (W₀ l).core.continuous).isClosed
        by_cases hkEq : h.1.1 = k
        · let D := D_hit l h
          let McoreSet : Set M := (pre.Mdisc h.1.1 h.1.2.1).framing ''
            {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube}
          let McoreIntSet : Set M := (pre.Mdisc h.1.1 h.1.2.1).framing ''
            {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube}
          have hMcore_cl : IsClosed McoreSet :=
            (((isCompact_univ : IsCompact (Set.univ : Set StandardHandle)).of_isClosed_subset
              ((D.K_u_core_cpt.isClosed.preimage (continuous_subtype_val.comp continuous_fst)).inter
                (isClosed_le (continuous_subtype_val.comp continuous_snd).norm continuous_const))
              (Set.subset_univ _)).image (pre.Mdisc h.1.1 h.1.2.1).framing.continuous).isClosed
          have hMcoreInt_cl : IsClosed McoreIntSet :=
            (((isCompact_univ : IsCompact (Set.univ : Set StandardHandle)).of_isClosed_subset
              ((D.K_u_core_cpt.isClosed.preimage (continuous_subtype_val.comp continuous_fst)).inter
                ((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
                  (isClosed_le (continuous_subtype_val.comp continuous_snd).norm continuous_const)))
              (Set.subset_univ _)).image (pre.Mdisc h.1.1 h.1.2.1).framing.continuous).isClosed
          have hW_disj_neck0 : Disjoint Wball ((pre.C_par h.1.1).scaledEmbed '' symNeckSet 0) :=
            (hD_avInt l h).mono_right fun _ ⟨z, hz, hEq⟩ => Or.inl (Or.inl ⟨z, Or.inr hz, hEq⟩)
          obtain ⟨ε_n1, hεn1_pos, hεn1⟩ := swarmW13_exists_eps_avoid_neck
            (pre.C_par h.1.1) (pre.hR_par h.1.1) hWball_cl hW_disj_neck0
          have hMint_disj_neck0 : Disjoint McoreIntSet ((pre.C_par h.1.1).scaledEmbed '' symNeckSet 0) :=
            (hD_MintAvInt l h).mono_right fun _ ⟨z, hz, hEq⟩ => Or.inl (Or.inl ⟨z, Or.inr hz, hEq⟩)
          obtain ⟨ε_n2, hεn2_pos, hεn2⟩ := swarmW13_exists_eps_avoid_neck
            (pre.C_par h.1.1) (pre.hR_par h.1.1) hMcoreInt_cl hMint_disj_neck0
          obtain ⟨ρ_wOpp, hρwOpp_pos, _, hρwOpp⟩ := swarmW13_disc_tube_avoid_closed_on_closedD2
            (pre.Mdisc h.1.1 (!h.1.2.1)) isCompact_univ hWball_cl fun u _ hW =>
              Set.disjoint_left.mp (hD_avInt l h) hW (Or.inl (Or.inr ⟨u, rfl⟩))
          obtain ⟨ρ_mOpp, hρmOpp_pos, _, hρmOpp⟩ := swarmW13_disc_tube_avoid_closed_on_closedD2
            (pre.Mdisc h.1.1 (!h.1.2.1)) isCompact_univ hMcore_cl fun u _ hM =>
              Set.disjoint_left.mp (hD_McoreAvExtra l h) hM
                (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨u, rfl⟩)))))))
          let K_out_M : Set ClosedD2 := {u : ClosedD2 | u.1 ∉ D.K_u_open}
          have hKoutM_cpt : IsCompact K_out_M :=
            (isCompact_univ : IsCompact (Set.univ : Set ClosedD2)).of_isClosed_subset
              (D.K_u_open_isOpen.isClosed_compl.preimage continuous_subtype_val) (Set.subset_univ _)
          obtain ⟨ρ_mOut, hρmOut_pos, _, hρmOut⟩ := swarmW13_disc_tube_avoid_closed_on_closedD2
            (pre.Mdisc h.1.1 h.1.2.1) hKoutM_cpt hMcore_cl fun u hu hM =>
              Set.disjoint_left.mp D.core_out_disj hM ⟨u, hu, rfl⟩
          let ε_cap : ℝ := min (pre.ηM_sym h.1.1 * D.ρ_cap) (1 / 4) / 4
          have hεcap_pos : 0 < ε_cap := by
            have := lt_min (mul_pos (pre.hηM_pos h.1.1) D.ρ_cap_pos) (by norm_num : (0 : ℝ) < 1 / 4)
            positivity
          let ε_h : ℝ := min (min ε_cap (min ε_n1 ε_n2))
            (pre.ηM_sym h.1.1 * min (min ρ_wOpp ρ_mOpp) ρ_mOut)
          have hεh_pos : 0 < ε_h := lt_min (lt_min hεcap_pos (lt_min hεn1_pos hεn2_pos))
            (mul_pos (pre.hηM_pos h.1.1) (lt_min (lt_min hρwOpp_pos hρmOpp_pos) hρmOut_pos))
          refine ⟨ε_h, hεh_pos, fun {ε} hε0 hεle => ⟨fun hk' => ?_, fun hne => absurd hkEq hne⟩⟩
          subst hkEq
          have hle_cap : ε ≤ ε_cap := hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
          have hle_n1 : ε ≤ ε_n1 := hεle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
          have hle_n2 : ε ≤ ε_n2 := hεle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
          have hle_ρ : ε / pre.ηM_sym h.1.1 ≤ min (min ρ_wOpp ρ_mOpp) ρ_mOut :=
            (div_le_iff₀ (pre.hηM_pos h.1.1)).mpr (by
              have := hεle.trans (min_le_right _ _); linarith)
          refine ⟨by dsimp only [ε_cap] at hle_cap; linarith, hεn1 ε hε0 hle_n1, ?_, hεn2 ε hε0 hle_n2, ?_, ?_⟩
          · exact hρwOpp.symm.mono_right (by
              rintro _ ⟨p, hp, hEq⟩
              exact ⟨p, ⟨Set.mem_univ _, hp.trans (hle_ρ.trans ((min_le_left _ _).trans (min_le_left _ _)))⟩, hEq⟩)
          · exact hρmOpp.symm.mono_right (by
              rintro _ ⟨p, hp, hEq⟩
              exact ⟨p, ⟨Set.mem_univ _, hp.trans (hle_ρ.trans ((min_le_left _ _).trans (min_le_right _ _)))⟩, hEq⟩)
          · exact hρmOut.symm.mono_right (by
              rintro _ ⟨p, ⟨hnotB, hp⟩, hEq⟩
              exact ⟨p, ⟨fun ho => hnotB (D.K_u_open_sub_big ho), hp.trans (hle_ρ.trans (min_le_right _ _))⟩, hEq⟩)
        · -- Case 2: `h.1.1 ≠ k`!
          have hUnion_cl : IsClosed ((D_hit l h).Supp01 ∪ Wball) := (D_hit l h).Supp01_cpt.isClosed.union hWball_cl
          have hUnion_disj_coreEnv : Disjoint ((D_hit l h).Supp01 ∪ Wball) (CoreEnv k) := by
            refine Set.disjoint_union_left.mpr ⟨?_, ?_⟩
            · refine (hD_avExtra l h).mono_right fun y hy => ?_
              exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
                (Set.mem_iUnion₂.mpr ⟨k, Ne.symm hkEq, hy⟩)))))))
            · refine (hD_avInt l h).mono_right fun y hy => ?_
              exact Or.inr (Set.mem_iUnion₂.mpr ⟨k, Ne.symm hkEq, hy⟩)
          obtain ⟨ρ_fA, hρfA_pos, _, hρfA⟩ := swarmW13_disc_tube_avoid_closed_on_closedD2 (pre.MA_par k)
            isCompact_univ hUnion_cl fun u _ hmem =>
              Set.disjoint_left.mp hUnion_disj_coreEnv hmem (Or.inl (Or.inl ⟨u, rfl⟩))
          obtain ⟨ρ_fB, hρfB_pos, _, hρfB⟩ := swarmW13_disc_tube_avoid_closed_on_closedD2 (pre.MB_par k)
            isCompact_univ hUnion_cl fun u _ hmem =>
              Set.disjoint_left.mp hUnion_disj_coreEnv hmem (Or.inl (Or.inr ⟨u, rfl⟩))
          have hS2_cpt : IsCompact (Set.univ : Set SphereS2) :=
            isCompact_iff_isCompact_univ.mp (isCompact_sphere (0 : Euc 3) 1)
          obtain ⟨ε_fS, hεfS_pos, hεfS⟩ := swarmW13_exists_eps_avoid_symCore_on_compact
            (pre.C_par k) (pre.hR_par k) hS2_cpt hUnion_cl (by
              refine hUnion_disj_coreEnv.mono_right ?_
              rintro _ ⟨_, ⟨q, _, rfl⟩, rfl⟩
              exact Or.inr ⟨symCore 0 q.1, swarmW13_symCore_zero_mem_closedBall2 q, rfl⟩)
          refine ⟨min ε_fS (pre.ηM_sym k * min ρ_fA ρ_fB),
            lt_min hεfS_pos (mul_pos (pre.hηM_pos k) (lt_min hρfA_pos hρfB_pos)),
            fun {ε} hε0 hεle => ⟨fun hEq => absurd hEq hkEq, fun _ => ?_⟩⟩
          have hdivA : ε / pre.ηM_sym k ≤ ρ_fA := (div_le_iff₀ (pre.hηM_pos k)).mpr
            (by have := (hεle.trans (min_le_right _ _)).trans
                  (mul_le_mul_of_nonneg_left (min_le_left _ _) (pre.hηM_pos k).le); linarith)
          have hdivB : ε / pre.ηM_sym k ≤ ρ_fB := (div_le_iff₀ (pre.hηM_pos k)).mpr
            (by have := (hεle.trans (min_le_right _ _)).trans
                  (mul_le_mul_of_nonneg_left (min_le_right _ _) (pre.hηM_pos k).le); linarith)
          refine Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨?_, ?_⟩,
            hεfS hε0 (hεle.trans (min_le_left _ _))⟩
          · exact hρfA.symm.mono_right (by rintro _ ⟨p, hp, hEq⟩; exact ⟨p, ⟨Set.mem_univ _, hp.trans hdivA⟩, hEq⟩)
          · exact hρfB.symm.mono_right (by rintro _ ⟨p, hp, hEq⟩; exact ⟨p, ⟨Set.mem_univ _, hp.trans hdivB⟩, hEq⟩)
      choose ε_hit hεhit_pos hεhit_spec using hPerHit
      let FH : Finset (Hits l) :=
        (hHits_fin l).toFinset.attach.image fun h => ⟨h.1, (hHits_fin l).mem_toFinset.mp h.2⟩
      have hFH_all : ∀ h : Hits l, h ∈ FH := fun h =>
        Finset.mem_image.mpr ⟨⟨h.1, (hHits_fin l).mem_toFinset.mpr h.2⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
      let ε_d : ℝ := min ε_dP (pre.ηM_sym k * min ρ_dA ρ_dB)
      have hεd_pos : 0 < ε_d := lt_min hεdP_pos (mul_pos (pre.hηM_pos k) (lt_min hρdA_pos hρdB_pos))
      let ε_l : ℝ := min ε_d (if hne : FH.Nonempty then FH.inf' hne ε_hit else 1)
      have hεl_pos : 0 < ε_l := by
        refine lt_min hεd_pos ?_
        split_ifs with hne
        · exact (Finset.lt_inf'_iff hne).mpr fun h _ => hεhit_pos h
        · exact zero_lt_one
      refine ⟨ε_l, hεl_pos, fun {ε} hε0 hεle => ?_⟩
      have hle_hit : ∀ h : Hits l, ε ≤ ε_hit h := fun h => by
        have hne : FH.Nonempty := ⟨h, hFH_all h⟩
        have h1 : ε_l ≤ FH.inf' hne ε_hit := by
          dsimp only [ε_l]; rw [dite_eq_left hne]; exact min_le_right _ _
        exact (hεle.trans h1).trans (Finset.inf'_le ε_hit (hFH_all h))
      have hle_d : ε ≤ ε_d := hεle.trans (min_le_left _ _)
      have hdivA : ε / pre.ηM_sym k ≤ ρ_dA := (div_le_iff₀ (pre.hηM_pos k)).mpr
        (by have := (hle_d.trans (min_le_right _ _)).trans
              (mul_le_mul_of_nonneg_left (min_le_left _ _) (pre.hηM_pos k).le); linarith)
      have hdivB : ε / pre.ηM_sym k ≤ ρ_dB := (div_le_iff₀ (pre.hηM_pos k)).mpr
        (by have := (hle_d.trans (min_le_right _ _)).trans
              (mul_le_mul_of_nonneg_left (min_le_right _ _) (pre.hηM_pos k).le); linarith)
      refine ⟨fun h hkEq => (hεhit_spec h hε0 (hle_hit h)).1 hkEq,
        fun h hkNe => (hεhit_spec h hε0 (hle_hit h)).2 hkNe, ?_⟩
      refine Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨?_, ?_⟩,
        hεdP hε0 (hle_d.trans (min_le_left _ _))⟩
      · exact hρdA.symm.mono_right (by rintro _ ⟨p, hp, hEq⟩; exact ⟨p, ⟨Set.mem_univ _, hp.trans hdivA⟩, hEq⟩)
      · exact hρdB.symm.mono_right (by rintro _ ⟨p, hp, hEq⟩; exact ⟨p, ⟨Set.mem_univ _, hp.trans hdivB⟩, hEq⟩)
    choose ε_L hεL_pos hεL_spec using hεL_ex
    let FRel : Finset κ := hRelL_fin.toFinset
    let ε_k : ℝ := min ε_b (if hne : FRel.Nonempty then FRel.inf' hne ε_L else 1)
    have hεk_pos : 0 < ε_k := by
      refine lt_min hεb_pos ?_
      split_ifs with hne
      · exact (Finset.lt_inf'_iff hne).mpr fun l _ => hεL_pos l
      · exact zero_lt_one
    have hεk_le_b : ε_k ≤ ε_b := min_le_left _ _
    have hεk_le_L : ∀ l ∈ RelL, ε_k ≤ ε_L l := fun l hl => by
      have hlF : l ∈ FRel := hRelL_fin.mem_toFinset.mpr hl
      have hne : FRel.Nonempty := ⟨l, hlF⟩
      have h1 : ε_k ≤ FRel.inf' hne ε_L := by
        dsimp only [ε_k]; rw [dite_eq_left hne]; exact min_le_right _ _
      exact h1.trans (Finset.inf'_le ε_L hlF)
    have hεk_le4 : ε_k ≤ 1 / 4 := hεk_le_b.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hεk_leη : ε_k ≤ pre.ηM_sym k / 2 := hεk_le_b.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hεk_div_b : ε_k / pre.ηM_sym k ≤ min (min ρ_b1 ρ_b2) (min ρ_b3 ρ_b4) :=
      (div_le_iff₀ (pre.hηM_pos k)).mpr (by have := hεk_le_b.trans (min_le_right _ _); linarith)
    -- Target set inside `pre.closedEnvelope k` for `l ∉ RelL` shortcut:
    have hTgt_sub_env : ∀ {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4),
        ((pre.MA_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
         (pre.MB_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
         (pre.C_par k).scaledEmbed '' ((fun q : SphereS2 => symCore ε q.1) '' Set.univ)) ⊆
        pre.closedEnvelope k := by
      intro ε hε0 hε4
      refine Set.union_subset (Set.union_subset ?_ ?_) ?_
      · exact (Set.image_subset_range _ _).trans (Set.subset_union_left.trans Set.subset_union_left)
      · exact (Set.image_subset_range _ _).trans (Set.subset_union_right.trans Set.subset_union_left)
      · rintro _ ⟨_, ⟨q, _, rfl⟩, rfl⟩
        refine Or.inr ⟨symCore ε q.1, ?_, rfl⟩
        have hsq := sphereS2_coord_sq_sum q
        have hq0 : |q.1 0| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 1), sq_nonneg (q.1 2)])
        have hq1 : |q.1 1| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 2)])
        have hq2 : |q.1 2| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1)])
        have hb1z := symB1_bounds (q.1 2); have hb1y := symB1_bounds (q.1 1)
        have hb2z := symB2_bounds (q.1 2); have hb2y := symB2_bounds (q.1 1)
        have hc0 : |symCore ε q.1 0| ≤ 1 := by
          change |(1 - symB1 (q.1 2)) * q.1 0 - symB1 (q.1 2)| ≤ 1
          calc _ ≤ |(1 - symB1 (q.1 2)) * q.1 0| + |symB1 (q.1 2)| := abs_sub _ _
            _ = (1 - symB1 (q.1 2)) * |q.1 0| + symB1 (q.1 2) := by
                rw [abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hb1z.1]
            _ ≤ 1 := by nlinarith
        have hc1 : |symCore ε q.1 1| ≤ 1 := by
          change |(1 - symB2 (q.1 2)) * q.1 2 + ε * (symB2 (q.1 2) * symSign (q.1 2))| ≤ 1
          calc _ ≤ |(1 - symB2 (q.1 2)) * q.1 2| + |ε * (symB2 (q.1 2) * symSign (q.1 2))| := abs_add_le _ _
            _ = (1 - symB2 (q.1 2)) * |q.1 2| + ε * symB2 (q.1 2) := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hε0.le,
                  abs_of_nonneg hb2z.1, abs_symSign, mul_one]
            _ ≤ 1 := by nlinarith
        have hc2 : |symCore ε q.1 2| ≤ 1 := by
          change |(1 - symB1 (q.1 1)) * q.1 0 - symB1 (q.1 1)| ≤ 1
          calc _ ≤ |(1 - symB1 (q.1 1)) * q.1 0| + |symB1 (q.1 1)| := abs_sub _ _
            _ = (1 - symB1 (q.1 1)) * |q.1 0| + symB1 (q.1 1) := by
                rw [abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hb1y.1]
            _ ≤ 1 := by nlinarith
        have hc3 : |symCore ε q.1 3| ≤ 1 := by
          change |(1 - symB2 (q.1 1)) * q.1 1 + ε * (symB2 (q.1 1) * symSign (q.1 1))| ≤ 1
          calc _ ≤ |(1 - symB2 (q.1 1)) * q.1 1| + |ε * (symB2 (q.1 1) * symSign (q.1 1))| := abs_add_le _ _
            _ = (1 - symB2 (q.1 1)) * |q.1 1| + ε * symB2 (q.1 1) := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hε0.le,
                  abs_of_nonneg hb2y.1, abs_symSign, mul_one]
            _ ≤ 1 := by nlinarith
        rw [mem_closedBall_zero_iff]
        have hnsq : ‖symCore ε q.1‖ ^ 2 ≤ 4 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp only [Real.norm_eq_abs, sq_abs]
          nlinarith [sq_le_sq_of_abs_le hc0, sq_le_sq_of_abs_le hc1,
            sq_le_sq_of_abs_le hc2, sq_le_sq_of_abs_le hc3]
        nlinarith [norm_nonneg (symCore ε q.1)]
    refine ⟨ε_k, hεk_pos, hεk_le4, hεk_leη, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro l h hkEq
      have hlRel : l ∈ RelL := by
        left; refine ⟨(W₀ l).core h.1.2.2.1, ⟨(h.1.2.2.1, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩, ?_⟩
        rw [h.2, hkEq]
        cases h.1.2.1
        · exact Or.inl (Or.inl ⟨(h.1.2.2.2, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
        · exact Or.inl (Or.inr ⟨(h.1.2.2.2, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
      exact (hεL_spec l hεk_pos (hεk_le_L l hlRel)).1 h hkEq
    · exact hρb1.mono_left (by
        rintro _ ⟨p, ⟨h1, h2⟩, hEq⟩
        exact ⟨p, ⟨h1, h2.trans (hεk_div_b.trans ((min_le_left _ _).trans (min_le_left _ _)))⟩, hEq⟩)
    · exact hρb2.mono_left (by
        rintro _ ⟨p, h2, hEq⟩
        exact ⟨p, ⟨Set.mem_univ _, h2.trans (hεk_div_b.trans ((min_le_left _ _).trans (min_le_right _ _)))⟩, hEq⟩)
    · exact hρb3.mono_left (by
        rintro _ ⟨p, ⟨h1, h2⟩, hEq⟩
        exact ⟨p, ⟨h1, h2.trans (hεk_div_b.trans ((min_le_right _ _).trans (min_le_left _ _)))⟩, hEq⟩)
    · exact hρb4.mono_left (by
        rintro _ ⟨p, h2, hEq⟩
        exact ⟨p, ⟨Set.mem_univ _, h2.trans (hεk_div_b.trans ((min_le_right _ _).trans (min_le_right _ _)))⟩, hEq⟩)
    · intro l h hkNe
      by_cases hlRel : l ∈ RelL
      · exact (hεL_spec l hεk_pos (hεk_le_L l hlRel)).2.1 h hkNe
      · refine Set.disjoint_union_left.mpr ⟨?_, ?_⟩
        · rw [Set.disjoint_left]
          intro y hyS hyT
          have hyE : y ∈ pre.closedEnvelope k := hTgt_sub_env hεk_pos hεk_le4 hyT
          have hyE' : y ∈ pre.closedEnvelope h.1.1 := by
            obtain ⟨p, _, hpEq⟩ := (D_hit l h).Supp01_sub hyS
            rw [← hpEq]
            cases h.1.2.1
            · exact Or.inl (Or.inl ⟨p, rfl⟩)
            · exact Or.inl (Or.inr ⟨p, rfl⟩)
          have hk'Near : h.1.1 ∈ NearK' := ⟨y, hyE', hyE⟩
          apply hlRel; right
          refine Set.mem_iUnion₂.mpr ⟨h.1.1, hk'Near, (W₀ l).core h.1.2.2.1,
            ⟨(h.1.2.2.1, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩, ?_⟩
          rw [h.2]
          cases h.1.2.1
          · exact Or.inl (Or.inl ⟨(h.1.2.2.2, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
          · exact Or.inl (Or.inr ⟨(h.1.2.2.2, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
        · rw [Set.disjoint_left]
          rintro _ ⟨x, _, rfl⟩ hyT
          apply hlRel; left
          exact ⟨(W₀ l).core x, ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩,
            hTgt_sub_env hεk_pos hεk_le4 hyT⟩
    · intro l
      by_cases hlRel : l ∈ RelL
      · exact (hεL_spec l hεk_pos (hεk_le_L l hlRel)).2.2
      · rw [Set.disjoint_left]
        rintro _ ⟨x, _, rfl⟩ hyT
        apply hlRel; left
        refine ⟨(W₀ l).core x, ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩,
          hTgt_sub_env hεk_pos hεk_le4 ?_⟩
        rcases hyT with (h1 | h2) | ⟨_, ⟨q, _, rfl⟩, hEq⟩
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨symCore ε_k q.1, ⟨q, Set.mem_univ _, rfl⟩, hEq⟩
  choose ε_sym hε_pos hε_le hε_le_ηM hε_onHit hε_ribB1 hε_ribB2 hε_ribA1 hε_ribA2 hε_forHit hε_outW
    using hEps_ex
  -- 5. Build `sym₀ k` at `ε_sym k` via Part 1B (`swarmW13_build_symContractionSphere`)!
  have hSym0_ex : ∀ k : κ, Nonempty (SwarmW13SymContractionSphere (pre.C_par k) (pre.MA_par k) (pre.MB_par k)
      (ε_sym k) (pre.ηM_sym k)) := fun k =>
    swarmW13_build_symContractionSphere (pre.C_par k) (pre.hR_par k) (pre.MA_par k) (pre.MB_par k)
      (pre.MA_par_bij k) (pre.MB_par_bij k) (hε_pos k) (hε_le k) (pre.hηM_pos k) (hε_le_ηM k)
      (pre.hMA_col k) (pre.hMB_col k)
  let sym₀ : ∀ k : κ, SwarmW13SymContractionSphere (pre.C_par k) (pre.MA_par k) (pre.MB_par k)
      (ε_sym k) (pre.ηM_sym k) := fun k => Classical.choice (hSym0_ex k)
  -- 6. For every `l : κ` and every hit `h : Hits l`, finish Stage 2 via `Part1F` (`finishB`/`finishA`)!
  have hFinish_ex : ∀ (l : κ) (h : Hits l),
      ∃ (Φ_h : SmoothDiffeo4D M) (Supp_h : Set M),
        IsCompact Supp_h ∧
        Supp_h ⊆ pre.closedEnvelope h.1.1 ∧
        (∀ y : M, y ∉ Supp_h → Φ_h y = y ∧ Φ_h.toHomeomorph.symm y = y) ∧
        (∀ u v : Euc 2, (D_hit l h).r_h / 2 < ‖u - h.1.2.2.1.1‖ →
          ‖u - h.1.2.2.1.1‖ < (D_hit l h).r_h → ‖v‖ < 3 / 2 →
          (W₀ l).extMap (euc2ProdToEuc4 (u, (D_hit l h).s_thin • v)) ∉ Supp_h) ∧
        (∀ x : ClosedD2, ‖(x : Euc 2) - h.1.2.2.1.1‖ < (D_hit l h).r_h →
          ∀ m : κ, Φ_h ((W₀ l).core x) ∉ Set.range (sym₀ m).sphere.core) := by
    intro l ⟨⟨k, side, x_h, u_h⟩, hMem⟩
    let h : Hits l := ⟨(k, side, x_h, u_h), hMem⟩
    have hOn := hε_onHit k l h rfl
    have hRibSub : ∀ S : Set Euc4, S ⊆ Metric.closedBall (0 : Euc4) 2 →
        (pre.C_par k).scaledEmbed '' S ⊆ pre.closedEnvelope k := fun S hS =>
      (Set.image_mono hS).trans Set.subset_union_right
    have hSupp01_sub_env : (D_hit l h).Supp01 ⊆ pre.closedEnvelope k := fun y hy => by
      obtain ⟨p, _, hpEq⟩ := (D_hit l h).Supp01_sub hy
      rw [← hpEq]
      cases side
      · exact Or.inl (Or.inl ⟨p, rfl⟩)
      · exact Or.inl (Or.inr ⟨p, rfl⟩)
    have hFinOne : ∃ (Φ_h : SmoothDiffeo4D M) (Supp_h : Set M),
        IsCompact Supp_h ∧
        Supp_h ⊆ (D_hit l h).Supp01 ∪ (pre.C_par k).scaledEmbed '' (if side then symRibBoxB else symRibBoxA) ∧
        (∀ y : M, y ∉ Supp_h → Φ_h y = y ∧ Φ_h.toHomeomorph.symm y = y) ∧
        (∀ u v : Euc 2, (D_hit l h).r_h / 2 < ‖u - x_h.1‖ →
          ‖u - x_h.1‖ < (D_hit l h).r_h → ‖v‖ < 3 / 2 →
          (W₀ l).extMap (euc2ProdToEuc4 (u, (D_hit l h).s_thin • v)) ∉ Supp_h) ∧
        (∀ x : ClosedD2, ‖(x : Euc 2) - x_h.1‖ < (D_hit l h).r_h →
          Φ_h ((W₀ l).core x) ∉ Set.range (sym₀ k).sphere.core) := by
      cases side
      · exact swarmW13_singleHit_finishA (pre.C_par k) (pre.hR_par k) (W₀K l) (pre.MA_par k) (pre.MB_par k)
          (hε_pos k) (hε_le k) (pre.hηM_pos k) (pre.hηM_le1 k) (pre.hMA_col k) (pre.hMB_col k)
          (D_hit l h) (sym₀ k) hOn.1
          ((hD_avInt l h).mono_right fun _ ⟨z, hz, hEq⟩ => Or.inl (Or.inl ⟨z, Or.inl (Or.inr hz), hEq⟩))
          hOn.2.1 hOn.2.2.1
          ((hD_MintAvInt l h).mono_right fun _ ⟨z, hz, hEq⟩ => Or.inl (Or.inl ⟨z, Or.inl (Or.inr hz), hEq⟩))
          hOn.2.2.2.1 hOn.2.2.2.2.1 hOn.2.2.2.2.2 (hε_ribA1 k) (hε_ribA2 k)
          (fun u v hlo hhi hv hmem => hD_annInt l h u v hlo hhi hv
            (by obtain ⟨z, hz, hEq⟩ := hmem; exact Or.inl (Or.inl ⟨z, Or.inl (Or.inr hz), hEq⟩)))
      · exact swarmW13_singleHit_finishB (pre.C_par k) (pre.hR_par k) (W₀K l) (pre.MA_par k) (pre.MB_par k)
          (hε_pos k) (hε_le k) (pre.hηM_pos k) (pre.hηM_le1 k) (pre.hMA_col k) (pre.hMB_col k)
          (D_hit l h) (sym₀ k) hOn.1
          ((hD_avInt l h).mono_right fun _ ⟨z, hz, hEq⟩ => Or.inl (Or.inl ⟨z, Or.inl (Or.inl hz), hEq⟩))
          hOn.2.1 hOn.2.2.1
          ((hD_MintAvInt l h).mono_right fun _ ⟨z, hz, hEq⟩ => Or.inl (Or.inl ⟨z, Or.inl (Or.inl hz), hEq⟩))
          hOn.2.2.2.1 hOn.2.2.2.2.1 hOn.2.2.2.2.2 (hε_ribB1 k) (hε_ribB2 k)
          (fun u v hlo hhi hv hmem => hD_annInt l h u v hlo hhi hv
            (by obtain ⟨z, hz, hEq⟩ := hmem; exact Or.inl (Or.inl ⟨z, Or.inl (Or.inl hz), hEq⟩)))
    obtain ⟨Φ_h, Supp_h, hSh_cpt, hSh_sub, hΦh_out, hAnn_h, hClear_k⟩ := hFinOne
    have hRib_sub_cl2 : (if side then symRibBoxB else symRibBoxA) ⊆ Metric.closedBall (0 : Euc4) 2 := by
      cases side
      · exact fun z hz => mem_closedBall_zero_iff.mpr hz.1
      · exact fun z hz => mem_closedBall_zero_iff.mpr hz.1
    have hSh_env : Supp_h ⊆ pre.closedEnvelope k :=
      hSh_sub.trans (Set.union_subset hSupp01_sub_env (hRibSub _ hRib_sub_cl2))
    refine ⟨Φ_h, Supp_h, hSh_cpt, hSh_env, hΦh_out, hAnn_h, fun x hx m hHit => ?_⟩
    by_cases hmk : m = k
    · subst hmk; exact hClear_k x hx hHit
    · obtain ⟨q, hqEq⟩ := hHit
      have hSym_in : (sym₀ m).sphere.core q ∈
          ((pre.MA_par m).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε_sym m / pre.ηM_sym m} ∪
           (pre.MB_par m).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε_sym m / pre.ηM_sym m} ∪
           (pre.C_par m).scaledEmbed '' ((fun q : SphereS2 => symCore (ε_sym m) q.1) '' Set.univ)) := by
        rcases swarmW13_symSphere_core_cases (hε_pos m) (pre.hηM_pos m) (sym₀ m) q with hA | hB | ⟨_, _, hMod⟩
        · exact Or.inl (Or.inl hA)
        · exact Or.inl (Or.inr hB)
        · exact Or.inr ⟨symCore (ε_sym m) q.1, ⟨q, Set.mem_univ _, rfl⟩, hMod.symm⟩
      by_cases hInS : Φ_h ((W₀ l).core x) ∈ Supp_h
      · rcases hSh_sub hInS with hIn01 | hInRib
        · exact Set.disjoint_left.mp (hε_forHit m l h (Ne.symm hmk)) (Or.inl hIn01) (hqEq ▸ hSym_in)
        · have hInB2 : Φ_h ((W₀ l).core x) ∈ (pre.C_par k).scaledEmbed '' Metric.closedBall (0 : Euc4) 2 :=
            Set.image_mono hRib_sub_cl2 hInRib
          have hInEnv_m : Φ_h ((W₀ l).core x) ∈ pre.closedEnvelope m := by
            rw [← hqEq]
            have hfr := (sym₀ m).framing_subset ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
            exact hfr.elim (fun h1 => Or.inl h1) (fun h2 => Or.inr (Set.image_mono Metric.ball_subset_closedBall h2))
          rcases hInEnv_m with hM_m | hC_m
          · exact Set.disjoint_left.mp (pre.sym_cap_avoid_foreign_chart m k hmk) hM_m hInB2
          · obtain ⟨z₁, hz₁, hz₁Eq⟩ := hInB2
            obtain ⟨z₂, hz₂, hz₂Eq⟩ := hC_m
            have h1 : Φ_h ((W₀ l).core x) ∈ (pre.C_par k).imgBall :=
              (pre.C_par k).scaledEmbed_subset_imgBall (pre.hR_par k).le
                ⟨z₁, Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4) hz₁, hz₁Eq⟩
            have h2 : Φ_h ((W₀ l).core x) ∈ (pre.C_par m).imgBall :=
              (pre.C_par m).scaledEmbed_subset_imgBall (pre.hR_par m).le
                ⟨z₂, Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4) hz₂, hz₂Eq⟩
            exact Set.disjoint_left.mp (pre.C_par_pw hmk) h2 h1
      · have hfix : Φ_h ((W₀ l).core x) = (W₀ l).core x := by
          have h1 := (hΦh_out (Φ_h ((W₀ l).core x)) hInS).2
          rw [Φ_h.toHomeomorph.symm_apply_apply] at h1; exact h1.symm
        rw [hfix] at hqEq
        exact Set.disjoint_left.mp (hε_forHit m l h (Ne.symm hmk)) (Or.inr ⟨x, hx.le, rfl⟩) (hqEq ▸ hSym_in)
  choose Φ_hit Supp_hit hSupp_cpt hSupp_env hΦhit_out hAnn_hit hClear_all using hFinish_ex
  -- 7. For each Whitney disc `W₀ l`, glue `{Φ_hit l h}` domain-locally via Part 1E!
  have hPushDisc_ex : ∀ l : κ, ∃ W₁_l : CInfFramedDisc (base.B.S3.S.b_W l),
      (∀ p : StandardHandle, (∀ h : Hits l, 2 * (D_hit l h).r_h ≤ ‖(p.1 : Euc 2) - h.1.2.2.1.1‖) →
        W₁_l.framing p = (W₀ l).framing p) ∧
      (∀ x : ClosedD2, W₁_l.core x = (W₀ l).core x ∨
        ∃ h : Hits l, W₁_l.core x ∈ Supp_hit l h) ∧
      Set.range W₁_l.framing ⊆ Set.range (W₀ l).framing ∪
        ⋃ k ∈ {k : κ | (Set.range (W₀ l).framing ∩ pre.closedEnvelope k).Nonempty}, pre.closedEnvelope k ∧
      (∀ k (x : ClosedD2) (u : SphereS2), (sym₀ k).sphere.core u = W₁_l.core x →
        l = k ∧ x = pre.x_sym k ∧ u = symHitPole) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (W₁_l.extMap (handleToEuc4 p)) ∘ W₁_l.extMap) (handleToEuc4 p))) := by
    intro l
    have : Fintype (Hits l) := (hHits_fin l).fintype
    let N : ℕ := Fintype.card (Hits l)
    let eH : Fin N ≃ Hits l := (Fintype.equivFin (Hits l)).symm
    let c : Fin N → Euc 2 := fun j => (eH j).1.2.2.1.1
    let rad : Fin N → ℝ := fun j => (D_hit l (eH j)).r_h
    let sc : Fin N → ℝ := fun j => (D_hit l (eH j)).s_thin
    let Supp : Fin N → Set M := fun j => Supp_hit l (eH j)
    let Φ : Fin N → SmoothDiffeo4D M := fun j => Φ_hit l (eH j)
    have hrad_pos : ∀ j, 0 < rad j := fun j => (D_hit l (eH j)).r_h_pos
    have h2rad_lt_sep : ∀ j, 2 * rad j < r_sep l (eH j) := fun j => by
      have hle := hD_rh l (eH j); linarith [hr_sep_pos l (eH j)]
    have h2rad_sub : ∀ j, Metric.ball (c j) (2 * rad j) ⊆ OpenD2 := fun j u hu => by
      rw [mem_ball_zero_iff]
      rw [Metric.mem_ball, dist_eq_norm] at hu
      have htri : ‖u‖ ≤ ‖u - c j‖ + ‖c j‖ := by simpa using norm_add_le (u - c j) (c j)
      have hband := hr_sep_band l (eH j)
      have hb1 : bS l < 1 / 2 := base.B.S3.bandStart_lt_half l
      linarith [h2rad_lt_sep j]
    have hpw2 : Pairwise fun i j : Fin N =>
        Disjoint (Metric.ball (c i) (2 * rad i)) (Metric.ball (c j) (2 * rad j)) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro u hui huj
      have h1 : dist (c i) u < 2 * rad i := by simpa [dist_comm] using Metric.mem_ball.mp hui
      have h2 : dist u (c j) < 2 * rad j := Metric.mem_ball.mp huj
      have h3 := hr_sep_pw l (eH i) (eH j) (fun h => hij (eH.injective h))
      linarith [dist_triangle (c i) u (c j), h2rad_lt_sep i, h2rad_lt_sep j]
    obtain ⟨W_thin, lam, _, _, _, hlam_core, hWthin_ext, hWthin_core, hWthin_rng, hWthin_out, hWthin_bij⟩ :=
      swarmW13_thin_disc_in_balls (W₀ l) (base.B.S3.S.whitney_bij_fderiv l) c (fun j => 2 * rad j) sc
        (fun j => by linarith [hrad_pos j]) h2rad_sub hpw2
        (fun j => (D_hit l (eH j)).s_thin_pos) (fun j => (D_hit l (eH j)).s_thin_le)
    have hrad_sub : ∀ j, Metric.ball (c j) (rad j) ⊆ OpenD2 := fun j =>
      (Metric.ball_subset_ball (by linarith [hrad_pos j])).trans (h2rad_sub j)
    have hpw : Pairwise fun i j : Fin N => Disjoint (Metric.ball (c i) (rad i)) (Metric.ball (c j) (rad j)) :=
      fun i j hij => (hpw2 hij).mono (Metric.ball_subset_ball (by linarith [hrad_pos i]))
        (Metric.ball_subset_ball (by linarith [hrad_pos j]))
    have hAnn_thin : ∀ j (u v : Euc 2), rad j / 2 < ‖u - c j‖ → ‖u - c j‖ < rad j → ‖v‖ < 3 / 2 →
        W_thin.extMap (euc2ProdToEuc4 (u, v)) ∉ Supp j := by
      intro j u v hlo hhi hv
      rw [hWthin_ext]
      have h1 : euc4FstCLM (euc2ProdToEuc4 (u, v)) = u := by ext i; fin_cases i <;> rfl
      have h2 : euc4SndCLM (euc2ProdToEuc4 (u, v)) = v := by ext i; fin_cases i <;> rfl
      rw [h1, h2, hlam_core j u (by linarith)]
      exact hAnn_hit l (eH j) u v hlo hhi hv
    have hSupp_obs : ∀ j, Disjoint (Supp j) (stage3WhitneyObstacle P base.B.S3.S.F') := fun j =>
      (pre.env_avoid_obs (eH j).1.1).mono_left (hSupp_env l (eH j))
    obtain ⟨W', _, hW'_fr_out, hW'_core_in, hW'_core_out, hW'_rng, hW'_bij⟩ :=
      swarmW13_piecewise_diffeo_disc W_thin hWthin_bij c rad hrad_pos hrad_sub hpw
        Supp Φ (fun j => (hSupp_cpt l (eH j)).isClosed) hSupp_obs
        (fun j => hΦhit_out l (eH j)) hAnn_thin
    refine ⟨W', ?_, ?_, ?_, ?_, hW'_bij⟩
    · intro p hp
      have hp' : ∀ j : Fin N, 2 * rad j ≤ ‖(p.1 : Euc 2) - c j‖ := fun j => hp (eH j)
      rw [hW'_fr_out p (fun j => by linarith [hp' j, hrad_pos j]), hWthin_out p hp']
    · intro x
      by_cases hex : ∃ j : Fin N, ‖(x : Euc 2) - c j‖ < rad j
      · obtain ⟨j, hj⟩ := hex
        rw [hW'_core_in j x hj, hWthin_core]
        by_cases hInS : Φ j ((W₀ l).core x) ∈ Supp j
        · exact Or.inr ⟨eH j, hInS⟩
        · left
          have h1 := (hΦhit_out l (eH j) (Φ j ((W₀ l).core x)) hInS).2
          rw [(Φ j).toHomeomorph.symm_apply_apply] at h1; exact h1.symm
      · push Not at hex; left; rw [hW'_core_out x hex, hWthin_core]
    · refine (hW'_rng.trans (Set.union_subset_union_left _ hWthin_rng)).trans (Set.union_subset_union_right _ ?_)
      refine Set.iUnion_subset fun j => ?_
      refine (hSupp_env l (eH j)).trans ?_
      refine Set.subset_biUnion_of_mem (x := (eH j).1.1) ?_
      refine ⟨(W₀ l).core (eH j).1.2.2.1, ⟨((eH j).1.2.2.1, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩, ?_⟩
      rw [(eH j).2]
      cases (eH j).1.2.1
      · exact Or.inl (Or.inl ⟨((eH j).1.2.2.2, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
      · exact Or.inl (Or.inr ⟨((eH j).1.2.2.2, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
    · intro k x u hHit
      by_cases hex : ∃ j : Fin N, ‖(x : Euc 2) - c j‖ < rad j
      · obtain ⟨j, hj⟩ := hex
        rw [hW'_core_in j x hj, hWthin_core] at hHit
        exact absurd ⟨u, hHit⟩ (hClear_all l (eH j) x hj k)
      · push Not at hex
        rw [hW'_core_out x hex, hWthin_core] at hHit
        have hxOut : ∀ h : Hits l, (D_hit l h).r_h ≤ ‖(x : Euc 2) - h.1.2.2.1.1‖ := fun h => by
          have := hex (eH.symm h)
          dsimp only [c, rad] at this
          rwa [Equiv.apply_symm_apply] at this
        by_cases huP : u ∈ symPoleOpenNbhd
        · have hSu : (sym₀ k).sphere.core u = (pre.C_par k).scaledEmbed (symCore 0 u.1) := by
            change (sym₀ k).sphere.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _
            rw [(sym₀ k).model_agree u ⟨0, mem_closedBall_self zero_le_one⟩ huP.2.2.1 huP.2.2.2,
              symModel_zero, swarmW13_symCore_eq_zero_of_abs_le (ε_sym k) huP.1.le huP.2.1.le]
          rw [hSu] at hHit
          exact pre.x_sym_unique_chart k l x u hHit.symm
        · exfalso
          refine Set.disjoint_left.mp (hε_outW k l) ⟨x, hxOut, hHit.symm⟩ ?_
          rcases swarmW13_symSphere_core_cases (hε_pos k) (pre.hηM_pos k) (sym₀ k) u with hA | hB | ⟨_, _, hMod⟩
          · exact Or.inl (Or.inl hA)
          · exact Or.inl (Or.inr hB)
          · exact Or.inr ⟨symCore (ε_sym k) u.1, ⟨u, huP, rfl⟩, hMod.symm⟩
  choose W₁ hW₁_out hW₁_core_or hW₁_rng_sub hW₁_sym_clear hW₁_bij using hPushDisc_ex
  -- 8. Verify all remaining properties of `W₁` and assemble `SwarmW13M2Stage1Push`!
  have hW₁_band_eq : ∀ l (p : StandardHandle), bS l ≤ ‖(p.1 : Euc 2)‖ → (W₁ l).framing p = (W₀ l).framing p := by
    intro l p hp
    apply hW₁_out l p
    intro h
    have htri : ‖(p.1 : Euc 2)‖ ≤ ‖(p.1 : Euc 2) - h.1.2.2.1.1‖ + ‖h.1.2.2.1.1‖ := by
      simpa using norm_add_le ((p.1 : Euc 2) - h.1.2.2.1.1) h.1.2.2.1.1
    have h1 := hr_sep_band l h
    have h2 := hD_rh l h
    linarith [hr_sep_pos l h]
  have hW₁_q_ball : ∀ l (p : StandardHandle), ‖(p.1 : Euc 2) - (x_q l).1‖ < r_q l →
      (W₁ l).framing p = (W₀ l).framing p := by
    intro l p hp
    apply hW₁_out l p
    intro h
    have h1 := hr_sep_q l h
    have h2 := hD_rh l h
    have htri := dist_triangle (h.1.2.2.1 : Euc 2) (p.1 : Euc 2) (x_q l).1
    simp only [dist_eq_norm] at h1 htri
    rw [norm_sub_rev (h.1.2.2.1 : Euc 2) (p.1 : Euc 2)] at htri
    linarith [hr_sep_pos l h]
  have hW₁_sym_ball : ∀ l (p : StandardHandle), ‖(p.1 : Euc 2) - (pre.x_sym l).1‖ < r_s l →
      (W₁ l).framing p = (W₀ l).framing p := by
    intro l p hp
    apply hW₁_out l p
    intro h
    have h1 := hr_sep_s l h
    have h2 := hD_rh l h
    have htri := dist_triangle (h.1.2.2.1 : Euc 2) (p.1 : Euc 2) (pre.x_sym l).1
    simp only [dist_eq_norm] at h1 htri
    rw [norm_sub_rev (h.1.2.2.1 : Euc 2) (p.1 : Euc 2)] at htri
    linarith [hr_sep_pos l h]
  have hW₁_small : ∀ l : κ, HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range (W₁ l).framing) := fun l =>
    (swarmW13_hasControlDiameter_starUnion3 (pre.W_small_fine l) fun k _ => pre.env_small k).mono (hW₁_rng_sub l)
  have hW₁_lf : LocallyFinite fun l : κ => Set.range (W₁ l).framing :=
    (swarmW13_locallyFinite_starUnion base.B.S3.S.whitney_lf pre.env_lf hEnv_cpt).subset hW₁_rng_sub
  have hW₁_sym_hit : ∀ k : κ, (W₁ k).core (pre.x_sym k) = pre.sym_q k := fun k => by
    change (W₁ k).framing (pre.x_sym k, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [hW₁_sym_ball k (pre.x_sym k, ⟨0, mem_closedBall_self zero_le_one⟩) (by simpa using hr_s_pos k)]
    exact pre.x_sym_hit k
  have hW₁_sym_tr : ∀ k : κ, IsManifoldTransverseAt 4 (discCoreMap4D (W₁ k))
      (swarmV5SphereCoreAt (sym₀ k).sphere symHitPole) (pre.x_sym k).1 0 := fun k => by
    have hevW : discCoreMap4D (W₁ k) =ᶠ[𝓝 (pre.x_sym k).1] discCoreMap4D (W₀ k) := by
      have hopen : IsOpen (Metric.ball (pre.x_sym k).1 (r_s k) ∩ OpenD2) :=
        Metric.isOpen_ball.inter Metric.isOpen_ball
      have hmem : (pre.x_sym k).1 ∈ Metric.ball (pre.x_sym k).1 (r_s k) ∩ OpenD2 :=
        ⟨Metric.mem_ball_self (hr_s_pos k),
          mem_ball_zero_iff.mpr ((pre.x_sym_lt_band k).trans ((base.B.S3.bandStart_lt_half k).trans (by norm_num)))⟩
      filter_upwards [hopen.mem_nhds hmem] with u ⟨huB, huO⟩
      let uD : ClosedD2 := ⟨u, Metric.ball_subset_closedBall huO⟩
      rw [show discCoreMap4D (W₁ k) u = (W₁ k).core uD from (discCoreMap4D_eq_core (W₁ k) uD),
        show discCoreMap4D (W₀ k) u = (W₀ k).core uD from (discCoreMap4D_eq_core (W₀ k) uD)]
      exact hW₁_sym_ball k (uD, ⟨0, mem_closedBall_self zero_le_one⟩) (by simpa [Metric.mem_ball, dist_eq_norm] using huB)
    have hevS := swarmW13_sphereCoreAt_symHitPole_evEq (sym₀ k)
    intro hEq
    have hEq0 : discCoreMap4D (W₀ k) (pre.x_sym k).1 =
        (pre.C_par k).scaledEmbed (symCore 0 (sphereReflectTo symHitPole (sphereS2HemispherePlus 0))) :=
      hevW.self_of_nhds.symm.trans (hEq.trans hevS.self_of_nhds)
    have htr0 := pre.x_sym_transverse k hEq0
    dsimp only at htr0 ⊢
    have he_eq : chartAt Euc4 (discCoreMap4D (W₁ k) (pre.x_sym k).1) =
        chartAt Euc4 (discCoreMap4D (W₀ k) (pre.x_sym k).1) := by rw [hevW.self_of_nhds]
    have hfd1 : fderiv ℝ (chartAt Euc4 (discCoreMap4D (W₁ k) (pre.x_sym k).1) ∘ discCoreMap4D (W₁ k)) (pre.x_sym k).1 =
        fderiv ℝ (chartAt Euc4 (discCoreMap4D (W₀ k) (pre.x_sym k).1) ∘ discCoreMap4D (W₀ k)) (pre.x_sym k).1 := by
      rw [he_eq]; exact (hevW.fun_comp _).fderiv_eq
    have hfd2 : fderiv ℝ (chartAt Euc4 (discCoreMap4D (W₁ k) (pre.x_sym k).1) ∘
          swarmV5SphereCoreAt (sym₀ k).sphere symHitPole) 0 =
        fderiv ℝ (chartAt Euc4 (discCoreMap4D (W₀ k) (pre.x_sym k).1) ∘
          (fun v : Euc 2 => (pre.C_par k).scaledEmbed (symCore 0 (sphereReflectTo symHitPole (sphereS2HemispherePlus v))))) 0 := by
      rw [he_eq]; exact (hevS.fun_comp _).fderiv_eq
    rw [hfd1, hfd2]; exact htr0
  have hW₁_own_bodyPunc : ∀ l (x : ClosedD2),
      (W₁ l).core x ∈ (base.B.S3.pkg.lift l).model.toThickened.thickening ∪
        Set.range (base.B.S3.pkg.lift l).punctureCap.disc.framing →
      (W₁ l).core x = (W₀ l).core x := fun l x hx =>
    (hW₁_core_or l x).elim id fun ⟨h, hS⟩ =>
      absurd hx (Set.disjoint_left.mp (pre.env_avoid_orig_body_punc h.1.1 l) (hSupp_env l h hS))
  have hW₁_foreign_bodyPunc : ∀ k l, k ≠ l → Disjoint (Set.range (W₁ l).core)
      ((base.B.S3.pkg.lift k).model.toThickened.thickening ∪
        Set.range (base.B.S3.pkg.lift k).punctureCap.disc.framing) := by
    intro k l hkl
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ hxBP
    rcases hW₁_core_or l x with hEq | ⟨h, hS⟩
    · rw [hEq] at hxBP
      rcases hxBP with hxB | hxP
      · exact Set.disjoint_left.mp (base.B.S3.pkg.body_foreign_whitney_clear k l hkl) hxB ⟨x, rfl⟩
      · exact Set.disjoint_left.mp (base.B.S3.pkg.puncture_avoids_whitney k) hxP (Set.mem_iUnion.mpr ⟨l, x, rfl⟩)
    · exact Set.disjoint_left.mp (pre.env_avoid_orig_body_punc h.1.1 k) (hSupp_env l h hS) hxBP
  have hW₁_central_collar : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < 1 →
      (W₁ l).core x ∉ (base.B.S3.S.outerCollar l).collarMap '' outerCollarClosedHalf := by
    intro l x hx hmem
    rcases hW₁_core_or l x with hEq | ⟨h, hS⟩
    · rw [hEq] at hmem; exact base.B.S3.central_core_clear l x hx hmem
    · exact Set.disjoint_left.mp (pre.env_avoid_collar h.1.1 l) (hSupp_env l h hS)
        (Set.image_subset_range _ _ hmem)
  have hW₁_foreign_collar : ∀ l m, l ≠ m →
      Disjoint (Set.range (W₁ l).core) (Set.range (base.B.S3.S.outerCollar m).collarMap) := by
    intro l m hlm
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ hmem
    rcases hW₁_core_or l x with hEq | ⟨h, hS⟩
    · rw [hEq] at hmem; exact Set.disjoint_left.mp (base.B.S3.foreign_core_clear l m hlm) ⟨x, rfl⟩ hmem
    · exact Set.disjoint_left.mp (pre.env_avoid_collar h.1.1 m) (hSupp_env l h hS) hmem
  have hW₁_outer_meridian_disj : ∀ k l (b : Bool), Disjoint (Set.range (W₁ l).core)
      (base.B.S3.pkg.rawMeridianFraming k b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) := by
    intro k l b
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ hmem
    rcases hW₁_core_or l x with hEq | ⟨h, hS⟩
    · rw [hEq] at hmem
      obtain ⟨p, _, hpEq⟩ := hmem
      cases b
      · exact Set.disjoint_left.mp (base.B.hmerA_raw_disj_whitney k l) ⟨p, hpEq⟩ ⟨x, rfl⟩
      · exact Set.disjoint_left.mp (base.B.hmerB_raw_disj_whitney k l) ⟨p, hpEq⟩ ⟨x, rfl⟩
    · exact Set.disjoint_left.mp (pre.env_avoid_outer_meridian h.1.1 k b) (hSupp_env l h hS) hmem
  have hW₁_band_self_avoid : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < bS l →
      (W₁ l).core x ∉ (W₀ l).framing '' {p : StandardHandle | bS l ≤ ‖(p.1 : Euc 2)‖} := by
    intro l x hx hmem
    rcases hW₁_core_or l x with hEq | ⟨h, hS⟩
    · rw [hEq] at hmem
      obtain ⟨p, hpB, hpEq⟩ := hmem
      change bS l ≤ ‖(p.1 : Euc 2)‖ at hpB
      by_cases hp2 : (p.2 : Euc 2) = 0
      · have hp_core : (W₀ l).framing p = (W₀ l).core p.1 := by
          change (W₀ l).framing (p.1, p.2) = (W₀ l).framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
          congr 1; exact Prod.ext rfl (Subtype.ext hp2)
        rw [hp_core] at hpEq
        have hne : p.1 ≠ x := fun heq => by rw [heq] at hpB; linarith
        linarith [(pre.W_self_band_clear l p.1 x hne hpEq).1]
      · have hpeq := base.B.S3.band_regular_injective l p (x, ⟨0, mem_closedBall_self zero_le_one⟩)
          (Or.inr hpB) (Or.inl rfl) (Or.inl hp2) hpEq
        exact hp2 (congrArg (fun q : StandardHandle => (q.2 : Euc 2)) hpeq)
    · exact Set.disjoint_left.mp (pre.env_avoid_whitney_band h.1.1 l) (hSupp_env l h hS) hmem
  have hW₁_outer_clear : ∀ k l, k ≠ l →
      Disjoint ((W₁ k).core '' {x : ClosedD2 | bS k ≤ ‖(x : Euc 2)‖}) (Set.range (W₁ l).framing) := by
    intro k l hkl
    rw [Set.disjoint_left]
    rintro _ ⟨x, hxb, rfl⟩ hmem
    have hx_eq : (W₁ k).core x = (W₀ k).core x :=
      hW₁_band_eq k (x, ⟨0, mem_closedBall_self zero_le_one⟩) hxb
    rw [hx_eq] at hmem
    rcases hW₁_rng_sub l hmem with hW0 | hEnvU
    · exact Set.disjoint_left.mp (pre.W_outer_clear k l hkl) ⟨x, hxb, rfl⟩ hW0
    · obtain ⟨m, _, hmE⟩ := Set.mem_iUnion₂.mp hEnvU
      exact Set.disjoint_left.mp (pre.env_avoid_whitney_band m k) hmE
        ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hxb, rfl⟩
  have hW₁_self_central : ∀ l (x y : ClosedD2), x ≠ y → (W₁ l).core x = (W₁ l).core y →
      ‖(x : Euc 2)‖ < bS l ∧ ‖(y : Euc 2)‖ < bS l := by
    intro l x y hxy hEq
    constructor
    · by_contra hge; push Not at hge
      have hx0 : (W₁ l).core x = (W₀ l).core x := hW₁_band_eq l (x, ⟨0, mem_closedBall_self zero_le_one⟩) hge
      by_cases hyb : bS l ≤ ‖(y : Euc 2)‖
      · have hy0 : (W₁ l).core y = (W₀ l).core y := hW₁_band_eq l (y, ⟨0, mem_closedBall_self zero_le_one⟩) hyb
        rw [hx0, hy0] at hEq
        linarith [(pre.W_self_band_clear l x y hxy hEq).1]
      · push Not at hyb
        exact hW₁_band_self_avoid l y hyb ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hge, hx0.symm.trans hEq⟩
    · by_contra hge; push Not at hge
      have hy0 : (W₁ l).core y = (W₀ l).core y := hW₁_band_eq l (y, ⟨0, mem_closedBall_self zero_le_one⟩) hge
      by_cases hxb : bS l ≤ ‖(x : Euc 2)‖
      · have hx0 : (W₁ l).core x = (W₀ l).core x := hW₁_band_eq l (x, ⟨0, mem_closedBall_self zero_le_one⟩) hxb
        rw [hx0, hy0] at hEq
        linarith [(pre.W_self_band_clear l x y hxy hEq).2]
      · push Not at hxb
        exact hW₁_band_self_avoid l x hxb ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), hge, hy0.symm.trans hEq.symm⟩
  have hW₁_band_inner : ∀ l, ∃ R_in : ℝ, R_in < bS l ∧
      ∀ p : StandardHandle, R_in ≤ ‖(p.1 : Euc 2)‖ → (W₁ l).framing p = (W₀ l).framing p := by
    intro l
    let FH : Finset (Hits l) :=
      (hHits_fin l).toFinset.attach.image fun h => ⟨h.1, (hHits_fin l).mem_toFinset.mp h.2⟩
    have hFH_all : ∀ h : Hits l, h ∈ FH := fun h =>
      Finset.mem_image.mpr ⟨⟨h.1, (hHits_fin l).mem_toFinset.mpr h.2⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
    let R_in : ℝ := if hne : FH.Nonempty then
      FH.sup' hne (fun h => ‖(h.1.2.2.1 : Euc 2)‖ + r_sep l h) else bS l / 2
    have hRin_lt : R_in < bS l := by
      dsimp only [R_in]
      split_ifs with hne
      · exact (Finset.sup'_lt_iff hne).mpr fun h _ => hr_sep_band l h
      · linarith [base.B.S3.bandStart_pos l]
    refine ⟨R_in, hRin_lt, fun p hp => hW₁_out l p fun h => ?_⟩
    have hne : FH.Nonempty := ⟨h, hFH_all h⟩
    have hle : ‖(h.1.2.2.1 : Euc 2)‖ + r_sep l h ≤ R_in := by
      dsimp only [R_in]; rw [dite_eq_left hne]
      exact Finset.le_sup' (fun h => ‖(h.1.2.2.1 : Euc 2)‖ + r_sep l h) (hFH_all h)
    have htri : ‖(p.1 : Euc 2)‖ ≤ ‖(p.1 : Euc 2) - h.1.2.2.1.1‖ + ‖h.1.2.2.1.1‖ := by
      simpa using norm_add_le ((p.1 : Euc 2) - h.1.2.2.1.1) h.1.2.2.1.1
    have h2 := hD_rh l h
    linarith [hr_sep_pos l h]
  exact ⟨{
    ε_sym := ε_sym
    hε_pos := hε_pos
    hε_le := hε_le
    hε_le_ηM := hε_le_ηM
    sym₀ := sym₀
    W₁ := W₁
    x_q := x_q
    hx_q_hit := hx_q_hit
    hx_q_lt_band := hx_q_lt_band
    hx_q_uniq := hx_q_uniq
    r_q := r_q
    r_s := r_s
    hr_q_pos := hr_q_pos
    hr_s_pos := hr_s_pos
    hW₁_bij := hW₁_bij
    hW₁_band_eq := hW₁_band_eq
    hW₁_band_inner := hW₁_band_inner
    hW₁_q_ball := hW₁_q_ball
    hW₁_sym_ball := hW₁_sym_ball
    hW₁_rng_sub := hW₁_rng_sub
    hW₁_small := hW₁_small
    hW₁_lf := hW₁_lf
    hW₁_sym_clear := hW₁_sym_clear
    hW₁_sym_hit := hW₁_sym_hit
    hW₁_sym_tr := hW₁_sym_tr
    hW₁_central_collar := hW₁_central_collar
    hW₁_foreign_collar := hW₁_foreign_collar
    hW₁_own_bodyPunc := hW₁_own_bodyPunc
    hW₁_foreign_bodyPunc := hW₁_foreign_bodyPunc
    hW₁_outer_meridian_disj := hW₁_outer_meridian_disj
    hW₁_band_self_avoid := hW₁_band_self_avoid
    hW₁_outer_clear := hW₁_outer_clear
    hW₁_self_central := hW₁_self_central }⟩

end Stage1PushBuilder

end Poincare4DModern.Core
