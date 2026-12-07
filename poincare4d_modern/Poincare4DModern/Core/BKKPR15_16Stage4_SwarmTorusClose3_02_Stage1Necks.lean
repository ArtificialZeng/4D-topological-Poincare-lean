import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusClose3_01_NeckGlue
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusTube4D_ArcRouting
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusTwoRoundS2_01_PuncturedAssembly

/-!
# Frontier #3 Closer — Module 02: Unconditional Global Stage-1 Neck Insertion
(`BKKPR15_16Stage4_SwarmTorusClose3_02_Stage1Necks`)

Constructs `SwarmTorusStage1NeckHandoff Qv hLift` **100% unconditionally** for ANY
`Qv : P1APreparedStage3Output_v4 η P` (arbitrary Whitney self- and cross-intersections,
possibly infinite locally finite index type `κ`), ANY `hLift : SwarmCliffordModelLiftEq Qv`,
ANY positive per-label offset ceiling `a_cap : Qv.Q.S.κ → ℝ`, and ANY closed obstacle
`Z_neck : Set M` avoiding `Set.range (Qv.Q.S.whitney l).core \ {Qv.Q.q l}` for all `l`.

## Architecture (Zero Circularity)
1. **Global Puncture Partition**: `exists_swarmDirectV4PuncturePlan Qv` partitions all punctures
   into `isKept` (dummy + kept side of each double point) and `isTubed` (other side, with unique
   kept partner and finite target fiber per label `l`).
2. **Simultaneous Parallel Torus Bands**: `swarm_exists_simultaneous_parallel_tori` assigns
   pairwise-disjoint bands `(α l i, w l)` strictly below `min (a_cap l) (α_max l)` with
   distinct transverse hit points `z_of l (α l i) ∈ ball 0 (bandStart l)`.
3. **2D Guide-Strip Routing & Regular 4D Strip Charts**: `exists_disjoint_2d_strips_in_ball` +
   `exists_regular_injective_strip_chart` (`SwarmTorusTube4D_ArcRouting`) route pairwise-disjoint
   smooth 2D strips `K_strip l i ⊆ ball 0 (1/2)` from each kept partner to `z_of l (α l i)`
   avoiding `x_l` and all other puncture centers, yielding regular injective 4D charts `Ψ q`.
4. **Width-Parameterized Neck Gluing**: `exists_close3_glued_parTorus_family` (`01_NeckGlue`)
   fixes `(sgn q, r_punc q, ρ_neck_max q, y_min q)` BEFORE base thinning `ρ k` is chosen.
   The near-puncture width bound in `Close3GluedNeckTorus.himage_cases` decomposes every glued
   torus into `Neck q ∪ Near q ⊆ interior (N_strip q)` and `Far q ⊆ T_far q` (disjoint from
   every Whitney core and every `NeckBox q'`), giving global pairwise disjointness across all
   (possibly infinite) punctures.
5. **Kept-Handle Simultaneous Thinning**: `KeptDiscs k` (the full handle minus only open
   `isTubed` puncture discs) has injective core pairwise disjoint across `k ≠ l`, simultaneously
   certifying `B.base_sub`, `.localFill` handles (`exists_swarm_local_puncture_fill`),
   `localFill_pw`, `localFill_disj_foreign_stage1`, `hbase_inter_torus`, and `hseam_open`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Foundational Helpers (Thinning, Collars, Parallel Tori, IFT Transitions) -/

section Stage1Helpers

private lemma s1_euc2_abs_le (v : Euc 2) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i

private lemma s1_euc4_norm_le_sum (z : Euc4) :
    ‖z‖ ≤ ‖(euc4ToEuc2Prod z).1‖ + ‖(euc4ToEuc2Prod z).2‖ := by
  have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
  nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2]

private lemma s1_euc2ProdToEuc4_norm_le (u v : Euc 2) :
    ‖euc2ProdToEuc4 (u, v)‖ ≤ ‖u‖ + ‖v‖ := by
  simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using s1_euc4_norm_le_sum (euc2ProdToEuc4 (u, v))

private lemma s1_euc2_fst_le (v : Euc 2) : |v 0| ≤ ‖v‖ := s1_euc2_abs_le v 0
private lemma s1_euc2_snd_le (v : Euc 2) : |v 1| ≤ ‖v‖ := s1_euc2_abs_le v 1

private lemma s1_euc2_norm_le_sum (v : Euc 2) : ‖v‖ ≤ |v 0| + |v 1| := by
  have hsq := euc2_norm_sq_expand v
  nlinarith [norm_nonneg v, abs_nonneg (v 0), abs_nonneg (v 1), sq_abs (v 0), sq_abs (v 1)]

private lemma s1_preparedThinMap_smooth {ρ a : ℝ} (ha : 0 < a) (ha' : a < 1 / 2) :
    ContDiff ℝ ∞ (preparedThinMap ρ a) :=
  (contDiff_affDisc4DInv 0 2).comp
    ((contDiff_thinNormalMap4D (by linarith) (by linarith)).comp (contDiff_affDisc4D 0 2))

private lemma s1_preparedThinMap_inj {ρ a : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    Function.Injective (preparedThinMap ρ a) := by
  have h0 : Function.Injective (affDisc4D (0 : Euc 2) 2) :=
    (show Function.LeftInverse (affDisc4DInv 0 2) (affDisc4D 0 2) from
      affDisc4D_leftInv _ (by norm_num)).injective
  have h1 : Function.Injective (thinNormalMap4D ρ (2 * a)) :=
    (show Function.LeftInverse (thinNormalInv4D ρ (2 * a)) (thinNormalMap4D ρ (2 * a)) from
      thinNormalMap4D_leftInv hρ hρ').injective
  have h2 : Function.Injective (affDisc4DInv (0 : Euc 2) 2) :=
    (show Function.LeftInverse (affDisc4D 0 2) (affDisc4DInv 0 2) from
      affDisc4D_rightInv _ (by norm_num)).injective
  exact h2.comp (h1.comp h0)

private lemma s1_preparedThinMap_bij {ρ a : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (ha : 0 < a) (ha' : a < 1 / 2) (z : Euc4) :
    Function.Bijective (fderiv ℝ (preparedThinMap ρ a) z) := by
  have hA := (contDiff_affDisc4D 0 2).differentiable (by simp)
  have hB := (contDiff_thinNormalMap4D (ρ := ρ) (r₀ := 2 * a)
    (by linarith) (by linarith)).differentiable (by simp)
  have hC := (contDiff_affDisc4DInv 0 2).differentiable (by simp)
  unfold preparedThinMap
  rw [fderiv_comp z (hC _) ((hB.comp hA) z), fderiv_comp z (hB _) (hA z)]
  exact (affDisc4DInv_bijective_fderiv 0 (by norm_num : (2 : ℝ) ≠ 0) _).comp
    ((thinNormalMap4D_bijective_fderiv hρ hρ' (by linarith) (by linarith) _).comp
      (affDisc4D_bijective_fderiv 0 (by norm_num : (2 : ℝ) ≠ 0) _))

private lemma s1_preparedThinMap_const_rho {ρ a : ℝ}
    (ha' : a < 1 / 2) {x v : Euc 2} (hx : ‖x‖ ≤ a) :
    preparedThinMap ρ a (euc2ProdToEuc4 (x, v)) = euc2ProdToEuc4 (x, ρ • v) := by
  rw [preparedThinMap_product_eq_v3,
    thinNormalScale_eq_rho (by linarith : 2 * a < 1) (by linarith)]

private lemma s1_locallyFinite_sigma_fin {M κ : Type*} [TopologicalSpace M]
    {n : κ → ℕ} {A : κ → Set M} {B : (Σ l : κ, Fin (n l)) → Set M}
    (hA : LocallyFinite A) (hsub : ∀ q, B q ⊆ A q.1) : LocallyFinite B := by
  intro x
  obtain ⟨U, hUx, hfin⟩ := hA x
  refine ⟨U, hUx, ?_⟩
  let S : Set (Σ l : κ, Fin (n l)) := ⋃ l ∈ {l : κ | (A l ∩ U).Nonempty},
    Sigma.mk l '' (Set.univ : Set (Fin (n l)))
  have hS_fin : S.Finite :=
    hfin.biUnion fun l _ => (Set.toFinite (Set.univ : Set (Fin (n l)))).image (Sigma.mk l)
  exact hS_fin.subset fun q ⟨y, hyB, hyU⟩ =>
    mem_biUnion ⟨y, hsub q hyB, hyU⟩ ⟨q.2, Set.mem_univ _, rfl⟩

private lemma s1_isCompact_swarmFullThickTorus4D : IsCompact swarmFullThickTorus4D := by
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let g : (BoundaryS1 × BoundaryS1) × ClosedD2 → Euc4 := fun p =>
    torusThickMap p.1.1.1 p.1.2.1 p.2.1
  have hg_cont : Continuous g := by
    have hc1 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
        (1 + (1 / 4 : ℝ) * p.2.1 0) • p.1.1.1) :=
      (continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))).smul
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
    have hc2 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
        (1 + (1 / 4 : ℝ) * p.2.1 1) • p.1.2.1) :=
      (continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))).smul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
    exact contDiff_euc2ProdToEuc4.continuous.comp (hc1.prodMk hc2)
  have heq : swarmFullThickTorus4D = Set.range g := by
    ext z; constructor
    · rintro ⟨θ, φ, v, hθ, hφ, hv, rfl⟩
      exact ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθ⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφ⟩),
              ⟨v, mem_closedBall_zero_iff.mpr hv⟩), rfl⟩
    · rintro ⟨⟨⟨θ, φ⟩, v⟩, rfl⟩
      exact ⟨θ.1, φ.1, v.1, mem_sphere_zero_iff_norm.mp θ.2, mem_sphere_zero_iff_norm.mp φ.2,
        mem_closedBall_zero_iff.mp v.2, rfl⟩
  rw [heq]; exact isCompact_range hg_cont

private lemma s1_eqRec_heq {α : Type*} {P : α → Type*} {a b : α} (h : a = b) (x : P a) :
    HEq (h ▸ x) x := by
  subst h; rfl

private lemma s1_euc2ProdToEuc4_zero : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = (0 : Euc4) := by
  ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4]

private noncomputable def s1_cleOfBij {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (L : E →L[ℝ] E) (hL : Function.Bijective L) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hL.1) (LinearMap.range_eq_top.mpr hL.2)

private lemma s1_symm_contDiffAt_of_rightInv {f : Euc4 → Euc4} {W_f : Set Euc4}
    (hWf : IsOpen W_f) (hf : ContDiffOn ℝ ∞ f W_f)
    {φ : OpenPartialHomeomorph Euc4 Euc4} (hφ_fn : ∀ x ∈ φ.source, φ x = f x)
    {y₀ : Euc4} (hy₀ : y₀ ∈ φ.target) (hx₀_Wf : φ.symm y₀ ∈ W_f)
    (hbij : Function.Bijective (fderiv ℝ f (φ.symm y₀))) :
    ContDiffAt ℝ ∞ φ.symm y₀ := by
  have hfx : ContDiffAt ℝ ∞ f (φ.symm y₀) := hf.contDiffAt (hWf.mem_nhds hx₀_Wf)
  let L := s1_cleOfBij (fderiv ℝ f (φ.symm y₀)) hbij
  have hfd : HasFDerivAt f (L : Euc4 →L[ℝ] Euc4) (φ.symm y₀) :=
    (hfx.differentiableAt (by simp)).hasFDerivAt
  let ψ := hfx.toOpenPartialHomeomorph f hfd (by simp)
  have hx_ψ : φ.symm y₀ ∈ ψ.source := hfx.mem_toOpenPartialHomeomorph_source hfd (by simp)
  have hψ_cd : ContDiffAt ℝ ∞ ψ.symm y₀ := by
    have heq : ψ (φ.symm y₀) = y₀ := by
      change f (φ.symm y₀) = y₀
      rw [← hφ_fn _ (φ.map_target hy₀)]
      exact φ.right_inv hy₀
    rw [← heq]; exact hfx.to_localInverse hfd (by simp)
  have hev : φ.symm =ᶠ[𝓝 y₀] ψ.symm := by
    have h1 : φ.target ∈ 𝓝 y₀ := φ.open_target.mem_nhds hy₀
    have h2 : φ.symm ⁻¹' ψ.source ∈ 𝓝 y₀ :=
      (φ.continuousOn_symm.continuousAt h1).preimage_mem_nhds (ψ.open_source.mem_nhds hx_ψ)
    filter_upwards [h1, h2] with y hy1 hy2
    have hy_eq : ψ (φ.symm y) = y := by
      change f (φ.symm y) = y
      rw [← hφ_fn _ (φ.map_target hy1)]
      exact φ.right_inv hy1
    calc φ.symm y = ψ.symm (ψ (φ.symm y)) := (ψ.left_inv hy2).symm
      _ = ψ.symm y := congrArg ψ.symm hy_eq
  exact hψ_cd.congr_of_eventuallyEq hev

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Every interior Whitney core point `‖x‖ < 1/2` avoids the **entire** `outerCollar m`
(both outer half and inner half) for **every** index `m` (including `m = l`)! -/
lemma close3_whitney_core_avoid_all_collars
    (Qv : P1APreparedStage3Output_v4 η P) (l m : Qv.Q.S.κ)
    {x : ClosedD2} (hx : ‖(x : Euc 2)‖ < 1 / 2) :
    (Qv.Q.S.whitney l).core x ∉ Set.range (Qv.Q.S.outerCollar m).collarMap := by
  by_cases hlm : l = m
  · subst hlm
    rintro ⟨q, hq⟩
    by_cases hq_half : (1 / 2 : ℝ) ≤ ‖(q.1.1 : Euc 2)‖
    · exact Qv.Q.central_core_clear l x (by linarith) ⟨q, hq_half, hq⟩
    · push Not at hq_half
      have hmatch := Qv.Q.inner_match l q hq_half.le
      let p_in : StandardHandle := preparedInnerHandle q hq_half.le
      have hpin_norm : ‖(p_in.1 : Euc 2)‖ = 2 * ‖(q.1.1 : Euc 2)‖ := by
        change ‖(2 : ℝ) • (q.1.1 : Euc 2)‖ = _
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have hpin_half : (1 / 2 : ℝ) ≤ ‖(p_in.1 : Euc 2)‖ := by
        have hq_lo : (1 / 4 : ℝ) ≤ ‖(q.1.1 : Euc 2)‖ := q.2
        linarith
      have hpin_band : Qv.Q.bandStart l ≤ ‖(p_in.1 : Euc 2)‖ :=
        (Qv.Q.bandStart_lt_half l).le.trans hpin_half
      have hEq : (Qv.Q.S.whitney l).framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) =
          (Qv.Q.S.whitney l).framing p_in := by
        change (Qv.Q.S.whitney l).core x = _; rw [← hq, hmatch]
      by_cases hv : (p_in.2 : Euc 2) = 0
      · have hpin_eq : p_in = (p_in.1, ⟨0, mem_closedBall_self zero_le_one⟩) :=
          Prod.ext rfl (Subtype.ext hv)
        rw [hpin_eq] at hEq
        have hne : p_in.1 ≠ x := fun h => by rw [h] at hpin_half; linarith
        have hbad : p_in.1 ∈ Qv.Q.whitneyBad l :=
          ⟨l, x, fun h => hne (congrArg Prod.snd h), hEq.symm⟩
        linarith [Qv.badCentral l p_in.1 hbad]
      · have hpeq := Qv.Q.band_regular_injective l
          (x, ⟨0, mem_closedBall_self zero_le_one⟩) p_in
          (Or.inl rfl) (Or.inr hpin_band) (Or.inr hv) hEq
        have hx_eq : x = p_in.1 := congrArg Prod.fst hpeq
        rw [hx_eq] at hx; linarith
  · exact Set.disjoint_left.mp (Qv.Q.foreign_core_clear l m hlm) ⟨x, rfl⟩

/-- The full union of all `outerCollar m` ranges is closed. -/
lemma close3_isClosed_all_collars (Qv : P1APreparedStage3Output_v4 η P) :
    IsClosed (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace outerCollarAnnulus :=
    isCompact_iff_compactSpace.mp
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  exact Qv.Q.S.outerCollar_lf.isClosed_iUnion fun m =>
    (isCompact_range (Qv.Q.S.outerCollar m).isEmbedding.continuous).isClosed

/-- For ANY `R > 0`, a lifted parallel torus minus `close3ChordBall R` is **100% disjoint**
from EVERY Whitney core `Set.range (Qv.Q.S.whitney m).core` (including `m = l`)! -/
lemma close3_parTorus_far_disjoint_whitney
    (Qv : P1APreparedStage3Output_v4 η P) (hLift : SwarmCliffordModelLiftEq Qv)
    (l m : Qv.Q.S.κ) (sgn : Bool) {α ρ R : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) (hR : 0 < R) :
    Disjoint
      ((swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap ''
        (swarmFullThickTorus4D \ close3ChordBall R))
      (Set.range (Qv.Q.S.whitney m).core) := by
  let T := swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ
  by_cases hml : m = l
  · subst hml
    rw [Set.disjoint_left]
    rintro y ⟨_, ⟨⟨θ, φ, v, hθ, hφ, hv, rfl⟩, hnot⟩, rfl⟩ hyW
    have hmem_bp : T.torusMap (torusThickMap θ φ v) ∈
        (Qv.Q.transverseSurface m).body.thickening ∪ Set.range (Qv.Q.torusPuncture m).framing :=
      T.subset_body_union_puncture ⟨_, ⟨θ, φ, v, hθ, hφ, hv, rfl⟩, rfl⟩
    obtain ⟨w, ⟨hwQ, hw4⟩, hweq⟩ := Qv.body_own_whitney_model m ⟨hyW, hmem_bp⟩
    have hz4 : swarmParTorusMap sgn α ρ (torusThickMap θ φ v) ∈ Metric.closedBall (0 : Euc4) 4 :=
      ball_subset_closedBall (swarmParTorusMap_mem_ball4 sgn hα hρ0 hρ ⟨θ, φ, v, hθ, hφ, hv, rfl⟩)
    have hInj4 := (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
    have hw_eq : w = swarmParTorusMap sgn α ρ (torusThickMap θ φ v) :=
      hInj4 hw4 hz4 (hweq.trans (T.torusMap_eq _))
    rw [hw_eq] at hwQ
    obtain ⟨rfl, rfl⟩ := (swarmParTorusMap_mem_whitneyQuarter_iff sgn hα hρ0 hρ hθ hφ hv).mp hwQ
    have hv0 : |v 0| < 2 := (s1_euc2_fst_le v).trans_lt (by linarith)
    have hv1 : |v 1| < 2 := (s1_euc2_snd_le v).trans_lt (by linarith)
    obtain ⟨k1, k2, _, kdom⟩ := torusThickInv_leftInverse_open hθ hφ hv0 hv1
    have hcd : torusThickMap torusBaseE0 torusBaseE0 v ∈ close3ChordDom :=
      close3_mem_close3ChordDom_of_dist_lt kdom (by rw [k1, k2]; simp)
    have hq0 : ‖close3Q (torusThickMap torusBaseE0 torusBaseE0 v)‖ = 0 := by
      have hsq := close3Q_norm_sq hcd
      rw [k1, k2, sub_self, norm_zero] at hsq
      nlinarith [norm_nonneg (close3Q (torusThickMap torusBaseE0 torusBaseE0 v))]
    exact hnot ⟨hcd, hq0.symm ▸ hR⟩
  · exact (T.disjoint_foreign_whitney m hml).mono_left (Set.image_mono Set.sdiff_subset)

omit [SecondCountableTopology M] in
/-- Local smooth inverse transition map `H` between a regular injective 4D chart `Ψ` centered at
`z₀ = (0, s₀)` and a regular 4D map `G` centered at `0` meeting transversely (`Ψ z₀ = G 0`). -/
lemma close3_local_transition_of_regular
    {Ψ G : Euc4 → M} {U_Ψ U_G : Set Euc4} {s₀ : Euc 2} {r_max : ℝ}
    (hrm : 0 < r_max)
    (hUΨ_open : IsOpen U_Ψ) (hz₀_mem : euc2ProdToEuc4 (0, s₀) ∈ U_Ψ)
    (hΨ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ U_Ψ)
    (hΨ_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ (euc2ProdToEuc4 (0, s₀))) ∘ Ψ)
      (euc2ProdToEuc4 (0, s₀))))
    (hUG_open : IsOpen U_G) (h0_mem : (0 : Euc4) ∈ U_G)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G U_G)
    (hG_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (G 0) ∘ G) 0))
    (hhit : Ψ (euc2ProdToEuc4 (0, s₀)) = G 0)
    (htr : IsManifoldTransverseAt 4
      (fun s : Euc 2 => Ψ (euc2ProdToEuc4 (0, s)))
      (fun u : Euc 2 => G (euc2ProdToEuc4 (u, 0))) s₀ 0) :
    ∃ (r_H : ℝ) (H : Euc4 → Euc4),
      0 < r_H ∧ r_H < r_max ∧ r_H < 1 / 4 ∧
      ContDiffOn ℝ ∞ H (Metric.ball (0 : Euc4) r_H) ∧
      H 0 = 0 ∧
      Function.Bijective (fderiv ℝ H 0) ∧
      Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H 0).comp (euc2ProdToEuc4CLM.comp
        ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))) ∧
      (∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H →
        (euc4ToEuc2Prod (H (euc2ProdToEuc4 (u, 0)))).1 ≠ 0) ∧
      (∀ z ∈ Metric.ball (0 : Euc4) r_H, euc2ProdToEuc4 (0, s₀) + H z ∈ U_Ψ) ∧
      (∀ z ∈ Metric.ball (0 : Euc4) r_H, Ψ (euc2ProdToEuc4 (0, s₀) + H z) = G z) := by
  classical
  let z₀ : Euc4 := euc2ProdToEuc4 (0, s₀)
  let e := chartAt Euc4 (Ψ z₀)
  have he_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (Ψ z₀) :=
    contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (Ψ z₀))
      (mem_chart_source Euc4 (Ψ z₀))
  have hΨ_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ z₀ :=
    hΨ_cd.contMDiffAt (hUΨ_open.mem_nhds hz₀_mem)
  have hG_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G 0 :=
    hG_cd.contMDiffAt (hUG_open.mem_nhds h0_mem)
  let fΨ : Euc4 → Euc4 := fun x => e (Ψ (z₀ + x))
  let fG : Euc4 → Euc4 := fun w => e (G w)
  have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (Ψ z₀))
  let W_Ψ : Set Euc4 := (fun x : Euc4 => z₀ + x) ⁻¹' (U_Ψ ∩ Ψ ⁻¹' e.source)
  have hWΨ_open : IsOpen W_Ψ :=
    (hΨ_cd.continuousOn.isOpen_inter_preimage hUΨ_open e.open_source).preimage
      (continuous_const.add continuous_id)
  have h0_WΨ : (0 : Euc4) ∈ W_Ψ := by
    change z₀ + 0 ∈ U_Ψ ∧ Ψ (z₀ + 0) ∈ e.source
    rw [add_zero]; exact ⟨hz₀_mem, mem_chart_source Euc4 (Ψ z₀)⟩
  have hfΨ_on : ContDiffOn ℝ ∞ fΨ W_Ψ := by
    have h1 : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ Ψ) (U_Ψ ∩ Ψ ⁻¹' e.source) :=
      he_on.comp (hΨ_cd.mono inter_subset_left) inter_subset_right
    exact (contMDiffOn_iff_contDiffOn.mp
      (h1.comp (contDiff_const.add contDiff_id).contMDiff.contMDiffOn (fun _ hx => hx)))
  have hfΨ_cd : ContDiffAt ℝ ∞ fΨ 0 := hfΨ_on.contDiffAt (hWΨ_open.mem_nhds h0_WΨ)
  have hfΨ_fd : fderiv ℝ fΨ 0 = fderiv ℝ (e ∘ Ψ) z₀ := by
    have h1 : ContDiffAt ℝ ∞ (e ∘ Ψ) z₀ := contMDiffAt_iff_contDiffAt.mp (he_cd.comp z₀ hΨ_at)
    have hadd : HasFDerivAt (fun x : Euc4 => z₀ + x) (ContinuousLinearMap.id ℝ Euc4) 0 :=
      (hasFDerivAt_id (0 : Euc4)).const_add z₀
    have hc := fderiv_comp (0 : Euc4)
      (show DifferentiableAt ℝ (e ∘ Ψ) (z₀ + 0) by rw [add_zero]; exact h1.differentiableAt (by simp))
      hadd.differentiableAt
    rw [hadd.fderiv, ContinuousLinearMap.comp_id, add_zero] at hc
    exact hc
  have hfΨ_bij : Function.Bijective (fderiv ℝ fΨ 0) := hfΨ_fd ▸ hΨ_bij
  let L_Ψ : Euc4 ≃L[ℝ] Euc4 := s1_cleOfBij (fderiv ℝ fΨ 0) hfΨ_bij
  have hfd_Ψ : HasFDerivAt fΨ (L_Ψ : Euc4 →L[ℝ] Euc4) 0 :=
    (hfΨ_cd.differentiableAt (by simp)).hasFDerivAt
  let φ : OpenPartialHomeomorph Euc4 Euc4 := hfΨ_cd.toOpenPartialHomeomorph fΨ hfd_Ψ (by simp)
  have h0_φ : (0 : Euc4) ∈ φ.source := hfΨ_cd.mem_toOpenPartialHomeomorph_source hfd_Ψ (by simp)
  have hφ0_eq : φ 0 = fG 0 := by
    change e (Ψ (z₀ + 0)) = e (G 0); rw [add_zero, hhit]
  let W_G : Set Euc4 := U_G ∩ G ⁻¹' e.source
  have hWG_open : IsOpen W_G := hG_cd.continuousOn.isOpen_inter_preimage hUG_open e.open_source
  have h0_WG : (0 : Euc4) ∈ W_G := ⟨h0_mem, by change G 0 ∈ e.source; rw [← hhit]; exact mem_chart_source Euc4 (Ψ z₀)⟩
  have hfG_on : ContDiffOn ℝ ∞ fG W_G :=
    contMDiffOn_iff_contDiffOn.mp (he_on.comp (hG_cd.mono inter_subset_left) inter_subset_right)
  have hfG_cd : ContDiffAt ℝ ∞ fG 0 := hfG_on.contDiffAt (hWG_open.mem_nhds h0_WG)
  -- Open neighborhood `W_b ⊆ W_Ψ ∩ φ.source` of `0` where `fderiv ℝ fΨ` stays bijective:
  have hfd_cont : ContinuousAt (fderiv ℝ fΨ) 0 :=
    (hfΨ_on.continuousOn_fderiv_of_isOpen hWΨ_open (by simp)).continuousAt (hWΨ_open.mem_nhds h0_WΨ)
  let cInv : ℝ := ‖(L_Ψ.symm : Euc4 →L[ℝ] Euc4)‖ + 1
  have hcInv_pos : 0 < cInv := by positivity
  let W_b : Set Euc4 := W_Ψ ∩ φ.source ∩ {x | ‖fderiv ℝ fΨ x - fderiv ℝ fΨ 0‖ < cInv⁻¹}
  have hWb_mem : W_b ∈ 𝓝 (0 : Euc4) :=
    Filter.inter_mem (Filter.inter_mem (hWΨ_open.mem_nhds h0_WΨ) (φ.open_source.mem_nhds h0_φ))
      ((hfd_cont.sub continuousAt_const).norm.preimage_mem_nhds
        (Iio_mem_nhds (by simpa using inv_pos.mpr hcInv_pos)))
  obtain ⟨W_bo, hWbo_sub, hWbo_open, h0_Wbo⟩ := _root_.mem_nhds_iff.mp hWb_mem
  have hWbo_bij : ∀ x ∈ W_bo, Function.Bijective (fderiv ℝ fΨ x) := fun x hx => by
    have hlt : ‖fderiv ℝ fΨ x - fderiv ℝ fΨ 0‖ < cInv⁻¹ := (hWbo_sub hx).2
    have hinj : Function.Injective (fderiv ℝ fΨ x) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      by_contra hv0
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have h1 : v = L_Ψ.symm ((fderiv ℝ fΨ 0 - fderiv ℝ fΨ x) v) := by
        simp only [sub_apply, hv, sub_zero]
        exact (L_Ψ.symm_apply_apply v).symm
      have h2 : ‖v‖ ≤ ‖(L_Ψ.symm : Euc4 →L[ℝ] Euc4)‖ * ‖fderiv ℝ fΨ x - fderiv ℝ fΨ 0‖ * ‖v‖ := by
        calc ‖v‖ = ‖L_Ψ.symm ((fderiv ℝ fΨ 0 - fderiv ℝ fΨ x) v)‖ := congrArg norm h1
          _ ≤ ‖(L_Ψ.symm : Euc4 →L[ℝ] Euc4)‖ * ‖(fderiv ℝ fΨ 0 - fderiv ℝ fΨ x) v‖ :=
              (L_Ψ.symm : Euc4 →L[ℝ] Euc4).le_opNorm _
          _ ≤ ‖(L_Ψ.symm : Euc4 →L[ℝ] Euc4)‖ * (‖fderiv ℝ fΨ 0 - fderiv ℝ fΨ x‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left ((fderiv ℝ fΨ 0 - fderiv ℝ fΨ x).le_opNorm v) (norm_nonneg _)
          _ = ‖(L_Ψ.symm : Euc4 →L[ℝ] Euc4)‖ * ‖fderiv ℝ fΨ x - fderiv ℝ fΨ 0‖ * ‖v‖ := by
              rw [norm_sub_rev, mul_assoc]
      have h3 : ‖(L_Ψ.symm : Euc4 →L[ℝ] Euc4)‖ * ‖fderiv ℝ fΨ x - fderiv ℝ fΨ 0‖ < 1 := by
        calc ‖(L_Ψ.symm : Euc4 →L[ℝ] Euc4)‖ * ‖fderiv ℝ fΨ x - fderiv ℝ fΨ 0‖
            ≤ ‖(L_Ψ.symm : Euc4 →L[ℝ] Euc4)‖ * cInv⁻¹ :=
              mul_le_mul_of_nonneg_left hlt.le (norm_nonneg _)
          _ < cInv * cInv⁻¹ := by
              have : ‖(L_Ψ.symm : Euc4 →L[ℝ] Euc4)‖ < cInv := by dsimp only [cInv]; linarith
              exact mul_lt_mul_of_pos_right this (inv_pos.mpr hcInv_pos)
          _ = 1 := mul_inv_cancel₀ hcInv_pos.ne'
      nlinarith
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let H : Euc4 → Euc4 := fun w => φ.symm (fG w)
  have hH0 : H 0 = 0 := by
    dsimp only [H]; rw [← hφ0_eq]; exact φ.left_inv h0_φ
  let W_dom : Set Euc4 := W_G ∩ fG ⁻¹' φ.target
  have hWdom_open : IsOpen W_dom := hfG_on.continuousOn.isOpen_inter_preimage hWG_open φ.open_target
  have h0_Wdom : (0 : Euc4) ∈ W_dom :=
    ⟨h0_WG, by change fG 0 ∈ φ.target; rw [← hφ0_eq]; exact φ.map_source h0_φ⟩
  have hH_cont_dom : ContinuousOn H W_dom :=
    φ.continuousOn_symm.comp (hfG_on.continuousOn.mono inter_subset_left) inter_subset_right
  let W_open : Set Euc4 := W_dom ∩ H ⁻¹' W_bo
  have hWopen_isOpen : IsOpen W_open := hH_cont_dom.isOpen_inter_preimage hWdom_open hWbo_open
  have h0_Wopen : (0 : Euc4) ∈ W_open := ⟨h0_Wdom, by change H 0 ∈ W_bo; rwa [hH0]⟩
  have hH_on : ContDiffOn ℝ ∞ H W_open := fun w hw =>
    ((s1_symm_contDiffAt_of_rightInv hWΨ_open hfΨ_on (fun _ _ => rfl) hw.1.2
      (hWbo_sub hw.2).1.1 (hWbo_bij (H w) hw.2)).comp w
      (hfG_on.contDiffAt (hWG_open.mem_nhds hw.1.1))).contDiffWithinAt
  have hH_cd_at : ContDiffAt ℝ ∞ H 0 := hH_on.contDiffAt (hWopen_isOpen.mem_nhds h0_Wopen)
  have hH_eq_on : ∀ w ∈ W_open, Ψ (z₀ + H w) = G w := fun w hw => by
    have hΨ_src : Ψ (z₀ + H w) ∈ e.source := (hWbo_sub hw.2).1.1.2
    have hGw_src : G w ∈ e.source := hw.1.1.2
    have he_eq : e (Ψ (z₀ + H w)) = e (G w) := by
      change φ (φ.symm (fG w)) = fG w; exact φ.right_inv hw.1.2
    exact e.injOn hΨ_src hGw_src he_eq
  have hH_eq_ev : ∀ᶠ w in 𝓝 (0 : Euc4), Ψ (z₀ + H w) = G w :=
    Filter.eventually_of_mem (hWopen_isOpen.mem_nhds h0_Wopen) hH_eq_on
  have hH_bij : Function.Bijective (fderiv ℝ H 0) := by
    have hG_e_bij : Function.Bijective (fderiv ℝ fG 0) := by
      change Function.Bijective (fderiv ℝ (e ∘ G) 0)
      dsimp only [e]; rw [hhit]; exact hG_bij
    have hev : fG =ᶠ[𝓝 (0 : Euc4)] fun w => fΨ (H w) :=
      hH_eq_ev.mono fun w hw => by dsimp only [fG, fΨ]; rw [hw]
    have hcomp : fderiv ℝ fG 0 = (fderiv ℝ fΨ 0).comp (fderiv ℝ H 0) := by
      rw [hev.fderiv_eq]
      have h1 := fderiv_comp (0 : Euc4)
        (show DifferentiableAt ℝ fΨ (H 0) by rw [hH0]; exact hfΨ_cd.differentiableAt (by simp))
        (hH_cd_at.differentiableAt (by simp))
      rw [hH0] at h1; exact h1
    have hinj : Function.Injective (fderiv ℝ H 0) := fun u v huv =>
      hG_e_bij.1 (by rw [hcomp]; simp [huv])
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hA_bij := tube4d_transverse_fst_block_bij hΨ_at hΨ_bij hG_at hG_bij hH_cd_at hH0 hH_eq_ev htr
  -- Injectivity of `u ↦ fst (H (u, 0))` near `0` via IFT gives `hH_axis`:
  let ι₁ : Euc 2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
  have hι1_0 : ι₁ 0 = 0 := map_zero ι₁
  let gAx : Euc 2 → Euc 2 := fun u => euc4FstCLM (H (ι₁ u))
  have hgAx_cd : ContDiffAt ℝ ∞ gAx 0 :=
    euc4FstCLM.contDiff.contDiffAt.comp _
      ((show ContDiffAt ℝ ∞ H (ι₁ 0) by rw [hι1_0]; exact hH_cd_at).comp 0 ι₁.contDiff.contDiffAt)
  have hgAx_fd : fderiv ℝ gAx 0 = euc4FstCLM.comp ((fderiv ℝ H 0).comp ι₁) := by
    have h1 : DifferentiableAt ℝ H (ι₁ 0) := by
      rw [hι1_0]; exact hH_cd_at.differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (H ∘ ι₁) 0 := h1.comp 0 ι₁.differentiableAt
    have hc1 : fderiv ℝ gAx 0 = euc4FstCLM.comp (fderiv ℝ (H ∘ ι₁) 0) := by
      have := fderiv_comp (0 : Euc 2) euc4FstCLM.differentiableAt h2
      rw [euc4FstCLM.fderiv] at this; exact this
    have hc2 : fderiv ℝ (H ∘ ι₁) 0 = (fderiv ℝ H 0).comp ι₁ := by
      have := fderiv_comp (0 : Euc 2) h1 ι₁.differentiableAt
      rw [hι1_0, ι₁.fderiv] at this; exact this
    rw [hc1, hc2]
  have hgAx_bij : Function.Bijective (fderiv ℝ gAx 0) := by
    rw [hgAx_fd]; exact hA_bij
  let L_ax : Euc 2 ≃L[ℝ] Euc 2 := s1_cleOfBij (fderiv ℝ gAx 0) hgAx_bij
  have hfd_ax : HasFDerivAt gAx (L_ax : Euc 2 →L[ℝ] Euc 2) 0 :=
    (hgAx_cd.differentiableAt (by simp)).hasFDerivAt
  let φ_ax := hgAx_cd.toOpenPartialHomeomorph gAx hfd_ax (by simp)
  have h0_ax : (0 : Euc 2) ∈ φ_ax.source :=
    hgAx_cd.mem_toOpenPartialHomeomorph_source hfd_ax (by simp)
  obtain ⟨r₁, hr₁0, hr₁_sub⟩ := Metric.isOpen_iff.mp hWopen_isOpen 0 h0_Wopen
  obtain ⟨r₂, hr₂0, hr₂_sub⟩ := Metric.isOpen_iff.mp φ_ax.open_source 0 h0_ax
  let r_H : ℝ := min (min r₁ r₂) (min (r_max / 2) (1 / 8))
  have hrH0 : 0 < r_H := lt_min (lt_min hr₁0 hr₂0) (lt_min (half_pos hrm) (by norm_num))
  have hrH_r1 : r_H ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hrH_r2 : r_H ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨r_H, H, hrH0,
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith),
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by norm_num),
    hH_on.mono (fun z hz => hr₁_sub (Metric.ball_subset_ball hrH_r1 hz)),
    hH0, hH_bij, hA_bij, ?_, ?_, ?_⟩
  · intro u hu0 hu_lt heq
    have hu_src : u ∈ φ_ax.source := hr₂_sub (mem_ball_zero_iff.mpr (hu_lt.trans_le hrH_r2))
    have hgu : φ_ax u = φ_ax 0 := by
      change euc4FstCLM (H (ι₁ u)) = euc4FstCLM (H (ι₁ 0))
      rw [hι1_0, hH0, map_zero]
      exact heq
    have hu_eq : u = 0 := φ_ax.injOn hu_src h0_ax hgu
    simp [hu_eq] at hu0
  · intro z hz; exact (hWbo_sub (hr₁_sub (Metric.ball_subset_ball hrH_r1 hz)).2).1.1.1
  · intro z hz; exact hH_eq_on z (hr₁_sub (Metric.ball_subset_ball hrH_r1 hz))

/-- Thinning avoidance on an arbitrary **closed** base subset `S : Set ClosedD2`:
if `Z` is closed and avoids `W_k.core '' S` and `W_k.framing '' {p | 1/2 ≤ ‖p.1‖ ∧ p.1 ∈ S}`,
then for some `a' ∈ (a₀, 1/2)` and `ρ_max ∈ (0, 1]`, EVERY `a ∈ [a', 1/2)` and `ρ ∈ (0, ρ_max]`
keeps `(W_k.extMap ∘ preparedThinMap ρ a) '' (handleToEuc4 '' {p | p.1 ∈ S})` disjoint from `Z`. -/
lemma close3_thin_subset_avoid_closed
    (Q : P1APreparedStage3Output_piece η P) (k : Q.S.κ)
    {S : Set ClosedD2} (hS_cl : IsClosed S)
    {Z : Set M} (hZ_cl : IsClosed Z)
    (hCore : Disjoint ((Q.S.whitney k).core '' S) Z)
    (hBand : Disjoint ((Q.S.whitney k).framing ''
      {p : StandardHandle | p.1 ∈ S ∧ (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) Z)
    {a₀ : ℝ} (ha₀ : a₀ < 1 / 2) :
    ∃ (a' ρ_max : ℝ), a₀ < a' ∧ a' < 1 / 2 ∧ 0 < ρ_max ∧ ρ_max ≤ 1 ∧
      ∀ (a : ℝ), a' ≤ a → a < 1 / 2 →
      ∀ (ρ : ℝ), 0 < ρ → ρ ≤ ρ_max →
        Disjoint
          (((Q.S.whitney k).extMap ∘ preparedThinMap ρ a) ''
            (handleToEuc4 '' {p : StandardHandle | p.1 ∈ S}))
          Z := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := inferInstance
  let W := Q.S.whitney k
  let U_h : Set StandardHandle := (W.framing ⁻¹' Zᶜ) ∪ (Prod.fst ⁻¹' Sᶜ)
  have hUh_open : IsOpen U_h :=
    (hZ_cl.isOpen_compl.preimage W.framing.continuous).union
      (hS_cl.isOpen_compl.preimage continuous_fst)
  have hBand_sub : {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖} ⊆ U_h := fun p hp => by
    by_cases hpS : p.1 ∈ S
    · exact Or.inl (Set.disjoint_left.mp hBand ⟨p, ⟨hpS, hp⟩, rfl⟩)
    · exact Or.inr hpS
  -- Compactness gives `a' ∈ (a₀, 1/2)` with `{a' ≤ ‖p.1‖} ⊆ U_h`:
  have hBand_ex : ∃ a' : ℝ, a₀ < a' ∧ a' < 1 / 2 ∧
      ∀ p : StandardHandle, a' ≤ ‖(p.1 : Euc 2)‖ → p ∈ U_h := by
    let B : Set StandardHandle := U_hᶜ
    have hB_cpt : IsCompact B := hUh_open.isClosed_compl.isCompact
    by_cases hBe : B = ∅
    · refine ⟨(a₀ + 1 / 2) / 2, by linarith, by linarith, fun p _ => ?_⟩
      by_contra hnot; have : p ∈ B := hnot; rw [hBe] at this; exact this
    · obtain ⟨p_m, hp_m, hmax⟩ := hB_cpt.exists_isMaxOn (Set.nonempty_iff_ne_empty.mpr hBe)
        (continuous_subtype_val.comp continuous_fst).norm.continuousOn
      have hpm_lt : ‖(p_m.1 : Euc 2)‖ < 1 / 2 := by
        by_contra hge; push Not at hge; exact hp_m (hBand_sub hge)
      let a' : ℝ := (max a₀ ‖(p_m.1 : Euc 2)‖ + 1 / 2) / 2
      have hmlt : max a₀ ‖(p_m.1 : Euc 2)‖ < 1 / 2 := max_lt ha₀ hpm_lt
      refine ⟨a', by dsimp only [a']; linarith [le_max_left a₀ ‖(p_m.1 : Euc 2)‖, hmlt],
        by dsimp only [a']; linarith [hmlt], fun p hp => ?_⟩
      by_contra hnot
      have hle : ‖(p.1 : Euc 2)‖ ≤ ‖(p_m.1 : Euc 2)‖ := hmax hnot
      dsimp only [a'] at hp
      linarith [le_max_right a₀ ‖(p_m.1 : Euc 2)‖, hmlt]
  obtain ⟨a', ha₀_lt, ha'_lt, hBand_a'⟩ := hBand_ex
  let v0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  have hCore_sub : (Set.univ : Set ClosedD2) ×ˢ ({v0} : Set ClosedD2) ⊆ U_h := by
    rintro ⟨u, v⟩ ⟨_, hv⟩
    rw [mem_singleton_iff] at hv; subst hv
    by_cases huS : u ∈ S
    · exact Or.inl (Set.disjoint_left.mp hCore ⟨u, huS, rfl⟩)
    · exact Or.inr huS
  obtain ⟨U_t, V_t, _, hVt_open, hU_all, hv0_Vt, hUV_t⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hUh_open hCore_sub
  obtain ⟨r_t, hr_t_pos, hB_rt⟩ := Metric.isOpen_iff.mp hVt_open v0 (hv0_Vt (mem_singleton v0))
  let ρ_max : ℝ := min 1 (r_t / 2)
  refine ⟨a', ρ_max, ha₀_lt, ha'_lt, lt_min zero_lt_one (half_pos hr_t_pos), min_le_left _ _, ?_⟩
  intro a ha_ge ha_lt ρ hρ0 hρ_le
  have hρ1 : ρ ≤ 1 := hρ_le.trans (min_le_left _ _)
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨p, hpS, rfl⟩, rfl⟩ hZ
  let pScaled : StandardHandle :=
    (p.1, ⟨thinNormalScale ρ (2 * a) (2 * ‖(p.1 : Euc 2)‖) • p.2.1, by
      have hc0 : 0 ≤ thinNormalScale ρ (2 * a) (2 * ‖(p.1 : Euc 2)‖) :=
        hρ0.le.trans (thinNormalScale_bounds hρ1 _).1
      have hc1 : thinNormalScale ρ (2 * a) (2 * ‖(p.1 : Euc 2)‖) ≤ 1 :=
        (thinNormalScale_bounds hρ1 _).2
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hc0]
      exact (mul_le_of_le_one_right hc0 (mem_closedBall_zero_iff.mp p.2.2)).trans hc1⟩)
  have hEq : W.extMap (preparedThinMap ρ a (handleToEuc4 p)) = W.framing pScaled := by
    rw [← W.extMap_eq]; congr 1; exact preparedThinMap_product_eq_v3 ρ a p.1.1 p.2.1
  change W.extMap (preparedThinMap ρ a (handleToEuc4 p)) ∈ Z at hZ
  rw [hEq] at hZ
  by_cases hpa : a' ≤ ‖(p.1 : Euc 2)‖
  · rcases hBand_a' pScaled hpa with hnotZ | hnotS
    · exact hnotZ hZ
    · exact hnotS hpS
  · push Not at hpa
    have hsc : thinNormalScale ρ (2 * a) (2 * ‖(p.1 : Euc 2)‖) = ρ :=
      thinNormalScale_eq_rho (by linarith) (by linarith)
    have hmemV : pScaled.2 ∈ V_t := by
      apply hB_rt
      change dist (_ • p.2.1) (0 : Euc 2) < r_t
      rw [dist_zero_right, hsc, norm_smul, Real.norm_of_nonneg hρ0.le]
      have hp2 : ‖(p.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
      have hrr : ρ ≤ r_t / 2 := hρ_le.trans (min_le_right _ _)
      nlinarith
    rcases hUV_t (show pScaled ∈ U_t ×ˢ V_t from ⟨hU_all (Set.mem_univ p.1), hmemV⟩) with hnotZ | hnotS
    · exact hnotZ hZ
    · exact hnotS hpS

omit [SecondCountableTopology M] in
/-- Any smooth everywhere-regular map `F : Euc4 → M` on an open set `U` that is injective on a
compact subset `K ⊆ U` is injective on an open neighborhood `V` with `K ⊆ V ⊆ U`. -/
private lemma s1_exists_open_injOn_of_compact_regular
    {F : Euc4 → M} {U K_c : Set Euc4}
    (hU : IsOpen U) (hK_cpt : IsCompact K_c) (hKU : K_c ⊆ U)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U)
    (hF_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hF_inj : Set.InjOn F K_c) :
    ∃ V : Set Euc4, IsOpen V ∧ K_c ⊆ V ∧ V ⊆ U ∧ Set.InjOn F V := by
  let Good : Set (Euc4 × Euc4) := {pq | pq.1 ∈ U ∧ pq.2 ∈ U ∧ (pq.1 = pq.2 ∨ F pq.1 ≠ F pq.2)}
  have hGood_open : IsOpen Good := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨x, y⟩ ⟨hxU, hyU, hxy⟩
    dsimp only at hxU hyU hxy
    rcases hxy with rfl | hne
    · let e := chartAt Euc4 (F x)
      have he_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (F x) :=
        contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (F x))
          (mem_chart_source Euc4 (F x))
      have hF_at := hF_cd.contMDiffAt (hU.mem_nhds hxU)
      have hcd : ContDiffAt ℝ ∞ (e ∘ F) x := contMDiffAt_iff_contDiffAt.mp (he_cd.comp x hF_at)
      let L := s1_cleOfBij (fderiv ℝ (e ∘ F) x) (hF_bij x hxU)
      have hfd : HasFDerivAt (e ∘ F) (L : Euc4 →L[ℝ] Euc4) x :=
        (hcd.differentiableAt (by simp)).hasFDerivAt
      let φ := hcd.toOpenPartialHomeomorph (e ∘ F) hfd (by simp)
      let W := U ∩ φ.source
      have hW_open : IsOpen W := hU.inter φ.open_source
      have hxW : x ∈ W := ⟨hxU, hcd.mem_toOpenPartialHomeomorph_source hfd (by simp)⟩
      refine Filter.mem_of_superset ((hW_open.prod hW_open).mem_nhds ⟨hxW, hxW⟩) ?_
      rintro ⟨a, b⟩ ⟨⟨haU, haφ⟩, ⟨hbU, hbφ⟩⟩
      refine ⟨haU, hbU, ?_⟩
      by_cases hab : F a = F b
      · left; exact φ.injOn haφ hbφ (by change e (F a) = e (F b); rw [hab])
      · right; exact hab
    · obtain ⟨A, B, hAo, hBo, hxA, hyB, hAB⟩ := t2_separation hne
      let WA := U ∩ F ⁻¹' A
      let WB := U ∩ F ⁻¹' B
      have hWAo : IsOpen WA := hF_cd.continuousOn.isOpen_inter_preimage hU hAo
      have hWBo : IsOpen WB := hF_cd.continuousOn.isOpen_inter_preimage hU hBo
      refine Filter.mem_of_superset ((hWAo.prod hWBo).mem_nhds ⟨⟨hxU, hxA⟩, ⟨hyU, hyB⟩⟩) ?_
      rintro ⟨a, b⟩ ⟨⟨haU, haA⟩, ⟨hbU, hbB⟩⟩
      exact ⟨haU, hbU, Or.inr fun heq => Set.disjoint_left.mp hAB haA (heq ▸ hbB)⟩
  have hKK : K_c ×ˢ K_c ⊆ Good := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine ⟨hKU hx, hKU hy, ?_⟩
    by_cases heq : F x = F y
    · exact Or.inl (hF_inj hx hy heq)
    · exact Or.inr heq
  obtain ⟨V₁, V₂, hV1, hV2, hK1, hK2, hV12⟩ := generalized_tube_lemma hK_cpt hK_cpt hGood_open hKK
  refine ⟨V₁ ∩ V₂ ∩ U, (hV1.inter hV2).inter hU, subset_inter (subset_inter hK1 hK2) hKU,
    inter_subset_right, fun x hx y hy hFxy => ?_⟩
  rcases (hV12 (show (x, y) ∈ V₁ ×ˢ V₂ from ⟨hx.1.1, hy.1.2⟩)).2.2 with h | h
  · exact h
  · exact (h hFxy).elim

/-- Open regular injective neighborhood of `handleToEuc4 '' {p | p.1 ∈ S}` for any closed subset
`S : Set ClosedD2` on which `(whitney k).core` is injective! -/
lemma close3_kept_handle_inj_and_regular
    (Qv : P1APreparedStage3Output_v4 η P) (k : Qv.Q.S.κ)
    {S : Set ClosedD2} (hS_cl : IsClosed S)
    (hS_inj : Set.InjOn (Qv.Q.S.whitney k).core S)
    {a : ℝ} (ha_lo : Qv.Q.bandStart k < a) (ha_hi : a < 1 / 2) :
    ∃ ρ_inj : ℝ, 0 < ρ_inj ∧ ρ_inj ≤ 1 ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ_inj →
        let F := (Qv.Q.S.whitney k).extMap ∘ preparedThinMap ρ a
        ∃ V : Set Euc4,
          IsOpen V ∧
          handleToEuc4 '' {p : StandardHandle | p.1 ∈ S} ⊆ V ∧
          ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F V ∧
          (∀ z ∈ V, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z)) ∧
          Set.InjOn F V := by
  classical
  let W := Qv.Q.S.whitney k
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace StandardHandle := inferInstance
  let Bad : Set (StandardHandle × StandardHandle) :=
    {pq | pq.1 ≠ pq.2 ∧ W.framing pq.1 = W.framing pq.2}
  have hBad_cl : IsClosed Bad := swarm_isClosed_offdiag_coincidences W.framing W.locally_injective
  let A : Set StandardHandle :=
    {p : StandardHandle | p.1 ∈ S ∧ ((p.2 : Euc 2) = 0 ∨ Qv.Q.bandStart k ≤ ‖(p.1 : Euc 2)‖)}
  have hA_cpt : IsCompact A :=
    ((hS_cl.preimage continuous_fst).inter
      ((isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const).union
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm))).isCompact
  have hAA_sub : A ×ˢ A ⊆ Badᶜ := by
    rintro ⟨p, q⟩ ⟨⟨hpS, hpB⟩, ⟨hqS, hqB⟩⟩ ⟨hne, hEq⟩
    by_cases hzero : (p.2 : Euc 2) = 0 ∧ (q.2 : Euc 2) = 0
    · have hp_eq : p = (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext hzero.1)
      have hq_eq : q = (q.1, ⟨0, mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext hzero.2)
      rw [hp_eq, hq_eq] at hEq
      exact hne (by rw [hp_eq, hq_eq, hS_inj hpS hqS hEq])
    · push Not at hzero
      have hnz : (p.2 : Euc 2) ≠ 0 ∨ (q.2 : Euc 2) ≠ 0 := by
        by_cases hp0 : (p.2 : Euc 2) = 0; exact Or.inr (hzero hp0); exact Or.inl hp0
      exact hne (Qv.Q.band_regular_injective k p q hpB hqB hnz hEq)
  obtain ⟨U_A, V_A, hUA, hVA, hAU, hAV, hUV⟩ :=
    generalized_tube_lemma hA_cpt hA_cpt hBad_cl.isOpen_compl hAA_sub
  obtain ⟨r_inj, hr_inj0, hr_inj_sub⟩ :=
    hA_cpt.exists_thickening_subset_open (hUA.inter hVA) (subset_inter hAU hAV)
  let ρ_inj : ℝ := min 1 (r_inj / 2)
  refine ⟨ρ_inj, lt_min zero_lt_one (half_pos hr_inj0), min_le_left _ _, fun ρ hρ0 hρ_le => ?_⟩
  have hρ1 : ρ ≤ 1 := hρ_le.trans (min_le_left _ _)
  let F : Euc4 → M := W.extMap ∘ preparedThinMap ρ a
  have ha_pos : 0 < a := (Qv.Q.bandStart_pos k).trans ha_lo
  have hT_cd : ContDiff ℝ ∞ (preparedThinMap ρ a) := s1_preparedThinMap_smooth ha_pos ha_hi
  have hT_bij : ∀ z, Function.Bijective (fderiv ℝ (preparedThinMap ρ a) z) :=
    s1_preparedThinMap_bij hρ0 hρ1 ha_pos ha_hi
  have hReg_W (p : StandardHandle) :
      ∃ U : Set Euc4, IsOpen U ∧ handleToEuc4 p ∈ U ∧
        ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (W.extMap z) ∘ W.extMap) z) := by
    let e0 := chartAt Euc4 (W.extMap (handleToEuc4 p))
    have hcont : ContDiffAt ℝ ∞ (e0 ∘ W.extMap) (handleToEuc4 p) :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
          (mem_chart_source Euc4 _)).comp _ W.contMDiff_extMap.contMDiffAt)
    have hsrc : W.extMap ⁻¹' e0.source ∈ 𝓝 (handleToEuc4 p) :=
      W.contMDiff_extMap.continuous.continuousAt.preimage_mem_nhds
        (e0.open_source.mem_nhds (mem_chart_source Euc4 _))
    obtain ⟨U, hU_sub, hU_open, hpU⟩ :=
      _root_.mem_nhds_iff.mp (Filter.inter_mem hsrc
        (tube4d_bijective_fderiv_eventually hcont (Qv.Q.S.whitney_bij_fderiv k p)))
    refine ⟨U, hU_open, hpU, fun z hz => ?_⟩
    let e1 := chartAt Euc4 (W.extMap z)
    have hz_src : W.extMap z ∈ e0.source := (hU_sub hz).1
    obtain ⟨htr_cd, htr_bij⟩ := tube4d_chart_transition_bij
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
      hz_src (mem_chart_source Euc4 _)
    have hev : (e1 ∘ W.extMap) =ᶠ[𝓝 z] (e1 ∘ e0.symm) ∘ (e0 ∘ W.extMap) := by
      filter_upwards [W.contMDiff_extMap.continuous.continuousAt.preimage_mem_nhds
        (e0.open_source.mem_nhds hz_src)] with w hw
      simp only [Function.comp_apply, e0.left_inv hw]
    have hd0 : DifferentiableAt ℝ (e0 ∘ W.extMap) z :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)).contMDiffAt
          (e0.open_source.mem_nhds hz_src)).comp _ W.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    rw [hev.fderiv_eq, fderiv_comp z (htr_cd.differentiableAt (by simp)) hd0]
    exact htr_bij.comp (hU_sub hz).2
  choose UW hUW_open hUW_mem hUW_bij using hReg_W
  let U_regW : Set Euc4 := ⋃ p : StandardHandle, UW p
  let U_regF : Set Euc4 := preparedThinMap ρ a ⁻¹' U_regW
  have hUregF_open : IsOpen U_regF := (isOpen_iUnion hUW_open).preimage hT_cd.continuous
  have hUregF_bij : ∀ z ∈ U_regF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z) := by
    intro z hz
    rcases mem_iUnion.mp hz with ⟨p, hp⟩
    have hWe_cd : ContDiffAt ℝ ∞ (chartAt Euc4 (W.extMap (preparedThinMap ρ a z)) ∘ W.extMap)
        (preparedThinMap ρ a z) :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
          (mem_chart_source Euc4 _)).comp _ W.contMDiff_extMap.contMDiffAt)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (W.extMap (preparedThinMap ρ a z)) ∘ W.extMap) ∘
      preparedThinMap ρ a) z)
    rw [fderiv_comp z (hWe_cd.differentiableAt (by simp)) (hT_cd.differentiable (by simp) z)]
    exact (hUW_bij p _ hp).comp (hT_bij z)
  let mp (s : StandardHandle) : StandardHandle :=
    (s.1, ⟨thinNormalScale ρ (2 * a) (2 * ‖(s.1 : Euc 2)‖) • s.2.1, by
      have hc0 : 0 ≤ thinNormalScale ρ (2 * a) (2 * ‖(s.1 : Euc 2)‖) :=
        hρ0.le.trans (thinNormalScale_bounds hρ1 _).1
      have hc1 : thinNormalScale ρ (2 * a) (2 * ‖(s.1 : Euc 2)‖) ≤ 1 :=
        (thinNormalScale_bounds hρ1 _).2
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hc0]
      exact (mul_le_of_le_one_right hc0 (mem_closedBall_zero_iff.mp s.2.2)).trans hc1⟩)
  have hmp_mem : ∀ s : StandardHandle, s.1 ∈ S → mp s ∈ U_A ∩ V_A := fun s hsS => by
    apply hr_inj_sub
    by_cases hsb : Qv.Q.bandStart k ≤ ‖(s.1 : Euc 2)‖
    · exact Metric.self_subset_thickening hr_inj0 A ⟨hsS, Or.inr hsb⟩
    · push Not at hsb
      have hsc : thinNormalScale ρ (2 * a) (2 * ‖(s.1 : Euc 2)‖) = ρ :=
        thinNormalScale_eq_rho (by linarith) (by linarith)
      rw [Metric.mem_thickening_iff]
      refine ⟨(s.1, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hsS, Or.inl rfl⟩, ?_⟩
      change max (dist s.1 s.1) (dist (mp s).2 ⟨0, _⟩) < r_inj
      rw [dist_self, max_eq_right dist_nonneg]
      change dist (_ • s.2.1) (0 : Euc 2) < r_inj
      rw [dist_zero_right, hsc, norm_smul, Real.norm_of_nonneg hρ0.le]
      have hs2 : ‖(s.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp s.2.2
      have hrr : ρ ≤ r_inj / 2 := hρ_le.trans (min_le_right _ _)
      nlinarith
  let K_S : Set Euc4 := handleToEuc4 '' {p : StandardHandle | p.1 ∈ S}
  have hKS_cpt : IsCompact K_S :=
    (hS_cl.preimage continuous_fst).isCompact.image isEmbedding_handleToEuc4.continuous
  have hKS_sub : K_S ⊆ U_regF := by
    rintro _ ⟨p, -, rfl⟩
    change preparedThinMap ρ a (handleToEuc4 p) ∈ U_regW
    rw [show preparedThinMap ρ a (handleToEuc4 p) = handleToEuc4 (mp p) from
      preparedThinMap_product_eq_v3 ρ a p.1.1 p.2.1]
    exact mem_iUnion.mpr ⟨mp p, hUW_mem (mp p)⟩
  have hKS_inj : Set.InjOn F K_S := by
    rintro _ ⟨p, hpS, rfl⟩ _ ⟨q, hqS, rfl⟩ hEq
    have hEq' : W.framing (mp p) = W.framing (mp q) := by
      rw [← W.extMap_eq, ← W.extMap_eq,
        show handleToEuc4 (mp p) = preparedThinMap ρ a (handleToEuc4 p) from
          (preparedThinMap_product_eq_v3 ρ a p.1.1 p.2.1).symm,
        show handleToEuc4 (mp q) = preparedThinMap ρ a (handleToEuc4 q) from
          (preparedThinMap_product_eq_v3 ρ a q.1.1 q.2.1).symm]
      exact hEq
    have hmp_eq : mp p = mp q := by
      by_contra hne
      exact hUV (show (mp p, mp q) ∈ U_A ×ˢ V_A from ⟨(hmp_mem p hpS).1, (hmp_mem q hqS).2⟩) ⟨hne, hEq'⟩
    exact s1_preparedThinMap_inj hρ0 hρ1 (by
      rw [show preparedThinMap ρ a (handleToEuc4 p) = handleToEuc4 (mp p) from
            preparedThinMap_product_eq_v3 ρ a p.1.1 p.2.1,
          show preparedThinMap ρ a (handleToEuc4 q) = handleToEuc4 (mp q) from
            preparedThinMap_product_eq_v3 ρ a q.1.1 q.2.1, hmp_eq])
  obtain ⟨V, hVo, hKV, hVU, hVinj⟩ := s1_exists_open_injOn_of_compact_regular
    hUregF_open hKS_cpt hKS_sub (W.contMDiff_extMap.comp hT_cd.contMDiff).contMDiffOn
    hUregF_bij hKS_inj
  exact ⟨V, hVo, hKV, (W.contMDiff_extMap.comp hT_cd.contMDiff).contMDiffOn,
    fun z hz => hUregF_bij z (hVU hz), hVinj⟩

/-- Seam openness (`hseam_open`) for any glued parallel torus satisfying `hseam_collar_eq`! -/
private lemma s1_seam_open_of_collar
    {Q : P1APreparedStage3Output_piece η P} {k : Q.S.κ}
    {C : P1APunctureChoice_piece Q k} {δ : C.Sizes} {a : ℝ}
    (ha_hi : a < 1 / 2)
    (base : P1ABaseFamily_piece C δ a) (ρ : base.Thinning)
    (j : Fin C.g) (huj_lt_a : ‖C.u j‖ + δ.1 j < a)
    {torusMap : Euc4 → M}
    (hcollar : ∀ u v : Euc 2, 63 / 64 ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      ∃ z ∈ modelPuncturedTorus4D,
        (‖u‖ < 1 → ‖v‖ < 1 → z ∈ modelPuncturedTorus4DInt) ∧
        torusMap z = (Q.S.whitney k).extMap (euc2ProdToEuc4 (C.u j + δ.1 j • u, ρ.1 • v)))
    (p : StandardHandle) (hp : ‖(p.1 : Euc 2) - C.u j‖ = δ.1 j) (hpv : (p.2 : Euc 2) ∈ OpenD2) :
    ∃ W : Set M, IsOpen W ∧ base.F ρ (handleToEuc4 p) ∈ W ∧
      W ⊆ base.F ρ '' (handleToEuc4 '' (handleInterior ∩
        {q : StandardHandle | ∀ l, δ.1 l < ‖(q.1 : Euc 2) - C.u l‖})) ∪
        (torusMap '' modelPuncturedTorus4DInt) ∪
        base.F ρ '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc 2) - C.u j‖ = δ.1 j} ∩
          {q : StandardHandle | (q.2 : Euc 2) ∈ OpenD2})) := by
  let F := base.F ρ
  have hUF_open : IsOpen (base.UF ρ) := (base.chartOK ρ).1
  have hF_cd := (base.chartOK ρ).2.1
  have hF_bij := (base.chartOK ρ).2.2.1
  have hp_other : ∀ l : Fin C.g, l ≠ j → δ.1 l < ‖(p.1 : Euc 2) - C.u l‖ := fun l hlj => by
    have hgap := C.size_gap δ hlj
    have htri := norm_sub_le ((p.1 : Euc 2) - C.u l) ((p.1 : Euc 2) - C.u j)
    rw [show ((p.1 : Euc 2) - C.u l) - ((p.1 : Euc 2) - C.u j) = C.u j - C.u l by abel,
      norm_sub_rev (C.u j) (C.u l)] at htri
    linarith [hp]
  have hp_ret : ∀ l : Fin C.g, δ.1 l ≤ ‖(p.1 : Euc 2) - C.u l‖ := fun l =>
    if h : l = j then h ▸ hp.ge else (hp_other l h).le
  have hp_UF : handleToEuc4 p ∈ base.UF ρ := (base.chartOK ρ).2.2.2.1 ⟨p, hp_ret, rfl⟩
  have hδpos : 0 < δ.1 j := C.size_pos δ j
  have hp_n_a : ‖(p.1 : Euc 2)‖ < a := by
    have htri := norm_add_le (C.u j) ((p.1 : Euc 2) - C.u j)
    rw [add_sub_cancel] at htri; linarith [hp, huj_lt_a]
  let U0 : Set Euc4 := base.UF ρ ∩
    ({z : Euc4 | ‖euc4FstCLM z‖ < a} ∩
     ({z : Euc4 | ‖euc4SndCLM z‖ < 1} ∩
      ({z : Euc4 | (63 / 64 : ℝ) * δ.1 j < ‖euc4FstCLM z - C.u j‖} ∩
       ⋂ l : {l : Fin C.g // l ≠ j}, {z : Euc4 | δ.1 l.1 < ‖euc4FstCLM z - C.u l.1‖})))
  have hU0_open : IsOpen U0 :=
    hUF_open.inter
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
       ((isOpen_lt euc4SndCLM.continuous.norm continuous_const).inter
        ((isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm).inter
         (isOpen_iInter_of_finite fun l =>
           isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm))))
  have hp_U0 : handleToEuc4 p ∈ U0 := by
    refine ⟨hp_UF, ?_, ?_, ?_, mem_iInter.mpr fun l => ?_⟩
    · simpa [handleToEuc4, euc4FstCLM] using hp_n_a
    · simpa [handleToEuc4, euc4SndCLM, OpenD2, mem_ball_zero_iff] using hpv
    · simp only [Set.mem_ofPred_eq, handleToEuc4, euc4FstCLM, ContinuousLinearMap.coe_mk',
        LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hp]; nlinarith
    · simp only [Set.mem_ofPred_eq, handleToEuc4, euc4FstCLM, ContinuousLinearMap.coe_mk',
        LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact hp_other l.1 l.2
  -- Use IFT on `chartAt (F (handleToEuc4 p)) ∘ F` to get an open image `W ⊆ F '' U0`:
  let x0 := handleToEuc4 p
  let e := chartAt Euc4 (F x0)
  have hF_at := hF_cd.contMDiffAt (hUF_open.mem_nhds hp_UF)
  have he_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (F x0) :=
    contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (F x0))
      (mem_chart_source Euc4 (F x0))
  have hcd : ContDiffAt ℝ ∞ (e ∘ F) x0 := contMDiffAt_iff_contDiffAt.mp (he_cd.comp x0 hF_at)
  let L := s1_cleOfBij (fderiv ℝ (e ∘ F) x0) (hF_bij x0 hp_UF)
  have hfd : HasFDerivAt (e ∘ F) (L : Euc4 →L[ℝ] Euc4) x0 :=
    (hcd.differentiableAt (by simp)).hasFDerivAt
  let φ := hcd.toOpenPartialHomeomorph (e ∘ F) hfd (by simp)
  have hx0_φ : x0 ∈ φ.source := hcd.mem_toOpenPartialHomeomorph_source hfd (by simp)
  let U1 : Set Euc4 := U0 ∩ φ.source ∩ F ⁻¹' e.source
  have hU1_open : IsOpen U1 := by
    have h := hF_cd.continuousOn.isOpen_inter_preimage hUF_open e.open_source
    have hEq : U1 = (U0 ∩ φ.source) ∩ (base.UF ρ ∩ F ⁻¹' e.source) := by
      ext z; simp only [U1, mem_inter_iff, mem_preimage]
      exact ⟨fun ⟨⟨h0, h1⟩, h2⟩ => ⟨⟨h0, h1⟩, h0.1, h2⟩, fun ⟨⟨h0, h1⟩, _, h2⟩ => ⟨⟨h0, h1⟩, h2⟩⟩
    rw [hEq]; exact (hU0_open.inter φ.open_source).inter h
  -- `W := e.source ∩ e ⁻¹' (φ '' U1)` is open and contained in `F '' U0`!
  have hφU1_open : IsOpen (φ '' U1) :=
    φ.isOpen_image_of_subset_source hU1_open (fun _ h => h.1.2)
  let W : Set M := e.source ∩ e ⁻¹' (φ '' U1)
  have hW_open : IsOpen W := e.continuousOn.isOpen_inter_preimage e.open_source hφU1_open
  have hx0_U1 : x0 ∈ U1 := ⟨⟨hp_U0, hx0_φ⟩, mem_chart_source Euc4 (F x0)⟩
  have hFx0_W : F x0 ∈ W := ⟨mem_chart_source Euc4 (F x0), ⟨x0, hx0_U1, rfl⟩⟩
  refine ⟨W, hW_open, hFx0_W, fun y hy => ?_⟩
  rcases hy.2 with ⟨z, hzU1, hφz⟩
  have hy_eq : y = F z := e.injOn hy.1 hzU1.2 (hφz.symm)
  rw [hy_eq]
  have hz0 := hzU1.1.1
  have hza : ‖euc4FstCLM z‖ < a := hz0.2.1
  have hzv : ‖euc4SndCLM z‖ < 1 := hz0.2.2.1
  have hz_lo : (63 / 64 : ℝ) * δ.1 j < ‖euc4FstCLM z - C.u j‖ := hz0.2.2.2.1
  have hz_oth : ∀ l : Fin C.g, l ≠ j → δ.1 l < ‖euc4FstCLM z - C.u l‖ := fun l hlj =>
    mem_iInter.mp hz0.2.2.2.2 ⟨l, hlj⟩
  let q : StandardHandle :=
    (⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr (by linarith : ‖euc4FstCLM z‖ ≤ 1)⟩,
     ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr hzv.le⟩)
  have hzq : handleToEuc4 q = z := euc2ProdToEuc4_euc4ToEuc2Prod z
  rcases lt_trichotomy ‖euc4FstCLM z - C.u j‖ (δ.1 j) with hlt | heq | hgt
  · left; right
    let u : Euc 2 := (δ.1 j)⁻¹ • (euc4FstCLM z - C.u j)
    have hun : ‖u‖ = (δ.1 j)⁻¹ * ‖euc4FstCLM z - C.u j‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδpos.le)]
    have hu_lo : 63 / 64 ≤ ‖u‖ := by
      rw [hun, inv_mul_eq_div, le_div_iff₀ hδpos]; linarith
    have hu_lt : ‖u‖ < 1 := by
      rw [hun, inv_mul_eq_div, div_lt_one hδpos]; exact hlt
    obtain ⟨w, _, hw_int, hw_eq⟩ := hcollar u (euc4SndCLM z) hu_lo hu_lt.le hzv.le
    refine ⟨w, hw_int hu_lt hzv, ?_⟩
    rw [hw_eq]
    have hadd : C.u j + δ.1 j • u = euc4FstCLM z := by
      dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hδpos.ne', one_smul, add_sub_cancel]
    rw [hadd]
    change (Q.S.whitney k).extMap _ = (Q.S.whitney k).extMap (preparedThinMap ρ.1 a z)
    congr 1
    have hth := s1_preparedThinMap_const_rho (ρ := ρ.1) (a := a) (x := (euc4ToEuc2Prod z).1)
      (v := (euc4ToEuc2Prod z).2) ha_hi hza.le
    rw [euc2ProdToEuc4_euc4ToEuc2Prod z] at hth
    exact hth.symm
  · right
    exact ⟨handleToEuc4 q, ⟨q, ⟨heq, mem_ball_zero_iff.mpr hzv⟩, rfl⟩, by rw [hzq]⟩
  · left; left
    refine ⟨handleToEuc4 q, ⟨q, ⟨⟨mem_ball_zero_iff.mpr (by linarith), mem_ball_zero_iff.mpr hzv⟩,
      fun l => if h : l = j then h ▸ hgt else hz_oth l h⟩, rfl⟩, by rw [hzq]⟩

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- 4-hop (`≤ 5`) control-diameter lemma: if compact `A` and `B` both have
`HasControlDiameter r (stage4PieceRadius_A3 η)` and intersect, then `A` admits an open
neighborhood `O_small ⊇ A` such that `O_small ∪ B` has `HasControlDiameter r (stage4LoopFillRadius_A3 η)`. -/
private lemma s1_exists_open_union_loopFill_small
    (hr_cont : Continuous r)
    {A B : Set M} (_hA_cpt : IsCompact A)
    (hA_sm : HasControlDiameter r (stage4PieceRadius_A3 η) A)
    (hB_sm : HasControlDiameter r (stage4PieceRadius_A3 η) B)
    (hAB : (A ∩ B).Nonempty) :
    ∃ O : Set M, IsOpen O ∧ A ⊆ O ∧
      HasControlDiameter r (stage4LoopFillRadius_A3 η) (O ∪ B) := by
  let δ := stage4PieceRadius_A3 η
  have hpt (a : M) : ∃ U : Set M, IsOpen U ∧ a ∈ U ∧
      ∀ x ∈ U, dist (r x) (r a) < δ (r x) ∧ dist (r a) (r x) < δ (r a) := by
    have h1 : IsOpen {x : M | dist (r x) (r a) < δ (r x)} :=
      isOpen_lt (hr_cont.dist continuous_const) (δ.continuous_toFun.comp hr_cont)
    have h2 : IsOpen {x : M | dist (r a) (r x) < δ (r a)} :=
      isOpen_lt (continuous_const.dist hr_cont) continuous_const
    exact ⟨_, h1.inter h2, ⟨by simp [δ.pos], by simp [δ.pos]⟩, fun _ hx => hx⟩
  choose U hUo haU hUbd using hpt
  let O : Set M := ⋃ a ∈ A, U a
  refine ⟨O, isOpen_biUnion fun a _ => hUo a, fun a ha => mem_biUnion ha (haU a), ?_⟩
  obtain ⟨z0, hz0A, hz0B⟩ := hAB
  -- Every `x ∈ O ∪ B` reaches `z0` in ≤ 2 steps of size `δ = chainControlRadius loopFill 5`!
  have h2hop (x : M) (hx : x ∈ O ∪ B) :
      ∃ m : M,
        dist (r x) (r m) < δ (r x) ∧ dist (r m) (r z0) < δ (r m) ∧
        dist (r z0) (r m) < δ (r z0) ∧ dist (r m) (r x) < δ (r m) := by
    rcases hx with hxO | hxB
    · rcases mem_iUnion₂.mp hxO with ⟨a, haA, hxa⟩
      obtain ⟨h1, h2⟩ := hUbd a x hxa
      exact ⟨a, h1, hA_sm a haA z0 hz0A, hA_sm z0 hz0A a haA, h2⟩
    · exact ⟨z0, hB_sm x hxB z0 hz0B, by simp [δ.pos], by simp [δ.pos], hB_sm z0 hz0B x hxB⟩
  refine hasControlDiameter_of_chain (N := 5) (by omega) fun x hx y hy => ?_
  obtain ⟨mx, hxm, hmz, _, _⟩ := h2hop x hx
  obtain ⟨my, _, _, hzm, hmy⟩ := h2hop y hy
  refine ⟨![x, mx, z0, z0, my, y], rfl, rfl, fun i => ?_⟩
  fin_cases i
  · exact hxm
  · exact hmz
  · change dist (r z0) (r z0) < δ (r z0)
    rw [dist_self]; exact δ.pos (r z0)
  · exact hzm
  · exact hmy

end Stage1Helpers

/-! ## Section 2: Master Unconditional Stage-1 Neck Insertion Theorem -/

section MasterStage1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Complete output bundle of Module 02 (`exists_close3_stage1_neckHandoff`): a literal
`SwarmTorusStage1NeckHandoff Qv hLift` enriched with positive parallel-band bounds `≤ a_cap l`,
explicit `NeckBox ∪ ParTor` decomposition avoiding `Z_neck`, `.localFill` clearance from `Z_neck`,
and full outer-collar clearance across all labels `m`. -/
structure Close3Stage1Result
    (Qv : P1APreparedStage3Output_v4 η P)
    (hLift : SwarmCliffordModelLiftEq Qv)
    (a_cap : Qv.Q.S.κ → ℝ)
    (Z_neck Z_base : Set M) where
  S1 : SwarmTorusStage1NeckHandoff Qv hLift
  hBase_disj_Zbase : ∀ m : Qv.Q.S.κ,
    Disjoint ((S1.B.base m).F (S1.ρ m) '' (handleToEuc4 '' {p : StandardHandle |
      ∀ j : Fin (S1.C m).g, S1.isParTorus m j → (S1.δ m).1 j ≤ ‖(p.1 : Euc 2) - (S1.C m).u j‖}))
      Z_base
  hα_bounds : ∀ x : SwarmStage1ParPunctureIdx S1,
    let l := S1.parTorusLabel x.1 x.2.1 x.2.2
    let α := S1.parTorusAlpha x.1 x.2.1 x.2.2
    let ρ := S1.parTorusRho x.1 x.2.1 x.2.2
    0 < α ∧ α ≤ a_cap l ∧ α ≤ 1 / 200 ∧ ρ ≤ α / 8
  hPar_decomp : ∀ (x : SwarmStage1ParPunctureIdx S1),
    let l := S1.parTorusLabel x.1 x.2.1 x.2.2
    let sgn := S1.parTorusSgn x.1 x.2.1 x.2.2
    let hb := S1.parTorus_bounds x.1 x.2.1 x.2.2
    ∃ NeckBox : Set M,
      IsCompact NeckBox ∧
      Disjoint NeckBox Z_neck ∧
      (∀ m, Disjoint NeckBox (Set.range (Qv.Q.S.outerCollar m).collarMap)) ∧
      (S1.t x.1).torusMap x.2.1 '' modelPuncturedTorus4D ⊆
        NeckBox ∪
        (swarmLiftParTorus Qv hLift l sgn hb.1 hb.2.1 hb.2.2).torusMap ''
          (swarmFullThickTorus4D \ close3ChordBall ((S1.δ x.1).1 x.2.1))
  hLocal_disj_Zneck : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g),
    ¬ S1.isParTorus k j →
      Disjoint
        ((S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C k).u j‖ ≤ (S1.δ k).1 j}))
        Z_neck
  hTor_disj_all_collars : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (m : Qv.Q.S.κ),
    Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D)
      (Set.range (Qv.Q.S.outerCollar m).collarMap)
  hTor_disj_contractionNeck_same : ∀ (x : SwarmStage1ParPunctureIdx S1) (η_n : ℝ),
    let l := S1.parTorusLabel x.1 x.2.1 x.2.2
    Disjoint
      ((swarmLiftParTorus Qv hLift l
        (S1.parTorusSgn x.1 x.2.1 x.2.2)
        (S1.parTorus_bounds x.1 x.2.1 x.2.2).1
        (S1.parTorus_bounds x.1 x.2.1 x.2.2).2.1
        (S1.parTorus_bounds x.1 x.2.1 x.2.2).2.2).torusMap '' swarmFullThickTorus4D)
      ((fun u : SphereS2 => (Qv.Q.cornerChart l).chart.scaledEmbed
        (swarmBlendNeckShifted η_n (u.1, 0))) '' swarmContractionNeck)

private lemma s1_piece_le_chain3_loopFill (η : ControlRadius) (t : HalfLine) :
    stage4PieceRadius_A3 η t ≤ chainControlRadius (stage4LoopFillRadius_A3 η) 3 (by omega) t := by
  rw [stage4PieceRadius_eq_div_A3]
  unfold stage4LoopFillRadius_A3 stage4CapSepRadius_A3
  repeat' rw [chainControlRadius_eq_div_of_one_lipschitz _
    (chainControlRadius_one_lipschitz _ (by omega))]
  rw [chainControlRadius_eq_div_of_one_lipschitz _ (stage4GropeTargetRadius_one_lipschitz_A3 η)]
  have hpos := (stage4GropeTargetRadius_A3 η).pos t
  norm_num; linarith

omit [SecondCountableTopology M] in
private lemma s1_transverse_reparam_fst
    {f : Euc 2 → M} {g : Euc 2 → M} {Φ : Euc 2 ≃ₜ Euc 2} {s₀ u₀ : Euc 2}
    (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_inv : ContDiff ℝ ∞ Φ.symm)
    (hf_cd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f (Φ s₀))
    (hg_cd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g u₀)
    (hhit : f (Φ s₀) = g u₀)
    (htr : IsManifoldTransverseAt 4 f g (Φ s₀) u₀) :
    IsManifoldTransverseAt 4 (f ∘ Φ) g s₀ u₀ := by
  let e := chartAt Euc4 (f (Φ s₀))
  have htr_e := (isManifoldTransverseAt_iff_chart hf_cd hg_cd
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f (Φ s₀)))
    (mem_chart_source Euc4 _) (hhit ▸ mem_chart_source Euc4 _)).mp htr (by simp [hhit])
  rw [isManifoldTransverseAt_iff_chart (hf_cd.comp s₀ hΦ_cd.contMDiff.contMDiffAt) hg_cd
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f (Φ s₀)))
    (mem_chart_source Euc4 _) (hhit ▸ mem_chart_source Euc4 _)]
  intro _
  have hΦ_bij : Function.Bijective (fderiv ℝ Φ s₀) := by
    have hcomp : (fderiv ℝ Φ.symm (Φ s₀)).comp (fderiv ℝ Φ s₀) = ContinuousLinearMap.id ℝ (Euc 2) := by
      rw [← fderiv_comp s₀ (hΦ_inv.differentiable (by simp) _) (hΦ_cd.differentiable (by simp) _),
        show (⇑Φ.symm ∘ ⇑Φ) = id from funext Φ.symm_apply_apply, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ Φ s₀) := fun a b hab => by
      have ha := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L a) hcomp
      have hb := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L b) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, ← hb, hab]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hfe_diff : DifferentiableAt ℝ (e ∘ f) (Φ s₀) :=
    (contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
        (mem_chart_source Euc4 _)).comp _ hf_cd)).differentiableAt (by simp)
  have hfd : fderiv ℝ (e ∘ (f ∘ Φ)) s₀ = (fderiv ℝ (e ∘ f) (Φ s₀)).comp (fderiv ℝ Φ s₀) :=
    fderiv_comp s₀ hfe_diff (hΦ_cd.differentiable (by simp) s₀)
  have hrange : LinearMap.range (fderiv ℝ (e ∘ (f ∘ Φ)) s₀).toLinearMap =
      LinearMap.range (fderiv ℝ (e ∘ f) (Φ s₀)).toLinearMap := by
    rw [hfd]
    ext v; constructor
    · rintro ⟨w, rfl⟩; exact ⟨fderiv ℝ Φ s₀ w, rfl⟩
    · rintro ⟨w, rfl⟩; obtain ⟨u, rfl⟩ := hΦ_bij.2 w; exact ⟨u, rfl⟩
  rw [hrange]; exact htr_e

omit [SecondCountableTopology M] in
private lemma s1_transverse_shift_snd
    {f g : Euc 2 → M} {s₀ u₀ : Euc 2}
    (hf_cd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f s₀)
    (hg_cd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g u₀)
    (hhit : f s₀ = g u₀)
    (htr : IsManifoldTransverseAt 4 f g s₀ u₀) :
    IsManifoldTransverseAt 4 f (fun u => g (u₀ + u)) s₀ 0 := by
  let e := chartAt Euc4 (f s₀)
  have htr_e := (isManifoldTransverseAt_iff_chart hf_cd hg_cd
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f s₀))
    (mem_chart_source Euc4 _) (hhit ▸ mem_chart_source Euc4 _)).mp htr (by simp [hhit])
  have hg_sh : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun u => g (u₀ + u)) 0 :=
    (show ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g (u₀ + 0) by simpa using hg_cd).comp 0
      (contDiff_const.add contDiff_id).contMDiff.contMDiffAt
  rw [isManifoldTransverseAt_iff_chart hf_cd hg_sh
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f s₀))
    (mem_chart_source Euc4 _) (by simp [hhit])]
  intro _
  have hge_diff : DifferentiableAt ℝ (e ∘ g) u₀ :=
    (contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
        (hhit ▸ mem_chart_source Euc4 _)).comp _ hg_cd)).differentiableAt (by simp)
  have hadd : HasFDerivAt (fun u : Euc 2 => u₀ + u) (ContinuousLinearMap.id ℝ (Euc 2)) 0 :=
    (hasFDerivAt_id (0 : Euc 2)).const_add u₀
  have hfd : fderiv ℝ (e ∘ fun u => g (u₀ + u)) 0 = fderiv ℝ (e ∘ g) u₀ := by
    have hc := fderiv_comp (0 : Euc 2)
      (show DifferentiableAt ℝ (e ∘ g) (u₀ + 0) by rw [add_zero]; exact hge_diff)
      hadd.differentiableAt
    rw [hadd.fderiv, ContinuousLinearMap.comp_id, add_zero] at hc
    exact hc
  rw [hfd]; exact htr_e

private lemma s1_torus_chord_zero_eq_center :
    torusChordMap (euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2))) =
      torusThickMap torusBaseE0 torusBaseE0 0 := by
  unfold torusChordMap
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.zero_apply]
  have hc0 : chordS1 0 = torusBaseE0 := by
    ext i; fin_cases i <;> simp [chordS1, torusBaseE0]
  rw [hc0]

private lemma s1_exists_box_around_arc
    {U : Set Euc4} (hU : IsOpen U) {R_hi ε_hi : ℝ} (hR : 0 < R_hi) (hε : 0 < ε_hi)
    (hArc : ∀ t ∈ Set.Icc (0 : ℝ) 1, euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0]) ∈ U) :
    ∃ R_cap ε_cap : ℝ, 0 < R_cap ∧ R_cap < R_hi ∧ 0 < ε_cap ∧ ε_cap < ε_hi ∧
      close3GuideBox 1 R_cap ε_cap ⊆ U := by
  let f : ℝ → Euc4 := fun t => euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])
  have hf_cont : Continuous f := by
    have hpi : Continuous (fun t : ℝ => fun i : Fin 2 => ![t, (0 : ℝ)] i) :=
      continuous_pi fun i => by fin_cases i; exact continuous_id; exact continuous_const
    exact contDiff_euc2ProdToEuc4.continuous.comp
      (continuous_const.prodMk ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi))
  have hK_cpt : IsCompact (f '' Set.Icc (0 : ℝ) 1) := isCompact_Icc.image hf_cont
  have hK_sub : f '' Set.Icc (0 : ℝ) 1 ⊆ U := by rintro _ ⟨t, ht, rfl⟩; exact hArc t ht
  obtain ⟨r, hr0, hr_sub⟩ := hK_cpt.exists_thickening_subset_open hU hK_sub
  let R_cap : ℝ := min (R_hi / 2) (r / 4)
  let ε_cap : ℝ := min (ε_hi / 2) (r / 4)
  refine ⟨R_cap, ε_cap,
    lt_min (half_pos hR) (by linarith), (min_le_left _ _).trans_lt (by linarith),
    lt_min (half_pos hε) (by linarith), (min_le_left _ _).trans_lt (by linarith), fun p hp => ?_⟩
  apply hr_sub
  rw [Metric.mem_thickening_iff]
  set s := (euc4ToEuc2Prod p).2
  let t : ℝ := max 0 (min 1 (s 0))
  have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hst : |s 0 - t| ≤ ε_cap := by
    rcases le_total (s 0) 0 with h0 | h0
    · have : t = 0 := max_eq_left (min_le_of_right_le h0)
      rw [this, sub_zero, abs_of_nonpos h0]; linarith [hp.2.1.1]
    · rcases le_total (s 0) 1 with h1 | h1
      · have : t = s 0 := by dsimp only [t]; rw [min_eq_right h1, max_eq_right h0]
        rw [this, sub_self, abs_zero]; exact (lt_min (half_pos hε) (by linarith)).le
      · have : t = 1 := by dsimp only [t]; rw [min_eq_left h1, max_eq_right zero_le_one]
        rw [this, abs_of_nonneg (by linarith)]; linarith [hp.2.1.2]
  refine ⟨f t, ⟨t, ht, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have hd : p - f t = euc2ProdToEuc4 ((euc4ToEuc2Prod p).1, s - WithLp.toLp 2 ![t, 0]) := by
    dsimp only [f, s]
    ext i; fin_cases i <;> simp [euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc4]
  rw [hd]
  have hs_n : ‖s - WithLp.toLp 2 ![t, 0]‖ ≤ |s 0 - t| + |s 1| := by
    have := s1_euc2_norm_le_sum (s - WithLp.toLp 2 ![t, 0])
    simpa using this
  have h1 : ‖(euc4ToEuc2Prod p).1‖ ≤ r / 4 := hp.1.trans (min_le_right _ _)
  have h2 : ε_cap ≤ r / 4 := min_le_right _ _
  linarith [s1_euc2ProdToEuc4_norm_le (euc4ToEuc2Prod p).1 (s - WithLp.toLp 2 ![t, 0]),
    hs_n, hst, hp.2.2, h1, h2]

set_option maxHeartbeats 4000000 in
/-- **Master Unconditional Stage-1 Neck Insertion Theorem (`exists_close3_stage1_neckHandoff`)**:
Constructs `Close3Stage1Result Qv hLift a_cap Z_neck` (including literal
`S1 : SwarmTorusStage1NeckHandoff Qv hLift`) for ANY `Qv : P1APreparedStage3Output_v4 η P`,
ANY `hLift : SwarmCliffordModelLiftEq Qv`, ANY positive offset cap `a_cap : Qv.Q.S.κ → ℝ`, and
ANY closed obstacle `Z_neck : Set M` avoiding `Set.range (Qv.Q.S.whitney l).core \ {Qv.Q.q l}`. -/
theorem exists_close3_stage1_neckHandoff
    (Qv : P1APreparedStage3Output_v4 η P)
    (hLift : SwarmCliffordModelLiftEq Qv)
    (a_cap : Qv.Q.S.κ → ℝ) (ha_cap : ∀ l, 0 < a_cap l)
    (Z_neck : Set M) (hZ_cl : IsClosed Z_neck)
    (hZ_W : ∀ l : Qv.Q.S.κ, Disjoint Z_neck (Set.range (Qv.Q.S.whitney l).core \ {Qv.Q.q l}))
    (Z_base : Set M) (hZb_cl : IsClosed Z_base)
    (hZb_W : ∀ l : Qv.Q.S.κ, Disjoint Z_base (Set.range (Qv.Q.S.whitney l).core))
    (hZb_col : ∀ l : Qv.Q.S.κ, Disjoint Z_base (Set.range (Qv.Q.S.outerCollar l).collarMap)) :
    Nonempty (Close3Stage1Result Qv hLift a_cap Z_neck Z_base) := by
  classical
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := inferInstance
  let C (k : Qv.Q.S.κ) := Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k
  let Idx := Σ k : Qv.Q.S.κ, Fin (C k).g
  have hu_inj (k : Qv.Q.S.κ) : Function.Injective (C k).u := by
    intro i j hij; by_contra hne
    have hgap := (C k).gap hne
    have hpi := (C k).radiusMax_pos i; have hpj := (C k).radiusMax_pos j
    dsimp only at hgap
    rw [hij, sub_self, norm_zero] at hgap; linarith
  -- Step 1: Global puncture partition into `isKept` vs `isTubed` with finite target fiber per `l`:
  obtain ⟨plan⟩ := exists_swarmDirectV4PuncturePlan Qv
  let Fib (l : Qv.Q.S.κ) : Set Idx :=
    {a : Idx | ∃ ha : plan.isTubed a, (plan.partner a (plan.tubed_isBad a ha)).1 = l}
  have hFib_fin (l : Qv.Q.S.κ) : (Fib l).Finite := plan.tubed_fiber_finite l
  let n (l : Qv.Q.S.κ) : ℕ := (hFib_fin l).toFinset.card
  let eFib (l : Qv.Q.S.κ) : Fin (n l) ≃ Fib l :=
    ((hFib_fin l).toFinset.equivFin.symm).trans
      { toFun := fun x => ⟨x.1, (hFib_fin l).mem_toFinset.mp x.2⟩
        invFun := fun x => ⟨x.1, (hFib_fin l).mem_toFinset.mpr x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  let StripIdx := Σ l : Qv.Q.S.κ, Fin (n l)
  let src (q : StripIdx) : Idx := (eFib q.1 q.2).1
  have hsrc_tubed (q : StripIdx) : plan.isTubed (src q) := (eFib q.1 q.2).2.choose
  have hsrc_tgt (q : StripIdx) :
      (plan.partner (src q) (plan.tubed_isBad _ (hsrc_tubed q))).1 = q.1 :=
    (eFib q.1 q.2).2.choose_spec
  let dstJ (q : StripIdx) : Fin (C q.1).g :=
    hsrc_tgt q ▸ (plan.partner (src q) (plan.tubed_isBad _ (hsrc_tubed q))).2
  have hpartner_eq (q : StripIdx) :
      plan.partner (src q) (plan.tubed_isBad _ (hsrc_tubed q)) = ⟨q.1, dstJ q⟩ :=
    Sigma.ext (hsrc_tgt q) (s1_eqRec_heq (P := fun m => Fin (C m).g) (hsrc_tgt q) _).symm
  have hdst_kept (q : StripIdx) : plan.isKept ⟨q.1, dstJ q⟩ :=
    hpartner_eq q ▸ plan.tubed_partner_kept (src q) (hsrc_tubed q)
  have hsrc_hit (q : StripIdx) :
      (Qv.Q.S.whitney (src q).1).core (swarmDirectV4PuncPt Qv (src q)) =
        (Qv.Q.S.whitney q.1).core (swarmDirectV4PuncPt Qv ⟨q.1, dstJ q⟩) := by
    have h := plan.partner_hit (src q) (plan.tubed_isBad _ (hsrc_tubed q))
    rwa [hpartner_eq q] at h
  have hsrc_ne_dst (q : StripIdx) : src q ≠ ⟨q.1, dstJ q⟩ := fun h =>
    plan.partner_ne (src q) (plan.tubed_isBad _ (hsrc_tubed q)) ((hpartner_eq q).trans h.symm)
  have hsrc_inj : Function.Injective src := by
    rintro ⟨l₁, i₁⟩ ⟨l₂, i₂⟩ heq
    have hl : l₁ = l₂ := by
      have h1 : (plan.partner (src ⟨l₁, i₁⟩) (plan.tubed_isBad _ (hsrc_tubed ⟨l₁, i₁⟩))).1 = l₁ :=
        hsrc_tgt ⟨l₁, i₁⟩
      have h2 : (plan.partner (src ⟨l₂, i₂⟩) (plan.tubed_isBad _ (hsrc_tubed ⟨l₂, i₂⟩))).1 = l₂ :=
        hsrc_tgt ⟨l₂, i₂⟩
      rw [← h1, ← h2]
      have hsub : (⟨src ⟨l₁, i₁⟩, plan.tubed_isBad _ (hsrc_tubed ⟨l₁, i₁⟩)⟩ : {a // plan.isBad a}) =
          ⟨src ⟨l₂, i₂⟩, plan.tubed_isBad _ (hsrc_tubed ⟨l₂, i₂⟩)⟩ := Subtype.ext heq
      exact congrArg (fun p : {a // plan.isBad a} => (plan.partner p.1 p.2).1) hsub
    subst hl
    exact Sigma.ext rfl (heq_of_eq ((eFib l₁).injective (Subtype.ext heq)))
  have hdstJ_inj (l : Qv.Q.S.κ) :
      Function.Injective (β := Fin (C l).g) (fun i : Fin (n l) => dstJ (⟨l, i⟩ : StripIdx)) := by
    intro i₁ i₂ heq
    have hp : plan.partner (src ⟨l, i₁⟩) (plan.tubed_isBad _ (hsrc_tubed ⟨l, i₁⟩)) =
        plan.partner (src ⟨l, i₂⟩) (plan.tubed_isBad _ (hsrc_tubed ⟨l, i₂⟩)) := by
      dsimp only at heq
      rw [hpartner_eq, hpartner_eq]
      exact Sigma.ext rfl (heq_of_eq heq)
    have hinv1 := plan.partner_invol (src ⟨l, i₁⟩) (plan.tubed_isBad _ (hsrc_tubed ⟨l, i₁⟩))
    have hinv2 := plan.partner_invol (src ⟨l, i₂⟩) (plan.tubed_isBad _ (hsrc_tubed ⟨l, i₂⟩))
    have hseq : src ⟨l, i₁⟩ = src ⟨l, i₂⟩ := by
      rw [← hinv1, ← hinv2]
      have hpsub : (⟨plan.partner (src ⟨l, i₁⟩) (plan.tubed_isBad _ (hsrc_tubed ⟨l, i₁⟩)),
          plan.partner_isBad _ _⟩ : {a // plan.isBad a}) =
          ⟨plan.partner (src ⟨l, i₂⟩) (plan.tubed_isBad _ (hsrc_tubed ⟨l, i₂⟩)),
          plan.partner_isBad _ _⟩ := Subtype.ext hp
      exact congrArg (fun p : {a // plan.isBad a} => plan.partner p.1 p.2) hpsub
    exact eq_of_heq (Sigma.mk.inj (hsrc_inj hseq)).2
  have htubed_to_strip (a : Idx) (ha : plan.isTubed a) : ∃! q : StripIdx, src q = a := by
    let l := (plan.partner a (plan.tubed_isBad a ha)).1
    let q : StripIdx := ⟨l, (eFib l).symm ⟨a, ha, rfl⟩⟩
    refine ⟨q, ?_, fun q' hq' => hsrc_inj (hq'.trans ?_)⟩
    · dsimp only [src, q]; simp
    · dsimp only [src, q]; simp
  let stripOf (a : Idx) (ha : plan.isTubed a) : StripIdx := (htubed_to_strip a ha).choose
  have hsrc_stripOf (a : Idx) (ha : plan.isTubed a) : src (stripOf a ha) = a :=
    (htubed_to_strip a ha).choose_spec.1
  have hstripOf_uniq (q : StripIdx) (ha : plan.isTubed (src q)) : stripOf (src q) ha = q :=
    ((htubed_to_strip (src q) ha).choose_spec.2 q rfl).symm
  -- Step 2: Model-quarter hits & simultaneous disjoint parallel torus bands:
  have hHits (l : Qv.Q.S.κ) := swarm_directV4_whitney_hits_parTorus Qv hLift l
  choose x_l α_max z_of hxl_eq hxl_pos hxl_band hαmax_pos hαmax_le hz_of hz_inj using hHits
  have hxl_uniq (l m : Qv.Q.S.κ) (y : ClosedD2) (hy : (Qv.Q.S.whitney m).core y = Qv.Q.q l) :
      (m, y) = (l, x_l l) := by
    obtain ⟨x', hx', _, _, huniq⟩ := Qv.Q.private_hit_room l
    have h1 := huniq m y hy
    have h2 := huniq l (x_l l) (hxl_eq l)
    exact h1.trans h2.symm
  let a_lim (l : Qv.Q.S.κ) : ℝ := min (a_cap l) (α_max l)
  have halim_pos (l : Qv.Q.S.κ) : 0 < a_lim l := lt_min (ha_cap l) (hαmax_pos l)
  obtain ⟨α, w, hw_pos, hα_bd, hTori⟩ :=
    swarm_exists_simultaneous_parallel_tori Qv hLift n a_lim halim_pos
  have hα_pos (l : Qv.Q.S.κ) (i : Fin (n l)) : 0 < α l i := (hα_bd l i).1
  have hα_cap_le (l : Qv.Q.S.κ) (i : Fin (n l)) : α l i ≤ a_cap l :=
    (hα_bd l i).2.1.trans (min_le_left _ _)
  have hα_max_le (l : Qv.Q.S.κ) (i : Fin (n l)) : α l i ≤ α_max l :=
    (hα_bd l i).2.1.trans (min_le_right _ _)
  have hα_200 (l : Qv.Q.S.κ) (i : Fin (n l)) : α l i ≤ 1 / 200 := (hα_bd l i).2.2.1
  have hw_div8 (l : Qv.Q.S.κ) (i : Fin (n l)) : w l ≤ α l i / 8 := (hα_bd l i).2.2.2
  have hα16 (l : Qv.Q.S.κ) (i : Fin (n l)) : |α l i| ≤ 1 / 16 := by
    rw [abs_of_pos (hα_pos l i)]; linarith [hα_200 l i]
  have hw32 (l : Qv.Q.S.κ) (i : Fin (n l)) : w l ≤ 1 / 32 := by
    linarith [hw_div8 l i, hα_200 l i]
  obtain ⟨_, _, t0_all, ht0_pw⟩ :=
    hTori (fun _ _ => false) (fun l _ => w l) (fun l _ => hw_pos l) (fun _ _ => le_rfl)
  let T0 (q : StripIdx) := swarmLiftParTorus Qv hLift q.1 false (hα16 q.1 q.2) (hw_pos q.1) (hw32 q.1 q.2)
  have hT0_pw : Pairwise fun q₁ q₂ : StripIdx =>
      Disjoint ((T0 q₁).torusMap '' swarmFullThickTorus4D) ((T0 q₂).torusMap '' swarmFullThickTorus4D) := by
    intro q₁ q₂ hne
    have h := ht0_pw hne
    have heq1 : (t0_all q₁.1 q₁.2).torusMap = (T0 q₁).torusMap := funext (t0_all q₁.1 q₁.2).torusMap_eq
    have heq2 : (t0_all q₂.1 q₂.2).torusMap = (T0 q₂).torusMap := funext (t0_all q₂.1 q₂.2).torusMap_eq
    rwa [← heq1, ← heq2]
  have hα_inj (l : Qv.Q.S.κ) : Function.Injective (α l) := by
    intro i j hij; by_contra hne
    have hdisj := hT0_pw (show (⟨l, i⟩ : StripIdx) ≠ ⟨l, j⟩ from fun h => hne (eq_of_heq (Sigma.mk.inj h).2))
    have hmem : torusThickMap torusBaseE0 torusBaseE0 0 ∈ swarmFullThickTorus4D :=
      ⟨torusBaseE0, torusBaseE0, 0, norm_torusBaseE0, norm_torusBaseE0, by simp, rfl⟩
    exact Set.disjoint_left.mp hdisj ⟨_, hmem, rfl⟩ ⟨_, hmem, by
      rw [(T0 ⟨l, i⟩).puncture_center_eq, (T0 ⟨l, j⟩).puncture_center_eq, hij]⟩
  have hz_mem (q : StripIdx) := hz_of q.1 (α q.1 q.2) ⟨hα_pos q.1 q.2, hα_max_le q.1 q.2⟩
  -- Step 3: Route pairwise disjoint smooth 2D guide strips `K_strip l i ⊆ ball 0 (1/2)`:
  let aPt (l : Qv.Q.S.κ) (i : Fin (n l)) : Euc 2 := (C l).u (dstJ ⟨l, i⟩)
  let bPt (l : Qv.Q.S.κ) (i : Fin (n l)) : Euc 2 := (z_of l (α l i)).1
  let Z2d (l : Qv.Q.S.κ) : Set (Euc 2) :=
    {(x_l l).1} ∪ (C l).u '' {j : Fin (C l).g | ∀ i : Fin (n l), dstJ ⟨l, i⟩ ≠ j}
  have hRoute (l : Qv.Q.S.κ) := exists_disjoint_2d_strips_in_ball (R := 1 / 2) (by norm_num)
    (n l) (aPt l) (bPt l) (Z := Z2d l)
    ((Set.finite_singleton _).union ((Set.toFinite _).image _))
    (fun i => ⟨mem_ball_zero_iff.mpr (by linarith [(C l).half (dstJ ⟨l, i⟩), (C l).radiusMax_pos (dstJ ⟨l, i⟩)]),
               mem_ball_zero_iff.mpr ((hz_mem ⟨l, i⟩).1.trans (Qv.Q.bandStart_lt_half l))⟩)
    (fun i => ⟨by
        rintro (hx | ⟨j, hj, hju⟩)
        · have hpc := (C l).private_hit_clear (x_l l) (hxl_eq l) (dstJ ⟨l, i⟩)
          have hrp := (C l).radiusMax_pos (dstJ ⟨l, i⟩)
          dsimp only [aPt] at hx; rw [← hx, sub_self, norm_zero] at hpc; linarith
        · exact hj i (hu_inj l hju).symm,
      by
        rintro (hx | ⟨j, _, hju⟩)
        · exact (hz_mem ⟨l, i⟩).2.1 (Subtype.ext hx)
        · have hg := (hz_mem ⟨l, i⟩).2.2.1 j
          dsimp only [bPt] at hju; rw [← hju, sub_self, norm_zero] at hg
          linarith [(C l).radiusMax_pos j]⟩)
    (fun i j heq => by
      have hg := (hz_mem ⟨l, j⟩).2.2.1 (dstJ ⟨l, i⟩)
      dsimp only [aPt, bPt] at heq; rw [← heq, sub_self, norm_zero] at hg
      linarith [(C l).radiusMax_pos (dstJ ⟨l, i⟩)])
    (fun i j hij => ⟨fun h => hij (hdstJ_inj l (hu_inj l h)),
      fun h => hij (hα_inj l (hz_inj l ⟨hα_pos l i, hα_max_le l i⟩
        ⟨hα_pos l j, hα_max_le l j⟩ (Subtype.ext h)))⟩)
  choose Φ_s ε_s K_s hεs_pos hεs_le hΦs_cd hΦs_inv hΦs_a hΦs_b hKs_cpt hKs_sub hKs_Z hKs_pw hKs_strip
    using hRoute
  have hKs_bad_only (q : StripIdx) {x : ClosedD2} (hxK : x.1 ∈ K_s q.1 q.2)
      (hbad : x ∈ Qv.Q.whitneyBad q.1) : x = swarmDirectV4PuncPt Qv ⟨q.1, dstJ q⟩ := by
    obtain ⟨j, hj⟩ := (C q.1).hits x hbad
    apply Subtype.ext; change x.1 = (C q.1).u (dstJ q)
    by_cases hje : j = dstJ q
    · rw [← hj, hje]
    · by_cases hex : ∃ i' : Fin (n q.1), dstJ ⟨q.1, i'⟩ = j
      · obtain ⟨i', hi'⟩ := hex
        have hne : i' ≠ q.2 := fun h => hje (by rw [← hi', h])
        have hmem_i' : x.1 ∈ K_s q.1 i' := by
          rw [← hj, ← hi']
          have := hKs_strip q.1 i' (WithLp.toLp 2 ![0, 0])
            ⟨by simp [hεs_pos q.1 |>.le], by simp; linarith [hεs_pos q.1]⟩
            (by simp [(hεs_pos q.1).le])
          rwa [hΦs_a q.1 i'] at this
        exact (Set.disjoint_left.mp (hKs_pw q.1 hne) hmem_i' hxK).elim
      · push Not at hex
        exact (Set.disjoint_left.mp (hKs_Z q.1 q.2) hxK (Or.inr ⟨j, hex, hj⟩)).elim
  have hKs_no_xl (q : StripIdx) {x : ClosedD2} (hxK : x.1 ∈ K_s q.1 q.2) (m : Qv.Q.S.κ) :
      (Qv.Q.S.whitney q.1).core x ≠ Qv.Q.q m := fun heq => by
    have hpair := hxl_uniq m q.1 x heq
    have hqm : q.1 = m := congrArg Prod.fst hpair
    subst hqm
    have hxe : x = x_l q.1 := congrArg Prod.snd hpair
    exact Set.disjoint_left.mp (hKs_Z q.1 q.2) (hxe ▸ hxK) (Or.inl rfl)
  have hKs_hit_only (q : StripIdx) {x : ClosedD2} (hxK : x.1 ∈ K_s q.1 q.2)
      {m : Qv.Q.S.κ} {y : ClosedD2} (hne : (q.1, x) ≠ (m, y))
      (heq : (Qv.Q.S.whitney q.1).core x = (Qv.Q.S.whitney m).core y) :
      x = swarmDirectV4PuncPt Qv ⟨q.1, dstJ q⟩ ∧
      (m, y) = ((src q).1, swarmDirectV4PuncPt Qv (src q)) := by
    have hbad : x ∈ Qv.Q.whitneyBad q.1 := ⟨m, y, hne, heq⟩
    have hx_eq := hKs_bad_only q hxK hbad
    refine ⟨hx_eq, ?_⟩
    have hdst_bad : plan.isBad ⟨q.1, dstJ q⟩ :=
      hpartner_eq q ▸ plan.partner_isBad (src q) (plan.tubed_isBad _ (hsrc_tubed q))
    have hpu := plan.partner_unique ⟨q.1, dstJ q⟩ hdst_bad m y (hx_eq ▸ hne) (hx_eq ▸ heq)
    have hpinv : plan.partner ⟨q.1, dstJ q⟩ hdst_bad = src q := by
      have h1 := plan.partner_invol (src q) (plan.tubed_isBad _ (hsrc_tubed q))
      have hsub : (⟨⟨q.1, dstJ q⟩, hdst_bad⟩ : {a // plan.isBad a}) =
          ⟨plan.partner (src q) (plan.tubed_isBad _ (hsrc_tubed q)),
           plan.partner_isBad (src q) (plan.tubed_isBad _ (hsrc_tubed q))⟩ :=
        Subtype.ext (hpartner_eq q).symm
      exact (congrArg (fun p : {a // plan.isBad a} => plan.partner p.1 p.2) hsub).trans h1
    simpa [hpinv] using hpu
  -- Step 4: Pairwise-disjoint compact neighborhoods `N_strip q` of `StripCore q`:
  let StripCore (q : StripIdx) : Set M :=
    (Qv.Q.S.whitney q.1).core '' {x : ClosedD2 | x.1 ∈ K_s q.1 q.2}
  have hSC_cpt (q : StripIdx) : IsCompact (StripCore q) :=
    ((hKs_cpt q.1 q.2).isClosed.preimage continuous_subtype_val).isCompact.image
      (Qv.Q.S.whitney q.1).core.continuous
  have hSC_sub_fr (q : StripIdx) : StripCore q ⊆ Set.range (Qv.Q.S.whitney q.1).framing :=
    (Set.image_subset_range _ _).trans (Qv.Q.S.whitney q.1).range_core_subset
  have hSC_pw : Pairwise (Disjoint on StripCore) := by
    intro q₁ q₂ hne
    change Disjoint (StripCore q₁) (StripCore q₂)
    rw [Set.disjoint_left]
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
    have hp_ne : (q₁.1, x₁) ≠ (q₂.1, x₂) := fun h => by
      have hl : q₁.1 = q₂.1 := congrArg Prod.fst h
      cases q₁ with | mk l₁ i₁ =>
      cases q₂ with | mk l₂ i₂ =>
      dsimp only at hl; subst hl
      have hx : x₁ = x₂ := congrArg Prod.snd h
      subst hx
      have hi : i₁ ≠ i₂ := fun hi => hne (by subst hi; rfl)
      exact Set.disjoint_left.mp (hKs_pw l₁ hi) hx₁ hx₂
    obtain ⟨_, hmy⟩ := hKs_hit_only q₁ hx₁ hp_ne heq.symm
    obtain ⟨hx₂_eq, _⟩ := hKs_hit_only q₂ hx₂ hp_ne.symm heq
    rw [hx₂_eq] at hmy
    have hs_eq : (⟨q₂.1, dstJ q₂⟩ : Idx) = src q₁ := by
      have hl : q₂.1 = (src q₁).1 := congrArg Prod.fst hmy
      refine Sigma.ext hl ?_
      have hsub := congrArg (fun p : Qv.Q.S.κ × ClosedD2 => (p.2 : Euc 2)) hmy
      dsimp only [swarmDirectV4PuncPt] at hsub
      cases hq : src q₁ with | mk ks js =>
      rw [hq] at hl hsub; dsimp only at hl hsub; subst hl
      exact heq_of_eq (hu_inj q₂.1 hsub)
    exact (plan.partition (src q₁)).2 ⟨hs_eq ▸ hdst_kept q₂, hsrc_tubed q₁⟩
  obtain ⟨N_strip, hNs_cpt, hSC_int, _, hNs_pw, hNs_lf, _⟩ :=
    exists_disjoint_controlled_compact_nbhds P.continuous_r P.proper_r Qv.Q.S.isClosed_obstacleW
      hSC_cpt (fun q => (Qv.Q.S.whitney q.1).disjoint_K.mono_left (hSC_sub_fr q))
      hSC_pw (s1_locallyFinite_sigma_fin Qv.Q.S.whitney_lf hSC_sub_fr)
      (fun q => (hasControlDiameter_mono_radius (s1_piece_le_chain3_loopFill η)
        (Qv.Q.S.whitney_small q.1)).mono (hSC_sub_fr q))
  -- Open neighborhood `O_sm q ⊇ StripCore q` with `O_sm q ∪ T0 q '' full` of diameter `loopFill`:
  have hOsm_ex (q : StripIdx) : ∃ O : Set M, IsOpen O ∧ StripCore q ⊆ O ∧
      HasControlDiameter r (stage4LoopFillRadius_A3 η)
        (O ∪ (T0 q).torusMap '' swarmFullThickTorus4D) := by
    refine s1_exists_open_union_loopFill_small P.continuous_r (hSC_cpt q)
      ((Qv.Q.S.whitney_small q.1).mono (hSC_sub_fr q)) (T0 q).small ?_
    refine ⟨(Qv.Q.S.whitney q.1).core (z_of q.1 (α q.1 q.2)), ?_, ?_⟩
    · refine ⟨z_of q.1 (α q.1 q.2), ?_, rfl⟩
      have h1 := hKs_strip q.1 q.2 (WithLp.toLp 2 ![1, 0])
        ⟨by simp; linarith [hεs_pos q.1], by simp [(hεs_pos q.1).le]⟩
        (by simp [(hεs_pos q.1).le])
      rwa [hΦs_b q.1 q.2] at h1
    · refine ⟨torusThickMap torusBaseE0 torusBaseE0 0,
        ⟨torusBaseE0, torusBaseE0, 0, norm_torusBaseE0, norm_torusBaseE0, by simp, rfl⟩, ?_⟩
      rw [(T0 q).puncture_center_eq, (hz_mem q).2.2.2]
  choose O_sm hOsm_open hSC_Osm hOsm_small using hOsm_ex
  -- Step 5: Fixed near-puncture chord radius `r_sm q` sending `{‖q‖ < r_sm, ‖v‖ ≤ r_sm}` into `interior (N_strip q)`:
  have hrsm_ex (q : StripIdx) : ∃ r_sm : ℝ, 0 < r_sm ∧ r_sm < 7 / 16 - 1 / 512 ∧
      ∀ (sgn : Bool) (w : Euc4), w ∈ close3ChordBall r_sm → ‖torusThickInvV w‖ ≤ r_sm →
        (swarmLiftParTorus Qv hLift q.1 sgn (hα16 q.1 q.2) (hw_pos q.1) (hw32 q.1 q.2)).torusMap w ∈
          interior (N_strip q) := by
    have h0_mem : (T0 q).torusMap (torusChordMap 0) ∈ interior (N_strip q) := by
      apply hSC_int q
      refine ⟨z_of q.1 (α q.1 q.2), ?_, ?_⟩
      · have h1 := hKs_strip q.1 q.2 (WithLp.toLp 2 ![1, 0])
          ⟨by simp; linarith [hεs_pos q.1], by simp [(hεs_pos q.1).le]⟩
          (by simp [(hεs_pos q.1).le])
        rwa [hΦs_b q.1 q.2] at h1
      · change _ = (T0 q).torusMap (torusChordMap (euc2ProdToEuc4 (0, 0)))
        rw [s1_torus_chord_zero_eq_center, (T0 q).puncture_center_eq, (hz_mem q).2.2.2]
    have hcont : ContinuousAt (fun z => (T0 q).torusMap (torusChordMap z)) 0 := by
      have h1 : ContinuousAt torusChordMap 0 :=
        (contDiffOn_torusChordMap_ball.continuousOn.continuousAt
          ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds (by simp)))
      have h2 : ContinuousAt (T0 q).torusMap (torusChordMap 0) :=
        (T0 q).htor_cd.continuousOn.continuousAt ((T0 q).htor_open.mem_nhds
          ((T0 q).htor_dom_full (by
            change torusChordMap (euc2ProdToEuc4 (0, 0)) ∈ swarmFullThickTorus4D
            rw [s1_torus_chord_zero_eq_center]
            exact ⟨torusBaseE0, torusBaseE0, 0, norm_torusBaseE0, norm_torusBaseE0, by simp, rfl⟩)))
      exact h2.comp h1
    obtain ⟨δ0, hδ0, hδ_sub⟩ := Metric.mem_nhds_iff.mp
      (hcont.preimage_mem_nhds (isOpen_interior.mem_nhds h0_mem))
    let r_sm := min (δ0 / 4) (1 / 8)
    refine ⟨r_sm, lt_min (by linarith) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), fun sgn wt hwb hvw => ?_⟩
    set qw := close3Q wt
    set vw := torusThickInvV wt
    have hqw_lt : ‖qw‖ < r_sm := hwb.2
    have hqw_le1 : ‖qw‖ ≤ 1 := hqw_lt.le.trans ((min_le_right _ _).trans (by norm_num))
    have hvw_le1 : ‖vw‖ ≤ 1 := hvw.trans ((min_le_right _ _).trans (by norm_num))
    let vf := tgReflY2D (!sgn) vw
    have hvf_n : ‖vf‖ ≤ r_sm := by rw [tgReflY2D_norm]; exact hvw
    have hball : euc2ProdToEuc4 (qw, vf) ∈ Metric.ball (0 : Euc4) δ0 := by
      rw [mem_ball_zero_iff]
      have := s1_euc2ProdToEuc4_norm_le qw vf
      have hrle : r_sm ≤ δ0 / 4 := min_le_left _ _
      linarith
    have hmem0 : (T0 q).torusMap (torusChordMap (euc2ProdToEuc4 (qw, vf))) ∈ interior (N_strip q) :=
      hδ_sub hball
    have hweq : torusChordMap (euc2ProdToEuc4 (qw, vw)) = wt := by
      have hci : euc2ProdToEuc4 (qw, vw) = close3ChordInv wt := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod (close3ChordInv wt)]
        exact congrArg euc2ProdToEuc4 (Prod.ext (close3ChordInv_fst wt).symm (close3ChordInv_snd wt).symm)
      rw [hci, torusChordMap_close3ChordInv hwb.1]
    have hfeq : (swarmLiftParTorus Qv hLift q.1 sgn (hα16 q.1 q.2) (hw_pos q.1) (hw32 q.1 q.2)).torusMap wt =
        (T0 q).torusMap (torusChordMap (euc2ProdToEuc4 (qw, vf))) := by
      rw [← hweq, (swarmLiftParTorus Qv hLift q.1 sgn _ _ _).torusMap_eq, (T0 q).torusMap_eq]
      dsimp only [Function.comp_apply, torusChordMap]
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hfl := swarmParTorusMap_flip_v (!sgn) (α q.1 q.2) (w q.1)
        (norm_chordS1 ((s1_euc2_fst_le qw).trans (hqw_le1.trans (by norm_num))))
        (norm_chordS1 ((s1_euc2_snd_le qw).trans (hqw_le1.trans (by norm_num))))
        ((s1_euc2_fst_le vw).trans_lt (by linarith))
        ((s1_euc2_snd_le vw).trans_lt (by linarith))
      rw [Bool.not_not] at hfl
      exact congrArg (Qv.Q.cornerChart q.1).chart.scaledEmbed hfl.symm
    rwa [hfeq]
  choose r_sm hrsm_pos hrsm_lt hrsm_in using hrsm_ex
  let T_far (q : StripIdx) : Set M :=
    (T0 q).torusMap '' (swarmFullThickTorus4D \ close3ChordBall (r_sm q))
  have hTfar_cpt (q : StripIdx) : IsCompact (T_far q) :=
    (s1_isCompact_swarmFullThickTorus4D.diff (isOpen_close3ChordBall (r_sm q))).image_of_continuousOn
      ((T0 q).htor_cd.continuousOn.mono (Set.sdiff_subset.trans (T0 q).htor_dom_full))
  have hTfar_sub_img (q : StripIdx) : T_far q ⊆ (Qv.Q.cornerChart q.1).chart.imgBall := by
    rintro _ ⟨z, ⟨hz, _⟩, rfl⟩
    rw [(T0 q).torusMap_eq]
    exact (Qv.Q.cornerChart q.1).chart.scaledEmbed_subset_imgBall
      (Qv.Q.cornerChart q.1).scale_four.le
      ⟨_, ball_subset_closedBall (swarmParTorusMap_mem_ball4 false (hα16 q.1 q.2) (hw_pos q.1) (hw32 q.1 q.2) hz), rfl⟩
  let Z_far_all : Set M := ⋃ q : StripIdx, T_far q
  have hZfar_cl : IsClosed Z_far_all :=
    (s1_locallyFinite_sigma_fin Qv.swarm_corner_balls_lf hTfar_sub_img).isClosed_iUnion
      fun q => (hTfar_cpt q).isClosed
  have hZfar_disj_W (m : Qv.Q.S.κ) : Disjoint Z_far_all (Set.range (Qv.Q.S.whitney m).core) :=
    disjoint_iUnion_left.mpr fun q =>
      close3_parTorus_far_disjoint_whitney Qv hLift q.1 m false
        (hα16 q.1 q.2) (hw_pos q.1) (hw32 q.1 q.2) (hrsm_pos q)
  have hZfar_disj_col (m : Qv.Q.S.κ) :
      Disjoint Z_far_all (Set.range (Qv.Q.S.outerCollar m).collarMap) :=
    disjoint_iUnion_left.mpr fun q =>
      ((T0 q).disjoint_collars m).mono_left (Set.image_mono Set.sdiff_subset)
  -- Step 6: Regular injective 4D strip charts `Ψ q` & local transitions `H_start q, H_end q` & glued necks!
  have hGlue_ex (q : StripIdx) :
      let l := q.1; let i := q.2; let k := (src q).1; let ja := (src q).2
      let Ψ : Euc4 → M := fun z =>
        (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (Φ_s l i (euc4SndCLM z), euc4FstCLM z))
      ∃ (R_Ψ r_H R_cap ε_cap : ℝ) (sgn : Bool) (r_punc ρ_neck_max y_min : ℝ),
        0 < R_Ψ ∧ R_Ψ ≤ 1 ∧
        let U_Ψ : Set Euc4 :=
          {z | ‖euc4FstCLM z‖ < R_Ψ ∧ (euc4SndCLM z) 0 ∈ Set.Ioo (-(ε_s l)) (1 + ε_s l) ∧
            |(euc4SndCLM z) 1| < ε_s l}
        Set.InjOn Ψ U_Ψ ∧
        0 < r_H ∧ r_H < 1 / 4 ∧ ‖(C k).u ja‖ + r_H / 2 < 1 / 2 ∧
        0 < R_cap ∧ R_cap < R_Ψ ∧ 0 < ε_cap ∧ ε_cap < ε_s l ∧
        Ψ '' close3GuideBox 1 R_cap ε_cap ⊆ interior (N_strip q) ∧
        Ψ '' close3GuideBox 1 R_cap ε_cap ⊆ O_sm q ∧
        Disjoint (Ψ '' close3GuideBox 1 R_cap ε_cap) (stage3WhitneyObstacle P Qv.Q.S.F') ∧
        Disjoint (Ψ '' close3GuideBox 1 R_cap ε_cap) (⋃ m, Set.range (Qv.Q.S.outerCollar m).collarMap) ∧
        Disjoint (Ψ '' close3GuideBox 1 R_cap ε_cap) Z_neck ∧
        Disjoint (Ψ '' close3GuideBox 1 R_cap ε_cap) Z_far_all ∧
        (∀ m, m ≠ l → m ≠ k → Disjoint (Ψ '' close3GuideBox 1 R_cap ε_cap) (Set.range (Qv.Q.S.whitney m).core)) ∧
        (k ≠ l → Disjoint (Ψ '' close3GuideBox 1 R_cap ε_cap)
          ((Qv.Q.S.whitney k).core '' {x : ClosedD2 | r_H / 2 ≤ ‖(x : Euc 2) - (C k).u ja‖})) ∧
        Disjoint (Ψ '' close3GuideBox 1 R_cap ε_cap)
          ((Qv.Q.S.whitney l).core '' {x : ClosedD2 |
            x.1 ∉ Φ_s l i '' {s : Euc 2 | s 0 ∈ Set.Ioo (-(ε_s l)) (1 + ε_s l) ∧ |s 1| < ε_s l} ∧
            (k = l → r_H / 2 ≤ ‖(x : Euc 2) - (C k).u ja‖)}) ∧
        0 < r_punc ∧ r_punc ≤ (C k).radiusMax ja ∧ r_punc < r_H / 4 ∧
        0 < ρ_neck_max ∧ ρ_neck_max ≤ r_sm q ∧ ρ_neck_max ≤ 1 ∧ 0 < y_min ∧ y_min ≤ R_Ψ ∧
        (∀ ρ' : ℝ, 0 < ρ' → ρ' ≤ ρ_neck_max →
          Nonempty (Close3GluedNeckTorus Qv hLift l sgn (α l i) (w l)
            (hα16 l i) (hw_pos l) (hw32 l i) Ψ 1 R_cap ε_cap y_min
            (Qv.Q.S.whitney k).extMap ((C k).u ja) r_punc r_H ρ')) := by
    intro l i k ja Ψ
    have hK_inj : ∀ x y : ClosedD2, x.1 ∈ K_s l i → y.1 ∈ K_s l i →
        (Qv.Q.S.whitney l).core x = (Qv.Q.S.whitney l).core y → x = y := fun x y hx hy heq => by
      by_contra hne
      obtain ⟨hx_eq, _⟩ := hKs_hit_only q hx (fun h => hne (congrArg Prod.snd h)) heq
      obtain ⟨hy_eq, _⟩ := hKs_hit_only q hy (fun h => hne (congrArg Prod.snd h).symm) heq.symm
      exact hne (hx_eq.trans hy_eq.symm)
    obtain ⟨R_Ψ, hRΨ0, hRΨ1, hUΨ_open, hΨ_cd, hΨ_bij, hΨ_inj⟩ :=
      exists_regular_injective_strip_chart Qv l (Φ_s l i) (hΦs_cd l i) (hΦs_inv l i)
        (hεs_pos l) (hKs_cpt l i) ((hKs_sub l i).trans (Metric.ball_subset_ball (by norm_num)))
        (hKs_strip l i) hK_inj
    let U_Ψ : Set Euc4 :=
      {z | ‖euc4FstCLM z‖ < R_Ψ ∧ (euc4SndCLM z) 0 ∈ Set.Ioo (-(ε_s l)) (1 + ε_s l) ∧
        |(euc4SndCLM z) 1| < ε_s l}
    have h0_UΨ : euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, 0]) ∈ U_Ψ := by
      refine ⟨by simpa [euc4FstCLM] using hRΨ0, ?_, ?_⟩
      · simp [euc4SndCLM, hεs_pos l]; linarith [hεs_pos l]
      · simp [euc4SndCLM, hεs_pos l]
    have h1_UΨ : euc2ProdToEuc4 (0, WithLp.toLp 2 ![1, 0]) ∈ U_Ψ := by
      refine ⟨by simpa [euc4FstCLM] using hRΨ0, ?_, ?_⟩
      · simp [euc4SndCLM, hεs_pos l]; linarith [hεs_pos l]
      · simp [euc4SndCLM, hεs_pos l]
    -- Start transition map `H_s` at `s₀ = (0, 0)` matching `G_s w = W_k.extMap ((u_ja, 0) + w)`:
    let G_s : Euc4 → M := fun w =>
      (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 ((C k).u ja + (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2))
    have hGs_eq_shift : G_s = fun w => (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 ((C k).u ja, 0) + w) := by
      funext w; apply congrArg (Qv.Q.S.whitney k).extMap
      ext m; fin_cases m <;> simp [euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc4]
    have hGs_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_s := by
      rw [hGs_eq_shift]; exact (Qv.Q.S.whitney k).contMDiff_extMap.comp
        (contDiff_const.add contDiff_id).contMDiff
    have hGs_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (G_s 0) ∘ G_s) 0) := by
      let p_s : StandardHandle := (swarmDirectV4PuncPt Qv (src q), ⟨0, mem_closedBall_self zero_le_one⟩)
      have h0e : G_s 0 = (Qv.Q.S.whitney k).extMap (handleToEuc4 p_s) := by
        rw [hGs_eq_shift]; dsimp only; rw [add_zero]; rfl
      have hwb := Qv.Q.S.whitney_bij_fderiv k p_s
      have hadd : HasFDerivAt (fun w : Euc4 => handleToEuc4 p_s + w) (ContinuousLinearMap.id ℝ Euc4) 0 :=
        (hasFDerivAt_id (0 : Euc4)).const_add (handleToEuc4 p_s)
      have hcd_w : DifferentiableAt ℝ (chartAt Euc4 ((Qv.Q.S.whitney k).extMap (handleToEuc4 p_s)) ∘
          (Qv.Q.S.whitney k).extMap) (handleToEuc4 p_s) :=
        (contMDiffAt_iff_contDiffAt.mp
          ((contMDiffAt_of_mem_maximalAtlas
            (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
            (mem_chart_source Euc4 _)).comp _ (Qv.Q.S.whitney k).contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
      have hc := fderiv_comp (0 : Euc4)
        (show DifferentiableAt ℝ _ (handleToEuc4 p_s + 0) by rw [add_zero]; exact hcd_w)
        hadd.differentiableAt
      have heq_fn : chartAt Euc4 (G_s 0) ∘ G_s =
          (chartAt Euc4 ((Qv.Q.S.whitney k).extMap (handleToEuc4 p_s)) ∘ (Qv.Q.S.whitney k).extMap) ∘
            (fun w => handleToEuc4 p_s + w) := by
        rw [h0e, hGs_eq_shift]; rfl
      rw [heq_fn, hc, hadd.fderiv, ContinuousLinearMap.comp_id, add_zero]; exact hwb
    have hhit_s : Ψ (euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, 0])) = G_s 0 := by
      dsimp only [Ψ, G_s]
      simp only [euc4SndCLM, euc4FstCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        euc4ToEuc2Prod_euc2ProdToEuc4, hΦs_a l i, aPt]
      have h1 := (Qv.Q.S.whitney l).extMap_eq (swarmDirectV4PuncPt Qv ⟨l, dstJ q⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      have h2 := (Qv.Q.S.whitney k).extMap_eq (swarmDirectV4PuncPt Qv (src q), ⟨0, mem_closedBall_self zero_le_one⟩)
      have hl_arg : euc2ProdToEuc4 ((C l).u (dstJ q), (0 : Euc 2)) =
          handleToEuc4 (swarmDirectV4PuncPt Qv ⟨l, dstJ q⟩, ⟨0, mem_closedBall_self zero_le_one⟩) := rfl
      have hr_arg : euc2ProdToEuc4 ((C k).u ja + (euc4ToEuc2Prod (0 : Euc4)).1, (euc4ToEuc2Prod (0 : Euc4)).2) =
          handleToEuc4 (swarmDirectV4PuncPt Qv (src q), ⟨0, mem_closedBall_self zero_le_one⟩) := by
        rw [← s1_euc2ProdToEuc4_zero, euc4ToEuc2Prod_euc2ProdToEuc4, add_zero]; rfl
      rw [hl_arg, hr_arg, h1, h2]; exact (hsrc_hit q).symm
    have htr_s : IsManifoldTransverseAt 4
        (fun s : Euc 2 => Ψ (euc2ProdToEuc4 (0, s)))
        (fun u : Euc 2 => G_s (euc2ProdToEuc4 (u, 0))) (WithLp.toLp 2 ![0, 0]) 0 := by
      have hf_eq : (fun s : Euc 2 => Ψ (euc2ProdToEuc4 (0, s))) =
          discCoreMap4D (Qv.Q.S.whitney l) ∘ (Φ_s l i) := by
        funext s; simp [Ψ, discCoreMap4D, euc4SndCLM, euc4FstCLM]
      have hg_eq : (fun u : Euc 2 => G_s (euc2ProdToEuc4 (u, 0))) =
          fun u => discCoreMap4D (Qv.Q.S.whitney k) ((C k).u ja + u) := by
        funext u; simp [G_s, discCoreMap4D]
      rw [hf_eq, hg_eq]
      have hne_pair : (l, swarmDirectV4PuncPt Qv ⟨l, dstJ q⟩) ≠ (k, swarmDirectV4PuncPt Qv (src q)) := fun h => by
        have hlk : l = k := congrArg Prod.fst h
        apply hsrc_ne_dst q
        refine Sigma.ext hlk.symm ?_
        have hu := congrArg (fun p : Qv.Q.S.κ × ClosedD2 => (p.2 : Euc 2)) h
        dsimp only [swarmDirectV4PuncPt] at hu
        cases hs : src q with | mk ks js =>
        have hlk' : l = ks := by dsimp only [k] at hlk; rwa [hs] at hlk
        rw [hs] at hu; dsimp only at hu; subst hlk'
        exact heq_of_eq (hu_inj l hu.symm)
      have htr0 := Qv.crossGeneric_v4.1 l k (swarmDirectV4PuncPt Qv ⟨l, dstJ q⟩)
        (swarmDirectV4PuncPt Qv (src q)) hne_pair
      have hfcd : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (Qv.Q.S.whitney l)) :=
        (Qv.Q.S.whitney l).contMDiff_extMap.comp
          (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
      have hgcd : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (Qv.Q.S.whitney k)) :=
        (Qv.Q.S.whitney k).contMDiff_extMap.comp
          (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
      have hhit_s' : discCoreMap4D (Qv.Q.S.whitney l) (Φ_s l i (WithLp.toLp 2 ![0, 0])) =
          discCoreMap4D (Qv.Q.S.whitney k) ((C k).u ja + 0) :=
        (congrFun hf_eq _).symm.trans (by
          have h := hhit_s
          rw [← s1_euc2ProdToEuc4_zero] at h
          exact h.trans (congrFun hg_eq 0))
      exact s1_transverse_reparam_fst (hΦs_cd l i) (hΦs_inv l i) hfcd.contMDiffAt
        (by exact (hgcd.contMDiffAt.comp 0 (contDiff_const.add contDiff_id).contMDiff.contMDiffAt))
        hhit_s'
        (by
          rw [hΦs_a l i]
          have hhit_0 : discCoreMap4D (Qv.Q.S.whitney l) ((C l).u (dstJ q)) =
              discCoreMap4D (Qv.Q.S.whitney k) ((C k).u ja) := by
            simpa [hΦs_a l i, aPt, add_zero] using hhit_s'
          exact s1_transverse_shift_snd hfcd.contMDiffAt hgcd.contMDiffAt hhit_0 htr0)
    have hrm_s : 0 < 1 - 2 * ‖(C k).u ja‖ := by
      linarith [(C k).half ja, (C k).radiusMax_pos ja]
    obtain ⟨r_Hs, H_s, hrHs0, hrHs_rm, hrHs_q, hHs_cd, hHs0, hHs_bij, hAs_bij, hHs_axis, hHs_sub, hHs_eq⟩ :=
      close3_local_transition_of_regular hrm_s hUΨ_open h0_UΨ hΨ_cd.contMDiffOn (hΨ_bij _ h0_UΨ)
        isOpen_univ (mem_univ 0) hGs_cd.contMDiffOn hGs_bij hhit_s htr_s
    -- End transition map `H_e` at `s₀ = (1, 0)` matching `G_e (u, v) = (T0 q).torusMap (torusChordMap (u, tgReflX2D false v))`:
    let R_v : Euc4 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLM.comp (euc4FstCLM.prod ((tgReflX2D false).comp euc4SndCLM))
    have hRv_pair (u v : Euc 2) : R_v (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, tgReflX2D false v) := by
      simp [R_v, euc4FstCLM, euc4SndCLM, euc2ProdToEuc4CLM]
    have hRv_fst (w : Euc4) : euc4FstCLM (R_v w) = euc4FstCLM w := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod w, hRv_pair]; simp [euc4FstCLM]
    have hRv_invol : Function.Involutive R_v := fun w => by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod w, hRv_pair, hRv_pair, tgReflX2D_invol]
    let G_e : Euc4 → M := fun w => (T0 q).torusMap (torusChordMap (R_v w))
    let U_Ge : Set Euc4 := {w : Euc4 | ‖euc4FstCLM w‖ < 1} ∩ (torusChordMap ∘ R_v) ⁻¹' (T0 q).torusOpenDom
    have htcRv_cd : ContDiffOn ℝ ∞ (torusChordMap ∘ R_v) {w : Euc4 | ‖euc4FstCLM w‖ < 1} :=
      contDiffOn_torusChordMap_ball.comp R_v.contDiff.contDiffOn
        fun w hw => by change ‖euc4FstCLM (R_v w)‖ < _; rw [hRv_fst]; exact hw.trans (by norm_num)
    have hUGe_open : IsOpen U_Ge :=
      htcRv_cd.continuousOn.isOpen_inter_preimage
        (isOpen_lt euc4FstCLM.continuous.norm continuous_const) (T0 q).htor_open
    have h0_UGe : (0 : Euc4) ∈ U_Ge := ⟨by change ‖euc4FstCLM (0 : Euc4)‖ < 1; rw [map_zero, norm_zero]; norm_num,
      (T0 q).htor_dom_full (by
        change torusChordMap (R_v 0) ∈ swarmFullThickTorus4D
        rw [map_zero, ← s1_euc2ProdToEuc4_zero, s1_torus_chord_zero_eq_center]
        exact ⟨torusBaseE0, torusBaseE0, 0, norm_torusBaseE0, norm_torusBaseE0, by simp, rfl⟩)⟩
    have hGe_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_e U_Ge :=
      (T0 q).htor_cd.comp (htcRv_cd.mono inter_subset_left).contMDiffOn (fun _ hw => hw.2)
    have hGe_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (G_e 0) ∘ G_e) 0) := by
      have hd1 : DifferentiableAt ℝ torusChordMap 0 :=
        (contDiffOn_torusChordMap_ball.contDiffAt
          ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds (by simp))).differentiableAt (by simp)
      have hd1' : DifferentiableAt ℝ (torusChordMap ∘ R_v) 0 :=
        (show DifferentiableAt ℝ torusChordMap (R_v 0) by rwa [map_zero]).comp 0 R_v.differentiableAt
      have hd2 : DifferentiableAt ℝ (chartAt Euc4 ((T0 q).torusMap (torusChordMap 0)) ∘ (T0 q).torusMap)
          (torusChordMap 0) :=
        (contMDiffAt_iff_contDiffAt.mp
          ((contMDiffAt_of_mem_maximalAtlas
            (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
            (mem_chart_source Euc4 _)).comp _
            ((T0 q).htor_cd.contMDiffAt ((T0 q).htor_open.mem_nhds (by simpa [map_zero] using h0_UGe.2))))).differentiableAt (by simp)
      have hGe0 : G_e 0 = (T0 q).torusMap (torusChordMap 0) := by dsimp only [G_e]; rw [map_zero]
      rw [hGe0]
      change Function.Bijective (fderiv ℝ ((chartAt Euc4 ((T0 q).torusMap (torusChordMap 0)) ∘
        (T0 q).torusMap) ∘ (torusChordMap ∘ R_v)) 0)
      rw [fderiv_comp 0 (show DifferentiableAt ℝ _ ((torusChordMap ∘ R_v) 0) by simpa [map_zero] using hd2) hd1',
        fderiv_comp 0 (show DifferentiableAt ℝ torusChordMap (R_v 0) by rwa [map_zero]) R_v.differentiableAt,
        R_v.fderiv]
      simp only [Function.comp_apply, map_zero, ContinuousLinearMap.coe_comp]
      have htc_bij : Function.Bijective (fderiv ℝ torusChordMap 0) := by
        rw [← s1_euc2ProdToEuc4_zero]
        exact torusChordMap_bijective_fderiv (q := 0) (v := 0) (by simp) (by simp) (by simp)
      exact ((T0 q).htor_bij _ (by simpa [map_zero] using h0_UGe.2)).comp
        (htc_bij.comp hRv_invol.bijective)
    have hhit_e : Ψ (euc2ProdToEuc4 (0, WithLp.toLp 2 ![1, 0])) = G_e 0 := by
      dsimp only [Ψ, G_e]; rw [map_zero, ← s1_euc2ProdToEuc4_zero]
      simp only [euc4SndCLM, euc4FstCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        euc4ToEuc2Prod_euc2ProdToEuc4, hΦs_b l i, bPt]
      have h1 := (Qv.Q.S.whitney l).extMap_eq (z_of l (α l i), ⟨0, mem_closedBall_self zero_le_one⟩)
      have hl_arg : euc2ProdToEuc4 ((z_of l (α l i) : Euc 2), (0 : Euc 2)) =
          handleToEuc4 (z_of l (α l i), ⟨0, mem_closedBall_self zero_le_one⟩) := rfl
      rw [hl_arg, h1, s1_torus_chord_zero_eq_center, (T0 q).puncture_center_eq]
      exact (hz_mem q).2.2.2
    have htr_e : IsManifoldTransverseAt 4
        (fun s : Euc 2 => Ψ (euc2ProdToEuc4 (0, s)))
        (fun u : Euc 2 => G_e (euc2ProdToEuc4 (u, 0))) (WithLp.toLp 2 ![1, 0]) 0 := by
      have hf_eq : (fun s : Euc 2 => Ψ (euc2ProdToEuc4 (0, s))) =
          discCoreMap4D (Qv.Q.S.whitney l) ∘ (Φ_s l i) := by
        funext s; simp [Ψ, discCoreMap4D, euc4SndCLM, euc4FstCLM]
      have hg_eq : (fun u : Euc 2 => G_e (euc2ProdToEuc4 (u, 0))) =
          fun u : Euc 2 => (T0 q).torusMap (torusChordMap (euc2ProdToEuc4 (u, 0))) := by
        funext u; dsimp only [G_e]; rw [hRv_pair, map_zero]
      rw [hf_eq, hg_eq]
      have htr0 := swarm_tube4d_whitney_parTorus_transverse Qv hLift l false
        (hα16 l i) (hw_pos l) (hw32 l i) (z_of l (α l i))
        ((hz_mem q).1.trans ((Qv.Q.bandStart_lt_half l).trans (by norm_num)))
        (hz_mem q).2.2.2
      have hfcd : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (Qv.Q.S.whitney l)) :=
        (Qv.Q.S.whitney l).contMDiff_extMap.comp
          (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
      have hgcd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞
          (fun u : Euc 2 => (T0 q).torusMap (torusChordMap (euc2ProdToEuc4 (u, 0)))) 0 := by
        rw [← hg_eq]
        have hGe_at0 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_e (euc2ProdToEuc4 (0, 0)) := by
          rw [s1_euc2ProdToEuc4_zero]; exact hGe_cd.contMDiffAt (hUGe_open.mem_nhds h0_UGe)
        have hι_cd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞
            (fun u : Euc 2 => euc2ProdToEuc4 (u, (0 : Euc 2))) 0 :=
          (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
        exact ContMDiffAt.comp (g := G_e) (f := fun u : Euc 2 => euc2ProdToEuc4 (u, (0 : Euc 2)))
          (0 : Euc 2) hGe_at0 hι_cd
      have hhit_e' : discCoreMap4D (Qv.Q.S.whitney l) (Φ_s l i (WithLp.toLp 2 ![1, 0])) =
          (T0 q).torusMap (torusChordMap (euc2ProdToEuc4 (0, 0))) :=
        (congrFun hf_eq _).symm.trans (by
          have h := hhit_e
          rw [← s1_euc2ProdToEuc4_zero] at h
          exact h.trans (congrFun hg_eq 0))
      exact s1_transverse_reparam_fst (hΦs_cd l i) (hΦs_inv l i) hfcd.contMDiffAt hgcd hhit_e'
        (by rw [hΦs_b l i]; exact htr0)
    obtain ⟨r_He, H_e, hrHe0, _, hrHe_q, hHe_cd, hHe0, hHe_bij, hAe_bij, hHe_axis, hHe_sub, hHe_eq⟩ :=
      close3_local_transition_of_regular zero_lt_one hUΨ_open h1_UΨ hΨ_cd.contMDiffOn (hΨ_bij _ h1_UΨ)
        hUGe_open h0_UGe hGe_cd hGe_bij hhit_e htr_e
    let r_H : ℝ := min r_Hs r_He
    have hrH0 : 0 < r_H := lt_min hrHs0 hrHe0
    have hrH_s : r_H ≤ r_Hs := min_le_left _ _
    have hrH_e : r_H ≤ r_He := min_le_right _ _
    have hrH_q : r_H < 1 / 4 := hrH_s.trans_lt hrHs_q
    have hrH_half : ‖(C k).u ja‖ + r_H / 2 < 1 / 2 := by linarith [hrH_s, hrHs_rm]
    -- Shrink `(R_cap, ε_cap)` around the 1D arc `{0} × ([0, 1] × {0})` to avoid all `Z_box`:
    let Z_own_far : Set M := (T0 q).torusMap '' (swarmFullThickTorus4D \ close3ChordBall (r_H / 2))
    have hZof_cl : IsClosed Z_own_far :=
      ((s1_isCompact_swarmFullThickTorus4D.diff (isOpen_close3ChordBall (r_H / 2))).image_of_continuousOn
        ((T0 q).htor_cd.continuousOn.mono (Set.sdiff_subset.trans (T0 q).htor_dom_full))).isClosed
    let Z_for_W : Set M := ⋃ m : {m : Qv.Q.S.κ // m ≠ l ∧ m ≠ k}, Set.range (Qv.Q.S.whitney m.1).core
    have hZfw_cl : IsClosed Z_for_W :=
      ((Qv.Q.S.whitney_lf.comp_injective Subtype.val_injective).subset fun m =>
        (Qv.Q.S.whitney m.1).range_core_subset).isClosed_iUnion
        fun m => (isCompact_range (Qv.Q.S.whitney m.1).core.continuous).isClosed
    let Z_k_far : Set M := if k ≠ l then
      (Qv.Q.S.whitney k).core '' {x : ClosedD2 | r_H / 2 ≤ ‖(x : Euc 2) - (C k).u ja‖} else ∅
    have hZkf_cl : IsClosed Z_k_far := by
      dsimp only [Z_k_far]; split_ifs
      · exact ((isClosed_le continuous_const
          (continuous_subtype_val.sub continuous_const).norm).isCompact.image
          (Qv.Q.S.whitney k).core.continuous).isClosed
      · exact isClosed_empty
    let S_l_open : Set (Euc 2) :=
      Φ_s l i '' {s : Euc 2 | s 0 ∈ Set.Ioo (-(ε_s l)) (1 + ε_s l) ∧ |s 1| < ε_s l}
    have hSl_open : IsOpen S_l_open :=
      (Φ_s l i).isOpenMap _
        ((isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
         (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const))
    let Z_l_out : Set M :=
      (Qv.Q.S.whitney l).core '' {x : ClosedD2 |
        x.1 ∉ S_l_open ∧ (k = l → r_H / 2 ≤ ‖(x : Euc 2) - (C k).u ja‖)}
    have hZlo_cl : IsClosed Z_l_out := by
      have hcl : IsClosed {x : ClosedD2 |
          x.1 ∉ S_l_open ∧ (k = l → r_H / 2 ≤ ‖(x : Euc 2) - (C k).u ja‖)} := by
        refine (hSl_open.isClosed_compl.preimage continuous_subtype_val).inter ?_
        by_cases hkl : k = l
        · have hset : (fun x : ClosedD2 => k = l → r_H / 2 ≤ ‖(x : Euc 2) - (C k).u ja‖) =
              {x : ClosedD2 | r_H / 2 ≤ ‖(x : Euc 2) - (C k).u ja‖} :=
            funext fun x => propext ⟨fun h => h hkl, fun h _ => h⟩
          rw [hset]
          exact isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm
        · have hset : (fun x : ClosedD2 => k = l → r_H / 2 ≤ ‖(x : Euc 2) - (C k).u ja‖) = Set.univ :=
            funext fun x => propext ⟨fun _ => trivial, fun _ h => (hkl h).elim⟩
          rw [hset]; exact isClosed_univ
      exact (hcl.isCompact.image (Qv.Q.S.whitney l).core.continuous).isClosed
    let Z_box : Set M :=
      (interior (N_strip q))ᶜ ∪ (O_sm q)ᶜ ∪ stage3WhitneyObstacle P Qv.Q.S.F' ∪
      (⋃ m, Set.range (Qv.Q.S.outerCollar m).collarMap) ∪ Z_neck ∪ Z_far_all ∪
      Z_own_far ∪ Z_for_W ∪ Z_k_far ∪ Z_l_out
    have hZbox_cl : IsClosed Z_box :=
      ((((((((isOpen_interior.isClosed_compl.union (hOsm_open q).isClosed_compl).union
        Qv.Q.S.isClosed_obstacleW).union (close3_isClosed_all_collars Qv)).union hZ_cl).union
        hZfar_cl).union hZof_cl).union hZfw_cl).union hZkf_cl).union hZlo_cl
    let U_good : Set Euc4 := U_Ψ ∩ Ψ ⁻¹' Z_boxᶜ
    have hUgood_open : IsOpen U_good :=
      hUΨ_open.inter (hZbox_cl.isOpen_compl.preimage hΨ_cd.continuous)
    have hArc_in : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0]) ∈ U_good := by
      intro t ht
      have hs_in : (WithLp.toLp 2 ![t, 0] : Euc 2) ∈
          {s : Euc 2 | s 0 ∈ Set.Ioo (-(ε_s l)) (1 + ε_s l) ∧ |s 1| < ε_s l} :=
        ⟨⟨by simp; linarith [hεs_pos l, ht.1], by simp; linarith [hεs_pos l, ht.2]⟩,
         by simp [hεs_pos l]⟩
      have hK_t : Φ_s l i (WithLp.toLp 2 ![t, 0]) ∈ K_s l i :=
        hKs_strip l i _ ⟨by simp; linarith [hεs_pos l, ht.1], by simp; linarith [hεs_pos l, ht.2]⟩
          (by simp [(hεs_pos l).le])
      have hlt_half : ‖Φ_s l i (WithLp.toLp 2 ![t, 0])‖ < 1 / 2 :=
        mem_ball_zero_iff.mp (hKs_sub l i hK_t)
      let xt : ClosedD2 := ⟨Φ_s l i (WithLp.toLp 2 ![t, 0]),
        mem_closedBall_zero_iff.mpr (by linarith)⟩
      have hΨt : Ψ (euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])) = (Qv.Q.S.whitney l).core xt := by
        dsimp only [Ψ]
        simp only [euc4SndCLM, euc4FstCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
          AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
        exact (Qv.Q.S.whitney l).extMap_eq (xt, ⟨0, mem_closedBall_self zero_le_one⟩)
      refine ⟨⟨by simpa [euc4FstCLM] using hRΨ0, by simpa [euc4SndCLM] using hs_in.1,
               by simpa [euc4SndCLM] using hs_in.2⟩, ?_⟩
      change Ψ (euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])) ∉ Z_box
      rw [hΨt]
      have hSC_t : (Qv.Q.S.whitney l).core xt ∈ StripCore q := ⟨xt, hK_t, rfl⟩
      rintro (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
      · exact h (hSC_int q hSC_t)
      · exact h (hSC_Osm q hSC_t)
      · exact Set.disjoint_left.mp (Qv.Q.S.whitney l).disjoint_K (hSC_sub_fr q hSC_t) h
      · rcases mem_iUnion.mp h with ⟨m, hm⟩
        exact close3_whitney_core_avoid_all_collars Qv l m (x := xt) hlt_half hm
      · exact Set.disjoint_left.mp (hZ_W l) h ⟨⟨xt, rfl⟩, hKs_no_xl q hK_t l⟩
      · exact Set.disjoint_left.mp (hZfar_disj_W l) h ⟨xt, rfl⟩
      · exact Set.disjoint_left.mp (close3_parTorus_far_disjoint_whitney Qv hLift l l false
          (hα16 l i) (hw_pos l) (hw32 l i) (half_pos hrH0)) h ⟨xt, rfl⟩
      · rcases mem_iUnion.mp h with ⟨⟨m, hml, hmk⟩, ⟨y, hy⟩⟩
        obtain ⟨_, hmy⟩ := hKs_hit_only q hK_t (fun heq => hml (congrArg Prod.fst heq).symm) hy.symm
        exact hmk (congrArg Prod.fst hmy)
      · dsimp only [Z_k_far] at h; split_ifs at h with hkl
        · rcases h with ⟨y, hy_far, hy⟩
          obtain ⟨_, hmy⟩ := hKs_hit_only q hK_t (fun heq => hkl (congrArg Prod.fst heq).symm) hy.symm
          have hye : y.1 = (C k).u ja := by
            simpa [swarmDirectV4PuncPt] using congrArg (fun p : Qv.Q.S.κ × ClosedD2 => (p.2 : Euc 2)) hmy
          change r_H / 2 ≤ ‖(y : Euc 2) - (C k).u ja‖ at hy_far
          rw [hye, sub_self, norm_zero] at hy_far; linarith
        · exact h
      · rcases h with ⟨y, ⟨hy_out, hy_far⟩, hy⟩
        have hxy_ne : xt ≠ y := fun h => hy_out (h ▸ ⟨_, hs_in, rfl⟩)
        obtain ⟨_, hmy⟩ := hKs_hit_only q hK_t (fun heq => hxy_ne (congrArg Prod.snd heq)) hy.symm
        have hkl : k = l := (congrArg Prod.fst hmy).symm
        have hye : y.1 = (C k).u ja := by
          simpa [swarmDirectV4PuncPt] using congrArg (fun p : Qv.Q.S.κ × ClosedD2 => (p.2 : Euc 2)) hmy
        have hf := hy_far hkl
        rw [hye, sub_self, norm_zero] at hf; linarith
    obtain ⟨R_cap, ε_cap, hRc0, hRc_lt, hεc0, hεc_lt, hBox_good⟩ :=
      s1_exists_box_around_arc hUgood_open hRΨ0 (hεs_pos l) hArc_in
    have hBox_UΨ : close3GuideBox 1 R_cap ε_cap ⊆ U_Ψ := fun p hp => (hBox_good hp).1
    have hBox_nZ : ∀ p ∈ close3GuideBox 1 R_cap ε_cap, Ψ p ∉ Z_box := fun p hp => (hBox_good hp).2
    have hBox_disj_far : Disjoint (Ψ '' close3GuideBox 1 R_cap ε_cap) Z_own_far :=
      Set.disjoint_left.mpr (by rintro _ ⟨p, hp, rfl⟩ hf; exact hBox_nZ p hp (Or.inl (Or.inl (Or.inl (Or.inr hf)))))
    obtain ⟨sgn, r_punc, ρ_neck_max, y_min, hrp0, hrp_rm, hrp_rH, hρn0, hρn_sm, hρn1, _, hymin0, hFam⟩ :=
      exists_close3_glued_parTorus_family Qv hLift l
        (hα_pos l i) (hα_200 l i) (hw_pos l) (hw_div8 l i)
        hUΨ_open hΨ_cd.contMDiffOn hΨ_bij hΨ_inj
        zero_lt_one hRc0 hεc0 hrH0 hrH_q ((C k).radiusMax_pos ja) (hrsm_pos q)
        hBox_UΨ
        (F_start := (Qv.Q.S.whitney k).extMap) (u_s := (C k).u ja)
        (H_start := H_s) (H_end := H_e)
        (hHs_cd.mono (Metric.ball_subset_ball hrH_s)) hHs0 hHs_bij hAs_bij
        (fun u h1 h2 => hHs_axis u h1 (h2.trans_le hrH_s))
        (fun z hz => by
          have h0v : euc2ProdToEuc4 ((0 : Euc 2), WithLp.toLp 2 ![(0 : ℝ), 0]) = 0 := by
            ext ii; fin_cases ii <;> simp [euc2ProdToEuc4, mkEuc4]
          have h := hHs_sub z (Metric.ball_subset_ball hrH_s hz)
          rwa [h0v, zero_add] at h)
        (fun u v hz => by
          have h0v : euc2ProdToEuc4 ((0 : Euc 2), WithLp.toLp 2 ![(0 : ℝ), 0]) = 0 := by
            ext ii; fin_cases ii <;> simp [euc2ProdToEuc4, mkEuc4]
          have h := hHs_eq _ (Metric.ball_subset_ball hrH_s hz)
          rw [h0v, zero_add] at h
          simpa only [G_s, euc4ToEuc2Prod_euc2ProdToEuc4] using h)
        (hHe_cd.mono (Metric.ball_subset_ball hrH_e)) hHe0 hHe_bij hAe_bij
        (fun u h1 h2 => hHe_axis u h1 (h2.trans_le hrH_e))
        (fun z hz => hHe_sub z (Metric.ball_subset_ball hrH_e hz))
        (fun u v hz => by
          have := hHe_eq _ (Metric.ball_subset_ball hrH_e hz)
          simpa only [G_e, T0, hRv_pair] using this)
        hBox_disj_far
    -- Note `y_min ≤ R_cap < R_Ψ` might not hold automatically if `y_min` is large, so clamp via `min y_min R_Ψ`?
    -- Wait: we only need `ρ_l < y_min ∧ ρ_l < R_Ψ`, no `y_min ≤ R_Ψ` needed! Set `min y_min R_Ψ`? Even simpler:
    refine ⟨R_Ψ, r_H, R_cap, ε_cap, sgn, r_punc, ρ_neck_max, min y_min R_Ψ,
      hRΨ0, hRΨ1, hΨ_inj, hrH0, hrH_q, hrH_half, hRc0, hRc_lt, hεc0, hεc_lt,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hrp0, hrp_rm, hrp_rH, hρn0, hρn_sm, hρn1, lt_min hymin0 hRΨ0, min_le_right _ _,
      fun ρ' hρ'0 hρ'le => ?_⟩
    · rintro _ ⟨p, hp, rfl⟩; by_contra h; exact hBox_nZ p hp (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))
    · rintro _ ⟨p, hp, rfl⟩; by_contra h; exact hBox_nZ p hp (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))
    · exact Set.disjoint_left.mpr (by rintro _ ⟨p, hp, rfl⟩ h; exact hBox_nZ p hp (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))
    · exact Set.disjoint_left.mpr (by rintro _ ⟨p, hp, rfl⟩ h; exact hBox_nZ p hp (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))
    · exact Set.disjoint_left.mpr (by rintro _ ⟨p, hp, rfl⟩ h; exact hBox_nZ p hp (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
    · exact Set.disjoint_left.mpr (by rintro _ ⟨p, hp, rfl⟩ h; exact hBox_nZ p hp (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
    · intro m hml hmk
      exact Set.disjoint_left.mpr (by rintro _ ⟨p, hp, rfl⟩ h; exact hBox_nZ p hp (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨m, hml, hmk⟩, h⟩)))))
    · intro hkl
      exact Set.disjoint_left.mpr (by rintro _ ⟨p, hp, rfl⟩ h; exact hBox_nZ p hp (Or.inl (Or.inr (by dsimp only [Z_k_far]; rwa [ite_eq_left hkl]))))
    · exact Set.disjoint_left.mpr (by rintro _ ⟨p, hp, rfl⟩ h; exact hBox_nZ p hp (Or.inr h))
    · obtain ⟨G⟩ := hFam ρ' hρ'0 hρ'le
      refine ⟨{
        torusMap := G.torusMap
        torusOpenDom := G.torusOpenDom
        seamParam := G.seamParam
        htor_open := G.htor_open
        htor_dom := G.htor_dom
        htor_cd := G.htor_cd
        htor_bij := G.htor_bij
        htor_inj := G.htor_inj
        hseam_glue := G.hseam_glue
        hseam_collar_eq := G.hseam_collar_eq
        hbasisA := G.hbasisA
        hbasisB := G.hbasisB
        himage_cases := fun z hz => by
          rcases G.himage_cases z hz with ⟨h1, h2, h3, p, hp, hpy, heq⟩ | h
          · exact Or.inl ⟨h1, h2, h3, p, hp, (min_le_left _ _).trans hpy, heq⟩
          · exact Or.inr h
        himage_subset := G.himage_subset.trans (union_subset_union_left _ (Set.image_mono
          fun _ h => ⟨h.1, (min_le_left _ _).trans h.2⟩))
        hneck_disj_start_near := G.hneck_disj_start_near
        hbdry_eq_start := G.hbdry_eq_start }⟩
  choose R_Ψ r_H R_cap ε_cap sgn_q r_punc ρ_neck_max y_min
    hRΨ0 hRΨ1 hΨ_inj hrH0 hrH_q hrH_half hRc0 hRc_lt hεc0 hεc_lt
    hBox_Ns hBox_Osm hBox_K hBox_col hBox_Z hBox_far hBox_forW hBox_kFar hBox_lOut
    hrp0 hrp_rm hrp_rH hρn0 hρn_sm hρn1 hymin0 hymin_RΨ hGluedFam using hGlue_ex
  let Ψ_q (q : StripIdx) : Euc4 → M := fun z =>
    (Qv.Q.S.whitney q.1).extMap (euc2ProdToEuc4 (Φ_s q.1 q.2 (euc4SndCLM z), euc4FstCLM z))
  let NeckBox (q : StripIdx) : Set M :=
    Ψ_q q '' {p ∈ close3GuideBox 1 (R_cap q) (ε_cap q) | y_min q ≤ ‖(euc4ToEuc2Prod p).1‖}
  have hNB_sub_box (q : StripIdx) : NeckBox q ⊆ Ψ_q q '' close3GuideBox 1 (R_cap q) (ε_cap q) :=
    Set.image_mono fun _ h => h.1
  have hNB_cpt (q : StripIdx) : IsCompact (NeckBox q) := by
    have hcont : Continuous (Ψ_q q) :=
      (Qv.Q.S.whitney q.1).contMDiff_extMap.continuous.comp
        (contDiff_euc2ProdToEuc4.continuous.comp
          (((Φ_s q.1 q.2).continuous.comp euc4SndCLM.continuous).prodMk euc4FstCLM.continuous))
    exact ((isCompact_close3GuideBox 1 (R_cap q) (ε_cap q)).inter_right
      (isClosed_le continuous_const euc4FstCLM.continuous.norm)).image hcont
  have hNB_lf : LocallyFinite NeckBox :=
    hNs_lf.subset fun q => (hNB_sub_box q).trans ((hBox_Ns q).trans interior_subset)
  -- Step 7: Set puncture sizes `δ`: `r_punc q` for `isTubed`, `radiusMax` for `isKept`!
  let δ (k : Qv.Q.S.κ) : (C k).Sizes :=
    ⟨fun j => if h : plan.isTubed ⟨k, j⟩ then r_punc (stripOf ⟨k, j⟩ h) else (C k).radiusMax j,
     fun j => by
       dsimp only; split_ifs with h
       · have heq := hsrc_stripOf ⟨k, j⟩ h
         refine ⟨hrp0 _, ?_⟩
         have hrm := hrp_rm (stripOf ⟨k, j⟩ h)
         cases hs : stripOf ⟨k, j⟩ h with | mk ls is =>
         rw [hs] at heq hrm
         have hk : (src ⟨ls, is⟩).1 = k := congrArg Sigma.fst heq
         cases hss : src ⟨ls, is⟩ with | mk ks js =>
         rw [hss] at hk hrm heq; dsimp only at hk hrm; subst hk
         have hj : js = j := eq_of_heq (Sigma.mk.inj heq).2
         rwa [← hj]
       · exact ⟨(C k).radiusMax_pos j, le_rfl⟩⟩
  have hδ_tubed (q : StripIdx) : (δ (src q).1).1 (src q).2 = r_punc q := by
    dsimp only [δ]
    have ht : plan.isTubed (src q) := hsrc_tubed q
    rw [dite_eq_left ht, hstripOf_uniq q ht]
  -- Step 8: `KeptDiscs k` (full handle minus ONLY open `isTubed` puncture balls!):
  let S_kept (k : Qv.Q.S.κ) : Set ClosedD2 :=
    {x : ClosedD2 | ∀ j : Fin (C k).g, plan.isTubed ⟨k, j⟩ → (δ k).1 j ≤ ‖(x : Euc 2) - (C k).u j‖}
  have hSkept_cl (k : Qv.Q.S.κ) : IsClosed (S_kept k) := by
    have heq : S_kept k = ⋂ j : Fin (C k).g, ⋂ (_ : plan.isTubed ⟨k, j⟩),
        {x : ClosedD2 | (δ k).1 j ≤ ‖(x : Euc 2) - (C k).u j‖} := by
      ext x; simp [S_kept]
    rw [heq]
    exact isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm
  have hSkept_pw_inj : ∀ k l (x y : ClosedD2), x ∈ S_kept k → y ∈ S_kept l →
      (Qv.Q.S.whitney k).core x = (Qv.Q.S.whitney l).core y → (k, x) = (l, y) := by
    intro k l x y hx hy heq
    by_contra hne
    have hbx : x ∈ Qv.Q.whitneyBad k := ⟨l, y, hne, heq⟩
    obtain ⟨j₁, hj₁⟩ := (C k).hits x hbx
    have hx_eq : swarmDirectV4PuncPt Qv ⟨k, j₁⟩ = x := Subtype.ext hj₁
    have hby : y ∈ Qv.Q.whitneyBad l := ⟨k, x, fun h => hne h.symm, heq.symm⟩
    obtain ⟨j₂, hj₂⟩ := (C l).hits y hby
    have hy_eq : swarmDirectV4PuncPt Qv ⟨l, j₂⟩ = y := Subtype.ext hj₂
    have hbad1 : plan.isBad ⟨k, j₁⟩ := by
      have : ¬ (¬ plan.isBad ⟨k, j₁⟩) := fun hn => hne (by
        have h := plan.not_isBad_unique ⟨k, j₁⟩ hn l y (hx_eq.symm ▸ heq)
        exact (by rw [hx_eq] at h; exact h.symm))
      exact not_not.mp this
    have hpu := plan.partner_unique ⟨k, j₁⟩ hbad1 l y (hx_eq.symm ▸ hne) (hx_eq.symm ▸ heq)
    have hpeq : plan.partner ⟨k, j₁⟩ hbad1 = ⟨l, j₂⟩ := by
      have hl : l = (plan.partner ⟨k, j₁⟩ hbad1).1 := congrArg Prod.fst hpu
      refine Sigma.ext hl.symm ?_
      have hu := congrArg (fun p : Qv.Q.S.κ × ClosedD2 => (p.2 : Euc 2)) hpu
      dsimp only [swarmDirectV4PuncPt] at hu
      rw [← hy_eq] at hu
      cases hp : plan.partner ⟨k, j₁⟩ hbad1 with | mk kp jp =>
      rw [hp] at hl hu; dsimp only at hl hu; subst hl
      exact heq_of_eq (hu_inj l hu.symm)
    rcases (plan.partition ⟨k, j₁⟩).1 with hk1 | ht1
    · have ht2 : plan.isTubed ⟨l, j₂⟩ := hpeq ▸ plan.kept_partner_tubed ⟨k, j₁⟩ hbad1 hk1
      have hle := hy j₂ ht2
      rw [← hj₂, sub_self, norm_zero] at hle; linarith [(C l).size_pos (δ l) j₂]
    · have hle := hx j₁ ht1
      rw [← hj₁, sub_self, norm_zero] at hle; linarith [(C k).size_pos (δ k) j₁]
  let Band (k : Qv.Q.S.κ) : Set M :=
    (Qv.Q.S.whitney k).framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}
  let Skel (k : Qv.Q.S.κ) : Set M := (Qv.Q.S.whitney k).core '' S_kept k ∪ Band k
  have hSkel_cpt (k : Qv.Q.S.κ) : IsCompact (Skel k) :=
    ((hSkept_cl k).isCompact.image (Qv.Q.S.whitney k).core.continuous).union
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
        (Qv.Q.S.whitney k).framing.continuous)
  have hSkel_sub (k : Qv.Q.S.κ) : Skel k ⊆ Set.range (Qv.Q.S.whitney k).framing :=
    union_subset ((Set.image_subset_range _ _).trans (Qv.Q.S.whitney k).range_core_subset)
      (Set.image_subset_range _ _)
  have hSkel_pw : Pairwise (Disjoint on Skel) := fun k l hkl =>
    Disjoint.union_left
      (Disjoint.union_right
        (Set.disjoint_left.mpr (by rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩; exact hkl (congrArg Prod.fst (hSkept_pw_inj k l x y hx hy heq.symm))))
        ((Qv.Q.foreign_core_clear k l hkl).mono (Set.image_subset_range _ _)
          (Qv.Q.protected_band_subset_collar l)))
      (Disjoint.union_right
        (((Qv.Q.foreign_core_clear l k hkl.symm).mono (Set.image_subset_range _ _)
          (Qv.Q.protected_band_subset_collar k)).symm)
        ((Qv.Q.S.outerCollar_pw hkl).mono (Qv.Q.protected_band_subset_collar k)
          (Qv.Q.protected_band_subset_collar l)))
  obtain ⟨N_base, hNb_cpt, hSkel_int, hNb_clear, hNb_pw, hNb_lf, hNb_small⟩ :=
    exists_disjoint_controlled_compact_nbhds P.continuous_r P.proper_r Qv.Q.S.isClosed_obstacleW
      hSkel_cpt (fun k => (Qv.Q.S.whitney k).disjoint_K.mono_left (hSkel_sub k))
      hSkel_pw (Qv.Q.S.whitney_lf.subset hSkel_sub)
      (fun k => (hasControlDiameter_mono_radius (s1_piece_le_chain3_loopFill η)
        (Qv.Q.S.whitney_small k)).mono (hSkel_sub k))
  -- Global closed union of `T_sgn q '' (swarmFullThickTorus4D \ close3ChordBall (r_punc q))`:
  let T_rp (q : StripIdx) : Set M :=
    (swarmLiftParTorus Qv hLift q.1 (sgn_q q) (hα16 q.1 q.2) (hw_pos q.1) (hw32 q.1 q.2)).torusMap ''
      (swarmFullThickTorus4D \ close3ChordBall (r_punc q))
  have hTrp_eq_T0 (q : StripIdx) :
      T_rp q = (T0 q).torusMap '' (swarmFullThickTorus4D \ close3ChordBall (r_punc q)) := by
    have h1 : (swarmLiftParTorus Qv hLift q.1 (sgn_q q) (hα16 q.1 q.2) (hw_pos q.1) (hw32 q.1 q.2)).torusMap =
        (Qv.Q.cornerChart q.1).chart.scaledEmbed ∘ swarmParTorusMap (sgn_q q) (α q.1 q.2) (w q.1) :=
      funext (swarmLiftParTorus Qv hLift q.1 (sgn_q q) _ _ _).torusMap_eq
    have h2 : (T0 q).torusMap =
        (Qv.Q.cornerChart q.1).chart.scaledEmbed ∘ swarmParTorusMap false (α q.1 q.2) (w q.1) :=
      funext (T0 q).torusMap_eq
    dsimp only [T_rp]; rw [h1, Set.image_comp, swarmParTorusMap_far_image_eq, ← Set.image_comp, ← h2]
  have hTrp_cpt (q : StripIdx) : IsCompact (T_rp q) := by
    rw [hTrp_eq_T0 q]
    exact (s1_isCompact_swarmFullThickTorus4D.diff (isOpen_close3ChordBall (r_punc q))).image_of_continuousOn
      ((T0 q).htor_cd.continuousOn.mono (Set.sdiff_subset.trans (T0 q).htor_dom_full))
  let Z_trp_all : Set M := ⋃ q : StripIdx, T_rp q
  have hZtrp_cl : IsClosed Z_trp_all :=
    (s1_locallyFinite_sigma_fin Qv.swarm_corner_balls_lf fun q => by
      rw [hTrp_eq_T0 q]; rintro _ ⟨z, ⟨hz, _⟩, rfl⟩; rw [(T0 q).torusMap_eq]
      exact (Qv.Q.cornerChart q.1).chart.scaledEmbed_subset_imgBall
        (Qv.Q.cornerChart q.1).scale_four.le
        ⟨_, ball_subset_closedBall (swarmParTorusMap_mem_ball4 false (hα16 q.1 q.2) (hw_pos q.1) (hw32 q.1 q.2) hz), rfl⟩
    ).isClosed_iUnion fun q => (hTrp_cpt q).isClosed
  have hZtrp_disj_W (m : Qv.Q.S.κ) : Disjoint Z_trp_all (Set.range (Qv.Q.S.whitney m).core) :=
    disjoint_iUnion_left.mpr fun q =>
      close3_parTorus_far_disjoint_whitney Qv hLift q.1 m (sgn_q q)
        (hα16 q.1 q.2) (hw_pos q.1) (hw32 q.1 q.2) (hrp0 q)
  have hZtrp_disj_col (m : Qv.Q.S.κ) :
      Disjoint Z_trp_all (Set.range (Qv.Q.S.outerCollar m).collarMap) :=
    disjoint_iUnion_left.mpr fun q =>
      ((swarmLiftParTorus Qv hLift q.1 (sgn_q q) _ _ _).disjoint_collars m).mono_left (Set.image_mono Set.sdiff_subset)
  -- Step 9: For each `m : Qv.Q.S.κ`, pick `a' m ∈ (a₀ m, 1/2)` and `ρ_ok m ∈ (0, 1]` satisfying ALL clearances!
  have hBaseParams (m : Qv.Q.S.κ) :
      ∃ (a' ρ_ok : ℝ),
        Qv.Q.bandStart m < a' ∧ a' < 1 / 2 ∧ 0 < ρ_ok ∧ ρ_ok ≤ 1 ∧
        (∀ j : Fin (C m).g, ‖(C m).u j‖ + (δ m).1 j < a') ∧
        (∀ i : Fin (n m), ∀ x ∈ K_s m i, ‖x‖ < a') ∧
        (∀ j : Fin (C m).g, ∀ ht : plan.isTubed ⟨m, j⟩,
          ‖(C m).u j‖ + r_H (stripOf ⟨m, j⟩ ht) / 2 < a') ∧
        (∀ j : Fin (C m).g, ∀ ht : plan.isTubed ⟨m, j⟩,
          ρ_ok ≤ ρ_neck_max (stripOf ⟨m, j⟩ ht)) ∧
        (∀ i : Fin (n m), ρ_ok < y_min ⟨m, i⟩) ∧
        (∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ_ok →
          let F := (Qv.Q.S.whitney m).extMap ∘ preparedThinMap ρ a'
          F '' (handleToEuc4 '' {p : StandardHandle | p.1 ∈ S_kept m}) ⊆ interior (N_base m) ∧
          Disjoint (F '' (handleToEuc4 '' {p : StandardHandle | p.1 ∈ S_kept m})) (Z_trp_all ∪ Z_base) ∧
          (∀ j : Fin (C m).g, ¬ plan.isTubed ⟨m, j⟩ →
            Disjoint (F '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - (C m).u j‖ ≤ (δ m).1 j}))
              Z_neck) ∧
          (∀ j : Fin (C m).g, ¬ plan.isTubed ⟨m, j⟩ →
            Disjoint (F '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - (C m).u j‖ ≤ (δ m).1 j}))
              (⋃ r : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar r).collarMap)) ∧
          (∀ q : StripIdx, q.1 ≠ m → (src q).1 ≠ m →
            Disjoint (F '' (handleToEuc4 '' {p : StandardHandle | p.1 ∈ S_kept m})) (NeckBox q)) ∧
          (∀ j : Fin (C m).g, ∀ ht : plan.isTubed ⟨m, j⟩,
            let q := stripOf ⟨m, j⟩ ht
            q.1 ≠ m →
            Disjoint (F '' (handleToEuc4 '' {p : StandardHandle | r_H q / 2 ≤ ‖(p.1 : Euc 2) - (C m).u j‖}))
              (NeckBox q)) ∧
          (∀ i : Fin (n m),
            let q : StripIdx := ⟨m, i⟩
            Disjoint (F '' (handleToEuc4 '' {p : StandardHandle |
              p.1.1 ∉ Φ_s m i '' {s : Euc 2 | s 0 ∈ Set.Ioo (-(ε_s m)) (1 + ε_s m) ∧ |s 1| < ε_s m} ∧
              ((src q).1 = m → r_H q / 2 ≤ ‖(p.1 : Euc 2) - (C (src q).1).u (src q).2‖)}))
              (NeckBox q))) := by
    -- Lower bound `a₀ < 1/2`:
    have ha0_ex : ∃ a₀ : ℝ, Qv.Q.bandStart m ≤ a₀ ∧ a₀ < 1 / 2 ∧
        (∀ j : Fin (C m).g, ‖(C m).u j‖ + (δ m).1 j < a₀) ∧
        (∀ i : Fin (n m), ∀ x ∈ K_s m i, ‖x‖ < a₀) ∧
        (∀ j : Fin (C m).g, ∀ ht : plan.isTubed ⟨m, j⟩,
          ‖(C m).u j‖ + r_H (stripOf ⟨m, j⟩ ht) / 2 < a₀) := by
      have hM_j (j : Fin (C m).g) : ∃ t < (1 / 2 : ℝ),
          ‖(C m).u j‖ + (δ m).1 j < t ∧
          (∀ ht : plan.isTubed ⟨m, j⟩, ‖(C m).u j‖ + r_H (stripOf ⟨m, j⟩ ht) / 2 < t) := by
        by_cases ht : plan.isTubed ⟨m, j⟩
        · have hh := hrH_half (stripOf ⟨m, j⟩ ht)
          have heq := hsrc_stripOf ⟨m, j⟩ ht
          have hh' : ‖(C m).u j‖ + r_H (stripOf ⟨m, j⟩ ht) / 2 < 1 / 2 := by
            cases hs : stripOf ⟨m, j⟩ ht with | mk ls is =>
            rw [hs] at heq hh
            cases hss : src ⟨ls, is⟩ with | mk ks js =>
            rw [hss] at heq hh
            have hkm : ks = m := congrArg Sigma.fst heq; dsimp only at hkm hh; subst hkm
            have hjm : js = j := eq_of_heq (Sigma.mk.inj heq).2; rwa [← hjm]
          let b := max (‖(C m).u j‖ + (δ m).1 j) (‖(C m).u j‖ + r_H (stripOf ⟨m, j⟩ ht) / 2)
          have hb : b < 1 / 2 := max_lt ((C m).size_half (δ m) j) hh'
          have hb1 : ‖(C m).u j‖ + (δ m).1 j ≤ b := le_max_left _ _
          have hb2 : ‖(C m).u j‖ + r_H (stripOf ⟨m, j⟩ ht) / 2 ≤ b := le_max_right _ _
          exact ⟨(b + 1 / 2) / 2, by linarith, by linarith, fun _ => by linarith⟩
        · have h1 := (C m).size_half (δ m) j
          exact ⟨(‖(C m).u j‖ + (δ m).1 j + 1 / 2) / 2, by linarith, by linarith, fun h => (ht h).elim⟩
      choose tj htj_lt htj_d htj_rH using hM_j
      have hM_i (i : Fin (n m)) : ∃ t < (1 / 2 : ℝ), ∀ x ∈ K_s m i, ‖x‖ < t := by
        by_cases he : K_s m i = ∅
        · exact ⟨0, by norm_num, fun x hx => (he ▸ hx).elim⟩
        · obtain ⟨xm, hxm, hmax⟩ := (hKs_cpt m i).exists_isMaxOn
            (Set.nonempty_iff_ne_empty.mpr he) continuous_norm.continuousOn
          have hlt : ‖xm‖ < 1 / 2 := mem_ball_zero_iff.mp (hKs_sub m i hxm)
          exact ⟨(‖xm‖ + 1 / 2) / 2, by linarith, fun x hx => by have hle : ‖x‖ ≤ ‖xm‖ := hmax hx; linarith⟩
      choose ti hti_lt hti_bd using hM_i
      let tJ : ℝ := (Finset.univ : Finset (Fin (C m).g)).sup' ⟨⟨0, (C m).hg⟩, Finset.mem_univ _⟩ tj
      have htJ_lt : tJ < 1 / 2 := (Finset.sup'_lt_iff _).mpr fun j _ => htj_lt j
      let tI : ℝ := if h : 0 < n m then
        (Finset.univ : Finset (Fin (n m))).sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ ti else 0
      have htI_lt : tI < 1 / 2 := by
        dsimp only [tI]; split_ifs with h
        · exact (Finset.sup'_lt_iff _).mpr fun i _ => hti_lt i
        · norm_num
      refine ⟨max (Qv.Q.bandStart m) (max tJ tI), le_max_left _ _,
        max_lt (Qv.Q.bandStart_lt_half m) (max_lt htJ_lt htI_lt),
        fun j => (htj_d j).trans_le ((Finset.le_sup' tj (Finset.mem_univ j)).trans
          ((le_max_left _ _).trans (le_max_right _ _))),
        fun i x hx => (hti_bd i x hx).trans_le (by
          have hpos : 0 < n m := Nat.pos_of_ne_zero (Fin.pos i).ne'
          exact ((by dsimp only [tI]; rw [dite_eq_left hpos]; exact Finset.le_sup' ti (Finset.mem_univ i)) : ti i ≤ tI).trans
            ((le_max_right _ _).trans (le_max_right _ _))),
        fun j ht => (htj_rH j ht).trans_le ((Finset.le_sup' tj (Finset.mem_univ j)).trans
          ((le_max_left _ _).trans (le_max_right _ _)))⟩
    obtain ⟨a₀, ha0_ge, ha0_lt, ha0_d, ha0_K, ha0_rH⟩ := ha0_ex
    -- Main closed obstacle `Z_main` avoided on `S_kept m`:
    let Z_nf : Set M := ⋃ q : {q : StripIdx // q.1 ≠ m ∧ (src q).1 ≠ m}, NeckBox q.1
    have hZnf_cl : IsClosed Z_nf :=
      (hNB_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun q => (hNB_cpt q.1).isClosed
    let Z_main : Set M := (interior (N_base m))ᶜ ∪ (Z_trp_all ∪ Z_base) ∪ Z_nf
    have hZmain_cl : IsClosed Z_main :=
      (isOpen_interior.isClosed_compl.union (hZtrp_cl.union hZb_cl)).union hZnf_cl
    have hZmain_core : Disjoint ((Qv.Q.S.whitney m).core '' S_kept m) Z_main :=
      Disjoint.union_right
        (Disjoint.union_right
          (Set.disjoint_compl_right_iff_subset.mpr (subset_union_left.trans (hSkel_int m)))
          (Disjoint.union_right
            ((hZtrp_disj_W m).symm.mono_left (Set.image_subset_range _ _))
            ((hZb_W m).symm.mono_left (Set.image_subset_range _ _))))
        (disjoint_iUnion_right.mpr fun ⟨q, h1, h2⟩ =>
          ((hBox_forW q m h1.symm h2.symm).mono_left (hNB_sub_box q)).symm.mono_left
            (Set.image_subset_range _ _))
    have hZmain_band : Disjoint ((Qv.Q.S.whitney m).framing ''
        {p : StandardHandle | p.1 ∈ S_kept m ∧ (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) Z_main :=
      Disjoint.union_right
        (Disjoint.union_right
          (Set.disjoint_compl_right_iff_subset.mpr
            ((Set.image_mono fun _ h => h.2).trans (subset_union_right.trans (hSkel_int m))))
          (Disjoint.union_right
            ((hZtrp_disj_col m).symm.mono_left
              ((Set.image_mono fun _ h => h.2).trans (Qv.Q.protected_band_subset_collar m)))
            ((hZb_col m).symm.mono_left
              ((Set.image_mono fun _ h => h.2).trans (Qv.Q.protected_band_subset_collar m)))))
        (disjoint_iUnion_right.mpr fun ⟨q, _, _⟩ =>
          (((hBox_col q).mono_left (hNB_sub_box q)).mono_right (subset_iUnion _ m)).symm.mono_left
            ((Set.image_mono fun _ h => h.2).trans (Qv.Q.protected_band_subset_collar m)))
    obtain ⟨a_m, ρ_m, ham_gt, ham_lt, hρm0, hρm1, hMain⟩ :=
      close3_thin_subset_avoid_closed Qv.Q m (hSkept_cl m) hZmain_cl hZmain_core hZmain_band ha0_lt
    -- Per-puncture `j : Fin (C m).g`: either kept (avoid `Z_neck ∪ collars`) or tubed with `q.1 ≠ m` (avoid `NeckBox q` outside `r_H/2`)!
    have hPerJ (j : Fin (C m).g) : ∃ (aj ρj : ℝ), a_m < aj ∧ aj < 1 / 2 ∧ 0 < ρj ∧ ρj ≤ 1 ∧
        ∀ (a : ℝ), aj ≤ a → a < 1 / 2 → ∀ (ρ : ℝ), 0 < ρ → ρ ≤ ρj →
          (¬ plan.isTubed ⟨m, j⟩ →
            Disjoint (((Qv.Q.S.whitney m).extMap ∘ preparedThinMap ρ a) ''
              (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - (C m).u j‖ ≤ (δ m).1 j}))
              (Z_neck ∪ ⋃ r : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar r).collarMap)) ∧
          (∀ ht : plan.isTubed ⟨m, j⟩, (stripOf ⟨m, j⟩ ht).1 ≠ m →
            Disjoint (((Qv.Q.S.whitney m).extMap ∘ preparedThinMap ρ a) ''
              (handleToEuc4 '' {p : StandardHandle | r_H (stripOf ⟨m, j⟩ ht) / 2 ≤ ‖(p.1 : Euc 2) - (C m).u j‖}))
              (NeckBox (stripOf ⟨m, j⟩ ht))) := by
      by_cases ht : plan.isTubed ⟨m, j⟩
      · let q := stripOf ⟨m, j⟩ ht
        by_cases hqm : q.1 ≠ m
        · let S_j : Set ClosedD2 := {x : ClosedD2 | r_H q / 2 ≤ ‖(x : Euc 2) - (C m).u j‖}
          have hSj_cl : IsClosed S_j :=
            isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm
          have hheq := hsrc_stripOf ⟨m, j⟩ ht
          have hcore : Disjoint ((Qv.Q.S.whitney m).core '' S_j) (NeckBox q) := by
            have hk := (hBox_kFar q (by rw [hheq]; exact hqm.symm)).mono_left (hNB_sub_box q)
            have hk' : Disjoint (NeckBox q) ((Qv.Q.S.whitney m).core '' S_j) := by
              change Disjoint (NeckBox q) ((Qv.Q.S.whitney (src q).1).core '' _) at hk
              cases hss : src q with | mk ks js =>
              rw [hss] at hheq hk; dsimp only at hk
              have hkm : ks = m := congrArg Sigma.fst hheq; subst hkm
              have hjm : js = j := eq_of_heq (Sigma.mk.inj hheq).2; subst hjm; exact hk
            exact hk'.symm
          have hband : Disjoint ((Qv.Q.S.whitney m).framing ''
              {p : StandardHandle | p.1 ∈ S_j ∧ (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) (NeckBox q) :=
            (((hBox_col q).mono_left (hNB_sub_box q)).mono_right (subset_iUnion _ m)).symm.mono_left
              ((Set.image_mono fun _ h => h.2).trans (Qv.Q.protected_band_subset_collar m))
          obtain ⟨aj, ρj, h1, h2, h3, h4, hAv⟩ :=
            close3_thin_subset_avoid_closed Qv.Q m hSj_cl (hNB_cpt q).isClosed hcore hband ham_lt
          exact ⟨aj, ρj, h1, h2, h3, h4, fun a ha1 ha2 ρ hρ1 hρ2 =>
            ⟨fun hnt => (hnt ht).elim, fun _ _ => hAv a ha1 ha2 ρ hρ1 hρ2⟩⟩
        · exact ⟨(a_m + 1 / 2) / 2, 1, by linarith, by linarith, zero_lt_one, le_rfl,
            fun _ _ _ _ _ _ => ⟨fun hnt => (hnt ht).elim, fun _ h => (hqm h).elim⟩⟩
      · let S_j : Set ClosedD2 := {x : ClosedD2 | ‖(x : Euc 2) - (C m).u j‖ ≤ (δ m).1 j}
        have hSj_cl : IsClosed S_j :=
          isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const
        have hSj_half : ∀ x ∈ S_j, ‖(x : Euc 2)‖ < 1 / 2 := fun x hx => by
          change ‖(x : Euc 2) - (C m).u j‖ ≤ (δ m).1 j at hx
          have htri := norm_add_le ((C m).u j) ((x : Euc 2) - (C m).u j)
          rw [add_sub_cancel] at htri; linarith [(C m).size_half (δ m) j, hx]
        have hcore : Disjoint ((Qv.Q.S.whitney m).core '' S_j)
            (Z_neck ∪ ⋃ r : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar r).collarMap) :=
          Disjoint.union_right
            (Set.disjoint_left.mpr (by
              rintro _ ⟨x, hx, rfl⟩ hz
              change ‖(x : Euc 2) - (C m).u j‖ ≤ (δ m).1 j at hx
              exact Set.disjoint_left.mp (hZ_W m) hz ⟨⟨x, rfl⟩, fun hq => by
                have hpc := (C m).private_hit_clear x hq j
                have hle := ((δ m).2 j).2
                linarith [hx, hpc, hle]⟩))
            (disjoint_iUnion_right.mpr fun r =>
              Set.disjoint_left.mpr (by rintro _ ⟨x, hx, rfl⟩ hc; exact close3_whitney_core_avoid_all_collars Qv m r (hSj_half x hx) hc))
        have hband : Disjoint ((Qv.Q.S.whitney m).framing ''
            {p : StandardHandle | p.1 ∈ S_j ∧ (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
            (Z_neck ∪ ⋃ r : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar r).collarMap) :=
          Set.disjoint_left.mpr fun _ ⟨p, ⟨hpS, hpH⟩, _⟩ _ => by linarith [hSj_half p.1 hpS]
        obtain ⟨aj, ρj, h1, h2, h3, h4, hAv⟩ :=
          close3_thin_subset_avoid_closed Qv.Q m hSj_cl (hZ_cl.union (close3_isClosed_all_collars Qv))
            hcore hband ham_lt
        exact ⟨aj, ρj, h1, h2, h3, h4, fun a ha1 ha2 ρ hρ1 hρ2 =>
          ⟨fun _ => hAv a ha1 ha2 ρ hρ1 hρ2, fun h => (ht h).elim⟩⟩
    choose aj ρj haj_gt haj_lt hρj0 hρj1 hAvJ using hPerJ
    -- Per-incoming-strip `i : Fin (n m)` (avoid `NeckBox ⟨m, i⟩` outside open strip & `r_H/2`):
    have hPerI (i : Fin (n m)) : ∃ (ai ρi : ℝ), a_m < ai ∧ ai < 1 / 2 ∧ 0 < ρi ∧ ρi ≤ 1 ∧
        ∀ (a : ℝ), ai ≤ a → a < 1 / 2 → ∀ (ρ : ℝ), 0 < ρ → ρ ≤ ρi →
          Disjoint (((Qv.Q.S.whitney m).extMap ∘ preparedThinMap ρ a) ''
            (handleToEuc4 '' {p : StandardHandle |
              p.1.1 ∉ Φ_s m i '' {s : Euc 2 | s 0 ∈ Set.Ioo (-(ε_s m)) (1 + ε_s m) ∧ |s 1| < ε_s m} ∧
              ((src ⟨m, i⟩).1 = m → r_H ⟨m, i⟩ / 2 ≤ ‖(p.1 : Euc 2) - (C (src ⟨m, i⟩).1).u (src ⟨m, i⟩).2‖)}))
            (NeckBox ⟨m, i⟩) := by
      let S_o : Set (Euc 2) :=
        Φ_s m i '' {s : Euc 2 | s 0 ∈ Set.Ioo (-(ε_s m)) (1 + ε_s m) ∧ |s 1| < ε_s m}
      have hSo_open : IsOpen S_o :=
        (Φ_s m i).isOpenMap _
          ((isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
           (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const))
      let S_i : Set ClosedD2 := {x : ClosedD2 | x.1 ∉ S_o ∧
        ((src ⟨m, i⟩).1 = m → r_H ⟨m, i⟩ / 2 ≤ ‖(x : Euc 2) - (C (src ⟨m, i⟩).1).u (src ⟨m, i⟩).2‖)}
      have hSi_cl : IsClosed S_i := by
        refine (hSo_open.isClosed_compl.preimage continuous_subtype_val).inter ?_
        by_cases hkm : (src ⟨m, i⟩).1 = m
        · have hset : (fun x : ClosedD2 => (src ⟨m, i⟩).1 = m →
              r_H ⟨m, i⟩ / 2 ≤ ‖(x : Euc 2) - (C (src ⟨m, i⟩).1).u (src ⟨m, i⟩).2‖) =
              {x : ClosedD2 | r_H ⟨m, i⟩ / 2 ≤ ‖(x : Euc 2) - (C (src ⟨m, i⟩).1).u (src ⟨m, i⟩).2‖} :=
            funext fun x => propext ⟨fun h => h hkm, fun h _ => h⟩
          rw [hset]
          exact isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm
        · have hset : (fun x : ClosedD2 => (src ⟨m, i⟩).1 = m →
              r_H ⟨m, i⟩ / 2 ≤ ‖(x : Euc 2) - (C (src ⟨m, i⟩).1).u (src ⟨m, i⟩).2‖) = Set.univ :=
            funext fun x => propext ⟨fun _ => trivial, fun _ h => (hkm h).elim⟩
          rw [hset]; exact isClosed_univ
      have hcore : Disjoint ((Qv.Q.S.whitney m).core '' S_i) (NeckBox ⟨m, i⟩) :=
        ((hBox_lOut ⟨m, i⟩).mono_left (hNB_sub_box ⟨m, i⟩)).symm
      have hband : Disjoint ((Qv.Q.S.whitney m).framing ''
          {p : StandardHandle | p.1 ∈ S_i ∧ (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) (NeckBox ⟨m, i⟩) :=
        (((hBox_col ⟨m, i⟩).mono_left (hNB_sub_box ⟨m, i⟩)).mono_right (subset_iUnion _ m)).symm.mono_left
          ((Set.image_mono fun _ h => h.2).trans (Qv.Q.protected_band_subset_collar m))
      exact close3_thin_subset_avoid_closed Qv.Q m hSi_cl (hNB_cpt ⟨m, i⟩).isClosed hcore hband ham_lt
    choose ai ρi hai_gt hai_lt hρi0 hρi1 hAvI using hPerI
    let aJ : ℝ := (Finset.univ : Finset (Fin (C m).g)).sup' ⟨⟨0, (C m).hg⟩, Finset.mem_univ _⟩ aj
    let ρJ : ℝ := (Finset.univ : Finset (Fin (C m).g)).inf' ⟨⟨0, (C m).hg⟩, Finset.mem_univ _⟩
      fun j => if ht : plan.isTubed ⟨m, j⟩ then min (ρj j) (ρ_neck_max (stripOf ⟨m, j⟩ ht)) else ρj j
    let aI : ℝ := if h : 0 < n m then
      (Finset.univ : Finset (Fin (n m))).sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ ai else a_m
    let ρI : ℝ := if h : 0 < n m then
      (Finset.univ : Finset (Fin (n m))).inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩
        (fun i => min (ρi i) (y_min ⟨m, i⟩ / 2)) else 1
    let a' := max aJ aI
    let ρ_ok := min ρ_m (min ρJ ρI)
    have haJ_ge : a_m < aJ := (haj_gt ⟨0, (C m).hg⟩).trans_le (Finset.le_sup' aj (Finset.mem_univ _))
    have haJ_lt : aJ < 1 / 2 := (Finset.sup'_lt_iff _).mpr fun j _ => haj_lt j
    have haI_lt : aI < 1 / 2 := by
      dsimp only [aI]; split_ifs with h
      · exact (Finset.sup'_lt_iff _).mpr fun i _ => hai_lt i
      · exact ham_lt
    have hρJ0 : 0 < ρJ := (Finset.lt_inf'_iff _).mpr fun j _ => by
      split_ifs with ht
      · exact lt_min (hρj0 j) (hρn0 _)
      · exact hρj0 j
    have hρI0 : 0 < ρI := by
      dsimp only [ρI]; split_ifs with h
      · exact (Finset.lt_inf'_iff _).mpr fun i _ => lt_min (hρi0 i) (half_pos (hymin0 _))
      · exact zero_lt_one
    have ha_ge_am : a_m ≤ a' := haJ_ge.le.trans (le_max_left _ _)
    have ha_gt_a0 : a₀ < a' := ham_gt.trans_le ha_ge_am
    have ha'_lt : a' < 1 / 2 := max_lt haJ_lt haI_lt
    have hρok_m : ρ_ok ≤ ρ_m := min_le_left _ _
    have hρok_j : ∀ j, ρ_ok ≤ ρj j := fun j => by
      have h1 : ρ_ok ≤ ρJ := (min_le_right _ _).trans (min_le_left _ _)
      have h2 := Finset.inf'_le (s := Finset.univ)
        (f := fun j => if ht : plan.isTubed ⟨m, j⟩ then min (ρj j) (ρ_neck_max (stripOf ⟨m, j⟩ ht)) else ρj j)
        (Finset.mem_univ j)
      split_ifs at h2 with ht
      · exact h1.trans (h2.trans (min_le_left _ _))
      · exact h1.trans h2
    have hρok_neck : ∀ j (ht : plan.isTubed ⟨m, j⟩), ρ_ok ≤ ρ_neck_max (stripOf ⟨m, j⟩ ht) := fun j ht => by
      have h1 : ρ_ok ≤ ρJ := (min_le_right _ _).trans (min_le_left _ _)
      have h2 := Finset.inf'_le (s := Finset.univ)
        (f := fun j => if ht : plan.isTubed ⟨m, j⟩ then min (ρj j) (ρ_neck_max (stripOf ⟨m, j⟩ ht)) else ρj j)
        (Finset.mem_univ j)
      rw [dite_eq_left ht] at h2; exact h1.trans (h2.trans (min_le_right _ _))
    have hρok_i : ∀ i : Fin (n m), ρ_ok ≤ ρi i ∧ ρ_ok ≤ y_min ⟨m, i⟩ / 2 := fun i => by
      have hpos : 0 < n m := Nat.pos_of_ne_zero (Fin.pos i).ne'
      have h1 : ρ_ok ≤ ρI := (min_le_right _ _).trans (min_le_right _ _)
      dsimp only [ρI] at h1; rw [dite_eq_left hpos] at h1
      have h2 := Finset.inf'_le (s := Finset.univ) (f := fun i => min (ρi i) (y_min ⟨m, i⟩ / 2)) (Finset.mem_univ i)
      exact ⟨h1.trans (h2.trans (min_le_left _ _)), h1.trans (h2.trans (min_le_right _ _))⟩
    have ha_ge_i : ∀ i : Fin (n m), ai i ≤ a' := fun i => by
      have hpos : 0 < n m := Nat.pos_of_ne_zero (Fin.pos i).ne'
      exact ((by dsimp only [aI]; rw [dite_eq_left hpos]; exact Finset.le_sup' ai (Finset.mem_univ i)) : ai i ≤ aI).trans
        (le_max_right _ _)
    refine ⟨a', ρ_ok, ha0_ge.trans_lt ha_gt_a0, ha'_lt,
      lt_min hρm0 (lt_min hρJ0 hρI0), hρok_m.trans hρm1,
      fun j => (ha0_d j).trans ha_gt_a0,
      fun i x hx => (ha0_K i x hx).trans ha_gt_a0,
      fun j ht => (ha0_rH j ht).trans ha_gt_a0,
      hρok_neck, fun i => (hρok_i i).2.trans_lt (half_lt_self (hymin0 _)),
      fun ρ hρ0 hρle => ?_⟩
    have hMD := hMain a' ha_ge_am ha'_lt ρ hρ0 (hρle.trans hρok_m)
    refine ⟨Set.disjoint_compl_right_iff_subset.mp
        (hMD.mono_right (subset_union_left.trans subset_union_left)),
      hMD.mono_right (subset_union_right.trans subset_union_left),
      fun j hnt => ((hAvJ j a' ((Finset.le_sup' aj (Finset.mem_univ j)).trans (le_max_left _ _))
        ha'_lt ρ hρ0 (hρle.trans (hρok_j j))).1 hnt).mono_right subset_union_left,
      fun j hnt => ((hAvJ j a' ((Finset.le_sup' aj (Finset.mem_univ j)).trans (le_max_left _ _))
        ha'_lt ρ hρ0 (hρle.trans (hρok_j j))).1 hnt).mono_right subset_union_right,
      fun q h1 h2 => hMD.mono_right ((subset_iUnion (fun q : {q : StripIdx // q.1 ≠ m ∧ (src q).1 ≠ m} =>
        NeckBox q.1) ⟨q, h1, h2⟩).trans subset_union_right),
      fun j ht hqm => (hAvJ j a' ((Finset.le_sup' aj (Finset.mem_univ j)).trans (le_max_left _ _))
        ha'_lt ρ hρ0 (hρle.trans (hρok_j j))).2 ht hqm,
      fun i => hAvI i a' (ha_ge_i i) ha'_lt ρ hρ0 (hρle.trans (hρok_i i).1)⟩
  choose a' ρ_ok ha'_lo ha'_hi hρok0 hρok1 ha'_d ha'_K ha'_rH hρok_neck hρok_ymin hClear using hBaseParams
  -- Also ensure `F_k` is regular & injective on an open neighborhood `V_kept k` of `S_kept k`:
  have hInjEx (k : Qv.Q.S.κ) := close3_kept_handle_inj_and_regular Qv k (hSkept_cl k)
    (fun x hx y hy heq => congrArg Prod.snd (hSkept_pw_inj k k x y hx hy heq))
    (ha'_lo k) (ha'_hi k)
  choose ρ_inj hρi0 hρi1 hInjOpen using hInjEx
  let R_fin (k : Qv.Q.S.κ) : ℝ := min (ρ_ok k) (ρ_inj k)
  have hRfin0 (k : Qv.Q.S.κ) : 0 < R_fin k := lt_min (hρok0 k) (hρi0 k)
  let base' (k : Qv.Q.S.κ) :=
    (C k).baseFamilyBoundedAt_v3 (δ k) (a' k) (ha'_lo k).le (ha'_hi k) (R_fin k) (hRfin0 k)
  let B : P1ASeparatedBaseFamilies_piece Qv.Q C δ := {
    a := a'
    a_room := fun k => ⟨ha'_lo k, ha'_hi k⟩
    base := fun k => (base' k).1
    N := N_base
    N_compact := hNb_cpt
    N_separated := hNb_pw
    N_lf := hNb_lf
    N_clear := hNb_clear
    N_small := hNb_small
    base_sub := fun k ρ => by
      have hle : ρ.1 ≤ ρ_ok k := (ρ.2.2.trans (base' k).2).trans (min_le_left _ _)
      refine Subset.trans ?_ (hClear k ρ.1 ρ.2.1 hle).1
      exact Set.image_mono (Set.image_mono fun p (hp : ∀ j : Fin (C k).g, (δ k).1 j ≤ ‖(p.1 : Euc 2) - (C k).u j‖) j _ => hp j) }
  let ρ (k : Qv.Q.S.κ) : (B.base k).Thinning := ⟨(B.base k).ρmax, (B.base k).ρmax_pos, le_rfl⟩
  have hρ_le_ok (k : Qv.Q.S.κ) : (ρ k).1 ≤ ρ_ok k := (base' k).2.trans (min_le_left _ _)
  have hρ_le_inj (k : Qv.Q.S.κ) : (ρ k).1 ≤ ρ_inj k := (base' k).2.trans (min_le_right _ _)
  have hClear_k (k : Qv.Q.S.κ) := hClear k (ρ k).1 (ρ k).2.1 (hρ_le_ok k)
  choose V_k hVk_open hVk_sub hFk_cd hFk_bij hVk_inj using fun k =>
    hInjOpen k (ρ k).1 (ρ k).2.1 (hρ_le_inj k)
  -- Step 10: Instantiate `Close3GluedNeckTorus` for every `q : StripIdx` and `SwarmLocalPunctureFill` for every kept `(k, j)`!
  have hρ_le_neck (q : StripIdx) : (ρ (src q).1).1 ≤ ρ_neck_max q := by
    have h := (hρ_le_ok (src q).1).trans (hρok_neck (src q).1 (src q).2 (hsrc_tubed q))
    rwa [hstripOf_uniq q (hsrc_tubed q)] at h
  let G_q (q : StripIdx) :=
    Classical.choice (hGluedFam q (ρ (src q).1).1 (ρ (src q).1).2.1 (hρ_le_neck q))
  have hKeptBall_sub_Skept (k : Qv.Q.S.κ) (j : Fin (C k).g) (hnt : ¬ plan.isTubed ⟨k, j⟩) :
      {p : StandardHandle | ‖(p.1 : Euc 2) - (C k).u j‖ ≤ (δ k).1 j} ⊆
        {p : StandardHandle | p.1 ∈ S_kept k} := fun p hp l hl => by
    change ‖(p.1 : Euc 2) - (C k).u j‖ ≤ (δ k).1 j at hp
    have hlj : l ≠ j := fun h => hnt (h ▸ hl)
    have hgap := (C k).size_gap (δ k) hlj; dsimp only at hgap
    have htri := norm_sub_le ((p.1 : Euc 2) - (C k).u l) ((p.1 : Euc 2) - (C k).u j)
    rw [show ((p.1 : Euc 2) - (C k).u l) - ((p.1 : Euc 2) - (C k).u j) = (C k).u j - (C k).u l by abel,
      norm_sub_rev ((C k).u j) ((C k).u l)] at htri
    linarith [hp]
  let L_fill (k : Qv.Q.S.κ) (j : Fin (C k).g) (hnt : ¬ plan.isTubed ⟨k, j⟩) :
      SwarmLocalPunctureFill (stage3WhitneyObstacle P Qv.Q.S.F') ((B.base k).F (ρ k))
        (V_k k) ((C k).u j) ((δ k).1 j) ((C k).size_pos (δ k) j) ((C k).size_in (δ k) j) :=
    Classical.choice (exists_swarm_local_puncture_fill (hVk_open k) (hFk_cd k) (hFk_bij k) (hVk_inj k)
      ((C k).size_pos (δ k) j) ((C k).size_in (δ k) j)
      ((Set.image_mono (hKeptBall_sub_Skept k j hnt)).trans (hVk_sub k))
      ((hNb_clear k).mono_left (((Set.image_mono (Set.image_mono (hKeptBall_sub_Skept k j hnt))).trans
        (hClear_k k).1).trans interior_subset)))
  -- Key master disjointness: `G_q q` vs `G_q q'` (`q ≠ q'`):
  have hGq_pw : Pairwise fun q₁ q₂ : StripIdx =>
      Disjoint ((G_q q₁).torusMap '' modelPuncturedTorus4D)
               ((G_q q₂).torusMap '' modelPuncturedTorus4D) := by
    intro q₁ q₂ hne
    rw [Set.disjoint_left]
    rintro y ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
    have hρsm1 : (ρ (src q₁).1).1 ≤ r_sm q₁ := (hρ_le_neck q₁).trans (hρn_sm q₁)
    have hρsm2 : (ρ (src q₂).1).1 ≤ r_sm q₂ := (hρ_le_neck q₂).trans (hρn_sm q₂)
    have hcase (q : StripIdx) (z : Euc4) (hz : z ∈ modelPuncturedTorus4D)
        (hρsm : (ρ (src q).1).1 ≤ r_sm q) :
        ((G_q q).torusMap z ∈ interior (N_strip q) ∧ (G_q q).torusMap z ∉ Z_far_all) ∨
        ((G_q q).torusMap z ∈ interior (N_strip q) ∧
          (G_q q).torusMap z ∈ (T0 q).torusMap '' swarmFullThickTorus4D) ∨
        ((G_q q).torusMap z ∈ T_far q ∧
          (G_q q).torusMap z ∈ (T0 q).torusMap '' swarmFullThickTorus4D) := by
      rcases (G_q q).himage_cases z hz with ⟨_, _, _, p, hp, _, hpeq⟩ | ⟨w_t, hw, hnw, hweq⟩
      · left; rw [hpeq]
        exact ⟨hBox_Ns q ⟨p, hp, rfl⟩, Set.disjoint_left.mp (hBox_far q) ⟨p, hp, rfl⟩⟩
      · have hinT0 : (G_q q).torusMap z ∈ (T0 q).torusMap '' swarmFullThickTorus4D := by
          rw [hweq]
          have hsub : (swarmLiftParTorus Qv hLift q.1 (sgn_q q) (hα16 q.1 q.2) (hw_pos q.1) (hw32 q.1 q.2)).torusMap ''
              (swarmFullThickTorus4D \ close3ChordBall (r_punc q)) ⊆
              (T0 q).torusMap '' swarmFullThickTorus4D := by
            change T_rp q ⊆ _; rw [hTrp_eq_T0 q]; exact Set.image_mono Set.sdiff_subset
          exact hsub ⟨w_t, hw, rfl⟩
        by_cases hwb : w_t ∈ close3ChordBall (r_sm q)
        · right; left; refine ⟨?_, hinT0⟩; rw [hweq]
          exact hrsm_in q (sgn_q q) w_t hwb ((hnw ⟨hwb.1, hwb.2.trans (hrsm_lt q)⟩).trans hρsm)
        · right; right; refine ⟨?_, hinT0⟩; rw [hweq]
          have heq_far : (swarmLiftParTorus Qv hLift q.1 (sgn_q q) (hα16 q.1 q.2) (hw_pos q.1) (hw32 q.1 q.2)).torusMap ''
              (swarmFullThickTorus4D \ close3ChordBall (r_sm q)) = T_far q := by
            have h1 : (swarmLiftParTorus Qv hLift q.1 (sgn_q q) (hα16 q.1 q.2) (hw_pos q.1) (hw32 q.1 q.2)).torusMap =
                (Qv.Q.cornerChart q.1).chart.scaledEmbed ∘ swarmParTorusMap (sgn_q q) (α q.1 q.2) (w q.1) :=
              funext (swarmLiftParTorus Qv hLift q.1 (sgn_q q) (hα16 q.1 q.2) (hw_pos q.1) (hw32 q.1 q.2)).torusMap_eq
            have h2 : (T0 q).torusMap =
                (Qv.Q.cornerChart q.1).chart.scaledEmbed ∘ swarmParTorusMap false (α q.1 q.2) (w q.1) :=
              funext (T0 q).torusMap_eq
            dsimp only [T_far]; rw [h1, Set.image_comp, swarmParTorusMap_far_image_eq, ← Set.image_comp, ← h2]
          rw [← heq_far]; exact ⟨w_t, ⟨hw.1, hwb⟩, rfl⟩
    rcases hcase q₁ z₁ hz₁ hρsm1 with ⟨hN1, hnf1⟩ | ⟨hN1, hT1⟩ | ⟨hF1, hT1⟩ <;>
    rcases hcase q₂ z₂ hz₂ hρsm2 with ⟨hN2, hnf2⟩ | ⟨hN2, hT2⟩ | ⟨hF2, hT2⟩
    · exact Set.disjoint_left.mp (hNs_pw hne) (interior_subset hN1) (interior_subset (heq ▸ hN2))
    · exact Set.disjoint_left.mp (hNs_pw hne) (interior_subset hN1) (interior_subset (heq ▸ hN2))
    · exact hnf1 (mem_iUnion.mpr ⟨q₂, heq ▸ hF2⟩)
    · exact Set.disjoint_left.mp (hNs_pw hne) (interior_subset hN1) (interior_subset (heq ▸ hN2))
    · exact Set.disjoint_left.mp (hT0_pw hne) hT1 (heq ▸ hT2)
    · exact Set.disjoint_left.mp (hT0_pw hne) hT1 (heq ▸ hT2)
    · exact hnf2 (heq.symm ▸ mem_iUnion.mpr ⟨q₁, hF1⟩)
    · exact Set.disjoint_left.mp (hT0_pw hne) hT1 (heq ▸ hT2)
    · exact Set.disjoint_left.mp (hT0_pw hne) hT1 (heq ▸ hT2)
  -- Key master disjointness: `G_q q` vs `F_m '' S_kept m` (only hits at exact seam when `m = (src q).1`!):
  have hGq_inter_kept (q : StripIdx) (m : Qv.Q.S.κ) (p : StandardHandle) (hp : p.1 ∈ S_kept m)
      (z : Euc4) (hz : z ∈ modelPuncturedTorus4D)
      (heq : (B.base m).F (ρ m) (handleToEuc4 p) = (G_q q).torusMap z) :
      (src q).1 = m ∧ ∃ p' : StandardHandle,
        ‖(p'.1 : Euc 2) - (C (src q).1).u (src q).2‖ = (δ (src q).1).1 (src q).2 ∧
        (G_q q).torusMap z = (B.base (src q).1).F (ρ (src q).1) (handleToEuc4 p') := by
    rcases (G_q q).himage_cases z hz with ⟨hcd, hq_lo, hq_hi, p_b, hpb, hpy, hzeq⟩ | ⟨w, hw, _, hweq⟩
    · have hNB_mem : (G_q q).torusMap z ∈ NeckBox q := ⟨p_b, ⟨hpb, hpy⟩, hzeq.symm⟩
      -- Case `(src q).1 = m` and `‖p.1 - u_ja‖ ≤ r_H q / 2`:
      by_cases hnear : ∃ hsm : (src q).1 = m,
          ‖(p.1 : Euc 2) - (C (src q).1).u (src q).2‖ ≤ r_H q / 2
      · obtain ⟨hsm, hpn⟩ := hnear
        refine ⟨hsm, ?_⟩
        rcases eq_or_lt_of_le hq_lo with hq14 | hq_gt
        · obtain ⟨u, v, hun, hvn, hbd⟩ := (G_q q).hbdry_eq_start z hz hcd hq14.symm
          have hmem_d : ‖(C (src q).1).u (src q).2 + r_punc q • u‖ ≤ 1 := by
            calc ‖(C (src q).1).u (src q).2 + r_punc q • u‖
                ≤ ‖(C (src q).1).u (src q).2‖ + ‖r_punc q • u‖ := norm_add_le _ _
              _ = ‖(C (src q).1).u (src q).2‖ + r_punc q := by
                  rw [norm_smul, Real.norm_of_nonneg (hrp0 q).le, hun, mul_one]
              _ ≤ 1 := by
                  have hsin := (C (src q).1).size_in (δ (src q).1) (src q).2
                  rw [hδ_tubed q] at hsin; exact hsin.le
          let p' : StandardHandle :=
            (⟨(C (src q).1).u (src q).2 + r_punc q • u, mem_closedBall_zero_iff.mpr hmem_d⟩,
             ⟨v, mem_closedBall_zero_iff.mpr hvn⟩)
          refine ⟨p', ?_, ?_⟩
          · change ‖(C (src q).1).u (src q).2 + r_punc q • u - (C (src q).1).u (src q).2‖ = _
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hrp0 q).le, hun, mul_one, hδ_tubed q]
          · rw [hbd]
            change (Qv.Q.S.whitney (src q).1).extMap _ =
              (Qv.Q.S.whitney (src q).1).extMap (preparedThinMap (ρ (src q).1).1 (a' (src q).1) _)
            congr 1
            have hle_a : ‖(C (src q).1).u (src q).2 + r_punc q • u‖ ≤ a' (src q).1 := by
              have h1 := ha'_d (src q).1 (src q).2; rw [hδ_tubed q] at h1
              calc ‖(C (src q).1).u (src q).2 + r_punc q • u‖
                  ≤ ‖(C (src q).1).u (src q).2‖ + r_punc q := by
                    calc _ ≤ ‖(C (src q).1).u (src q).2‖ + ‖r_punc q • u‖ := norm_add_le _ _
                      _ = _ := by rw [norm_smul, Real.norm_of_nonneg (hrp0 q).le, hun, mul_one]
                _ ≤ a' (src q).1 := h1.le
            exact (s1_preparedThinMap_const_rho (ha'_hi (src q).1) hle_a).symm
        · exfalso
          subst hsm
          have hge_rp : r_punc q ≤ ‖(p.1 : Euc 2) - (C (src q).1).u (src q).2‖ := by
            rw [← hδ_tubed q]; exact hp (src q).2 (hsrc_tubed q)
          have hle_a : ‖(p.1 : Euc 2)‖ ≤ a' (src q).1 := by
            have h1 := ha'_rH (src q).1 (src q).2 (hsrc_tubed q)
            rw [hstripOf_uniq q (hsrc_tubed q)] at h1
            have htri := norm_add_le ((C (src q).1).u (src q).2) ((p.1 : Euc 2) - (C (src q).1).u (src q).2)
            rw [add_sub_cancel] at htri; linarith
          have hFp : (B.base (src q).1).F (ρ (src q).1) (handleToEuc4 p) =
              (Qv.Q.S.whitney (src q).1).extMap (euc2ProdToEuc4
                ((C (src q).1).u (src q).2 + ((p.1 : Euc 2) - (C (src q).1).u (src q).2),
                 (ρ (src q).1).1 • p.2.1)) := by
            rw [add_sub_cancel]
            change (Qv.Q.S.whitney (src q).1).extMap (preparedThinMap _ _ (handleToEuc4 p)) = _
            congr 1; exact s1_preparedThinMap_const_rho (ha'_hi (src q).1) hle_a
          exact (G_q q).hneck_disj_start_near z hz hcd hq_gt hq_hi
            ((p.1 : Euc 2) - (C (src q).1).u (src q).2) ((ρ (src q).1).1 • p.2.1)
            hge_rp hpn
            (by rw [norm_smul, Real.norm_of_nonneg (ρ (src q).1).2.1.le]
                exact mul_le_of_le_one_right (ρ (src q).1).2.1.le (mem_closedBall_zero_iff.mp p.2.2))
            (heq.symm.trans hFp)
      · exfalso
        push Not at hnear
        by_cases hqm : q.1 = m
        · cases q with | mk l i =>
          dsimp only at hqm; subst hqm
          let S_o : Set (Euc 2) :=
            Φ_s l i '' {s : Euc 2 | s 0 ∈ Set.Ioo (-(ε_s l)) (1 + ε_s l) ∧ |s 1| < ε_s l}
          by_cases hpo : p.1.1 ∈ S_o
          · rcases hpo with ⟨s, hs, hse⟩
            have hpK : p.1.1 ∈ K_s l i :=
              hse ▸ hKs_strip l i s ⟨hs.1.1.le, hs.1.2.le⟩ hs.2.le
            have hle_a : ‖(p.1 : Euc 2)‖ ≤ a' l := (ha'_K l i p.1.1 hpK).le
            let z_p : Euc4 := euc2ProdToEuc4 ((ρ l).1 • p.2.1, s)
            have hzp_n : ‖euc4FstCLM z_p‖ < y_min ⟨l, i⟩ := by
              have hzp1 : euc4FstCLM z_p = (ρ l).1 • p.2.1 := by simp [z_p, euc4FstCLM]
              rw [hzp1, norm_smul, Real.norm_of_nonneg (ρ l).2.1.le]
              calc (ρ l).1 * ‖p.2.1‖ ≤ (ρ l).1 :=
                    mul_le_of_le_one_right (ρ l).2.1.le (mem_closedBall_zero_iff.mp p.2.2)
                _ ≤ ρ_ok l := hρ_le_ok l
                _ < y_min ⟨l, i⟩ := hρok_ymin l i
            have hzp_U : z_p ∈ {z : Euc4 | ‖euc4FstCLM z‖ < R_Ψ ⟨l, i⟩ ∧
                (euc4SndCLM z) 0 ∈ Set.Ioo (-(ε_s l)) (1 + ε_s l) ∧ |(euc4SndCLM z) 1| < ε_s l} :=
              ⟨hzp_n.trans_le (hymin_RΨ ⟨l, i⟩), by simpa [euc4SndCLM, z_p] using hs.1,
               by simpa [euc4SndCLM, z_p] using hs.2⟩
            have hpb_U : p_b ∈ {z : Euc4 | ‖euc4FstCLM z‖ < R_Ψ ⟨l, i⟩ ∧
                (euc4SndCLM z) 0 ∈ Set.Ioo (-(ε_s l)) (1 + ε_s l) ∧ |(euc4SndCLM z) 1| < ε_s l} := by
              have hpb1 : ‖euc4FstCLM p_b‖ ≤ R_cap ⟨l, i⟩ := hpb.1
              have hpb0 : -(ε_cap ⟨l, i⟩) ≤ (euc4SndCLM p_b) 0 ∧ (euc4SndCLM p_b) 0 ≤ 1 + ε_cap ⟨l, i⟩ := hpb.2.1
              have hpb2 : |(euc4SndCLM p_b) 1| ≤ ε_cap ⟨l, i⟩ := hpb.2.2
              exact ⟨hpb1.trans_lt (hRc_lt ⟨l, i⟩),
                ⟨by linarith [hpb0.1, hεc_lt ⟨l, i⟩], by linarith [hpb0.2, hεc_lt ⟨l, i⟩]⟩,
                hpb2.trans_lt (hεc_lt ⟨l, i⟩)⟩
            have hΨ_eq : Ψ_q ⟨l, i⟩ z_p = Ψ_q ⟨l, i⟩ p_b := by
              have hzeq' : Ψ_q ⟨l, i⟩ p_b = (G_q ⟨l, i⟩).torusMap z := hzeq.symm
              rw [hzeq', ← heq]
              have hLHS : Ψ_q ⟨l, i⟩ z_p = (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (Φ_s l i s, (ρ l).1 • p.2.1)) := by
                simp only [Ψ_q, z_p, euc4SndCLM, euc4FstCLM, ContinuousLinearMap.coe_mk',
                  LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
              rw [hLHS, hse]
              change (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (p.1.1, (ρ l).1 • p.2.1)) =
                (Qv.Q.S.whitney l).extMap (preparedThinMap (ρ l).1 (a' l) (handleToEuc4 p))
              congr 1
              exact (s1_preparedThinMap_const_rho (ha'_hi l) hle_a).symm
            have hpeq := hΨ_inj ⟨l, i⟩ hzp_U hpb_U hΨ_eq
            rw [hpeq] at hzp_n
            have hpy' : y_min ⟨l, i⟩ ≤ ‖euc4FstCLM p_b‖ := hpy
            linarith
          · exact Set.disjoint_left.mp ((hClear_k l).2.2.2.2.2.2 i)
              ⟨handleToEuc4 p, ⟨p, ⟨hpo, fun hsm => (hnear hsm).le⟩, rfl⟩, rfl⟩
              (show (B.base l).F (ρ l) (handleToEuc4 p) ∈ NeckBox ⟨l, i⟩ from heq.symm ▸ hNB_mem)
        · by_cases hsm : (src q).1 = m
          · have hgt := (hnear hsm).le
            have h := (hClear_k m).2.2.2.2.2.1 (hsm ▸ (src q).2) (by
              have : (⟨m, hsm ▸ (src q).2⟩ : Idx) = src q :=
                Sigma.ext hsm.symm (s1_eqRec_heq (P := fun x => Fin (C x).g) hsm _)
              rw [this]; exact hsrc_tubed q)
            have hsq : stripOf ⟨m, hsm ▸ (src q).2⟩ (by
                have : (⟨m, hsm ▸ (src q).2⟩ : Idx) = src q :=
                  Sigma.ext hsm.symm (s1_eqRec_heq (P := fun x => Fin (C x).g) hsm _)
                rw [this]; exact hsrc_tubed q) = q := by
              subst hsm; exact hstripOf_uniq q (hsrc_tubed q)
            have hd := h (by rwa [hsq])
            rw [hsq] at hd
            exact Set.disjoint_left.mp hd
              ⟨handleToEuc4 p, ⟨p, by subst hsm; exact hgt, rfl⟩, rfl⟩
              (show (B.base m).F (ρ m) (handleToEuc4 p) ∈ NeckBox q from heq.symm ▸ hNB_mem)
          · exact Set.disjoint_left.mp ((hClear_k m).2.2.2.2.1 q hqm hsm)
              ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩
              (show (B.base m).F (ρ m) (handleToEuc4 p) ∈ NeckBox q from heq.symm ▸ hNB_mem)
    · exact (Set.disjoint_left.mp (hClear_k m).2.1
        ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩
        (Or.inl (mem_iUnion.mpr ⟨q, ⟨w, hw, (heq.trans hweq).symm⟩⟩))).elim
  -- Helper: `G_q q` avoids `Z_neck`? Only `NeckBox q` does; `G_q q` avoids ALL collars and obstacleW!
  have hGq_col (q : StripIdx) (m : Qv.Q.S.κ) :
      Disjoint ((G_q q).torusMap '' modelPuncturedTorus4D)
        (Set.range (Qv.Q.S.outerCollar m).collarMap) :=
    Set.disjoint_left.mpr (by
      rintro _ ⟨z, hz, rfl⟩ hc
      rcases (G_q q).himage_subset ⟨z, hz, rfl⟩ with hN | hT
      · exact Set.disjoint_left.mp (hBox_col q) (hNB_sub_box q hN) (mem_iUnion.mpr ⟨m, hc⟩)
      · exact Set.disjoint_left.mp
          ((swarmLiftParTorus Qv hLift q.1 (sgn_q q) _ _ _).disjoint_collars m)
          (Set.image_mono Set.sdiff_subset hT) hc)
  have hGq_K (q : StripIdx) :
      Disjoint ((G_q q).torusMap '' modelPuncturedTorus4D) (stage3WhitneyObstacle P Qv.Q.S.F') :=
    Set.disjoint_left.mpr (by
      rintro _ ⟨z, hz, rfl⟩ hk
      rcases (G_q q).himage_subset ⟨z, hz, rfl⟩ with hN | hT
      · exact Set.disjoint_left.mp (hBox_K q) (hNB_sub_box q hN) hk
      · exact Set.disjoint_left.mp
          ((swarmLiftParTorus Qv hLift q.1 (sgn_q q) _ _ _).disjoint_obstacle)
          (Set.image_mono Set.sdiff_subset hT) hk)
  have hGq_small (q : StripIdx) :
      HasControlDiameter r (stage4LoopFillRadius_A3 η)
        ((G_q q).torusMap '' modelPuncturedTorus4D) :=
    (hOsm_small q).mono (by
      rintro _ ⟨z, hz, rfl⟩
      rcases (G_q q).himage_subset ⟨z, hz, rfl⟩ with hN | hT
      · exact Or.inl (hBox_Osm q (hNB_sub_box q hN))
      · right
        have hsub : T_rp q ⊆ (T0 q).torusMap '' swarmFullThickTorus4D := by
          rw [hTrp_eq_T0 q]; exact Set.image_mono Set.sdiff_subset
        exact hsub hT)
  -- Kept puncture ball disjointness from `G_q q` (for ANY `m`, ANY kept `j`, ANY `q`):
  have hKeptBall_disj_Gq (m : Qv.Q.S.κ) (j : Fin (C m).g) (hnt : ¬ plan.isTubed ⟨m, j⟩)
      (q : StripIdx) :
      Disjoint
        ((B.base m).F (ρ m) '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - (C m).u j‖ ≤ (δ m).1 j}))
        ((G_q q).torusMap '' modelPuncturedTorus4D) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨z, hz, heq⟩
    obtain ⟨hsm, p', hp', hzeq⟩ := hGq_inter_kept q m p (hKeptBall_sub_Skept m j hnt hp) z hz heq.symm
    subst hsm
    have hp'_kept : p'.1 ∈ S_kept (src q).1 := fun l _ => by
      by_cases hl : l = (src q).2
      · rw [hl]; exact hp'.ge
      · have hgap := (C (src q).1).size_gap (δ (src q).1) hl
        have htri := norm_sub_le ((p'.1 : Euc 2) - (C (src q).1).u l)
          ((p'.1 : Euc 2) - (C (src q).1).u (src q).2)
        rw [show ((p'.1 : Euc 2) - (C (src q).1).u l) -
            ((p'.1 : Euc 2) - (C (src q).1).u (src q).2) =
            (C (src q).1).u (src q).2 - (C (src q).1).u l by abel,
          norm_sub_rev ((C (src q).1).u (src q).2) ((C (src q).1).u l)] at htri
        linarith [hp']
    have hpeq : p = p' := isEmbedding_handleToEuc4.injective
      (hVk_inj (src q).1 (hVk_sub _ ⟨p, hKeptBall_sub_Skept _ j hnt hp, rfl⟩)
        (hVk_sub _ ⟨p', hp'_kept, rfl⟩) (heq.symm.trans hzeq))
    subst hpeq
    have hne : j ≠ (src q).2 := fun h => hnt (h ▸ hsrc_tubed q)
    change ‖(p.1 : Euc 2) - (C (src q).1).u j‖ ≤ (δ (src q).1).1 j at hp
    have hgap := (C (src q).1).size_gap (δ (src q).1) hne; dsimp only at hgap
    have htri := norm_sub_le ((p.1 : Euc 2) - (C (src q).1).u j)
      ((p.1 : Euc 2) - (C (src q).1).u (src q).2)
    rw [show ((p.1 : Euc 2) - (C (src q).1).u j) -
        ((p.1 : Euc 2) - (C (src q).1).u (src q).2) =
        (C (src q).1).u (src q).2 - (C (src q).1).u j by abel,
      norm_sub_rev ((C (src q).1).u (src q).2) ((C (src q).1).u j)] at htri
    linarith [hp, hp']
  have hKeptBall_pw_same (k : Qv.Q.S.κ) (i j : Fin (C k).g) (hij : i ≠ j)
      (hi : ¬ plan.isTubed ⟨k, i⟩) (hj : ¬ plan.isTubed ⟨k, j⟩) :
      Disjoint
        ((B.base k).F (ρ k) '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - (C k).u i‖ ≤ (δ k).1 i}))
        ((B.base k).F (ρ k) '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - (C k).u j‖ ≤ (δ k).1 j})) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨_, ⟨q, hq, rfl⟩, heq⟩
    have hpq := isEmbedding_handleToEuc4.injective
      (hVk_inj k (hVk_sub k ⟨p, hKeptBall_sub_Skept k i hi hp, rfl⟩)
        (hVk_sub k ⟨q, hKeptBall_sub_Skept k j hj hq, rfl⟩) heq.symm)
    subst hpq
    change ‖(p.1 : Euc 2) - (C k).u i‖ ≤ (δ k).1 i at hp
    change ‖(p.1 : Euc 2) - (C k).u j‖ ≤ (δ k).1 j at hq
    have hgap := (C k).size_gap (δ k) hij; dsimp only at hgap
    have htri := norm_sub_le ((p.1 : Euc 2) - (C k).u i) ((p.1 : Euc 2) - (C k).u j)
    rw [show ((p.1 : Euc 2) - (C k).u i) - ((p.1 : Euc 2) - (C k).u j) = (C k).u j - (C k).u i by abel,
      norm_sub_rev ((C k).u j) ((C k).u i)] at htri
    linarith [hp, hq]
  -- Step 11: Assemble `t k : P1ATorusChartPieces_piece (C k) (δ k) ((B.base k).F (ρ k))`!
  let t (k : Qv.Q.S.κ) : P1ATorusChartPieces_piece (C k) (δ k) ((B.base k).F (ρ k)) := {
    torusMap := fun j =>
      if ht : plan.isTubed ⟨k, j⟩ then (G_q (stripOf ⟨k, j⟩ ht)).torusMap
      else (L_fill k j ht).torusMap
    torusOpenDom := fun j =>
      if ht : plan.isTubed ⟨k, j⟩ then (G_q (stripOf ⟨k, j⟩ ht)).torusOpenDom
      else (L_fill k j ht).torusOpenDom
    htor_open := fun j => by
      by_cases ht : plan.isTubed ⟨k, j⟩
      · rw [dite_eq_left ht]; exact (G_q _).htor_open
      · rw [dite_eq_right ht]; exact (L_fill k j ht).htor_open
    htor_cd := fun j => by
      by_cases ht : plan.isTubed ⟨k, j⟩
      · rw [dite_eq_left ht, dite_eq_left ht]; exact (G_q _).htor_cd
      · rw [dite_eq_right ht, dite_eq_right ht]; exact (L_fill k j ht).htor_cd
    htor_bij := fun j => by
      by_cases ht : plan.isTubed ⟨k, j⟩
      · rw [dite_eq_left ht, dite_eq_left ht]; exact (G_q _).htor_bij
      · rw [dite_eq_right ht, dite_eq_right ht]; exact (L_fill k j ht).htor_bij
    htor_dom := fun j => by
      by_cases ht : plan.isTubed ⟨k, j⟩
      · rw [dite_eq_left ht]; exact (G_q _).htor_dom
      · rw [dite_eq_right ht]; exact (L_fill k j ht).htor_dom
    htor_inj := fun j => by
      by_cases ht : plan.isTubed ⟨k, j⟩
      · rw [dite_eq_left ht]; exact (G_q _).htor_inj
      · rw [dite_eq_right ht]; exact (L_fill k j ht).htor_inj
    htor_pw := fun i j hij => by
      change Disjoint
        ((if ht : plan.isTubed ⟨k, i⟩ then (G_q (stripOf ⟨k, i⟩ ht)).torusMap else (L_fill k i ht).torusMap) ''
          modelPuncturedTorus4D)
        ((if ht : plan.isTubed ⟨k, j⟩ then (G_q (stripOf ⟨k, j⟩ ht)).torusMap else (L_fill k j ht).torusMap) ''
          modelPuncturedTorus4D)
      by_cases hi : plan.isTubed ⟨k, i⟩ <;> by_cases hj : plan.isTubed ⟨k, j⟩
      · rw [dite_eq_left hi, dite_eq_left hj]
        exact hGq_pw fun h => hij (eq_of_heq (Sigma.mk.inj
          ((hsrc_stripOf ⟨k, i⟩ hi).symm.trans ((congrArg src h).trans (hsrc_stripOf ⟨k, j⟩ hj)))).2)
      · rw [dite_eq_left hi, dite_eq_right hj]
        exact (hKeptBall_disj_Gq k j hj (stripOf ⟨k, i⟩ hi)).symm.mono_right (L_fill k j hj).htor_sub
      · rw [dite_eq_right hi, dite_eq_left hj]
        exact (hKeptBall_disj_Gq k i hi (stripOf ⟨k, j⟩ hj)).mono_left (L_fill k i hi).htor_sub
      · rw [dite_eq_right hi, dite_eq_right hj]
        exact (hKeptBall_pw_same k i j hij hi hj).mono (L_fill k i hi).htor_sub (L_fill k j hj).htor_sub
    htor_K := fun j => by
      by_cases ht : plan.isTubed ⟨k, j⟩
      · rw [dite_eq_left ht]; exact hGq_K _
      · rw [dite_eq_right ht]; exact (L_fill k j ht).htor_K
    seamParam := fun j =>
      if ht : plan.isTubed ⟨k, j⟩ then (G_q (stripOf ⟨k, j⟩ ht)).seamParam
      else (L_fill k j ht).seamParam
    hseam_glue := fun j p => by
      by_cases ht : plan.isTubed ⟨k, j⟩
      · rw [dite_eq_left ht, dite_eq_left ht]
        let q := stripOf ⟨k, j⟩ ht
        have hsq : src q = ⟨k, j⟩ := hsrc_stripOf ⟨k, j⟩ ht
        have hle_a : ‖(C k).u j + (δ k).1 j • (p.1.1 : Euc 2)‖ ≤ a' k := by
          calc ‖(C k).u j + (δ k).1 j • (p.1.1 : Euc 2)‖
              ≤ ‖(C k).u j‖ + ‖(δ k).1 j • (p.1.1 : Euc 2)‖ := norm_add_le _ _
            _ = ‖(C k).u j‖ + (δ k).1 j := by
                rw [norm_smul, Real.norm_of_nonneg ((C k).size_pos (δ k) j).le,
                  mem_sphere_zero_iff_norm.mp p.2, mul_one]
            _ ≤ a' k := (ha'_d k j).le
        have hF : (B.base k).F (ρ k) (handleToEuc4
            (⟨(C k).u j + (δ k).1 j • p.1.1.1, mem_closedBall_zero_iff.mpr (hle_a.trans (by linarith [ha'_hi k]))⟩,
             p.1.2)) =
            (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4
              ((C k).u j + (δ k).1 j • p.1.1.1, (ρ k).1 • p.1.2.1)) := by
          change (Qv.Q.S.whitney k).extMap (preparedThinMap _ _ (euc2ProdToEuc4 _)) = _
          congr 1; exact s1_preparedThinMap_const_rho (ha'_hi k) hle_a
        rw [hF]
        have hg := (G_q q).hseam_glue p
        have hδe := hδ_tubed q
        change (Qv.Q.S.whitney k).extMap _ = (G_q q).torusMap _
        rw [← hg, ← hδe]
        cases hss : src q with | mk ks js =>
        rw [hss] at hsq
        have hk : ks = k := congrArg Sigma.fst hsq; subst ks
        have hj : js = j := eq_of_heq (Sigma.mk.inj hsq).2; subst js
        rfl
      · rw [dite_eq_right ht, dite_eq_right ht]; exact (L_fill k j ht).hseam_glue p
    hbase_inter_torus := fun j => by
      by_cases ht : plan.isTubed ⟨k, j⟩
      · rw [dite_eq_left ht]
        let q := stripOf ⟨k, j⟩ ht
        have hsq : src q = ⟨k, j⟩ := hsrc_stripOf ⟨k, j⟩ ht
        refine subset_antisymm ?_ ?_
        · rintro _ ⟨⟨_, ⟨p, hp, rfl⟩, rfl⟩, ⟨z, hz, heq⟩⟩
          obtain ⟨_, p', hp', hzeq⟩ := hGq_inter_kept q k p (fun l _ => hp l) z hz heq.symm
          have hzeq' : (G_q q).torusMap z = (B.base (src q).1).F (ρ (src q).1) (handleToEuc4 p') := hzeq
          rw [← heq, hzeq']
          cases hss : src q with | mk ks js =>
          rw [hss] at hsq hp'
          have hk : ks = k := congrArg Sigma.fst hsq; dsimp only at hk hp'; subst hk
          have hj : js = j := eq_of_heq (Sigma.mk.inj hsq).2; subst hj
          exact ⟨handleToEuc4 p', ⟨p', hp', rfl⟩, rfl⟩
        · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          change ‖(p.1 : Euc 2) - (C k).u j‖ = (δ k).1 j at hp
          have hret : ∀ l : Fin (C k).g, (δ k).1 l ≤ ‖(p.1 : Euc 2) - (C k).u l‖ := fun l => by
            by_cases hlj : l = j
            · subst hlj; exact hp.ge
            · have hgap := (C k).size_gap (δ k) hlj; dsimp only at hgap
              have htri := norm_sub_le ((p.1 : Euc 2) - (C k).u l) ((p.1 : Euc 2) - (C k).u j)
              rw [show ((p.1 : Euc 2) - (C k).u l) - ((p.1 : Euc 2) - (C k).u j) = (C k).u j - (C k).u l by abel,
                norm_sub_rev ((C k).u j) ((C k).u l)] at htri
              linarith [hp]
          refine ⟨⟨handleToEuc4 p, ⟨p, hret, rfl⟩, rfl⟩, ?_⟩
          let u : Euc 2 := ((δ k).1 j)⁻¹ • ((p.1 : Euc 2) - (C k).u j)
          have hδp : 0 < (δ k).1 j := (C k).size_pos (δ k) j
          have hun : ‖u‖ = 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδp.le), hp, inv_mul_cancel₀ hδp.ne']
          have hadd : (C k).u j + (δ k).1 j • u = p.1.1 := by
            dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hδp.ne', one_smul, add_sub_cancel]
          have hcol := (G_q q).hseam_collar_eq u p.2.1 (by linarith) hun.le (mem_closedBall_zero_iff.mp p.2.2)
          obtain ⟨z, hz, _, hzeq⟩ := hcol
          refine ⟨z, hz, ?_⟩
          have hzeq' : (G_q q).torusMap z = (Qv.Q.S.whitney (src q).1).extMap
              (euc2ProdToEuc4 ((C (src q).1).u (src q).2 + r_punc q • u, (ρ (src q).1).1 • p.2.1)) := hzeq
          rw [hzeq']
          have hδe := hδ_tubed q
          have hle_a : ‖(p.1 : Euc 2)‖ ≤ a' k := by
            have htri := norm_add_le ((C k).u j) ((p.1 : Euc 2) - (C k).u j)
            rw [add_sub_cancel] at htri; linarith [hp, ha'_d k j]
          cases hss : src q with | mk ks js =>
          rw [hss] at hsq hδe
          have hk : ks = k := congrArg Sigma.fst hsq; dsimp only at hk hδe; subst ks
          have hj : js = j := eq_of_heq (Sigma.mk.inj hsq).2; subst js
          rw [← hδe, hadd]
          change (Qv.Q.S.whitney k).extMap _ = (Qv.Q.S.whitney k).extMap (preparedThinMap _ _ (handleToEuc4 p))
          congr 1; exact (s1_preparedThinMap_const_rho (ha'_hi k) hle_a).symm
      · rw [dite_eq_right ht]
        have hsub : handleToEuc4 '' {p : StandardHandle | ∀ l, (δ k).1 l ≤ ‖(p.1 : Euc 2) - (C k).u l‖} ⊆
            V_k k ∩ {z : Euc4 | (δ k).1 j ≤ ‖(euc4ToEuc2Prod z).1 - (C k).u j‖} := by
          rintro _ ⟨p, hp, rfl⟩
          exact ⟨hVk_sub k ⟨p, fun l _ => hp l, rfl⟩,
            by change (δ k).1 j ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p)).1 - (C k).u j‖
               rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp j⟩
        refine subset_antisymm
          ((Set.inter_subset_inter_left _ (Set.image_mono hsub)).trans (L_fill k j ht).hinter_local.subset) ?_
        rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        change ‖(p.1 : Euc 2) - (C k).u j‖ = (δ k).1 j at hp
        have hret : ∀ l : Fin (C k).g, (δ k).1 l ≤ ‖(p.1 : Euc 2) - (C k).u l‖ := fun l => by
          by_cases hlj : l = j
          · subst hlj; exact hp.ge
          · have hgap := (C k).size_gap (δ k) hlj; dsimp only at hgap
            have htri := norm_sub_le ((p.1 : Euc 2) - (C k).u l) ((p.1 : Euc 2) - (C k).u j)
            rw [show ((p.1 : Euc 2) - (C k).u l) - ((p.1 : Euc 2) - (C k).u j) = (C k).u j - (C k).u l by abel,
              norm_sub_rev ((C k).u j) ((C k).u l)] at htri
            linarith [hp]
        refine ⟨⟨handleToEuc4 p, ⟨p, hret, rfl⟩, rfl⟩, ?_⟩
        have hm : (B.base k).F (ρ k) (handleToEuc4 p) ∈
            (B.base k).F (ρ k) '' (handleToEuc4 '' {q : StandardHandle | ‖(q.1 : Euc 2) - (C k).u j‖ = (δ k).1 j}) :=
          ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩
        rw [← (L_fill k j ht).hinter_local] at hm; exact hm.2
    hseam_open := fun j p hp hpv => by
      by_cases ht : plan.isTubed ⟨k, j⟩
      · rw [dite_eq_left ht]
        let q := stripOf ⟨k, j⟩ ht
        have hsq : src q = ⟨k, j⟩ := hsrc_stripOf ⟨k, j⟩ ht
        have hδe := hδ_tubed q
        refine s1_seam_open_of_collar (ha'_hi k) (B.base k) (ρ k) j (ha'_d k j) (fun u v h1 h2 h3 => ?_) p hp hpv
        obtain ⟨z, hz, hint, hzeq⟩ := (G_q q).hseam_collar_eq u v h1 h2 h3
        refine ⟨z, hz, hint, ?_⟩
        have hzeq' : (G_q q).torusMap z = (Qv.Q.S.whitney (src q).1).extMap
            (euc2ProdToEuc4 ((C (src q).1).u (src q).2 + r_punc q • u, (ρ (src q).1).1 • v)) := hzeq
        rw [hzeq', ← hδe]
        cases hss : src q with | mk ks js =>
        rw [hss] at hsq
        have hk : ks = k := congrArg Sigma.fst hsq; subst ks
        have hj : js = j := eq_of_heq (Sigma.mk.inj hsq).2; subst js
        rfl
      · rw [dite_eq_right ht]
        obtain ⟨W, hWo, hpW, hWsub⟩ := (L_fill k j ht).hseam_open_local p hp hpv
        have hp_n : ‖(p.1 : Euc 2)‖ < 1 := by
          have htri := norm_add_le ((C k).u j) ((p.1 : Euc 2) - (C k).u j)
          rw [add_sub_cancel] at htri; linarith [(C k).size_in (δ k) j, hp]
        have hp_oth : ∀ l : Fin (C k).g, l ≠ j → (δ k).1 l < ‖(p.1 : Euc 2) - (C k).u l‖ := fun l hlj => by
          have hgap := (C k).size_gap (δ k) hlj; dsimp only at hgap
          have htri := norm_sub_le ((p.1 : Euc 2) - (C k).u l) ((p.1 : Euc 2) - (C k).u j)
          rw [show ((p.1 : Euc 2) - (C k).u l) - ((p.1 : Euc 2) - (C k).u j) = (C k).u j - (C k).u l by abel,
            norm_sub_rev ((C k).u j) ((C k).u l)] at htri
          linarith [hp]
        let Ugood : Set Euc4 := V_k k ∩
          ({z : Euc4 | ‖euc4FstCLM z‖ < 1} ∩
           ({z : Euc4 | ‖euc4SndCLM z‖ < 1} ∩
            ⋂ l : {l : Fin (C k).g // l ≠ j}, {z : Euc4 | (δ k).1 l.1 < ‖euc4FstCLM z - (C k).u l.1‖}))
        have hUg_o : IsOpen Ugood :=
          (hVk_open k).inter ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
            ((isOpen_lt euc4SndCLM.continuous.norm continuous_const).inter
             (isOpen_iInter_of_finite fun l =>
               isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm)))
        have hp_Ug : handleToEuc4 p ∈ Ugood :=
          ⟨hVk_sub k ⟨p, hKeptBall_sub_Skept k j ht hp.le, rfl⟩,
           by simpa [handleToEuc4, euc4FstCLM] using hp_n,
           by simpa [handleToEuc4, euc4SndCLM, OpenD2, mem_ball_zero_iff] using hpv,
           mem_iInter.mpr fun l => by simpa [handleToEuc4, euc4FstCLM] using hp_oth l.1 l.2⟩
        let x0 := handleToEuc4 p; let F := (B.base k).F (ρ k); let e := chartAt Euc4 (F x0)
        have hcd : ContDiffAt ℝ ∞ (e ∘ F) x0 := contMDiffAt_iff_contDiffAt.mp
          ((contMDiffAt_of_mem_maximalAtlas
            (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
            (mem_chart_source Euc4 _)).comp x0 ((hFk_cd k).contMDiffAt ((hVk_open k).mem_nhds hp_Ug.1)))
        let L_e := s1_cleOfBij (fderiv ℝ (e ∘ F) x0) (hFk_bij k x0 hp_Ug.1)
        have hfd : HasFDerivAt (e ∘ F) (L_e : Euc4 →L[ℝ] Euc4) x0 :=
          (hcd.differentiableAt (by simp)).hasFDerivAt
        let φ := hcd.toOpenPartialHomeomorph (e ∘ F) hfd (by simp)
        let U1 : Set Euc4 := (Ugood ∩ φ.source) ∩ (V_k k ∩ F ⁻¹' e.source)
        have hU1_o : IsOpen U1 :=
          (hUg_o.inter φ.open_source).inter
            ((hFk_cd k).continuousOn.isOpen_inter_preimage (hVk_open k) e.open_source)
        let W' : Set M := W ∩ (e.source ∩ e ⁻¹' (φ '' U1))
        refine ⟨W', hWo.inter (e.continuousOn.isOpen_inter_preimage e.open_source
          (φ.isOpen_image_of_subset_source hU1_o fun _ h => h.1.2)),
          ⟨hpW, mem_chart_source Euc4 _, ⟨x0, ⟨⟨hp_Ug, hcd.mem_toOpenPartialHomeomorph_source hfd (by simp)⟩,
            hp_Ug.1, mem_chart_source Euc4 _⟩, rfl⟩⟩, fun y hy => ?_⟩
        rcases hWsub hy.1 with (⟨z, hz, rfl⟩ | hT) | hS
        · left; left
          rcases hy.2.2 with ⟨z', hz', hφz'⟩
          have heqz : F z' = F z := e.injOn hz'.2.2 hy.2.1 hφz'
          have hzz' : z' = z := hVk_inj k hz'.1.1.1 hz.1 heqz
          subst hzz'
          let qh : StandardHandle :=
            (⟨euc4FstCLM z', mem_closedBall_zero_iff.mpr hz'.1.1.2.1.le⟩,
             ⟨euc4SndCLM z', mem_closedBall_zero_iff.mpr hz'.1.1.2.2.1.le⟩)
          refine ⟨handleToEuc4 qh, ⟨qh, ⟨⟨mem_ball_zero_iff.mpr hz'.1.1.2.1,
            mem_ball_zero_iff.mpr hz'.1.1.2.2.1⟩, fun l => ?_⟩, rfl⟩,
            by rw [show handleToEuc4 qh = z' from euc2ProdToEuc4_euc4ToEuc2Prod z']⟩
          by_cases hlj : l = j
          · subst hlj; exact hz.2.1
          · exact mem_iInter.mp hz'.1.1.2.2.2 ⟨l, hlj⟩
        · exact Or.inl (Or.inr hT)
        · exact Or.inr hS
  }
  -- Step 12: Package `S1 : SwarmTorusStage1NeckHandoff Qv hLift` and `Close3Stage1Result`!
  have hTor_all_col (k : Qv.Q.S.κ) (j : Fin (C k).g) (m : Qv.Q.S.κ) :
      Disjoint ((t k).torusMap j '' modelPuncturedTorus4D)
        (Set.range (Qv.Q.S.outerCollar m).collarMap) := by
    dsimp only [t]; split_ifs with ht
    · exact hGq_col _ m
    · exact (((hClear_k k).2.2.2.1 j ht).mono_right (subset_iUnion _ m)).mono_left (L_fill k j ht).htor_sub
  let kind (k : Qv.Q.S.κ) (j : Fin (C k).g) :
      SwarmStage1PunctureKind Qv (C k) (δ k) ((B.base k).F (ρ k)) (t k) j :=
    if ht : plan.isTubed ⟨k, j⟩ then
      let q := stripOf ⟨k, j⟩ ht
      SwarmStage1PunctureKind.parallelTorus q.1 (sgn_q q) (α q.1 q.2) (w q.1)
        (hα16 q.1 q.2) (hw_pos q.1) (hw32 q.1 q.2)
        (fun p => by dsimp only [t]; rw [dite_eq_left ht]; exact (G_q q).hbasisA p)
        (fun p => by dsimp only [t]; rw [dite_eq_left ht]; exact (G_q q).hbasisB p)
    else
      SwarmStage1PunctureKind.localFill (V_k k) (L_fill k j ht)
        (by dsimp only [t]; rw [dite_eq_right ht])
        (Set.disjoint_left.mpr (by
          rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨_, ⟨q, hq, rfl⟩, heq⟩
          have hpq := isEmbedding_handleToEuc4.injective
            (hVk_inj k (hVk_sub k ⟨p, hKeptBall_sub_Skept k j ht hp.1.le, rfl⟩)
              (hVk_sub k ⟨q, fun l _ => hq l, rfl⟩) heq.symm)
          subst hpq; linarith [hp.1, hq j]))
        (fun l hlj => by
          dsimp only [t]; split_ifs with hl
          · exact (hKeptBall_disj_Gq k j ht _).mono_left
              (Set.image_mono (Set.image_mono fun _ h => h.1.le))
          · exact (hKeptBall_pw_same k j l hlj.symm ht hl).mono
              (Set.image_mono (Set.image_mono fun _ h => h.1.le)) (L_fill k l hl).htor_sub)
        ((((hClear_k k).2.2.2.1 j ht).mono_right
          ((Set.image_subset_range _ _).trans
            (subset_iUnion (fun r : Qv.Q.S.κ => Set.range (Qv.Q.S.outerCollar r).collarMap) k))).mono_left
          (Set.image_mono (Set.image_mono fun _ h => h.1.le)))
        (fun m _ => (((hClear_k k).2.2.2.1 j ht).mono_right (subset_iUnion _ m)).mono_left
          (Set.image_mono (Set.image_mono fun _ h => h.1.le)))
        ((hNb_small k).mono
          (((Set.image_mono (Set.image_mono fun p hp => hKeptBall_sub_Skept k j ht hp.1.le)).trans
            (hClear_k k).1).trans interior_subset))
  let S1 : SwarmTorusStage1NeckHandoff Qv hLift := {
    δ := δ, B := B, ρ := ρ, t := t
    torus_disj_foreign_base := fun k l hkl =>
      disjoint_iUnion_left.mpr fun j => by
        dsimp only [t]; split_ifs with ht
        · rw [Set.disjoint_left]
          rintro _ ⟨z, hz, rfl⟩ ⟨_, ⟨p, hp, rfl⟩, heq⟩
          obtain ⟨hsm, _⟩ := hGq_inter_kept (stripOf ⟨k, j⟩ ht) l p (fun r _ => hp r) z hz heq
          exact hkl ((congrArg Sigma.fst (hsrc_stripOf ⟨k, j⟩ ht)).symm.trans hsm)
        · exact (hNb_pw hkl).mono
            (((L_fill k j ht).htor_sub.trans (Set.image_mono (Set.image_mono (hKeptBall_sub_Skept k j ht)))).trans
              ((hClear_k k).1.trans interior_subset))
            ((B.base_sub l (ρ l)).trans interior_subset)
    torus_pw_cross := fun k l hkl =>
      disjoint_iUnion_left.mpr fun i => disjoint_iUnion_right.mpr fun j => by
        dsimp only [t]; split_ifs with hi hj hj
        · exact hGq_pw fun h => hkl (congrArg Sigma.fst
            ((hsrc_stripOf ⟨k, i⟩ hi).symm.trans ((congrArg src h).trans (hsrc_stripOf ⟨l, j⟩ hj))))
        · exact (hKeptBall_disj_Gq l j hj _).symm.mono_right (L_fill l j hj).htor_sub
        · exact (hKeptBall_disj_Gq k i hi _).mono_left (L_fill k i hi).htor_sub
        · exact (hNb_pw hkl).mono
            (((L_fill k i hi).htor_sub.trans (Set.image_mono (Set.image_mono (hKeptBall_sub_Skept k i hi)))).trans
              ((hClear_k k).1.trans interior_subset))
            (((L_fill l j hj).htor_sub.trans (Set.image_mono (Set.image_mono (hKeptBall_sub_Skept l j hj)))).trans
              ((hClear_k l).1.trans interior_subset))
    torus_own_collar := fun k j => (hTor_all_col k j k).mono_right (Set.image_subset_range _ _)
    torus_foreign_collar := fun k l _ j => hTor_all_col k j l
    torus_small := fun k j => by
      dsimp only [t]; split_ifs with ht
      · exact hGq_small _
      · exact (hNb_small k).mono
          (((L_fill k j ht).htor_sub.trans (Set.image_mono (Set.image_mono (hKeptBall_sub_Skept k j ht)))).trans
            ((hClear_k k).1.trans interior_subset))
    kind := kind
    localFill_pw := fun k₁ j₁ k₂ j₂ hne => by
      dsimp only [kind]
      by_cases h1 : plan.isTubed ⟨k₁, j₁⟩ <;> by_cases h2 : plan.isTubed ⟨k₂, j₂⟩
      · rw [dite_eq_left h1, dite_eq_left h2]; trivial
      · rw [dite_eq_left h1, dite_eq_right h2]; trivial
      · rw [dite_eq_right h1, dite_eq_left h2]; trivial
      · rw [dite_eq_right h1, dite_eq_right h2]
        dsimp only
        by_cases hk : k₁ = k₂
        · subst hk
          have hj : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
          exact (hKeptBall_pw_same k₁ j₁ j₂ hj h1 h2).mono
            (Set.image_mono (Set.image_mono fun _ h => h.1.le))
            (Set.image_mono (Set.image_mono fun _ h => h.1.le))
        · exact (hNb_pw hk).mono
            (((Set.image_mono (Set.image_mono fun p hp => hKeptBall_sub_Skept k₁ j₁ h1 hp.1.le)).trans
              (hClear_k k₁).1).trans interior_subset)
            (((Set.image_mono (Set.image_mono fun p hp => hKeptBall_sub_Skept k₂ j₂ h2 hp.1.le)).trans
              (hClear_k k₂).1).trans interior_subset)
    localFill_disj_foreign_stage1 := fun k l hkl j => by
      dsimp only [kind]; split_ifs with ht
      · trivial
      · refine Disjoint.union_right
          ((hNb_pw hkl).mono
            (((Set.image_mono (Set.image_mono fun p hp => hKeptBall_sub_Skept k j ht hp.1.le)).trans
              (hClear_k k).1).trans interior_subset)
            ((B.base_sub l (ρ l)).trans interior_subset))
          (disjoint_iUnion_right.mpr fun j' => by
            dsimp only [t]; split_ifs with hj'
            · exact (hKeptBall_disj_Gq k j ht _).mono_left
                (Set.image_mono (Set.image_mono fun _ h => h.1.le))
            · exact (hNb_pw hkl).mono
                (((Set.image_mono (Set.image_mono fun p hp => hKeptBall_sub_Skept k j ht hp.1.le)).trans
                  (hClear_k k).1).trans interior_subset)
                (((L_fill l j' hj').htor_sub.trans
                  (Set.image_mono (Set.image_mono (hKeptBall_sub_Skept l j' hj')))).trans
                  ((hClear_k l).1.trans interior_subset)))
  }
  have hisPar_iff (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) :
      S1.isParTorus k j ↔ plan.isTubed ⟨k, j⟩ := by
    by_cases ht : plan.isTubed ⟨k, j⟩
    · refine ⟨fun _ => ht, fun _ => ?_⟩
      let q := stripOf ⟨k, j⟩ ht
      have hkind : S1.kind k j =
          SwarmStage1PunctureKind.parallelTorus q.1 (sgn_q q) (α q.1 q.2) (w q.1)
            (hα16 q.1 q.2) (hw_pos q.1) (hw32 q.1 q.2)
            (fun p => by change (t k).torusMap j _ = _; dsimp only [t]; rw [dite_eq_left ht]; exact (G_q q).hbasisA p)
            (fun p => by change (t k).torusMap j _ = _; dsimp only [t]; rw [dite_eq_left ht]; exact (G_q q).hbasisB p) := by
        change kind k j = _; dsimp only [kind]; rw [dite_eq_left ht]
      unfold SwarmTorusStage1NeckHandoff.isParTorus
      rw [hkind]; trivial
    · refine ⟨fun hp => ?_, fun h => (ht h).elim⟩
      have hkind : S1.kind k j =
          SwarmStage1PunctureKind.localFill (V_k k) (L_fill k j ht)
            (by change (t k).torusMap j = _; dsimp only [t]; rw [dite_eq_right ht])
            (Set.disjoint_left.mpr (by
              rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨_, ⟨q, hq, rfl⟩, heq⟩
              have hpq := isEmbedding_handleToEuc4.injective
                (hVk_inj k (hVk_sub k ⟨p, hKeptBall_sub_Skept k j ht hp.1.le, rfl⟩)
                  (hVk_sub k ⟨q, fun l _ => hq l, rfl⟩) heq.symm)
              subst hpq; linarith [hp.1, hq j]))
            (fun l hlj => by
              change Disjoint _ ((t k).torusMap l '' _)
              dsimp only [t]; split_ifs with hl
              · exact (hKeptBall_disj_Gq k j ht _).mono_left
                  (Set.image_mono (Set.image_mono fun _ h => h.1.le))
              · exact (hKeptBall_pw_same k j l hlj.symm ht hl).mono
                  (Set.image_mono (Set.image_mono fun _ h => h.1.le)) (L_fill k l hl).htor_sub)
            ((((hClear_k k).2.2.2.1 j ht).mono_right
              ((Set.image_subset_range _ _).trans
                (subset_iUnion (fun r : Qv.Q.S.κ => Set.range (Qv.Q.S.outerCollar r).collarMap) k))).mono_left
              (Set.image_mono (Set.image_mono fun _ h => h.1.le)))
            (fun m _ => (((hClear_k k).2.2.2.1 j ht).mono_right (subset_iUnion _ m)).mono_left
              (Set.image_mono (Set.image_mono fun _ h => h.1.le)))
            ((hNb_small k).mono
              (((Set.image_mono (Set.image_mono fun p hp => hKeptBall_sub_Skept k j ht hp.1.le)).trans
                (hClear_k k).1).trans interior_subset)) := by
        change kind k j = _; dsimp only [kind]; rw [dite_eq_right ht]
      unfold SwarmTorusStage1NeckHandoff.isParTorus at hp
      rw [hkind] at hp; exact hp.elim
  have hpar_eq (x : SwarmStage1ParPunctureIdx S1) :
      let ht : plan.isTubed ⟨x.1, x.2.1⟩ := (hisPar_iff x.1 x.2.1).mp x.2.2
      let q := stripOf ⟨x.1, x.2.1⟩ ht
      S1.parTorusLabel x.1 x.2.1 x.2.2 = q.1 ∧
      S1.parTorusSgn x.1 x.2.1 x.2.2 = sgn_q q ∧
      S1.parTorusAlpha x.1 x.2.1 x.2.2 = α q.1 q.2 ∧
      S1.parTorusRho x.1 x.2.1 x.2.2 = w q.1 := by
    intro ht q
    exact S1.parTorus_eq_of_kind x.1 x.2.1 (show S1.kind x.1 x.2.1 =
      SwarmStage1PunctureKind.parallelTorus q.1 (sgn_q q) (α q.1 q.2) (w q.1)
        (hα16 q.1 q.2) (hw_pos q.1) (hw32 q.1 q.2)
        (fun p => by change (t x.1).torusMap x.2.1 _ = _; dsimp only [t]; rw [dite_eq_left ht]; exact (G_q q).hbasisA p)
        (fun p => by change (t x.1).torusMap x.2.1 _ = _; dsimp only [t]; rw [dite_eq_left ht]; exact (G_q q).hbasisB p) by
      change kind x.1 x.2.1 = _; dsimp only [kind]; rw [dite_eq_left ht]) x.2.2
  refine ⟨{
    S1 := S1
    hBase_disj_Zbase := fun m => by
      have hsub : {p : StandardHandle | ∀ j : Fin (S1.C m).g, S1.isParTorus m j →
            (S1.δ m).1 j ≤ ‖(p.1 : Euc 2) - (S1.C m).u j‖} ⊆ {p : StandardHandle | p.1 ∈ S_kept m} :=
        fun p hp j ht => hp j ((hisPar_iff m j).mpr ht)
      exact ((hClear_k m).2.1.mono_right subset_union_right).mono_left
        (Set.image_mono (Set.image_mono hsub))
    hα_bounds := fun x => by
      obtain ⟨hl, _, hαe, hρe⟩ := hpar_eq x
      let ht := (hisPar_iff x.1 x.2.1).mp x.2.2
      let q := stripOf ⟨x.1, x.2.1⟩ ht
      dsimp only; rw [hl, hαe, hρe]
      exact ⟨hα_pos q.1 q.2, hα_cap_le q.1 q.2, hα_200 q.1 q.2, hw_div8 q.1 q.2⟩
    hPar_decomp := fun x => by
      let ht := (hisPar_iff x.1 x.2.1).mp x.2.2
      let q := stripOf ⟨x.1, x.2.1⟩ ht
      obtain ⟨hl, hsgn, hαe, hρe⟩ := hpar_eq x
      refine ⟨NeckBox q, hNB_cpt q, (hBox_Z q).mono_left (hNB_sub_box q),
        fun m => ((hBox_col q).mono_left (hNB_sub_box q)).mono_right
          (subset_iUnion (fun r : Qv.Q.S.κ => Set.range (Qv.Q.S.outerCollar r).collarMap) m), ?_⟩
      have htm : (S1.t x.1).torusMap x.2.1 = (G_q q).torusMap := by
        change (t x.1).torusMap x.2.1 = _; dsimp only [t]; rw [dite_eq_left ht]
      have hδx : (S1.δ x.1).1 x.2.1 = r_punc q := by
        change (δ x.1).1 x.2.1 = _; dsimp only [δ]; rw [dite_eq_left ht]
      rw [htm, hδx]
      refine (G_q q).himage_subset.trans (union_subset_union_right _ ?_)
      have htor_eq : ∀ z, (swarmLiftParTorus Qv hLift q.1 (sgn_q q) (hα16 q.1 q.2) (hw_pos q.1) (hw32 q.1 q.2)).torusMap z =
          (swarmLiftParTorus Qv hLift (S1.parTorusLabel x.1 x.2.1 x.2.2) (S1.parTorusSgn x.1 x.2.1 x.2.2)
            (S1.parTorus_bounds x.1 x.2.1 x.2.2).1 (S1.parTorus_bounds x.1 x.2.1 x.2.2).2.1
            (S1.parTorus_bounds x.1 x.2.1 x.2.2).2.2).torusMap z := fun z => by
        rw [(swarmLiftParTorus Qv hLift q.1 _ _ _ _).torusMap_eq,
          (swarmLiftParTorus Qv hLift (S1.parTorusLabel _ _ _) _ _ _ _).torusMap_eq]
        simp only [hsgn, hαe, hρe]; rw [hl]
      rintro _ ⟨w, hw, rfl⟩; exact ⟨w, hw, (htor_eq w).symm⟩
    hLocal_disj_Zneck := fun k j hnp =>
      (hClear_k k).2.2.1 j (fun ht => hnp ((hisPar_iff k j).mpr ht))
    hTor_disj_all_collars := hTor_all_col
    hTor_disj_contractionNeck_same := fun x η_n => by
      obtain ⟨hl, hsgn, hαe, hρe⟩ := hpar_eq x
      let ht := (hisPar_iff x.1 x.2.1).mp x.2.2
      let q := stripOf ⟨x.1, x.2.1⟩ ht
      dsimp only
      rw [hl]
      have hd := swarmLiftParTorus_disjoint_lifted_contraction_neck Qv hLift q.1 (sgn_q q)
        (hα_pos q.1 q.2) (hα_200 q.1 q.2) (hw_pos q.1) (hw_div8 q.1 q.2) η_n
      have htor_eq : (swarmLiftParTorus Qv hLift q.1
          (S1.parTorusSgn x.1 x.2.1 x.2.2) (S1.parTorus_bounds x.1 x.2.1 x.2.2).1
          (S1.parTorus_bounds x.1 x.2.1 x.2.2).2.1 (S1.parTorus_bounds x.1 x.2.1 x.2.2).2.2).torusMap =
          (swarmLiftParTorus Qv hLift q.1 (sgn_q q) (by rw [abs_of_pos (hα_pos q.1 q.2)]; linarith [hα_200 q.1 q.2])
            (hw_pos q.1) (by linarith [hw_div8 q.1 q.2, hα_200 q.1 q.2])).torusMap := funext fun z => by
        rw [(swarmLiftParTorus _ _ _ _ _ _ _).torusMap_eq, (swarmLiftParTorus _ _ _ _ _ _ _).torusMap_eq]
        simp only [hsgn, hαe, hρe]; rfl
      rwa [htor_eq]
  }⟩

end MasterStage1

#print axioms exists_close3_stage1_neckHandoff

end Poincare4DModern.Core
