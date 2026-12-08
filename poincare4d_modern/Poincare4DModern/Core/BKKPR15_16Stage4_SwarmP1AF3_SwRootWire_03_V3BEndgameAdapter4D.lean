import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_02_Slot1SealedRootEndpoints4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_41_CarrierOnlyV3Assembly4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_07B2_CloseSub32AndF3Sub34D

/-!
# Endgame Root Integration — Module 03: Path Alpha `V3B` Endgame Root Adapters & `b_B`-Free V2 Carrier Assembler
(`BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_03_V3BEndgameAdapter4D`)

Locks the unified Path Alpha **`V3B`** producer–consumer–root contract straight into untouched
frozen `Poincare4DModern.Core.hP1A_v3` (which feeds directly into untouched frozen
`Frontier_Swarm_V15.poincare_4d_topological_of_one_pillar_hP1A_SwarmV15`, with Slot 1 `Sub2.4`,
`Sub3.1`, `Sub3.3`, `Sub3.4`, `Sub4..6`, and Pillar 1B ALL unconditionally closed at `k = 0`!):

1. **Section 1 — Exact 5-Field `V3B` Branch & Witness Contract (`SwRootWireV3BBranchOk`, `SwRootWireV3BWitness`)**:
   - Aligns verbatim with the non-separating interior-patch + fiber-constant `rotAngle2D` framing
     invariant (`#227` + `#229`):
     (i) `hTor_clear_bB`, (ii) `hOuter_clear_bB`, (iii) `hSeam_clear_bB`,
     (iv) `hFiber_iff_bB`, (v) `hPath_clear_bB` (path-connectedness of `swRootWireOpenPuncturedBase g`
     minus `{u | baseMap(u, 0) ∈ v6StepDKbB Qv}`).
   - `swRootWireV3BBranchOk_of_openClear_bB` & `swRootWireV3BWitness_of_v3`: certifies strict
     generalization of frozen `V0Round1WitnessV3Gen` (and discharges every `.localFill` branch
     automatically!).
2. **Section 2 — Polymorphic `V3B` `Sub3.2 → Sub3 → hP1A_v3` Root Backbone**:
   - `SwRootWireV3BPred`, `SwRootWireV3BSub25Supply`, `SwRootWireV3BSub25SupplyExtra`,
     `SwRootWireV3BSub32Closer`.
   - `swRootWire_v3b_sub3_of_sub32Closer`: automatically chains `V0_02B` (`Sub3.1`) + `h32` +
     `BdyV2_02` (`Sub3.3`) + `V0_01B` (`Sub3.4`) into `SwarmRound2ExactCoreUpdateData`.
   - `swRootWire_hP1A_v3_of_v3b`, `swRootWire_hP1A_v3_of_v3b_extra`:
     eliminates Slot 1 via `SwRootWire_02` and bridges ANY matching `(h25, h32)` pair directly
     into untouched frozen `Poincare4DModern.Core.hP1A_v3`!
   - `swRootWire_hP1A_v3_of_v3bWitness`: concrete specialization for `SwRootWireV3BWitness`.
   - `swRootWire_v3b_sub32Closer_of_frozenV3`: sanity check instantiating frozen `S32C_07B2`.
3. **Section 3 — `b_B`-Free Carrier-Only `V0Round1WitnessV2` Assembler (`swRootWire_v2_round1_of_carrier_resolution`)**:
   - Drops frozen `V3`'s obstructed `hOpen_bB` from `CdxUltra25_41.cdxUltra25_round1_of_carrier_resolution`,
     returning `S2_r1`, exact body/openCaps/children preservation, AND literal `V0Round1WitnessV2`
     (plus `swRootWire_v3b_localFill_branchOk` certifying every `.localFill` branch for free!).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Exact 5-Field `V3B` Branch & Witness Contract -/

section V3BContract

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Open punctured 2-disk base of genus `g`: `‖u‖ < 1` and strictly outside every puncture ball.
Definitionally identical to `SwAlphaBody_01.swAlphaBodyOpenPuncturedBase g`. -/
def swRootWireOpenPuncturedBase (g : ℕ) : Set (Euc 2) :=
  {u : Euc 2 | ‖u‖ < 1 ∧ ∀ j : Fin g, punctureRadius g < ‖u - punctureCenter g j‖}

private lemma swRootWire_norm_sq (x : Euc 2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma swRootWire_abs_coord_le (x : Euc 2) (j : Fin 2) : |x j| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j

private lemma swRootWire_outerBase_mem {g : ℕ} (hg : 0 < g) {x : Euc 2}
    (hlo : (1 / 2 : ℝ) ≤ ‖x‖) (hhi : ‖x‖ < 1) : x ∈ swRootWireOpenPuncturedBase g := by
  refine ⟨hhi, fun j => ?_⟩
  by_contra! h
  linarith [punctureBall_norm_lt_quarter hg j h]

private lemma swRootWire_punctureBalls_disjoint {g : ℕ} (hg : 0 < g) {i j : Fin g} (hij : i ≠ j) :
    Disjoint (Metric.closedBall (punctureCenter g i) (punctureRadius g))
      (Metric.closedBall (punctureCenter g j) (punctureRadius g)) := by
  have hg' : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
  have hdiff : (punctureCenter g i - punctureCenter g j) 0 =
      ((i.1 : ℝ) - (j.1 : ℝ)) / (4 * (g : ℝ)) := by
    simp only [PiLp.sub_apply, punctureCenter, Matrix.cons_val_zero]
    field_simp [hg'.ne']; ring
  have hij_abs : (1 : ℝ) ≤ |(i.1 : ℝ) - (j.1 : ℝ)| := by
    have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with h | h
    · have : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]; linarith
    · have : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]; linarith
  have hge : 4 * punctureRadius g ≤ ‖punctureCenter g i - punctureCenter g j‖ := by
    have h0 := swRootWire_abs_coord_le (punctureCenter g i - punctureCenter g j) 0
    have hlb : 1 / (4 * (g : ℝ)) ≤ |(punctureCenter g i - punctureCenter g j) 0| := by
      rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * (g : ℝ))]
      exact div_le_div_of_nonneg_right hij_abs (by positivity)
    have hrad : 4 * punctureRadius g = 1 / (4 * (g : ℝ)) := by
      unfold punctureRadius; field_simp [hg'.ne']; ring
    linarith
  rw [Set.disjoint_left]
  intro x hxi hxj
  have h1 : ‖x - punctureCenter g i‖ ≤ punctureRadius g := mem_closedBall_iff_norm.mp hxi
  have h2 : ‖x - punctureCenter g j‖ ≤ punctureRadius g := mem_closedBall_iff_norm.mp hxj
  have htri := norm_add_le (punctureCenter g i - x) (x - punctureCenter g j)
  rw [sub_add_sub_cancel, norm_sub_rev (punctureCenter g i) x] at htri
  linarith [punctureRadius_pos hg]

private lemma swRootWire_join_outer {g : ℕ} {p : Euc 2}
    (hp : p ∈ swRootWireOpenPuncturedBase g) :
    ∃ q : Euc 2, (1 / 2 : ℝ) ≤ ‖q‖ ∧ ‖q‖ < 1 ∧
      JoinedIn (swRootWireOpenPuncturedBase g) p q := by
  by_cases hpbig : (1 / 2 : ℝ) ≤ ‖p‖
  · exact ⟨p, hpbig, hp.1, JoinedIn.refl hp⟩
  have hp0 : |p 0| ≤ (1 / 2 : ℝ) := (swRootWire_abs_coord_le p 0).trans (le_of_not_ge hpbig)
  have hp1 : |p 1| ≤ (1 / 2 : ℝ) := (swRootWire_abs_coord_le p 1).trans (le_of_not_ge hpbig)
  let q : Euc 2 := WithLp.toLp 2 ![p 0, if p 1 < 0 then -(1 / 2 : ℝ) else (1 / 2 : ℝ)]
  have hq0 : q 0 = p 0 := by simp [q]
  have hq1 : q 1 = if p 1 < 0 then -(1 / 2 : ℝ) else (1 / 2 : ℝ) := by simp [q]
  have hq1abs : |q 1| = (1 / 2 : ℝ) := by rw [hq1]; split <;> norm_num
  have hqlo : (1 / 2 : ℝ) ≤ ‖q‖ := hq1abs ▸ swRootWire_abs_coord_le q 1
  have hqhi : ‖q‖ < 1 := by
    have hpsq : (p 0) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp0 2
    have hqsq : (q 1) ^ 2 = (1 / 2 : ℝ) ^ 2 := by rw [← sq_abs, hq1abs]
    have h := swRootWire_norm_sq q
    rw [hq0, hqsq] at h
    nlinarith [norm_nonneg q]
  refine ⟨q, hqlo, hqhi, JoinedIn.of_segment_subset ?_⟩
  rintro x ⟨a, c, ha, hc, hac, rfl⟩
  let x : Euc 2 := a • p + c • q
  have hx0 : x 0 = p 0 := by
    simp only [x, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hq0]
    rw [← add_mul, hac, one_mul]
  have hx1 : x 1 = a * p 1 + c * q 1 := by simp [x, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hx1sq : (p 1) ^ 2 ≤ (x 1) ^ 2 := by
    by_cases hs : p 1 < 0
    · have hq1' : q 1 = -(1 / 2 : ℝ) := by simp only [hq1, hs, ite_true]
      have hp1lb : -(1 / 2 : ℝ) ≤ p 1 := (abs_le.mp hp1).1
      have hcmp : x 1 ≤ p 1 := by rw [hx1, hq1']; nlinarith [mul_nonneg hc (sub_nonneg.mpr hp1lb)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hcmp) (show 0 ≤ -(p 1 + x 1) by linarith)]
    · have hq1' : q 1 = (1 / 2 : ℝ) := by simp only [hq1, hs, ite_false]
      have hp1ub : p 1 ≤ (1 / 2 : ℝ) := (abs_le.mp hp1).2
      have hcmp : p 1 ≤ x 1 := by rw [hx1, hq1']; nlinarith [mul_nonneg hc (sub_nonneg.mpr hp1ub)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hcmp) (show 0 ≤ p 1 + x 1 by linarith)]
  have hxhi : ‖x‖ < 1 := by
    have hnp := norm_add_le (a • p) (c • q)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ha, abs_of_nonneg hc] at hnp
    have hsum : a * ‖p‖ + c * ‖q‖ < 1 := by
      by_cases ha0 : a = 0
      · have hc1 : c = 1 := by linarith
        simpa [ha0, hc1] using hqhi
      · nlinarith [mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) (sub_pos.mpr hp.1),
          mul_nonneg hc (sub_nonneg.mpr hqhi.le)]
    exact lt_of_le_of_lt hnp hsum
  refine ⟨hxhi, fun j => ?_⟩
  have hj1 : punctureCenter g j 1 = 0 := by simp [punctureCenter]
  have hsq : ‖p - punctureCenter g j‖ ^ 2 ≤ ‖x - punctureCenter g j‖ ^ 2 := by
    rw [swRootWire_norm_sq, swRootWire_norm_sq]
    simp only [PiLp.sub_apply, hx0, hj1, sub_zero]
    linarith [hx1sq]
  have hd : ‖p - punctureCenter g j‖ ≤ ‖x - punctureCenter g j‖ := by
    by_contra! h
    exact (not_lt_of_ge hsq) (pow_lt_pow_left₀ h (norm_nonneg _) (by norm_num : (2 : ℕ) ≠ 0))
  exact lt_of_lt_of_le (hp.2 j) hd

private lemma swRootWire_join_circle {g : ℕ} (hg : 0 < g) {q : Euc 2}
    (hlo : (1 / 2 : ℝ) ≤ ‖q‖) (hhi : ‖q‖ < 1) :
    ∃ s : Euc 2, ‖s‖ = 1 / 2 ∧ JoinedIn (swRootWireOpenPuncturedBase g) q s := by
  have hn : 0 < ‖q‖ := by linarith
  let c : ℝ := (1 / 2) / ‖q‖
  have hcpos : 0 < c := div_pos (by norm_num) hn
  have hcle : c ≤ 1 := (div_le_one hn).mpr hlo
  have hcn : c * ‖q‖ = 1 / 2 := div_mul_cancel₀ _ hn.ne'
  let s : Euc 2 := c • q
  have hs : ‖s‖ = 1 / 2 := by rw [norm_smul, Real.norm_of_nonneg hcpos.le]; exact hcn
  refine ⟨s, hs, JoinedIn.of_segment_subset ?_⟩
  rintro x ⟨a, b, ha, hb, hab, rfl⟩
  have he : a • q + b • s = (a + b * c) • q := by simp [s, add_smul, smul_smul]
  have hlow : c ≤ a + b * c := by nlinarith [mul_nonneg ha (sub_nonneg.mpr hcle)]
  have hupp : a + b * c ≤ 1 := by nlinarith [mul_nonneg hb (sub_nonneg.mpr hcle)]
  have hpos : 0 < a + b * c := hcpos.trans_le hlow
  rw [he]
  apply swRootWire_outerBase_mem hg
  · rw [norm_smul, Real.norm_of_nonneg hpos.le, ← hcn]
    exact mul_le_mul_of_nonneg_right hlow hn.le
  · rw [norm_smul, Real.norm_of_nonneg hpos.le]
    exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right hupp hn.le) hhi

private lemma swRootWire_isPathConnected_openPuncturedBase {g : ℕ} (hg : 0 < g) :
    IsPathConnected (swRootWireOpenPuncturedBase g) := by
  let z0 : Euc 2 := (1 / 2 : ℝ) • (r2bUnitCircle 0 : Euc 2)
  have hz0_norm : ‖z0‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_eq_one_of_boundaryS1, mul_one]
  have hz0_mem : z0 ∈ swRootWireOpenPuncturedBase g :=
    swRootWire_outerBase_mem hg hz0_norm.ge (by linarith)
  refine ⟨z0, hz0_mem, fun p hp => ?_⟩
  obtain ⟨q, hqlo, hqhi, hpq⟩ := swRootWire_join_outer hp
  obtain ⟨s, hs, hqs⟩ := swRootWire_join_circle hg hqlo hqhi
  let sUnit : BoundaryS1 := ⟨(2 : ℝ) • s, mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hs]; norm_num⟩
  obtain ⟨θ, _, _, hθ⟩ := s32c_exists_angle_boundaryS1 sUnit
  have hs_eq : (1 / 2 : ℝ) • (r2bUnitCircle θ : Euc 2) = s := by
    rw [hθ]; change (1 / 2 : ℝ) • ((2 : ℝ) • s) = s
    rw [smul_smul]; norm_num
  have hJoin_circle : JoinedIn (swRootWireOpenPuncturedBase g) z0 s := by
    refine ⟨{
      toFun := fun t => (1 / 2 : ℝ) • (r2bUnitCircle (t.1 * θ) : Euc 2)
      continuous_toFun :=
        (continuous_subtype_val.comp (r2bUnitCircle_continuous.comp
          (continuous_subtype_val.mul continuous_const))).const_smul (1 / 2 : ℝ)
      source' := by simp only [Set.Icc.coe_zero, zero_mul]; rfl
      target' := by simp only [Set.Icc.coe_one, one_mul]; exact hs_eq
    }, fun t => ?_⟩
    have hn : ‖(1 / 2 : ℝ) • (r2bUnitCircle (t.1 * θ) : Euc 2)‖ = 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_eq_one_of_boundaryS1, mul_one]
    exact swRootWire_outerBase_mem hg
      (by change (1 / 2 : ℝ) ≤ ‖(1 / 2 : ℝ) • (r2bUnitCircle (t.1 * θ) : Euc 2)‖; rw [hn])
      (by change ‖(1 / 2 : ℝ) • (r2bUnitCircle (t.1 * θ) : Euc 2)‖ < 1; rw [hn]; norm_num)
  exact hJoin_circle.trans (hpq.trans hqs).symm

/-- **Exact 5-Field `V3B` Stage-2 Branch Invariant (`SwRootWireV3BBranchOk`)**:
Weakens frozen `V0_03B` L161/164 (`openBody ∩ b_B = ∅`) to the exact unobstructed BKKPR
Fig. 15.6/16.12 non-separating interior-patch + fiber-constant `v6StepDKbB` contract:
1. `hTor_clear_bB`: every thinned donor torus handle `torusMap j₂` is disjoint from `v6StepDKbB Qv`.
2. `hOuter_clear_bB`: the outer base annulus `{1/2 ≤ ‖u‖ < 1}` is disjoint from `v6StepDKbB Qv`
   (matching `BdyV2_05B`'s seam collar near `s32cOrthoS1` verbatim).
3. `hSeam_clear_bB`: every puncture seam `‖u - punctureCenter g j₂‖ = punctureRadius g` is disjoint
   from `v6StepDKbB Qv`.
4. `hFiber_iff_bB`: `baseMap (u, v) ∈ v6StepDKbB Qv ↔ baseMap (u, 0) ∈ v6StepDKbB Qv` for every
   interior base point `u` (`‖u‖ < 1`, outside open puncture balls) and every normal fiber `v : ClosedD2`.
5. `hPath_clear_bB`: `{u ∈ swRootWireOpenPuncturedBase g | baseMap (u, 0) ∉ v6StepDKbB Qv}` is
   path-connected. -/
structure SwRootWireV3BBranchOk
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b) : Prop where
  hTor_clear_bB : ∀ j₂ : Fin st.toThickened.genus,
    Disjoint (st.torusMap j₂ '' modelPuncturedTorus4D) (v6StepDKbB Qv)
  hOuter_clear_bB : ∀ (u : Euc 2), (1 / 2 : ℝ) ≤ ‖u‖ → ‖u‖ < 1 →
    (∀ j₂ : Fin st.toThickened.genus,
      punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) →
    ∀ v : ClosedD2, st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv
  hSeam_clear_bB : ∀ (j₂ : Fin st.toThickened.genus) (u : Euc 2),
    ‖u‖ < 1 → ‖u - punctureCenter st.toThickened.genus j₂‖ = punctureRadius st.toThickened.genus →
    ∀ v : ClosedD2, st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv
  hFiber_iff_bB : ∀ (u : Euc 2), ‖u‖ < 1 →
    (∀ j₂ : Fin st.toThickened.genus,
      punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) →
    ∀ v : ClosedD2,
      st.baseMap (euc2ProdToEuc4 (u, v.1)) ∈ v6StepDKbB Qv ↔
      st.baseMap (euc2ProdToEuc4 (u, 0)) ∈ v6StepDKbB Qv
  hPath_clear_bB :
    IsPathConnected {u : Euc 2 | u ∈ swRootWireOpenPuncturedBase st.toThickened.genus ∧
      st.baseMap (euc2ProdToEuc4 (u, 0)) ∉ v6StepDKbB Qv}

private lemma swRootWire_attaching_mem_puncturedDiscBase {g : ℕ} (hg : 0 < g)
    (q : attachingRegion) : q.1 ∈ puncturedDiscBase g hg := by
  intro j
  have hnorm1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  by_contra! hlt
  have hq := punctureBall_norm_lt_quarter hg j hlt.le
  linarith

omit [SecondCountableTopology M] in
private lemma swRootWire_stage_basePt_not_bdry
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    {p : StandardHandle} (hp : p ∈ puncturedDiscBase st.toThickened.genus st.genus_pos)
    (hlt : ‖(p.1 : Euc 2)‖ < 1) :
    st.baseMap (handleToEuc4 p) ∉ Set.range b.map := by
  rintro ⟨q, hq⟩
  have hq_pb : q.1 ∈ puncturedDiscBase st.toThickened.genus st.genus_pos :=
    swRootWire_attaching_mem_puncturedDiscBase st.genus_pos q
  have hEq : st.baseMap (handleToEuc4 p) = st.baseMap (handleToEuc4 q.1) :=
    hq.symm.trans (st.agrees_b q).symm
  have h4 := st.injOn_base ⟨p, hp, rfl⟩ ⟨q.1, hq_pb, rfl⟩ hEq
  have h1 := congrArg (fun w => ‖(euc4ToEuc2Prod w).1‖) h4
  simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
  have hnorm1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  linarith

omit [SecondCountableTopology M] in
private lemma swRootWire_stage_torusPt_not_bdry
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    (j₂ : Fin st.toThickened.genus) {z : Euc4} (hz : z ∈ modelPuncturedTorus4D) :
    st.torusMap j₂ z ∉ Set.range b.map := by
  rintro ⟨q, hq⟩
  have hq_pb : q.1 ∈ puncturedDiscBase st.toThickened.genus st.genus_pos :=
    swRootWire_attaching_mem_puncturedDiscBase st.genus_pos q
  have hmem : st.torusMap j₂ z ∈
      st.baseMap '' (handleToEuc4 '' puncturedDiscBase st.toThickened.genus st.genus_pos) ∩
      st.torusMap j₂ '' modelPuncturedTorus4D :=
    ⟨⟨handleToEuc4 q.1, ⟨q.1, hq_pb, rfl⟩, (st.agrees_b q).trans hq⟩, ⟨z, hz, rfl⟩⟩
  rw [st.base_inter_torus j₂] at hmem
  rcases hmem with ⟨_, ⟨p, hp_seam, rfl⟩, hp_eq⟩
  have hp_pb := punctureSeam_subset_puncturedDiscBase st.genus_pos j₂ hp_seam
  have hEq : st.baseMap (handleToEuc4 p) = st.baseMap (handleToEuc4 q.1) :=
    hp_eq.trans (hq.symm.trans (st.agrees_b q).symm)
  have h4 := st.injOn_base ⟨p, hp_pb, rfl⟩ ⟨q.1, hq_pb, rfl⟩ hEq
  have h1 := congrArg (fun w => (euc4ToEuc2Prod w).1) h4
  simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
  have hrad : ‖(q.1.1 : Euc 2) - punctureCenter st.toThickened.genus j₂‖ ≤
      punctureRadius st.toThickened.genus := by
    rw [← h1]; exact le_of_eq hp_seam
  have hlt := punctureBall_norm_lt_quarter st.genus_pos j₂ hrad
  have hnorm1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  linarith

/-- **Strict Generalization of Frozen V3 (`swRootWireV3BBranchOk_of_openClear_bB`)**:
Any `SmoothModelSurfaceStage4D` whose open body `thickening \ Set.range b.map` is disjoint from
`v6StepDKbB Qv` unconditionally satisfies `SwRootWireV3BBranchOk Qv st`! -/
theorem swRootWireV3BBranchOk_of_openClear_bB
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b)
    (hClear : Disjoint (st.toThickened.thickening \ Set.range b.map) (v6StepDKbB Qv)) :
    SwRootWireV3BBranchOk Qv st := by
  have hBaseClear : ∀ (u : Euc 2), ‖u‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) →
      ∀ v : ClosedD2, st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv := by
    intro u hu hret v
    let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v)
    have hp_pb : p ∈ puncturedDiscBase st.toThickened.genus st.genus_pos := hret
    have hp_th : st.baseMap (handleToEuc4 p) ∈ st.toThickened.thickening := by
      rw [st.thickening_eq]; exact Or.inl ⟨handleToEuc4 p, ⟨p, hp_pb, rfl⟩, rfl⟩
    have hp_nb : st.baseMap (handleToEuc4 p) ∉ Set.range b.map :=
      swRootWire_stage_basePt_not_bdry st hp_pb hu
    exact Set.disjoint_left.mp hClear ⟨hp_th, hp_nb⟩
  refine
    { hTor_clear_bB := fun j₂ => ?_
      hOuter_clear_bB := fun u _ hu hret v => hBaseClear u hu hret v
      hSeam_clear_bB := fun j₂ u hu hseam v => by
        refine hBaseClear u hu (fun j' => ?_) v
        by_cases hj : j' = j₂
        · rw [hj, hseam]
        · have hdisj := swRootWire_punctureBalls_disjoint st.genus_pos hj
          by_contra! hlt
          exact Set.disjoint_left.mp hdisj (mem_closedBall_iff_norm.mpr hlt.le)
            (mem_closedBall_iff_norm.mpr hseam.le)
      hFiber_iff_bB := fun u hu hret v => by
        have h1 := hBaseClear u hu hret v
        have h0 := hBaseClear u hu hret ⟨0, mem_closedBall_self zero_le_one⟩
        exact ⟨fun h => (h1 h).elim, fun h => (h0 h).elim⟩
      hPath_clear_bB := ?_ }
  · rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hb
    have hth : st.torusMap j₂ z ∈ st.toThickened.thickening := by
      rw [st.thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, ⟨z, hz, rfl⟩⟩)
    exact Set.disjoint_left.mp hClear ⟨hth, swRootWire_stage_torusPt_not_bdry st j₂ hz⟩ hb
  · have hEq : {u : Euc 2 | u ∈ swRootWireOpenPuncturedBase st.toThickened.genus ∧
        st.baseMap (euc2ProdToEuc4 (u, 0)) ∉ v6StepDKbB Qv} =
        swRootWireOpenPuncturedBase st.toThickened.genus := by
      ext u; constructor
      · exact fun h => h.1
      · intro hu
        exact ⟨hu, hBaseClear u hu.1 (fun j₂ => (hu.2 j₂).le) ⟨0, mem_closedBall_self zero_le_one⟩⟩
    rw [hEq]
    exact swRootWire_isPathConnected_openPuncturedBase st.genus_pos

/-- **Unobstructed Path Alpha `V3B` Round-1 Witness (`SwRootWireV3BWitnessGen`)**:
Extends bare `V0Round1WitnessV2Gen` with the 5-field `SwRootWireV3BBranchOk` invariant on every
Stage-2 `GA` and `GB` branch. -/
structure SwRootWireV3BWitnessGen
    {η η_branch : ControlRadius} (η_r1 η_body : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch) : Type where
  toV2 : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2_r1
  hGA_v3b : ∀ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus),
    SwRootWireV3BBranchOk Qv (S2_r1.GA l j).stage
  hGB_v3b : ∀ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus),
    SwRootWireV3BBranchOk Qv (S2_r1.GB l j).stage

/-- Canonical-radius alias for `SwRootWireV3BWitnessGen`. -/
abbrev SwRootWireV3BWitness
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)) : Type :=
  SwRootWireV3BWitnessGen (extra05_r1CapRadius η_fill)
    (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega)) Qv hLift S1 S2_r1

/-- Every frozen `V0Round1WitnessV3Gen` immediately upgrades to `SwRootWireV3BWitnessGen`. -/
def swRootWireV3BWitness_of_v3
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    (W3 : V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2_r1) :
    SwRootWireV3BWitnessGen η_r1 η_body Qv hLift S1 S2_r1 where
  toV2 := W3.toV2
  hGA_v3b := fun l j => swRootWireV3BBranchOk_of_openClear_bB Qv (S2_r1.GA l j).stage <| by
    rw [← bdyV2_height1_bodyCarrier_eq (S2_r1.GA l j)]
    exact (W3.openBody_clear_v6KbB l j).1
  hGB_v3b := fun l j => swRootWireV3BBranchOk_of_openClear_bB Qv (S2_r1.GB l j).stage <| by
    rw [← bdyV2_height1_bodyCarrier_eq (S2_r1.GB l j)]
    exact (W3.openBody_clear_v6KbB l j).2

end V3BContract

/-! ## Section 2: Polymorphic `V3B` `Sub3.2 → Sub3 → hP1A_v3 → poincare_4d_topological` Root Backbone -/

section V3BRootBackbone

/-- Polymorphic extra `V3B` predicate on top of bare `V0Round1WitnessV2` (allows any Path Alpha
`V3B` formulation — `SwRootWireV3BWitness`, finite interior discs, or custom `SwV3BSub32` fields —
to wire directly into untouched frozen `Poincare4DModern.Core.hP1A_v3` and `poincare_4d_topological`). -/
abbrev SwRootWireV3BPred :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)),
    V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1 → Prop

/-- Concrete `SwRootWireV3BPred` for the 5-field `SwRootWireV3BBranchOk` invariant. -/
def SwRootWireV3B5FieldPred : SwRootWireV3BPred :=
  fun _ _ _ _ _ _ _ _ _ _ Qv _ _S1 S2_r1 _ =>
    (∀ l j, SwRootWireV3BBranchOk Qv (S2_r1.GA l j).stage) ∧
    (∀ l j, SwRootWireV3BBranchOk Qv (S2_r1.GB l j).stage)

/-- Path Alpha `Sub2.5` producer contract for any `V3B` predicate `P_V3B` (receives angular-reserve
`V0Stage1ClearV3_ClosedLoc` + `Sub24ProtStage1HalfwayNeck` + `sep` unconditionally supplied by
`SwRootWire_02`). -/
def SwRootWireV3BSub25Supply (P_V3B : SwRootWireV3BPred) : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (outCaps : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
      (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        V0Stage1ClearV3_ClosedLoc ε
          ((outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
            cdxUltra25B_angularReserveUnion Qv) S1 →
        Sub24ProtStage1HalfwayNeck Qv hLift S1 →
        Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) →
        ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
          ∃ W2 : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1,
            P_V3B η_fill Qv hLift S1 S2_r1 W2

/-- Variant of `SwRootWireV3BSub25Supply` additionally supplying `Sub24ProtStage3Extra`. -/
def SwRootWireV3BSub25SupplyExtra (P_V3B : SwRootWireV3BPred) : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (outCaps : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
      (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        V0Stage1ClearV3_ClosedLoc ε
          ((outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
            cdxUltra25B_angularReserveUnion Qv) S1 →
        Sub24ProtStage1HalfwayNeck Qv hLift S1 →
        Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) →
        ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
          ∃ W2 : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1,
            P_V3B η_fill Qv hLift S1 S2_r1 W2

lemma swRootWire_v3b_sub25SupplyExtra_of_full {P_V3B : SwRootWireV3BPred}
    (h25 : SwRootWireV3BSub25Supply P_V3B) :
    SwRootWireV3BSub25SupplyExtra P_V3B :=
  fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift hEx oc probe _ hε hεA S1 hClear hHalf hSep =>
    h25 η_fill Qv hLift hEx.toFull oc probe hε hεA S1 hClear hHalf hSep

/-- Path Alpha `Sub3.2` consumer contract for any `V3B` predicate `P_V3B` (takes bare `W2` +
`P_V3B ... W2` + `Sub3.1`'s `S'` and outputs untouched `BdyV2Round2TubedWhitneyFamily`). -/
def SwRootWireV3BSub32Closer (P_V3B : SwRootWireV3BPred) : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (ownProbe : S2BOwnBaseProbe Qv hLift)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      (∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe) →
      (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) →
      SwarmV5.SwarmOblig2BStage1KindClear S1 →
      V0Stage1ExtClear S1 →
      ∀ (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
        (W2 : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1),
        P_V3B η_fill Qv hLift S1 S2_r1 W2 →
        ∀ (S' : V0SecondSphereFamilyForeignBase η_fill Qv hLift S1 S2_r1 W2.M_B),
          (∀ m k : Qv.Q.S.κ,
            Disjoint (Set.range (S'.sphere m).core)
              (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
               Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map)) →
          Nonempty (BdyV2Round2TubedWhitneyFamily η_fill Qv hLift S1 S2_r1)

/-- **Automatic `Sub3.1 + Sub3.2(V3B) + Sub3.3 + Sub3.4` Assembly**:
Turns ANY `SwRootWireV3BSub32Closer P_V3B` directly into full `SwarmRound2ExactCoreUpdateData`
using untouched compiled `V0_02B`, `BdyV2_02`, and `V0_01B`! -/
theorem swRootWire_v3b_sub3_of_sub32Closer
    {P_V3B : SwRootWireV3BPred}
    (h32 : SwRootWireV3BSub32Closer P_V3B)
    (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hTorNS : ∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k))
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (W2 : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1)
    (hV3B : P_V3B η_fill Qv hLift S1 S2_r1 W2) :
    Nonempty (SwarmV5.SwarmRound2ExactCoreUpdateData
      (η_branch := SwarmV5.swarmGuidePieceRadius η_fill)
      (η_capB := chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega))
      S2_r1) := by
  obtain ⟨S', hCapClear⟩ :=
    swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_capBdyClear_extraFull
      η_fill Qv hLift hFull S1 hTorNS S2_r1 W2
  obtain ⟨D'⟩ :=
    h32 η_fill Qv hLift hFull ownProbe S1 hS1_own hTorNS hKind hExt S2_r1 W2 hV3B S' hCapClear
  obtain ⟨sep⟩ := bdyV2_sub33_round2SeparatedCores_finWhitney η_fill Qv hLift S1 S2_r1 D'
  have hle : ∀ t : HalfLine,
      chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega) t ≤
        SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill) t := fun t =>
    (chainControlRadius_le_self _ (by omega) t).trans
      ((chainControlRadius_le_self _ (by omega) t).trans
        (chainControlRadius_le_self _ (by omega) t))
  exact swarmP1AF3_V0_sub3_4_coreUpdatePackaging_v2 S2_r1
    (fun k j => ⟨hasControlDiameter_mono_radius hle (W2.hBody_small k j).1,
      hasControlDiameter_mono_radius hle (W2.hBody_small k j).2⟩) sep

/-- **PATH ALPHA MASTER ROOT ENDPOINT (`swRootWire_hP1A_v3_of_v3b_extra`)**:
Combines unconditionally sealed Slot 1 (`SwRootWire_02`) + ANY matching `(SwRootWireV3BSub25SupplyExtra,
SwRootWireV3BSub32Closer)` + unconditionally closed `Sub3.1/3.3/3.4` + `Sub4..6` directly into
**untouched frozen `Poincare4DModern.Core.hP1A_v3`**! -/
theorem swRootWire_hP1A_v3_of_v3b_extra
    {P_V3B : SwRootWireV3BPred}
    (h25 : SwRootWireV3BSub25SupplyExtra P_V3B)
    (h32 : SwRootWireV3BSub32Closer P_V3B) :
    Poincare4DModern.Core.hP1A_v3 := by
  refine sub24Prot_hP1A_v3_of_torusExtraBodyDisc ?_
  classical
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  obtain ⟨oc, probe, ε, hε_bounds, hε_capA, S1, hClearV3_CL, hHalfway, hSep⟩ :=
    swRootWire_sub24MonotoneAngularSupply_uncond η_fill Qv hLift hEx
  obtain ⟨S2_r1, W2, hV3B⟩ :=
    h25 η_fill Qv hLift hEx oc probe hε_bounds hε_capA S1 hClearV3_CL hHalfway hSep
  have hClearCore := v0Stage1ClearV3_closedLoc_mono_Z Set.subset_union_left hClearV3_CL
  obtain ⟨ownProbe, hS1_own⟩ := hClearCore.1.2.2.2
  obtain ⟨U⟩ :=
    swRootWire_v3b_sub3_of_sub32Closer h32 η_fill Qv hLift hEx.toFull ownProbe S1 hS1_own
      hClearCore.1.1.2.1 hClearCore.1.1.2.2.1 hClearCore.1.2.1 S2_r1 W2 hV3B
  obtain ⟨S2', D_round2, hTor, hS2c⟩ :=
    swarmP1AExtra_sub4_round2ContractionSpheres_uncond η_fill S2_r1 U
  obtain ⟨A, hA_eq, hB_eq, ⟨hPieces⟩, hTight⟩ :=
    swarmP1AExtra_sub5_basisAttachments_uncond η_fill S1 S2'
  have hFresh :=
    swarmP1AExtra_sub6_freshDualData_uncond η_fill Qv S1 S2' A hA_eq hB_eq hPieces hTight D_round2 hTor hS2c
  exact ⟨S1.δ, S1.B, S1.ρ, S1.t, A, ⟨hPieces⟩, hFresh⟩

/-- **PATH ALPHA MASTER ROOT ENDPOINT (`swRootWire_hP1A_v3_of_v3b`)**:
Direct `SwarmP1AStage3ExtraFull` specialization into untouched frozen `Poincare4DModern.Core.hP1A_v3`! -/
theorem swRootWire_hP1A_v3_of_v3b
    {P_V3B : SwRootWireV3BPred}
    (h25 : SwRootWireV3BSub25Supply P_V3B)
    (h32 : SwRootWireV3BSub32Closer P_V3B) :
    Poincare4DModern.Core.hP1A_v3 :=
  swRootWire_hP1A_v3_of_v3b_extra (swRootWire_v3b_sub25SupplyExtra_of_full h25) h32

/-- Concrete 5-field `SwRootWireV3BWitness` specialization into untouched frozen `hP1A_v3`. -/
theorem swRootWire_hP1A_v3_of_v3bWitness
    (h25 : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq_v5 Qv),
      SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
      ∀ (outCaps : Sub24OutwardCaps Qv hLift)
        (probe : Sub24ForeignBaseProbe Qv hLift)
        {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
        (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
        (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
        ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
          V0Stage1ClearV3_ClosedLoc ε
            ((outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
              cdxUltra25B_angularReserveUnion Qv) S1 →
          Sub24ProtStage1HalfwayNeck Qv hLift S1 →
          Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) →
          ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
            Nonempty (SwRootWireV3BWitness η_fill Qv hLift S1 S2_r1))
    (h32 : SwRootWireV3BSub32Closer SwRootWireV3B5FieldPred) :
    Poincare4DModern.Core.hP1A_v3 :=
  swRootWire_hP1A_v3_of_v3b (P_V3B := SwRootWireV3B5FieldPred)
    (fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift hFull oc probe _ hε hεA S1 hClear hHalf hSep => by
      obtain ⟨S2_r1, ⟨W⟩⟩ := h25 η_fill Qv hLift hFull oc probe hε hεA S1 hClear hHalf hSep
      exact ⟨S2_r1, W.toV2, W.hGA_v3b, W.hGB_v3b⟩)
    h32

/-- Kernel sanity check: frozen `V0Round1WitnessV3` satisfies `SwRootWireV3BSub32Closer` via
compiled `S32C_07B2.s32c_sub32V3Own_uncond`. -/
theorem swRootWire_v3b_sub32Closer_of_frozenV3 :
    SwRootWireV3BSub32Closer
      (fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift S1 S2_r1 W2 =>
        ∃ W3 : V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1, W3.toV2 = W2) := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull ownProbe S1 hS1_own hTorNS hKind hExt
    S2_r1 W2 ⟨W3, hEq⟩ S' hCapClear
  subst hEq
  exact s32c_sub32V3Own_uncond η_fill Qv hLift hFull ownProbe S1 hS1_own hTorNS hKind hExt
    S2_r1 W3 S' hCapClear

end V3BRootBackbone

/-! ## Section 3: `b_B`-Free Carrier-Only `V0Round1WitnessV2` Assembler & Free `.localFill` V3B -/

section CarrierToV2

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

/-- **`b_B`-Free Carrier-Only `V0Round1WitnessV2` Assembler (`swRootWire_v2_round1_of_carrier_resolution`)**:
Exact `b_B`-free companion to `CdxUltra25_41.cdxUltra25_round1_of_carrier_resolution` (NO `hOpen_bB`
hypothesis!), returning `S2_r1`, exact `totalBodyEnv` / `totalOpenCapsEnv` / `Extra05EBranchChildrenMatch`
inclusions, free `SwRootWireV3BBranchOk` on every `.localFill` branch, AND literal `V0Round1WitnessV2`! -/
theorem swRootWire_v2_round1_of_carrier_resolution
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (R : CdxUltra25CarrierBranchResolution S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (hBody_diam : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      HasControlDiameter r (extra05E_r1BodyRadius η_fill) (cdxUltra25_carrierPush (sep := sep) R x).bodyEnv)
    (hExact : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (m : Qv.Q.S.κ),
      Disjoint (cdxUltra25_carrierPush (sep := sep) R x).bodyEnv (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)))
    (hCresc : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (m : Qv.Q.S.κ),
      Disjoint (cdxUltra25_carrierPush (sep := sep) R x).bodyEnv ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent))
    (hParTop : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
      (G_br : SmoothModelGrope4D (extra05E_sub25_parBdry x) 1),
      Extra05EBranchChildrenMatch (cdxUltra25_carrierPush (sep := sep) R x) G_br →
      G_br.openCapsCarrier ⊆ (cdxUltra25_carrierPush (sep := sep) R x).openCapsEnv →
      (∀ i, CdxUltra25TopCapGood (sep := sep) (G_br.childA i)) ∧
      (∀ i, CdxUltra25TopCapGood (sep := sep) (G_br.childB i))) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      (∀ k j, (S2_r1.GA k j).bodyCarrier ⊆ R.totalBodyEnv k (.inl j)) ∧
      (∀ k j, (S2_r1.GB k j).bodyCarrier ⊆ R.totalBodyEnv k (.inr j)) ∧
      (∀ k j, (S2_r1.GA k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inl j)) ∧
      (∀ k j, (S2_r1.GB k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inr j)) ∧
      (∀ k j (h : S1.isParTorus k (j.cast (R.hG_eq k))),
        Extra05EBranchChildrenMatch (R.branchA k j h) (S2_r1.GA k j) ∧
        Extra05EBranchChildrenMatch (R.branchB k j h) (S2_r1.GB k j)) ∧
      (∀ k j, ¬ S1.isParTorus k (j.cast (sep.hG_eq k)) →
        SwRootWireV3BBranchOk Qv (S2_r1.GA k j).stage ∧
        SwRootWireV3BBranchOk Qv (S2_r1.GB k j).stage) ∧
      Nonempty (V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1) := by
  classical
  let B_push := cdxUltra25_carrierPush (sep := sep) R
  have hLoopLe : ∀ t, stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      SwarmV5.swarmGuidePieceRadius η_fill t := fun t =>
    (extra05E_loopFill_twoRoundEta_le η_fill t).trans <|
      (extra05E_twoRoundEta_le_thousandth_r1Whit η_fill t).trans <|
      (show (1 / 1000 : ℝ) * extra05_r1WhitRadius η_fill t ≤ extra05_r1WhitRadius η_fill t by
        linarith [(extra05_r1WhitRadius η_fill).pos t]).trans <|
      (show extra05_r1WhitRadius η_fill t ≤ extra05_r1CapRadius η_fill t by
        rw [extra05E_r1Whit_eq_twelfth_r1Cap η_fill t]
        linarith [(extra05_r1CapRadius η_fill).pos t]).trans <|
      (extra05E_r1Cap_le_topCapRadius η_fill t).trans <|
      (extra05_topCap_le_branchSub η_fill t).trans
        (SwarmV5.swarmTwoRoundBranchSubRadius_le (SwarmV5.swarmGuidePieceRadius η_fill) t)
  obtain ⟨S2_r1, hGA_body, hGB_body, hGA_open, hGB_open, hChildren⟩ :=
    cdxUltra25_stage2_of_carrier_branches_with_children S1 hLoopLe R
  have hLocBall_diam (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus)
      (hnp : ¬ S1.isParTorus l (j.cast (sep.hG_eq l))) :
      HasControlDiameter r (stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill))
        ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C l).u (j.cast (sep.hG_eq l))‖ < (S1.δ l).1 (j.cast (sep.hG_eq l)) ∧
          (p.2 : Euc 2) ∈ OpenD2})) := by
    cases hk : S1.kind l (j.cast (sep.hG_eq l)) with
    | parallelTorus => exact False.elim (hnp (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
    | localFill _ _ _ _ _ _ _ hsm => exact hsm
  have hLoop_le_body : ∀ t, stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      extra05E_r1BodyRadius η_fill t := fun t =>
    (extra05E_loopFill_twoRoundEta_le η_fill t).trans <|
      (extra05E_twoRoundEta_le_thousandth_chain3_body η_fill t).trans <|
      (show (1 / 1000 : ℝ) * chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega) t ≤
        chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega) t by
        linarith [(chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega)).pos t]).trans
        (chainControlRadius_le_self _ (by omega) t)
  have hLoop_le_r1Cap : ∀ t, stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      extra05_r1CapRadius η_fill t := fun t =>
    (extra05E_loopFill_twoRoundEta_le η_fill t).trans <|
      (extra05E_twoRoundEta_le_thousandth_r1Whit η_fill t).trans <|
      (show (1 / 1000 : ℝ) * extra05_r1WhitRadius η_fill t ≤ extra05_r1WhitRadius η_fill t by
        linarith [(extra05_r1WhitRadius η_fill).pos t]).trans <| by
        rw [extra05E_r1Whit_eq_twelfth_r1Cap η_fill t]
        linarith [(extra05_r1CapRadius η_fill).pos t]
  have hLocBall_clear_Zextra (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus)
      (hnp : ¬ S1.isParTorus l (j.cast (sep.hG_eq l))) :
      Disjoint
        ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C l).u (j.cast (sep.hG_eq l))‖ < (S1.δ l).1 (j.cast (sep.hG_eq l)) ∧
          (p.2 : Euc 2) ∈ OpenD2}))
        (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) := by
    have hkj := hClear.2.2.2.1 l (j.cast (sep.hG_eq l))
    cases hk : S1.kind l (j.cast (sep.hG_eq l)) with
    | parallelTorus => exact False.elim (hnp (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
    | localFill =>
      rw [hk] at hkj
      exact hkj.1.mono (Set.image_mono (Set.image_mono fun p hp => hp.1.le))
        (subset_union_left.trans subset_union_left)
  have hLocBall_clear_exact (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus)
      (hnp : ¬ S1.isParTorus l (j.cast (sep.hG_eq l))) (m : Qv.Q.S.κ) :
      Disjoint
        ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C l).u (j.cast (sep.hG_eq l))‖ < (S1.δ l).1 (j.cast (sep.hG_eq l)) ∧
          (p.2 : Euc 2) ∈ OpenD2}))
        (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) :=
    (sep.hM1_clear_localFill_closed m l (j.cast (sep.hG_eq l)) hnp).mono
      (Set.image_mono (Set.image_mono fun p hp => hp.1.le)) subset_union_right
  have hCapBdy_sub_outCaps (m : Qv.Q.S.κ) :
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ⊆
        outCaps.toF3S2.clean.carrierUnion := by
    have hA : Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ⊆
        Set.range (outCaps.toF3S2.clean.capA m).disc.framing := by
      rintro _ ⟨p, rfl⟩; exact ⟨p.1, (outCaps.toF3S2.clean.capA m).disc.agrees_boundary p⟩
    have hB : Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ⊆
        Set.range (outCaps.toF3S2.clean.capB m).disc.framing := by
      rintro _ ⟨p, rfl⟩; exact ⟨p.1, (outCaps.toF3S2.clean.capB m).disc.agrees_boundary p⟩
    exact (union_subset_union hA hB).trans
      (Set.subset_iUnion (fun k =>
        Set.range (outCaps.toF3S2.clean.capA k).disc.framing ∪
        Set.range (outCaps.toF3S2.clean.capB k).disc.framing) m)
  have hTop_all (t : Extra05TopCapIdx S2_r1) :
      HasControlDiameter r (extra05_r1CapRadius η_fill) (Set.range (extra05_topCap S2_r1 t).disc.framing) ∧
      (∀ m, Disjoint ((extra05_topCap S2_r1 t).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)) ∧
      (∀ m, Disjoint (Set.range (extra05_topCap S2_r1 t).disc.core)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) ∧
      (∀ m (u v : ClosedD2), (extra05_topCap S2_r1 t).disc.core u = (sep.M_B1 m).disc.core v →
        ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2) ∧
      (∀ m (u v : ClosedD2), (extra05_topCap S2_r1 t).disc.core u = (sep.M_B1 m).disc.core v →
        IsManifoldTransverseAt 4 (discCoreMap4D (extra05_topCap S2_r1 t).disc)
          (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1) ∧
      (∀ m, Nonempty (SwarmV5.SwarmFilledPairing r (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)
        (extra05_topCap S2_r1 t).disc.core (sep.M_B1 m).disc.core
        {p : ClosedD2 × ClosedD2 | (extra05_topCap S2_r1 t).disc.core p.1 = (sep.M_B1 m).disc.core p.2}
        (fun p => manifoldTransverseSign4D P.orient
          (discCoreMap4D (extra05_topCap S2_r1 t).disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1))) := by
    have hDisj_trivial {b' : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
        (C' : SmoothCap4D b') (m : Qv.Q.S.κ)
        (hD : Disjoint (Set.range C'.disc.core) (Set.range (sep.M_B1 m).disc.core)) :
        (∀ u v : ClosedD2, C'.disc.core u = (sep.M_B1 m).disc.core v →
          ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2) ∧
        (∀ u v : ClosedD2, C'.disc.core u = (sep.M_B1 m).disc.core v →
          IsManifoldTransverseAt 4 (discCoreMap4D C'.disc) (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1) ∧
        Nonempty (SwarmV5.SwarmFilledPairing r (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)
          C'.disc.core (sep.M_B1 m).disc.core
          {p : ClosedD2 × ClosedD2 | C'.disc.core p.1 = (sep.M_B1 m).disc.core p.2}
          (fun p => manifoldTransverseSign4D P.orient
            (discCoreMap4D C'.disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1)) := by
      have hNe : ∀ u v : ClosedD2, C'.disc.core u ≠ (sep.M_B1 m).disc.core v := fun u v hEq =>
        Set.disjoint_left.mp hD ⟨u, rfl⟩ ⟨v, hEq.symm⟩
      exact ⟨fun u v h => (hNe u v h).elim, fun u v h => (hNe u v h).elim,
        ⟨(extra05E_capPairInZ_of_disjoint P.orient (extra05_r1CapRadius η_fill)
          (v0Stage4Obs Qv) ∅ C' (sep.M_B1 m) hD).choose⟩⟩
    have hExact_sub_MB (m : Qv.Q.S.κ) :
        Set.range (sep.M_B1 m).disc.core ⊆ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m) :=
      subset_union_right
    have hExact_sub_NS (m : Qv.Q.S.κ) :
        SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ⊆
          SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m) := by
      rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)]
      exact subset_union_left
    rcases t with ⟨l, j, branchIsB, capIsB, i⟩
    by_cases hpar : S1.isParTorus l (j.cast (sep.hG_eq l))
    · cases branchIsB
      · have hOpen_br : (S2_r1.GA l j).openCapsCarrier ⊆ (B_push ⟨l, ⟨.inl j, hpar⟩⟩).openCapsEnv := by
          have h := hGA_open l j; unfold CdxUltra25CarrierBranchResolution.totalOpenCapsEnv at h
          dsimp only at h; split_ifs at h with hp; exact h; exact (hp hpar).elim
        have hRes := hParTop ⟨l, ⟨.inl j, hpar⟩⟩ (S2_r1.GA l j) (hChildren l j hpar).1 hOpen_br
        cases capIsB
        · exact hRes.1 i
        · exact hRes.2 i
      · have hOpen_br : (S2_r1.GB l j).openCapsCarrier ⊆ (B_push ⟨l, ⟨.inr j, hpar⟩⟩).openCapsEnv := by
          have h := hGB_open l j; unfold CdxUltra25CarrierBranchResolution.totalOpenCapsEnv at h
          dsimp only at h; split_ifs at h with hp; exact h; exact (hp hpar).elim
        have hRes := hParTop ⟨l, ⟨.inr j, hpar⟩⟩ (S2_r1.GB l j) (hChildren l j hpar).2 hOpen_br
        cases capIsB
        · exact hRes.1 i
        · exact hRes.2 i
    · let LB : Set M := (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C l).u (j.cast (sep.hG_eq l))‖ < (S1.δ l).1 (j.cast (sep.hG_eq l)) ∧
        (p.2 : Euc 2) ∈ OpenD2})
      have hFram_sub : Set.range (extra05_topCap S2_r1 ⟨l, j, branchIsB, capIsB, i⟩).disc.framing ⊆ LB := by
        have hBA : (S2_r1.GA l j).bodyCarrier ⊆ LB := by
          have h := hGA_body l j; unfold CdxUltra25CarrierBranchResolution.totalBodyEnv at h
          simpa [hpar, LB] using h
        have hBB : (S2_r1.GB l j).bodyCarrier ⊆ LB := by
          have h := hGB_body l j; unfold CdxUltra25CarrierBranchResolution.totalBodyEnv at h
          simpa [hpar, LB] using h
        have hOA : (S2_r1.GA l j).openCapsCarrier ⊆ LB := by
          have h := hGA_open l j; unfold CdxUltra25CarrierBranchResolution.totalOpenCapsEnv at h
          simpa [hpar, LB] using h
        have hOB : (S2_r1.GB l j).openCapsCarrier ⊆ LB := by
          have h := hGB_open l j; unfold CdxUltra25CarrierBranchResolution.totalOpenCapsEnv at h
          simpa [hpar, LB] using h
        cases branchIsB <;> cases capIsB
        · exact ((extra05_height1_childFraming_sub (S2_r1.GA l j)).1 i).trans (union_subset hBA hOA)
        · exact ((extra05_height1_childFraming_sub (S2_r1.GA l j)).2 i).trans (union_subset hBA hOA)
        · exact ((extra05_height1_childFraming_sub (S2_r1.GB l j)).1 i).trans (union_subset hBB hOB)
        · exact ((extra05_height1_childFraming_sub (S2_r1.GB l j)).2 i).trans (union_subset hBB hOB)
      have hCore_sub : Set.range (extra05_topCap S2_r1 ⟨l, j, branchIsB, capIsB, i⟩).disc.core ⊆ LB :=
        ((extra05_topCap S2_r1 _).disc.range_core_subset).trans hFram_sub
      refine ⟨(hasControlDiameter_mono_radius hLoop_le_r1Cap (hLocBall_diam l j hpar)).mono hFram_sub,
        fun m => (hLocBall_clear_Zextra l j hpar).mono
          ((Set.image_subset_range _ _).trans hCore_sub)
          ((hCapBdy_sub_outCaps m).trans (subset_union_left.trans subset_union_left)),
        fun m => (hLocBall_clear_exact l j hpar m).mono hCore_sub (hExact_sub_NS m),
        fun m => (hDisj_trivial _ m ((hLocBall_clear_exact l j hpar m).mono hCore_sub (hExact_sub_MB m))).1,
        fun m => (hDisj_trivial _ m ((hLocBall_clear_exact l j hpar m).mono hCore_sub (hExact_sub_MB m))).2.1,
        fun m => (hDisj_trivial _ m ((hLocBall_clear_exact l j hpar m).mono hCore_sub (hExact_sub_MB m))).2.2⟩
  have hTop_lf : LocallyFinite fun t : Extra05TopCapIdx S2_r1 =>
      Set.range (extra05_topCap S2_r1 t).disc.core := by
    let a₀ : attachingRegion := extra05E_baseAttPt
    let brCar (t : Extra05TopCapIdx S2_r1) : Set M :=
      match t with
      | ⟨l, j, false, _, _⟩ => (S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GA l j).openCapsCarrier
      | ⟨l, j, true, _, _⟩ => (S2_r1.GB l j).bodyCarrier ∪ (S2_r1.GB l j).openCapsCarrier
    have hBr_lf : LocallyFinite brCar := by
      refine extra05E_lf_of_finite_fiber_and_control (η := SwarmV5.swarmGuidePieceRadius η_fill) P.continuous_r P.proper_r
        (fun t : Extra05TopCapIdx S2_r1 => t.1) (fun l => ?_)
        (extra05E_stage1_thickening_lf S1) (fun t => ?_) (fun t => ?_)
      · let Fib := Σ (j : Fin (S1.T l).stage.toThickened.genus) (branchIsB : Bool) (_capIsB : Bool),
          Fin (if branchIsB then (S2_r1.GB l j).stage.toThickened.genus
               else (S2_r1.GA l j).stage.toThickened.genus)
        let f : Fib → Extra05TopCapIdx S2_r1 := fun q => ⟨l, q⟩
        have : Finite Fib := inferInstance
        refine (Set.finite_range f).subset ?_
        rintro ⟨l', q⟩ hl'
        change l' = l at hl'; subst hl'; exact ⟨q, rfl⟩
      · rcases t with ⟨l, j, false | true, _, _⟩
        · exact ⟨((S1.T l).stage.toThickened.basisA j).map a₀,
            Or.inl (((S2_r1.GA l j).stage.toThickened.bdry_subset.trans
              (subset_union_left.trans subset_union_left)) ⟨a₀, rfl⟩),
            (S1.T l).stage.toThickened.basisA_subset j ⟨a₀, rfl⟩⟩
        · exact ⟨((S1.T l).stage.toThickened.basisB j).map a₀,
            Or.inl (((S2_r1.GB l j).stage.toThickened.bdry_subset.trans
              (subset_union_left.trans subset_union_left)) ⟨a₀, rfl⟩),
            (S1.T l).stage.toThickened.basisB_subset j ⟨a₀, rfl⟩⟩
      · rcases t with ⟨l, j, false | true, _, _⟩
        · exact S2_r1.branchSmall l (.inl j)
        · exact S2_r1.branchSmall l (.inr j)
    refine hBr_lf.subset fun t => ?_
    rcases t with ⟨l, j, false | true, false | true, i⟩
    · exact ((S2_r1.GA l j).childA i).disc.range_core_subset.trans
        ((extra05_height1_childFraming_sub (S2_r1.GA l j)).1 i)
    · exact ((S2_r1.GA l j).childB i).disc.range_core_subset.trans
        ((extra05_height1_childFraming_sub (S2_r1.GA l j)).2 i)
    · exact ((S2_r1.GB l j).childA i).disc.range_core_subset.trans
        ((extra05_height1_childFraming_sub (S2_r1.GB l j)).1 i)
    · exact ((S2_r1.GB l j).childB i).disc.range_core_subset.trans
        ((extra05_height1_childFraming_sub (S2_r1.GB l j)).2 i)
  have hMB_core_lf : LocallyFinite fun m : Qv.Q.S.κ => Set.range (sep.M_B1 m).disc.core :=
    (extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset
  obtain ⟨Z_fill_r2, hZfill_cl, hZfill_disj, hTop_pair⟩ :=
    extra05E_closed_Zfill_of_pairings (extra05_topCap S2_r1) sep.M_B1 P.orient
      P.continuous_r P.proper_r (extra05_r1CapRadius η_fill)
      hTop_lf hMB_core_lf (fun t m => (hTop_all t).2.2.2.2.2 m)
  have hWhit_le_r1Cap : ∀ t, extra05_r1WhitRadius η_fill t ≤ extra05_r1CapRadius η_fill t := fun t => by
    rw [extra05E_r1Whit_eq_twelfth_r1Cap η_fill t]
    linarith [(extra05_r1CapRadius η_fill).pos t]
  have hRetBase_outCaps : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) outCaps.toF3S2.clean.carrierUnion :=
    fun l => (hClear.2.2.2.2.1 l).mono_right (subset_union_left.trans subset_union_left)
  have hRetBase_probe : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) probe.Z_probe :=
    fun l => (hClear.2.2.2.2.1 l).mono_right (subset_union_right.trans subset_union_left)
  have hBody_props (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) :
      (∀ k, Disjoint (S2_r1.GA l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k)) ∧
            Disjoint (S2_r1.GB l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k))) ∧
      (∀ m, Disjoint ((S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GB l j).bodyCarrier)
        ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)) ∧
      (HasControlDiameter r (extra05E_r1BodyRadius η_fill) (S2_r1.GA l j).bodyCarrier ∧
       HasControlDiameter r (extra05E_r1BodyRadius η_fill) (S2_r1.GB l j).bodyCarrier) := by
    by_cases hpar : S1.isParTorus l (j.cast (sep.hG_eq l))
    · let xA : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨l, ⟨.inl j, hpar⟩⟩
      let xB : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨l, ⟨.inr j, hpar⟩⟩
      have hSubA : (S2_r1.GA l j).bodyCarrier ⊆ (B_push xA).bodyEnv := by
        have h := hGA_body l j; unfold CdxUltra25CarrierBranchResolution.totalBodyEnv at h
        dsimp only at h; split_ifs at h with hp; exact h; exact (hp hpar).elim
      have hSubB : (S2_r1.GB l j).bodyCarrier ⊆ (B_push xB).bodyEnv := by
        have h := hGB_body l j; unfold CdxUltra25CarrierBranchResolution.totalBodyEnv at h
        dsimp only at h; split_ifs at h with hp; exact h; exact (hp hpar).elim
      refine ⟨fun k => ⟨(hExact xA k).mono_left hSubA, (hExact xB k).mono_left hSubB⟩,
        fun m => Disjoint.union_left ((hCresc xA m).mono_left hSubA) ((hCresc xB m).mono_left hSubB),
        ⟨(hBody_diam xA).mono hSubA, (hBody_diam xB).mono hSubB⟩⟩
    · let LB : Set M := (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C l).u (j.cast (sep.hG_eq l))‖ < (S1.δ l).1 (j.cast (sep.hG_eq l)) ∧
        (p.2 : Euc 2) ∈ OpenD2})
      have hSubA : (S2_r1.GA l j).bodyCarrier ⊆ LB := by
        have h := hGA_body l j; unfold CdxUltra25CarrierBranchResolution.totalBodyEnv at h
        simpa [hpar, LB] using h
      have hSubB : (S2_r1.GB l j).bodyCarrier ⊆ LB := by
        have h := hGB_body l j; unfold CdxUltra25CarrierBranchResolution.totalBodyEnv at h
        simpa [hpar, LB] using h
      have hLB_diam : HasControlDiameter r (extra05E_r1BodyRadius η_fill) LB :=
        hasControlDiameter_mono_radius hLoop_le_body (hLocBall_diam l j hpar)
      refine ⟨fun k => ⟨(hLocBall_clear_exact l j hpar k).mono_left hSubA,
          (hLocBall_clear_exact l j hpar k).mono_left hSubB⟩,
        fun m => (hLocBall_clear_Zextra l j hpar).mono (union_subset hSubA hSubB)
          ((Set.subset_iUnion (fun k => (Qv.Q.cornerChart k).chart.scaledEmbed '' v0ModelArchedCrescent) m).trans
            subset_union_right),
        ⟨hLB_diam.mono hSubA, hLB_diam.mono hSubB⟩⟩
  have hLoc_v3b (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus)
      (hnp : ¬ S1.isParTorus l (j.cast (sep.hG_eq l))) :
      SwRootWireV3BBranchOk Qv (S2_r1.GA l j).stage ∧
      SwRootWireV3BBranchOk Qv (S2_r1.GB l j).stage := by
    let LB : Set M := (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
      ‖(p.1 : Euc 2) - (S1.C l).u (j.cast (sep.hG_eq l))‖ < (S1.δ l).1 (j.cast (sep.hG_eq l)) ∧
      (p.2 : Euc 2) ∈ OpenD2})
    have hSubA : (S2_r1.GA l j).bodyCarrier ⊆ LB := by
      have h := hGA_body l j; unfold CdxUltra25CarrierBranchResolution.totalBodyEnv at h
      simpa [hnp, LB] using h
    have hSubB : (S2_r1.GB l j).bodyCarrier ⊆ LB := by
      have h := hGB_body l j; unfold CdxUltra25CarrierBranchResolution.totalBodyEnv at h
      simpa [hnp, LB] using h
    have hLB_bB : Disjoint LB (v6StepDKbB Qv) :=
      Set.disjoint_iUnion_right.mpr fun m =>
        (hLocBall_clear_Zextra l j hnp).mono_right
          ((subset_union_right.trans (hCapBdy_sub_outCaps m)).trans
            (subset_union_left.trans subset_union_left))
    refine ⟨swRootWireV3BBranchOk_of_openClear_bB Qv (S2_r1.GA l j).stage ?_,
      swRootWireV3BBranchOk_of_openClear_bB Qv (S2_r1.GB l j).stage ?_⟩
    · rw [← bdyV2_height1_bodyCarrier_eq (S2_r1.GA l j)]
      exact hLB_bB.mono_left (sdiff_subset.trans hSubA)
    · rw [← bdyV2_height1_bodyCarrier_eq (S2_r1.GB l j)]
      exact hLB_bB.mono_left (sdiff_subset.trans hSubB)
  refine ⟨S2_r1, hGA_body, hGB_body, hGA_open, hGB_open, hChildren, hLoc_v3b, ⟨{
    M_B := sep.M_B1
    validMB := extra05E_validCapBV2_mono hWhit_le_r1Cap sep.validMB1
    hTor_clear_exact := fun k l j => (sep.hM1_clear_stage1Tor k l j).mono_right subset_union_right
    hRetBase_clear_MB := fun k l => (sep.hM1_clear_retBase k l).mono_right subset_union_right
    hRetBase_clear_foreignNeckSlab := fun m l hml =>
      extra05E_retBase_clear_foreignNeckSlab_of_probe probe hRetBase_probe m l hml
    hRetBase_clear_capBdy := fun m l =>
      extra05E_retBase_clear_capBdy_of_outCaps outCaps.toF3S2 hRetBase_outCaps m l
    hS2Body_clear_exact := fun k l j => (hBody_props l j).1 k
    hS2Body_clear_crescent := fun m l j => (hBody_props l j).2.1 m
    hMB_inner_clear_crescent := sep.hMB1_inner_clear_crescent
    hMB_inner_clear_capBdy := sep.hMB1_inner_clear_capBdy
    hTop_inner_clear_capBdy := fun t m => (hTop_all t).2.1 m
    hMB_finDP := sep.hMB1_finDP
    hMB_dp_inner := sep.hMB1_dp_inner
    hMB_finCross := sep.hMB1_finCross
    hMB_cross_inner := sep.hMB1_cross_inner
    hBody_small := fun l j => (hBody_props l j).2.2
    hTop_small := fun t => (hTop_all t).1
    hTop_clear_neckSlab := fun k t => (hTop_all t).2.2.1 k
    hTop_hit_inner := fun k t => (hTop_all t).2.2.2.1 k
    hTop_hit_transv := fun k t => (hTop_all t).2.2.2.2.1 k
    Z_fill_r2 := Z_fill_r2
    hZfill_closed := hZfill_cl
    hZfill_disj := hZfill_disj
    hTop_pair := fun k t => hTop_pair t k }⟩⟩

end CarrierToV2

#print axioms swRootWireV3BBranchOk_of_openClear_bB
#print axioms swRootWireV3BWitness_of_v3
#print axioms swRootWire_v3b_sub3_of_sub32Closer
#print axioms swRootWire_hP1A_v3_of_v3b_extra
#print axioms swRootWire_hP1A_v3_of_v3b
#print axioms swRootWire_hP1A_v3_of_v3bWitness
#print axioms swRootWire_v3b_sub32Closer_of_frozenV3
#print axioms swRootWire_v2_round1_of_carrier_resolution

end Poincare4DModern.Core
