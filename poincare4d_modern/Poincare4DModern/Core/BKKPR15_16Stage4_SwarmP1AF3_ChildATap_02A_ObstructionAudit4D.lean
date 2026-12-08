import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildATap_01D_ModelTaperBuilder4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_05_ChildCoreRoomObstructions4D

/-!
# Frontier #3 `Sub2.5` `ChildA` Taper — Module 02A: Formal Obstruction & Scope Audits
(`BKKPR15_16Stage4_SwarmP1AF3_ChildATap_02A_ObstructionAudit4D`)

Honest formal obstruction and scope-audit theorems ensuring ZERO overclaiming on under-constrained
interfaces:
1. **`childATap_obstruction_modelTaper_empty_of_cBound_lt_dt`**: proves literal unmodified
   `R2BChildAModelTaperData Spec x j δ_t δ_w` (`R2B_09A`) is **empty** for any Case-A puncture
   with `Spec.c_bound x j < δ_t` (so unmodified `R2BChildAPiece1_ModelTaperMap` is formally obstructed).
2. **`childATap_audit_outCor_childA_empty_of_coreRoom_projection`**: proves even a
   `Sub25SealOutCorBodyCert`-certified body has empty `Extra05ESub25ChildAData Body` whenever its
   allowed core room inside `M_opp` admits a degree-one `S¹`-retraction.
3. **`childATap_audit_outCor_childA_inter_even_and_zero_alg`**: proves every
   `Extra05ESub25ChildAData` forces finite, even-cardinality, zero-algebraic-sum transverse
   intersections with every `sep.M_B1 m` (an algebraic linking invariant omitted from
   `Sub25SealOutCorBodyCert`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical BigOperators

section ChildATapObstructionAudit

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Formal Obstruction on Unmodified `R2BChildAPiece1_ModelTaperMap` (`R2B_09A`)**:
For ANY `Spec : R2BSub25ChildAShellSpec Body`, any Case-A puncture `(x, j)` (`isRight = false`),
and any `δ_t > Spec.c_bound x j` (`0 < δ_t`), `R2BChildAModelTaperData Spec x j δ_t δ_w` is **empty**
(by continuity of `‖snd (F_cap (u, 0))‖` across `‖u‖ = 19/32`). Because `R2BSub25ChildAShellSpec`
imposes no bound `δ_t_max ≤ c_bound` (nor collar-smallness / corridor-alignment / Case-A sign room),
the unmodified `R2BChildAPiece1_ModelTaperMap` quantifier is formally obstructed. -/
theorem childATap_obstruction_modelTaper_empty_of_cBound_lt_dt
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {Body : Extra05ESub25BodyData G}
    (Spec : R2BSub25ChildAShellSpec Body)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus)
    (hCaseA : ((Body.branch x).target j).2.1.isRight = false)
    {δ_t δ_w : ℝ} (hδt0 : 0 < δ_t) (hlt : Spec.c_bound x j < δ_t) :
    IsEmpty (R2BChildAModelTaperData Spec x j δ_t δ_w) := by
  refine ⟨fun D => ?_⟩
  let u₀ : Euc 2 := (19 / 32 : ℝ) • torusBaseE0
  have hu0 : ‖u₀‖ = 19 / 32 := by
    dsimp only [u₀]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_torusBaseE0, mul_one]
  let g : Euc 2 → ℝ := fun u => ‖euc4SndCLM (D.F_cap (euc2ProdToEuc4 (u, 0)))‖
  have hg_cont : Continuous g :=
    (euc4SndCLM.continuous.comp (D.hF_cd.continuous.comp
      (contDiff_euc2ProdToEuc4.continuous.comp (continuous_id.prodMk continuous_const)))).norm
  have hg_u0 : g u₀ = δ_t := by
    dsimp only [g]
    rw [D.hF_inner_core u₀ hu0.le, childATap_snd_euc2Prod_eq, hCaseA]
    exact r2bChildACentralVec_norm false hδt0
  let u_seq : ℕ → Euc 2 := fun n => (19 / 32 + 1 / ((n : ℝ) + 4)) • torusBaseE0
  have hu_tend : Tendsto u_seq atTop (𝓝 u₀) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 4)) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (4 : ℝ))))
    simpa only [u₀, add_zero] using (tendsto_const_nhds.add h0).smul_const torusBaseE0
  have hg_le : ∀ n : ℕ, g (u_seq n) ≤ Spec.c_bound x j := fun n => by
    have hn4 : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hinv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 4) := one_div_pos.mpr (by linarith)
    have hinv_le : (1 : ℝ) / ((n : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hn4
    have hun : ‖u_seq n‖ = 19 / 32 + 1 / ((n : ℝ) + 4) := by
      dsimp only [u_seq]
      rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_torusBaseE0, mul_one]
    let p_n : StandardHandle :=
      (⟨u_seq n, mem_closedBall_zero_iff.mpr (by linarith)⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    exact (D.hF_taper_bounds p_n (by change 19 / 32 < ‖u_seq n‖; linarith)).2.1
  have hle : g u₀ ≤ Spec.c_bound x j :=
    le_of_tendsto (hg_cont.continuousAt.tendsto.comp hu_tend) (Eventually.of_forall hg_le)
  linarith [hg_u0]

/-- **Scope Audit on `Sub25SealOutCorBodyCert` (Core-Room `S¹`-Retraction Obstruction)**:
Holding `Cert : Sub25SealOutCorBodyCert Body` (which constrains only `hBody_union_cl`,
`hBA_sub_Mopp`, `V_inj`, and `U_mer`, omitting longitude collar/corridor clearance) does NOT prevent
`Extra05ESub25ChildAData Body` from being empty whenever the allowed core room inside `M_opp` admits
a degree-one `S¹`-retraction. -/
theorem childATap_audit_outCor_childA_empty_of_coreRoom_projection
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {Body : Extra05ESub25BodyData G}
    (_cert : Sub25SealOutCorBodyCert Body)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus)
    (U : Set M)
    (hU : let y := (Body.branch x).target j
      let l := r2bChildATargetLabel sep y
      ((cdx25p1_childCoreObstacle Body x)ᶜ ∪ Set.range ((Body.branch x).bA j).map) ∩
        Set.range (r2bChildAMOppCap sep l y.2.1.isRight).disc.framing ⊆ U)
    (ρ : C(U, BoundaryS1))
    (hρ : ∀ z : BoundaryS1, ∃ hz : ((Body.branch x).bA j).map (cdx25p1_zeroAtt z) ∈ U,
      ρ ⟨((Body.branch x).bA j).map (cdx25p1_zeroAtt z), hz⟩ = z) :
    IsEmpty (Extra05ESub25ChildAData Body) := by
  have hU' : let y := (Body.branch x).target j
      let l := r2bChildATargetLabel sep y
      ((cdx25p1_childCoreObstacle Body x)ᶜ ∪ Set.range ((Body.branch x).bA j).map) ∩
        (if y.2.1.isRight then Set.range (sep.M_A1 l).disc.framing
         else Set.range (sep.M_B1 l).disc.framing) ⊆ U := by
    dsimp only at hU ⊢
    rwa [← r2bChildAMOppCap_range_eq]
  exact cdx25p1_childA_empty_of_coreRoom_projection Body x j U hU' ρ hρ

/-- **Scope Audit on `Sub25SealOutCorBodyCert` (Zero-Linking / Even-Intersection Invariant)**:
Every inhabitant `D : Extra05ESub25ChildAData Body` forces every intersection set
`S = {p | (D.CA x j).disc.core p.1 = (sep.M_B1 m).disc.core p.2}` to be finite, have **even**
cardinality, and have **zero algebraic intersection sum** (from `SwarmFilledPairing`'s
sign-reversing fixed-point-free involution) — an algebraic linking condition not enforced by
`Sub25SealOutCorBodyCert`. -/
theorem childATap_audit_outCor_childA_inter_even_and_zero_alg
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {Body : Extra05ESub25BodyData G}
    (D : Extra05ESub25ChildAData Body)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus) (m : Qv.Q.S.κ) :
    let S : Set (ClosedD2 × ClosedD2) :=
      {p : ClosedD2 × ClosedD2 | (D.CA x j).disc.core p.1 = (sep.M_B1 m).disc.core p.2}
    let sgn : ClosedD2 × ClosedD2 → ℤ := fun p =>
      manifoldTransverseSign4D P.orient (discCoreMap4D (D.CA x j).disc)
        (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1
    S.Finite ∧ Even (Nat.card S) ∧ ∀ (hFin : S.Finite), ∑ p ∈ hFin.toFinset, sgn p = 0 := by
  intro S sgn
  obtain ⟨A⟩ := D.hPair x j m
  let : Fintype S := A.finite.fintype
  have hOpp : ∀ p : S, sgn (A.inv p).1 = -sgn p.1 := A.opposite
  have hSgn_pm : ∀ p : S, sgn p.1 = 1 ∨ sgn p.1 = -1 := fun p =>
    (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp (A.sign_abs p)
  let Spos : Finset S := Finset.univ.filter fun p : S => sgn p.1 = 1
  let Sneg : Finset S := Finset.univ.filter fun p : S => sgn p.1 = -1
  have hDisj : Disjoint Spos Sneg :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hUnion : Spos ∪ Sneg = Finset.univ := by
    ext p
    simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hSgn_pm p
  have hCardEq : Spos.card = Sneg.card :=
    Finset.card_bij (fun p _ => A.inv p)
      (fun p hp => by
        simp only [Spos, Sneg, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [hOpp p, hp])
      (fun _ _ _ _ h => A.involutive.injective h)
      (fun q hq => by
        refine ⟨A.inv q, ?_, A.involutive q⟩
        simp only [Spos, Sneg, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        rw [hOpp q, hq]; norm_num)
  have hEven : Even (Nat.card S) := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← hUnion, Finset.card_union_of_disjoint hDisj, hCardEq]
    exact ⟨Sneg.card, rfl⟩
  have hSumZero : ∀ hFin : S.Finite, ∑ p ∈ hFin.toFinset, sgn p = 0 := fun hFin => by
    have hSumS : ∑ p : S, sgn p.1 = 0 := by
      have h1 : ∑ p : S, sgn (A.inv p).1 = ∑ p : S, sgn p.1 :=
        Equiv.sum_comp A.involutive.toPerm (fun p : S => sgn p.1)
      have h2 : ∑ p : S, sgn (A.inv p).1 = -(∑ p : S, sgn p.1) := by
        simp_rw [hOpp, Finset.sum_neg_distrib]
      omega
    have hEq : ∑ p : S, sgn p.1 = ∑ p ∈ hFin.toFinset, sgn p :=
      Finset.sum_bij (fun (p : S) _ => p.1)
        (fun p _ => hFin.mem_toFinset.mpr p.2)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun q hq => ⟨⟨q, hFin.mem_toFinset.mp hq⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    omega
  exact ⟨A.finite, hEven, hSumZero⟩

end ChildATapObstructionAudit

#print axioms Poincare4DModern.Core.childATap_obstruction_modelTaper_empty_of_cBound_lt_dt
#print axioms Poincare4DModern.Core.childATap_audit_outCor_childA_empty_of_coreRoom_projection
#print axioms Poincare4DModern.Core.childATap_audit_outCor_childA_inter_even_and_zero_alg

end Poincare4DModern.Core
