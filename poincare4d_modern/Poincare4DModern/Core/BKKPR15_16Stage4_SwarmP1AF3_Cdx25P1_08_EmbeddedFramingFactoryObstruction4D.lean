import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_07_EmbeddedCoreFactoryObstruction4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_04HToFinalSeal_Part1D_ManifoldRibbonPushoff4D

/-!
# The full-carrier containment consequence of the abstract A factory

A smoothly varying positive affine contraction of a normal fibre can move
the core to any interior normal coordinate without changing the boundary.
Combined with local stabilization, this tests the full open 4D carrier,
not just the centre of a particular parametrization.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Reparametrize
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
  {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}



/-- Precomposition by a smooth regular injective map of handle coordinates,
fixing the attaching region and preserving the first coordinate, preserves
the literal embedded body package. -/
def cdx25p1_reparamEmbedded
    (E : Extra05ESub25EmbeddedBody G x)
    (T : Euc4 → Euc4) (m : StandardHandle → StandardHandle)
    (hT : ContDiff ℝ ∞ T) (hTinj : Injective T)
    (hTbij : ∀ z, Bijective (fderiv ℝ T z))
    (hm : ∀ p, T (handleToEuc4 p) = handleToEuc4 (m p))
    (hm1 : ∀ p, (m p).1 = p.1)
    (hmB : ∀ p : attachingRegion, m p.1 = p.1) :
    Extra05ESub25EmbeddedBody G x := by
  have hm_inj : Injective m := fun p q heq =>
    isEmbedding_handleToEuc4.injective (hTinj ((hm p).trans ((congrArg handleToEuc4 heq).trans (hm q).symm)))
  have hm_cont : Continuous m := by
    rw [isEmbedding_handleToEuc4.continuous_iff]
    rw [show handleToEuc4 ∘ m = T ∘ handleToEuc4 from (funext hm).symm]
    exact hT.continuous.comp isEmbedding_handleToEuc4.continuous
  let C : SmoothCap4D (extra05E_sub25_parBdry x) := {
    disc := {
      framing := ⟨fun p => E.C.disc.framing (m p), E.C.disc.framing.continuous.comp hm_cont⟩
      agrees_boundary := fun p => by
        change E.C.disc.framing (m p.1) = _
        rw [hmB p]
        exact E.C.disc.agrees_boundary p
      disjoint_K := E.C.disc.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨m p, rfl⟩)
      locally_injective := fun p => ⟨univ, univ_mem,
        fun a _ b _ heq => hm_inj (E.hInj heq)⟩
      extMap := E.C.disc.extMap ∘ T
      contMDiff_extMap := E.C.disc.contMDiff_extMap.comp hT.contMDiff
      extMap_eq := fun p => by
        change E.C.disc.extMap (T (handleToEuc4 p)) = E.C.disc.framing (m p)
        rw [hm, E.C.disc.extMap_eq] }
    bij_fderiv := fun p => by
      let e := chartAt Euc4 (E.C.disc.extMap (T (handleToEuc4 p)))
      have hE : DifferentiableAt ℝ (e ∘ E.C.disc.extMap) (T (handleToEuc4 p)) :=
        (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
            E.C.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
      change Bijective (fderiv ℝ ((e ∘ E.C.disc.extMap) ∘ T) (handleToEuc4 p))
      rw [fderiv_comp _ hE (hT.differentiable (by simp) _)]
      have hEq : T (handleToEuc4 p) = handleToEuc4 (m p) := hm p
      exact (hEq ▸ (E.C.bij_fderiv (m p))).comp (hTbij _)
    open_disj_bdy := E.C.open_disj_bdy.mono_left (by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨m p, by show ((m p).1 : Euc 2) ∈ OpenD2; rw [hm1]; exact hp, rfl⟩) }
  have hSub : Set.range C.disc.framing ⊆ Set.range E.C.disc.framing := by
    rintro _ ⟨p, rfl⟩; exact ⟨m p, rfl⟩
  have hOpen : C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
      E.C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := by
    rintro _ ⟨p, hp, rfl⟩; exact ⟨m p, by show ((m p).1 : Euc 2) ∈ OpenD2; rw [hm1]; exact hp, rfl⟩
  exact {
    C := C
    hInj := fun p q heq => hm_inj (E.hInj heq)
    hSub_G := hSub.trans E.hSub_G
    hOpen_lower := E.hOpen_lower.mono_left hOpen
    hOpen_obs := E.hOpen_obs.mono_left hOpen
    hRange_clear_exact := fun k => (E.hRange_clear_exact k).mono_left hSub
    hRange_clear_MA1 := fun k => (E.hRange_clear_MA1 k).mono_left hSub
    hRange_clear_crescent := fun k => (E.hRange_clear_crescent k).mono_left hSub
    hRange_clear_ext := E.hRange_clear_ext.mono_left hSub }

private lemma cdx25p1_fst_prod (u v : Euc 2) : euc4FstCLM (euc2ProdToEuc4 (u,v)) = u := by
  ext i; fin_cases i <;> rfl

private lemma cdx25p1_snd_prod (u v : Euc 2) : euc4SndCLM (euc2ProdToEuc4 (u,v)) = v := by
  ext i; fin_cases i <;> rfl

/-- Every interior handle point is the zero-normal core point of an
admissible reparametrized embedded branch with a smaller carrier. -/
theorem cdx25p1_embedded_reaches_interior
    (E : Extra05ESub25EmbeddedBody G x)
    (p : StandardHandle) (hp : p ∈ handleInterior) :
    ∃ E' : Extra05ESub25EmbeddedBody G x,
      Set.range E'.C.disc.framing ⊆ Set.range E.C.disc.framing ∧
      E'.C.disc.core p.1 = E.C.disc.framing p := by
  let c : Euc 2 := p.1
  let w : Euc 2 := p.2
  let a := (1 - ‖c‖) / 2
  have hc : ‖c‖ < 1 := mem_ball_zero_iff.mp hp.1
  have hw : ‖w‖ < 1 := mem_ball_zero_iff.mp hp.2
  have ha : 0 < a := by dsimp [a]; linarith
  let χ := symRadBump2D c a
  have hχ : ContDiff ℝ ∞ χ := contDiff_symRadBump2D c a
  have hχbounds : ∀ u, 0 ≤ χ u ∧ χ u ≤ 1 := symRadBump2D_mem_Icc c a
  let s := fun u : Euc 2 => 1 - χ u * ‖w‖
  have hs : ContDiff ℝ ∞ s := contDiff_const.sub (hχ.mul contDiff_const)
  have hspos (u) : 0 < s u := by
    have h := mul_le_of_le_one_left (norm_nonneg w) (hχbounds u).2
    dsimp [s]; linarith
  let T := fun z : Euc4 => euc2ProdToEuc4 (euc4FstCLM z,
    s (euc4FstCLM z) • euc4SndCLM z + χ (euc4FstCLM z) • w)
  let Ti := fun z : Euc4 => euc2ProdToEuc4 (euc4FstCLM z,
    (s (euc4FstCLM z))⁻¹ • (euc4SndCLM z - χ (euc4FstCLM z) • w))
  have hTcd : ContDiff ℝ ∞ T := euc2ProdToEuc4CLM.contDiff.comp
    (euc4FstCLM.contDiff.prodMk
      (((hs.comp euc4FstCLM.contDiff).smul euc4SndCLM.contDiff).add
      ((hχ.comp euc4FstCLM.contDiff).smul contDiff_const)))
  have hTicd : ContDiff ℝ ∞ Ti := euc2ProdToEuc4CLM.contDiff.comp
    (euc4FstCLM.contDiff.prodMk
      (((hs.comp euc4FstCLM.contDiff).inv (fun z => (hspos _).ne')).smul
        (euc4SndCLM.contDiff.sub ((hχ.comp euc4FstCLM.contDiff).smul contDiff_const))))
  have hTi : LeftInverse Ti T := by
    intro z
    dsimp [Ti, T]
    rw [cdx25p1_fst_prod, cdx25p1_snd_prod,
      add_sub_cancel_right, inv_smul_smul₀ (hspos _).ne']
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hTbij (z : Euc4) : Bijective (fderiv ℝ T z) := by
    have hcomp : (fderiv ℝ Ti (T z)).comp (fderiv ℝ T z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hTicd.differentiable (by simp) _) (hTcd.differentiable (by simp) _),
        show Ti ∘ T = id from funext hTi, fderiv_id]
    have hinj : Injective (fderiv ℝ T z) := by
      intro u v huv
      have h₁ := congrArg (fun A : Euc4 →L[ℝ] Euc4 => A u) hcomp
      have h₂ := congrArg (fun A : Euc4 →L[ℝ] Euc4 => A v) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h₁ h₂
      rw [← h₁, ← h₂, huv]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let m : StandardHandle → StandardHandle := fun q => (q.1, ⟨s q.1.1 • q.2.1 + χ q.1.1 • w, by
    rw [mem_closedBall_zero_iff]
    calc ‖s q.1.1 • q.2.1 + χ q.1.1 • w‖
        ≤ ‖s q.1.1 • q.2.1‖ + ‖χ q.1.1 • w‖ := norm_add_le _ _
      _ = s q.1.1 * ‖q.2.1‖ + χ q.1.1 * ‖w‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hspos _),
          abs_of_nonneg (hχbounds _).1]
      _ ≤ s q.1.1 + χ q.1.1 * ‖w‖ := add_le_add_left
          (mul_le_of_le_one_right (hspos _).le (mem_closedBall_zero_iff.mp q.2.2)) _
      _ = 1 := by dsimp [s]; ring⟩)
  have hm (q : StandardHandle) : T (handleToEuc4 q) = handleToEuc4 (m q) := by
    simp only [T, m, handleToEuc4, cdx25p1_fst_prod, cdx25p1_snd_prod]
  have hmB (q : attachingRegion) : m q.1 = q.1 := by
    have hq : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hb : χ (q.1.1 : Euc 2) = 0 := by
      apply symRadBump2D_eq_zero ha
      have h := norm_sub_norm_le (q.1.1 : Euc 2) c
      dsimp [a]; linarith
    refine Prod.ext ?_ ?_
    · rfl
    apply Subtype.ext
    change s q.1.1.1 • q.1.2.1 + χ q.1.1.1 • w = q.1.2.1
    simp [s, hb]
  let E' := cdx25p1_reparamEmbedded E T m hTcd hTi.injective hTbij hm (fun _ => rfl) hmB
  refine ⟨E', ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact ⟨m q, rfl⟩
  · change E.C.disc.framing (m (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)) = E.C.disc.framing p
    congr 1
    refine Prod.ext ?_ ?_
    · rfl
    apply Subtype.ext
    have hχc : χ c = 1 := symRadBump2D_eq_one ha (by rw [sub_self, norm_zero]; linarith)
    change s c • (0 : Euc 2) + χ c • w = w
    simp [hχc]

end Reparametrize

section Factory
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
  (hLift : SwarmCliffordModelLiftEq_v5 Qv)
  (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
  (outCaps : Sub24OutwardCaps Qv hLift)
  (probe : Sub24ForeignBaseProbe Qv hLift)
  {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
  (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
  (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
  (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
  (hClear : P1AStage4Stage1Clear ε
    (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
  (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
  (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
  (Sel : Extra05EPunctureSelection G)
  (Body : Extra05ESub25BodyData G)

include hFull probe hε hεA hClear Sel



/-- The factory's universal Body quantifier forces containment of the entire
open four-dimensional carrier of every admissible embedded branch. -/
theorem cdx25p1_childAFactory_forces_embedded_interior
    (hP2 : Extra05ESub25_ChildACapFactory)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (E : Extra05ESub25EmbeddedBody G x) (hE : Body.branch x = .embedded E) :
    E.C.disc.framing '' handleInterior ⊆ Set.range
      (r2bChildAMOppCap sep (r2bChildATargetLabel sep x) x.2.1.isRight).disc.framing := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨E', hSub, hEq⟩ := cdx25p1_embedded_reaches_interior E p hp
  have hB : (Extra05ESub25BodyBranch.embedded E').bodyEnv ⊆ (Body.branch x).bodyEnv := by
    rw [hE]; exact hSub
  let B' := cdx25p1_replaceBranch Body (.embedded E') hB
  have hx : B'.branch x = .embedded E' := by
    change Function.update Body.branch x (Extra05ESub25BodyBranch.embedded E') x = _
    rw [Function.update_self]
  rw [← hEq]
  exact cdx25p1_childAFactory_forces_embedded_open_core Qv hLift hFull outCaps probe hε hεA S1 hClear
    sep G Sel B' hP2 x E' hx ⟨p.1, hp.1, rfl⟩

/-- Even a boundary point of an embedded body lying outside the opposite cap
carrier refutes the exact universal factory, since the latter is closed and
the interior handle is dense. -/
theorem cdx25p1_childAFactory_forces_embedded_framing
    (hP2 : Extra05ESub25_ChildACapFactory)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (E : Extra05ESub25EmbeddedBody G x) (hE : Body.branch x = .embedded E) :
    Set.range E.C.disc.framing ⊆ Set.range
      (r2bChildAMOppCap sep (r2bChildATargetLabel sep x) x.2.1.isRight).disc.framing := by
  let Z := Set.range (r2bChildAMOppCap sep
    (r2bChildATargetLabel sep x) x.2.1.isRight).disc.framing
  have hZ : IsClosed Z := (isCompact_range
    (r2bChildAMOppCap sep (r2bChildATargetLabel sep x) x.2.1.isRight).disc.framing.continuous).isClosed
  have hInt := cdx25p1_childAFactory_forces_embedded_interior Qv hLift hFull outCaps probe hε hεA
    S1 hClear sep G Sel Body hP2 x E hE
  rintro _ ⟨p, rfl⟩
  by_contra hn
  have hO : IsOpen (E.C.disc.framing ⁻¹' Zᶜ) :=
    hZ.isOpen_compl.preimage E.C.disc.framing.continuous
  obtain ⟨s, hs, hSub⟩ := Metric.isOpen_iff.mp hO p hn
  let t := min (s / 2) (1 / 2)
  have ht : 0 < t := lt_min (half_pos hs) (by norm_num)
  have ht1 : t ≤ 1 / 2 := min_le_right _ _
  have hts : t < s := (min_le_left _ _).trans_lt (half_lt_self hs)
  have hpos : 0 ≤ 1 - t := by linarith
  have hnrm (u : ClosedD2) : ‖(1 - t) • (u : Euc 2)‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos]
    exact (mul_le_of_le_one_right hpos (mem_closedBall_zero_iff.mp u.2)).trans_lt (by linarith)
  let q : StandardHandle :=
    (⟨(1 - t) • (p.1 : Euc 2), mem_closedBall_zero_iff.mpr (hnrm p.1).le⟩,
     ⟨(1 - t) • (p.2 : Euc 2), mem_closedBall_zero_iff.mpr (hnrm p.2).le⟩)
  have hqI : q ∈ handleInterior := ⟨mem_ball_zero_iff.mpr (hnrm p.1), mem_ball_zero_iff.mpr (hnrm p.2)⟩
  have hdist (u : ClosedD2) : dist ((1 - t) • (u : Euc 2)) u < s := by
    rw [dist_eq_norm, show (1 - t) • (u : Euc 2) - (u : Euc 2) = (-t) • (u : Euc 2) by
      rw [sub_smul, one_smul, neg_smul]; abel,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht]
    exact (mul_le_of_le_one_right ht.le (mem_closedBall_zero_iff.mp u.2)).trans_lt hts
  have hqb : q ∈ ball p s := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hdist p.1, hdist p.2⟩
  exact (hSub hqb) (hInt ⟨q, hqI, rfl⟩)

/-- A witness on the original Stage-1 attaching region suffices: no
punctured-body witness or local-shell coordinate assumptions are needed. -/
theorem cdx25p1_childAFactory_obstruction_of_embedded_boundary
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (E : Extra05ESub25EmbeddedBody G x) (hE : Body.branch x = .embedded E)
    (p : attachingRegion)
    (hNot : (extra05E_sub25_parBdry x).map p ∉ Set.range
      (r2bChildAMOppCap sep (r2bChildATargetLabel sep x) x.2.1.isRight).disc.framing) :
    ¬ Extra05ESub25_ChildACapFactory := by
  intro hP2
  apply hNot
  exact cdx25p1_childAFactory_forces_embedded_framing Qv hLift hFull outCaps probe hε hεA
    S1 hClear sep G Sel Body hP2 x E hE ⟨p.1, E.C.disc.agrees_boundary p⟩

end Factory

#print axioms cdx25p1_reparamEmbedded
#print axioms cdx25p1_embedded_reaches_interior
#print axioms cdx25p1_childAFactory_forces_embedded_interior
#print axioms cdx25p1_childAFactory_forces_embedded_framing
#print axioms cdx25p1_childAFactory_obstruction_of_embedded_boundary

end Poincare4DModern.Core
