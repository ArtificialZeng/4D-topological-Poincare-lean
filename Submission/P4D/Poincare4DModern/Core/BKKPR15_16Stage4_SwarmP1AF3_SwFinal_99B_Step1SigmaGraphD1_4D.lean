/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1SigmaGraphB_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1SigmaGraphC_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1SigmaGraphC2_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1Docks4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Step 1 Slice A3d1: Radially-Squeezed Sigma-Graph Docks (`SwFinal_99B_Step1SigmaGraphD1_4D`) -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Step1SigmaGraphD1Helpers

lemma s1sg_euc4_diffeo_bij (Ψ : SmoothEucDiffeo 4) (z : Euc4) :
    Function.Bijective (fderiv ℝ Ψ.toEquiv z) := by
  have hL : Ψ.toEquiv.symm ∘ Ψ.toEquiv = id := by funext x; exact Ψ.toEquiv.symm_apply_apply x
  have hcomp := fderiv_comp z (Ψ.contDiff_invFun.differentiable (by simp) (Ψ.toEquiv z))
    (Ψ.contDiff_toFun.differentiable (by simp) z)
  rw [hL, fderiv_id] at hcomp
  have hinj : Function.Injective (fderiv ℝ Ψ.toEquiv z) := Function.LeftInverse.injective fun v => by
    have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hcomp; simpa using this.symm
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

lemma s1sg_comp_diffeo_bij {M : Type} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {Φ : Euc4 → M} {Ψ : SmoothEucDiffeo 4}
    (hU_open : IsOpen swFinalGroupA4Usub)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ swFinalGroupA4Usub)
    (hΦ_bij : ∀ z ∈ swFinalGroupA4Usub, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z))
    (hMaps : MapsTo Ψ.toEquiv swFinalGroupA4Usub swFinalGroupA4Usub)
    {z : Euc4} (hz : z ∈ swFinalGroupA4Usub) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ (Ψ.toEquiv z)) ∘ (Φ ∘ Ψ.toEquiv)) z) := by
  let ch := chartAt Euc4 (Φ (Ψ.toEquiv z))
  have hD1 : DifferentiableAt ℝ (ch ∘ Φ) (Ψ.toEquiv z) := by
    have hch_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch ch.source :=
      contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (Φ (Ψ.toEquiv z)))
    have h1 := (hch_cd.contMDiffAt (ch.open_source.mem_nhds (mem_chart_source Euc4 (Φ (Ψ.toEquiv z))))).comp
      (Ψ.toEquiv z) (hΦ_cd.contMDiffAt (hU_open.mem_nhds (hMaps hz)))
    exact (contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp)
  change Function.Bijective (fderiv ℝ ((ch ∘ Φ) ∘ Ψ.toEquiv) z)
  rw [fderiv_comp z hD1 (Ψ.contDiff_toFun.differentiable (by simp) z)]
  exact (hΦ_bij (Ψ.toEquiv z) (hMaps hz)).comp (s1sg_euc4_diffeo_bij Ψ z)

private lemma s1sg_squeeze_diffeo (ρ_sh : SmoothEucDiffeo 2) :
    ∃ Ψ : SmoothEucDiffeo 4,
      (∀ z : Euc4, Ψ.toEquiv z = euc2ProdToEuc4 (euc4FstCLM z, ρ_sh.toEquiv (euc4SndCLM z))) ∧
      (∀ z : Euc4, Ψ.toEquiv.symm z = euc2ProdToEuc4 (euc4FstCLM z, ρ_sh.toEquiv.symm (euc4SndCLM z))) := by
  let toF : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4FstCLM z, ρ_sh.toEquiv (euc4SndCLM z))
  let invF : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4FstCLM z, ρ_sh.toEquiv.symm (euc4SndCLM z))
  have hL : LeftInverse invF toF := fun z => by
    have h1 : euc4FstCLM (toF z) = euc4FstCLM z := by ext i; fin_cases i <;> rfl
    have h2 : euc4SndCLM (toF z) = ρ_sh.toEquiv (euc4SndCLM z) := by ext i; fin_cases i <;> rfl
    dsimp only [invF]; rw [h1, h2, ρ_sh.toEquiv.symm_apply_apply]; ext i; fin_cases i <;> rfl
  have hR : RightInverse invF toF := fun z => by
    have h1 : euc4FstCLM (invF z) = euc4FstCLM z := by ext i; fin_cases i <;> rfl
    have h2 : euc4SndCLM (invF z) = ρ_sh.toEquiv.symm (euc4SndCLM z) := by ext i; fin_cases i <;> rfl
    dsimp only [toF]; rw [h1, h2, ρ_sh.toEquiv.apply_symm_apply]; ext i; fin_cases i <;> rfl
  refine ⟨{ toEquiv := { toFun := toF, invFun := invF, left_inv := hL, right_inv := hR }
            contDiff_toFun := euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk (ρ_sh.contDiff_toFun.comp euc4SndCLM.contDiff))
            contDiff_invFun := euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk (ρ_sh.contDiff_invFun.comp euc4SndCLM.contDiff)) },
    fun _ => rfl, fun _ => rfl⟩

end Step1SigmaGraphD1Helpers

section Step1SigmaGraphD1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
  {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
  {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

private abbrev S1SG1Cap {Sel : Extra05EPunctureSelection G}
    (R : Bool → CdxAstraV3BDonorFamily Sel) (isB : Bool) (i : Bool × S2BPuncIdx Sel) :=
  SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) isB)

private abbrev U4s : Set Euc4 := swFinalGroupA4Usub
private abbrev Snd4 := euc4SndCLM
private abbrev TorIdx (Sel : Extra05EPunctureSelection G) (p : S2BPuncIdx Sel) := swFinalGroupA4Tor Sel p

/-- Radially-squeezed A/B docks with `.parallelTorus` `scaledEmbed` and `Σ_p` graph data. -/
theorem s1sg_radially_squeezed_docks_and_graphData
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i, S1SG1Cap R false i} {CB_ext : ∀ i, S1SG1Cap R true i}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    {Z_extra : Set M} (hZ_cl : IsClosed Z_extra)
    (hZ_tori : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g), Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) Z_extra)
    (t_p lam : S2BPuncIdx Sel → ℝ) (hlam : ∀ p, 0 < lam p ∧ lam p ≤ 1 / 4)
    (htp : ∀ p, if ((Sel.partner p.1 p.2).1).2.1.isLeft then
        -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 4)
      else -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4))
    (hsep : ∀ p q : S2BPuncIdx Sel, p ≠ q →
      (Sel.partner p.1 p.2).1 = (Sel.partner q.1 q.2).1 → lam p / 4 + lam q / 4 < |t_p p - t_p q|) :
    ∃ (W_cross : S2BPuncIdx Sel → Set M) (c_tot : S2BPuncIdx Sel → ℝ)
      (Φ_sub : S2BPuncIdx Sel → Euc4 → M) (U_entry : S2BPuncIdx Sel → Set M) (Z_flank : Set M)
      (ε_sh : S2BPuncIdx Sel → ℝ) (g₁ g₃ : S2BPuncIdx Sel → ℝ × ℝ → ℝ),
      (∀ p, IsOpen (W_cross p)) ∧ (∀ p, W_cross p ⊆ swFinalGroupA6BaseRoom sep G Sel R CA_ext CB_ext Z_extra p) ∧
      Pairwise (Disjoint on W_cross) ∧ LocallyFinite W_cross ∧
      (∀ p, 0 < c_tot p ∧ c_tot p ≤ 1 / 16) ∧
      (∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_sub p) U4s) ∧
      (∀ p, ∀ z ∈ U4s, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub p z) ∘ Φ_sub p) z)) ∧
      (∀ p, Set.InjOn (Φ_sub p) U4s) ∧ (∀ p, Φ_sub p '' U4s ⊆ W_cross p) ∧
      Pairwise (Disjoint on fun p : S2BPuncIdx Sel => Φ_sub p '' U4s) ∧
      LocallyFinite (fun p : S2BPuncIdx Sel => Φ_sub p '' U4s) ∧
      (∀ p, ∀ z ∈ U4s,
        Φ_sub p z ∈ (S1.t (TorIdx Sel p).1).torusMap (TorIdx Sel p).2 '' modelPuncturedTorus4D ↔ ‖Snd4 z‖ ≤ 1) ∧
      (∀ p, ∀ z ∈ U4s, ((3 / 8 ≤ |z 1| ∧ |z 1| ≤ 5 / 8) ∨ (1 < ‖Snd4 z‖ ∧ |z 3| ≤ 1 / 2)) → Φ_sub p z ∉ v6StepDKbB Qv) ∧
      (∀ p, ∀ z ∈ U4s, 1 < ‖Snd4 z‖ →
        (z 1 ≤ -(3 / 8) ∨ 69 / 200 ≤ z 1 ∨ z 2 ≤ 0 ∨ |z 3| ≤ 1 / 2 ∨ |z 2| < |z 3|) → Φ_sub p z ∉ v6StepDKbB Qv) ∧
      (∀ p, swFinalGroupA4IsB Sel p = false → Disjoint (Φ_sub p '' U4s) (v6StepDKbB Qv)) ∧
      (∀ p (s₁ s₂ r_v : ℝ) (u : Euc 2), 3 / 4 ≤ r_v → ‖u‖ = 1 →
        (swFinalGroupA4IsB Sel p = false → Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
          (S1.t (TorIdx Sel p).1).torusMap (TorIdx Sel p).2 (torusThickMap
            (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) (rotAngle2D s₂ torusAntiE0) ((1 + c_tot p * (r_v - 1)) • u))) ∧
        (swFinalGroupA4IsB Sel p = true → Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
          (S1.t (TorIdx Sel p).1).torusMap (TorIdx Sel p).2 (torusThickMap
            (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0) (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
            ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u)))) ∧
      (∀ p, IsOpen (U_entry p) ∧ U_entry p ⊆ Φ_sub p '' U4s) ∧
      (∀ p, (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) (Sel.partner p.1 p.2).1).map
        ⟨(⟨rotAngle2D (t_p p) torusBaseE0, by rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusBaseE0]⟩,
          ⟨0, mem_closedBall_self zero_le_one⟩), by change rotAngle2D (t_p p) torusBaseE0 ∈ Metric.sphere (0 : Euc 2) 1; rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩ ∈ U_entry p) ∧
      (∀ p, ∀ z ∈ U4s, 1 < ‖Snd4 z‖ →
        (∀ l : Qv.Q.S.κ, Φ_sub p z ∉ (S1.T l).stage.toThickened.thickening) ∧
        (Φ_sub p z ∉ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core →
          Φ_sub p z ∈ swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z_extra (swFinalGroupF_owner Sel (true, p)))) ∧
      (IsClosed Z_flank ∧ (∀ z, Disjoint (Set.range (G.C z).disc.core) Z_flank) ∧
        (∀ z (q : StandardHandle), G.r_col z ≤ ‖(q.1 : Euc 2)‖ → (G.C z).disc.framing q ∉ Z_flank) ∧
        (∀ p, ∀ w ∈ U4s, 3 / 8 ≤ |w 1| → |w 1| ≤ 5 / 8 → 1 ≤ ‖Snd4 w‖ → Φ_sub p w ∈ Z_flank)) ∧
      (∀ p, ∀ w ∈ U4s, 3 / 8 ≤ |w 1| → |w 1| ≤ 5 / 8 → 1 ≤ ‖Snd4 w‖ →
        (∀ z, Φ_sub p w ∉ Set.range (G.C z).disc.core) ∧ Φ_sub p w ∉ swFinalZeroCores G Sel ∧
        ∀ z (q : StandardHandle), G.r_col z ≤ ‖(q.1 : Euc 2)‖ → Φ_sub p w ≠ (G.C z).disc.framing q) ∧
      (∀ i : Bool × S2BPuncIdx Sel, ∀ w ∈ U4s, 3 / 8 ≤ |w 1| → |w 1| ≤ 5 / 8 → 1 < ‖Snd4 w‖ →
        Φ_sub i.2 w ∈ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i ∧
        Φ_sub i.2 w ∉ swFinalE1ThinDonorUnion R ∪ Z_extra) ∧
      (∀ p (l : Qv.Q.S.κ) (sgn : Bool) (α ρ : ℝ) (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) (hA hB),
        S1.kind (TorIdx Sel p).1 (TorIdx Sel p).2 = .parallelTorus l sgn α ρ hα hρ0 hρ hA hB →
        ∀ (θ φ : BoundaryS1) (v : Euc 2),
          (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 →
          ‖v‖ ≤ 1 + c_tot p →
          (S1.t (TorIdx Sel p).1).torusMap (TorIdx Sel p).2 (torusThickMap θ.1 φ.1 v) =
            (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ.1 v))) ∧
      (∀ p, 0 < ε_sh p ∧ ε_sh p ≤ 1 / 4096 ∧ ContDiff ℝ ∞ (g₁ p) ∧ ContDiff ℝ ∞ (g₃ p) ∧
        (∀ q, |g₁ p q| ≤ ε_sh p) ∧ (∀ q, |g₃ p q| ≤ ε_sh p) ∧
        (∀ (δ_lo : ℝ), 0 < δ_lo → δ_lo ≤ 1 / 32 →
          let c₁ := swFinalGroupA4CenterZ1 Sel p
          let B_sig : Set Euc4 := {w : Euc4 | |w 0| < 5 / 32 ∧ |w 1 - c₁| < 1 / 32 ∧
            1 + δ_lo / 2 < w 2 ∧ w 2 < 47 / 32 ∧ |w 3| < 1 / 32}
          ∃ Ψ_sig : SmoothEucDiffeo 4,
            MapsTo Ψ_sig.toEquiv U4s U4s ∧ MapsTo Ψ_sig.toEquiv.symm U4s U4s ∧
            (∀ w : Euc4, Ψ_sig.toEquiv w 0 = w 0 ∧ Ψ_sig.toEquiv w 2 = w 2) ∧
            (∀ w : Euc4, w ∉ B_sig → Ψ_sig.toEquiv w = w) ∧
            (∀ w : Euc4, (‖Snd4 w‖ ≤ 1 ∨ 3 / 8 ≤ |w 1| ∨ 1 / 32 ≤ |w 3| ∨ w 2 ≤ 1 + δ_lo / 2 ∨ 47 / 32 ≤ w 2) →
              Ψ_sig.toEquiv w = w) ∧
            (∀ w : Euc4, |w 0| ≤ 1 / 8 → 1 + δ_lo ≤ w 2 → w 2 ≤ 45 / 32 →
              Ψ_sig.toEquiv (WithLp.toLp 2 ![w 0, c₁, w 2, 0]) =
                WithLp.toLp 2 ![w 0, c₁ + g₁ p (w 0, w 2), w 2, g₃ p (w 0, w 2)]) ∧
            (∀ w : Euc4, |Ψ_sig.toEquiv w 1 - w 1| ≤ ε_sh p ∧ |Ψ_sig.toEquiv w 3 - w 3| ≤ ε_sh p) ∧
            (∀ w : Euc4, ‖Snd4 (Ψ_sig.toEquiv w)‖ ≤ 1 ↔ ‖Snd4 w‖ ≤ 1))) ∧
      (∀ p (w₀ w₂ : ℝ), |w₀| ≤ 5 / 32 → 1 ≤ w₂ → w₂ ≤ 47 / 32 →
        Φ_sub p (WithLp.toLp 2 ![w₀, swFinalGroupA4CenterZ1 Sel p + g₁ p (w₀, w₂), w₂, g₃ p (w₀, w₂)]) ∈
          Set.range (G.C (Sel.partner p.1 p.2).1).disc.core) ∧
      (∀ p, ∀ z ∈ U4s, |z 0| ≤ 5 / 32 → |z 1| ≤ 21 / 32 → 1 < ‖Snd4 z‖ →
        Φ_sub p z ∈ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core →
          (17 / 16 - 1 / 4096 ≤ ‖Snd4 z‖ → 1 + 1 / 32 ≤ z 2) ∧
          (1 ≤ z 2 → z 2 ≤ 47 / 32 →
            z 1 = swFinalGroupA4CenterZ1 Sel p + g₁ p (z 0, z 2) ∧ z 3 = g₃ p (z 0, z 2))) := by
  classical
  obtain ⟨W_cross, c₀, Φ₀, U₀, Z_flank,
    hW_open, hW_base, hW_pw, hW_lf, hc₀, hcd₀, hbij₀, hinj₀, hΦW₀, hpw₀, hlf₀,
    hmod₀, hwall₀, hwall5₀, hAwall₀, hform₀, hU₀, hmem₀, hExt₀, hZf, hFlankC₀, hFlankS₀⟩ :=
    swFinal99B_step1_upgraded_AB_docks hFull h04A hZ_cl hZ_tori t_p lam hlam htp hsep
  have hU_open : IsOpen U4s :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt Snd4.continuous.norm continuous_const))
  have hc1_bd (p : S2BPuncIdx Sel) : |swFinalGroupA4CenterZ1 Sel p| ≤ 57 / 200 := by
    unfold swFinalGroupA4CenterZ1; split_ifs <;> norm_num
  choose δ_r h_core hδr0 hδr_le hh_cd hh_eq hh_bdy hh_cr using fun p =>
    s1sg_cap_extMap_coreLift_and_neg_rDeriv t_p lam hlam c₀ Φ₀ hcd₀ hbij₀ hinj₀ hmod₀ hform₀ p
  choose ε_sh hεsh0 hεsh_le hShear using fun p => s1sg_graphStraightenShear (hc1_bd p)
  choose δ_col s_cap hδcol0 hδcol_lt hscap0 _ hInv using fun p =>
    s1sg_2d_graphInv_of_radialSqueeze (hδr0 p) (hεsh0 p) (h_core p) (hh_cd p) (hh_bdy p) (hh_cr p)
  choose s_cpt hscpt0 _ hCpt using fun p =>
    s1sg_compact_collar_capture t_p lam hlam htp c₀ Φ₀ hcd₀ hinj₀ hmod₀ hform₀ p
      (hδcol0 p) (hδcol_lt p) (hδr_le p) (hh_eq p)
  have hExtEx (p : S2BPuncIdx Sel) : ∃ ε_ext : ℝ, 0 < ε_ext ∧
      ∀ (l : Qv.Q.S.κ) (sgn : Bool) (α ρ : ℝ) (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) (hA hB),
        S1.kind (TorIdx Sel p).1 (TorIdx Sel p).2 = .parallelTorus l sgn α ρ hα hρ0 hρ hA hB →
        ∀ (θ φ : BoundaryS1) (v : Euc 2),
          (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 →
          ‖v‖ < 1 + ε_ext →
          (S1.t (TorIdx Sel p).1).torusMap (TorIdx Sel p).2 (torusThickMap θ.1 φ.1 v) =
            (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ.1 v)) := by
    have hpar : S1.isParTorus (TorIdx Sel p).1 (TorIdx Sel p).2 :=
      (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1).2.2
    have hE := h04A.hClear.1.2.1 (TorIdx Sel p).1 (TorIdx Sel p).2
    cases hk : S1.kind (TorIdx Sel p).1 (TorIdx Sel p).2 with
    | localFill => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar
    | parallelTorus l₀ sgn₀ α₀ ρ₀ hα₀ hρ0₀ hρ₀ hA₀ hB₀ =>
      rw [hk] at hE; obtain ⟨ε_ext, hε0, hEq⟩ := hE
      refine ⟨ε_ext, hε0, fun l sgn α ρ hα hρ0 hρ hA hB heq θ φ v hq hv => ?_⟩
      cases heq; exact (hEq θ φ v hq hv).2
  choose ε_ext hεext0 hExtPar using hExtEx
  let s_sq (p : S2BPuncIdx Sel) : ℝ := min (min (1 / 128) (s_cap p)) (min (s_cpt p) (ε_ext p / (2 * c₀ p)))
  have hsq_pos (p : S2BPuncIdx Sel) : 0 < s_sq p :=
    lt_min (lt_min (by norm_num) (hscap0 p)) (lt_min (hscpt0 p) (div_pos (hεext0 p) (by linarith [(hc₀ p).1])))
  have hsq_128 (p : S2BPuncIdx Sel) : s_sq p ≤ 1 / 128 := (min_le_left _ _).trans (min_le_left _ _)
  have hsq_cap (p : S2BPuncIdx Sel) : s_sq p ≤ s_cap p := (min_le_left _ _).trans (min_le_right _ _)
  have hsq_cpt (p : S2BPuncIdx Sel) : s_sq p ≤ s_cpt p := (min_le_right _ _).trans (min_le_left _ _)
  have hsq_ext (p : S2BPuncIdx Sel) : s_sq p ≤ ε_ext p / (2 * c₀ p) := (min_le_right _ _).trans (min_le_right _ _)
  choose ρ_sh g₁ g₃ _ _ hρ_lin hρ_le1 hρ_lt2 hg1_cd hg3_cd hg1_bd hg3_bd hGraphEx hGraphUniq hCore2_ge1 using
    fun p => hInv p (hsq_pos p) (hsq_cap p)
  choose Ψ_sq hΨsq_eq hΨsq_inv using fun p => s1sg_squeeze_diffeo (ρ_sh p)
  let c_tot (p : S2BPuncIdx Sel) : ℝ := c₀ p * s_sq p
  let Φ_sub (p : S2BPuncIdx Sel) : Euc4 → M := Φ₀ p ∘ (Ψ_sq p).toEquiv
  let U_entry (p : S2BPuncIdx Sel) : Set M := U₀ p ∩ Φ_sub p '' U4s
  have hct_bd (p : S2BPuncIdx Sel) : 0 < c_tot p ∧ c_tot p ≤ 1 / 16 ∧ c_tot p ≤ ε_ext p / 2 := by
    refine ⟨mul_pos (hc₀ p).1 (hsq_pos p), by dsimp only [c_tot]; nlinarith [(hc₀ p).1, (hc₀ p).2, hsq_128 p], ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (hsq_ext p) (hc₀ p).1.le
    have h2 : c₀ p * (ε_ext p / (2 * c₀ p)) = ε_ext p / 2 := by field_simp [(hc₀ p).1.ne']
    linarith
  have hΨsq_coord (p : S2BPuncIdx Sel) (z : Euc4) :
      (Ψ_sq p).toEquiv z 0 = z 0 ∧ (Ψ_sq p).toEquiv z 1 = z 1 ∧
      Snd4 ((Ψ_sq p).toEquiv z) = (ρ_sh p).toEquiv (Snd4 z) :=
    ⟨by rw [hΨsq_eq p]; rfl, by rw [hΨsq_eq p]; rfl, by rw [hΨsq_eq p]; ext i; fin_cases i <;> rfl⟩
  have hΨsq_maps (p : S2BPuncIdx Sel) : MapsTo (Ψ_sq p).toEquiv U4s U4s := fun z hz =>
    ⟨by rw [(hΨsq_coord p z).1]; exact hz.1, by rw [(hΨsq_coord p z).2.1]; exact hz.2.1,
     by rw [(hΨsq_coord p z).2.2]; linarith [hρ_lt2 p _ hz.2.2, hsq_128 p]⟩
  have hImg_sub (p : S2BPuncIdx Sel) : Φ_sub p '' U4s ⊆ Φ₀ p '' U4s := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨(Ψ_sq p).toEquiv z, hΨsq_maps p hz, rfl⟩
  have hcd (p : S2BPuncIdx Sel) : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_sub p) U4s :=
    (hcd₀ p).comp (Ψ_sq p).contDiff_toFun.contMDiff.contMDiffOn (hΨsq_maps p)
  have hbij (p : S2BPuncIdx Sel) (z : Euc4) (hz : z ∈ U4s) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub p z) ∘ Φ_sub p) z) :=
    s1sg_comp_diffeo_bij hU_open (hcd₀ p) (hbij₀ p) (hΨsq_maps p) hz
  have hinj (p : S2BPuncIdx Sel) : Set.InjOn (Φ_sub p) U4s := fun x hx y hy hxy =>
    (Ψ_sq p).toEquiv.injective (hinj₀ p (hΨsq_maps p hx) (hΨsq_maps p hy) hxy)
  have hΨsq_scale (p : S2BPuncIdx Sel) (z : Euc4) (h34 : 3 / 4 ≤ ‖Snd4 z‖) :
      let α := (1 + s_sq p * (‖Snd4 z‖ - 1)) / ‖Snd4 z‖
      (Ψ_sq p).toEquiv z 2 = α * z 2 ∧ (Ψ_sq p).toEquiv z 3 = α * z 3 ∧ 0 < α := by
    set r_v := ‖Snd4 z‖; set u := r_v⁻¹ • Snd4 z
    have hrv0 : 0 < r_v := by linarith
    have hun : ‖u‖ = 1 := by
      dsimp only [u]; rw [norm_smul, norm_inv, Real.norm_of_nonneg hrv0.le, inv_mul_cancel₀ hrv0.ne']
    have hlin : (ρ_sh p).toEquiv (Snd4 z) = (1 + s_sq p * (r_v - 1)) • u := by
      have hvec : Snd4 z = r_v • u := by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hrv0.ne', one_smul]
      rw [hvec]; exact hρ_lin p r_v u h34 hun
    have h2 : (Ψ_sq p).toEquiv z 2 = ((1 + s_sq p * (r_v - 1)) / r_v) * z 2 := by
      have := congrArg (fun v : Euc 2 => v 0) ((hΨsq_coord p z).2.2.trans hlin)
      change (Ψ_sq p).toEquiv z 2 = (1 + s_sq p * (r_v - 1)) * (r_v⁻¹ * z 2) at this; rw [this]; ring
    have h3 : (Ψ_sq p).toEquiv z 3 = ((1 + s_sq p * (r_v - 1)) / r_v) * z 3 := by
      have := congrArg (fun v : Euc 2 => v 1) ((hΨsq_coord p z).2.2.trans hlin)
      change (Ψ_sq p).toEquiv z 3 = (1 + s_sq p * (r_v - 1)) * (r_v⁻¹ * z 3) at this; rw [this]; ring
    exact ⟨h2, h3, div_pos (by nlinarith [hsq_pos p, hsq_128 p]) hrv0⟩
  have hFlankGe1 (p : S2BPuncIdx Sel) (w : Euc4) (hr1 : 1 ≤ ‖Snd4 w‖) :
      1 ≤ ‖Snd4 ((Ψ_sq p).toEquiv w)‖ := by
    by_cases h1 : ‖Snd4 w‖ = 1
    · have hsc := hΨsq_scale p w (by linarith)
      have hsq := s1sg_snd_norm_sq ((Ψ_sq p).toEquiv w)
      have hsqw := s1sg_snd_norm_sq w
      rw [h1, sub_self, mul_zero, add_zero, div_one] at hsc
      dsimp only at hsc; rw [one_mul, one_mul] at hsc
      rw [hsc.1, hsc.2.1, ← hsqw, h1] at hsq
      change 1 ≤ ‖euc4SndCLM ((Ψ_sq p).toEquiv w)‖; nlinarith [norm_nonneg (euc4SndCLM ((Ψ_sq p).toEquiv w))]
    · have hgt : 1 < ‖Snd4 w‖ := lt_of_le_of_ne hr1 (Ne.symm h1)
      rw [(hΨsq_coord p w).2.2]; by_contra hlt; push Not at hlt; have := (hρ_le1 p _).mp hlt.le; linarith
  refine ⟨W_cross, c_tot, Φ_sub, U_entry, Z_flank, ε_sh, g₁, g₃,
    hW_open, hW_base, hW_pw, hW_lf, fun p => ⟨(hct_bd p).1, (hct_bd p).2.1⟩,
    hcd, hbij, hinj, fun p => (hImg_sub p).trans (hΦW₀ p),
    hpw₀.mono fun p q h => h.mono (hImg_sub p) (hImg_sub q), hlf₀.subset hImg_sub,
    fun p z hz => by change Φ₀ p ((Ψ_sq p).toEquiv z) ∈ _ ↔ _; rw [hmod₀ p _ (hΨsq_maps p hz), (hΨsq_coord p z).2.2, hρ_le1 p],
    ?_, ?_, fun p hA => (hAwall₀ p hA).mono_left (hImg_sub p), ?_,
    fun p => ⟨(hU₀ p).1.inter (r2b_open_image_of_local_diffeo hU_open hU_open subset_rfl (hcd p) (hbij p)), inter_subset_right⟩,
    ?_,
    fun p z hz hgt => hExt₀ p ((Ψ_sq p).toEquiv z) (hΨsq_maps p hz) (by
      rw [(hΨsq_coord p z).2.2]; by_contra hle; push Not at hle; rw [hρ_le1 p] at hle; linarith),
    ⟨hZf.1, hZf.2.1, hZf.2.2.1, fun p w hw hlo hhi hr1 =>
      hZf.2.2.2 p ((Ψ_sq p).toEquiv w) (hΨsq_maps p hw) (by rw [(hΨsq_coord p w).2.1]; exact hlo)
        (by rw [(hΨsq_coord p w).2.1]; exact hhi) (hFlankGe1 p w hr1)⟩,
    fun p w hw hlo hhi hr1 =>
      hFlankC₀ p ((Ψ_sq p).toEquiv w) (hΨsq_maps p hw) (by rw [(hΨsq_coord p w).2.1]; exact hlo)
        (by rw [(hΨsq_coord p w).2.1]; exact hhi) (hFlankGe1 p w hr1),
    fun i w hw hlo hhi hgt =>
      hFlankS₀ i ((Ψ_sq i.2).toEquiv w) (hΨsq_maps i.2 hw) (by rw [(hΨsq_coord i.2 w).2.1]; exact hlo)
        (by rw [(hΨsq_coord i.2 w).2.1]; exact hhi) (by
          rw [(hΨsq_coord i.2 w).2.2]; by_contra hle; push Not at hle; rw [hρ_le1 i.2] at hle; linarith),
    fun p l sgn α ρ hα hρ0 hρ hA hB hk θ φ v hq hv =>
      hExtPar p l sgn α ρ hα hρ0 hρ hA hB hk θ φ v hq (by linarith [(hct_bd p).2.2, hεext0 p]),
    fun p => ⟨hεsh0 p, hεsh_le p, hg1_cd p, hg3_cd p, hg1_bd p, hg3_bd p, fun δ_lo hδ0 hδ_hi => by
      obtain ⟨Ψ_sig, _, hm, hsm, h02, hfx, hdj, hst, hsh, hmd⟩ :=
        hShear p (g₁ p) (g₃ p) (hg1_cd p) (hg3_cd p) (hg1_bd p) (hg3_bd p) hδ0 hδ_hi
      exact ⟨Ψ_sig, hm, hsm, h02, hfx, hdj, hst, hsh, hmd⟩⟩,
    ?_, ?_⟩
  · intro p z hz h
    apply hwall₀ p ((Ψ_sq p).toEquiv z) (hΨsq_maps p hz)
    rcases h with ⟨h1, h2⟩ | ⟨hgt, h3⟩
    · exact Or.inl ⟨by rw [(hΨsq_coord p z).2.1]; exact h1, by rw [(hΨsq_coord p z).2.1]; exact h2⟩
    · have hsc := hΨsq_scale p z (by linarith)
      have hα1 : (1 + s_sq p * (‖euc4SndCLM z‖ - 1)) / ‖euc4SndCLM z‖ ≤ 1 := by
        rw [div_le_one (by linarith)]; nlinarith [hsq_pos p, hsq_128 p]
      refine Or.inr ⟨by rw [(hΨsq_coord p z).2.2]; by_contra hle; push Not at hle; rw [hρ_le1 p] at hle; linarith,
        by rw [hsc.2.1, abs_mul, abs_of_pos hsc.2.2]; nlinarith [abs_nonneg (z 3)]⟩
  · intro p z hz hgt h5
    have hsc := hΨsq_scale p z (by linarith)
    have hgt' : 1 < ‖euc4SndCLM ((Ψ_sq p).toEquiv z)‖ := by
      rw [(hΨsq_coord p z).2.2]; by_contra hle; push Not at hle; rw [hρ_le1 p] at hle; linarith
    have hα1 : (1 + s_sq p * (‖euc4SndCLM z‖ - 1)) / ‖euc4SndCLM z‖ ≤ 1 := by
      rw [div_le_one (by linarith)]; nlinarith [hsq_pos p, hsq_128 p]
    apply hwall5₀ p ((Ψ_sq p).toEquiv z) (hΨsq_maps p hz) hgt'
    rcases h5 with h | h | h | h | h
    · exact Or.inl (by rw [(hΨsq_coord p z).2.1]; exact h)
    · exact Or.inr (Or.inl (by rw [(hΨsq_coord p z).2.1]; exact h))
    · exact Or.inr (Or.inr (Or.inl (by rw [hsc.1]; exact mul_nonpos_of_nonneg_of_nonpos hsc.2.2.le h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [hsc.2.1, abs_mul, abs_of_pos hsc.2.2]; nlinarith [abs_nonneg (z 3)]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by
        rw [hsc.1, hsc.2.1, abs_mul, abs_mul, abs_of_pos hsc.2.2]; exact mul_lt_mul_of_pos_left h hsc.2.2))))
  · intro p s₁ s₂ r_v u hr hu
    have hΨe : (Ψ_sq p).toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
        euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], (1 + s_sq p * (r_v - 1)) • u) := by
      rw [hΨsq_eq p]
      have h1 : euc4FstCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) = WithLp.toLp 2 ![s₁, s₂] := by ext i; fin_cases i <;> rfl
      have h2 : euc4SndCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) = r_v • u := by ext i; fin_cases i <;> rfl
      rw [h1, h2, hρ_lin p r_v u hr hu]
    have hf := hform₀ p s₁ s₂ (1 + s_sq p * (r_v - 1)) u (by nlinarith [hsq_pos p, hsq_128 p]) hu
    constructor <;> intro hS
    · change Φ₀ p ((Ψ_sq p).toEquiv _) = _; rw [hΨe, hf.1 hS]; congr 3; congr 1; dsimp only [c_tot]; ring
    · change Φ₀ p ((Ψ_sq p).toEquiv _) = _; rw [hΨe, hf.2 hS]; congr 3; congr 1; dsimp only [c_tot]; ring
  · intro p; refine ⟨hmem₀ p, ?_⟩
    let q0 : Euc4 := WithLp.toLp 2 ![0, swFinalGroupA4CenterZ1 Sel p, 1, 0]
    have hq0_u : q0 ∈ swFinalGroupA4Usub := by
      refine ⟨by change |(0 : ℝ)| < 3 / 16; norm_num, by change |swFinalGroupA4CenterZ1 Sel p| < 11 / 16; linarith [hc1_bd p], ?_⟩
      have hsq := s1sg_snd_norm_sq q0; change ‖euc4SndCLM q0‖ ^ 2 = (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 at hsq
      nlinarith [norm_nonneg (euc4SndCLM q0)]
    have hq0_fix : (Ψ_sq p).toEquiv q0 = q0 := by
      rw [hΨsq_eq p]; have h1 : euc4SndCLM q0 = (1 : ℝ) • torusBaseE0 := by rw [one_smul]; ext i; fin_cases i <;> rfl
      rw [h1, hρ_lin p 1 torusBaseE0 (by norm_num) norm_torusBaseE0]; simp only [sub_self, mul_zero, add_zero, one_smul]; ext k; fin_cases k <;> rfl
    let qa0 : attachingRegion :=
      ⟨(⟨rotAngle2D (t_p p) torusBaseE0, by rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusBaseE0]⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩), by change rotAngle2D (t_p p) torusBaseE0 ∈ Metric.sphere (0 : Euc 2) 1; rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩
    have hq0_eq : Φ₀ p q0 = (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) (Sel.partner p.1 p.2).1).map qa0 := by
      have hh := (hh_eq p 0 1 (by norm_num) (by simp [hδr0 p])).2
      rw [hh_bdy p 0 (by norm_num)] at hh; rw [hh]; simp only [mul_zero, rotAngle2D_zero, one_smul]
      exact ((G.C (Sel.partner p.1 p.2).1).disc.extMap_eq qa0.1).trans ((G.C (Sel.partner p.1 p.2).1).disc.agrees_boundary qa0)
    exact ⟨q0, hq0_u, by change Φ₀ p ((Ψ_sq p).toEquiv q0) = _; rw [hq0_fix, hq0_eq]⟩
  · intro p w₀ w₂ hw0 hlo hhi
    obtain ⟨s₁, r, hs₁, hrlo, hrhi, hge⟩ := hGraphEx p w₀ w₂ hw0 hlo hhi
    have hq_eq : (Ψ_sq p).toEquiv (WithLp.toLp 2 ![w₀, swFinalGroupA4CenterZ1 Sel p + g₁ p (w₀, w₂), w₂, g₃ p (w₀, w₂)]) =
        h_core p (WithLp.toLp 2 ![s₁, r]) := by
      rw [← hge, ← hΨsq_inv p, (Ψ_sq p).toEquiv.apply_symm_apply]
    have hhr := hh_eq p s₁ r (by linarith) (abs_lt.mpr ⟨by linarith [hδcol_lt p], by linarith [hδcol0 p, hδcol_lt p]⟩)
    let u_c : ClosedD2 := ⟨r • rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0), by
      rw [mem_closedBall_zero_iff, norm_smul, norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0, mul_one,
        Real.norm_of_nonneg (by linarith [hδcol_lt p, hδr_le p])]; exact hrhi⟩
    exact ⟨u_c, by
      change (G.C (Sel.partner p.1 p.2).1).disc.core u_c = Φ₀ p ((Ψ_sq p).toEquiv _)
      rw [hq_eq, hhr.2]; exact ((G.C (Sel.partner p.1 p.2).1).disc.extMap_eq (u_c, ⟨0, mem_closedBall_self zero_le_one⟩)).symm⟩
  · intro p z hz hz0 hz1 hgt1 hmem
    have hq_ge1 : 1 ≤ ‖euc4SndCLM ((Ψ_sq p).toEquiv z)‖ := hFlankGe1 p z hgt1.le
    have hq_le : ‖euc4SndCLM ((Ψ_sq p).toEquiv z)‖ ≤ 1 + s_cpt p := by
      rw [(hΨsq_coord p z).2.2]; linarith [hρ_lt2 p _ hz.2.2, hsq_cpt p]
    obtain ⟨s₁, r, hs₁, hrlo, hrhi, hq_eq⟩ := hCpt p ((Ψ_sq p).toEquiv z)
      (by rw [(hΨsq_coord p z).1]; exact hz0) (by rw [(hΨsq_coord p z).2.1]; exact hz1) hq_ge1 hq_le hmem
    refine ⟨?_, fun h2lo h2hi => hGraphUniq p s₁ r z hs₁ hrlo hrhi (by rw [← hΨsq_eq p]; exact hq_eq) hz0 h2lo h2hi hz.2.2⟩
    intro hz_n_ge
    have hq2_ge1 := hCore2_ge1 p s₁ r hs₁ hrlo hrhi
    have hsc := hΨsq_scale p z (by linarith)
    have hq2_eq : h_core p (WithLp.toLp 2 ![s₁, r]) 2 = ((1 + s_sq p * (‖euc4SndCLM z‖ - 1)) / ‖euc4SndCLM z‖) * z 2 := by
      rw [← hq_eq]; exact hsc.1
    have hnum_le : 1 + s_sq p * (‖euc4SndCLM z‖ - 1) ≤ 1 + 1 / 128 := by nlinarith [hsq_pos p, hsq_128 p, hz.2.2]
    have hnum_pos : 0 < 1 + s_sq p * (‖euc4SndCLM z‖ - 1) := by nlinarith [hsq_pos p, hgt1]
    have h1 : 1 ≤ ((1 + s_sq p * (‖euc4SndCLM z‖ - 1)) / ‖euc4SndCLM z‖) * z 2 := by linarith
    have h2 : ‖euc4SndCLM z‖ ≤ (1 + s_sq p * (‖euc4SndCLM z‖ - 1)) * z 2 := by
      have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ ‖euc4SndCLM z‖)
      have hcan : ‖euc4SndCLM z‖ * ((1 + s_sq p * (‖euc4SndCLM z‖ - 1)) / ‖euc4SndCLM z‖ * z 2) =
          (1 + s_sq p * (‖euc4SndCLM z‖ - 1)) * z 2 := by field_simp [(by linarith : ‖euc4SndCLM z‖ ≠ 0)]
      linarith
    nlinarith

end Step1SigmaGraphD1

#print axioms Poincare4DModern.Core.s1sg_radially_squeezed_docks_and_graphData

end Poincare4DModern.Core
