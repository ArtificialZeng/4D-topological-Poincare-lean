import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_34_PathSpecificChildATaper4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_19_CaseAMoppEntry4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact selected-wide witness to the corrected ChildA input geometry.
Every shell parameter, sign, chart, longitude and index comes from the
literal selected body. Only the parent radial corridor and its actual
clearances remain to be selected. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Cdx25p1CorridorGenericFamily sep} {Sel : Extra05EPunctureSelection G}

abbrev Cdx25p1SelectedBodyPuncIdx (D : CdxUltra25SelectedWideBodyData Sel) :=
  Σ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, Fin (D.Body.branch x).genus

def cdx25p1_selectedPunc (D : CdxUltra25SelectedWideBodyData Sel)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (D.Body.branch x).genus) : S2BPuncIdx Sel :=
  ⟨x,(D.B.branch x).puncEquiv (D.f x j)⟩

/-- On this exact body, the numerical parent-collar inputs can be
assembled per puncture without any shape-free body-factory assumption. -/
structure Cdx25p1SelectedNearData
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
    (Body : Extra05ESub25BodyData G) where
  r_near : ∀ x, Fin (Body.branch x).genus → ℝ
  δ_t_max : ∀ x, Fin (Body.branch x).genus → ℝ
  hr_near : ∀ x j,
    let y := (Body.branch x).target j
    max (G.r_col (s2bOppBranch y)) (3/4 : ℝ) ≤ r_near x j ∧ r_near x j < 1
  hδ : ∀ x j, 0 < δ_t_max x j ∧ δ_t_max x j ≤ 1/4
  hNear : ∀ x j,
    let y := (Body.branch x).target j
    let C := sep.M_B1 (r2bChildATargetLabel sep y)
    (∀ m, Disjoint
      (C.disc.framing '' {p : StandardHandle | r_near x j ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ 3/4})
      ((sep.M_B1 m).disc.core '' {w : ClosedD2 | ‖(w : Euc 2)‖ ≤ 1/2})) ∧
    ∃ δ_in : ℝ, 0 < δ_in ∧
      Disjoint
        (C.disc.framing '' {p : StandardHandle | r_near x j ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ 3/4})
        (C.disc.framing '' {q : StandardHandle | ‖(q.1 : Euc 2)‖ ≤ 1/2 ∧ ‖(q.2 : Euc 2)‖ ≤ δ_in})

def cdx25p1_selected_path_baseGeometry
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (D : CdxUltra25SelectedWideBodyData Sel) (N : Cdx25p1SelectedNearData D.Body)
    (tr_opp : ∀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      S2BCollarTransition
        ((S1.t (s2bParBranchTorusIdx y).1).torusMap (s2bParBranchTorusIdx y).2.1)
        (D.V.V_inj (s2bParBranchTorusIdx y)) (G.C (s2bOppBranch y)) (!y.2.1.isRight)) :
    Cdx25p1ChildABaseGeometry D.Body := by
  let p := cdx25p1_selectedPunc D
  refine {
    hBody_union_cl := cdxUltra25_selectedWideBody_union_closed D
    V_inj := D.V.V_inj
    hVinj_open := D.V.hVinj_open
    hMod_Vinj := D.V.hMod_Vinj
    hVinj_dom := D.V.hVinj_dom
    hVinj_inj := D.V.hVinj_inj
    tr_opp := tr_opp
    τ_star := fun x j => D.W.old.τ_star (p x j)
    φ_star := fun x j => D.W.old.φ_star (p x j)
    s_star := fun x j => D.W.old.s_star (p x j)
    ε_s := fun x j => D.W.old.ε_s (p x j)
    ε_t0 := fun x j => D.W.old.ε_t0 (p x j)
    ε_t1 := fun x j => D.W.old.ε_t1 (p x j)
    sgn := fun x j => (D.GN.glued (p x j)).sgnV1
    hp_params := fun x j => D.W.old.hp_params (p x j)
    hτ_pos := fun x j => (D.hTight (p x j)).1
    hτ_tight := fun x j => (D.hTight (p x j)).2.1
    hφ_tight := fun x j => (D.hTight (p x j)).2.2.1
    hs_tight := fun x j => (D.hTight (p x j)).2.2.2
    hbA_shell := fun x j q => cdx25p1_selectedWide_old_longitude_eq D x j q
    r_near := N.r_near
    c_bound := fun _ _ => 3/4
    c₀ := fun _ _ => 3/8
    δ_t_max := N.δ_t_max
    hr_near_bounds := N.hr_near
    hc_bounds := ?_
    hNear_clear_inner := ?_
    hV0_lt_c0 := ?_
  }
  · intro x j
    dsimp only
    rw [(D.hSelected x j).2.2.2.1]
    exact ⟨by norm_num,by norm_num,by norm_num,(N.hδ x j).1,(N.hδ x j).2⟩
  · intro x j
    dsimp only
    rw [(D.hSelected x j).2.2.2.1]
    exact N.hNear x j
  · intro x j
    dsimp only
    let t := s2bParBranchTorusIdx ((D.Body.branch x).target j)
    let ρ := S1.parTorusRho t.1 t.2.1 t.2.2
    let α := S1.parTorusAlpha t.1 t.2.1 t.2.2
    have hρ0 : 0 < ρ := (S1.parTorus_bounds t.1 t.2.1 t.2.2).2.1
    have hρ : ρ ≤ α/8 := (hClear.1 t).2.2.1
    have hα : α ≤ 1/200 := (hClear.1 t).2.1
    have hτ := (D.hTight (p x j)).2.1
    have hτ_le : D.W.old.τ_star (p x j) ≤ 1/32 := (le_abs_self _).trans hτ
    change ρ * (8 * D.W.old.τ_star (p x j)) < 3/8
    nlinarith [mul_le_mul_of_nonneg_left hτ_le hρ0.le]

/-- The Case-A offset geometry automatically has the strict room
needed by the analytic taper, at the actual selected angles. -/
theorem cdx25p1_caseA_path_room
    (sgn : Bool) {α ρ s δ_t : ℝ} (hα0 : 0 < α) (hα : α ≤ 1/200)
    (hρ0 : 0 < ρ) (hρ : ρ ≤ α/8) (hs : |s| ≤ 1/64)
    (hδ0 : 0 < δ_t) (hδ : δ_t ≤ 1/4) :
    (∀ w : Euc 2, ‖w‖ < 15/16 →
      ‖(WithLp.toLp 2 ![ρ*w 0,-(8*α)+(if sgn then -ρ else ρ)*w 1] : Euc 2)‖ ≤ 3/4) ∧
    (∀ w : Euc 2, ‖w‖ < 15/16 → -(8*α)+(if sgn then -ρ else ρ)*w 1 < 0) ∧
    ((3/8 : ℝ)^2 + max ((-(8*α)+(if sgn then -ρ else ρ)*(8*s))^2) (δ_t^2) < (3/4 : ℝ)^2) := by
  have hW (w : Euc 2) (hw : ‖w‖ ≤ 1) :
      ‖(WithLp.toLp 2 ![ρ*w 0,-(8*α)+(if sgn then -ρ else ρ)*w 1] : Euc 2)‖ < 1/8 ∧
      -(8*α)+(if sgn then -ρ else ρ)*w 1 < 0 := by
    let z := euc2ProdToEuc4 ((0 : Euc 2), w)
    have hz : euc4SndCLM z = w := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 ((0 : Euc 2),w))).2 = w
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h := cdx25p1_caseA_Apar_normal_bounds sgn hα0 hα hρ0 hρ z (hz.symm ▸ hw)
    have he : euc4SndCLM (childA_A_par sgn (-(8*α)) ρ z) =
        WithLp.toLp 2 ![ρ*w 0,-(8*α)+(if sgn then -ρ else ρ)*w 1] := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4,hz]
    have h2 := h.2
    rw [he] at h2
    exact ⟨he ▸ h.1,h2⟩
  refine ⟨fun w hw => (hW w (hw.le.trans (by norm_num))).1.le.trans (by norm_num),
    fun w hw => (hW w (hw.le.trans (by norm_num))).2,?_⟩
  have hsign : |if sgn then -ρ else ρ| = ρ := by cases sgn <;> simp [abs_of_pos hρ0]
  have hV : |-(8*α)+(if sgn then -ρ else ρ)*(8*s)| ≤ 1/8 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8),abs_of_pos hα0,
      abs_mul,hsign,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8)]
    nlinarith [mul_le_mul_of_nonneg_left hs hρ0.le]
  have hV2 : (-(8*α)+(if sgn then -ρ else ρ)*(8*s))^2 ≤ (1/4 : ℝ)^2 := by
    have h2 := pow_le_pow_left₀ (abs_nonneg (-(8*α)+(if sgn then -ρ else ρ)*(8*s)))
      (hV.trans (by norm_num : (1/8 : ℝ) ≤ 1/4)) 2
    simpa only [sq_abs] using h2
  have hD2 := pow_le_pow_left₀ hδ0.le hδ 2
  have hM := max_le hV2 hD2
  linarith

#print axioms cdx25p1_selectedPunc
#print axioms cdx25p1_selected_path_baseGeometry
#print axioms cdx25p1_caseA_path_room
end Poincare4DModern.Core
