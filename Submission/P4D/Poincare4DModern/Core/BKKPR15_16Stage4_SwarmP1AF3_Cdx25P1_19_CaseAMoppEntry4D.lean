import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_17_BumpedLongitudeEntry4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_08B_ChildATubeClearAndEnv4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_05A2A_ChildAH2DAndCCurve4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The corrected shell's actual entrance immersion in the mandatory
opposite Round-1 cap coordinates. This includes the strict negative
normal sign and full normal-fiber control required by the literal
ChildA model taper. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- In the actual Stage-1 offset budget, the opposite-cap coordinate
change lands within normal radius 1/8 and strictly below the zero slab,
on the whole closed input normal disk. -/
theorem cdx25p1_caseA_Apar_normal_bounds
    (sgn : Bool) {α ρ : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 200)
    (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8)
    (z : Euc4) (hz : ‖euc4SndCLM z‖ ≤ 1) :
    ‖euc4SndCLM (childA_A_par sgn (-(8 * α)) ρ z)‖ < 1 / 8 ∧
      euc4SndCLM (childA_A_par sgn (-(8 * α)) ρ z) 1 < 0 := by
  let v := euc4SndCLM z
  let w := euc4SndCLM (childA_A_par sgn (-(8 * α)) ρ z)
  have hw : w = WithLp.toLp 2 ![ρ * v 0, -(8 * α) + (if sgn then -ρ else ρ) * v 1] := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hz
  have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hz
  have hw0 : w 0 = ρ * v 0 := by rw [hw]; rfl
  have hw1 : w 1 = -(8 * α) + (if sgn then -ρ else ρ) * v 1 := by rw [hw]; rfl
  have ha : |(if sgn then -ρ else ρ) * v 1| ≤ ρ := by
    rw [abs_mul, show |if sgn then -ρ else ρ| = ρ by cases sgn <;> simp [abs_of_pos hρ0]]
    nlinarith
  have h0 : |w 0| ≤ 1 / 16 := by
    rw [hw0, abs_mul, abs_of_pos hρ0]
    nlinarith
  have h1 : |w 1| ≤ 1 / 16 := by
    rw [hw1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hα0]
    linarith
  have hn : ‖w‖ ^ 2 = |w 0| ^ 2 + |w 1| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  have hs0 := pow_le_pow_left₀ (abs_nonneg (w 0)) h0 2
  have hs1 := pow_le_pow_left₀ (abs_nonneg (w 1)) h1 2
  exact ⟨by nlinarith [norm_nonneg w], by rw [hw1]; linarith [(abs_le.mp ha).2]⟩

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

/-- Exact generic B collar transport to the opposite Round-1 B cap in
Euclidean coordinates. The equality uses the complete framing, not
just the zero section. -/
theorem cdx25p1_caseA_generic_extMap_eq_Mopp
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (hy : y.2.1.isRight = true)
    (p : Euc4)
    (hcol : G.r_col y ≤ ‖euc4FstCLM p‖)
    (hu : ‖euc4FstCLM p‖ ≤ 1) (hv : ‖euc4SndCLM p‖ ≤ 1) :
    let t := s2bParBranchTorusIdx y
    let l := r2bChildATargetLabel sep y
    let α := S1.parTorusAlpha t.1 t.2.1 t.2.2
    let ρ := S1.parTorusRho t.1 t.2.1 t.2.2
    let sgn := S1.parTorusSgn t.1 t.2.1 t.2.2
    (G.C y).disc.extMap p = (sep.M_B1 l).disc.extMap (childA_A_par sgn (-(8 * α)) ρ p) := by
  dsimp only
  let q : StandardHandle := (⟨euc4FstCLM p, mem_closedBall_zero_iff.mpr hu⟩,
    ⟨euc4SndCLM p, mem_closedBall_zero_iff.mpr hv⟩)
  have hq : handleToEuc4 q = p := euc2ProdToEuc4_euc4ToEuc2Prod p
  have hhalf := (G.hr_col y).1.trans hcol
  have hEq := r2b_C_opp_collar_eq_Mcap_parSubCap sep G y q hcol hhalf
  simp only [hy, ↓reduceIte] at hEq
  rw [← hq, (G.C y).disc.extMap_eq, hEq]
  let t := s2bParBranchTorusIdx y
  let hb := S1.parTorus_bounds t.1 t.2.1 t.2.2
  let C := sep.M_B1 (r2bChildATargetLabel sep y)
  let sg := S1.parTorusSgn t.1 t.2.1 t.2.2
  let D := C.swarmParSubCap sg (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2
  change D.disc.framing q = C.disc.extMap
    (childA_A_par sg (-(8 * S1.parTorusAlpha t.1 t.2.1 t.2.2))
      (S1.parTorusRho t.1 t.2.1 t.2.2) (handleToEuc4 q))
  rw [← D.disc.extMap_eq q]
  rfl

/-- Selected Case-A entrance in the mandatory Round-1 B cap. The
original inner collar radius and positive normal offset margins may be
prescribed before selecting the shell expansion. This establishes all
local model-taper immersion, boundary, and strict signed bounds on the
entry annulus, leaving only its continuation and global body clearance. -/
theorem cdx25p1_exists_caseA_Mopp_longitude_entry
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (hy : y.2.1.isRight = true)
    {V_inj : Set Euc4}
    (tr : S2BCollarTransition ((S1.t y.1).torusMap (s2bParBranchTorusIdx y).2.1)
      V_inj (G.C y) true)
    {r_near : ℝ} (hr : max (G.r_col y) (3 / 4) ≤ r_near) (hr1 : r_near < 1)
    (hα0 : 0 < S1.parTorusAlpha (s2bParBranchTorusIdx y).1
      (s2bParBranchTorusIdx y).2.1 (s2bParBranchTorusIdx y).2.2)
    (hα : S1.parTorusAlpha (s2bParBranchTorusIdx y).1
      (s2bParBranchTorusIdx y).2.1 (s2bParBranchTorusIdx y).2.2 ≤ 1 / 200)
    (hρ : S1.parTorusRho (s2bParBranchTorusIdx y).1
      (s2bParBranchTorusIdx y).2.1 (s2bParBranchTorusIdx y).2.2 ≤
      S1.parTorusAlpha (s2bParBranchTorusIdx y).1
        (s2bParBranchTorusIdx y).2.1 (s2bParBranchTorusIdx y).2.2 / 8) :
    let t := s2bParBranchTorusIdx y
    let l := r2bChildATargetLabel sep y
    let α := S1.parTorusAlpha t.1 t.2.1 t.2.2
    let ρ := S1.parTorusRho t.1 t.2.1 t.2.2
    let sg := S1.parTorusSgn t.1 t.2.1 t.2.2
    ∃ (d c : ℝ), 0 < d ∧ d < 1 / 8 ∧ 0 < c ∧ c ≤ 1 / 2 ∧
      ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ},
        S2BShellParams τ φ s ε_s ε_t0 ε_t1 →
        |τ| ≤ 1 / 32 → |φ| ≤ 1 / 64 → |s| ≤ 1 / 64 →
        ε_s + 3 * ε_t0 < d → ∀ sgn : Bool,
          let E := childA_entryMap (isB := false) tr τ φ s ε_s ε_t0 ε_t1 sgn c
          let F := childA_A_par sg (-(8 * α)) ρ ∘ E
          let D : Set Euc4 :=
            {z | 29 / 32 ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1}
          (∃ U : Set Euc4, IsOpen U ∧ D ⊆ U ∧ ContDiffOn ℝ ∞ F U) ∧
          (∀ z ∈ D, Function.Bijective (fderiv ℝ F z)) ∧
          (∀ z ∈ D, r_near < ‖euc4FstCLM (F z)‖ ∧ ‖euc4FstCLM (F z)‖ < 1 ∧
            ‖euc4SndCLM (F z)‖ < 1 / 8 ∧ euc4SndCLM (F z) 1 < 0) ∧
          (∀ z ∈ D, (sep.M_B1 l).disc.extMap (F z) = (G.C y).disc.extMap (E z)) ∧
          (∀ q : attachingRegion,
            (sep.M_B1 l).disc.extMap (F (handleToEuc4 q.1)) =
              (S1.t t.1).torusMap t.2.1 (cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap q))) ∧
          (∀ z ∈ D, ‖euc4FstCLM z‖ < 1 →
            tr.H (E z) ∉ cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D) := by
  dsimp only
  let t := s2bParBranchTorusIdx y
  let l := r2bChildATargetLabel sep y
  let α := S1.parTorusAlpha t.1 t.2.1 t.2.2
  let ρ := S1.parTorusRho t.1 t.2.1 t.2.2
  let sg := S1.parTorusSgn t.1 t.2.1 t.2.2
  have hρ0 : 0 < ρ := (S1.parTorus_bounds t.1 t.2.1 t.2.2).2.1
  have hr0 : (1/2 : ℝ) ≤ r_near := (by norm_num : (1/2 : ℝ) ≤ 3/4).trans
    ((le_max_right _ _).trans hr)
  obtain ⟨d,c,hd0,hd8,hc0,hc2,hData⟩ := cdx25p1_exists_bumped_longitude_entry tr hr0 hr1
  refine ⟨d,c,hd0,hd8,hc0,hc2,?_⟩
  intro τ φ s ε_s ε_t0 ε_t1 hp hτ hφ hs hε sgn
  obtain ⟨⟨U,hUo,hDU,hEcd⟩,hbdy,hBij,hBound,hExit⟩ := hData hp hτ hφ hs hε sgn
  let E := childA_entryMap (isB := false) tr τ φ s ε_s ε_t0 ε_t1 sgn c
  let A := childA_A_par sg (-(8*α)) ρ
  let F := A ∘ E
  have hAcd : ContDiff ℝ ∞ A := contDiff_childA_A_par _ _ _
  refine ⟨⟨U,hUo,hDU,hAcd.comp_contDiffOn hEcd⟩,?_,?_,?_,?_,?_⟩
  · intro z hz
    change Function.Bijective (fderiv ℝ (A ∘ E) z)
    have hecd := hEcd.contDiffAt (hUo.mem_nhds (hDU hz))
    rw [fderiv_comp z (hAcd.differentiable (by simp) _) (hecd.differentiableAt (by simp))]
    exact (childA_A_par_bijective_fderiv sg (-(8*α)) hρ0.ne' (E z)).comp (hBij z hz)
  · intro z hz
    have hb := hBound z hz
    have he := childA_A_par_fst_norm sg (-(8*α)) ρ (E z)
    have hn := cdx25p1_caseA_Apar_normal_bounds sg hα0 hα hρ0 hρ (E z)
      (hb.2.2.2.1.le.trans (by norm_num))
    change r_near < ‖euc4FstCLM (A (E z))‖ ∧ ‖euc4FstCLM (A (E z))‖ < 1 ∧
      ‖euc4SndCLM (A (E z))‖ < 1/8 ∧ euc4SndCLM (A (E z)) 1 < 0
    rw [show ‖euc4FstCLM (A (E z))‖ = ‖euc4FstCLM (E z)‖ from he]
    exact ⟨hb.2.1,hb.2.2.1,hn.1,hn.2⟩
  · intro z hz
    have hb := hBound z hz
    exact (cdx25p1_caseA_generic_extMap_eq_Mopp y hy (E z)
      ((le_max_left _ _).trans (hr.trans hb.2.1.le)) hb.2.2.1.le
      (hb.2.2.2.1.le.trans (by norm_num))).symm
  · intro q
    have hq1 : ‖euc4FstCLM (handleToEuc4 q.1)‖ = 1 := by
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact mem_sphere_zero_iff_norm.mp q.2
    have hq2 : ‖euc4SndCLM (handleToEuc4 q.1)‖ ≤ 1 := by
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact mem_closedBall_zero_iff.mp q.1.2.2
    have hqb := hBound (handleToEuc4 q.1) ⟨by linarith,hq1.le,hq2⟩
    have hEq := (cdx25p1_caseA_generic_extMap_eq_Mopp y hy (E (handleToEuc4 q.1))
      ((le_max_left _ _).trans (hr.trans hqb.2.1.le)) hqb.2.2.1.le
      (hqb.2.2.2.1.le.trans (by norm_num))).symm
    exact hEq.trans (hbdy q).2
  · exact fun z hz hz1 => (hExit z hz hz1).2

#print axioms cdx25p1_caseA_Apar_normal_bounds
#print axioms cdx25p1_caseA_generic_extMap_eq_Mopp
#print axioms cdx25p1_exists_caseA_Mopp_longitude_entry
end Poincare4DModern.Core
