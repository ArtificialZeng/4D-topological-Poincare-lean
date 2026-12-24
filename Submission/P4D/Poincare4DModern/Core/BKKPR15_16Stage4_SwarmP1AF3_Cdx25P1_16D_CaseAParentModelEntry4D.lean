import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_16B_CaseAParentEntry4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_05A2A_ChildAH2DAndCCurve4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The literal model entry in the original opposite cap coordinates.
The parent map is the same smooth parallel-subcap map used by the
existing central taper construction. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

theorem cdx25p1_caseA_parent_normal
    (sgn : Bool) {α ρ : ℝ} (hα' : α ≤ 1/200) (hρ : 0 < ρ) (hρ' : ρ ≤ α/8)
    (z : Euc4) (hz : ‖euc4SndCLM z‖ ≤ 1) :
    ‖euc4SndCLM (childA_A_par sgn (-8*α) ρ z)‖ ≤ 3/4 ∧
      (euc4SndCLM (childA_A_par sgn (-8*α) ρ z)) 1 < 0 := by
  have hα : 0 < α := by linarith
  let v := euc4SndCLM z
  let w : Euc 2 := WithLp.toLp 2 ![ρ * v 0, -8*α + (if sgn then -ρ else ρ) * v 1]
  have hw : euc4SndCLM (childA_A_par sgn (-8*α) ρ z) = w := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (_,w))).2 = w
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hz
  have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hz
  have hsign : |if sgn then -ρ else ρ| = ρ := by cases sgn <;> simp [abs_of_pos hρ]
  have h₀ : |ρ * v 0| ≤ ρ := by
    rw [abs_mul,abs_of_pos hρ]
    nlinarith [mul_le_mul_of_nonneg_left hv0 hρ.le]
  have h₁ : |(if sgn then -ρ else ρ) * v 1| ≤ ρ := by
    rw [abs_mul,hsign]
    nlinarith [mul_le_mul_of_nonneg_left hv1 hρ.le]
  have h₂ : |w 1| ≤ 8*α + ρ := by
    change |-8*α + (if sgn then -ρ else ρ) * v 1| ≤ _
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_neg (by linarith : -8*α < 0)]
    linarith
  have h₃ : |w 0| ≤ ρ := h₀
  have hN : ‖w‖ ≤ |w 0| + |w 1| := by
    have hsq : ‖w‖ ^ 2 = |w 0| ^ 2 + |w 1| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
      simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg w, abs_nonneg (w 0), abs_nonneg (w 1),
      mul_nonneg (abs_nonneg (w 0)) (abs_nonneg (w 1))]
  rw [hw]
  refine ⟨by linarith,?_⟩
  change -8*α + (if sgn then -ρ else ρ) * v 1 < 0
  linarith [(abs_le.mp h₁).2, hα]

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
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}

theorem cdx25p1_generic_B_outer_eq_parent_model
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (hy : y.2.1.isRight = true)
    (z : Euc4) (hr : max (G.r_col y) (1/2 : ℝ) ≤ ‖euc4FstCLM z‖)
    (h₁ : ‖euc4FstCLM z‖ ≤ 1) (h₂ : ‖euc4SndCLM z‖ ≤ 1) :
    let t := s2bParBranchTorusIdx y
    (G.C y).disc.extMap z =
      (sep.M_B1 (r2bChildATargetLabel sep y)).disc.extMap
        (childA_A_par (S1.parTorusSgn t.1 t.2.1 t.2.2)
          (-8 * S1.parTorusAlpha t.1 t.2.1 t.2.2) (S1.parTorusRho t.1 t.2.1 t.2.2) z) := by
  dsimp only
  let p : StandardHandle := (⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr h₁⟩,
    ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr h₂⟩)
  have hp : handleToEuc4 p = z := euc2ProdToEuc4_euc4ToEuc2Prod z
  have hCol := r2b_C_opp_collar_eq_Mcap_parSubCap sep G y p
    ((le_max_left _ _).trans hr) ((le_max_right _ _).trans hr)
  rw [← hp, (G.C y).disc.extMap_eq, hCol]
  simp only [hy, ↓reduceIte]
  let t := s2bParBranchTorusIdx y
  let hb := S1.parTorus_bounds t.1 t.2.1 t.2.2
  let C0 := (sep.M_B1 (r2bChildATargetLabel sep y)).swarmParSubCap
    (S1.parTorusSgn t.1 t.2.1 t.2.2) (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2
  change C0.disc.framing p = _
  rw [← C0.disc.extMap_eq]
  unfold C0 childA_A_par
  simp only [SmoothCap4D.swarmParSubCap, Function.comp_apply, neg_mul]
  rfl

/-- Uniform model-coordinate entry satisfying the Case-A outer-sign,
radius and smooth regularity conditions of Piece 1. This covers the
entry annulus; the central cap and the long clearance corridor are
separate obligations. -/
theorem cdx25p1_caseA_parent_model_entry
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (hy : y.2.1.isRight = true)
    {r_lo : ℝ} (hrlo : max (G.r_col y) (3/4 : ℝ) ≤ r_lo) (hrlo1 : r_lo < 1) :
    let t := s2bParBranchTorusIdx y
    let T := (S1.t t.1).torusMap t.2.1
    let Mopp := sep.M_B1 (r2bChildATargetLabel sep y)
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ},
        S2BShellParams τ φ s ε_s ε_t0 ε_t1 →
        |τ| ≤ 1/32 → |φ| ≤ 1/64 → |s| ≤ 1/64 → ε_s < δ → ∀ sgn : Bool,
        ∃ F : Euc4 → Euc4,
          let K_ent : Set Euc4 :=
            {z | 29/32 ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1}
          (∃ U : Set Euc4, IsOpen U ∧ K_ent ⊆ U ∧ ContDiffOn ℝ ∞ F U) ∧
          (∀ z ∈ K_ent, Function.Bijective (fderiv ℝ F z)) ∧
          (∀ z ∈ K_ent, r_lo < ‖euc4FstCLM (F z)‖ ∧ ‖euc4FstCLM (F z)‖ < 1 ∧
            ‖euc4SndCLM (F z)‖ ≤ 3/4 ∧ (euc4SndCLM (F z)) 1 < 0) ∧
          (∀ q : attachingRegion,
            Mopp.disc.extMap (F (handleToEuc4 q.1)) =
              T (cdxUltra25_bumpedPinchedA τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap q)) ∧
            Mopp.disc.extMap (F (handleToEuc4 q.1)) =
              T (cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap q))) ∧
          (∀ z ∈ K_ent, ‖euc4FstCLM z‖ < 1 →
            Mopp.disc.extMap (F z) ∉ T '' (cdxUltra25_bumpedPinchedA τ φ s ε_s ε_t0 ε_t1 sgn ''
              swarmFullThickTorus4D ∩ V.V_inj t) ∧
            Mopp.disc.extMap (F z) ∉ T '' (cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn ''
              swarmFullThickTorus4D ∩ V.V_inj t)) := by
  dsimp only
  let t := s2bParBranchTorusIdx y
  let T := (S1.t t.1).torusMap t.2.1
  let α := S1.parTorusAlpha t.1 t.2.1 t.2.2
  let ρ := S1.parTorusRho t.1 t.2.1 t.2.2
  let sg := S1.parTorusSgn t.1 t.2.1 t.2.2
  let A := childA_A_par sg (-8*α) ρ
  have hρ0 : 0 < ρ := (S1.parTorus_bounds t.1 t.2.1 t.2.2).2.1
  have hα200 : α ≤ 1/200 := (hClear.1 t).2.1
  have hρ8 : ρ ≤ α/8 := (hClear.1 t).2.2.1
  have hrlo0 : 1/2 ≤ r_lo := by linarith [le_max_right (G.r_col y) (3/4 : ℝ)]
  obtain ⟨tr0⟩ := s2b_exists_parBranch_collarTransition G V y
  let tr : S2BCollarTransition T (V.V_inj t) (G.C y) true := hy ▸ tr0
  obtain ⟨δ,c,hδ,_,_,_,hE⟩ := cdx25p1_exists_corrected_caseA_entry tr hrlo0 hrlo1
  refine ⟨δ/2,by positivity,?_⟩
  intro τ φ s ε_s ε_t0 ε_t1 hp hτ hφ hs hsmall sgn
  have hs' : ε_s + 3*ε_t0 < δ := by linarith [hp.hεt0_le.trans hp.hεt1_le]
  let E := childA_entryMap (isB := false) tr τ φ s ε_s ε_t0 ε_t1 sgn c
  obtain ⟨⟨U,hU,hKU,hcd⟩,hBdy,hBij,hIn,hOut⟩ := hE hp hτ hφ hs hs' sgn
  let K_ent : Set Euc4 :=
    {z | 29/32 ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1}
  have hEq (z : Euc4) (hz : z ∈ K_ent) :
      (G.C y).disc.extMap (E z) = (sep.M_B1 (r2bChildATargetLabel sep y)).disc.extMap (A (E z)) := by
    obtain ⟨_,hr,h1,h2,_⟩ := hIn z hz
    refine cdx25p1_generic_B_outer_eq_parent_model y hy (E z) ?_ h1.le (h2.le.trans (by norm_num))
    exact (max_le_max le_rfl (by norm_num : (1/2:ℝ) ≤ 3/4)).trans (hrlo.trans hr.le)
  refine ⟨A ∘ E,⟨U,hU,hKU,(contDiff_childA_A_par sg (-8*α) ρ).comp_contDiffOn hcd⟩,?_,?_,?_,?_⟩
  · intro z hz
    have hAd : DifferentiableAt ℝ A (E z) :=
      (contDiff_childA_A_par sg (-8*α) ρ).differentiable (by simp) _
    have hEd : DifferentiableAt ℝ E z :=
      (hcd.contDiffAt (hU.mem_nhds (hKU hz))).differentiableAt (by simp)
    rw [fderiv_comp z hAd hEd]
    exact (childA_A_par_bijective_fderiv sg (-8*α) hρ0.ne' (E z)).comp (hBij z hz)
  · intro z hz
    obtain ⟨_,hr,h1,h2,_⟩ := hIn z hz
    change r_lo < ‖euc4FstCLM (A (E z))‖ ∧ ‖euc4FstCLM (A (E z))‖ < 1 ∧ _
    rw [childA_A_par_fst_norm]
    exact ⟨hr,h1,cdx25p1_caseA_parent_normal sg hα200 hρ0 hρ8 (E z) (h2.le.trans (by norm_num))⟩
  · intro q
    have hq : handleToEuc4 q.1 ∈ K_ent := by
      change (29/32:ℝ) ≤ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1.1,q.1.2.1))).1‖ ∧
        ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1.1,q.1.2.1))).1‖ ≤ 1 ∧
        ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1.1,q.1.2.1))).2‖ ≤ 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4,mem_sphere_zero_iff_norm.mp q.2]
      exact ⟨by norm_num,le_rfl,mem_closedBall_zero_iff.mp q.1.2.2⟩
    change (sep.M_B1 (r2bChildATargetLabel sep y)).disc.extMap (A (E (handleToEuc4 q.1))) = _ ∧ _
    simp only [Function.comp_apply, ← hEq (handleToEuc4 q.1) hq]
    exact hBdy q
  · intro z hz hz1
    have hW := (hIn z hz).1
    have hV := tr.hV_sub_inj (tr.hH_mapsTo hW)
    have hEq' := tr.hGH (E z) hW
    change (sep.M_B1 (r2bChildATargetLabel sep y)).disc.extMap (A (E z)) ∉ _ ∧ _
    simp only [Function.comp_apply, ← hEq z hz]
    constructor
    · rintro ⟨w,⟨hw,hVin⟩,he⟩
      have he' : w = tr.H (E z) := V.hVinj_inj t hVin hV (he.trans hEq'.symm)
      exact (hOut z hz hz1).1 (he' ▸ hw)
    · rintro ⟨w,⟨hw,hVin⟩,he⟩
      have he' : w = tr.H (E z) := V.hVinj_inj t hVin hV (he.trans hEq'.symm)
      exact (hOut z hz hz1).2 (he' ▸ hw)

#print axioms cdx25p1_caseA_parent_normal
#print axioms cdx25p1_generic_B_outer_eq_parent_model
#print axioms cdx25p1_caseA_parent_model_entry
end Poincare4DModern.Core
