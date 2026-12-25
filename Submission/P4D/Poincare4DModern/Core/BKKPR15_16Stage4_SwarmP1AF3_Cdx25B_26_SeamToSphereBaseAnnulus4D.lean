import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_22_LiftedBaseAnnulus4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_09_JointExteriorCorridor4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section

/-! The regular base annulus begins arbitrarily close to the chosen
Stage-1 seam and ends at the actual localized sphere hit. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private r2b_seam_radial_room from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B3A_Stage1SeamAndPathCaps4D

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
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}





set_option maxHeartbeats 1000000 in
/-- From arbitrarily close to any chosen torus seam, a genuine regular
annulus reaches the normal circle over the actual sphere hit, avoiding all
body carriers and Stage-1 thickenings. This holds for every literal Body,
including bodies with an exterior-corridor shell realization. It does not
yet match the shell exit or the terminal normal framing. -/
theorem cdx25B_base_annulus_near_seam_to_hit
    (Body : Extra05ESub25BodyData G) {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphere Qv hLift S1 sep
      (⋃ y, (Body.branch y).bodyEnv) k)
    (j : Fin (S1.C k).g) (z : BoundaryS1) {T : ℝ} (hT : 0 < T)
    {Z : Set M} (hZ : IsClosed Z)
    (hClear : Disjoint (S1.B.swarmRetainedBase S1.ρ k) Z) :
    let Fstr := (S1.B.base k).F (S1.ρ k) ∘ Sph.Φ_str.toEquiv
    ∃ (t R : ℝ) (U : Set Euc4) (F : Euc4 → M),
      0 < t ∧ t < T ∧ 1 < R ∧ R < 1 + Sph.ε_punc ∧
      IsOpen U ∧ cdx25B_annulus ⊆ U ∧
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F U ∧
      (∀ p ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F p) ∘ F) p)) ∧
      Set.InjOn F cdx25B_annulus ∧
      (∀ u : BoundaryS1, F (euc2ProdToEuc4 (u.1,0)) =
        Fstr (euc2ProdToEuc4 ((S1.C k).u j + ((S1.δ k).1 j+t) • z.1,R • u.1))) ∧
      (∀ u : BoundaryS1, F (euc2ProdToEuc4 ((3/2 : ℝ) • u.1,0)) =
        Fstr (euc2ProdToEuc4 (Sph.x_hit.1,R • u.1))) ∧
      Disjoint (F '' cdx25B_annulus)
        ((Z ∪ ⋃ y, (Body.branch y).bodyEnv) ∪ ⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∧
      Disjoint (F '' cdx25B_annulus)
        (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) := by
  intro Fstr
  obtain ⟨t₀,ht₀,hroom⟩ := r2b_seam_radial_room Qv hLift S1 k j z
  let m := (1/2 : ℝ) - ‖(S1.C k).u j‖ - (S1.δ k).1 j
  let n := ‖Sph.x_hit.1-(S1.C k).u j‖ - (S1.δ k).1 j
  have hm : 0 < m := by dsimp [m]; linarith [(S1.C k).size_half (S1.δ k) j]
  have hn : 0 < n := sub_pos.mpr (Sph.hx_ret j)
  let t := min (t₀/2) (min (T/2) (min (m/2) (n/2)))
  have ht : 0 < t := lt_min (half_pos ht₀) (lt_min (half_pos hT) (lt_min (half_pos hm) (half_pos hn)))
  have htm : t ≤ m/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have htn : t ≤ n/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have htt : t < T := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have ht₀' : t ≤ t₀ := (min_le_left _ _).trans (by linarith)
  let a := (S1.C k).u j + ((S1.δ k).1 j+t) • z.1
  have hac := (hroom t ht ht₀').2
  have hδ := (S1.C k).size_pos (S1.δ k) j
  have hnorm : ‖((S1.δ k).1 j+t) • z.1‖ = (S1.δ k).1 j+t := by
    rw [norm_smul,Real.norm_of_nonneg (add_nonneg hδ.le ht.le),norm_eq_one_of_boundaryS1 z,mul_one]
  have ha : ‖a‖ < 1/2 := by
    calc ‖a‖ ≤ ‖(S1.C k).u j‖ + ‖((S1.δ k).1 j+t) • z.1‖ := norm_add_le _ _
      _ < 1/2 := by rw [hnorm]; dsimp [m] at htm hm; linarith
  have hab : a ≠ Sph.x_hit.1 := by
    intro he
    have hd : ‖a-(S1.C k).u j‖ = (S1.δ k).1 j+t := by
      dsimp only [a]; rw [add_sub_cancel_left,hnorm]
    rw [he] at hd
    dsimp [n] at htn hn
    linarith
  have hBodycl := r2b_bodyEnv_union_isClosed Body
  have hBodyclear := (cdx25B_body_union_clear_retBase Body k).symm
  obtain ⟨R,U,F,hR,hR',hU,hsub,hcd,hbij,hinj,hIn,hOut,hDisj,hSph⟩ :=
    cdx25B_lifted_base_annulus Sph hab ha Sph.hx_inner hac Sph.hx_ret
      (hZ.union hBodycl) (Disjoint.union_right hClear hBodyclear)
  exact ⟨t,R,U,F,ht,htt,hR,hR',hU,hsub,hcd,hbij,hinj,hIn,hOut,hDisj,hSph⟩

/-- The same actual annulus fits within any prescribed open control room
containing the retained base. In particular a concrete shell's U_mer
provides this input without increasing its native control radius. -/
theorem cdx25B_base_annulus_in_control_room
    (Body : Extra05ESub25BodyData G) {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphere Qv hLift S1 sep
      (⋃ y, (Body.branch y).bodyEnv) k)
    (j : Fin (S1.C k).g) (z : BoundaryS1) {T : ℝ} (hT : 0 < T)
    {W : Set M} (hW : IsOpen W) (hRoom : S1.B.swarmRetainedBase S1.ρ k ⊆ W)
    (hSmall : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) W) :
    let Fstr := (S1.B.base k).F (S1.ρ k) ∘ Sph.Φ_str.toEquiv
    ∃ (t R : ℝ) (U : Set Euc4) (F : Euc4 → M),
      0 < t ∧ t < T ∧ 1 < R ∧ R < 1 + Sph.ε_punc ∧
      IsOpen U ∧ cdx25B_annulus ⊆ U ∧
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F U ∧
      (∀ p ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F p) ∘ F) p)) ∧
      Set.InjOn F cdx25B_annulus ∧
      (∀ u : BoundaryS1, F (euc2ProdToEuc4 (u.1,0)) =
        Fstr (euc2ProdToEuc4 ((S1.C k).u j + ((S1.δ k).1 j+t) • z.1,R • u.1))) ∧
      (∀ u : BoundaryS1, F (euc2ProdToEuc4 ((3/2 : ℝ) • u.1,0)) =
        Fstr (euc2ProdToEuc4 (Sph.x_hit.1,R • u.1))) ∧
      F '' cdx25B_annulus ⊆ W ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (F '' cdx25B_annulus) ∧
      Disjoint (F '' cdx25B_annulus)
        ((⋃ y, (Body.branch y).bodyEnv) ∪ ⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∧
      Disjoint (F '' cdx25B_annulus)
        (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) := by
  intro Fstr
  have hClear : Disjoint (S1.B.swarmRetainedBase S1.ρ k) Wᶜ :=
    Set.disjoint_left.mpr fun _ hx hy => hy (hRoom hx)
  obtain ⟨t,R,U,F,ht,htT,hR,hR',hU,hsub,hcd,hbij,hinj,hIn,hOut,hDisj,hSph⟩ :=
    cdx25B_base_annulus_near_seam_to_hit Body Sph j z hT hW.isClosed_compl hClear
  have hFW : F '' cdx25B_annulus ⊆ W := by
    intro v hv
    by_contra hn
    exact Set.disjoint_left.mp hDisj hv (Or.inl (Or.inl hn))
  refine ⟨t,R,U,F,ht,htT,hR,hR',hU,hsub,hcd,hbij,hinj,hIn,hOut,hFW,hSmall.mono hFW,
    hDisj.mono_right ?_,hSph⟩
  rintro v (hv | hv)
  · exact Or.inl (Or.inr hv)
  · exact Or.inr hv

#print axioms cdx25B_base_annulus_near_seam_to_hit
#print axioms cdx25B_base_annulus_in_control_room
end Poincare4DModern.Core
