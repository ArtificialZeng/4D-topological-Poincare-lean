import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_16G_CaseAGluedEntry4D

/-! Actual selected glued Case-A model longitude entry. Choose the
threshold before the shell and glued family. Once a matching body is
built, one full open radial collar in the opposite cap avoids ALL
Stage-2 bodies, not merely its own raw shell. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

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

private lemma cdx25p1_handle_entry_components (p : StandardHandle) :
    ‖euc4FstCLM (handleToEuc4 p)‖ = ‖(p.1 : Euc 2)‖ ∧
    ‖euc4SndCLM (handleToEuc4 p)‖ = ‖(p.2 : Euc 2)‖ := by
  change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1,p.2.1))).1‖ = _ ∧
    ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1,p.2.1))).2‖ = _
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  exact ⟨rfl,rfl⟩

/-- Matched wide glued-body longitude entry in the actual M_B1 cap.
The resulting open radial entry is jointly clear of every literal body.
It is not a completed cap on the entire disc. -/
theorem cdx25p1_selected_wide_glued_model_entry
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (hy : y.2.1.isRight = true)
    {r_lo : ℝ} (hrlo : max (G.r_col y) (3/4 : ℝ) ≤ r_lo) (hrlo1 : r_lo < 1) :
    let t := s2bParBranchTorusIdx y
    let T := (S1.t t.1).torusMap t.2.1
    let Mopp := sep.M_B1 (r2bChildATargetLabel sep y)
    ∃ a : ℝ, 0 < a ∧
      ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ},
        S2BShellParams τ φ s ε_s ε_t0 ε_t1 →
        |τ| ≤ 1/32 → |φ| ≤ 1/64 → |s| ≤ 1/64 →
        ε_s < a →
        ∀ {Ψ F_start : Euc4 → M} {L R_cap ε_cap r_H : ℝ}
          (GN : SwarmV5.SwarmGluedNeckFamily Ψ F_start
            (fun sgn => T ∘ cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn)
            L R_cap ε_cap r_H)
          {ρ : ℝ}, 0 < ρ → ρ ≤ GN.ρ_max →
          ∀ (Body : Extra05ESub25BodyData G)
            (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
            (Q : Extra05ESub25PuncturedBody G x),
            Body.branch x = .punctured Q →
            ∀ j : Fin Q.g, Q.torusMap j = GN.torusMap ρ →
              ∃ (F : Euc4 → Euc4) (a_entry : ℝ),
                29/32 ≤ a_entry ∧ a_entry < 1 ∧
                let K_ent : Set Euc4 :=
                  {z | 29/32 ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1}
                (∃ U : Set Euc4, IsOpen U ∧ K_ent ⊆ U ∧ ContDiffOn ℝ ∞ F U) ∧
                (∀ z ∈ K_ent, Function.Bijective (fderiv ℝ F z)) ∧
                (∀ z ∈ K_ent, r_lo < ‖euc4FstCLM (F z)‖ ∧ ‖euc4FstCLM (F z)‖ < 1 ∧
                  ‖euc4SndCLM (F z)‖ ≤ 3/4 ∧ (euc4SndCLM (F z)) 1 < 0) ∧
                (∀ q : attachingRegion,
                  Mopp.disc.extMap (F (handleToEuc4 q.1)) = (Q.bA j).map q) ∧
                (∀ p : StandardHandle, a_entry ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ < 1 →
                  ∀ z, Mopp.disc.extMap (F (handleToEuc4 p)) ∉ (Body.branch z).bodyEnv) := by
  dsimp only
  let t := s2bParBranchTorusIdx y
  let T := (S1.t t.1).torusMap t.2.1
  let Mopp := sep.M_B1 (r2bChildATargetLabel sep y)
  obtain ⟨δ,hδ,hEntry⟩ := cdx25p1_caseA_parent_model_entry hClear V y hy hrlo hrlo1
  obtain ⟨b,hb,hVin⟩ := cdx25p1_wide_shell_ceiling_in_open (V.V_inj t) (V.hVinj_open t) (V.hMod_Vinj t)
  refine ⟨min δ b,lt_min hδ hb,?_⟩
  intro τ φ s ε_s ε_t0 ε_t1 hp hτ hφ hs hsmall Ψ F_start L R_cap ε_cap r_H GN ρ hρ hρm Body x Q hQ j hT
  obtain ⟨F,⟨U,hU,hKU,hFcd⟩,hBij,hBounds,hBdy,hOut⟩ :=
    hEntry hp hτ hφ hs (hsmall.trans_le (min_le_left _ _)) GN.sgnV1
  let S := cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 GN.sgnV1
  let Shell := (T ∘ S) '' swarmFullThickTorus4D
  let f : Euc4 → M := Mopp.disc.extMap ∘ F
  have htilt : |τ|+(5/4:ℝ)*ε_t1 ≤ 1/16 := by
    linarith [hp.hεt1_le,hp.hεs_le]
  have hShellV : S '' swarmFullThickTorus4D ⊆ V.V_inj t :=
    hVin hp htilt (hsmall.trans_le (min_le_right _ _)) GN.sgnV1
  have hBdy' (q : attachingRegion) : f (handleToEuc4 q.1) = (Q.bA j).map q := by
    change Mopp.disc.extMap (F (handleToEuc4 q.1)) = _
    rw [(hBdy q).2, Q.hbA_eq j q, hT, GN.hbasisA_eq hρ hρm q]
    rfl
  let K_ent : Set Euc4 :=
    {z | 29/32 ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1}
  have hAtt : s2bAttachingCompact ⊆ U := fun z hz => hKU ⟨by rw [hz.1]; norm_num, hz.1.le,hz.2⟩
  have hf : ContinuousOn f U := Mopp.disc.contMDiff_extMap.continuous.comp_continuousOn hFcd.continuousOn
  have houter (z : Euc4) (hz : z ∈ modelPuncturedTorus4D)
      (hout : ¬ (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5/16)) :
      Q.torusMap j z ∈ Shell := by
    rw [hT]
    exact cdx25p1_glued_exterior_sub_shell GN hρ hρm z hz hout
  have hshell (p : StandardHandle) (hp : 29/32 ≤ ‖(p.1:Euc 2)‖) (hp1 : ‖(p.1:Euc 2)‖ < 1) :
      f (handleToEuc4 p) ∉ Shell := by
    have hn := cdx25p1_handle_entry_components p
    have hK : handleToEuc4 p ∈ K_ent := by
      change 29/32 ≤ ‖euc4FstCLM (handleToEuc4 p)‖ ∧ ‖euc4FstCLM (handleToEuc4 p)‖ ≤ 1 ∧
        ‖euc4SndCLM (handleToEuc4 p)‖ ≤ 1
      rw [hn.1,hn.2]
      exact ⟨hp,hp1.le,mem_closedBall_zero_iff.mp p.2.2⟩
    have h := (hOut (handleToEuc4 p) hK (hn.1.trans_lt hp1)).2
    change f (handleToEuc4 p) ∉ T '' (S '' swarmFullThickTorus4D ∩ V.V_inj t) at h
    rw [inter_eq_left.mpr hShellV, Set.image_image] at h
    exact h
  obtain ⟨a₀,ha₀,ha₀1,hOwn⟩ :=
    cdx25p1_caseA_entry_clear_own_body Q j Shell houter f U hU hf hAtt hBdy' hshell
  let Z := ⋃ z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // z ≠ x},
    (Body.branch z.1).bodyEnv
  have hZ : IsClosed Z := ((r2b_bodyEnv_lf Body).comp_injective Subtype.val_injective).isClosed_iUnion
    (fun z => (r2b_bodyBranch_isCompact Body z.1).isClosed)
  have hBA : Set.range (Q.bA j).map ⊆ (Body.branch x).bodyEnv := by
    rw [hQ]
    exact cdx25p1_body_bA_subset (.punctured Q) j
  have hZA : Disjoint (Set.range (Q.bA j).map) Z :=
    disjoint_iUnion_right.mpr fun z => (Body.bodies_pw z.2.symm).mono_left hBA
  obtain ⟨a₁,ha₁,ha₁1,hForeign⟩ :=
    cdx25p1_entry_near_boundary_clear_closed f U hU hf hAtt hZ
      (fun q h => Set.disjoint_left.mp hZA ⟨q,(hBdy' q).symm⟩ h)
  refine ⟨F,max a₀ a₁,ha₀.trans (le_max_left _ _),max_lt ha₀1 ha₁1,
    ⟨U,hU,hKU,hFcd⟩,hBij,hBounds,hBdy',?_⟩
  intro p hp hp1 z
  change f (handleToEuc4 p) ∉ (Body.branch z).bodyEnv
  by_cases hz : z = x
  · subst z
    rw [hQ]
    exact hOwn p ((le_max_left _ _).trans hp) hp1
  · exact fun hm => hForeign p ((le_max_right _ _).trans hp) (mem_iUnion.mpr ⟨⟨z,hz⟩,hm⟩)

#print axioms cdx25p1_selected_wide_glued_model_entry
end Poincare4DModern.Core
