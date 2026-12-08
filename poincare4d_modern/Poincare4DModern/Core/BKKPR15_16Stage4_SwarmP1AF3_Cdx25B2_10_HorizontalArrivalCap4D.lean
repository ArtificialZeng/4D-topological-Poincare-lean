import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_09_ActualSphereTurn4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_07_SphereV2Refinement4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_28_ControlledSphereArrivalCap4D

/-! Attach the quarter-turn to the actual punctured sphere. The result
is a smooth cap with a horizontal variable-radius attaching frame,
finite double points and the original signed filled pairings. -/
set_option autoImplicit false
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

set_option maxHeartbeats 1800000 in
theorem cdx25B2_horizontal_arrival_cap
    {Z_body : Set M} (hBody : IsClosed Z_body) {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z_body k) :
    let Fstr := (S1.B.base k).F (S1.ρ k) ∘ Sph.Φ_str.toEquiv
    ∃ (δ a R : ℝ) (b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F'))
      (D : SmoothCap4D b) (C_ball : Set M),
      0 < δ ∧ δ ≤ Sph.ρ_punc ∧ 0 < a ∧ 1 < R-δ ∧ R+δ < 1+Sph.ε_punc ∧
      (∀ q : attachingRegion, b.map q =
        Fstr (euc2ProdToEuc4 (WithLp.toLp 2 ![Sph.x_hit.1 0-a,Sph.x_hit.1 1+δ*q.1.2.1 1],
          (R-δ*q.1.2.1 0) • q.1.1.1))) ∧
      D.disc.doublePoints.Finite ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) C_ball ∧
      (C_ball ∩ Set.range (sep.M_B1 k).disc.framing).Nonempty ∧
      Set.range D.disc.framing ⊆ C_ball ∪ Set.range (sep.M_B1 k).disc.framing ∧
      Disjoint (Set.range D.disc.framing) Z_body ∧
      (∀ l : Qv.Q.S.κ, Disjoint (Set.range D.disc.framing) (S1.T l).stage.toThickened.thickening) ∧
      (∀ m : Qv.Q.S.κ, Disjoint (Set.range D.disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) ∧
      (∀ m (u v : ClosedD2), D.disc.core u = (sep.M_B1 m).disc.core v →
        ‖(u : Euc 2)‖ < 1/2 ∧ ‖(v : Euc 2)‖ < 1/2) ∧
      (∀ m (u v : ClosedD2), D.disc.core u = (sep.M_B1 m).disc.core v →
        IsManifoldTransverseAt 4 (discCoreMap4D D.disc) (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1) ∧
      (∀ m : Qv.Q.S.κ,
        Nonempty (SwarmV5.SwarmFilledPairing r (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)
          D.disc.core (sep.M_B1 m).disc.core
          {p : ClosedD2 × ClosedD2 | D.disc.core p.1 = (sep.M_B1 m).disc.core p.2}
          (fun p => manifoldTransverseSign4D P.orient
            (discCoreMap4D D.disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1))) := by
  classical
  intro Fstr
  obtain ⟨δ,a,R,b₀,D₀,A,hδ,hδρ,ha,hRlo,hRhi,hb₀,hCore,hCoreMap,hRange,hDP,hCol,hIn,hOut,hBall,hSmallA,hObs,hDisj⟩ :=
    cdx25B2_actual_sphere_turn Sph
  let Kobs := stage3WhitneyObstacle P Qv.Q.S.F'
  let Zstage := ⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening
  let Zexact := ⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)
  let Z := (Kobs ∪ Z_body ∪ Zstage) ∪ Zexact
  have hKZ : Kobs ⊆ Z := subset_union_left.trans (subset_union_left.trans subset_union_left)
  have hZcl : IsClosed Z := by
    have hE : IsClosed Zexact := by
      dsimp only [Zexact]
      simp_rw [cdx25B2_exactDualCore_eq (sep := sep)]
      rw [Set.iUnion_union_distrib]
      exact (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1.union
        (((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
          fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed)
    exact ((Qv.Q.S.isClosed_obstacleW.union hBody).union
      ((extra05E_stage1_thickening_lf S1).isClosed_iUnion fun l =>
        (S1.T l).stage.toThickened.isCompact_thickening.isClosed)).union hE
  have hAnnZ : Disjoint (A.F '' cdx25B_annulus) Z :=
    hObs.mono_right (union_subset
      (subset_union_left.trans (subset_union_left.trans subset_union_left)) subset_union_right)
  let f : attachingRegion → Euc4 := fun q => euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)
  let g : attachingRegion → Euc4 := fun q => handleToEuc4 q.1
  have hfAnn (q : attachingRegion) : f q ∈ cdx25B_annulus := cdx25B2_param_mem (by norm_num) le_rfl q
  have hgAnn (q : attachingRegion) : g q ∈ cdx25B_annulus := by
    simpa [g,handleToEuc4] using cdx25B2_param_mem (by norm_num : (1:ℝ) ≤ 1) (by norm_num) q
  have hfNorm (q : attachingRegion) : ‖(euc4ToEuc2Prod (f q)).1‖ = 3/2 := by
    simp only [f,euc4ToEuc2Prod_euc2ProdToEuc4,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2),
      mem_sphere_zero_iff_norm.mp q.2,mul_one]
  have hgNorm (q : attachingRegion) : ‖(euc4ToEuc2Prod (g q)).1‖ = 1 := by
    simp [g,handleToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4,mem_sphere_zero_iff_norm.mp q.2]
  have hfcd : Continuous f := euc2ProdToEuc4CLM.continuous.comp
    (((continuous_subtype_val.comp (continuous_fst.comp
      (continuous_subtype_val : Continuous fun p : attachingRegion => p.1))).const_smul (3/2:ℝ)).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
  have hfi : Injective f := by
    intro p q he
    have h := congrArg euc4ToEuc2Prod he
    simp only [f,euc4ToEuc2Prod_euc2ProdToEuc4] at h
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext (smul_right_injective (Euc 2) (by norm_num : (3/2:ℝ) ≠ 0) (congrArg Prod.fst h))
    · exact Subtype.ext (congrArg Prod.snd h)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc 2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  let b : FramedDiskBoundary M Kobs := {
    map := A.F ∘ f
    isEmbedding := ((A.hcd.continuousOn.comp_continuous hfcd (fun q => A.hSub (hfAnn q))).isClosedEmbedding
      (fun p q h => hfi (A.hinj (hfAnn p) (hfAnn q) h))).isEmbedding
    disjoint_obstacle := hAnnZ.mono (by rintro _ ⟨q,rfl⟩; exact ⟨f q,hfAnn q,rfl⟩) hKZ }
  have hbsub : Set.range b.map ⊆ A.F '' cdx25B_annulus := by
    rintro _ ⟨q,rfl⟩
    exact ⟨f q,hfAnn q,rfl⟩
  have hb₀sub : Set.range b₀.map ⊆ A.F '' cdx25B_annulus := by
    rintro _ ⟨q,rfl⟩
    exact ⟨g q,hgAnn q,hIn q⟩
  have hOpenB : Disjoint (A.F '' cdx25B_openAnnulus) (Set.range b.map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ ⟨q,hq⟩
    have he := A.hinj (hfAnn q) ⟨hz.1,hz.2.1.le,hz.2.2⟩ hq
    have hh := congrArg (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖) he
    rw [hfNorm] at hh
    exact not_lt_of_ge hh.le hz.2.1
  have hInB : Disjoint (Set.range b₀.map) (Set.range b.map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p,rfl⟩ ⟨q,hq⟩
    have he := A.hinj (hfAnn q) (hgAnn p) (hq.trans (hIn p).symm)
    have hh := congrArg (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖) he
    rw [hfNorm,hgNorm] at hh
    norm_num at hh
  obtain ⟨hCsmall,hCmeet⟩ := s31c_sub25_cball_props Qv sep k
  obtain ⟨W,hW,hCW,hSmall⟩ := s2b_exists_open_nhd_controlDiam P.continuous_r
    (Qv.Q.cornerChart k).chart.isCompact_imgBall hCsmall
  let V := W ∩ (Z ∪ Set.range b.map)ᶜ
  have hV : IsOpen V := hW.inter (hZcl.union (isCompact_range b.isEmbedding.continuous).isClosed).isOpen_compl
  have hVin : Set.range b₀.map ⊆ V := fun y hy =>
    ⟨hCW (hBall (hb₀sub hy)),fun h => h.elim (fun hz => Set.disjoint_left.mp hAnnZ (hb₀sub hy) hz)
      (fun hb => Set.disjoint_left.mp hInB hy hb)⟩
  have hVZ : Disjoint V Z := Set.disjoint_left.mpr fun _ hv hz => hv.2 (Or.inl hz)
  have hVb : Disjoint V (Set.range b.map) := Set.disjoint_left.mpr fun _ hv hz => hv.2 (Or.inr hz)
  have hHalfDisj : Disjoint (D₀.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1/2})
      (D₀.disc.core '' {u : ClosedD2 | 1/2 ≤ ‖(u : Euc 2)‖}) := by
    rw [hCore]; exact Sph.hCore_half_disj
  obtain ⟨D,hFin,hDRange,_,hHalf,hGerm,hOuter⟩ :=
    s31c_attachSmoothAnnulus4D_finDP D₀ hDP hCol hHalfDisj
      A.hU A.hSub A.hcd A.hbij A.hinj hIn (fun _ => rfl) hDisj.symm
      (hAnnZ.mono_right hKZ) (hDisj.symm.mono_right hbsub) hOpenB
      V hV hVin (hVZ.mono_right hKZ) hVb
  have hRangeZ (T : Set M) (hT : T ⊆ Z) (hS : Disjoint (Set.range Sph.D_sph.disc.framing) T) :
      Disjoint (Set.range D.disc.framing) T :=
    (Disjoint.union_left (Disjoint.union_left (hS.mono_left hRange) (hAnnZ.mono_right hT))
      (hVZ.mono_right hT)).mono_left hDRange
  have hExactSub (m : Qv.Q.S.κ) :
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ∪ Set.range (sep.M_B1 m).disc.core ⊆ Z :=
    fun y hy => Or.inr (mem_iUnion.mpr ⟨m,(cdx25B2_exactDualCore_eq (sep := sep) m).symm ▸ hy⟩)
  have hHit (m : Qv.Q.S.κ) (u v : ClosedD2) (he : D.disc.core u = (sep.M_B1 m).disc.core v) :
      ‖(u : Euc 2)‖ < 1/2 := by
    by_contra hn
    rcases hOuter u (le_of_not_gt hn) with (⟨w,hw,hw'⟩|hA)|hv
    · rw [hCore] at hw'
      exact not_lt_of_ge hw (Sph.hHit_inner m w v (hw'.trans he)).1
    · exact Set.disjoint_left.mp hAnnZ hA (hExactSub m (Or.inr ⟨v,he.symm⟩))
    · exact Set.disjoint_left.mp hVZ hv (hExactSub m (Or.inr ⟨v,he.symm⟩))
  have hHalf' (u : ClosedD2) (hu : ‖(u : Euc 2)‖ ≤ 1/2) :
      D.disc.core u = Sph.D_sph.disc.core ⟨(3/2:ℝ) • u.1,by
        rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
        linarith⟩ := by rw [hHalf u hu,hCore]
  have hGerm' (u : Euc 2) (hu : ‖u‖ < 1/2) :
      discCoreMap4D D.disc =ᶠ[𝓝 u] fun x : Euc 2 => discCoreMap4D Sph.D_sph.disc ((3/2:ℝ) • x) := by
    simpa only [hCoreMap] using hGerm u hu
  have hPair (m : Qv.Q.S.κ) :=
    s31c_transport_filledPairing_scale32 P.orient Sph.D_sph D (sep.M_B1 m)
      hHalf' hGerm' (Sph.hHit_inner m) (hHit m) (Sph.hHit_transv m)
      (Classical.choice (Sph.hPair m))
  have hLoc : Set.range D.disc.framing ⊆ W ∪ Set.range (sep.M_B1 k).disc.framing := by
    intro y hy
    rcases hDRange hy with (hS | hA) | hV
    · rcases Sph.hFraming_sub (hRange hS) with h | h
      · exact Or.inl (hCW h)
      · exact Or.inr h
    · exact Or.inl (hCW (hBall hA))
    · exact Or.inl hV.1
  refine ⟨δ,a,R,b,D,W,hδ,hδρ,ha,hRlo,hRhi,hOut,hFin,hSmall,hCmeet.mono (inter_subset_inter_left _ hCW),
    hLoc,hRangeZ Z_body (subset_union_right.trans (subset_union_left.trans subset_union_left)) Sph.hFraming_disj_body,
    fun l => hRangeZ _ ((Set.subset_iUnion (fun l => (S1.T l).stage.toThickened.thickening) l).trans
      (subset_union_right.trans subset_union_left)) (Sph.hFraming_disj_stage1 l),?_,
    fun m => (hPair m).1,fun m => (hPair m).2.1,fun m => (hPair m).2.2⟩
  intro m
  rw [Set.disjoint_left]
  rintro _ ⟨u,rfl⟩ hz
  by_cases hu : ‖(u : Euc 2)‖ ≤ 1/2
  · rw [hHalf' u hu] at hz
    exact Set.disjoint_left.mp (Sph.hCore_clear_neckSlab m) ⟨_,rfl⟩ hz
  · rcases hOuter u (le_of_not_ge hu) with (⟨w,_,he⟩|hA)|hv
    · rw [hCore] at he
      exact Set.disjoint_left.mp (Sph.hCore_clear_neckSlab m) ⟨w,he⟩ hz
    · exact Set.disjoint_left.mp hAnnZ hA (hExactSub m (Or.inl hz))
    · exact Set.disjoint_left.mp hVZ hv (hExactSub m (Or.inl hz))

#print axioms cdx25B2_horizontal_arrival_cap
end Poincare4DModern.Core
