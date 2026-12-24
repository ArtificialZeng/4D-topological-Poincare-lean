import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_24_ExactSphereArrival4D

set_option maxSynthPendingDepth 3

noncomputable section

/-! Extend the punctured sphere down to any prescribed smaller exterior
radius, with exact boundary, finite double points and preserved pairings. -/
set_option autoImplicit false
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
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}





set_option maxHeartbeats 1800000 in
/-- A genuine smooth cap on the full vertical arrival boundary at any
smaller exterior radius, not merely a parametrized annulus. Its carrier
avoids the Stage-1 and body obstacles, its core avoids every exact neck
and slab, and its paired transverse hits are transported with their signs. -/
theorem cdx25B_extended_sphere_cap
    {Z_body : Set M} {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z_body k)
    (hBody : IsClosed Z_body)
    {W : Set M} (hW : IsOpen W) (hWseam : Set.range Sph.b_punc.map ⊆ W)
    {R : ℝ} (hR : 1 < R) (hR' : R < 1+Sph.ε_punc) :
    let Fstr := (S1.B.base k).F (S1.ρ k) ∘ Sph.Φ_str.toEquiv
    ∃ (b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F'))
      (D : SmoothCap4D b),
      (∀ q : attachingRegion, b.map q =
        Fstr (euc2ProdToEuc4 (Sph.x_hit.1+Sph.ρ_punc • q.1.2.1,R • q.1.1.1))) ∧
      D.disc.doublePoints.Finite ∧
      Set.range D.disc.framing ⊆
        ((Qv.Q.cornerChart k).chart.imgBall ∪ Set.range (sep.M_B1 k).disc.framing) ∪ W ∧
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
  obtain ⟨U,F,hU,hsub,hcd,hbij,hinj,hIn,hOut,hBall,hObs,hSphDisj⟩ :=
    cdx25B_exact_sphere_arrival Sph hR hR'
  let Kobs := stage3WhitneyObstacle P Qv.Q.S.F'
  let Zstage := ⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening
  let Zexact := ⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ∪
    Set.range (sep.M_B1 m).disc.core
  let Z := (Kobs ∪ Z_body ∪ Zstage) ∪ Zexact
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  have hZcl : IsClosed Z := by
    have hExact : Zexact = (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) ∪
        (⋃ m : Qv.Q.S.κ, Set.range (sep.M_B1 m).disc.core) := by
      ext y; simp only [Zexact,mem_iUnion,mem_union]
      constructor
      · rintro ⟨m,hm|hm⟩
        · exact Or.inl ⟨m,hm⟩
        · exact Or.inr ⟨m,hm⟩
      · rintro (⟨m,hm⟩|⟨m,hm⟩)
        · exact ⟨m,Or.inl hm⟩
        · exact ⟨m,Or.inr hm⟩
    have hExactcl : IsClosed Zexact := by
      rw [hExact]
      exact (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1.union
        (((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
          fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed)
    exact ((Qv.Q.S.isClosed_obstacleW.union hBody).union
      ((extra05E_stage1_thickening_lf S1).isClosed_iUnion fun l =>
        (S1.T l).stage.toThickened.isCompact_thickening.isClosed)).union hExactcl
  have hAnnZ : Disjoint (F '' cdx25B_annulus) Z := hObs.mono_right (by
    intro y hy
    rcases hy with h | h
    · exact Or.inl (Or.inl (Or.inl h))
    · obtain ⟨m,hm⟩ := mem_iUnion.mp h
      refine Or.inr (mem_iUnion.mpr ⟨m,?_⟩)
      rcases hm with hN | hC
      · rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)]
        exact Or.inl hN
      · exact Or.inr hC)
  let f : attachingRegion → Euc4 := fun q => euc2ProdToEuc4 ((3/2 : ℝ) • q.1.1.1,q.1.2.1)
  let g : attachingRegion → Euc4 := fun q => handleToEuc4 q.1
  have hfAnn (q : attachingRegion) : f q ∈ cdx25B_annulus := by
    have hu : ‖(3/2 : ℝ) • q.1.1.1‖ = 3/2 := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2),mem_sphere_zero_iff_norm.mp q.2,mul_one]
    refine ⟨?_,?_,?_⟩
    · rw [show (euc4ToEuc2Prod (f q)).1 = (3/2 : ℝ) • q.1.1.1 by simp [f,euc4ToEuc2Prod_euc2ProdToEuc4],hu]
      norm_num
    · change ‖(euc4ToEuc2Prod (f q)).1‖ ≤ 3/2
      rw [show (euc4ToEuc2Prod (f q)).1 = (3/2 : ℝ) • q.1.1.1 by simp [f,euc4ToEuc2Prod_euc2ProdToEuc4],hu]
    · rw [show (euc4ToEuc2Prod (f q)).2 = q.1.2.1 by simp [f,euc4ToEuc2Prod_euc2ProdToEuc4]]
      exact mem_closedBall_zero_iff.mp q.1.2.2
  have hgAnn (q : attachingRegion) : g q ∈ cdx25B_annulus := by
    change 1 ≤ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1.1,q.1.2.1))).1‖ ∧
      ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1.1,q.1.2.1))).1‖ ≤ 3/2 ∧
      ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1.1,q.1.2.1))).2‖ ≤ 1
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,mem_sphere_zero_iff_norm.mp q.2]
    exact ⟨le_rfl,by norm_num,mem_closedBall_zero_iff.mp q.1.2.2⟩
  have hFcont : Continuous f := euc2ProdToEuc4CLM.continuous.comp
    (((continuous_subtype_val.comp (continuous_fst.comp
      (continuous_subtype_val : Continuous fun p : attachingRegion => p.1))).const_smul (3/2 : ℝ)).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
  have hFInj : Injective f := by
    intro p q he
    have he' := congrArg euc4ToEuc2Prod he
    simp only [f,euc4ToEuc2Prod_euc2ProdToEuc4] at he'
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact smul_right_injective (Euc 2) (by norm_num : (3/2 : ℝ) ≠ 0) (congrArg Prod.fst he')
    · exact Subtype.ext (congrArg Prod.snd he')
  let b : FramedDiskBoundary M Kobs := {
    map := F ∘ f
    isEmbedding := ((hcd.continuousOn.comp_continuous hFcont (fun q => hsub (hfAnn q))).isClosedEmbedding
      (fun p q he => hFInj (hinj (hfAnn p) (hfAnn q) he))).isEmbedding
    disjoint_obstacle := hAnnZ.mono
      (by rintro _ ⟨q,rfl⟩; exact ⟨f q,hfAnn q,rfl⟩)
      (subset_union_left.trans (subset_union_left.trans subset_union_left)) }
  have hb_sub : Set.range b.map ⊆ F '' cdx25B_annulus := by
    rintro _ ⟨q,rfl⟩
    exact ⟨f q,hfAnn q,rfl⟩
  have hIn_sub : Set.range Sph.b_punc.map ⊆ F '' cdx25B_annulus := by
    rintro _ ⟨q,rfl⟩
    exact ⟨g q,hgAnn q,hIn q⟩
  have hnormf (q : attachingRegion) : ‖(euc4ToEuc2Prod (f q)).1‖ = 3/2 := by
    simp only [f,euc4ToEuc2Prod_euc2ProdToEuc4,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2),
      mem_sphere_zero_iff_norm.mp q.2,mul_one]
  have hnormg (q : attachingRegion) : ‖(euc4ToEuc2Prod (g q)).1‖ = 1 := by
    simp [g,handleToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4,mem_sphere_zero_iff_norm.mp q.2]
  have hOpenB : Disjoint (F '' cdx25B_openAnnulus) (Set.range b.map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ ⟨q,hq⟩
    have hzA : z ∈ cdx25B_annulus := ⟨hz.1,hz.2.1.le,hz.2.2⟩
    have he := hinj (hfAnn q) hzA hq
    have ht := hz.2.1
    change ‖(euc4ToEuc2Prod z).1‖ < 3/2 at ht
    rw [← he,hnormf] at ht
    exact (lt_irrefl _ ht)
  have hInB : Disjoint (Set.range Sph.b_punc.map) (Set.range b.map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p,rfl⟩ ⟨q,hq⟩
    have he := hinj (hfAnn q) (hgAnn p) (hq.trans (hIn p).symm)
    have ht := hnormf q
    rw [he,hnormg] at ht
    norm_num at ht
  let V := W ∩ (Z ∪ Set.range b.map)ᶜ
  have hVop : IsOpen V := hW.inter (hZcl.union (isCompact_range b.isEmbedding.continuous).isClosed).isOpen_compl
  have hVin : Set.range Sph.b_punc.map ⊆ V := fun y hy =>
    ⟨hWseam hy,fun h => h.elim (fun hz => Set.disjoint_left.mp hAnnZ (hIn_sub hy) hz)
      (fun hb => Set.disjoint_left.mp hInB hy hb)⟩
  have hVZ : Disjoint V Z := Set.disjoint_left.mpr fun _ hv hz => hv.2 (Or.inl hz)
  have hVb : Disjoint V (Set.range b.map) := Set.disjoint_left.mpr fun _ hv hb => hv.2 (Or.inr hb)
  have hKsub : Kobs ⊆ Z := subset_union_left.trans (subset_union_left.trans subset_union_left)
  obtain ⟨D,hFin,hRange,_,hHalf,hGerm,hOuter⟩ :=
    s31c_attachSmoothAnnulus4D_finDP Sph.D_sph Sph.hFin Sph.hCollar_inj Sph.hCore_half_disj
      hU hsub hcd hbij hinj hIn (fun _ => rfl) hSphDisj.symm
      (hAnnZ.mono_right hKsub) (hSphDisj.symm.mono_right hb_sub) hOpenB
      V hVop hVin (hVZ.mono_right hKsub) hVb
  have hRangeZ (T : Set M) (hT : T ⊆ Z) (hS : Disjoint (Set.range Sph.D_sph.disc.framing) T) :
      Disjoint (Set.range D.disc.framing) T :=
    (Disjoint.union_left (Disjoint.union_left hS (hAnnZ.mono_right hT)) (hVZ.mono_right hT)).mono_left hRange
  have hHit (m : Qv.Q.S.κ) (u v : ClosedD2) (he : D.disc.core u = (sep.M_B1 m).disc.core v) :
      ‖(u : Euc 2)‖ < 1/2 := by
    by_contra hn
    have ho := hOuter u (le_of_not_gt hn)
    rcases ho with (⟨w,hw,hw'⟩|hA)|hv
    · exact not_lt_of_ge hw (Sph.hHit_inner m w v (hw'.trans he)).1
    · exact Set.disjoint_left.mp hAnnZ hA (Or.inr (mem_iUnion.mpr ⟨m,Or.inr ⟨v,he.symm⟩⟩))
    · exact Set.disjoint_left.mp hVZ hv (Or.inr (mem_iUnion.mpr ⟨m,Or.inr ⟨v,he.symm⟩⟩))
  have hPair (m : Qv.Q.S.κ) := s31c_transport_filledPairing_scale32 P.orient
    Sph.D_sph D (sep.M_B1 m) hHalf hGerm (Sph.hHit_inner m) (hHit m) (Sph.hHit_transv m)
    (Classical.choice (Sph.hPair m))
  have hLocal : Set.range D.disc.framing ⊆
      ((Qv.Q.cornerChart k).chart.imgBall ∪ Set.range (sep.M_B1 k).disc.framing) ∪ W := by
    intro y hy
    rcases hRange hy with (hS | hA) | hV
    · exact Or.inl (Sph.hFraming_sub hS)
    · exact Or.inl (Or.inl (hBall hA))
    · exact Or.inr hV.1
  refine ⟨b,D,hOut,hFin,hLocal,hRangeZ Z_body (subset_union_right.trans (subset_union_left.trans subset_union_left))
    Sph.hFraming_disj_body,fun l => hRangeZ _ ((Set.subset_iUnion (fun l => (S1.T l).stage.toThickened.thickening) l).trans
      (subset_union_right.trans subset_union_left)) (Sph.hFraming_disj_stage1 l),?_,
    fun m => (hPair m).1,fun m => (hPair m).2.1,fun m => (hPair m).2.2⟩
  intro m
  rw [Set.disjoint_left]
  rintro _ ⟨u,rfl⟩ hz
  by_cases hu : ‖(u : Euc 2)‖ ≤ 1/2
  · rw [hHalf u hu] at hz
    exact Set.disjoint_left.mp (Sph.hCore_clear_neckSlab m) ⟨_,rfl⟩ hz
  · rcases hOuter u (le_of_not_ge hu) with (⟨w,_,he⟩|hA)|hv
    · exact Set.disjoint_left.mp (Sph.hCore_clear_neckSlab m) ⟨w,he⟩ hz
    · exact Set.disjoint_left.mp hAnnZ hA (Or.inr (mem_iUnion.mpr ⟨m,Or.inl hz⟩))
    · exact Set.disjoint_left.mp hVZ hv (Or.inr (mem_iUnion.mpr ⟨m,Or.inl hz⟩))

#print axioms cdx25B_extended_sphere_cap
end Poincare4DModern.Core
