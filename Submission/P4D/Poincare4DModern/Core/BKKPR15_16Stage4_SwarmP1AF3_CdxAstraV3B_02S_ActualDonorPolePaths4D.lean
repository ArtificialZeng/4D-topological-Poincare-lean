import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02_TwoHitFingerPushAndExteriorDonor_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_87_ControlledDistinctDonor4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Paths from distinct-sheet crossings to the assigned donor pole, avoiding
the full attaching region of the moving cap. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

private theorem openCorePathIn {N O : Set M} {b : FramedDiskBoundary M O}
    (C : SmoothCap4D b) {a w : ClosedD2} (ha : a.1 ∈ OpenD2) (hw : w.1 ∈ OpenD2)
    (hN : range C.disc.core ⊆ N) :
    JoinedIn (N \ (O ∪ range b.map)) (C.disc.core a) (C.disc.core w) := by
  have h := ((convex_ball (0 : Euc 2) 1).isPathConnected
    (Metric.nonempty_ball.mpr zero_lt_one)).joinedIn a.1 ha w.1 hw
  have hc : Continuous C.zeroSheetPush := C.disc.contMDiff_extMap.continuous.comp
    (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
  rw [← C.zeroSheetPush_eq_core a, ← C.zeroSheetPush_eq_core w]
  refine (h.map hc.continuousOn).mono ?_
  rintro _ ⟨v,hv,rfl⟩
  let t : ClosedD2 := ⟨v,ball_subset_closedBall hv⟩
  rw [show C.zeroSheetPush v = C.disc.core t from C.zeroSheetPush_eq_core t]
  refine ⟨hN ⟨t,rfl⟩, ?_⟩
  rintro (hO|hb)
  · exact disjoint_left.mp C.disc.disjoint_K (C.disc.range_core_subset ⟨t,rfl⟩) hO
  · exact disjoint_left.mp C.open_disj_bdy ⟨(t,⟨0,mem_closedBall_self zero_le_one⟩),hv,rfl⟩ hb

private theorem openCorePath {O : Set M} {b : FramedDiskBoundary M O}
    (C : SmoothCap4D b) {a w : ClosedD2} (ha : a.1 ∈ OpenD2) (hw : w.1 ∈ OpenD2) :
    JoinedIn (O ∪ range b.map)ᶜ (C.disc.core a) (C.disc.core w) :=
  (openCorePathIn C ha hw (subset_univ _)).mono (fun _ h => h.2)

variable [SecondCountableTopology M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

/-- The old and transported caps coincide at an interior parameter outside the
chosen source ball. Joining there keeps both legs away from the attaching region. -/
theorem cdxAstraV3B_distinct_path_to_assigned_pole
    (D : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel)
    (hne : p.1 ≠ (Sel.partner p.1 p.2).1) :
    JoinedIn (stage3WhitneyObstacle P Qv.Q.S.F' ∪ range (s2bParBdry p.1).map)ᶜ
      ((G.C p.1).disc.core p.2.1) ((D.torus p).torusMap (torusChordMap 0)) := by
  let l := cdxAstra25_partnerBase Sel p
  obtain ⟨z,_,hz,hr,_,_⟩ := D.properties.2.2.2.2.2 p
  have hmem : torusChordMap 0 ∈ swarmFullThickTorus4D := by
    rw [← (show euc2ProdToEuc4 ((0:Euc2),0) = 0 from euc2ProdToEuc4CLM.map_zero)]
    exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (by simp) (by simp)
  have hoff : (Qv.Q.S.whitney l).core z ≠ Qv.Q.q l := by
    intro he
    apply disjoint_left.mp (D.properties.2.2.2.1 p l) ⟨_,hmem,rfl⟩
    rw [← hz,he]
    exact extra05_neckSlab_sub_exactDualCore Qv l (sep.M_B1 l) (sep.validMB1.hCollar l)
      (cdxAstra25_private_point_mem_exact Qv l)
  let v := p.2.1.1
  have hv : ‖v‖ < 1 := (Sel.P_lt_rcol p.1 p.2.1 p.2.2).trans (G.hr_col p.1).2
  let s := (1 + ‖v‖) / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hlt : ‖v‖ < s := by dsimp [s]; linarith
  have hw : ‖s • torusBaseE0‖ = s := by rw [norm_smul, Real.norm_of_nonneg hs.le, norm_torusBaseE0, mul_one]
  have hwO : s • torusBaseE0 ∈ OpenD2 := mem_ball_zero_iff.mpr (by rw [hw]; dsimp [s]; linarith)
  let w : ClosedD2 := ⟨s • torusBaseE0,ball_subset_closedBall hwO⟩
  have hd : 0 < ‖w.1 - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun e => by
    have he : s = ‖v‖ := hw.symm.trans (congrArg norm e)
    linarith))
  obtain ⟨C,_,hPole,hOutside,_⟩ := cdxUltra25B_controlled_localized_distinct_hit_to_retained_point
    Sel p.1 p.2 hne _ hd z (fun j => (hr j).le) hoff
  have hpath := openCorePath (G.C p.1) (a := p.2.1) (w := w) (mem_ball_zero_iff.mpr hv) hwO
  have hback := openCorePath C (a := w) (w := p.2.1) hwO (mem_ball_zero_iff.mpr hv)
  rw [hOutside w le_rfl, hPole, hz] at hback
  exact hpath.trans hback

#print axioms cdxAstraV3B_distinct_path_to_assigned_pole

open private cdxUltra25B_parallelBdy_sub_stage from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_70_ActualDistinctHitPushDown4D

open private safeStage safeStage_sub safeStage_bdy interior_to_retained from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_75_DonorPoleExactTransfer4D

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M] [SecondCountableTopology M] in
private theorem scalarLeg {U : Set M} (f : ℝ → M) (hf : Continuous f)
    {a b : ℝ} (hab : a ≤ b) (h : ∀ t ∈ Icc a b, f t ∈ U) : JoinedIn U (f a) (f b) :=
  (((convex_Icc a b).isPathConnected ⟨a, le_rfl, hab⟩).joinedIn
    a ⟨le_rfl,hab⟩ b ⟨hab,le_rfl⟩ |>.map hf.continuousOn).mono (image_subset_iff.mpr h)

private theorem capExitIn (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (a : ClosedD2) (ha : a.1 ∈ OpenD2) {N : Set M} (hN : IsOpen N)
    (hCoreN : range (G.C x).disc.core ⊆ N) (hBdyN : range (s2bParBdry x).map ⊆ N) :
    ∃ m ∈ (S1.t x.1).torusMap (s2bParBranchTorusIdx x).2.1 '' modelPuncturedTorus4DInt,
      JoinedIn (N \ (stage3WhitneyObstacle P Qv.Q.S.F' ∪ range (s2bParBdry x).map))
        ((G.C x).disc.core a) m := by
  classical
  let θ := torusBaseE0
  have hθ : ‖θ‖ = 1 := norm_torusBaseE0
  let C := G.C x
  let O := stage3WhitneyObstacle P Qv.Q.S.F'
  let b := s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x
  obtain ⟨V⟩ := s2b_exists_parTorusVoronoiData Qv hLift S1
  obtain ⟨tr⟩ := s2b_exists_parBranch_collarTransition G V x
  have hInj : InjOn C.disc.extMap tr.W_col := by
    intro u hu w hw he
    have hh := V.hVinj_inj (s2bParBranchTorusIdx x) (tr.hV_sub_inj (tr.hH_mapsTo hu))
      (tr.hV_sub_inj (tr.hH_mapsTo hw)) ((tr.hGH u hu).trans (he.trans (tr.hGH w hw).symm))
    exact (tr.hH_left u hu).symm.trans ((congrArg tr.H_inv hh).trans (tr.hH_left w hw))
  let z (p : ℝ × ℝ) := euc2ProdToEuc4 (p.1 • θ, p.2 • θ)
  have hzc : Continuous z := euc2ProdToEuc4CLM.continuous.comp
    ((continuous_fst.smul continuous_const).prodMk (continuous_snd.smul continuous_const))
  let F := C.disc.extMap ∘ z
  have hc : Continuous F := C.disc.contMDiff_extMap.continuous.comp hzc
  let W := z ⁻¹' tr.W_col ∩ F ⁻¹' (N \ O)
  have hWo : IsOpen W := (tr.hW_open.preimage hzc).inter
    ((hN.sdiff Qv.Q.S.isClosed_obstacleW).preimage hc)
  have hrect : ({1} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 ⊆ W := by
    rintro ⟨t,v⟩ ⟨ht,hv⟩
    obtain rfl : t = 1 := ht
    have hvn : ‖v • θ‖ ≤ 1 := by rw [norm_smul,Real.norm_of_nonneg hv.1,hθ,mul_one]; exact hv.2
    let q : attachingRegion := ⟨(⟨θ,mem_closedBall_zero_iff.mpr hθ.le⟩,
      ⟨v • θ,mem_closedBall_zero_iff.mpr hvn⟩),mem_sphere_zero_iff_norm.mpr hθ⟩
    have hzq : z (1,v) = handleToEuc4 q.1 := by simp [z,q,handleToEuc4, euc2ProdToEuc4]
    have hqa : handleToEuc4 q.1 ∈ s2bAttachingCompact := by
      change ‖(euc4ToEuc2Prod _).1‖ = 1 ∧ ‖(euc4ToEuc2Prod _).2‖ ≤ 1
      rw [euc4ToEuc2Prod_handleToEuc4]; exact ⟨hθ,hvn⟩
    refine ⟨tr.hAtt_sub (hzq ▸ hqa), ?_⟩
    change C.disc.extMap (z (1,v)) ∈ N \ O
    rw [hzq,C.disc.extMap_eq,C.disc.agrees_boundary]
    exact ⟨hBdyN ⟨q,rfl⟩,fun h => disjoint_left.mp b.disjoint_obstacle ⟨q,rfl⟩ h⟩
  obtain ⟨I,J,hI,hJ,h1,h01,hIJ⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hWo hrect
  obtain ⟨ε,hε,hεsub⟩ := Metric.isOpen_iff.mp (hI.inter hJ) 1
    ⟨h1 (mem_singleton _),h01 ⟨zero_le_one,le_rfl⟩⟩
  obtain ⟨δ,hδ,hEntry⟩ := cdxUltra25B_actual_target_radial_entry_interior (G := G) x θ hθ
  let s := min (min ε δ) 1 / 2
  have hs : 0 < s := half_pos (lt_min (lt_min hε hδ) zero_lt_one)
  have hs₁ : s < 1 := by have := min_le_right (min ε δ) (1:ℝ); dsimp [s]; linarith
  have hsε : s < ε := by have := (min_le_left (min ε δ) (1:ℝ)).trans (min_le_left ε δ); dsimp [s]; linarith
  have hsδ : s < δ := by have := (min_le_left (min ε δ) (1:ℝ)).trans (min_le_right ε δ); dsimp [s]; linarith
  have nearI {t : ℝ} (ht : 1-s ≤ t) (ht' : t ≤ 1+s) : t ∈ I ∩ J :=
    hεsub (by rw [mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith)
  have nearJ {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1+s) : v ∈ J := by
    by_cases h : v ≤ 1
    · exact h01 ⟨hv,h⟩
    · exact (nearI (t:=v) (by linarith) hv').2
  have clear (t v : ℝ) (ht : 1-s ≤ t) (ht' : t ≤ 1+s) (hv : 0 ≤ v) (hv' : v ≤ 1+s)
      (hOut : t ≠ 1 ∨ 1 < v) : F (t,v) ∈ N \ (O ∪ range b.map) := by
    obtain ⟨hw,hO⟩ := hIJ (show (t,v) ∈ I ×ˢ J from ⟨(nearI ht ht').1,nearJ hv hv'⟩)
    refine ⟨hO.1, ?_⟩
    rintro (hk | ⟨p,hp⟩)
    · exact hO.2 hk
    · have hpm : handleToEuc4 p.1 ∈ s2bAttachingCompact := by
        change ‖(euc4ToEuc2Prod _).1‖ = 1 ∧ ‖(euc4ToEuc2Prod _).2‖ ≤ 1
        rw [euc4ToEuc2Prod_handleToEuc4]
        exact ⟨mem_sphere_zero_iff_norm.mp p.2,mem_closedBall_zero_iff.mp p.1.2.2⟩
      have he := hInj hw (tr.hAtt_sub hpm) (hp.symm.trans
        ((C.disc.agrees_boundary p).symm.trans (C.disc.extMap_eq p.1).symm))
      have hbad : z (t,v) ∈ s2bAttachingCompact := he ▸ hpm
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (t • θ,v • θ))).1‖ = 1 ∧
        ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (t • θ,v • θ))).2‖ ≤ 1 at hbad
      rw [euc4ToEuc2Prod_euc2ProdToEuc4] at hbad
      have ht0 : 0 ≤ t := by linarith
      simp only [norm_smul,Real.norm_of_nonneg ht0,Real.norm_of_nonneg hv,hθ,mul_one] at hbad
      exact hOut.elim (fun h => h hbad.1) (fun h => h.not_ge hbad.2)
  have leg₁ := scalarLeg (fun v => F (1-s,v)) (hc.comp (continuous_const.prodMk continuous_id))
    (show 0 ≤ 1+s by linarith) (fun v hv => clear _ _ le_rfl (by linarith) hv.1 hv.2 (Or.inl (by linarith)))
  have leg₂ := scalarLeg (fun t => F (t,1+s)) (hc.comp (continuous_id.prodMk continuous_const))
    (show 1-s ≤ 1+s by linarith) (fun t ht => clear _ _ ht.1 ht.2 (by linarith) le_rfl (Or.inr (by linarith)))
  have leg₃ := scalarLeg (fun v => F (1+s,v)) (hc.comp (continuous_const.prodMk continuous_id))
    (show 0 ≤ 1+s by linarith) (fun v hv => clear _ _ (by linarith) le_rfl hv.1 hv.2 (Or.inl (by linarith)))
  have cross := (leg₁.trans leg₂).trans leg₃.symm
  have hF0 (t : ℝ) : F (t,0) = C.zeroSheetPush (t • θ) := by simp [F,z,SmoothCap4D.zeroSheetPush,zeroLocPush]
  rw [hF0,hF0] at cross
  have inner : (1-s) • θ ∈ OpenD2 := by rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ 1-s),hθ,mul_one]; linarith
  let w : ClosedD2 := ⟨_,ball_subset_closedBall inner⟩
  rw [show C.zeroSheetPush ((1-s)•θ) = C.disc.core w from C.zeroSheetPush_eq_core w] at cross
  exact ⟨_,hEntry s hs hsδ,(openCorePathIn C ha (w := w) inner hCoreN).trans cross⟩

/-- The whole path stays inside a caller-supplied open neighborhood of the partner core
and the receiving Stage-1 body. This permits a common body-diameter bound across donors. -/
theorem cdxAstraV3B_path_to_assigned_pole_in (D : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel)
    {N : Set M} (hN : IsOpen N) (hCore : range (G.C (Sel.partner p.1 p.2).1).disc.core ⊆ N)
    (hStage : (S1.T (Sel.partner p.1 p.2).1.1).stage.toThickened.thickening ⊆ N) :
    JoinedIn (N \ (stage3WhitneyObstacle P Qv.Q.S.F' ∪ range (s2bParBdry p.1).map))
      ((G.C p.1).disc.core p.2.1) ((D.torus p).torusMap (torusChordMap 0)) := by
  classical
  let l := cdxAstra25_partnerBase Sel p
  obtain ⟨z,_,hz,hr,_,_⟩ := D.properties.2.2.2.2.2 p
  have hmem : torusChordMap 0 ∈ swarmFullThickTorus4D := by
    rw [← (show euc2ProdToEuc4 ((0:Euc2),0) = 0 from euc2ProdToEuc4CLM.map_zero)]
    exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (by simp) (by simp)
  have hoff : (Qv.Q.S.whitney l).core z ≠ Qv.Q.q l := by
    intro he
    apply disjoint_left.mp (D.properties.2.2.2.1 p l) ⟨_,hmem,rfl⟩
    rw [← hz,he]
    exact extra05_neckSlab_sub_exactDualCore Qv l (sep.M_B1 l) (sep.validMB1.hCollar l)
      (cdxAstra25_private_point_mem_exact Qv l)
  let x := p.1
  let y := (Sel.partner p.1 p.2).1
  let v := (Sel.partner p.1 p.2).2
  let B := range (s2bParBdry (hG_eq := sep.hG_eq) x).map
  let O := stage3WhitneyObstacle P Qv.Q.S.F'
  let Kother := if x = y then (∅ : Set M) else B
  have hK : IsClosed Kother := by
    by_cases e : x = y
    · rw [show Kother = ∅ from ite_eq_left e]; exact isClosed_empty
    · let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc2) 1)
      let _ : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
        (((isCompact_sphere (0:Euc2) 1).isClosed.preimage
          (continuous_subtype_val.comp continuous_fst) : IsClosed attachingRegion).isCompact)
      simpa only [Kother,ite_eq_right e] using (isCompact_range (s2bParBdry (hG_eq := sep.hG_eq) x).isEmbedding.continuous).isClosed
  have hCR : range (G.C y).disc.core ⊆ N \ Kother := by
    intro m hm
    refine ⟨hCore hm,?_⟩
    by_cases e : x = y
    · simp [Kother,e]
    · simpa only [Kother,ite_eq_right e] using
        (disjoint_left.mp (cdxUltra25B_genericCore_clear_other_attaching (G := G) x y e) hm)
  have hBR : range (s2bParBdry (hG_eq := sep.hG_eq) y).map ⊆ N \ Kother := by
    intro m hm
    refine ⟨hStage (cdxUltra25B_parallelBdy_sub_stage (sep := sep) y hm),?_⟩
    by_cases e : x = y
    · simp [Kother,e]
    · simpa only [Kother,ite_eq_right e] using
        (disjoint_left.mp (s2b_parBdry_pw S1 (hG_eq := sep.hG_eq) (Ne.symm e)) hm)
  obtain ⟨m,hm,hpath⟩ := capExitIn (G := G) y v
    (mem_ball_zero_iff.mpr ((Sel.partner_lt_rcol p.1 p.2).trans (G.hr_col y).2))
    (hN.sdiff hK) hCR hBR
  have start : (G.C x).disc.core p.2.1 = (G.C y).disc.core v := Sel.partner_hit p.1 p.2
  have firstLeg : JoinedIn (N \ (O ∪ B)) ((G.C x).disc.core p.2.1) m := by
    rw [start]
    refine hpath.mono (fun q hq => ⟨hq.1.1,?_⟩)
    rintro (hO|hb)
    · exact hq.2 (Or.inl hO)
    · by_cases e : x = y
      · have hby : q ∈ range (s2bParBdry (hG_eq := sep.hG_eq) y).map := e ▸ hb
        exact hq.2 (Or.inr hby)
      · exact hq.1.2 (by simpa only [Kother,ite_eq_right e] using hb)
  have route := interior_to_retained (sep := sep) y hm z (fun j => (hr j).le) hoff
  rw [← hz]
  exact firstLeg.trans (route.mono (fun q hq => by
    have hS := safeStage_sub (S1 := S1) l hq.1
    refine ⟨hStage hS,?_⟩
    rintro (hO|hb)
    · exact disjoint_left.mp (S1.T l).stage.toThickened.disjoint_K hS hO
    · exact disjoint_left.mp (safeStage_bdy (sep := sep) l x) hq.1 hb))

/-- A path from each selected crossing to its assigned pole avoids the source attaching region. -/
theorem cdxAstraV3B_path_to_assigned_pole (D : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel) :
    JoinedIn (stage3WhitneyObstacle P Qv.Q.S.F' ∪ range (s2bParBdry p.1).map)ᶜ
      ((G.C p.1).disc.core p.2.1) ((D.torus p).torusMap (torusChordMap 0)) :=
  (cdxAstraV3B_path_to_assigned_pole_in D p isOpen_univ (subset_univ _) (subset_univ _)).mono
    (fun _ h => h.2)

#print axioms cdxAstraV3B_path_to_assigned_pole_in
#print axioms cdxAstraV3B_path_to_assigned_pole
end Poincare4DModern.Core
