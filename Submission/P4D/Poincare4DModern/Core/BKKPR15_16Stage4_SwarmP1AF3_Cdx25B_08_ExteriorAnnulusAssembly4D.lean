import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_03_BodyInterfaceClearances4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B1_MerTubeV2InterfaceAndSeam4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Shape-independent smooth annulus assembly for ChildB. In particular,
this interface does not require the S2B pinched shell expression and can
accept an exterior-corridor body with a different torus realization. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

def cdx25B_annulus : Set Euc4 :=
  {z | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3/2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}

def cdx25B_openAnnulus : Set Euc4 :=
  {z | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 3/2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}

/-- The remaining geometric input is a genuine regular framed annulus
with matching boundary maps, not merely a path of core circles.
Its interior and seam neighborhood avoid precisely the needed obstacles.
The sphere is already punctured and has an embedded outer collar. -/
structure Cdx25BAnnulusGeometry
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b_in : FramedDiskBoundary M K}
    (D_in : SmoothCap4D b_in) (b_out : FramedDiskBoundary M K)
    (Z_open Z_exact : Set M) (r : M → HalfLine) (η : ControlRadius) where
  U : Set Euc4
  F : Euc4 → M
  hU_open : IsOpen U
  hAnn_sub : cdx25B_annulus ⊆ U
  hF_cd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F U
  hF_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z)
  hF_inj : Set.InjOn F cdx25B_annulus
  hIn : ∀ q : attachingRegion, F (handleToEuc4 q.1) = b_in.map q
  hOut : ∀ q : attachingRegion,
    F (euc2ProdToEuc4 ((3/2 : ℝ) • (q.1.1 : Euc 2), q.1.2.1)) = b_out.map q
  hDisj_sphere : Disjoint
    (D_in.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
    (F '' cdx25B_annulus)
  V : Set M
  hV_open : IsOpen V
  hV_seam : Set.range b_in.map ⊆ V
  hAnn_K : Disjoint (F '' cdx25B_annulus ∪ V) K
  hOpen_clear : Disjoint (F '' cdx25B_openAnnulus ∪ V) Z_open
  hAnn_exact : Disjoint (F '' cdx25B_annulus ∪ V) Z_exact
  merTube : Set M
  hAnn_mer : F '' cdx25B_annulus ∪ V ⊆ merTube
  hMer_small : HasControlDiameter r η merTube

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




abbrev Cdx25BExteriorAnnulusData
    (Body : Extra05ESub25BodyData G)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus)
    {b_in : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (D_in : SmoothCap4D b_in) :=
  Cdx25BAnnulusGeometry D_in ((Body.branch x).bB j)
    ((⋃ l, (S1.T l).stage.toThickened.thickening) ∪ (⋃ y, (Body.branch y).bodyEnv) ∪
      SwarmV5Close.v5cStage1ExtObstacle S1 x.1)
    (⋃ m, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ∪ Set.range (sep.M_B1 m).disc.core)
    r (stage4TwoRoundEta_v4 η_fill)

lemma cdx25B_sphere_clear_ext
    {Z_body : Set M} {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphere Qv hLift S1 sep Z_body k)
    (l : Qv.Q.S.κ) :
    Disjoint (Set.range Sph.D_sph.disc.framing) (SwarmV5Close.v5cStage1ExtObstacle S1 l) := by
  refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
  · exact disjoint_iUnion_right.mpr fun m => Sph.hFraming_disj_stage1 m.1
  · refine disjoint_iUnion_right.mpr fun m => disjoint_iUnion_right.mpr fun j => ?_
    cases hk : S1.kind m j with
    | parallelTorus => exact Set.disjoint_empty _
    | localFill =>
      exact Sph.hFraming_disj_localFill m j (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk])
  · exact Disjoint.union_right ((Sph.hFraming_disj_collar l).mono_right (Set.image_subset_range _ _))
      (disjoint_iUnion_right.mpr fun m => Sph.hFraming_disj_collar m.1)

set_option maxHeartbeats 1600000 in
/-- Construct the exact single ChildB from a punctured dual sphere and a
regular annulus, including the original transverse signs, balanced pairing
and the frozen diameter envelope. Works for arbitrary shell realization. -/
theorem cdx25B_singleChildB_of_annulus
    (Body : Extra05ESub25BodyData G)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus)
    (Sph : S31CSub25PuncturedDualSphere Qv hLift S1 sep
      (⋃ y, (Body.branch y).bodyEnv) (s2bParBranchTorusIdx ((Body.branch x).target j)).1)
    (hCollar : Set.InjOn Sph.D_sph.disc.extMap
      {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
    (hCoreHalf : Disjoint
      (Sph.D_sph.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
      (Sph.D_sph.disc.core '' {u : ClosedD2 | 1 / 2 ≤ ‖(u : Euc 2)‖}))
    (A : Cdx25BExteriorAnnulusData Body x j Sph.D_sph) :
    Nonempty (S31CSub25SingleChildBCap Body x j) := by
  classical
  have hBdy_sub := cdx25B_bB_subset_body (Body.branch x) j
  have hSph_body (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      Disjoint (Set.range Sph.D_sph.disc.framing) (Body.branch y).bodyEnv :=
    Sph.hFraming_disj_body.mono_right (Set.subset_iUnion (fun y => (Body.branch y).bodyEnv) y)
  have hOpen_stage1 (l : Qv.Q.S.κ) :
      Disjoint (A.F '' cdx25B_openAnnulus ∪ A.V) (S1.T l).stage.toThickened.thickening :=
    A.hOpen_clear.mono_right ((Set.subset_iUnion (fun l => (S1.T l).stage.toThickened.thickening) l).trans
      (subset_union_left.trans subset_union_left))
  have hOpen_body (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      Disjoint (A.F '' cdx25B_openAnnulus ∪ A.V) (Body.branch y).bodyEnv :=
    A.hOpen_clear.mono_right ((Set.subset_iUnion (fun y => (Body.branch y).bodyEnv) y).trans
      (subset_union_right.trans subset_union_left))
  have hOpen_ext : Disjoint (A.F '' cdx25B_openAnnulus ∪ A.V)
      (SwarmV5Close.v5cStage1ExtObstacle S1 x.1) :=
    A.hOpen_clear.mono_right subset_union_right
  have hAnn_exact (m : Qv.Q.S.κ) :
      Disjoint (A.F '' cdx25B_annulus ∪ A.V)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ∪ Set.range (sep.M_B1 m).disc.core) :=
    A.hAnn_exact.mono_right (Set.subset_iUnion (fun m : Qv.Q.S.κ =>
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ∪ Set.range (sep.M_B1 m).disc.core) m)
  have hV_K := A.hAnn_K.mono_left subset_union_right
  have hV_bdy := (hOpen_body x).mono subset_union_right hBdy_sub
  obtain ⟨D, hFin, hRange, hOpen, hHalf, hGerm, hOuter⟩ :=
    s31c_attachSmoothAnnulus4D_finDP Sph.D_sph Sph.hFin hCollar hCoreHalf
      A.hU_open A.hAnn_sub A.hF_cd A.hF_bij A.hF_inj A.hIn A.hOut
      A.hDisj_sphere (A.hAnn_K.mono_left subset_union_left)
      ((hSph_body x).mono (Set.image_subset_range _ _) hBdy_sub)
      ((hOpen_body x).mono subset_union_left hBdy_sub)
      A.V A.hV_open A.hV_seam hV_K hV_bdy
  have hOuter' (u : ClosedD2) (hu : 1/2 ≤ ‖(u : Euc 2)‖) :
      D.disc.core u ∈ (Sph.D_sph.disc.core '' {w : ClosedD2 | 1/2 ≤ ‖(w : Euc 2)‖}) ∪
        A.F '' cdx25B_annulus ∪ A.V :=
    hOuter u hu
  have hHitHalf (m : Qv.Q.S.κ) (u v : ClosedD2)
      (he : D.disc.core u = (sep.M_B1 m).disc.core v) : ‖(u : Euc 2)‖ < 1/2 := by
    by_contra h
    have hh := hOuter' u (le_of_not_gt h)
    rcases hh with (⟨w, hw, hwe⟩ | hAnn) | hV
    · exact h (by
        have hi := Sph.hHit_inner m w v (hwe.trans he)
        exact False.elim (not_lt_of_ge hw hi.1))
    · exact Set.disjoint_left.mp (hAnn_exact m) (Or.inl hAnn) (Or.inr ⟨v, he.symm⟩)
    · exact Set.disjoint_left.mp (hAnn_exact m) (Or.inr hV) (Or.inr ⟨v, he.symm⟩)
  have hPairAll (m : Qv.Q.S.κ) := s31c_transport_filledPairing_scale32 P.orient
    Sph.D_sph D (sep.M_B1 m) hHalf hGerm (Sph.hHit_inner m) (hHitHalf m) (Sph.hHit_transv m)
    (Classical.choice (Sph.hPair m))
  have hOpen' : D.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
      (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
        (A.F '' cdx25B_openAnnulus ∪ A.V) := by
    intro z hz
    rcases hOpen hz with (hS | hA) | hV
    · exact Or.inl hS
    · exact Or.inr (Or.inl hA)
    · exact Or.inr (Or.inr hV)
  have hClearNeck (m : Qv.Q.S.κ) :
      Disjoint (Set.range D.disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ hz
    by_cases hu : ‖(u : Euc 2)‖ ≤ 1/2
    · rw [hHalf u hu] at hz
      exact Set.disjoint_left.mp (Sph.hCore_clear_neckSlab m) ⟨_, rfl⟩ hz
    · rcases hOuter' u (le_of_not_ge hu) with (⟨w, _, he⟩ | hAnn) | hV
      · exact Set.disjoint_left.mp (Sph.hCore_clear_neckSlab m) ⟨w, he⟩ hz
      · exact Set.disjoint_left.mp (hAnn_exact m) (Or.inl hAnn) (Or.inl hz)
      · exact Set.disjoint_left.mp (hAnn_exact m) (Or.inr hV) (Or.inl hz)
  have hMerS : (A.merTube ∩ Set.range Sph.D_sph.disc.framing).Nonempty := by
    let q : attachingRegion := extra05E_baseAttPt
    refine ⟨Sph.b_punc.map q, A.hAnn_mer (Or.inr (A.hV_seam ⟨q,rfl⟩)), ?_⟩
    exact ⟨q.1, Sph.D_sph.disc.agrees_boundary q⟩
  refine ⟨{
    CB := D
    hFin := hFin
    hOpen_disj_stage1 := fun l => (Disjoint.union_left
      ((Sph.hFraming_disj_stage1 l).mono_left (Set.image_subset_range _ _))
      (hOpen_stage1 l)).mono_left hOpen'
    hOpen_disj_body := fun y => (Disjoint.union_left
      ((hSph_body y).mono_left (Set.image_subset_range _ _))
      (hOpen_body y)).mono_left hOpen'
    hOpen_disj_ext := (Disjoint.union_left
      ((cdx25B_sphere_clear_ext Sph x.1).mono_left (Set.image_subset_range _ _))
      hOpen_ext).mono_left hOpen'
    hInner_clear_capBdy := fun m => ?_
    hClear_neckSlab := hClearNeck
    merTube := A.merTube
    S_dual := Set.range Sph.D_sph.disc.framing
    hMer_small := A.hMer_small
    hSdual_sub := Sph.hFraming_sub
    hMerS := hMerS
    hSub_merS := ?_
    hHit_inner := fun m => (hPairAll m).1
    hHit_transv := fun m => (hPairAll m).2.1
    hPair := fun m => (hPairAll m).2.2
  }⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ hmem
    have hu' : ‖(u : Euc 2)‖ ≤ 1/2 := le_of_lt hu
    rw [hHalf u hu'] at hmem
    exact Set.disjoint_left.mp (Sph.hCore_clear_capBdy m) ⟨_, rfl⟩ hmem
  · intro z hz
    rcases hRange hz with (hS | hAnn) | hV
    · exact Or.inr hS
    · exact Or.inl (A.hAnn_mer (Or.inl hAnn))
    · exact Or.inl (A.hAnn_mer (Or.inr hV))

/-- V2 supplies the two extra collar facts directly. -/
theorem cdx25B_singleChildB_of_exteriorAnnulus
    (Body : Extra05ESub25BodyData G)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
      (⋃ y, (Body.branch y).bodyEnv) (s2bParBranchTorusIdx ((Body.branch x).target j)).1)
    (A : Cdx25BExteriorAnnulusData Body x j Sph.D_sph) :
    Nonempty (S31CSub25SingleChildBCap Body x j) :=
  cdx25B_singleChildB_of_annulus Body x j Sph.toS31CSub25PuncturedDualSphere
    Sph.hCollar_inj Sph.hCore_half_disj A

/-- A single local annulus and sphere for each puncture suffice, without any
global choice of pinched shell parameters. -/
theorem cdx25B_childB_of_exteriorAnnuli
    (Body : Extra05ESub25BodyData G)
    (hLocal : ∀ x (j : Fin (Body.branch x).genus),
      ∃ Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
        (⋃ y, (Body.branch y).bodyEnv) (s2bParBranchTorusIdx ((Body.branch x).target j)).1,
        Nonempty (Cdx25BExteriorAnnulusData Body x j Sph.D_sph)) :
    Nonempty (Extra05ESub25ChildBData Body) := by
  classical
  have hCap (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (Body.branch x).genus) :
      Nonempty (S31CSub25SingleChildBCap Body x j) := by
    obtain ⟨Sph, ⟨A⟩⟩ := hLocal x j
    exact cdx25B_singleChildB_of_exteriorAnnulus Body x j Sph A
  let C : ∀ x (j : Fin (Body.branch x).genus), S31CSub25SingleChildBCap Body x j :=
    fun x j => Classical.choice (hCap x j)
  exact ⟨{
    CB := fun x j => (C x j).CB
    hFin := fun x j => (C x j).hFin
    hOpen_disj_stage1 := fun x j => (C x j).hOpen_disj_stage1
    hOpen_disj_body := fun x j => (C x j).hOpen_disj_body
    hOpen_disj_ext := fun x j => (C x j).hOpen_disj_ext
    hInner_clear_capBdy := fun x j => (C x j).hInner_clear_capBdy
    hClear_neckSlab := fun x j => (C x j).hClear_neckSlab
    m_dual := fun x j => (s2bParBranchTorusIdx ((Body.branch x).target j)).1
    merTube := fun x j => (C x j).merTube
    S_dual := fun x j => (C x j).S_dual
    C_ball := fun x j => (Qv.Q.cornerChart (s2bParBranchTorusIdx ((Body.branch x).target j)).1).chart.imgBall
    hMer_small := fun x j => (C x j).hMer_small
    hCball_small := fun x j => (s31c_sub25_cball_props Qv sep _).1
    hCM := fun x j => (s31c_sub25_cball_props Qv sep _).2
    hSdual_sub := fun x j => (C x j).hSdual_sub
    hMerS := fun x j => (C x j).hMerS
    hSub_merS := fun x j => (C x j).hSub_merS
    hHit_inner := fun x j => (C x j).hHit_inner
    hHit_transv := fun x j => (C x j).hHit_transv
    hPair := fun x j => (C x j).hPair
  }⟩

#print axioms cdx25B_singleChildB_of_annulus
#print axioms cdx25B_singleChildB_of_exteriorAnnulus
#print axioms cdx25B_childB_of_exteriorAnnuli
end Poincare4DModern.Core
