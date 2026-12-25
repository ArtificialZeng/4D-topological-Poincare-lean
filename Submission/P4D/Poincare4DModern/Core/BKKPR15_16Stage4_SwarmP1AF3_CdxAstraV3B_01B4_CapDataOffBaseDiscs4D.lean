import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01B2_LocalSeamAnchors4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01B3_TorusSlidesPastBaseDiscs4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Round-two cap data from clean base paths

A core hit may use any base path along which the core remains clear. When
the closed normal fibers over that path have the same obstacle membership
as their centers, the full exterior meridian can slide to the signed anchor.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff InnerProductSpace Classical

open private bdyV2_anchor_open_in_disc from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_05C_Stage2FullCaps4D

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {L : Set M} {b : FramedDiskBoundary M L}

structure CdxAstraV3BStagePaths
    {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b) (K_bB : Set M) : Prop where
  hTor_clear : ∀ j₂ : Fin st.toThickened.genus,
    Disjoint (st.torusMap j₂ '' modelPuncturedTorus4D) K_bB
  hOuter_clear : ∀ (u : Euc 2) (v : ClosedD2),
    (3 / 4 : ℝ) ≤ ‖u‖ → ‖u‖ < 1 →
      st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ K_bB
  hFiber_iff : ∀ (u : Euc 2),
    ‖u‖ < 1 →
    (∀ j₂ : Fin st.toThickened.genus,
      punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) →
    ∀ v : ClosedD2,
      st.baseMap (euc2ProdToEuc4 (u, v.1)) ∈ K_bB ↔
        st.baseMap (euc2ProdToEuc4 (u, 0)) ∈ K_bB
  hPath_clear : ∀ (u₀ u₁ : Euc 2),
    u₀ ∈ cdxAstraV3BOpenBase st.toThickened.genus →
    u₁ ∈ cdxAstraV3BOpenBase st.toThickened.genus →
    st.baseMap (euc2ProdToEuc4 (u₀, 0)) ∉ K_bB →
    st.baseMap (euc2ProdToEuc4 (u₁, 0)) ∉ K_bB →
    ∃ α : C(unitInterval, Euc 2),
      α 0 = u₀ ∧ α 1 = u₁ ∧
      ∀ s : unitInterval,
        α s ∈ cdxAstraV3BOpenBase st.toThickened.genus ∧
        st.baseMap (euc2ProdToEuc4 (α s, 0)) ∉ K_bB


namespace CdxAstraV3BStagePaths

variable {st : SmoothModelSurfaceStage4D b} {K₀ K₁ : Set M}

private def goodBase (st : SmoothModelSurfaceStage4D b) (K₀ : Set M) : Set (Euc 2) :=
  (fun u : Euc 2 => euc2ProdToEuc4 (u,0)) ⁻¹' (st.baseOpenDom ∩ st.baseMap ⁻¹' K₀ᶜ)

private lemma goodBase_open (st : SmoothModelSurfaceStage4D b) (hK₀ : IsClosed K₀) :
    IsOpen (goodBase st K₀) :=
  (st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage st.isOpen_baseOpenDom
    hK₀.isOpen_compl).preimage (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))

private lemma in_goodBase (st : SmoothModelSurfaceStage4D b) {u : Euc 2}
    (hu : u ∈ cdxAstraV3BOpenBase st.toThickened.genus)
    (h : st.baseMap (euc2ProdToEuc4 (u,0)) ∉ K₀) : u ∈ goodBase st K₀ := by
  let q : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu.1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hq : q ∈ puncturedDiscBase st.toThickened.genus st.genus_pos := fun i => (hu.2 i).le
  exact ⟨st.base_subset_dom ⟨q,hq,rfl⟩,h⟩

private lemma clear_at_base (F : CdxAstraV3BStagePaths st K₀)
    (h : ∀ x ∈ st.toThickened.thickening \ Set.range b.map, x ∉ K₀ → x ∉ K₁)
    (u : Euc 2) (hu : u ∈ cdxAstraV3BOpenBase st.toThickened.genus)
    (hfree : u ∈ goodBase st K₀) (v : ClosedD2) :
    st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ K₁ := by
  let q : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu.1.le⟩, v)
  have hq : q ∈ puncturedDiscBase st.toThickened.genus st.genus_pos := fun i => (hu.2 i).le
  apply h _ ⟨?_, bdyV2_stage_basePt_not_bdry' st hq hu.1⟩ (fun hk => hfree.2
    ((F.hFiber_iff u hu.1 (fun i => (hu.2 i).le) v).mp hk))
  rw [st.thickening_eq]; exact Or.inl ⟨_, ⟨q,hq,rfl⟩,rfl⟩

private lemma clear_at_torus (F : CdxAstraV3BStagePaths st K₀)
    (h : ∀ x ∈ st.toThickened.thickening \ Set.range b.map, x ∉ K₀ → x ∉ K₁)
    (j : Fin st.toThickened.genus) : Disjoint (st.torusMap j '' modelPuncturedTorus4D) K₁ := by
  rw [Set.disjoint_left]
  rintro _ ⟨z,hz,rfl⟩
  apply h _ ⟨?_, bdyV2_stage_torusPt_not_bdry' st j hz⟩
    (Set.disjoint_left.mp (F.hTor_clear j) ⟨_,hz,rfl⟩)
  rw [st.thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j,z,hz,rfl⟩)

private lemma clear_at_seam (j : Fin st.toThickened.genus)
    (H : Disjoint (st.torusMap j '' modelPuncturedTorus4D) K₀)
    (e : BoundaryS1) (v : ClosedD2) :
    st.baseMap (euc2ProdToEuc4 (punctureCenter st.toThickened.genus j +
      punctureRadius st.toThickened.genus • e.1, v.1)) ∉ K₀ := by
  let p : attachingRegion := ⟨(boundaryS1ToD2 e, v), e.2⟩
  have he := st.seam_glue j p
  change st.baseMap (euc2ProdToEuc4 (punctureCenter st.toThickened.genus j +
      punctureRadius st.toThickened.genus • e.1, v.1)) =
    st.torusMap j (torusThickMap (st.seamParam j e).1.1.1 (st.seamParam j e).1.2.1 v.1) at he
  rw [he]
  exact Set.disjoint_left.mp H ⟨_, ⟨((st.seamParam j e).1,v),
    ⟨le_of_eq (st.seamParam j e).2.symm,trivial⟩, rfl⟩, rfl⟩

private lemma goodBase_seam (F : CdxAstraV3BStagePaths st K₀)
    (j : Fin st.toThickened.genus) (e : BoundaryS1) :
    punctureCenter st.toThickened.genus j + punctureRadius st.toThickened.genus • e.1 ∈ goodBase st K₀ := by
  let v : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  let p : attachingRegion := ⟨(boundaryS1ToD2 e, v), e.2⟩
  have hs : punctureSeamMap st.toThickened.genus st.genus_pos j p ∈ punctureSeam st.toThickened.genus j := by
    change ‖(punctureCenter st.toThickened.genus j + punctureRadius st.toThickened.genus • e.1) -
      punctureCenter st.toThickened.genus j‖ = _
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (punctureRadius_pos st.genus_pos).le,
      norm_eq_one_of_boundaryS1, mul_one]
  exact ⟨st.base_subset_dom ⟨_, punctureSeam_subset_puncturedDiscBase st.genus_pos j hs, rfl⟩,
    clear_at_seam j (F.hTor_clear j) e v⟩

private lemma path_to (F : CdxAstraV3BStagePaths st K₀)
    {u v : Euc 2} (hv : v ∈ cdxAstraV3BOpenBase st.toThickened.genus)
    (hfree : st.baseMap (euc2ProdToEuc4 (v,0)) ∉ K₀)
    (hu : u ∈ cdxAstraV3BOpenBase st.toThickened.genus) (hc : u ∈ goodBase st K₀) :
    ∃ α : C(unitInterval, Euc 2), α 0 = u ∧ α 1 = v ∧ ∀ t,
      α t ∈ cdxAstraV3BOpenBase st.toThickened.genus ∧ α t ∈ goodBase st K₀ := by
  obtain ⟨α,ha,hb,h⟩ := F.hPath_clear u v hu hv hc.2 hfree
  exact ⟨α,ha,hb,fun t => ⟨(h t).1,in_goodBase st (h t).1 (h t).2⟩⟩

end CdxAstraV3BStagePaths
open CdxAstraV3BStagePaths

variable [SecondCountableTopology M] {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma cdxAstraV3B_GA_slide_obs
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (hS2_lf : LocallyFinite fun m : Qv.Q.S.κ =>
      ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier)
    (l : Qv.Q.S.κ) (j' : Fin (S1.T l).stage.toThickened.genus)
    {K_ext : Set M} (hK_cl : IsClosed K_ext)
    (hGA_avoid : Disjoint (S2_r1.GA l j').bodyCarrier K_ext) :
    let K_other : Set M := ⋃ (x : Σ m : Qv.Q.S.κ,
        Fin (S1.T m).stage.toThickened.genus ⊕ Fin (S1.T m).stage.toThickened.genus)
      (_ : x ≠ ⟨l, Sum.inl j'⟩),
      Sum.elim (fun j'' => (S2_r1.GA x.1 j'').bodyCarrier)
        (fun j'' => (S2_r1.GB x.1 j'').bodyCarrier) x.2
    let K_av : Set M := K_ext ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening ∪ K_other
    IsClosed K_av ∧
    (∀ x ∈ ((S2_r1.GA l j').stage.toThickened.thickening \
      Set.range ((S1.T l).stage.toThickened.basisA j').map), x ∉ v6StepDKbB Qv → x ∉ K_av) ∧
    (K_ext ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening ∪
      ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier) ⊆
      K_av ∪ (S2_r1.GA l j').stage.toThickened.thickening := by
  intro K_other K_av
  have hKother_cl := (bdyV2_s2_closed_of_lf Qv hLift S1 S2_r1 hS2_lf).2 ⟨l, Sum.inl j'⟩
  refine ⟨((hK_cl.union (bdyV2_v6StepDKbB_isClosed Qv)).union
    (bdyV2_surfaceStage_thickening_isCompact (S1.T l).stage).isClosed).union hKother_cl, ?_, ?_⟩
  · rw [← bdyV2_height1_bodyCarrier_eq (S2_r1.GA l j')]
    rintro y ⟨hyG, hynB⟩ hsafe hm
    rcases hm with ((hKe | hKb) | hS1) | hKo
    · exact Set.disjoint_left.mp hGA_avoid hyG hKe
    · exact hsafe hKb
    · exact hynB (S2_r1.seamA l j' ▸ ⟨hyG, hS1⟩)
    · rcases Set.mem_iUnion.mp hKo with ⟨x, hx⟩; rcases Set.mem_iUnion.mp hx with ⟨hne, hyx⟩
      exact Set.disjoint_left.mp (S2_r1.branchBodiesDisjoint_global hne.symm) hyG hyx
  · rintro y (((hKe | hKb) | hS1) | hKs2)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hKe)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hKb)))
    · exact Or.inl (Or.inl (Or.inr hS1))
    · rcases Set.mem_iUnion.mp hKs2 with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
      rcases hj'' with hGA | hGB
      · by_cases he : (⟨m, j''⟩ : Σ k, Fin (S1.T k).stage.toThickened.genus) = ⟨l, j'⟩
        · cases he; right; rwa [← bdyV2_height1_bodyCarrier_eq]
        · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, Sum.inl j''⟩,
            Set.mem_iUnion.mpr ⟨fun h => he (by cases h; rfl), hGA⟩⟩))
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, Sum.inr j''⟩,
          Set.mem_iUnion.mpr ⟨(fun h => by cases h), hGB⟩⟩))

theorem cdxAstraV3B_GA_all_caps_nobB_of_clear_paths
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (hS2_lf : LocallyFinite fun m : Qv.Q.S.κ =>
      ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hTor_avoid : Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) K_ext)
    (hTor_shell : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ U_shell)
    (hGA_avoid : Disjoint (S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier K_ext)
    (hGA_shell : (S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier ⊆ U_shell)
    (F : CdxAstraV3BStagePaths (S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).stage (v6StepDKbB Qv))
    (hOrthoCap : ∃ ε_μ : ℝ, 0 < ε_μ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε_μ →
        ∃ D_tor : C(ClosedD2, M),
          (∀ w : BoundaryS1, D_tor (boundaryS1ToD2 w) =
            (S1.t l).torusMap j (torusThickMap r2bNegOrthoS1.1 torusBaseE0 ((1 + ε) • w.1))) ∧
          Disjoint (Set.range D_tor)
            ((K_ext ∪ ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
                (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier) ∪
              v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_tor ⊆ U_shell) :
    let j' : Fin (S1.T l).stage.toThickened.genus := j.cast (S1.stage1_basis_props l).1.symm
    let st := (S2_r1.GA l j').stage
    let K_bad : Set M := K_ext ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening ∪
      ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier
    (∀ u₀ : Euc 2, st.baseMap (euc2ProdToEuc4 (u₀,0)) ∉ v6StepDKbB Qv → ‖u₀‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus < ‖u₀ - punctureCenter st.toThickened.genus j₂‖) →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = st.baseMap (euc2ProdToEuc4 (u₀, (1 + r₀) • z.1))) ∧
          Disjoint (Set.range D) K_bad ∧ Set.range D ⊆ U_shell) ∧
    (∀ (j₂ : Fin st.toThickened.genus) (e_rad : BoundaryS1),
      let u_s := punctureCenter st.toThickened.genus j₂ + punctureRadius st.toThickened.genus • e_rad.1
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = st.baseMap (euc2ProdToEuc4 (u_s, (1 + r₀) • z.1))) ∧
          Disjoint (Set.range D) K_bad ∧ Set.range D ⊆ U_shell) ∧
    (∀ (j₂ : Fin st.toThickened.genus) (θ₀ φ₀ : BoundaryS1), (θ₀, φ₀) ∈ torusPunctured2D →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + r₀) • z.1))) ∧
          Disjoint (Set.range D) K_bad ∧ Set.range D ⊆ U_shell) := by
  intro j' st K_bad
  have hCollar : ∀ (u : Euc 2) (v : ClosedD2), 1 - (1/4 : ℝ) ≤ ‖u‖ → ‖u‖ < 1 →
      st.baseMap (euc2ProdToEuc4 (u,v.1)) ∉ v6StepDKbB Qv :=
    fun u v h₁ h₂ => F.hOuter_clear u v (by linarith) h₂
  obtain ⟨t_anc, r_anc, ht0, ht1, hranc0, _, hAnc⟩ := cdxAstraV3B_GA_anchor_cap_nobB_of_orthoCap
    Qv hLift hCorner_pw S1 hKind hExt S2_r1 hS2_lf l j
    (by norm_num : (0:ℝ) < 1/4) hCollar hK_cl hU_open hTor_avoid hTor_shell hGA_avoid hGA_shell hOrthoCap
  obtain ⟨hKav_cl, hOpen_av, hBad_sub⟩ :=
    cdxAstraV3B_GA_slide_obs Qv hLift S1 S2_r1 hS2_lf l j' hK_cl hGA_avoid
  have hSt_sh : st.toThickened.thickening ⊆ U_shell := by
    rwa [← bdyV2_height1_bodyCarrier_eq (S2_r1.GA l j')]
  obtain ⟨hanc_lt, hanc_out⟩ := bdyV2_anchor_open_in_disc st.genus_pos ht0 (ht1.trans_le (min_le_right _ _)) r2bNegOrthoS1
  let K_other : Set M := ⋃ (x : Σ m : Qv.Q.S.κ,
      Fin (S1.T m).stage.toThickened.genus ⊕ Fin (S1.T m).stage.toThickened.genus)
    (_ : x ≠ ⟨l, Sum.inl j'⟩),
    Sum.elim (fun j'' => (S2_r1.GA x.1 j'').bodyCarrier)
      (fun j'' => (S2_r1.GB x.1 j'').bodyCarrier) x.2
  let K_av : Set M := K_ext ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening ∪ K_other
  have finish : ∀ {bd : ℝ → BoundaryS1 → M} {r_sl : ℝ}, 0 < r_sl →
      (∀ r₀, 0 < r₀ → r₀ ≤ r_sl → ∃ H : C(unitInterval × BoundaryS1, M),
        (∀ z, H (0, z) = bd r₀ z) ∧
        (∀ z, H (1, z) = st.baseMap (euc2ProdToEuc4 ((1 - t_anc) • r2bNegOrthoS1.1, (1 + r₀) • z.1))) ∧
        Disjoint (Set.range H) (K_av ∪ st.toThickened.thickening) ∧ Set.range H ⊆ U_shell) →
      ∃ r_max > 0, ∀ r₀, 0 < r₀ → r₀ ≤ r_max → ∃ D : C(ClosedD2, M),
        (∀ z, D (boundaryS1ToD2 z) = bd r₀ z) ∧
        Disjoint (Set.range D) K_bad ∧ Set.range D ⊆ U_shell := by
    intro bd r_sl hrsl0 hSl
    refine ⟨min r_sl r_anc, lt_min hrsl0 hranc0, fun r₀ hr₀0 hr₀le => ?_⟩
    obtain ⟨H, hH0, hH1, hH_av, hH_sh⟩ := hSl r₀ hr₀0 (hr₀le.trans (min_le_left _ _))
    obtain ⟨D_a, hDa0, hDa_av, hDa_sh⟩ := hAnc r₀ hr₀0 (hr₀le.trans (min_le_right _ _))
    let D := bdyV2GlueHomotopyToDisk H D_a (fun z => (hH1 z).trans (hDa0 z).symm)
    obtain ⟨hD0, hD_sub⟩ := bdyV2GlueHomotopyToDisk_props H D_a (fun z => (hH1 z).trans (hDa0 z).symm)
    exact ⟨D, fun z => (hD0 z).trans (hH0 z),
      ((hH_av.mono_right hBad_sub).union_left hDa_av).mono_left hD_sub,
      hD_sub.trans (Set.union_subset hH_sh hDa_sh)⟩
  let u_anc := (1-t_anc) • r2bNegOrthoS1.1
  have hancOpen : u_anc ∈ cdxAstraV3BOpenBase st.toThickened.genus := ⟨hanc_lt,hanc_out⟩
  have hancClear : st.baseMap (euc2ProdToEuc4 (u_anc,0)) ∉ v6StepDKbB Qv := by
    apply F.hOuter_clear u_anc (⟨0,mem_closedBall_self zero_le_one⟩ : ClosedD2) _ hanc_lt
    dsimp only [u_anc]
    have ht := ht1.trans_le (min_le_right _ _)
    rw [norm_smul,Real.norm_of_nonneg (by linarith),norm_eq_one_of_boundaryS1,mul_one]
    linarith
  have hc := goodBase_open st (bdyV2_v6StepDKbB_isClosed Qv)
  refine ⟨fun u₀ hu h1 h2 => ?_, fun j₂ e_rad => ?_, fun j₂ θ₀ φ₀ hm => ?_⟩
  · obtain ⟨α, ha, hb, hα⟩ := F.path_to hancOpen hancClear ⟨h1,h2⟩ (in_goodBase st ⟨h1,h2⟩ hu)
    obtain ⟨r_sl, hrsl0, hSl⟩ := cdxAstraV3B_baseSlide_of_clearRims st α ha hb
      (fun t => (hα t).1) hKav_cl hU_open hSt_sh
      (fun t z => F.clear_at_base hOpen_av _ (hα t).1 (hα t).2 (boundaryS1ToD2 z))
    exact finish hrsl0 hSl
  · obtain ⟨r_sl, hrsl0, hSl⟩ := cdxAstraV3B_seamBaseSlide_of_clear_paths st j₂ e_rad
      hKav_cl hU_open hSt_sh hc (F.clear_at_base hOpen_av)
      (fun _ => F.path_to hancOpen hancClear) (F.goodBase_seam j₂ e_rad)
      (clear_at_seam j₂ (F.clear_at_torus hOpen_av j₂) e_rad)
    exact finish hrsl0 hSl
  · obtain ⟨r_sl, hrsl0, hSl⟩ := cdxAstraV3B_torusSlide_of_clear_paths st j₂ θ₀ φ₀ hm
      hKav_cl hU_open hSt_sh hc (F.clear_at_base hOpen_av)
      (fun _ => F.path_to hancOpen hancClear) (F.goodBase_seam j₂) (F.clear_at_torus hOpen_av j₂)
    exact finish hrsl0 hSl

private lemma cdxAstraV3B_GB_slide_obs
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2_r1)
    (hS2_lf : LocallyFinite fun m : Qv.Q.S.κ =>
      ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier)
    (l : Qv.Q.S.κ) (j' : Fin (S1.T l).stage.toThickened.genus)
    {K_ext : Set M} (hK_cl : IsClosed K_ext)
    (hGB_avoid : Disjoint (S2_r1.GB l j').bodyCarrier K_ext) :
    let K_other : Set M := ⋃ (x : Σ m : Qv.Q.S.κ,
        Fin (S1.T m).stage.toThickened.genus ⊕ Fin (S1.T m).stage.toThickened.genus)
      (_ : x ≠ ⟨l, Sum.inr j'⟩),
      Sum.elim (fun j'' => (S2_r1.GA x.1 j'').bodyCarrier)
        (fun j'' => (S2_r1.GB x.1 j'').bodyCarrier) x.2
    let K_av : Set M :=
      K_ext ∪ v6StepDKbB Qv ∪ v6StepDKMB Qv W.M_B ∪ (S1.T l).stage.toThickened.thickening ∪ K_other
    IsClosed K_av ∧
    (∀ x ∈ ((S2_r1.GB l j').stage.toThickened.thickening \
      Set.range ((S1.T l).stage.toThickened.basisB j').map), x ∉ v6StepDKbB Qv → x ∉ K_av) ∧
    (K_ext ∪ (S1.T l).stage.toThickened.thickening ∪
      ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier) ⊆
      K_av ∪ (S2_r1.GB l j').stage.toThickened.thickening ∧
    v6StepDKbB Qv ⊆ K_av ∪ (S2_r1.GB l j').stage.toThickened.thickening ∧
    v6StepDKMB Qv W.M_B ⊆ K_av ∪ (S2_r1.GB l j').stage.toThickened.thickening := by
  intro K_other K_av
  have hKother_cl := (bdyV2_s2_closed_of_lf Qv hLift S1 S2_r1 hS2_lf).2 ⟨l, Sum.inr j'⟩
  have hKMB_cl := bdyV2_v6StepDKMB_isClosed Qv W.M_B W.validMB.hSmall
  refine ⟨(((hK_cl.union (bdyV2_v6StepDKbB_isClosed Qv)).union hKMB_cl).union
    (bdyV2_surfaceStage_thickening_isCompact (S1.T l).stage).isClosed).union hKother_cl, ?_, ?_,
    fun y hy => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hy)))),
    fun y hy => Or.inl (Or.inl (Or.inl (Or.inr hy)))⟩
  · rw [← bdyV2_height1_bodyCarrier_eq (S2_r1.GB l j')]
    rintro y ⟨hyG, hynB⟩ hsafe hm
    rcases hm with (((hKe | hKb) | hKmb) | hS1) | hKo
    · exact Set.disjoint_left.mp hGB_avoid hyG hKe
    · exact hsafe hKb
    · rcases Set.mem_iUnion.mp hKmb with ⟨k, hk⟩
      exact Set.disjoint_left.mp (W.hS2Body_clear_exact k l j').2 hyG (Or.inr hk)
    · exact hynB (S2_r1.seamB l j' ▸ ⟨hyG, hS1⟩)
    · rcases Set.mem_iUnion.mp hKo with ⟨x, hx⟩; rcases Set.mem_iUnion.mp hx with ⟨hne, hyx⟩
      exact Set.disjoint_left.mp (S2_r1.branchBodiesDisjoint_global hne.symm) hyG hyx
  · rintro y ((hKe | hS1) | hKs2)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hKe))))
    · exact Or.inl (Or.inl (Or.inr hS1))
    · rcases Set.mem_iUnion.mp hKs2 with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
      rcases hj'' with hGA | hGB
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, Sum.inl j''⟩,
          Set.mem_iUnion.mpr ⟨(fun h => by cases h), hGA⟩⟩))
      · by_cases he : (⟨m, j''⟩ : Σ k, Fin (S1.T k).stage.toThickened.genus) = ⟨l, j'⟩
        · cases he; right; rwa [← bdyV2_height1_bodyCarrier_eq]
        · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, Sum.inr j''⟩,
            Set.mem_iUnion.mpr ⟨fun h => he (by cases h; rfl), hGB⟩⟩))

theorem cdxAstraV3B_GB_all_corridor_data_of_clear_paths
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2_r1)
    (hS2_lf : LocallyFinite fun m : Qv.Q.S.κ =>
      ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hTor_avoid : Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) K_ext)
    (hTor_shell : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ U_shell)
    (hGB_avoid : Disjoint (S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier K_ext)
    (hGB_shell : (S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier ⊆ U_shell)
    (F : CdxAstraV3BStagePaths (S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).stage (v6StepDKbB Qv))
    (hOrthoCap : ∃ ε_μ : ℝ, 0 < ε_μ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε_μ →
        ∃ D_tor : C(ClosedD2, M),
          (∀ w : BoundaryS1, D_tor (boundaryS1ToD2 w) =
            (S1.t l).torusMap j (torusThickMap torusBaseE0 s32cOrthoS1.1 ((1 + ε) • w.1))) ∧
          Disjoint (Set.range D_tor)
            ((K_ext ∪ ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
                (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier) ∪
              v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_tor ⊆ U_shell) :
    let j' : Fin (S1.T l).stage.toThickened.genus := j.cast (S1.stage1_basis_props l).1.symm
    let st := (S2_r1.GB l j').stage
    let K_bad : Set M := K_ext ∪ (S1.T l).stage.toThickened.thickening ∪
      ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier
    let HasCorData (bd : ℝ → BoundaryS1 → M) : Prop :=
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ₀ δ_arc : ℝ),
          0 < δ_arc ∧
          (∀ z : BoundaryS1, H_all (0, z) = bd r₀ z) ∧
          (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
          Disjoint (Set.range H_all ∪ Set.range D_outer) K_bad ∧
          Set.range H_all ∪ Set.range D_outer ⊆ U_shell ∧
          Disjoint (Set.range H_all) (v6StepDKMB Qv W.M_B) ∧
          Disjoint (Set.range D_outer) (v6StepDKbB Qv) ∧
          (∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval,
            H_all (s, r2bUnitCircle θ) ∉ v6StepDKbB Qv)
    (∀ u₀ : Euc 2, st.baseMap (euc2ProdToEuc4 (u₀,0)) ∉ v6StepDKbB Qv → ‖u₀‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus < ‖u₀ - punctureCenter st.toThickened.genus j₂‖) →
      HasCorData fun r₀ z => st.baseMap (euc2ProdToEuc4 (u₀, (1 + r₀) • z.1))) ∧
    (∀ (j₂ : Fin st.toThickened.genus) (e_rad : BoundaryS1),
      HasCorData fun r₀ z => st.baseMap (euc2ProdToEuc4
        (punctureCenter st.toThickened.genus j₂ + punctureRadius st.toThickened.genus • e_rad.1,
         (1 + r₀) • z.1))) ∧
    (∀ (j₂ : Fin st.toThickened.genus) (θ₀ φ₀ : BoundaryS1), (θ₀, φ₀) ∈ torusPunctured2D →
      HasCorData fun r₀ z => st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + r₀) • z.1))) := by
  intro j' st K_bad HasCorData
  have hCollar : ∀ (u : Euc 2) (v : ClosedD2), 1 - (1/4 : ℝ) ≤ ‖u‖ → ‖u‖ < 1 →
      st.baseMap (euc2ProdToEuc4 (u,v.1)) ∉ v6StepDKbB Qv :=
    fun u v h₁ h₂ => F.hOuter_clear u v (by linarith) h₂
  obtain ⟨t_anc, r_anc, ht0, ht1, hranc0, _, hAnc⟩ := cdxAstraV3B_GB_anchor_corridor_data_of_orthoCap
    Qv hLift hCorner_pw S1 hKind hExt S2_r1 W hS2_lf l j
    (by norm_num : (0:ℝ) < 1/4) hCollar hK_cl hU_open hTor_avoid hTor_shell hGB_avoid hGB_shell hOrthoCap
  obtain ⟨hKav_cl, hOpen_av, hBad_sub, hbB_sub, hMB_sub⟩ :=
    cdxAstraV3B_GB_slide_obs Qv hLift S1 S2_r1 W hS2_lf l j' hK_cl hGB_avoid
  have hSt_sh : st.toThickened.thickening ⊆ U_shell := by
    rwa [← bdyV2_height1_bodyCarrier_eq (S2_r1.GB l j')]
  obtain ⟨hanc_lt, hanc_out⟩ := bdyV2_anchor_open_in_disc st.genus_pos ht0 (ht1.trans_le (min_le_right _ _)) s32cOrthoS1
  let K_other : Set M := ⋃ (x : Σ m : Qv.Q.S.κ,
      Fin (S1.T m).stage.toThickened.genus ⊕ Fin (S1.T m).stage.toThickened.genus)
    (_ : x ≠ ⟨l, Sum.inr j'⟩),
    Sum.elim (fun j'' => (S2_r1.GA x.1 j'').bodyCarrier)
      (fun j'' => (S2_r1.GB x.1 j'').bodyCarrier) x.2
  let K_av : Set M :=
    K_ext ∪ v6StepDKbB Qv ∪ v6StepDKMB Qv W.M_B ∪ (S1.T l).stage.toThickened.thickening ∪ K_other
  have finish : ∀ {bd : ℝ → BoundaryS1 → M} {r_sl : ℝ}, 0 < r_sl →
      (∀ r₀, 0 < r₀ → r₀ ≤ r_sl → ∃ H : C(unitInterval × BoundaryS1, M),
        (∀ z, H (0, z) = bd r₀ z) ∧
        (∀ z, H (1, z) = st.baseMap (euc2ProdToEuc4 ((1 - t_anc) • s32cOrthoS1.1, (1 + r₀) • z.1))) ∧
        Disjoint (Set.range H) (K_av ∪ st.toThickened.thickening) ∧ Set.range H ⊆ U_shell) →
      HasCorData bd := by
    intro bd r_sl hrsl0 hSl
    refine ⟨min r_sl r_anc, lt_min hrsl0 hranc0, fun r₀ hr₀0 hr₀le => ?_⟩
    obtain ⟨H_sl, hS0, hS1, hS_av, hS_sh⟩ := hSl r₀ hr₀0 (hr₀le.trans (min_le_left _ _))
    obtain ⟨H_sr, D_out, θ₀, δ_arc, hδa0, hSR0, hSR1, hAD_av, hAD_sh, hSR_noMB, hD_nobB, hArc⟩ :=
      hAnc r₀ hr₀0 (hr₀le.trans (min_le_right _ _))
    let H_all := bdyV2ConcatHomotopy H_sl H_sr (fun z => (hS1 z).trans (hSR0 z).symm)
    obtain ⟨hA0, hA1, hA_m⟩ := bdyV2ConcatHomotopy_props H_sl H_sr (fun z => (hS1 z).trans (hSR0 z).symm)
    have hHall_sub : Set.range H_all ⊆ Set.range H_sl ∪ Set.range H_sr := by
      rintro _ ⟨⟨s, z⟩, rfl⟩
      rcases hA_m s z with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
      · dsimp only at hτ; exact Or.inl ⟨(τ, z), hτ⟩
      · dsimp only at hτ; exact Or.inr ⟨(τ, z), hτ⟩
    refine ⟨H_all, D_out, θ₀, δ_arc, hδa0,
      fun z => (hA0 z).trans (hS0 z),
      fun z => (hA1 z).trans (hSR1 z),
      ((hS_av.mono_right hBad_sub).union_left hAD_av).mono_left
        (Set.union_subset (hHall_sub.trans (Set.union_subset_union_right _ Set.subset_union_left))
          (Set.subset_union_right.trans Set.subset_union_right)),
      Set.union_subset (hHall_sub.trans (Set.union_subset hS_sh (Set.subset_union_left.trans hAD_sh)))
        (Set.subset_union_right.trans hAD_sh),
      ((hS_av.mono_right hMB_sub).union_left hSR_noMB).mono_left hHall_sub,
      hD_nobB, fun θ hθ s hb => ?_⟩
    rcases hA_m s (r2bUnitCircle θ) with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
    · dsimp only at hτ; rw [← hτ] at hb
      exact Set.disjoint_left.mp (hS_av.mono_right hbB_sub) ⟨(τ, r2bUnitCircle θ), rfl⟩ hb
    · dsimp only at hτ; rw [← hτ] at hb
      exact hArc θ hθ τ hb
  let u_anc := (1-t_anc) • s32cOrthoS1.1
  have hancOpen : u_anc ∈ cdxAstraV3BOpenBase st.toThickened.genus := ⟨hanc_lt,hanc_out⟩
  have hancClear : st.baseMap (euc2ProdToEuc4 (u_anc,0)) ∉ v6StepDKbB Qv := by
    apply F.hOuter_clear u_anc (⟨0,mem_closedBall_self zero_le_one⟩ : ClosedD2) _ hanc_lt
    dsimp only [u_anc]
    have ht := ht1.trans_le (min_le_right _ _)
    rw [norm_smul,Real.norm_of_nonneg (by linarith),norm_eq_one_of_boundaryS1,mul_one]
    linarith
  have hc := goodBase_open st (bdyV2_v6StepDKbB_isClosed Qv)
  refine ⟨fun u₀ hu h1 h2 => ?_, fun j₂ e_rad => ?_, fun j₂ θ₀ φ₀ hm => ?_⟩
  · obtain ⟨α, ha, hb, hα⟩ := F.path_to hancOpen hancClear ⟨h1,h2⟩ (in_goodBase st ⟨h1,h2⟩ hu)
    obtain ⟨r_sl, hrsl0, hSl⟩ := cdxAstraV3B_baseSlide_of_clearRims st α ha hb
      (fun t => (hα t).1) hKav_cl hU_open hSt_sh
      (fun t z => F.clear_at_base hOpen_av _ (hα t).1 (hα t).2 (boundaryS1ToD2 z))
    exact finish hrsl0 hSl
  · obtain ⟨r_sl, hrsl0, hSl⟩ := cdxAstraV3B_seamBaseSlide_of_clear_paths st j₂ e_rad
      hKav_cl hU_open hSt_sh hc (F.clear_at_base hOpen_av)
      (fun _ => F.path_to hancOpen hancClear) (F.goodBase_seam j₂ e_rad)
      (clear_at_seam j₂ (F.clear_at_torus hOpen_av j₂) e_rad)
    exact finish hrsl0 hSl
  · obtain ⟨r_sl, hrsl0, hSl⟩ := cdxAstraV3B_torusSlide_of_clear_paths st j₂ θ₀ φ₀ hm
      hKav_cl hU_open hSt_sh hc (F.clear_at_base hOpen_av)
      (fun _ => F.path_to hancOpen hancClear) (F.goodBase_seam j₂) (F.clear_at_torus hOpen_av j₂)
    exact finish hrsl0 hSl

#print axioms cdxAstraV3B_GA_all_caps_nobB_of_clear_paths
#print axioms cdxAstraV3B_GB_all_corridor_data_of_clear_paths

end Poincare4DModern.Core
