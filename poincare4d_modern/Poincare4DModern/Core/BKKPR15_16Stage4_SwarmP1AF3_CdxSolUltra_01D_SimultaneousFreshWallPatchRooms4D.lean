import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_01C_AssignedDonorFreshRealWallCenters4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFPatch_01A2_RealWallKobsClear4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwAlphaBody_04_PartnerCapGuidingArcAndAttachWall4D

/-!
An actual fresh wall center can be promoted to a regular target chart
with the entire normal disc in a prescribed neighborhood. Both assigned
banks have simultaneous mutually disjoint such rooms, clear of Stage 1,
the half-thinned donors and the Whitney obstacle and original generic cores. The tangential width
here can be small: the construction does not claim exterior flank access.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private swAlphaBody04_arcsin_bounds from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwAlphaBody_04_PartnerCapGuidingArcAndAttachWall4D

section SmallPatch

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  (hLift : SwarmCliffordModelLiftEq_v5 Qv)
  (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
    Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)

include hLift hCorner_pw in
/-- Shrink the angular normal scale to obtain an exact, regular,
full-normal-disc patch in an arbitrary open target room.
The small tangential interval may contain the central wall, but does
not necessarily extend to the exterior flanks. -/
theorem cdxSolUltra_realWall_fullNormal_smallPatch_in_room
    (l : Qv.Q.S.κ) {θ θ₀ : ℝ} (hθ : |θ| ≤ 3 / 4)
    (W : Set M) (hW : IsOpen W)
    (hm : swCaseAAltRealWallChart Qv l θ θ₀ (1 / 4)
      (WithLp.toLp 2 ![1,0,0,0]) ∈ W) :
    ∃ (δ e : ℝ), 0 < δ ∧ δ ≤ 1 / 4 ∧ 0 < e ∧ e ≤ 1 / 4 ∧
      (∀ r_u w : ℝ, |r_u - 1| ≤ δ → |w| ≤ δ → ∀ n : ClosedD2,
        swCaseAAltRealWallChart Qv l θ θ₀ e
          (WithLp.toLp 2 ![r_u,w,n.1 0,n.1 1]) ∈ W) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (swCaseAAltRealWallChart Qv l θ θ₀ e) sub24Seal06WallBox ∧
      (∀ z ∈ sub24Seal06WallBox, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (swCaseAAltRealWallChart Qv l θ θ₀ e z) ∘
          swCaseAAltRealWallChart Qv l θ θ₀ e) z)) ∧
      Set.InjOn (swCaseAAltRealWallChart Qv l θ θ₀ e) sub24Seal06WallBox ∧
      (∀ r_u w : ℝ, |r_u - 1| ≤ δ → |w| ≤ δ → ∀ n : ClosedD2,
        (swCaseAAltRealWallChart Qv l θ θ₀ e
          (WithLp.toLp 2 ![r_u,w,n.1 0,n.1 1]) ∈ v6StepDKbB Qv ↔
          r_u = 1 ∧ w ^ 2 + Real.sin θ ^ 2 ≤ 1)) := by
  let z₀ : Euc4 := WithLp.toLp 2 ![1,0,0,0]
  let F := swCaseAAltRealWallChart Qv l θ θ₀ (1 / 4)
  have hreg := sub24Seal06_realWallChart_regular_embedding Qv hLift hCorner_pw l
    (θ₀ := θ₀) hθ (by norm_num : (1 / 4 : ℝ) ≠ 0) (by norm_num)
  have hpre : IsOpen (sub24Seal06WallBox ∩ F ⁻¹' W) :=
    hreg.1.continuousOn.isOpen_inter_preimage sub24Seal06WallBox_isOpen hW
  have hz₀ : z₀ ∈ sub24Seal06WallBox ∩ F ⁻¹' W := by
    refine ⟨?_,hm⟩
    norm_num [sub24Seal06WallBox,z₀]
  obtain ⟨a,ha,hball⟩ := Metric.isOpen_iff.mp hpre z₀ hz₀
  let δ : ℝ := min (a/4) (1/4)
  let e : ℝ := (1/4) * δ
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδa : δ ≤ a/4 := min_le_left _ _
  have hδ14 : δ ≤ 1/4 := min_le_right _ _
  have he0 : 0 < e := mul_pos (by norm_num) hδ
  have he14 : e ≤ 1/4 := by dsimp [e]; linarith
  have hreg' := sub24Seal06_realWallChart_regular_embedding Qv hLift hCorner_pw l
    (θ₀ := θ₀) hθ he0.ne' (by rwa [abs_of_pos he0])
  refine ⟨δ,e,hδ,hδ14,he0,he14,?_,hreg'.1,hreg'.2.1,hreg'.2.2.1,?_⟩
  · intro r_u w hr hw n
    let z : Euc4 := WithLp.toLp 2 ![r_u,w,δ * n.1 0,δ * n.1 1]
    have hn (i : Fin 2) : |n.1 i| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le n.1 i).trans (mem_closedBall_zero_iff.mp n.2)
    have hd (i : Fin 4) : |(z-z₀) i| ≤ δ := by
      fin_cases i
      · simpa [z,z₀] using hr
      · simpa [z,z₀] using hw
      · change |δ * n.1 0 - 0| ≤ δ
        rw [sub_zero,abs_mul,abs_of_pos hδ]
        exact mul_le_of_le_one_right hδ.le (hn 0)
      · change |δ * n.1 1 - 0| ≤ δ
        rw [sub_zero,abs_mul,abs_of_pos hδ]
        exact mul_le_of_le_one_right hδ.le (hn 1)
    have hsq (i : Fin 4) : ((z-z₀) i)^2 ≤ δ^2 := by
      rw [← sq_abs]
      nlinarith [hd i, abs_nonneg ((z-z₀) i)]
    have hnormsq : ‖z-z₀‖^2 ≤ 4*δ^2 := by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_four]
      simp only [Real.norm_eq_abs,sq_abs]
      linarith [hsq 0,hsq 1,hsq 2,hsq 3]
    have hnorm : ‖z-z₀‖ ≤ 2*δ := by
      nlinarith [norm_nonneg (z-z₀)]
    have hz : z ∈ ball z₀ a := by
      rw [mem_ball,dist_eq_norm]
      linarith
    have hzW : F z ∈ W := (hball hz).2
    have heq := swFPatch_realWallChart_scale_e Qv l θ θ₀ (1/4) δ r_u w (n.1 0) (n.1 1)
    change F z = swCaseAAltRealWallChart Qv l θ θ₀ e
      (WithLp.toLp 2 ![r_u,w,n.1 0,n.1 1]) at heq
    rwa [← heq]
  · intro r_u w hr hw n
    exact hreg'.2.2.2.2 r_u w n
      (by linarith [(abs_le.mp hr).1]) (by linarith [(abs_le.mp hr).2])
      (hw.trans (hδ14.trans (by norm_num)))


end SmallPatch

section ActualTwoBank
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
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


/-- A fresh donor wall center is also outside the closed union of all
original generic cap cores. Open source points avoid the full wall and
boundary points lie on Stage 1, which avoids that donor center. Thus the
target neighborhood can be chosen before any moving-sheet surgery. -/
theorem cdxSolUltra_fresh_wallCenter_avoids_original_cores
    (D : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel) (θ₀ e : ℝ) :
    let m := swCaseAAltRealWallChart Qv (cdxAstra25_partnerBase Sel p)
      (Real.arcsin (-(8 * D.num.offset p))) θ₀ e (WithLp.toLp 2 ![1,0,0,0])
    IsClosed (⋃ x, Set.range (G.C x).disc.core) ∧
      m ∉ (⋃ x, Set.range (G.C x).disc.core) := by
  intro m
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc2) 1)
  have hCoreLF : LocallyFinite (fun x => Set.range (G.C x).disc.core) :=
    G.lf.subset fun x => (G.C x).disc.range_core_subset
  refine ⟨hCoreLF.isClosed_iUnion fun x => (isCompact_range (G.C x).disc.core.continuous).isClosed,?_⟩
  intro hm
  obtain ⟨x,u,hu⟩ := Set.mem_iUnion.mp hm
  have hmWall := (cdxSolUltra_assignedDonor_realWallCenter_clear hLift D p θ₀ e).1
  by_cases hu1 : ‖u.1‖ < 1
  · exact cdxSolUltra_actual_generic_openCore_clear_fullB (G := G) x u hu1 (hu.symm ▸ hmWall)
  · have hun : ‖u.1‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp u.2) (le_of_not_gt hu1)
    let q : attachingRegion := ⟨(u,⟨0,mem_closedBall_self zero_le_one⟩),
      mem_sphere_zero_iff_norm.mpr hun⟩
    have he : (G.C x).disc.core u = (s2bParBdry x).map q :=
      (G.C x).disc.agrees_boundary q
    have hsub : Set.range (s2bParBdry x).map ⊆ (S1.T x.1).stage.toThickened.thickening := by
      rcases x with ⟨k,⟨j | j,h⟩⟩
      · exact (S1.T k).stage.toThickened.basisA_subset j
      · exact (S1.T k).stage.toThickened.basisB_subset j
    exact (cdxSolUltra_assignedDonor_realWallCenter_clear hLift D p θ₀ e).2.2.1 x.1
      (hsub ⟨q,he.symm.trans hu⟩)

/-- Both assigned donor banks have simultaneous pairwise-disjoint static
rooms around their actual fresh wall centers. The exact charts can use
every normal parameter in the original closed unit disc, with a positive
angular scale. The entire chart patch belongs to the chosen clear room. -/
theorem cdxSolUltra_twoBank_fresh_realWall_patch_rooms
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (D E : CdxAstraV3BDonorFamily Sel)
    (hDE : ∀ p q, Disjoint ((D.torus p).torusMap '' swarmFullThickTorus4D)
      ((E.torus q).torusMap '' swarmFullThickTorus4D))
    (θ₀ : Bool × S2BPuncIdx Sel → ℝ) :
    let J := Bool × S2BPuncIdx Sel
    let R : Bool → CdxAstraV3BDonorFamily Sel := fun b => if b then E else D
    let l : J → Qv.Q.S.κ := fun i => cdxAstra25_partnerBase Sel i.2
    let θ : J → ℝ := fun i => Real.arcsin (-(8 * (R i.1).num.offset i.2))
    let m : J → M := fun i => swCaseAAltRealWallChart Qv (l i) (θ i) (θ₀ i) (1/4)
      (WithLp.toLp 2 ![1,0,0,0])
    let Z := ((⋃ k, (S1.T k).stage.toThickened.thickening) ∪
      (⋃ q, ((D.torus q).torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D) ∪
      (⋃ q, ((E.torus q).torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D)) ∪
      stage3WhitneyObstacle P Qv.Q.S.F'
    let Ccore := ⋃ x, Set.range (G.C x).disc.core
    ∃ (U : J → Set M) (δ e : J → ℝ),
      Pairwise (Disjoint on U) ∧ (∀ i, IsOpen (U i)) ∧
      (∀ i, m i ∈ U i ∧ Disjoint (U i) (Z ∪ Ccore)) ∧
      ∀ i, 0 < δ i ∧ δ i ≤ 1/4 ∧ 0 < e i ∧ e i ≤ 1/4 ∧
        (∀ r_u w : ℝ, |r_u - 1| ≤ δ i → |w| ≤ δ i → ∀ n : ClosedD2,
          swCaseAAltRealWallChart Qv (l i) (θ i) (θ₀ i) (e i)
            (WithLp.toLp 2 ![r_u,w,n.1 0,n.1 1]) ∈ U i) ∧
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (swCaseAAltRealWallChart Qv (l i) (θ i) (θ₀ i) (e i)) sub24Seal06WallBox ∧
        (∀ z ∈ sub24Seal06WallBox, Function.Bijective
          (fderiv ℝ (chartAt Euc4 (swCaseAAltRealWallChart Qv (l i) (θ i) (θ₀ i) (e i) z) ∘
            swCaseAAltRealWallChart Qv (l i) (θ i) (θ₀ i) (e i)) z)) ∧
        Set.InjOn (swCaseAAltRealWallChart Qv (l i) (θ i) (θ₀ i) (e i)) sub24Seal06WallBox ∧
        (∀ r_u w : ℝ, |r_u - 1| ≤ δ i → |w| ≤ δ i → ∀ n : ClosedD2,
          (swCaseAAltRealWallChart Qv (l i) (θ i) (θ₀ i) (e i)
            (WithLp.toLp 2 ![r_u,w,n.1 0,n.1 1]) ∈ v6StepDKbB Qv ↔
            r_u = 1 ∧ w ^ 2 + Real.sin (θ i) ^ 2 ≤ 1)) := by
  classical
  intro J R l θ m Z Ccore
  have hθ (i : J) : |θ i| ≤ 3/4 :=
    (swAlphaBody04_arcsin_bounds ((R i.1).num.offset_bd i.2)).1
  let B (i : J) := ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D
  have hm (i : J) : m i ∈ B i :=
    image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D
      (cdxSolUltra_assignedDonor_realWallCenter_clear hLift (R i.1) i.2 (θ₀ i) (1/4)).2.1
  have hPw : Pairwise (Disjoint on B) := by
    rintro ⟨b,p⟩ ⟨c,q⟩ hne
    cases b <;> cases c
    · exact D.properties.1 (fun he => hne (congrArg (Prod.mk false) he))
    · exact hDE p q
    · exact (hDE q p).symm
    · exact E.properties.1 (fun he => hne (congrArg (Prod.mk true) he))
  have hLF : LocallyFinite B := by
    intro x
    obtain ⟨U,hU,hF⟩ := D.properties.2.1 x
    obtain ⟨V,hV,hFV⟩ := E.properties.2.1 x
    refine ⟨U ∩ V, Filter.inter_mem hU hV,
      ((hF.image (Prod.mk false)).union (hFV.image (Prod.mk true))).subset ?_⟩
    rintro ⟨b,p⟩ ⟨y,hy,hyU,hyV⟩
    cases b
    · exact Or.inl ⟨p,⟨y,hy,hyU⟩,rfl⟩
    · exact Or.inr ⟨p,⟨y,hy,hyV⟩,rfl⟩
  let M₀ (i : J) : Set M := {m i}
  have hMsub (i : J) : M₀ i ⊆ B i := singleton_subset_iff.mpr (hm i)
  obtain ⟨V,hV,hVm,hVp⟩ := r2b_voronoi_open_sep M₀
    (fun _ => isCompact_singleton) (fun _ => singleton_nonempty _)
    (fun i j hne => (hPw hne).mono (hMsub i) (hMsub j)) (hLF.subset hMsub)
  have hex (i : J) : ∃ d : ℝ, 0 < d ∧ Disjoint (closedBall (m i) d) Z := by
    rcases i with ⟨b,p⟩
    cases b
    · exact cdxSolUltra_assignedDonor_realWallCenter_clearRoom hLift D E p (θ₀ (false,p)) (1/4)
    · obtain ⟨d,hd,hdis⟩ :=
        cdxSolUltra_assignedDonor_realWallCenter_clearRoom hLift E D p (θ₀ (true,p)) (1/4)
      refine ⟨d,hd,hdis.mono_right ?_⟩
      intro y hy
      rcases hy with (((hs|hD)|hE)|hK)
      · exact Or.inl (Or.inl (Or.inl hs))
      · exact Or.inl (Or.inr hD)
      · exact Or.inl (Or.inl (Or.inr hE))
      · exact Or.inr hK
  choose d hd hDZ using hex
  have hCcore (i : J) : IsClosed Ccore ∧ m i ∉ Ccore :=
    cdxSolUltra_fresh_wallCenter_avoids_original_cores (R i.1) i.2 (θ₀ i) (1/4)
  let U (i : J) := (V i ∩ ball (m i) (d i)) ∩ Ccoreᶜ
  have hU (i : J) : IsOpen (U i) := ((hV i).inter isOpen_ball).inter (hCcore i).1.isOpen_compl
  have hUm (i : J) : m i ∈ U i :=
    ⟨⟨hVm i (by simp [M₀]),mem_ball_self (hd i)⟩,(hCcore i).2⟩
  have hUZ (i : J) : Disjoint (U i) (Z ∪ Ccore) :=
    ((hDZ i).mono_left (inter_subset_left.trans (inter_subset_right.trans ball_subset_closedBall))).union_right
      (disjoint_left.mpr fun _ hu => hu.2)
  have hUp : Pairwise (Disjoint on U) := fun i j hij =>
    (hVp hij).mono (inter_subset_left.trans inter_subset_left) (inter_subset_left.trans inter_subset_left)
  choose δ e hδ0 hδle he0 hele hpatch hcd hbij hinj hiff using
    fun i => cdxSolUltra_realWall_fullNormal_smallPatch_in_room hLift hCorner_pw (l i)
      (θ₀ := θ₀ i) (hθ i) (U i) (hU i) (hUm i)
  exact ⟨U,δ,e,hUp,hU,fun i => ⟨hUm i,hUZ i⟩,
    fun i => ⟨hδ0 i,hδle i,he0 i,hele i,hpatch i,hcd i,hbij i,hinj i,hiff i⟩⟩

end ActualTwoBank

#print axioms cdxSolUltra_realWall_fullNormal_smallPatch_in_room
#print axioms cdxSolUltra_fresh_wallCenter_avoids_original_cores
#print axioms cdxSolUltra_twoBank_fresh_realWall_patch_rooms
end Poincare4DModern.Core
