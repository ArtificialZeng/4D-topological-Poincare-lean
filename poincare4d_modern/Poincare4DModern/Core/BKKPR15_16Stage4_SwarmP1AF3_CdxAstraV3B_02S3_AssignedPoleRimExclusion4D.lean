import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02Z2_ActualWallAndDonorFramedDisks4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_TransferReceivingPole4D

/-! A source disk matched to the center of an assigned donor lies in Stage 1
near its center. Even a joining annulus with both rims removed has an interior
point in Stage 1 if its inner rim agrees with a sufficiently small such circle. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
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

private theorem product_at_zero : euc2ProdToEuc4 ((0 : Euc2),0) = 0 := by
  ext i
  fin_cases i <;> rfl

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M] in
private theorem source_box_of_continuity {F : Euc4 → M} (hc : ContinuousAt F 0)
    {Z : Set M} (hZ : F 0 ∈ interior Z) :
    ∃ a : ℝ, 0 < a ∧ ∀ u v : Euc2, ‖u‖ ≤ a → ‖v‖ ≤ a →
      F (euc2ProdToEuc4 (u,v)) ∈ interior Z := by
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp (hc (isOpen_interior.mem_nhds hZ))
  refine ⟨d/3,by positivity,fun u v hu hv => h (mem_ball_zero_iff.mpr ?_)⟩
  have hnorm := norm_euc2ProdToEuc4_sub_le u v 0 0
  rw [product_at_zero,sub_zero,sub_zero,sub_zero] at hnorm
  linarith

private abbrev strictAnnulus : Set Euc4 := {z |
  1 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 3/2 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1}

omit [SecondCountableTopology M] in
/-- At an inner meridian strictly inside an obstacle, points of the open
annulus also enter the obstacle, regardless of any normal reparameterization. -/
private theorem enter_from_rim (A : Cdx25B2RegularAnnulus M) {Z : Set M}
    (hRim : A.F (euc2ProdToEuc4 (torusBaseE0,0)) ∈ interior Z) :
    ¬ Disjoint (A.F '' strictAnnulus) Z := by
  let path (t : ℝ) := euc2ProdToEuc4 ((1+t) • torusBaseE0,0)
  have hp : Continuous path := contDiff_euc2ProdToEuc4.continuous.comp
    (((continuous_const.add continuous_id).smul continuous_const).prodMk continuous_const)
  have hp0 : path 0 = euc2ProdToEuc4 (torusBaseE0,0) := by simp [path]
  have hz : path 0 ∈ A.U := A.hSub (by
    rw [hp0]
    change 1 ≤ ‖(euc4ToEuc2Prod _).1‖ ∧ ‖(euc4ToEuc2Prod _).1‖ ≤ 3/2 ∧ ‖(euc4ToEuc2Prod _).2‖ ≤ 1
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,norm_torusBaseE0,norm_zero]
    norm_num)
  have hc : ContinuousAt (A.F ∘ path) 0 :=
    (A.hcd.continuousOn.continuousAt (A.hU.mem_nhds hz)).comp hp.continuousAt
  have h0 : (A.F ∘ path) 0 ∈ interior Z := by simpa only [comp_apply,hp0] using hRim
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp (hc (isOpen_interior.mem_nhds h0))
  let t := min d (1/2)/2
  have ht : 0 < t := half_pos (lt_min hd (by norm_num))
  have htd : t < d := (half_lt_self (lt_min hd (by norm_num))).trans_le (min_le_left _ _)
  have ht1 : t < 1/2 := (half_lt_self (lt_min hd (by norm_num))).trans_le (min_le_right _ _)
  have hh := h (show t ∈ ball (0:ℝ) d by rwa [mem_ball_zero_iff,Real.norm_of_nonneg ht.le])
  have hn : ‖(1+t) • torusBaseE0‖ = 1+t := by
    rw [norm_smul,norm_torusBaseE0,mul_one,Real.norm_of_nonneg (by linarith)]
  have hpar : path t ∈ strictAnnulus := by
    change 1 < ‖(euc4ToEuc2Prod (path t)).1‖ ∧ ‖(euc4ToEuc2Prod (path t)).1‖ < 3/2 ∧
      ‖(euc4ToEuc2Prod (path t)).2‖ < 1
    simp only [path,euc4ToEuc2Prod_euc2ProdToEuc4,hn,norm_zero]
    exact ⟨by linarith,by linarith,zero_lt_one⟩
  exact fun hD => disjoint_left.mp hD ⟨_,hpar,rfl⟩ (interior_subset hh)

/-- Every source chart through an assigned pole has a positive Stage-1
box. At all smaller radii even its normal-zero meridian rules out an annulus
with Stage-1-clear strict interior. The argument applies to either bank. -/
theorem cdxAstraV3B_assigned_pole_source_rim_exclusion
    (D : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel)
    (F : Euc4 → M) (hF : ContinuousAt F 0)
    (h0 : F 0 = (D.torus p).torusMap (torusChordMap 0)) :
    let Z := (S1.T (cdxAstra25_partnerBase Sel p)).stage.toThickened.thickening
    ∃ a : ℝ, 0 < a ∧
      (∀ u v : Euc2, ‖u‖ ≤ a → ‖v‖ ≤ a → F (euc2ProdToEuc4 (u,v)) ∈ interior Z) ∧
      ∀ t : ℝ, 0 < t → t ≤ a → ∀ A : Cdx25B2RegularAnnulus M,
        (∀ θ : BoundaryS1, A.F (euc2ProdToEuc4 (θ.1,0)) =
          F (euc2ProdToEuc4 (t • θ.1,0))) →
        ¬ Disjoint (A.F '' {z : Euc4 | 1 < ‖(euc4ToEuc2Prod z).1‖ ∧
          ‖(euc4ToEuc2Prod z).1‖ < 3/2 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1}) Z := by
  intro Z
  obtain ⟨z,hBand,hHit,hStrict,_,_⟩ := D.properties.2.2.2.2.2 p
  have hz := hBand.trans ((Qv.Q.bandStart_lt_half _).trans (by norm_num : (1/2:ℝ)<1))
  obtain ⟨e,he,_,_,_,hRoom,_,_⟩ := cdxUltra25_transfer_receiving_pole_forbidden_neighborhood
    (S1 := S1) (D.torus p) z hz hStrict hHit
  have hsub : S1.B.swarmRetainedBase S1.ρ (cdxAstra25_partnerBase Sel p) ⊆ Z := by
    dsimp only [Z]
    rw [S1.stage1_thickening_eq]
    exact subset_union_left
  obtain ⟨a,ha,hbox⟩ := source_box_of_continuity hF (h0 ▸
    interior_mono hsub (hRoom (mem_ball_self he)))
  refine ⟨a,ha,hbox,?_⟩
  intro t ht hta A hA
  let θ : BoundaryS1 := ⟨torusBaseE0,mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩
  apply enter_from_rim A
  rw [show torusBaseE0 = θ.1 from rfl,hA θ]
  exact hbox _ _ (by rw [norm_smul,Real.norm_of_nonneg ht.le,mem_sphere_zero_iff_norm.mp θ.2,mul_one]; exact hta)
    (by simpa using ha.le)

#print axioms cdxAstraV3B_assigned_pole_source_rim_exclusion

/-- For the very same positive disks realizing the literal central wall patch
and both donor charts, each flank has a smaller positive radius with trapped
normal-zero rim at every scale below it. -/
theorem cdxAstraV3B_actual_framed_flanks_small_rims_in_stage1
    (hCorner : Pairwise fun k l : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k).chart.imgBall (Qv.Q.cornerChart l).chart.imgBall)
    (D : CdxAstraV3BDonorFamily Sel) (R : Bool → CdxAstraV3BDonorFamily Sel)
    (θ₀ limit : S2BPuncIdx Sel → ℝ) (hlim : ∀ p, 0 < limit p) :
    ∃ (B : ∀ x, SmoothCap4D (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x))
      (w : S2BPuncIdx Sel → Bool → ClosedD2)
      (σ : S2BPuncIdx Sel → Bool → Bool) (a k : S2BPuncIdx Sel → Bool → ℝ),
      (∀ p b, 0 < a p b ∧ 0 < k p b ∧ k p b ≤ 1) ∧
      (∀ (p : S2BPuncIdx Sel), ∃ (r ε : ℝ) (flip : Bool), 0 < r ∧ 0 < ε ∧
        ∀ u : Euc2, ‖u‖ ≤ r → ∀ v : ClosedD2,
        (B p.1).disc.extMap (euc2ProdToEuc4 (p.2.1.1+u,v.1)) =
          swCaseAAltRealWallChart Qv (cdxAstra25_partnerBase Sel p)
            (Real.arcsin (-(8*D.num.offset p))) (θ₀ p) ε
            (WithLp.toLp 2 ![1 + (if flip then -(u 0) else u 0),u 1,v.1 0,v.1 1])) ∧
      (∀ (p : S2BPuncIdx Sel) b u (v : ClosedD2), ‖u‖ ≤ a p b →
        (B p.1).disc.extMap (euc2ProdToEuc4 ((w p b).1+u,v.1)) =
        ((R b).torus p).torusMap (torusChordMap (cdxAstraV3B_coordinateFlip 0 (σ p b)
          (euc2ProdToEuc4 (u,k p b • v.1))))) ∧
      ∀ (p : S2BPuncIdx Sel) b,
        let F (u v : Euc2) := (B p.1).disc.extMap (euc2ProdToEuc4 ((w p b).1+u,v))
        let Z := (S1.T (cdxAstra25_partnerBase Sel p)).stage.toThickened.thickening
        (∀ u v : Euc2, ‖u‖ ≤ a p b → ‖v‖ ≤ a p b → F u v ∈ interior Z) ∧
        ∀ t : ℝ, 0 < t → t ≤ a p b → ∀ A : Cdx25B2RegularAnnulus M,
          (∀ θ : BoundaryS1, A.F (euc2ProdToEuc4 (θ.1,0)) = F (t • θ.1) 0) →
          ¬ Disjoint (A.F '' {z : Euc4 | 1 < ‖(euc4ToEuc2Prod z).1‖ ∧
            ‖(euc4ToEuc2Prod z).1‖ < 3/2 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1}) Z := by
  classical
  obtain ⟨B,_,w,σ,d,k,_,_,hd,_,_,_,_,_,hWall,hDon⟩ :=
    cdxAstraV3B_actual_wall_and_donor_framed_disks hCorner D R θ₀ limit hlim
  let F (p : S2BPuncIdx Sel) (b : Bool) := (B p.1).disc.extMap ∘ affDisc4D (w p (some b)).1 1
  have eval (p b) (u v : Euc2) :
      F p b (euc2ProdToEuc4 (u,v)) = (B p.1).disc.extMap (euc2ProdToEuc4 ((w p (some b)).1+u,v)) := by
    simp [F,affDisc4D,euc4ToEuc2Prod_euc2ProdToEuc4]
  have hCenter (p b) : F p b 0 = ((R b).torus p).torusMap (torusChordMap 0) := by
    apply (congrArg (F p b) product_at_zero.symm).trans
    apply (eval p b 0 0).trans
    let zeroD : ClosedD2 := ⟨0,mem_closedBall_self zero_le_one⟩
    have he := hDon p b 0 zeroD (by simpa using (hd p (some b)).1.le)
    simpa only [zeroD,smul_zero,product_at_zero,map_zero] using he
  choose a ha hBox hNo using fun p b => cdxAstraV3B_assigned_pole_source_rim_exclusion
    (R b) p (F p b) (((B p.1).disc.contMDiff_extMap.continuous.comp
      (contDiff_affDisc4D (w p (some b)).1 1).continuous).continuousAt) (hCenter p b)
  refine ⟨B,(fun p b => w p (some b)),(fun p b => σ p (some b)),
    fun p b => min (d p (some b)) (a p b),fun p b => k p (some b),
    fun p b => ⟨lt_min (hd p (some b)).1 (ha p b),(hd p (some b)).2.2⟩,?_,?_,?_⟩
  · intro p
    exact ⟨d p none,k p none / 8,σ p none,(hd p none).1,div_pos (hd p none).2.2.1 (by norm_num),
      fun u hu v => hWall p u v hu⟩
  · exact fun p b u v hu => hDon p b u v (hu.trans (min_le_left _ _))
  · intro p b
    constructor
    · intro u v hu hv
      have h := hBox p b u v (hu.trans (min_le_right _ _)) (hv.trans (min_le_right _ _))
      rw [eval] at h
      exact h
    · intro t ht ht' A he
      apply hNo p b t ht (ht'.trans (min_le_right _ _)) A
      intro θ
      rw [eval]
      exact he θ

#print axioms cdxAstraV3B_actual_framed_flanks_small_rims_in_stage1
end Poincare4DModern.Core
