import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02T6_StretchOnFramedCap4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02Z2_ActualWallAndDonorFramedDisks4D

/-! Actual selected branches with a fully framed wall segment and clear patch collar. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private donorFamily_below from Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02_TwoHitFingerPushAndExteriorDonor_4D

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

/-- Each puncture independently admits a relative change of its actual branch
cap with a complete signed wall segment. The two donor charts on this branch
are transported by the same ambient diffeomorphism. -/
theorem cdxAstraV3B_actual_selected_wall_stretch
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Qv) S1)
    (hExtra : SwM1DonorSepExtra sep)
    (hCorner : Pairwise fun i j : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart i).chart.imgBall (Qv.Q.cornerChart j).chart.imgBall)
    {E : Set M} (hEcl : IsClosed E)
    (hE : Disjoint E (v6StepDKbB Qv \ swCaseAAlt08Stage1AndLocalFillObs S1))
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (θ₀ limit : S2BPuncIdx Sel → ℝ) (hlim : ∀ p, 0 < limit p) :
    let Zfix := swCaseAAlt06P1WallObstacles sep ∪ (swCaseAAlt08Stage1AndLocalFillObs S1 ∪ E)
    ∃ (D : CdxAstraV3BDonorFamily Sel) (L : Qv.Q.S.κ → ℝ)
      (B : ∀ x, SmoothCap4D (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x))
      (s : S2BPuncIdx Sel → ℝ) (w : S2BPuncIdx Sel → Option Bool → ClosedD2)
      (σ : S2BPuncIdx Sel → Option Bool → Bool) (d k : S2BPuncIdx Sel → Option Bool → ℝ),
      (∀ l, 1 < L l ∧ L l < 2) ∧ (∀ p, 0 < s p ∧ s p < limit p) ∧
      (∀ p, w p none = p.2.1 ∧
        (w p (some true)).1 = p.2.1.1 + s p • (WithLp.toLp 2 ![0,1] : Euc2) ∧
        (w p (some false)).1 = p.2.1.1 - s p • (WithLp.toLp 2 ![0,1] : Euc2)) ∧
      (∀ p t, 0 < d p t ∧ d p t ≤ s p/8 ∧ 0 < k p t ∧ k p t ≤ 1) ∧
      (∀ x (q : StandardHandle), G.r_col x ≤ ‖q.1.1‖ →
        (B x).disc.framing q = (G.C x).disc.framing q) ∧
      (∀ x, HasControlDiameter r (extra05E_r1BodyRadius η_fill) (range (B x).disc.framing)) ∧
      LocallyFinite (fun x => range (B x).disc.framing) ∧
      ∀ p : S2BPuncIdx Sel,
        let l := cdxAstra25_partnerBase Sel p
        let θ := Real.arcsin (-(8*D.num.offset p))
        ∃ (C' : SmoothCap4D (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) p.1))
          (η f : ℝ) (Φ : SmoothDiffeo4D M) (U : Set M),
          0 < η ∧ η ≤ d p none ∧ 0 < f ∧ f ≤ k p none/8 ∧
          Disjoint U Zfix ∧ (∀ y ∉ U, Φ y = y) ∧ MapsTo Φ U U ∧
          range C'.disc.framing ⊆ range (B p.1).disc.framing ∪ U ∧
          (∀ (u v : Euc2), 6*η ≤ ‖u - p.2.1.1‖ →
            C'.disc.extMap (euc2ProdToEuc4 (u,v)) = Φ ((B p.1).disc.extMap (euc2ProdToEuc4 (u,v)))) ∧
          (∀ (b : Bool) (u : Euc2) (v : ClosedD2), ‖u‖ ≤ d p (some b) →
            C'.disc.extMap (euc2ProdToEuc4 ((w p (some b)).1 + u,v.1)) =
              Φ (((R b).torus p).torusMap (torusChordMap (cdxAstraV3B_coordinateFlip 0
                (σ p (some b)) (euc2ProdToEuc4 (u,k p (some b) • v.1)))))) ∧
          ∀ (u : Euc2) (v : ClosedD2), ‖u‖ ≤ 1 →
            let pt := C'.disc.extMap (euc2ProdToEuc4 (p.2.1.1+η • u,v.1))
            pt = swCaseAAltRealWallChart Qv l θ (θ₀ p) f
              (WithLp.toLp 2 ![1+η*(if σ p none then -(u 0) else u 0), L l*u 1,v.1 0,v.1 1]) ∧
            (pt ∈ v6StepDKbB Qv ↔ u 0 = 0 ∧ (L l*u 1)^2+Real.sin θ^2 ≤ 1) ∧
            (1 < L l*‖u‖ → pt ∉ v6StepDKbB Qv) := by
  classical
  intro Zfix
  have hRet (m : Qv.Q.S.κ) : Disjoint (S1.B.swarmRetainedBase S1.ρ m) (v0AllCapBdy Qv) := by
    apply disjoint_left.mpr
    intro y hy h
    obtain ⟨l, ⟨v,hv⟩ | ⟨v,hv⟩⟩ := mem_iUnion.mp h
    · exact disjoint_left.mp (hClear.1.1.2.2.2.2.2 m l (extra05_capAIdx Qv l)) hy
        ⟨v.1,((Qv.capSmooth l (extra05_capAIdx Qv l)).disc.agrees_boundary v).trans hv⟩
    · exact disjoint_left.mp (hClear.1.1.2.2.2.2.2 m l (extra05_capBIdx Qv l)) hy
        ⟨v.1,((Qv.capSmooth l (extra05_capBIdx Qv l)).disc.agrees_boundary v).trans hv⟩
  choose cut ec L L' hcut hec hL hLL hL' hStretch using fun l =>
    cdxAstraV3B_obstacle_clear_wall_stretch hFull hExtra hRet hCorner l hEcl hE
  obtain ⟨D,hD⟩ := donorFamily_below Sel hFull hClear cut hcut
  obtain ⟨B,s,w,σ,d,k,hs,hw,hd,_,_,hCollar,hControl,hLF,hWall,hFlank⟩ :=
    cdxAstraV3B_actual_wall_and_donor_framed_disks hCorner D R θ₀ limit hlim
  refine ⟨D,L,B,s,w,σ,d,k,fun l => ⟨hL l,(hLL l).trans (hL' l)⟩,hs,hw,hd,hCollar,hControl,hLF,?_⟩
  intro p l θ
  let e := min (4*D.num.offset p) (ec l) / 2
  have he : 0 < e := half_pos (lt_min (mul_pos (by norm_num) (D.num.offset_pos _)) (hec _))
  have hebd : |e| ≤ min (4*D.num.offset p) (ec l) := by rw [abs_of_pos he]; dsimp only [e] at *; linarith
  obtain ⟨η₀,hη₀,hMake⟩ := hStretch l (θ₀ := θ₀ p) (D.num.offset_pos p) (hD p) he.ne' hebd
  have hK : stage3WhitneyObstacle P Qv.Q.S.F' ⊆ Zfix :=
    fun _ hy => Or.inl (Or.inl (Or.inl (Or.inl hy)))
  have hb : range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) p.1).map ⊆ Zfix := by
    intro y hy
    apply Or.inr
    apply Or.inl
    apply Or.inl
    apply mem_iUnion.mpr
    refine ⟨p.1.1,?_⟩
    rcases p with ⟨⟨m,⟨j|j,hj⟩⟩,q⟩
    · exact (S1.T m).stage.toThickened.basisA_subset j hy
    · exact (S1.T m).stage.toThickened.basisB_subset j hy
  obtain ⟨C',η,f,Φ,U,hη,hηd,hf,hfk,hDis,hFix,hMap,hRange,hOut,hPatch⟩ :=
    cdxAstraV3B_stretch_on_framed_cap Qv l (B p.1) p.2.1.1
      ((Sel.P_lt_rcol p.1 _ p.2.2).trans (G.hr_col _).2) (hd p none).1
      (div_pos (hd p none).2.2.1 (by norm_num)) he hη₀ (σ p none) Zfix hK hb (hWall p) hMake
  refine ⟨C',η,f,Φ,U,hη,hηd,hf,hfk,hDis,hFix,hMap,hRange,hOut,?_,hPatch⟩
  intro b u v hu
  rw [hOut, hFlank p b u v hu]
  let yAxis : Euc2 := WithLp.toLp 2 ![0,1]
  have hyn : ‖yAxis‖ = 1 := by
    have hsq : ‖yAxis‖^2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [yAxis]
    nlinarith [norm_nonneg yAxis]
  have hwlen : ‖(w p (some b)).1 - p.2.1.1‖ = s p := by
    cases b
    · rw [(hw p).2.2]
      change ‖p.2.1.1 - s p • yAxis - p.2.1.1‖ = _
      rw [show p.2.1.1 - s p • yAxis - p.2.1.1 = -(s p • yAxis) by abel,
        norm_neg,norm_smul,Real.norm_of_nonneg (hs _).1.le,hyn,mul_one]
    · rw [(hw p).2.1,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (hs _).1.le,hyn,mul_one]
  have hbnd := norm_sub_le ((w p (some b)).1 + u - p.2.1.1) u
  rw [show (w p (some b)).1 + u - p.2.1.1 - u = (w p (some b)).1 - p.2.1.1 by abel,hwlen] at hbnd
  linarith [(hd p none).2.1,(hd p (some b)).2.1]
#print axioms cdxAstraV3B_actual_selected_wall_stretch
end Poincare4DModern.Core
