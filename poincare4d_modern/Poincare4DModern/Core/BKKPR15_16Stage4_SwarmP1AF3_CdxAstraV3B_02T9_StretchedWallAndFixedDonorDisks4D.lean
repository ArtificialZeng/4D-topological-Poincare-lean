import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02T8_ProtectedDonorTubesAndCores4D

/-! A fully framed stretched wall segment with two fixed signed donor disks. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private thin_at from Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02T6_StretchOnFramedCap4D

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



private theorem flip_norm (σ : Bool) (z : Euc4) : ‖cdxAstraV3B_coordinateFlip 0 σ z‖ = ‖z‖ := by
  have hsq : ‖cdxAstraV3B_coordinateFlip 0 σ z‖^2 = ‖z‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
    cases σ
    · rfl
    · change ‖-(z 0)‖^2 + ‖z 1‖^2 + ‖z 2‖^2 + ‖z 3‖^2 = _
      rw [norm_neg]
  nlinarith [norm_nonneg (cdxAstraV3B_coordinateFlip 0 σ z),norm_nonneg z]

private theorem prod_norm (u v : Euc2) : ‖euc2ProdToEuc4 (u,v)‖ ≤ ‖u‖+‖v‖ := by
  have hsq : ‖euc2ProdToEuc4 (u,v)‖^2 = ‖u‖^2 + ‖v‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four,Fin.sum_univ_two,Fin.sum_univ_two]
    change ‖u 0‖^2+‖u 1‖^2+‖v 0‖^2+‖v 1‖^2 = _
    ring
  nlinarith [norm_nonneg (euc2ProdToEuc4 (u,v)),norm_nonneg u,norm_nonneg v,
    mul_nonneg (norm_nonneg u) (norm_nonneg v)]

/-- For each crossing, the same changed cap realizes the whole wall segment
and both assigned donor disks on their full closed normal fibers. The wall
stretch fixes all original cores and both banks' radius-2/3 donor rooms. -/
theorem cdxAstraV3B_actual_stretched_wall_and_fixed_donor_disks
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Qv) S1)
    (hExtra : SwM1DonorSepExtra sep)
    (hCorner : Pairwise fun i j : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart i).chart.imgBall (Qv.Q.cornerChart j).chart.imgBall)
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (θ₀ limit : S2BPuncIdx Sel → ℝ) (hlim : ∀ p, 0 < limit p) :
    let F (b : Bool) (p : S2BPuncIdx Sel) := ((R b).torus p).torusMap ∘ torusChordMap
    let E := (⋃ x, range (G.C x).disc.core) ∪ ⋃ b, ⋃ p, F b p '' closedBall (0:Euc4) (2/3)
    let Zfix := swCaseAAlt06P1WallObstacles sep ∪ (swCaseAAlt08Stage1AndLocalFillObs S1 ∪ E)
    ∃ (D : CdxAstraV3BDonorFamily Sel) (L : Qv.Q.S.κ → ℝ)
      (B : ∀ x, SmoothCap4D (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x))
      (s : S2BPuncIdx Sel → ℝ) (w : S2BPuncIdx Sel → Option Bool → ClosedD2)
      (σ : S2BPuncIdx Sel → Option Bool → Bool),
      (∀ l, 1 < L l ∧ L l < 2) ∧ (∀ p, 0 < s p ∧ s p < limit p) ∧
      (∀ p, w p none = p.2.1 ∧
        (w p (some true)).1 = p.2.1.1 + s p • (WithLp.toLp 2 ![0,1] : Euc2) ∧
        (w p (some false)).1 = p.2.1.1 - s p • (WithLp.toLp 2 ![0,1] : Euc2)) ∧
      (∀ x (q : StandardHandle), G.r_col x ≤ ‖q.1.1‖ →
        (B x).disc.framing q = (G.C x).disc.framing q) ∧
      (∀ x, HasControlDiameter r (extra05E_r1BodyRadius η_fill) (range (B x).disc.framing)) ∧
      LocallyFinite (fun x => range (B x).disc.framing) ∧
      ∀ p : S2BPuncIdx Sel, let l := cdxAstra25_partnerBase Sel p
        let θ := Real.arcsin (-(8*D.num.offset p))
        ∃ (T : SmoothCap4D (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) p.1))
          (η f : ℝ) (δ tau : Bool → ℝ) (Φ : SmoothDiffeo4D M) (U : Set M),
          0 < η ∧ η ≤ s p/8 ∧ 0 < f ∧ f ≤ 1/32 ∧
          (∀ b, 0 < δ b ∧ δ b ≤ s p/8 ∧ 0 < tau b ∧ tau b ≤ 1/4) ∧
          Disjoint U Zfix ∧ (∀ y ∉ U, Φ y = y) ∧ MapsTo Φ U U ∧
          range T.disc.framing ⊆ range (B p.1).disc.framing ∪ U ∧
          (∀ (u v : Euc2), 12*s p ≤ ‖u-p.2.1.1‖ →
            T.disc.extMap (euc2ProdToEuc4 (u,v)) = Φ ((B p.1).disc.extMap (euc2ProdToEuc4 (u,v)))) ∧
          (∀ (b : Bool) (u : Euc2) (v : ClosedD2), ‖u‖ ≤ δ b →
            T.disc.extMap (euc2ProdToEuc4 ((w p (some b)).1 + u,v.1)) =
              F b p (cdxAstraV3B_coordinateFlip 0 (σ p (some b)) (euc2ProdToEuc4 (u,tau b • v.1)))) ∧
          ∀ (u : Euc2) (v : ClosedD2), ‖u‖ ≤ 1 →
            let pt := T.disc.extMap (euc2ProdToEuc4 (p.2.1.1+η • u,v.1))
            pt = swCaseAAltRealWallChart Qv l θ (θ₀ p) f
              (WithLp.toLp 2 ![1+η*(if σ p none then -(u 0) else u 0), L l*u 1,v.1 0,v.1 1]) ∧
            (pt ∈ v6StepDKbB Qv ↔ u 0 = 0 ∧ (L l*u 1)^2+Real.sin θ^2 ≤ 1) ∧
            (1 < L l*‖u‖ → pt ∉ v6StepDKbB Qv) := by
  classical
  intro F E Zfix
  let cut (p : S2BPuncIdx Sel) := min (limit p) ((1-‖p.2.1.1‖)/12)
  have hc p : 0 < cut p := lt_min (hlim _) (div_pos (sub_pos.mpr
    ((Sel.P_lt_rcol p.1 _ p.2.2).trans (G.hr_col _).2)) (by norm_num))
  obtain ⟨hEcl,hE⟩ := cdxAstraV3B_protected_donor_tubes_and_cores hCorner R
  obtain ⟨D,L,B,s,w,σ,d,k,hL,hs,hw,hd,hCol,hCtrl,hLF,hMove⟩ :=
    cdxAstraV3B_actual_selected_wall_stretch hFull hClear hExtra hCorner hEcl hE R θ₀ cut hc
  refine ⟨D,L,B,s,w,σ,hL,fun p => ⟨(hs p).1,(hs p).2.trans_le (min_le_left _ _)⟩,hw,hCol,hCtrl,hLF,?_⟩
  intro p l θ
  obtain ⟨C,η,f,Φ,U,hη,hηd,hf,hfk,hDis,hFix,hMap,hRange,hOut,hDon,hPatch⟩ := hMove p
  have hηs := hηd.trans (hd p none).2.1
  obtain ⟨T,hSub,hIn,hO⟩ := thin_at C p.2.1.1 (η := 2*s p) (a := 1/4)
    (mul_pos (by norm_num) (hs p).1)
    (by have h := (hs p).2.trans_le (min_le_right _ _); linarith) (by norm_num) (by norm_num)
  let δ b := min (d p (some b)) (1/8)
  let tau b := k p (some b) * (1/4)
  have htau b : 0 < tau b ∧ tau b ≤ 1/4 :=
    ⟨mul_pos (hd p _).2.2.1 (by norm_num),by dsimp [tau]; linarith [(hd p (some b)).2.2.2]⟩
  refine ⟨T,η,f*(1/4),δ,tau,Φ,U,hη,hηs,mul_pos hf (by norm_num),?_,?_,hDis,hFix,hMap,hSub.trans hRange,?_,?_,?_⟩
  · linarith [(hd p none).2.2.2]
  · exact fun b => ⟨lt_min (hd p _).1 (by norm_num),(min_le_left _ _).trans (hd p _).2.1,htau b⟩
  · intro u v hu
    exact (hO u v (by linarith)).trans (hOut u v (by linarith [(hs p).1]))
  · intro b u v hu
    have hu0 := hu.trans (min_le_left _ _)
    have hu8 := hu.trans (min_le_right _ _)
    let nv : ClosedD2 := ⟨(1/4:ℝ) • v.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
      linarith [mem_closedBall_zero_iff.mp v.2])⟩
    have hsep : ‖(w p (some b)).1 - p.2.1.1‖ = s p := by
      let axis : Euc2 := WithLp.toLp 2 ![0,1]
      have hn : ‖axis‖ = 1 := by
        have hh : ‖axis‖^2 = 1 := by rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]; norm_num [axis]
        nlinarith [norm_nonneg axis]
      cases b
      · rw [(hw p).2.2]
        change ‖p.2.1.1 - s p • axis - p.2.1.1‖ = s p
        rw [show p.2.1.1 - s p • axis - p.2.1.1 = -(s p • axis) by abel,norm_neg,
          norm_smul,Real.norm_of_nonneg (hs p).1.le,hn,mul_one]
      · rw [(hw p).2.1,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (hs p).1.le,hn,mul_one]
    have hIn' : ‖(w p (some b)).1 + u - p.2.1.1‖ ≤ 2 * s p := by
      rw [show (w p (some b)).1 + u - p.2.1.1 = ((w p (some b)).1-p.2.1.1)+u by abel]
      have hb := norm_add_le ((w p (some b)).1-p.2.1.1) u
      linarith [hsep,(hd p (some b)).2.1,(hs p).1]
    rw [hIn _ _ hIn',hDon b u nv hu0]
    change Φ (F b p (cdxAstraV3B_coordinateFlip 0 _ (euc2ProdToEuc4 (u,k p (some b) • ((1/4:ℝ) • v.1))))) = _
    rw [smul_smul]
    apply hFix
    intro hz
    apply disjoint_left.mp hDis hz
    apply Or.inr ∘ Or.inr ∘ Or.inr
    apply mem_iUnion₂.mpr
    refine ⟨b,p,_,mem_closedBall_zero_iff.mpr ?_,rfl⟩
    rw [flip_norm]
    apply (prod_norm _ _).trans
    rw [norm_smul,Real.norm_of_nonneg (htau b).1.le]
    linarith [mul_le_of_le_one_right (htau b).1.le (mem_closedBall_zero_iff.mp v.2),(htau b).2]
  · intro u v hu pt
    let nv : ClosedD2 := ⟨(1/4:ℝ) • v.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
      linarith [mem_closedBall_zero_iff.mp v.2])⟩
    have hh := hIn (p.2.1.1+η • u) v.1 (by
      rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hη.le]
      linarith [mul_le_of_le_one_right hη.le hu,(hs p).1])
    change pt = C.disc.extMap (euc2ProdToEuc4 (p.2.1.1+η • u,nv.1)) at hh
    rw [hh]
    obtain ⟨hwall,hbad,hfree⟩ := hPatch u nv hu
    exact ⟨hwall.trans (swFPatch_realWallChart_scale_e _ _ _ _ _ _ _ _ _ _),hbad,hfree⟩

#print axioms cdxAstraV3B_actual_stretched_wall_and_fixed_donor_disks
end Poincare4DModern.Core
