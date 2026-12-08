import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_15_FullWallSegmentStaticRooms4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_01G_ActualEmptyBandFullWallDocks4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_02_AnnulusSeam4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02T1_ActualWallCoordinateGerms4D

/-! Both endpoint neighborhoods of a full signed wall segment have
actual regular annuli with full normal-disc frames, not just core circles.
The annuli lie in the compact static rooms and avoid the full B wall.
This does not yet identify them with the moving cap's source rims. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

private def flankCenter (L δ : ℝ) (b : Bool) : Euc2 :=
  WithLp.toLp 2 ![1,if b then L+3*δ/4 else -(L+3*δ/4)]

/-- The entire framed annulus at either flank lies beyond the actual
wall segment endpoint, uniformly for every closed normal-disc point.
The radial scale and tangential margin are strictly positive. -/
theorem cdxSolV3B_realWall_dock_two_fullFramed_annuli
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner : Pairwise fun k l : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k).chart.imgBall (Qv.Q.cornerChart l).chart.imgBall)
    (l : Qv.Q.S.κ) {θ θ₀ e δ L : ℝ}
    (hθ : |θ| ≤ 3/4) (he0 : e ≠ 0) (he : |e| ≤ 1/4)
    (hδ : 0 < δ) (hδ4 : δ < 1/4)
    (hL : L = Real.sqrt (1-Real.sin θ^2))
    (W : Set M)
    (hRoom : ∀ (x w : ℝ) (n : ClosedD2), |x-1| ≤ δ → |w| ≤ L+δ →
      swCaseAAltRealWallChart Qv l θ θ₀ e (WithLp.toLp 2 ![x,w,n.1 0,n.1 1]) ∈ W) :
    let F := swCaseAAltRealWallChart Qv l θ θ₀ e
    ∃ A : Bool → Cdx25B2RegularAnnulus M,
      (∀ b, (A b).F = F ∘ affDisc4D (flankCenter L δ b) (δ/8)) ∧
      Disjoint ((A false).F '' cdx25B_annulus) ((A true).F '' cdx25B_annulus) ∧
      (∀ b, (A b).F '' cdx25B_annulus ⊆ W) ∧
      (∀ b, Disjoint ((A b).F '' cdx25B_annulus) (v6StepDKbB Qv)) ∧
      ∀ b (q : attachingRegion) (s : ℝ), 1 ≤ s → s ≤ 3/2 →
        (A b).F (euc2ProdToEuc4 (s • q.1.1.1,q.1.2.1)) =
          F (euc2ProdToEuc4 (flankCenter L δ b + (δ/8*s) • q.1.1.1,q.1.2.1)) := by
  intro F
  have hL0 : 0 ≤ L := hL ▸ Real.sqrt_nonneg _
  have hLsq : L^2 = 1-Real.sin θ^2 := by
    rw [hL]
    apply Real.sq_sqrt
    nlinarith [Real.abs_sin_le_one θ,abs_nonneg (Real.sin θ),sq_abs (Real.sin θ)]
  have hL1 : L ≤ 1 := by nlinarith [sq_nonneg (Real.sin θ)]
  have hδ8 : 0 < δ/8 := by positivity
  let J (b : Bool) := affDisc4D (flankCenter L δ b) (δ/8)
  obtain ⟨hFcd,hFbij,hFinj,_,hFiff⟩ :=
    sub24Seal06_realWallChart_regular_embedding Qv hLift hCorner l (θ₀ := θ₀) hθ he0 he
  have hcoords (b : Bool) (z : Euc4) :
      (J b z) 0 = 1 + δ/8 * z 0 ∧
      (J b z) 1 = (if b then L+3*δ/4 else -(L+3*δ/4)) + δ/8 * z 1 ∧
      (J b z) 2 = z 2 ∧ (J b z) 3 = z 3 := by
    exact ⟨rfl,rfl,rfl,rfl⟩
  have box (b : Bool) (z : Euc4) (hz : z ∈ cdx25B_annulus) :
      J b z ∈ sub24Seal06WallBox ∧
      |(J b z) 0-1| ≤ δ ∧ |(J b z) 1| ≤ L+δ ∧ L < |(J b z) 1| ∧
      (if b then 0 < (J b z) 1 else (J b z) 1 < 0) := by
    have hu : ‖(euc4ToEuc2Prod z).1‖ ≤ 3/2 := hz.2.1
    have hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := hz.2.2
    have h0 : |z 0| ≤ 3/2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le
      (euc4ToEuc2Prod z).1 0).trans hu
    have h1 : |z 1| ≤ 3/2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le
      (euc4ToEuc2Prod z).1 1).trans hu
    have h2 : |z 2| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le
      (euc4ToEuc2Prod z).2 0).trans hv
    have h3 : |z 3| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le
      (euc4ToEuc2Prod z).2 1).trans hv
    obtain ⟨hJ0,hJ1,hJ2,hJ3⟩ := hcoords b z
    have hp (i : Fin 4) (hi : |z i| ≤ 3/2) : |δ/8*z i| ≤ 3*δ/16 := by
      rw [abs_mul,abs_of_pos hδ8]
      calc
        _ ≤ δ/8*(3/2) := mul_le_mul_of_nonneg_left hi hδ8.le
        _ = _ := by ring
    have hx : |(J b z) 0-1| ≤ δ := by
      rw [hJ0,add_sub_cancel_left]
      exact (hp 0 h0).trans (by linarith)
    have hw : |(J b z) 1| ≤ L+δ := by
      rw [hJ1]
      calc
        _ ≤ |if b then L+3*δ/4 else -(L+3*δ/4)| + |δ/8*z 1| := abs_add_le _ _
        _ ≤ L+δ := by
          have hpos : 0 ≤ L+3*δ/4 := by linarith
          have heq : |if b then L+3*δ/4 else -(L+3*δ/4)| = L+3*δ/4 := by
            cases b
            · change |-(L+3*δ/4)| = _
              rw [abs_neg,abs_of_nonneg hpos]
            · change |L+3*δ/4| = _
              exact abs_of_nonneg hpos
          rw [heq]
          linarith [hp 1 h1]
    have hlo : L < |(J b z) 1| := by
      rw [hJ1]
      cases b
      · simp only [Bool.false_eq_true,ite_false]
        have hneg : -(L+3*δ/4)+δ/8*z 1 < 0 := by linarith [(abs_le.mp (hp 1 h1)).2]
        rw [abs_of_neg hneg]
        linarith [(abs_le.mp (hp 1 h1)).2]
      · simp only [ite_true]
        have hpos : 0 < L+3*δ/4+δ/8*z 1 := by linarith [(abs_le.mp (hp 1 h1)).1]
        rw [abs_of_pos hpos]
        linarith [(abs_le.mp (hp 1 h1)).1]
    refine ⟨⟨by linarith [(abs_le.mp hx).1],by linarith [(abs_le.mp hx).2],
      by linarith,by rw [hJ2]; linarith,by rw [hJ3]; linarith⟩,hx,hw,hlo,?_⟩
    cases b
    · simp only [Bool.false_eq_true,ite_false] at hJ1 ⊢
      linarith [(abs_le.mp (hp 1 h1)).2]
    · simp only [ite_true] at hJ1 ⊢
      linarith [(abs_le.mp (hp 1 h1)).1]
  let U (b : Bool) := (Set.univ : Set Euc4) ∩ J b ⁻¹' sub24Seal06WallBox
  have reg (b : Bool) :=
    cdx25B2_precomp_regular (U := Set.univ) (J := J b) (F := F) (V := sub24Seal06WallBox)
      isOpen_univ sub24Seal06WallBox_isOpen hFcd hFbij
      (contDiff_affDisc4D _ _).contDiffOn (fun z _ => affDisc4D_bijective_fderiv _ hδ8.ne' z)
  let A (b : Bool) : Cdx25B2RegularAnnulus M :=
    { U := U b
      F := F ∘ J b
      hU := (reg b).1
      hSub := fun z hz => ⟨trivial,(box b z hz).1⟩
      hcd := (reg b).2.1
      hbij := (reg b).2.2
      hinj := fun z hz y hy h => (affDisc4D_leftInv _ hδ8.ne' |> Function.LeftInverse.injective)
        (hFinj (box b z hz).1 (box b y hy).1 h) }
  refine ⟨A,fun _ => rfl,?_,?_,?_,?_⟩
  · rw [disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ ⟨y,hy,hEq⟩
    have he := hFinj (box false z hz).1 (box true y hy).1 hEq.symm
    have h0 := (box false z hz).2.2.2.2
    have h1 := (box true y hy).2.2.2.2
    change (J false z) 1 < 0 at h0
    change 0 < (J true y) 1 at h1
    rw [he] at h0
    exact lt_asymm h0 h1
  · intro b
    rintro _ ⟨z,hz,rfl⟩
    let n : ClosedD2 := ⟨(euc4ToEuc2Prod z).2,mem_closedBall_zero_iff.mpr hz.2.2⟩
    have eq : WithLp.toLp 2 ![(J b z) 0,(J b z) 1,n.1 0,n.1 1] = J b z := by
      ext i; fin_cases i <;> rfl
    have h := hRoom _ _ n (box b z hz).2.1 (box b z hz).2.2.1
    rw [eq] at h
    exact h
  · intro b
    rw [disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ hw
    let n : ClosedD2 := ⟨(euc4ToEuc2Prod z).2,mem_closedBall_zero_iff.mpr hz.2.2⟩
    have eq : WithLp.toLp 2 ![(J b z) 0,(J b z) 1,n.1 0,n.1 1] = J b z := by
      ext i; fin_cases i <;> rfl
    have hbox := box b z hz
    have hf := hFiff ((J b z) 0) ((J b z) 1) n hbox.1.1 hbox.1.2.1.le hbox.1.2.2.1.le
    rw [eq] at hf
    have he := (hf.mp hw).2
    nlinarith [hLsq,hL0,hbox.2.2.2.1,abs_nonneg ((J b z) 1),sq_abs ((J b z) 1)]
  · intro b q s _ _
    change F (affDisc4D (flankCenter L δ b) (δ/8) (euc2ProdToEuc4 (s • q.1.1.1,q.1.2.1))) = _
    unfold affDisc4D
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,smul_smul]

section ActualSimultaneous
open private assigned_offset_angle from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02T1_ActualWallCoordinateGerms4D

variable {η_fill : ControlRadius}
  {P₁ : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Q : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P₁}
  {hLft : SwarmCliffordModelLiftEq_v5 Q}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Q hLft}
  {oc : Sub24OutwardCaps Q hLft}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Q hLft oc S1}
  {G : Extra05EGenericCapFamily
    (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq)) (s2bInitCap sep) P₁.orient
    (s2bZopen Q S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

/-- On the actual countable crossing family, both full framed annuli
at every true segment endpoint can be reserved simultaneously, including
clearance from every donor in both fixed banks and every original core. -/
theorem cdxSolV3B_actual_simultaneous_fullWall_flankAnnuli
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P₁ Q hLft)
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    {ε : SwarmV5.SwarmV4CapLabel Q → ℝ} {Z : Set M}
    (hClear : V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Q) S1)
    (hExtra : SwM1DonorSepExtra sep) :
    let I := S2BPuncIdx Sel
    ∃ (α e δ L : I → ℝ) (W : I → Set M) (A : I → Bool → Cdx25B2RegularAnnulus M),
      (∀ p, 0 < α p ∧ α p ≤ 1/200 ∧ 0 < e p ∧ e p ≤ 1/4 ∧
        0 < δ p ∧ δ p < 1/4 ∧ L p = Real.sqrt (1-Real.sin (Real.arcsin (-(8*α p)))^2)) ∧
      let F (p : I) := swCaseAAltRealWallChart Q (cdxAstra25_partnerBase Sel p)
        (Real.arcsin (-(8*α p))) (swarmParBeta+Real.pi) (e p)
      let B (i : Bool × I) := (A i.2 i.1).F '' cdx25B_annulus
      Pairwise (Disjoint on B) ∧ LocallyFinite B ∧ IsClosed (⋃ i, B i) ∧
      (∀ p, IsCompact (W p) ∧ W p ⊆ (Q.Q.cornerChart (cdxAstra25_partnerBase Sel p)).chart.imgBall) ∧
      (∀ i, B i ⊆ W i.2) ∧
      (∀ i, Disjoint (B i) (v6StepDKbB Q ∪ sub24Seal07AllDockObstacles sep ∪
        ⋃ x, Set.range (G.C x).disc.core)) ∧
      (∀ i b q, Disjoint (B i) (((R b).torus q).torusMap '' swarmFullThickTorus4D)) ∧
      (∀ p (x w : ℝ) (n : ClosedD2), |x-1| ≤ δ p → |w| ≤ L p+δ p →
        let z := F p (WithLp.toLp 2 ![x,w,n.1 0,n.1 1])
        z ∈ W p ∧ (z ∈ v6StepDKbB Q ↔ x = 1 ∧ w^2+Real.sin (Real.arcsin (-(8*α p)))^2 ≤ 1)) ∧
      (∀ p b, (A p b).F = F p ∘ affDisc4D (flankCenter (L p) (δ p) b) (δ p/8)) ∧
      ∀ p b (q : attachingRegion) s, 1 ≤ s → s ≤ 3/2 →
        (A p b).F (euc2ProdToEuc4 (s • q.1.1.1,q.1.2.1)) =
          F p (euc2ProdToEuc4 (flankCenter (L p) (δ p) b + (δ p/8*s) • q.1.1.1,q.1.2.1)) := by
  classical
  intro I
  obtain ⟨floor,hfloor,hFloor⟩ := cdxSolUltra_actual_twoBank_donorOffset_floor R
  obtain ⟨α,e,δ,L,W,hnum,hPW,hLF,hWc,hWobs,hDonor,hRoom⟩ :=
    cdxSolV3B_actual_fullWall_segment_rooms (Sel := Sel) hFull hClear hExtra floor hfloor
  let F (p : I) := swCaseAAltRealWallChart Q (cdxAstra25_partnerBase Sel p)
    (Real.arcsin (-(8*α p))) (swarmParBeta+Real.pi) (e p)
  have factory (p : I) :=
    cdxSolV3B_realWall_dock_two_fullFramed_annuli hLft hFull.toExtraCore.cornerChart_imgBall_pairwise_disjoint
      (cdxAstra25_partnerBase Sel p) (θ₀ := swarmParBeta+Real.pi)
      (assigned_offset_angle (show |α p| ≤ 1/16 from by rw [abs_of_pos (hnum p).1]; linarith [(hnum p).2.1])).1
      (hnum p).2.2.1.ne' (show |e p| ≤ 1/4 from by rw [abs_of_pos (hnum p).2.2.1]; exact (hnum p).2.2.2.1)
      (hnum p).2.2.2.2.1 (hnum p).2.2.2.2.2.1 (hnum p).2.2.2.2.2.2
      (W p) (fun x w n hx hw => (hRoom p x w n hx hw).1)
  choose A hF hLocalPW hSub hClearWall hRim using factory
  let B (i : Bool × I) := (A i.2 i.1).F '' cdx25B_annulus
  have hBsub (i : Bool × I) : B i ⊆ W i.2 := hSub i.2 i.1
  have hBLF : LocallyFinite B := by
    intro m
    obtain ⟨V,hV,hFin⟩ := hLF m
    refine ⟨V,hV,((Set.finite_univ : (Set.univ : Set Bool).Finite).prod hFin).subset ?_⟩
    rintro ⟨b,p⟩ ⟨y,hy,hyV⟩
    exact ⟨trivial,⟨y,hBsub (b,p) hy,hyV⟩⟩
  have hBC (i : Bool × I) : IsCompact (B i) := cdx25B_regular_annulus_compact _
  refine ⟨α,e,δ,L,W,A,hnum,?_,hBLF,hBLF.isClosed_iUnion (fun i => (hBC i).isClosed),
    hWc,hBsub,?_,?_,hRoom,hF,hRim⟩
  · rintro ⟨b,p⟩ ⟨d,q⟩ hne
    by_cases h : p = q
    · subst q
      have hd : b ≠ d := fun h => hne (Prod.ext h rfl)
      cases b <;> cases d
      · exact (hd rfl).elim
      · exact hLocalPW p
      · exact (hLocalPW p).symm
      · exact (hd rfl).elim
    · exact (hPW h).mono (hBsub _) (hBsub _)
  · intro i
    exact (hClearWall i.2 i.1).union_right ((hWobs i.2).mono_left (hBsub i)) |>.mono_right
      (by
        intro y hy
        rcases hy with (hy | hy) | hy
        · exact Or.inl hy
        · exact Or.inr (Or.inl hy)
        · exact Or.inr (Or.inr hy))
  · intro i b q
    let T := R b
    have hcanon : (T.torus q).torusMap =
        (SwarmV5.swarmLiftParTorus Q hLft (cdxAstra25_partnerBase Sel q) false
          (T.num.offset_bd q) (T.num.width_pos q) (T.num.width_bd q)).torusMap :=
      funext (T.torus q).torusMap_eq
    change Disjoint (B i) ((T.torus q).torusMap '' swarmFullThickTorus4D)
    rw [hcanon]
    exact (hDonor i.2 (cdxAstra25_partnerBase Sel q) false (T.num.offset q) (T.num.width q)
      (T.num.offset_pos q) (T.num.offset_le q) (T.num.width_pos q) (T.num.width_le q)
      (T.num.offset_bd q) (T.num.width_bd q) (fun _ => hFloor b q)).mono_left (hBsub i)

end ActualSimultaneous

#print axioms cdxSolV3B_realWall_dock_two_fullFramed_annuli
#print axioms cdxSolV3B_actual_simultaneous_fullWall_flankAnnuli
end Poincare4DModern.Core
