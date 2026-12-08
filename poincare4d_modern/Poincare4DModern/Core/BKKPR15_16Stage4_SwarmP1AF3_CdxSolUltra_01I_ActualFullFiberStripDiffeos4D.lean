import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_01H_FullStripDockExpansion4D

/-! For each actual original selected crossing, there is a supported
regular destination expansion with literal signed-wall full normal fibers.
The disjoint, locally finite dock support is clear of both donor banks
and of every static dock obstacle. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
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

/-- The chosen expansion diffeomorphisms for different selected crossings
are pointwise identity on each other's docks. Their exact patch has a
positive-width finite normal scaling, whose entire bad-wall footprint is
independent of the normal variable. Both endpoint fibers are strictly
outside the full B wall. -/
theorem cdxSolUltra_actual_selected_fullStrip_expansions
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Qv) S1)
    (hExtra : SwM1DonorSepExtra sep)
    (sgn_e : S2BPuncIdx Sel → Bool)
    (tol : S2BPuncIdx Sel → ℝ) (hTol : ∀ p, 0 < tol p) :
    let J := S2BPuncIdx Sel
    let lab : J → Qv.Q.S.κ := cdxAstra25_partnerBase Sel
    ∃ (α e δ a : J → ℝ) (Φ : J → SmoothDiffeo4D M),
      (∀ p, 0 < α p ∧ α p ≤ 1/200) ∧
      (∀ p, e p = if sgn_e p then -(α p/2) else α p/2) ∧
      (∀ p, 0 < δ p ∧ δ p < 1/4) ∧
      (∀ p, 0 < a p ∧ a p ≤ 1 ∧ a p * (7/8) < tol p) ∧
      let F : J → Euc4 → M := fun p => swCaseAAltRealWallChart Qv (lab p)
        (Real.arcsin (-(8 * α p))) (swarmParBeta + Real.pi) (e p)
      let H : J → Euc4 → M := fun p => F p ∘ cdxSolUltra_dockAffine (δ p)
      let B : J → Set M := fun p => F p '' sub24Seal07Box (δ p)
      let Fout : J → Euc2 → ClosedD2 → M := fun p u v =>
        Φ p (H p (a p • euc2ProdToEuc4 (u,(1/8 : ℝ) • v.1)))
      Pairwise (Disjoint on B) ∧ LocallyFinite B ∧
      (∀ p, Disjoint (B p) (sub24Seal07AllDockObstacles sep)) ∧
      (∀ p b q, Disjoint (B p) (((R b).torus q).torusMap '' swarmFullThickTorus4D)) ∧
      (∀ p x, x ∉ B p → Φ p x = x) ∧
      (∀ p, MapsTo (Φ p) (B p) (B p)) ∧
      (∀ p q x, p ≠ q → x ∈ B q → Φ p x = x) ∧
      (∀ p (u : Euc2) (v : ClosedD2), ‖u‖ ≤ 6/7 →
        Fout p u v ∈ B p ∧
        Fout p u v = F p (WithLp.toLp 2 ![1+δ p*u 0,(7/4)*u 1,v.1 0/16,v.1 1/16]) ∧
        (Fout p u v ∈ v6StepDKbB Qv ↔
          u 0 = 0 ∧ ((7/4)*u 1)^2 + Real.sin (Real.arcsin (-(8 * α p)))^2 ≤ 1)) ∧
      (∀ p (v : ClosedD2), Fout p (WithLp.toLp 2 ![0,6/7]) v ∉ v6StepDKbB Qv ∧
        Fout p (WithLp.toLp 2 ![0,-(6/7)]) v ∉ v6StepDKbB Qv) := by
  classical
  intro J lab
  obtain ⟨α,e,δ,hα,he,hδ,hPw,hLF,_hImg,hStatic,hDonor,hWall,_hFlank,hReg⟩ :=
    cdxSolUltra_actual_selected_fullWall_emptyBand_docks hFull R hClear hExtra sgn_e
  let F : J → Euc4 → M := fun p => swCaseAAltRealWallChart Qv (lab p)
    (Real.arcsin (-(8 * α p))) (swarmParBeta + Real.pi) (e p)
  let H : J → Euc4 → M := fun p => F p ∘ cdxSolUltra_dockAffine (δ p)
  let B : J → Set M := fun p => F p '' sub24Seal07Box (δ p)
  choose a Φ ha ha1 haTol hFix hMap _hIn _hExpansion hExact using fun p =>
    cdxSolUltra_regular_dock_fullStrip_expansion (F p) (hReg p).1 (hReg p).2.1 (hReg p).2.2
      (hδ p).1 (hδ p).2 (hTol p)
  let Fout : J → Euc2 → ClosedD2 → M := fun p u v =>
    Φ p (H p (a p • euc2ProdToEuc4 (u,(1/8 : ℝ) • v.1)))
  have hStrip (p : J) (u : Euc2) (v : ClosedD2) (hu : ‖u‖ ≤ 6/7) :
      Fout p u v ∈ B p ∧
      Fout p u v = F p (WithLp.toLp 2 ![1+δ p*u 0,(7/4)*u 1,v.1 0/16,v.1 1/16]) ∧
      (Fout p u v ∈ v6StepDKbB Qv ↔
        u 0 = 0 ∧ ((7/4)*u 1)^2 + Real.sin (Real.arcsin (-(8 * α p)))^2 ≤ 1) := by
    let n : ClosedD2 := ⟨(1/16 : ℝ) • v.1,mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/16)]
      have hv := mem_closedBall_zero_iff.mp v.2
      linarith)⟩
    have hu' (i : Fin 2) : |u i| ≤ 6/7 :=
      (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i : |u i| ≤ ‖u‖).trans hu
    have hrad : |1+δ p*u 0-1| ≤ δ p := by
      rw [show 1+δ p*u 0-1 = δ p*u 0 by ring, abs_mul, abs_of_pos (hδ p).1]
      exact mul_le_of_le_one_right (hδ p).1.le ((hu' 0).trans (by norm_num))
    have htan : |(7/4:ℝ)*u 1| ≤ 2 := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<7/4)]
      linarith [hu' 1]
    have hvec : (WithLp.toLp 2 ![1+δ p*u 0,(7/4)*u 1,n.1 0,n.1 1] : Euc4) =
        WithLp.toLp 2 ![1+δ p*u 0,(7/4)*u 1,v.1 0/16,v.1 1/16] := by
      ext i
      fin_cases i
      · rfl
      · rfl
      · change (1/16:ℝ)*v.1 0 = v.1 0/16
        ring
      · change (1/16:ℝ)*v.1 1 = v.1 1/16
        ring
    have hout := hExact p u hu v
    change Fout p u v = _ at hout
    have hW := hWall p (1+δ p*u 0) ((7/4)*u 1) n hrad htan
    change F p (WithLp.toLp 2 ![1+δ p*u 0,(7/4)*u 1,n.1 0,n.1 1]) ∈ B p ∧
      (F p (WithLp.toLp 2 ![1+δ p*u 0,(7/4)*u 1,n.1 0,n.1 1]) ∈ v6StepDKbB Qv ↔
        1+δ p*u 0 = 1 ∧ ((7/4)*u 1)^2 + Real.sin (Real.arcsin (-(8 * α p)))^2 ≤ 1) at hW
    rw [hvec,← hout] at hW
    refine ⟨hW.1,hout,hW.2.trans ?_⟩
    constructor
    · intro h
      have hm : δ p*u 0 = 0 := by linarith [h.1]
      exact ⟨(mul_eq_zero.mp hm).resolve_left (hδ p).1.ne',h.2⟩
    · rintro ⟨h0,h1⟩
      exact ⟨by rw [h0,mul_zero,add_zero],h1⟩
  refine ⟨α,e,δ,a,Φ,hα,he,hδ,fun p => ⟨ha p,ha1 p,haTol p⟩,
    hPw,hLF,hStatic,hDonor,hFix,hMap,?_,hStrip,?_⟩
  · intro p q x hpq hx
    exact hFix p x (fun hx' => disjoint_left.mp (hPw hpq) hx' hx)
  · intro p v
    constructor
    · let u : Euc2 := WithLp.toLp 2 ![0,6/7]
      have hu : ‖u‖ ≤ 6/7 := by
        have hh : ‖u‖^2 = (6/7:ℝ)^2 := by
          rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
          norm_num [u]
        nlinarith [norm_nonneg u]
      intro hp
      have h := ((hStrip p u v hu).2.2).mp hp
      have hsq : ((7/4:ℝ)*u 1)^2 = 9/4 := by norm_num [u]
      linarith [h.2,hsq,sq_nonneg (Real.sin (Real.arcsin (-(8 * α p))))]
    · let u : Euc2 := WithLp.toLp 2 ![0,-(6/7)]
      have hu : ‖u‖ ≤ 6/7 := by
        have hh : ‖u‖^2 = (6/7:ℝ)^2 := by
          rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
          norm_num [u]
        nlinarith [norm_nonneg u]
      intro hp
      have h := ((hStrip p u v hu).2.2).mp hp
      have hsq : ((7/4:ℝ)*u 1)^2 = 9/4 := by norm_num [u]
      linarith [h.2,hsq,sq_nonneg (Real.sin (Real.arcsin (-(8 * α p))))]

#print axioms cdxSolUltra_actual_selected_fullStrip_expansions

end Poincare4DModern.Core
