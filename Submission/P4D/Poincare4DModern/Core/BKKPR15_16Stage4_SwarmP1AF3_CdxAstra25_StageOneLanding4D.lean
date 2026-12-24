import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_HighBandFingerNeck4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A path from each selected double point, along its partner disk and
then through a normal fibre of the receiving Stage-1 surface. The join
is at the actual cap attaching point. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open scoped Manifold ContDiff Classical
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep η_tor : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData η_tor Qv hLift S1} {ρ_B : Qv.Q.S.κ → ℝ}
  (Plan : S2BGlobalShellPlan η_tor Qv hLift S1 sep G Sel V ρ_B)

private def fibreFoot (b : Bool) (θ : BoundaryS1) : BoundaryS1 × BoundaryS1 :=
  let anti : BoundaryS1 := ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩
  if b then (anti,θ) else (θ,anti)

private theorem fibreFoot_interior (b : Bool) (θ : BoundaryS1) :
    fibreFoot b θ ∈ torusPuncturedInt2D := by
  have h : (torusAntiE0 - torusBaseE0 : Euc 2) = (-2 : ℝ) • torusBaseE0 := by
    ext j; fin_cases j <;> norm_num [torusAntiE0,torusBaseE0]
  have hn : ‖torusAntiE0 - torusBaseE0‖ = 2 := by rw [h,norm_smul,norm_torusBaseE0]; norm_num
  cases b <;> change (1/16 : ℝ) < _ + _
  · change 1/16 < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖torusAntiE0 - torusBaseE0‖ ^ 2
    rw [hn]; nlinarith [sq_nonneg ‖θ.1 - torusBaseE0‖]
  · change 1/16 < ‖torusAntiE0 - torusBaseE0‖ ^ 2 + ‖θ.1 - torusBaseE0‖ ^ 2
    rw [hn]; nlinarith [sq_nonneg ‖θ.1 - torusBaseE0‖]

private theorem fibreFoot_mem (b : Bool) (θ : BoundaryS1) :
    fibreFoot b θ ∈ torusPunctured2D := by
  exact (show (1/16 : ℝ) < ‖((fibreFoot b θ).1 : Euc 2) - torusBaseE0‖^2 +
    ‖((fibreFoot b θ).2 : Euc 2) - torusBaseE0‖^2 from fibreFoot_interior b θ).le

private def inwardFibre (b : Bool) (θ : BoundaryS1) (t : ℝ) : Euc4 :=
  torusThickMap (fibreFoot b θ).1.1 (fibreFoot b θ).2.1
    ((1-t) • (if b then torusAntiE0 else torusBaseE0))

private theorem inwardFibre_norm (b : Bool) (t : unitInterval) :
    ‖(1-t.val) • (if b then torusAntiE0 else torusBaseE0)‖ = 1-t.val := by
  rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2)]
  cases b <;> simp [norm_torusAntiE0,norm_torusBaseE0]

private theorem inwardFibre_mem (b : Bool) (θ : BoundaryS1) (t : unitInterval) :
    inwardFibre b θ t ∈ modelPuncturedTorus4D ∧
    (0 < t.val → inwardFibre b θ t ∈ modelPuncturedTorus4DInt) := by
  let v : ClosedD2 := ⟨_,mem_closedBall_zero_iff.mpr ((inwardFibre_norm b t).trans_le
    (sub_le_self _ t.2.1))⟩
  have h := fibreFoot_interior b θ
  exact ⟨⟨(fibreFoot b θ,v),⟨fibreFoot_mem b θ,trivial⟩,rfl⟩, fun ht =>
    ⟨(fibreFoot b θ,v),⟨h,mem_ball_zero_iff.mpr ((inwardFibre_norm b t).trans_lt
      (sub_lt_self _ ht))⟩,rfl⟩⟩

include Plan in
/-- The first arc extends the cap-side ray all the way to its attaching
point. The second arc enters the receiving thickening and ends on its
surface core. This applies to B-targets and to self-intersections. -/
theorem cdxAstra25_pushdown_path_to_stage1_core (p : S2BPuncIdx Sel) :
    let y := (Sel.partner p.1 p.2).1
    let T := (S1.t y.1).torusMap (s2bParBranchTorusIdx y).2.1
    ∃ (a b : C(unitInterval,M)),
      a 0 = (G.C p.1).disc.core p.2.1 ∧ a 1 = b 0 ∧
      Set.range a ⊆ Set.range (G.C y).disc.core ∧
      (∀ s : unitInterval, s.val < 1 → a s ∉ s2bZopen Qv S1) ∧
      Disjoint (Set.range a) (s2bZcore sep y) ∧
      Set.range b ⊆ (S1.T y.1).stage.toThickened.thickening ∧
      (∀ s : unitInterval, 0 < s.val → b s ∈ T '' modelPuncturedTorus4DInt) ∧
      b 1 ∈ T '' modelPuncturedTorusCore := by
  intro y T
  let θ : BoundaryS1 := ⟨rotAngle2D (Plan.τ_p p) torusAntiE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D,norm_torusAntiE0])⟩
  let l := Plan.r_lo y / 2
  have hl0 : 0 ≤ l := by dsimp [l]; linarith [Plan.hr_lo_ge y]
  have hl1 : l < 1 := by dsimp [l]; linarith [Plan.hr_lo_r1 y,Plan.hr_1_lt1 y]
  let R (s : unitInterval) := l + s.val * (1-l)
  have hR (s : unitInterval) : 0 ≤ R s ∧ R s ≤ 1 := by
    dsimp [R]; constructor
    · nlinarith [mul_nonneg s.2.1 (sub_nonneg.mpr hl1.le)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr s.2.2) (sub_nonneg.mpr hl1.le)]
  have hnorm (s : unitInterval) : ‖R s • θ.1‖ = R s := by
    rw [norm_smul, Real.norm_of_nonneg (hR s).1, mem_sphere_zero_iff_norm.mp θ.2,mul_one]
  let U (s : unitInterval) := Plan.H_y y (R s • θ.1)
  have hbnd (s : unitInterval) : ‖U s‖ ≤ 1 ∧ (s.val < 1 → ‖U s‖ < 1) := by
    by_cases h : ‖R s • θ.1‖ < Plan.r_1 y
    · have h' := (Plan.hH_lt y _ h).trans (Plan.hr_1_lt1 y)
      exact ⟨h'.le,fun _ => h'⟩
    · dsimp only [U]; rw [(Plan.hH_out y _ (le_of_not_gt h)).1, hnorm]
      exact ⟨(hR s).2,fun hs => by dsimp [R]; nlinarith [mul_pos (sub_pos.mpr hs) (sub_pos.mpr hl1)]⟩
  let u (s : unitInterval) : ClosedD2 := ⟨U s,mem_closedBall_zero_iff.mpr (hbnd s).1⟩
  have hRcont : Continuous R := continuous_const.add (continuous_subtype_val.mul continuous_const)
  have hu : Continuous u := ((Plan.H_y y).continuous.comp (hRcont.smul continuous_const)).subtype_mk _
  let a : C(unitInterval,M) := (G.C y).disc.core.comp ⟨u,hu⟩
  let b (s : unitInterval) := T (inwardFibre y.2.1.isRight θ s.val)
  have hf : Continuous (fun s : unitInterval => inwardFibre y.2.1.isRight θ s.val) := by
    unfold inwardFibre torusThickMap
    apply continuous_euc2ProdToEuc4.comp
    fun_prop
  have hb : Continuous b := ((S1.t y.1).htor_cd _).continuousOn.comp_continuous hf
    (fun s => (S1.t y.1).htor_dom _ (inwardFibre_mem _ θ s).1)
  have hsub : Set.range a ⊆ Set.range (G.C y).disc.core := by
    rintro _ ⟨s,rfl⟩
    exact ⟨u s,rfl⟩
  refine ⟨a,⟨b,hb⟩,?_,?_,hsub,
    fun s hs => G.open_disj y (u s) (mem_ball_zero_iff.mpr ((hbnd s).2 hs)),
    (G.core_disj y).mono_left hsub,?_,?_,?_⟩
  · have hstart : u 0 = (Sel.partner p.1 p.2).2 := by
      apply Subtype.ext
      simpa only [u,U,R,Set.Icc.coe_zero,zero_mul,add_zero] using Plan.hH_ray p
    change (G.C y).disc.core (u 0) = _
    rw [hstart]; exact (Sel.partner_hit p.1 p.2).symm
  · have hR1 : R 1 = 1 := by simp [R]
    have hU1 : (u 1).1 = θ.1 := by
      change Plan.H_y y (R 1 • θ.1) = _
      rw [hR1,one_smul]
      exact (Plan.hH_out y _ ((Plan.hr_1_lt1 y).le.trans_eq (mem_sphere_zero_iff_norm.mp θ.2).symm)).1
    let q : attachingRegion := ⟨(u 1,⟨0,mem_closedBall_self zero_le_one⟩),by
      change (u 1).1 ∈ BoundaryS1
      rw [hU1]; exact θ.2⟩
    have he := (G.C y).disc.agrees_boundary q
    have hbdy : (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) y).map q =
        T (if y.2.1.isRight then torusBasisBMap q else torusBasisAMap q) := by
      rcases y with ⟨k,⟨j|j,hj⟩⟩ <;> rfl
    change (G.C y).disc.framing q.1 = b 0
    rw [he,hbdy]
    apply congrArg T
    dsimp only [q,inwardFibre,fibreFoot,Set.Icc.coe_zero,sub_zero,one_smul]
    cases y.2.1.isRight <;> simp [torusBasisAMap,torusBasisBMap,hU1,rotAngle2D_zero]
  · rintro _ ⟨s,rfl⟩
    rw [S1.stage1_thickening_eq]
    exact Or.inr (mem_iUnion.mpr ⟨_,_,(inwardFibre_mem _ θ s).1,rfl⟩)
  · intro s hs
    exact ⟨_,(inwardFibre_mem _ θ s).2 hs,rfl⟩
  · refine ⟨_,⟨fibreFoot y.2.1.isRight θ,fibreFoot_mem _ θ,rfl⟩,?_⟩
    change T _ = T (inwardFibre _ θ 1)
    simp [inwardFibre]

#print axioms cdxAstra25_pushdown_path_to_stage1_core
end Poincare4DModern.Core
