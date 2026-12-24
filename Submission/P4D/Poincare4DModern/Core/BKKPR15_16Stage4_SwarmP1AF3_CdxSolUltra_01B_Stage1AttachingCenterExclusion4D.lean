import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_01A_ActualSelectionWallGuard4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_04B_GlobalBBridge2Cycle4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Stage-1 attaching center exclusion for actual Stage-2 wall patches

The real signed-wall chart centered at the actual B-partner parallel
attaching offset has `r = 1, w = 0, n = 0` on Stage 1, for every
angular center. This point cannot be the interior base of the eventual
embedded Stage-2 branch: the global Stage-2 handoff permits only the
attaching seam to meet Stage 1, and injectivity on the punctured base
excludes that seam at an interior parameter. The obstruction also
applies to source-local edits of a self-hit cap at its own attaching
center. These conclusions exclude that particular center choice; they
do not exclude real-wall patches at different offsets.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section BaseExclusion

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {K' : Set M} {b : FramedDiskBoundary M K'}

/-- A regular embedded model base cannot reach its own attaching
region at a strict interior source base point, at any closed normal
parameter, including the puncture seams. -/
theorem cdxSolUltra_modelBase_open_avoids_own_attaching
    (st : SmoothModelSurfaceStage4D b)
    {u : Euc 2} (hu : ‖u‖ < 1)
    (hp : ∀ j : Fin st.toThickened.genus,
      punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j‖)
    (v : ClosedD2) :
    st.baseMap (euc2ProdToEuc4 (u,v.1)) ∉ range b.map := by
  let q : StandardHandle := (⟨u,mem_closedBall_zero_iff.mpr hu.le⟩,v)
  have hq : q ∈ puncturedDiscBase st.toThickened.genus st.genus_pos := hp
  rintro ⟨w,hw⟩
  have hw' : w.1 ∈ puncturedDiscBase st.toThickened.genus st.genus_pos :=
    outerAnnulus_subset_puncturedDiscBase _ _ (by
      change (1 / 4 : ℝ) ≤ ‖(w.1.1 : Euc 2)‖
      rw [mem_sphere_zero_iff_norm.mp w.2]; norm_num)
  have hEq : st.baseMap (handleToEuc4 q) = st.baseMap (handleToEuc4 w.1) := by
    rw [st.agrees_b]
    exact hw.symm
  have hqEq := st.injOn_base ⟨q,hq,rfl⟩ ⟨w.1,hw',rfl⟩ hEq
  have hbase := congrArg (fun z => (euc4ToEuc2Prod z).1) hqEq
  rw [euc4ToEuc2Prod_handleToEuc4,euc4ToEuc2Prod_handleToEuc4] at hbase
  change u = w.1.1.1 at hbase
  rw [hbase, mem_sphere_zero_iff_norm.mp w.2] at hu
  exact (lt_irrefl _ hu)

/-- A base point satisfying the puncture inequalities belongs to the
actual height-one branch body carrier. -/
theorem cdxSolUltra_modelBase_mem_branchBody
    (g : SmoothModelGrope4D b 1)
    {u : Euc 2} (hu : ‖u‖ ≤ 1)
    (hp : ∀ j : Fin g.stage.toThickened.genus,
      punctureRadius g.stage.toThickened.genus ≤ ‖u - punctureCenter g.stage.toThickened.genus j‖)
    (v : ClosedD2) :
    g.stage.baseMap (euc2ProdToEuc4 (u,v.1)) ∈ g.bodyCarrier := by
  have hst : g.stage.baseMap (euc2ProdToEuc4 (u,v.1)) ∈ g.stage.toThickened.thickening := by
    rw [g.stage.thickening_eq]
    let q : StandardHandle := (⟨u,mem_closedBall_zero_iff.mpr hu⟩,v)
    exact Or.inl ⟨handleToEuc4 q,⟨q,hp,rfl⟩,rfl⟩
  exact Or.inl (Or.inl hst)

/-- A seam identity for a height-one branch rules out any interior
base point in the ambient stage to which it is attached. -/
theorem cdxSolUltra_branchBase_open_avoids_seamStage
    (g : SmoothModelGrope4D b 1) {Y : Set M}
    (hSeam : g.bodyCarrier ∩ Y = range b.map)
    {u : Euc 2} (hu : ‖u‖ < 1)
    (hp : ∀ j : Fin g.stage.toThickened.genus,
      punctureRadius g.stage.toThickened.genus ≤ ‖u - punctureCenter g.stage.toThickened.genus j‖)
    (v : ClosedD2) :
    g.stage.baseMap (euc2ProdToEuc4 (u,v.1)) ∉ Y := by
  intro hY
  have hBoth : g.stage.baseMap (euc2ProdToEuc4 (u,v.1)) ∈ g.bodyCarrier ∩ Y :=
    ⟨cdxSolUltra_modelBase_mem_branchBody g hu.le hp v,hY⟩
  rw [hSeam] at hBoth
  exact cdxSolUltra_modelBase_open_avoids_own_attaching g.stage hu hp v hBoth

end BaseExclusion

section ActualHandoff
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)

/-- Every full normal fibre over the open A-branch base is clear of
ALL Stage-1 bodies, not just that branch's own attaching region. -/
theorem cdxSolUltra_stage2_A_openBase_avoids_stage1
    {η_branch : ControlRadius} (S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (k l : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    {u : Euc 2} (hu : ‖u‖ < 1)
    (hp : ∀ j' : Fin (S2.GA k j).stage.toThickened.genus,
      punctureRadius (S2.GA k j).stage.toThickened.genus ≤
        ‖u - punctureCenter (S2.GA k j).stage.toThickened.genus j'‖)
    (v : ClosedD2) :
    (S2.GA k j).stage.baseMap (euc2ProdToEuc4 (u,v.1)) ∉
      (S1.T l).stage.toThickened.thickening := by
  by_cases h : k = l
  · subst l
    exact cdxSolUltra_branchBase_open_avoids_seamStage (S2.GA k j)
      (S2.seamA k j) hu hp v
  · exact fun hm => disjoint_left.mp (S2.branchBodyDisjointForeignStage1 k l h (.inl j))
      (cdxSolUltra_modelBase_mem_branchBody (S2.GA k j) hu.le hp v) hm

/-- The identical full-fibre exclusion for the B-branch. -/
theorem cdxSolUltra_stage2_B_openBase_avoids_stage1
    {η_branch : ControlRadius} (S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (k l : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    {u : Euc 2} (hu : ‖u‖ < 1)
    (hp : ∀ j' : Fin (S2.GB k j).stage.toThickened.genus,
      punctureRadius (S2.GB k j).stage.toThickened.genus ≤
        ‖u - punctureCenter (S2.GB k j).stage.toThickened.genus j'‖)
    (v : ClosedD2) :
    (S2.GB k j).stage.baseMap (euc2ProdToEuc4 (u,v.1)) ∉
      (S1.T l).stage.toThickened.thickening := by
  by_cases h : k = l
  · subst l
    exact cdxSolUltra_branchBase_open_avoids_seamStage (S2.GB k j)
      (S2.seamB k j) hu hp v
  · exact fun hm => disjoint_left.mp (S2.branchBodyDisjointForeignStage1 k l h (.inr j))
      (cdxSolUltra_modelBase_mem_branchBody (S2.GB k j) hu.le hp v) hm

/-- The exact real wall center at the *actual* B-parallel attaching
offset lies on the literal Stage-1 attaching core at every angle.
Surjectivity of the norm-preserving puncture parametrization is used
rather than an angular choice assumption. -/
theorem cdxSolUltra_center_actualParB_mem_attachCore
    (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    {hG : (S1.T k).stage.toThickened.genus = (S1.C k).g}
    (hpar : S1.isParTorus k (j.cast hG)) (θ₀ e : ℝ) :
    let l := S1.parTorusLabel k (j.cast hG) hpar
    let α := S1.parTorusAlpha k (j.cast hG) hpar
    let θ := Real.arcsin (-(8 * α))
    swCaseAAltRealWallChart Qv l θ θ₀ e (WithLp.toLp 2 ![1,0,0,0]) ∈
      range (cdxUltra25_attachCore ((S1.T k).stage.toThickened.basisB j)) := by
  intro l α θ
  let a : Euc 2 := rotAngle2D θ₀ torusBaseE0
  let u : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv.symm a,
    mem_sphere_zero_iff_norm.mpr (by
      rw [← norm_swarmPuncDiskDiffeo2D (swarmPuncDiskDiffeo2D.toEquiv.symm a),
        Equiv.apply_symm_apply, show ‖a‖ = 1 from by
          dsimp [a]; rw [norm_rotAngle2D,norm_torusBaseE0]])⟩
  have hrot : swarmPuncDiskDiffeo2D.toEquiv u.1 = a :=
    swarmPuncDiskDiffeo2D.toEquiv.apply_symm_apply _
  have hα : |α| ≤ 1 / 16 := (S1.parTorus_bounds k (j.cast hG) hpar).1
  have hx : |-(8 * α)| ≤ 1 / 2 := extra05E_abs_neg_eight_le_half hα
  have hsin : Real.sin θ = -(8 * α) :=
    Real.sin_arcsin (by linarith [(abs_le.mp hx).1]) (by linarith [(abs_le.mp hx).2])
  refine ⟨u,?_⟩
  rw [sub25BInj_parBBridge_t1_eq_parB_attachCore S1 k j hpar u]
  unfold sub25BInjParBBridgePt swCaseAAltRealWallChart swCaseAAltRealWallModel
  let u' : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv u.1,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_swarmPuncDiskDiffeo2D]; exact mem_sphere_zero_iff_norm.mp u.2)⟩
  rw [hLift.basisB_map_eq l (sub25BInjParBBridgeAttPt hα u' ⟨zero_le_one, le_rfl⟩),
    ← swarmModelMeridianB.agrees_boundary (sub25BInjParBBridgeAttPt hα u' ⟨zero_le_one, le_rfl⟩)]
  congr 1
  change swarmMeridianBExt (handleToEuc4 (sub25BInjParBBridgeAttPt hα u' ⟨zero_le_one, le_rfl⟩).1) = _
  congr 1
  unfold handleToEuc4 sub25BInjParBBridgeAttPt boundaryS1ToD2
  congr 1
  apply Prod.ext
  · change u'.1 = (1 : ℝ) • rotAngle2D (θ₀ + e * 0) torusBaseE0
    rw [mul_zero, add_zero, one_smul]
    exact hrot
  · ext i; fin_cases i
    · change (0 : ℝ) = (0 : ℝ) * (Real.cos (θ + e * 0) / Real.cos θ)
      rw [zero_mul]
    · change -(8 * (1 : ℝ) * α) = Real.sin (θ + e * 0)
      rw [mul_one, mul_zero, add_zero, hsin]

/-- Every signed wall center at this exact B-partner offset belongs
to the Stage-1 thickening. -/
theorem cdxSolUltra_center_actualParB_mem_stage1
    (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    {hG : (S1.T k).stage.toThickened.genus = (S1.C k).g}
    (hpar : S1.isParTorus k (j.cast hG)) (θ₀ e : ℝ) :
    let l := S1.parTorusLabel k (j.cast hG) hpar
    let α := S1.parTorusAlpha k (j.cast hG) hpar
    let θ := Real.arcsin (-(8 * α))
    swCaseAAltRealWallChart Qv l θ θ₀ e (WithLp.toLp 2 ![1,0,0,0]) ∈
      (S1.T k).stage.toThickened.thickening := by
  intro l α θ
  obtain ⟨u,hu⟩ := cdxSolUltra_center_actualParB_mem_attachCore S1 k j hpar θ₀ e
  rw [← hu]
  exact (S1.T k).stage.toThickened.basisB_subset j ⟨_,rfl⟩

/-- The required literal signed wall equality at its central
parameter cannot hold on an actual final A-branch base when the
normal offset is that of the original Stage-1 B partner. -/
theorem cdxSolUltra_stage2_A_no_actualParB_center_patch
    {η_branch : ControlRadius} (S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (k y : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (jy : Fin (S1.T y).stage.toThickened.genus)
    {hG : (S1.T y).stage.toThickened.genus = (S1.C y).g}
    (hpar : S1.isParTorus y (jy.cast hG)) (θ₀ e : ℝ)
    {u : Euc 2} (hu : ‖u‖ < 1)
    (hp : ∀ j' : Fin (S2.GA k j).stage.toThickened.genus,
      punctureRadius (S2.GA k j).stage.toThickened.genus ≤
        ‖u - punctureCenter (S2.GA k j).stage.toThickened.genus j'‖) :
    let l := S1.parTorusLabel y (jy.cast hG) hpar
    let θ := Real.arcsin (-(8 * S1.parTorusAlpha y (jy.cast hG) hpar))
    (S2.GA k j).stage.baseMap (euc2ProdToEuc4 (u,0)) ≠
      swCaseAAltRealWallChart Qv l θ θ₀ e (WithLp.toLp 2 ![1,0,0,0]) := by
  intro l θ he
  exact cdxSolUltra_stage2_A_openBase_avoids_stage1 S1 S2 k y j hu hp
    ⟨0,mem_closedBall_self zero_le_one⟩
    (by rw [he]; exact cdxSolUltra_center_actualParB_mem_stage1 S1 y jy hpar θ₀ e)

/-- The same exclusion for B-branches, including B-side self-hits. -/
theorem cdxSolUltra_stage2_B_no_actualParB_center_patch
    {η_branch : ControlRadius} (S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (k y : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (jy : Fin (S1.T y).stage.toThickened.genus)
    {hG : (S1.T y).stage.toThickened.genus = (S1.C y).g}
    (hpar : S1.isParTorus y (jy.cast hG)) (θ₀ e : ℝ)
    {u : Euc 2} (hu : ‖u‖ < 1)
    (hp : ∀ j' : Fin (S2.GB k j).stage.toThickened.genus,
      punctureRadius (S2.GB k j).stage.toThickened.genus ≤
        ‖u - punctureCenter (S2.GB k j).stage.toThickened.genus j'‖) :
    let l := S1.parTorusLabel y (jy.cast hG) hpar
    let θ := Real.arcsin (-(8 * S1.parTorusAlpha y (jy.cast hG) hpar))
    (S2.GB k j).stage.baseMap (euc2ProdToEuc4 (u,0)) ≠
      swCaseAAltRealWallChart Qv l θ θ₀ e (WithLp.toLp 2 ![1,0,0,0]) := by
  intro l θ he
  exact cdxSolUltra_stage2_B_openBase_avoids_stage1 S1 S2 k y j hu hp
    ⟨0,mem_closedBall_self zero_le_one⟩
    (by rw [he]; exact cdxSolUltra_center_actualParB_mem_stage1 S1 y jy hpar θ₀ e)

end ActualHandoff

#print axioms cdxSolUltra_modelBase_open_avoids_own_attaching
#print axioms cdxSolUltra_modelBase_mem_branchBody
#print axioms cdxSolUltra_branchBase_open_avoids_seamStage
#print axioms cdxSolUltra_stage2_A_openBase_avoids_stage1
#print axioms cdxSolUltra_stage2_B_openBase_avoids_stage1
#print axioms cdxSolUltra_center_actualParB_mem_attachCore
#print axioms cdxSolUltra_center_actualParB_mem_stage1
#print axioms cdxSolUltra_stage2_A_no_actualParB_center_patch
#print axioms cdxSolUltra_stage2_B_no_actualParB_center_patch

end Poincare4DModern.Core
