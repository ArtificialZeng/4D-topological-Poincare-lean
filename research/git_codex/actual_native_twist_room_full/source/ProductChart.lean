import VariableFrame
import OpenInclusions
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTwistRoomFull
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualNativeTwistRoom
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

def normalOpen (r : ℝ) : Opens E2 := ⟨{z | ‖z‖<r},isOpen_lt continuous_norm continuous_const⟩
def ballInclusion {r : ℝ} (a : NormalBall r) : OpenPartialHomeomorph (NormalBall r) E2 :=
  openInclusion (normalOpen r) ⟨a⟩

def sphereProduct {γ : ℝ → CellBoundary 3} (R : SphereRoom γ) :
    OpenPartialHomeomorph (Plane × E2) (E2 × CellBoundary 3) :=
  (Homeomorph.prodComm Plane E2).toOpenPartialHomeomorph.trans ((OpenPartialHomeomorph.refl E2).prod R.chart)

def productChart {r : ℝ} (a : NormalBall r) (n : ℝ → E2) (hn : ∀ t,n t≠0) (hs : ContDiff ℝ ∞ n)
    {γ : ℝ → CellBoundary 3} (R : SphereRoom γ) : OpenPartialHomeomorph Four (NormalSphereProduct r) :=
  ((fullFrame a.val n hn hs).toOpenPartialHomeomorph.trans (sphereProduct R)).trans
    ((ballInclusion a).symm.prod (OpenPartialHomeomorph.refl (CellBoundary 3)))

theorem productChart_source {r : ℝ} (a : NormalBall r) (n : ℝ → E2) (hn : ∀ t,n t≠0) (hs : ContDiff ℝ ∞ n)
    {γ : ℝ → CellBoundary 3} (R : SphereRoom γ) (q : Four) :
    q∈(productChart a n hn hs R).source ↔ (q 0,q 1)∈R.chart.source ∧ ‖normalPoint a n q‖<r := by
  simp [productChart,sphereProduct,ballInclusion,openInclusion,normalOpen,fullFrame,
    frameHomeomorph,frameForward,fourCoordinatesCL,fourCoordinates,normalPoint,and_comm]

theorem productChart_formula {r : ℝ} (a : NormalBall r) (n : ℝ → E2) (hn : ∀ t,n t≠0) (hs : ContDiff ℝ ∞ n)
    {γ : ℝ → CellBoundary 3} (R : SphereRoom γ) (q : Four) (hq : q∈(productChart a n hn hs R).source) :
    ∃ z : NormalBall r, z.val=normalPoint a n q ∧ productChart a n hn hs R q=(z,R.chart (q 0,q 1)) := by
  have hh := (productChart_source a n hn hs R q).mp hq
  refine ⟨(ballInclusion a).symm (normalPoint a n q),?_,rfl⟩
  exact (ballInclusion a).right_inv (by simpa [ballInclusion,openInclusion,normalOpen] using hh.2)

theorem productChart_target {r : ℝ} (a : NormalBall r) (n : ℝ → E2) (hn : ∀ t,n t≠0) (hs : ContDiff ℝ ∞ n)
    {γ : ℝ → CellBoundary 3} (R : SphereRoom γ) (p : NormalSphereProduct r) :
    p∈(productChart a n hn hs R).target ↔ p.2∈R.chart.target := by
  simp [productChart,sphereProduct,ballInclusion,openInclusion]

theorem productChart_smooth {r : ℝ} (a : NormalBall r) (n : ℝ → E2) (hn : ∀ t,n t≠0) (hs : ContDiff ℝ ∞ n)
    {γ : ℝ → CellBoundary 3} (R : SphereRoom γ) :
    ContMDiffOn sourceModel NormalProductModel ∞ (productChart a n hn hs R) (productChart a n hn hs R).source := by
  have hnp : ContDiff ℝ ∞ (normalPoint a n) := by
    have hj := quarterTurn_smooth
    unfold normalPoint
    fun_prop
  have hi := openInclusion_inverse_smooth 𝓘(ℝ,E2) (normalOpen r) (Nonempty.intro a)
  have hb : ContMDiffOn sourceModel 𝓘(ℝ,E2) ∞ (fun q : Four=>(ballInclusion a).symm (normalPoint a n q))
      (productChart a n hn hs R).source := by
    apply hi.comp hnp.contMDiff.contMDiffOn
    intro q hq
    simpa [ballInclusion,openInclusion,normalOpen] using ((productChart_source a n hn hs R q).mp hq).2
  have htv : ContMDiff sourceModel planeModel ∞ (fun q : Four=>(q 0,q 1)) := (by fun_prop : ContDiff ℝ ∞ (fun q : Four=>(q 0,q 1))).contMDiff
  have hsp := R.smooth.comp htv.contMDiffOn (fun q hq=>((productChart_source a n hn hs R q).mp hq).1)
  exact hb.prodMk hsp

theorem productChart_inverse_smooth {r : ℝ} (a : NormalBall r) (n : ℝ → E2) (hn : ∀ t,n t≠0) (hs : ContDiff ℝ ∞ n)
    {γ : ℝ → CellBoundary 3} (R : SphereRoom γ) :
    ContMDiffOn NormalProductModel sourceModel ∞ (productChart a n hn hs R).symm (productChart a n hn hs R).target := by
  have hR : ContMDiffOn NormalProductModel planeModel ∞ (fun p : NormalSphereProduct r=>R.chart.symm p.2)
      (productChart a n hn hs R).target :=
    R.inverse_smooth.comp contMDiffOn_snd (fun p hp=>(productChart_target a n hn hs R p).mp hp)
  have hv : ContMDiff NormalProductModel 𝓘(ℝ,E2) ∞ (fun p : NormalSphereProduct r=>p.1.val) :=
    (contMDiff_subtype_val (I:=𝓘(ℝ,E2)) (U:=normalOpen r)).comp contMDiff_fst
  have hc := hR.prodMk_space hv.contMDiffOn
  have hf : ContMDiffOn 𝓘(ℝ,Plane × E2) sourceModel ∞ (fullFrame a.val n hn hs).symm Set.univ :=
    (fullFrame_inverse_smooth a.val n hn hs).contMDiff.contMDiffOn
  convert hf.comp hc (fun _ _=>Set.mem_univ _) using 1
  rfl
end Poincare4D.ActualNativeTwistRoomFull
