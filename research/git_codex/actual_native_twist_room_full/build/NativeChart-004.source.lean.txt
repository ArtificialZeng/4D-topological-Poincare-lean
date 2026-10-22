import ProductChart
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTwistRoomFull
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ManifoldRelativeImmersion WholeWhitneyCollar ActualNativeTwistRoom
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r : ℝ} (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
  (a : NormalBall r) (n : ℝ → E2) (hn : ∀ t,n t≠0) (hs : ContDiff ℝ ∞ n)
  {γ : ℝ → CellBoundary 3} (R : SphereRoom γ)

def nativeChart : OpenPartialHomeomorph Four X :=
  ((productChart a n hn hs R).trans T.toHomeomorph.toOpenPartialHomeomorph).trans
    (openInclusion O ⟨T (a,R.chart (1/2,0))⟩)

theorem nativeChart_source (q : Four) :
    q∈(nativeChart O T a n hn hs R).source ↔ (q 0,q 1)∈R.chart.source ∧ ‖normalPoint a n q‖<r := by
  simpa [nativeChart,openInclusion] using productChart_source a n hn hs R q

theorem nativeChart_formula (q : Four) (hq : q∈(nativeChart O T a n hn hs R).source) :
    (q 0,q 1)∈R.chart.source ∧ ∃ z : NormalBall r,
      z.val=normalPoint a n q ∧ nativeChart O T a n hn hs R q=(T (z,R.chart (q 0,q 1))).val := by
  have hp : q∈(productChart a n hn hs R).source := by simpa [nativeChart,openInclusion] using hq
  obtain ⟨z,hz,hval⟩ := productChart_formula a n hn hs R q hp
  refine ⟨((nativeChart_source O T a n hn hs R q).mp hq).1,z,hz,?_⟩
  change (T (productChart a n hn hs R q)).val=_
  rw [hval]

theorem nativeChart_target_tube : (nativeChart O T a n hn hs R).target⊆O := by
  intro x hx
  have hy := hx.1
  simpa [openInclusion] using hy

theorem nativeChart_smooth :
    ContMDiffOn sourceModel JFour ∞ (nativeChart O T a n hn hs R) (nativeChart O T a n hn hs R).source := by
  have ht : ContMDiff NormalProductModel JFour ∞ (fun z : NormalSphereProduct r=>(T z).val) :=
    (contMDiff_subtype_val (I:=JFour) (U:=O)).comp T.contMDiff
  have htu : ContMDiffOn NormalProductModel JFour ∞ (fun z : NormalSphereProduct r=>(T z).val) Set.univ := ht.contMDiffOn
  have hc : ContMDiffOn sourceModel NormalProductModel ∞ (productChart a n hn hs R) (nativeChart O T a n hn hs R).source :=
    (productChart_smooth a n hn hs R).mono (by intro q hq; simpa [nativeChart,openInclusion] using hq)
  convert htu.comp hc (fun _ _=>Set.mem_univ _) using 1
  rfl

theorem nativeChart_inverse_smooth :
    ContMDiffOn JFour sourceModel ∞ (nativeChart O T a n hn hs R).symm (nativeChart O T a n hn hs R).target := by
  let C := productChart a n hn hs R
  let i := openInclusion O (Nonempty.intro (T (a,R.chart (1/2,0))))
  intro x hx
  have hxI : x∈i.target := hx.1
  have hxC : T.symm (i.symm x)∈C.target := hx.2.2
  have hi := (openInclusion_inverse_smooth JFour O _ x hxI).contMDiffAt (i.open_target.mem_nhds hxI)
  have ht := T.symm.contMDiff.contMDiffAt.comp x hi
  have hc := ((productChart_inverse_smooth a n hn hs R) _ hxC).contMDiffAt (C.open_target.mem_nhds hxC)
  exact (hc.comp x ht).contMDiffWithinAt
end Poincare4D.ActualNativeTwistRoomFull
