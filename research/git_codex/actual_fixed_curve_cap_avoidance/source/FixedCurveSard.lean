import FixedCurveCapTarget
import CurveDifferenceSard
import CompactParameterTube

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFixedCurveCapAvoidance
open ManifoldRelativeImmersion ManifoldRelativeCompletion CoreReembedding.WhitneyGeneralPosition
open ActualProtectedCurveAvoidance FiniteNativePatchFamily

def FixedCurveFreeOn {X:Type} (d:ℂ→X) (c:ℝ→X) (L:Set CurvePair) : Prop :=
  ∀q∈L,c q.1≠d q.2

def fixedCurveDifference {X:Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (e:PartialDiffeomorph JFour ICoord X Ambient ∞) (d:ℂ→X) (c:ℝ→X) (q:CurvePair):Ambient :=
  e (c q.1)-e (d q.2)

/-- Genuine real3-to-real4 Sard. The first curve is a fixed map into X;
it is neither a source curve nor composed with the movable cap. -/
theorem exists_small_avoiding_fixed_curve_difference
    {X:Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (e:PartialDiffeomorph JFour ICoord X Ambient ∞)
    (d:ℂ→X) (hd:ContMDiff IPlane JFour ∞ d)
    (c:ℝ→X) (hc:ContMDiff 𝓘(ℝ,ℝ) JFour ∞ c)
    (W:Set CurvePair) (hW:IsOpen W)
    (hchart:∀q∈W,c q.1∈e.source ∧ d q.2∈e.source)
    (ε:ℝ) (hε:0<ε):
    ∃p:Ambient,‖p‖<ε ∧ ∀q∈W,fixedCurveDifference e d c q≠p := by
  have hl:ContMDiff ICurvePair JFour ∞ (fun q:CurvePair=>c q.1):=
    hc.comp contDiff_fst.contMDiff
  have hr:ContMDiff ICurvePair IPlane ∞ (fun q:CurvePair=>q.2):=contDiff_snd.contMDiff
  have hA:ContDiffOn ℝ ∞ (fun q:CurvePair=>e (c q.1)) W:=
    (e.contMDiffOn.comp hl.contMDiffOn (fun q hq=>(hchart q hq).1)).contDiffOn
  have hB:ContDiffOn ℝ ∞ (fun q:CurvePair=>e (d q.2)) W:=
    (e.contMDiffOn.comp (hd.comp hr).contMDiffOn (fun q hq=>(hchart q hq).2)).contDiffOn
  have hH:ContDiffOn ℝ ∞ (fixedCurveDifference e d c) W:=hA.sub hB
  obtain ⟨p,hp,hreg⟩:=DifferentialGeometry.Manifold.exists_norm_lt_regular_value_on_partialDiffeomorph
    curvePairIdentityChart hH.contMDiffOn hW hε
  refine ⟨p,hp,?_⟩
  intro q hq heq
  exact curve_pair_linear_not_surjective (mfderiv ICurvePair ICoord (fixedCurveDifference e d c) q)
    (hreg q ⟨hq,mem_univ _⟩ heq)

/-- Compact already-avoided fixed images remain avoided for small parameters.
Only the cap varies; the original curve c is kept literally fixed. -/
theorem exists_open_fixed_curve_free_parameter_tube
    {P X:Type} [TopologicalSpace P] [Zero P] [TopologicalSpace X] [T2Space X]
    (f:P→ℂ→X) (c:ℝ→X) (hc:Continuous c)
    (L:Set CurvePair) (hL:IsCompact L)
    (hf:∀q∈L,ContinuousAt (uncurry f) (0,q.2)) (hfree:FixedCurveFreeOn (f 0) c L):
    ∃V:Set P,IsOpen V ∧ 0∈V ∧ ∀v∈V,FixedCurveFreeOn (f v) c L := by
  let D:Set (X×X):={p | p.1=p.2}
  have hD:IsClosed D:=isClosed_eq continuous_fst continuous_snd
  let F:P×CurvePair→X×X:=fun p=>(c p.2.1,f p.1 p.2.2)
  have hFc:∀q∈L,ContinuousAt F (0,q):=by
    intro q hq
    have ha:ContinuousAt (fun p:P×CurvePair=>c p.2.1) (0,q):=
      hc.continuousAt.comp continuousAt_snd.fst
    have hb:ContinuousAt (fun p:P×CurvePair=>f p.1 p.2.2) (0,q):=
      ContinuousAt.comp_of_eq (g:=uncurry f) (f:=fun p:P×CurvePair=>(p.1,p.2.2))
        (hf q hq) (continuousAt_fst.prodMk continuousAt_snd.snd) rfl
    exact ha.prodMk hb
  obtain ⟨V,hVo,h0V,hV⟩:=compact_parameter_open_tube F L hL Dᶜ hD.isOpen_compl hFc
    (fun q hq=>hfree q hq)
  exact ⟨V,hVo,h0V,fun v hv q hq=>hV v hv q hq⟩
end Poincare4D.ActualFixedCurveCapAvoidance
