import ChildCoreBlock
import ThirdCoreNativeTransverse

/-! # CL-ACTUAL-CHILD-CORE-NATIVE-GERMS: the proof

At an interior point `x` of the original child core disk of `w`, `exists_blockSrc` picks a CP3 block chart `i` of
the child block whose source contains `(x, 0)`. Within the SAME `ieFamily` of the parent `v = (T.children 1 w).1`,
that chart is the family member
`childChartIndex w i = Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ⟨⟨w, rfl⟩, i⟩))))` (`FIndex → SIndex → LIndex →
OSIndex`). Its value is literally `blockIn T 2 w (blockMap (T.sign 2 w) i p)`.

- **The germ.** `φ = lChartDiffeo (ieFamily T v) (childChartIndex w i)` is a genuine `PartialDiffeomorph` of the
  native manifold, with source `blockSrc i`. The representative is `g y = φ (y, 0)`.
- **Smoothness.** `φ` is smooth on its open source, and `y ↦ (y, 0)` is smooth.
- **Rank.** `mfderiv g x = mfderiv φ (x, 0) ∘ (id, 0)`. The first factor is injective by root's
  `chart_derivative_injective`, because `φ.symm ∘ φ = id` near the point; the second is injective.
- **Germ equality.** On the open set `{y | (y, 0) ∈ blockSrc i}`, `core_blockChart` gives
  `blockMap … (y, 0) = coreDisk y`. So `g y` equals the LITERAL `truncC3Map T w (Sum.inl y)` (`truncC3Map_inl`).

The kink double points, both branches through them, and the port transition circles are all covered
(`ChildCoreBlock`). -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
namespace Poincare4D.ActualChildCoreNativeGerms
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open GlobalSelfPlumbing (Plane Ambient)
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open FiniteKinkPorts (Label)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)
open ThreeStageSmoothAtlas (blockSrc blockMap lChartDiffeo lChartedSpace lIsManifold)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily fVal FIndex)

/-- The child CP3 block chart `i` of `w`, as a member of the parent's `ieFamily`. -/
def childChartIndex (T : LevelTree) (w : Vertex T 2) (i : Option (Label (T.kinkCount 2 w))) :
    FIndex T (T.children 1 w).1 :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ⟨⟨w, rfl⟩, i⟩))))

/-- Its value is literally the child block chart. -/
theorem childChart_val (T : LevelTree) (w : Vertex T 2) (i : Option (Label (T.kinkCount 2 w))) (p : Ambient)
    (hp : p ∈ blockSrc i) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    fVal T (T.children 1 w).1 ((lChartDiffeo (ieFamily T (T.children 1 w).1) (childChartIndex T w i)).toPartialEquiv p) =
      blockIn T 2 w (blockMap (T.sign 2 w) i ⟨p, hp⟩).val := by
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  rw [ThreeStageSmoothAtlas.lChartDiffeo_apply (ieFamily T (T.children 1 w).1) (childChartIndex T w i) p hp]
  rfl

/-- **The frozen target holds.** -/
theorem childCoreNativeGermTarget_holds : childCoreNativeGermTarget := by
  intro T _hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  intro x hx
  obtain ⟨i, hi⟩ := exists_blockSrc hx
  let φ := lChartDiffeo (ieFamily T (T.children 1 w).1) (childChartIndex T w i)
  have hsrc : φ.source = blockSrc i :=
    ThreeStageSmoothAtlas.lChartDiffeo_source (ieFamily T (T.children 1 w).1) (childChartIndex T w i)
  let ι : ℂ → Ambient := fun y => (y, 0)
  have hι : ContDiff ℝ ∞ ι := contDiff_id.prodMk contDiff_const
  have hx0 : ι x ∈ φ.source := by rw [hsrc]; exact hi
  have hφ : ContMDiffAt ICoord JFour ∞ φ.toPartialEquiv (ι x) :=
    φ.contMDiffOn_toFun.contMDiffAt (φ.open_source.mem_nhds hx0)
  have hιm : ContMDiffAt IPlane ICoord ∞ ι x := hι.contMDiff.contMDiffAt
  refine ⟨φ.toPartialEquiv ∘ ι, hφ.comp x hιm, ?_, ?_⟩
  · -- rank: the actual chart derivative after the injective inclusion `(id, 0)`
    rw [mfderiv_comp x (hφ.mdifferentiableAt (by simp)) (hιm.mdifferentiableAt (by simp))]
    refine (ActualThirdCoreTrack.chart_derivative_injective φ hx0).comp ?_
    rw [mfderiv_eq_fderiv]
    have hd : fderiv ℝ ι x = (ContinuousLinearMap.id ℝ ℂ).prod 0 :=
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (0 : ℂ) x)).fderiv
    rw [hd]
    intro a b hab
    exact congrArg Prod.fst hab
  · -- the actual open germ: the literal original core
    have hopen : IsOpen (ι ⁻¹' φ.source) := φ.open_source.preimage hι.continuous
    filter_upwards [hopen.mem_nhds hx0] with y hy
    change ι y ∈ φ.source at hy
    rw [hsrc] at hy
    refine ⟨(norm_lt_of_blockSrc hy).le, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change fVal T (T.children 1 w).1 (φ.toPartialEquiv (ι y)) =
      fVal T (T.children 1 w).1 (ActualTruncatedThirdCoreIncidence.truncC3Map T w (Sum.inl _))
    rw [childChart_val T w i (ι y) hy, ActualTruncatedThirdCoreIncidence.truncC3Map_inl]
    exact congrArg (blockIn T 2 w) (core_blockChart (T.sign 2 w) i y hy _)

/-- The frozen literal raw consumer, applied to the real producer. -/
theorem childCoreNativeGerm_exact : childCoreNativeGermTarget :=
  childCoreNativeGermExactRaw childCoreNativeGermTarget_holds

end Poincare4D.ActualChildCoreNativeGerms
#print axioms Poincare4D.ActualChildCoreNativeGerms.childCoreNativeGermTarget_holds
