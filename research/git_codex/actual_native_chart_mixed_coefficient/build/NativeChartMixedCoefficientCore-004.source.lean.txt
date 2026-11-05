import NativeChartMixedCoefficientLiteral
import NativeChartMixedCoefficientFrames

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualNativeChartMixedCoefficient
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualCompressionCapSign ActualCompressionHemisphereRank ActualCompressionCapPairing

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]

/-- Physical equality alone identifies the true chart derivative on one fiber.
No preferred-chart compatibility or continuity of chosen frames is assumed. -/
theorem chart_tangentTransport (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    {a b : X} (h : a=b) :
    (mfderiv JFour ICoord c b).comp
      (ActualImmersionSelfPairs.tangentTransport h).toContinuousLinearMap =
      mfderiv JFour ICoord c a := by
  subst b
  rfl

theorem nativeChartPlaneSecond_eq_first
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (f g : ℂ → X) (x y : ℂ) (h : f x=g y) :
    nativeChartPlaneSecond c f g x y h=nativeChartPlaneFirst c g y := by
  apply ContinuousLinearMap.ext
  intro v
  change mfderiv JFour ICoord c (f x)
      (ActualImmersionSelfPairs.tangentTransport h.symm (mfderiv IPlane JFour g y v))=
    mfderiv JFour ICoord c (g y) (mfderiv IPlane JFour g y v)
  exact congrArg (fun L=>L (mfderiv IPlane JFour g y v))
    (chart_tangentTransport c h.symm)

/-- The actual local partial-chart chain rule yields the ordinary written
Fréchet derivative; smoothness is needed only at the actual chart source hit. -/
theorem nativeChartPlaneFirst_eq_fderiv
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (f : ℂ → X) (hf : ContMDiff IPlane JFour ∞ f) (x : ℂ)
    (hc : f x∈c.source) :
    nativeChartPlaneFirst c f x=fderiv ℝ (fun z=>c (f z)) x := by
  have hdc := (c.contMDiffOn.contMDiffAt (c.open_source.mem_nhds hc)).mdifferentiableAt
    (by simp)
  have hd := mfderiv_comp x hdc (hf.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hd
  exact hd.symm

/-- Direct second-sheet written derivative, with the actual physical equality. -/
theorem nativeChartPlaneSecond_eq_fderiv
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (f g : ℂ → X) (hg : ContMDiff IPlane JFour ∞ g)
    (x y : ℂ) (h : f x=g y) (hc : f x∈c.source) :
    nativeChartPlaneSecond c f g x y h=fderiv ℝ (fun z=>c (g z)) y := by
  rw [nativeChartPlaneSecond_eq_first,nativeChartPlaneFirst_eq_fderiv c g hg y (h ▸ hc)]

theorem nativeChartPlaneCoefficient_eq_written
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (f g : ℂ → X) (hf : ContMDiff IPlane JFour ∞ f)
    (hg : ContMDiff IPlane JFour ∞ g) (x y : ℂ) (h : f x=g y)
    (hc : f x∈c.source) :
    nativeChartPlaneCoefficient c f g x y h =
      ActualIntersectionSign.localSign
        (complexSheetMatrix (fderiv ℝ (fun z=>c (f z)) x))
        (complexSheetMatrix (fderiv ℝ (fun z=>c (g z)) y)) := by
  unfold nativeChartPlaneCoefficient
  rw [nativeChartPlaneSecond_eq_first,nativeChartPlaneFirst_eq_fderiv c f hf x hc,
    nativeChartPlaneFirst_eq_fderiv c g hg y (h ▸ hc)]

/-- The true source germ supplies the native cap chain rule before taking
any real columns or scalar signs. -/
theorem nativeChartSphereFirst_cap_germ [IsManifold JFour ∞ X]
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (f : ℂ → X) (hf : ContMDiff IPlane JFour ∞ f)
    (S : CellBoundary 3 → X) (p : CellBoundary 3)
    (hGerm : S =ᶠ[𝓝 p] f ∘ CompressionSphere.capCoord) :
    nativeChartSphereFirst c S p=
      (nativeChartPlaneFirst c f (CompressionSphere.capCoord p)).comp
        (mfderiv SphereModel IPlane CompressionSphere.capCoord p) := by
  have hp : S p=f (CompressionSphere.capCoord p) := hGerm.eq_of_nhds
  apply ContinuousLinearMap.ext
  intro v
  change mfderiv JFour ICoord c (S p) (mfderiv SphereModel JFour S p v)=
    mfderiv JFour ICoord c (f (CompressionSphere.capCoord p))
      (mfderiv IPlane JFour f (CompressionSphere.capCoord p)
        (mfderiv SphereModel IPlane CompressionSphere.capCoord p v))
  rw [cap_germ_derivative S f hf p hGerm,hp]
  rfl

theorem nativeChartSphereSecond_eq_plane
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (S : CellBoundary 3 → X) (f g : ℂ → X) (p : CellBoundary 3) (y : ℂ)
    (h : f (CompressionSphere.capCoord p)=g y) (hS : S p=g y) :
    nativeChartSphereSecond c S g p y hS=
      nativeChartPlaneSecond c f g (CompressionSphere.capCoord p) y h := by
  apply ContinuousLinearMap.ext
  intro v
  exact (congrArg (fun L=>L (mfderiv IPlane JFour g y v))
    (chart_tangentTransport c hS.symm)).trans
    (congrArg (fun L=>L (mfderiv IPlane JFour g y v))
      (chart_tangentTransport c h.symm)).symm

/-- Real linearity in the literal four fixed chart coordinates. -/
theorem complexPairCoordinates_add_smul (a b : ℝ) (z w : ℂ × ℂ) (i : Fin 4) :
    complexPairCoordinates (a • z+b • w) i=
      a*complexPairCoordinates z i+b*complexPairCoordinates w i := by
  fin_cases i <;> simp [complexPairCoordinates]

/-- The two complex source columns in any actual cap-coordinate frame. -/
def complexVectorFrame (L : ℂ →L[ℝ] (ℂ × ℂ)) (z w : ℂ) :
    ActualIntersectionSign.SheetMatrix :=
  Matrix.of fun i j=>complexPairCoordinates (L (if j=0 then z else w)) i

theorem complexVectorFrame_eq_mul (L : ℂ →L[ℝ] (ℂ × ℂ)) (z w : ℂ) :
    complexVectorFrame L z w=complexSheetMatrix L *
      (!![z.re,w.re;z.im,w.im] : ActualIntersectionSign.SourceMatrix) := by
  have hz : L z=z.re • L 1+z.im • L Complex.I := by
    have he : z=z.re • (1:ℂ)+z.im • Complex.I := by apply Complex.ext <;> simp
    calc L z=L (z.re • (1:ℂ)+z.im • Complex.I) := congrArg L he
         _=z.re • L 1+z.im • L Complex.I := by simp only [map_add,map_smul]
  have hw : L w=w.re • L 1+w.im • L Complex.I := by
    have he : w=w.re • (1:ℂ)+w.im • Complex.I := by apply Complex.ext <;> simp
    calc L w=L (w.re • (1:ℂ)+w.im • Complex.I) := congrArg L he
         _=w.re • L 1+w.im • L Complex.I := by simp only [map_add,map_smul]
  ext i j
  fin_cases j <;>
    simp [complexVectorFrame,complexSheetMatrix,Matrix.mul_apply,Fin.sum_univ_two,hz,hw,
      complexPairCoordinates_add_smul] <;> ring

/-- The source germ, true native chain rule, same-physical fiber transport,
and the outward orientation of ANY positive source frame determine the sign. -/
theorem nativeChartSphereFrameCoefficient_cap [IsManifold JFour ∞ X]
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (f g : ℂ → X) (hf : ContMDiff IPlane JFour ∞ f)
    (S : CellBoundary 3 → X) (p : CellBoundary 3) (y : ℂ)
    (hdeep : CompressionSphere.sh p < -(1/2:ℝ) ∨ (1/2:ℝ)<CompressionSphere.sh p)
    (hGerm : S =ᶠ[𝓝 p] f ∘ CompressionSphere.capCoord)
    (h : f (CompressionSphere.capCoord p)=g y) (hS : S p=g y)
    (u w : EuclideanSpace ℝ (Fin 2)) (hpositive : positiveFrame p u w) :
    nativeChartSphereFrameCoefficient c S g p y hS u w=
      (if CompressionSphere.sh p<0 then (-1:ℤ) else 1) *
        nativeChartPlaneCoefficient c f g (CompressionSphere.capCoord p) y h := by
  have hp : CompressionSphere.sh p≠0 := by rcases hdeep with hl|hu <;> linarith
  have hsign := capCoordinateFrame_det_sign p hp u w hpositive
  have hm : (Matrix.of fun i j=>complexPairCoordinates
      (nativeChartSphereFirst c S p (if j=0 then u else w)) i)=
      complexSheetMatrix (nativeChartPlaneFirst c f (CompressionSphere.capCoord p)) *
        complexCoordinateFrame (mfderiv SphereModel IPlane CompressionSphere.capCoord p) u w := by
    rw [nativeChartSphereFirst_cap_germ c f hf S p hGerm]
    calc
      _=complexVectorFrame (nativeChartPlaneFirst c f (CompressionSphere.capCoord p))
          (mfderiv SphereModel IPlane CompressionSphere.capCoord p u)
          (mfderiv SphereModel IPlane CompressionSphere.capCoord p w) := by
        ext i j
        fin_cases j <;> rfl
      _=_ := complexVectorFrame_eq_mul
        (nativeChartPlaneFirst c f (CompressionSphere.capCoord p))
        (mfderiv SphereModel IPlane CompressionSphere.capCoord p u)
        (mfderiv SphereModel IPlane CompressionSphere.capCoord p w)
  unfold nativeChartSphereFrameCoefficient
  rw [hm,nativeChartSphereSecond_eq_plane c S f g p y h hS]
  by_cases hn : CompressionSphere.sh p<0
  · rw [ite_eq_left hn]
    have ht := ActualIntersectionSign.localSign_first_reversing
      (complexSheetMatrix (nativeChartPlaneFirst c f (CompressionSphere.capCoord p)))
      (complexSheetMatrix (nativeChartPlaneSecond c f g (CompressionSphere.capCoord p) y h))
      (complexCoordinateFrame (mfderiv SphereModel IPlane CompressionSphere.capCoord p) u w)
      1 (hsign.1 hn) (by simp)
    simpa only [Matrix.mul_one,nativeChartPlaneCoefficient,neg_one_mul] using ht
  · rw [ite_eq_right hn]
    have hpos : 0<CompressionSphere.sh p := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hp)
    have ht := ActualIntersectionSign.localSign_sources_pos
      (complexSheetMatrix (nativeChartPlaneFirst c f (CompressionSphere.capCoord p)))
      (complexSheetMatrix (nativeChartPlaneSecond c f g (CompressionSphere.capCoord p) y h))
      (complexCoordinateFrame (mfderiv SphereModel IPlane CompressionSphere.capCoord p) u w)
      1 (hsign.2 hpos) (by simp)
    simpa only [Matrix.mul_one,nativeChartPlaneCoefficient,one_mul] using ht

/-- Both frozen native dictionary clauses are actually supplied. -/
theorem nativeChartMixedCoefficientTarget_holds : nativeChartMixedCoefficientTarget := by
  constructor
  · intro X _ _ _ _ c f g hf hg x y h hc
    exact nativeChartPlaneCoefficient_eq_written c f g hf hg x y h hc
  · intro X _ _ _ _ c f g hf _hg S p y hdeep hGerm h hS _hc u w hpositive
    exact nativeChartSphereFrameCoefficient_cap c f g hf S p y hdeep hGerm h hS u w hpositive

end Poincare4D.ActualNativeChartMixedCoefficient
#print axioms Poincare4D.ActualNativeChartMixedCoefficient.nativeChartMixedCoefficientTarget_holds
