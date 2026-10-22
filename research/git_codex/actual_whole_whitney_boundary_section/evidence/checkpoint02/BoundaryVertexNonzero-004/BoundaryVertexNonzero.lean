import WholeBoundaryMain

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualWholeWhitneyBoundarySection
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualZeroCornerLowerDeterminant
open ActualZeroCornerSignConstancy ActualOneCornerLowerCoefficient
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open SameRichCollarGenericDisk ActualCollarImmersionBridge ActualTransverseSphereCornerChart
open PrescribedCornerNormalFrame PrescribedLocalCornerPatch
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}

/-- Rank of the ACTUAL prescribed mixed patch forces its two coordinate
velocities nonzero. This proves only nonvanishing; it supplies NO sign. -/
theorem actual_corner_velocities {p : X} {L R : ℝ → X}
    {src : WholeWhitneyCollar.Plane → WholeWhitneyCollar.Plane}
    (C : CornerPiece O T Q S a b p L R src)
    (hL : ContMDiff 𝓘(ℝ,ℝ) JFour ∞ L) (hR : ContMDiff 𝓘(ℝ,ℝ) JFour ∞ R) :
    (∀ t ∈ Ioo (-2*C.radius) (2*C.radius), firstCoordinateVelocity O T Q S a b C.chart L t ≠ 0) ∧
    (∀ t ∈ Ioo (-2*C.radius) (2*C.radius), secondCoordinateVelocity O T Q S a b C.chart R t ≠ 0) := by
  have hzero : (0:ℝ) ∈ Ioo (-2*C.radius) (2*C.radius) := by
    constructor <;> linarith [C.radius_pos]
  constructor
  · intro t ht hv
    have hz : (t,0) ∈ openSquare C.radius := ⟨ht,hzero⟩
    let EC := chartNormedDerivative O T Q S a b C.chart (C.map (t,0)) (C.patch.image_source (t,0) hz)
    have hd : mfderiv planeModel JFour C.map (t,0) (1,0)=0 := by
      apply EC.injective
      rw [map_zero]
      have hh := chartNormedDerivative_mfderiv_patch O T Q S a b C.chart L R hL hR C.map C.patch hz (1,0)
      change EC _ = _ at hh
      rw [hh]
      simp only [NormedSpace.fromTangentSpace,tangentSpaceCastModel,hv]
      simp
    have he := C.frame.injective_derivative (t,0) hz (hd.trans (map_zero _).symm)
    have hbad := congrArg (fun v : WholeWhitneyCollar.Plane => v.1) he
    norm_num at hbad
  · intro t ht hv
    have hz : (0,t) ∈ openSquare C.radius := ⟨hzero,ht⟩
    let EC := chartNormedDerivative O T Q S a b C.chart (C.map (0,t)) (C.patch.image_source (0,t) hz)
    have hd : mfderiv planeModel JFour C.map (0,t) (0,1)=0 := by
      apply EC.injective
      rw [map_zero]
      have hh := chartNormedDerivative_mfderiv_patch O T Q S a b C.chart L R hL hR C.map C.patch hz (0,1)
      change EC _ = _ at hh
      rw [hh]
      simp only [NormedSpace.fromTangentSpace,tangentSpaceCastModel,hv]
      simp
    have he := C.frame.injective_derivative (0,t) hz (hd.trans (map_zero _).symm)
    have hbad := congrArg (fun v : WholeWhitneyCollar.Plane => v.2) he
    norm_num at hbad

theorem actual_corner_column_one_ne_zero {p : X} {L R : ℝ → X}
    {src : WholeWhitneyCollar.Plane → WholeWhitneyCollar.Plane}
    (C : CornerPiece O T Q S a b p L R src)
    (hL : ContMDiff 𝓘(ℝ,ℝ) JFour ∞ L) (hR : ContMDiff 𝓘(ℝ,ℝ) JFour ∞ R)
    (z : ↥(openSquare C.radius)) :
    (Submodule.Quotient.mk (actualNormalVector O T Q S a b C.chart L R C.map C.patch z 1) :
      TangentSpace JFour (C.map z.val) ⧸ (mfderiv planeModel JFour C.map z.val).range) ≠ 0 := by
  have hv := actual_corner_velocities C hL hR
  obtain ⟨b,hb⟩ := RawIntervalCorner.exists_actual_normal_quotient_basis_local O T Q S a b
    C.chart L R hL hR hv.1 hv.2 C.map C.patch z
  rw [←hb]
  exact b.ne_zero 1

/-- Local smooth coordinates preserve the actual native tangent range. -/
theorem local_corner_source_range (e : WholeWhitneyCollar.Plane ≃ₜ WholeWhitneyCollar.Plane)
    (U : Set WholeWhitneyCollar.Plane) (hU : IsOpen U)
    (he : ContDiffOn ℝ ∞ (e : WholeWhitneyCollar.Plane → WholeWhitneyCollar.Plane) U)
    (hi : ContDiffOn ℝ ∞ (e.symm : WholeWhitneyCollar.Plane → WholeWhitneyCollar.Plane) (e '' U))
    (f : WholeWhitneyCollar.Plane → X) (z : WholeWhitneyCollar.Plane) (hz : z ∈ U)
    (hf : ContMDiffAt planeModel JFour ∞ f z) :
    (mfderiv planeModel JFour (f ∘ e.symm) (e z)).range =
      (mfderiv planeModel JFour f z).range := by
  have hN : IsOpen (e '' U) := e.isOpenMap _ hU
  have hz' : e z ∈ e '' U := ⟨z,hz,rfl⟩
  have hez := e.symm_apply_apply z
  have ha : MDifferentiableAt planeModel planeModel e z :=
    ((he.contMDiffOn z hz).contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp)
  have hb : MDifferentiableAt planeModel planeModel e.symm (e z) :=
    ((hi.contMDiffOn (e z) hz').contMDiffAt (hN.mem_nhds hz')).mdifferentiableAt (by simp)
  have hid : (e : WholeWhitneyCollar.Plane → WholeWhitneyCollar.Plane) ∘ e.symm=id := funext e.apply_symm_apply
  have hd := mfderiv_comp (e z) (by simpa only [hez] using ha) hb
  rw [hid,mfderiv_id,hez] at hd
  have hinj : Injective (mfderiv planeModel planeModel e.symm (e z)) := by
    intro v w hv
    have hh := congrArg (mfderiv planeModel planeModel e z) hv
    have hl : LeftInverse (mfderiv planeModel planeModel e z) (mfderiv planeModel planeModel e.symm (e z)) :=
      fun v => (DFunLike.congr_fun hd v).symm
    exact (hl v).symm.trans (hh.trans (hl w))
  have hsurj := LinearMap.surjective_of_injective
    (f := (mfderiv planeModel planeModel e.symm (e z)).toLinearMap) hinj
  rw [mfderiv_comp (e z) (by simpa only [hez] using hf.mdifferentiableAt (by simp)) hb,hez]
  ext v
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨(mfderiv planeModel planeModel e.symm (e z)) w,rfl⟩
  · rintro ⟨w,rfl⟩
    obtain ⟨q,hq⟩ := hsurj w
    exact ⟨q,congrArg (mfderiv planeModel JFour f z) hq⟩

variable {W : OpenWholeCollar O T Q S a b E}
  {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}

theorem beta_zero_corner_range (B : ProtectedGenericDisk W.collar F N) :
    (mfderiv IPlane JFour B.beta (planeCoordinates.symm (WholeWhitneyCollar.diam 0))).range =
      (mfderiv planeModel JFour E.edges.F.C₀.map (0,0)).range := by
  have hδ : 0 < E.edges.F.width/16 := div_pos E.edges.F.width_pos (by norm_num)
  have hδs : E.edges.F.width/16 ≤ 1/8 := by linarith [E.edges.F.width_small]
  have hz : ((0,0) : WholeWhitneyCollar.Plane) ∈ openSquare (E.edges.F.width/16) := by
    constructor <;> constructor <;> linarith
  have he : sourceCornerHomeoZero (0,0)=WholeWhitneyCollar.diam 0 := by
    rw [sourceCornerHomeoZero_eq hδs hz]
    simp [cornerSourceZero,WholeWhitneyCollar.diam]
  have hp : WholeWhitneyCollar.diam 0 ∈ zeroPatch E.edges.F.width :=
    ⟨(0,0),hz,by simp [cornerSourceZero,WholeWhitneyCollar.diam]⟩
  have hd := mfderiv_eq_of_open_eqOn (corner_patches_open E.edges.F.width_small).1 W.zero hp
  have hs := zero_source_smooth hδs
  have hzr : ((0,0) : WholeWhitneyCollar.Plane) ∈ openSquare E.edges.F.C₀.radius := by
    constructor <;> constructor <;> linarith [E.edges.F.C₀.radius_pos]
  have hlocal := local_corner_source_range sourceCornerHomeoZero _ (isOpen_Ioo.prod isOpen_Ioo)
    hs.1 hs.2 E.edges.F.C₀.map (0,0) hz
    ((E.edges.F.C₀.patch.smooth_open (0,0) hzr).contMDiffAt
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hzr))
  rw [he] at hlocal
  exact (beta_frontier_range B (lowerFrontier 0).property).trans
    ((congrArg (fun D => D.range) hd).trans hlocal)

theorem beta_zero_vertex_nonzero (B : ProtectedGenericDisk W.collar F N) :
    (Submodule.Quotient.mk (tangentSpaceCast JFour
      (E.edges.F.C₀.map (cornerAxis false (cornerOrigin E)))
      (B.beta (planeCoordinates.symm (WholeWhitneyCollar.diam 0)))
      (zeroCornerNative E false (cornerOrigin E))) :
      DiskNormalQuotient B.beta (planeCoordinates.symm (WholeWhitneyCollar.diam 0))) ≠ 0 := by
  apply quotient_nonzero_transfer (beta_zero_corner_range B)
  have hh := actual_corner_column_one_ne_zero E.edges.F.C₀
    A.arcs.left_smooth A.arcs.right_smooth
    ⟨cornerAxis false (cornerOrigin E),zero_axis_mem E false (cornerOrigin E)⟩
  convert hh using 1 <;> rfl

theorem beta_one_corner_range (B : ProtectedGenericDisk W.collar F N) :
    (mfderiv IPlane JFour B.beta (planeCoordinates.symm (WholeWhitneyCollar.diam 1))).range =
      (mfderiv planeModel JFour E.edges.F.C₁.map (0,0)).range := by
  have hδ : 0 < E.edges.F.width/16 := div_pos E.edges.F.width_pos (by norm_num)
  have hδs : E.edges.F.width/16 ≤ 1/8 := by linarith [E.edges.F.width_small]
  have hz : ((0,0) : WholeWhitneyCollar.Plane) ∈ openSquare (E.edges.F.width/16) := by
    constructor <;> constructor <;> linarith
  have he : sourceCornerHomeoOne (0,0)=WholeWhitneyCollar.diam 1 := by
    rw [sourceCornerHomeoOne_eq hδs hz]
    simp [cornerSourceOne,WholeWhitneyCollar.diam]
  have hp : WholeWhitneyCollar.diam 1 ∈ onePatch E.edges.F.width :=
    ⟨(0,0),hz,by simp [cornerSourceOne,WholeWhitneyCollar.diam]⟩
  have hd := mfderiv_eq_of_open_eqOn (corner_patches_open E.edges.F.width_small).2 W.one hp
  have hs := one_source_smooth hδs
  have hzr : ((0,0) : WholeWhitneyCollar.Plane) ∈ openSquare E.edges.F.C₁.radius := by
    constructor <;> constructor <;> linarith [E.edges.F.C₁.radius_pos]
  have hlocal := local_corner_source_range sourceCornerHomeoOne _ (isOpen_Ioo.prod isOpen_Ioo)
    hs.1 hs.2 E.edges.F.C₁.map (0,0) hz
    ((E.edges.F.C₁.patch.smooth_open (0,0) hzr).contMDiffAt
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hzr))
  rw [he] at hlocal
  exact (beta_frontier_range B (lowerFrontier 1).property).trans
    ((congrArg (fun D => D.range) hd).trans hlocal)

theorem beta_one_vertex_nonzero (B : ProtectedGenericDisk W.collar F N) :
    (Submodule.Quotient.mk (tangentSpaceCast JFour
      (E.edges.F.C₁.map (cornerAxis false (cornerOrigin E)))
      (B.beta (planeCoordinates.symm (WholeWhitneyCollar.diam 1)))
      (oneCornerNative E false (cornerOrigin E))) :
      DiskNormalQuotient B.beta (planeCoordinates.symm (WholeWhitneyCollar.diam 1))) ≠ 0 := by
  apply quotient_nonzero_transfer (beta_one_corner_range B)
  have hh := actual_corner_column_one_ne_zero E.edges.F.C₁
    (A.arcs.left_smooth.comp (contMDiff_const.sub contMDiff_id))
    (A.arcs.right_smooth.comp (contMDiff_const.sub contMDiff_id))
    ⟨cornerAxis false (cornerOrigin E),one_axis_mem E false (cornerOrigin E)⟩
  convert hh using 1 <;> rfl

end Poincare4D.ActualWholeWhitneyBoundarySection
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.actual_corner_column_one_ne_zero
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.local_corner_source_range
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.beta_zero_vertex_nonzero
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.beta_one_vertex_nonzero
