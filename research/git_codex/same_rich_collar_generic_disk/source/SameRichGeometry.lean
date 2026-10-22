import SameRichMain

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval Classical
namespace Poincare4D.SameRichCollarGenericDisk
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge ActualImmersionSelfPairs
open ActualFiniteTripleExclusion OriginalRawGenericWhitneyFilling
open NormalTubeParallelTransversality ActualWhitneyCircle ActualOpenEdgeWhitney
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}

variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set Plane}

/-- SAME beta: values plus native differential/range in BOTH source models. -/
def SameBetaOn (B : ProtectedGenericDisk W.collar F N) (g : Plane → X) (U : Set Plane) : Prop :=
  EqOn (B.beta ∘ planeCoordinates.symm) g (interior B.K ∩ U) ∧
  ∀ p∈interior B.K ∩ U,
    NativeComparison (B.beta ∘ planeCoordinates.symm) g p ∧
    NativeComparison B.beta (g ∘ planeCoordinates) (planeCoordinates.symm p)

theorem same_beta_on_open (B : ProtectedGenericDisk W.collar F N)
    {g : Plane → X} {U : Set Plane} (hU : IsOpen U) (heq : EqOn W.collar.map g U) :
    SameBetaOn B g U := by
  have h : ∀ p∈interior B.K ∩ U, B.beta (planeCoordinates.symm p)=g p :=
    fun p hp => (B.eq_open hp.1).trans (heq hp.2)
  refine ⟨h,?_⟩
  intro p hp
  constructor
  · apply nativeComparison_of_eventuallyEq
    filter_upwards [(isOpen_interior.inter hU).mem_nhds hp] with z hz
    exact h z hz
  · apply nativeComparison_of_eventuallyEq
    have hp' : planeCoordinates.symm p ∈ planeCoordinates⁻¹'(interior B.K ∩ U) := by
      simpa only [mem_preimage,planeCoordinates.apply_symm_apply] using hp
    filter_upwards [((isOpen_interior.inter hU).preimage planeCoordinates.continuous).mem_nhds hp'] with z hz
    simpa only [Function.comp_apply,planeCoordinates.symm_apply_apply] using h (planeCoordinates z) hz

theorem same_beta_zero (B : ProtectedGenericDisk W.collar F N) :
    SameBetaOn B (E.edges.F.C₀.map ∘ sourceCornerHomeoZero.symm) (zeroPatch E.edges.F.width) :=
  same_beta_on_open B ((corner_patches_open E.edges.F.width_small).1) (W.zero)

theorem same_beta_one (B : ProtectedGenericDisk W.collar F N) :
    SameBetaOn B (E.edges.F.C₁.map ∘ sourceCornerHomeoOne.symm) (onePatch E.edges.F.width) :=
  same_beta_on_open B ((corner_patches_open E.edges.F.width_small).2) (W.one)

theorem same_beta_lower (B : ProtectedGenericDisk W.collar F N) :
    SameBetaOn B (E.edges.lower.map ∘ lowerRibbonSource.symm) (lowerPatch E.edges.width E.edges.F.width) :=
  same_beta_on_open B ((edge_patches_open E.edges.width E.edges.F.width).1) (W.lower)

theorem same_beta_upper (B : ProtectedGenericDisk W.collar F N) :
    SameBetaOn B (E.edges.upper.map ∘ upperRibbonSource.symm) (upperPatch E.edges.width E.edges.F.width) :=
  same_beta_on_open B ((edge_patches_open E.edges.width E.edges.F.width).2) (W.upper)

theorem same_beta_lower_zero (B : ProtectedGenericDisk W.collar F N) :
    SameBetaOn B ((joinExtension E.edges.F.zeroLower (A.arcs.leftExtension 0)) ∘ lowerRibbonSource.symm) (lowerRibbonSource '' edgeZeroOpen E.edges.width E.edges.F.width) :=
  same_beta_on_open B (lowerRibbonSource.isOpenMap _ (edgeZeroOpen_isOpen _ _)) (W.lower_zero)

theorem same_beta_lower_middle (B : ProtectedGenericDisk W.collar F N) :
    SameBetaOn B ((extendOpen (normalRibbonStrip E.edges.F.P.width) (fun z=>(E.edges.F.P.map z).val) (A.arcs.leftExtension 0)) ∘ lowerRibbonSource.symm) (lowerRibbonSource '' edgeMiddleOpen E.edges.width E.edges.F.width) :=
  same_beta_on_open B (lowerRibbonSource.isOpenMap _ (edgeMiddleOpen_isOpen _ _)) (W.lower_middle)

theorem same_beta_lower_one (B : ProtectedGenericDisk W.collar F N) :
    SameBetaOn B ((joinExtension E.edges.F.oneLower (A.arcs.leftExtension 0)) ∘ lowerRibbonSource.symm) (lowerRibbonSource '' edgeOneOpen E.edges.width E.edges.F.width) :=
  same_beta_on_open B (lowerRibbonSource.isOpenMap _ (edgeOneOpen_isOpen _ _)) (W.lower_one)

theorem same_beta_upper_zero (B : ProtectedGenericDisk W.collar F N) :
    SameBetaOn B ((joinExtension E.edges.F.zeroUpper (A.arcs.leftExtension 0)) ∘ upperRibbonSource.symm) (upperRibbonSource '' edgeZeroOpen E.edges.width E.edges.F.width) :=
  same_beta_on_open B (upperRibbonSource.isOpenMap _ (edgeZeroOpen_isOpen _ _)) (W.upper_zero)

theorem same_beta_upper_middle (B : ProtectedGenericDisk W.collar F N) :
    SameBetaOn B ((extendOpen (normalRibbonStrip E.edges.F.V.width) (fun z=>(E.edges.F.V.map z).val) (A.arcs.leftExtension 0)) ∘ upperRibbonSource.symm) (upperRibbonSource '' edgeMiddleOpen E.edges.width E.edges.F.width) :=
  same_beta_on_open B (upperRibbonSource.isOpenMap _ (edgeMiddleOpen_isOpen _ _)) (W.upper_middle)

theorem same_beta_upper_one (B : ProtectedGenericDisk W.collar F N) :
    SameBetaOn B ((joinExtension E.edges.F.oneUpper (A.arcs.leftExtension 0)) ∘ upperRibbonSource.symm) (upperRibbonSource '' edgeOneOpen E.edges.width E.edges.F.width) :=
  same_beta_on_open B (upperRibbonSource.isOpenMap _ (edgeOneOpen_isOpen _ _)) (W.upper_one)

/-- Real continuous-linear coordinates preserve the image tangent plane. -/
theorem coordinate_derivative_range (c : Plane → X) (p : Plane)
    (hc : ContMDiffAt planeModel JFour ∞ c p) :
    (mfderiv IPlane JFour (c ∘ planeCoordinates) (planeCoordinates.symm p)).range =
      (mfderiv planeModel JFour c p).range := by
  have hpc := mfderiv_comp (planeCoordinates.symm p)
    (by simpa only [planeCoordinates.apply_symm_apply] using hc.mdifferentiableAt (by simp))
    planeCoordinates.mdifferentiableAt
  rw [planeCoordinates.apply_symm_apply,ContinuousLinearEquiv.mfderiv_eq] at hpc
  rw [hpc]
  ext w
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨planeCoordinates q,rfl⟩
  · rintro ⟨q,rfl⟩
    exact ⟨planeCoordinates.symm q,congrArg (mfderiv planeModel JFour c p)
      (planeCoordinates.apply_symm_apply q)⟩

/-- The inverse coordinate identification is also surjective on tangent spaces. -/
theorem beta_coordinate_range (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (p : Plane) :
    (mfderiv planeModel JFour (d ∘ planeCoordinates.symm) p).range =
      (mfderiv IPlane JFour d (planeCoordinates.symm p)).range := by
  rw [mfderiv_comp p (hd.mdifferentiableAt (by simp)) planeCoordinates.symm.mdifferentiableAt,
    ContinuousLinearEquiv.mfderiv_eq]
  ext w
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨planeCoordinates.symm q,rfl⟩
  · rintro ⟨q,rfl⟩
    exact ⟨planeCoordinates q,congrArg (mfderiv IPlane JFour d (planeCoordinates.symm p))
      (planeCoordinates.symm_apply_apply q)⟩

/-- Whole-frontier native range delivery, retaining explicit target transport. -/
theorem same_beta_native_range (B : ProtectedGenericDisk W.collar F N)
    {p : Plane} (hp : p∈frontier lens) :
    (mfderiv IPlane JFour B.beta (planeCoordinates.symm p)).range =
      (mfderiv planeModel JFour W.collar.map p).range.map
        (tangentSpaceCast JFour (W.collar.map p) (B.beta (planeCoordinates.symm p)) :
          TangentSpace JFour (W.collar.map p) →L[ℝ]
            TangentSpace JFour (B.beta (planeCoordinates.symm p))).toLinearMap :=
  (beta_coordinate_range B.beta B.smooth p).symm.trans
    (B.native_plane p (B.frontier_K hp)).2.2

/-- At equal basepoints the explicit transport acts as the identity on ranges. -/
theorem map_tangent_cast {x y : X} (h : x=y) (L : Submodule ℝ (TangentSpace JFour x)) :
    L.map (tangentSpaceCast JFour x y).toLinearMap = L := by
  subst y
  ext v
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact hw
  · intro hv
    exact ⟨v,hv,rfl⟩

/-- Final beta's actual lower/upper sheet lines and upper quotient normal
class. These are conclusions for native mfderiv IPlane of beta itself. -/
def FinalBoundaryGeometry (B : ProtectedGenericDisk W.collar F N) : Prop :=
      ∀ t ∈ Ioo (0:ℝ) 1,
        let DL := mfderiv IPlane JFour B.beta (planeCoordinates.symm (diam t))
        let PL := originalSheetTangent O T a (γL t)
        let DU := mfderiv IPlane JFour B.beta (planeCoordinates.symm (upper t))
        let PU := originalSheetTangent Q S b (γR t)
        (DL.range ⊓ PL = ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.leftExtension t 1)) ∧
        Module.finrank ℝ (PL.map DL.range.mkQ) = 1 ∧
        (DU.range ⊓ PU = ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.rightExtension t 1)) ∧
        Module.finrank ℝ (PU.map DU.range.mkQ) = 1 ∧
        (Submodule.Quotient.mk
          (tangentSpaceCast (𝓡∂ 4) (normalSlice Q S b (γR t)) (B.beta (planeCoordinates.symm (upper t)))
            (tubeCoordinateLift Q S b (γR t) (normalQuarterTurn (E.edges.F.V.normal t)))) :
            TangentSpace (𝓡∂ 4) (B.beta (planeCoordinates.symm (upper t))) ⧸ DU.range) ≠ 0

theorem same_beta_boundary_geometry (B : ProtectedGenericDisk W.collar F N)
    (hG : RichBoundaryGeometry W) : FinalBoundaryGeometry B := by
  intro t ht
  have hL : diam t∈frontier lens :=
    (CollarFillingInsertion.lens_frontier_iff (lensDiam ⟨t,le_of_lt ht.1,le_of_lt ht.2⟩)).mpr (Or.inl rfl)
  have hU : upper t∈frontier lens :=
    (CollarFillingInsertion.lens_frontier_iff (lensUpper ⟨t,le_of_lt ht.1,le_of_lt ht.2⟩)).mpr (Or.inr rfl)
  have hrL : (mfderiv IPlane JFour B.beta (planeCoordinates.symm (diam t))).range =
      (mfderiv planeModel JFour W.collar.map (diam t)).range :=
    (same_beta_native_range B hL).trans
      (map_tangent_cast (B.native_plane _ (B.frontier_K hL)).1.symm _)
  have hrU : (mfderiv IPlane JFour B.beta (planeCoordinates.symm (upper t))).range =
      (mfderiv planeModel JFour W.collar.map (upper t)).range :=
    (same_beta_native_range B hU).trans
      (map_tangent_cast (B.native_plane _ (B.frontier_K hU)).1.symm _)
  have transfer (RL RU : Submodule ℝ VFour)
      (hRL : RL=(mfderiv planeModel JFour W.collar.map (diam t)).range)
      (hRU : RU=(mfderiv planeModel JFour W.collar.map (upper t)).range) :
      (RL ⊓ (originalSheetTangent O T a (γL t)) = ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.leftExtension t 1)) ∧
        Module.finrank ℝ ((originalSheetTangent O T a (γL t)).map RL.mkQ) = 1 ∧
        (RU ⊓ (originalSheetTangent Q S b (γR t)) = ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.rightExtension t 1)) ∧
        Module.finrank ℝ ((originalSheetTangent Q S b (γR t)).map RU.mkQ) = 1 ∧
        (Submodule.Quotient.mk
          (tangentSpaceCast (𝓡∂ 4) (normalSlice Q S b (γR t)) (B.beta (planeCoordinates.symm (upper t)))
            (tubeCoordinateLift Q S b (γR t) (normalQuarterTurn (E.edges.F.V.normal t)))) :
            TangentSpace (𝓡∂ 4) (B.beta (planeCoordinates.symm (upper t))) ⧸ RU) ≠ 0 := by
    subst RL
    subst RU
    exact hG.2.2.2 t ht
  exact transfer _ _ hrL hrU

end Poincare4D.SameRichCollarGenericDisk
