import SameRichTarget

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

/-- Neighborhood equality gives the actual differential and range, with
explicit basepoint transport. No differentiability premise is required here. -/
theorem nativeComparison_of_eventuallyEq
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : V → X} {p : V} (h : f =ᶠ[𝓝 p] g) : NativeComparison f g p := by
  refine ⟨h.eq_of_nhds,h.mfderiv_eq,?_⟩
  rw [h.mfderiv_eq]
  ext v
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨mfderiv 𝓘(ℝ,V) JFour g p w,⟨w,rfl⟩,rfl⟩
  · rintro ⟨w,⟨u,rfl⟩,rfl⟩
    exact ⟨u,rfl⟩

/-- Both coordinate versions use an OPEN neighborhood, rather than only
pointwise agreement on the frontier. -/
theorem native_comparisons_on_protected_open
    {d : ℂ → X} {c : Plane → X} {K : Set Plane}
    (heq : ∀ z∈K, d (planeCoordinates.symm z)=c z) :
    (∀ p∈interior K, NativeComparison (d ∘ planeCoordinates.symm) c p) ∧
    (∀ p∈interior K,
      NativeComparison d (c ∘ planeCoordinates) (planeCoordinates.symm p)) := by
  constructor
  · intro p hp
    apply nativeComparison_of_eventuallyEq
    filter_upwards [isOpen_interior.mem_nhds hp] with z hz
    exact heq z (interior_subset hz)
  · intro p hp
    apply nativeComparison_of_eventuallyEq
    have hp' : planeCoordinates.symm p ∈ planeCoordinates⁻¹'interior K := by
      simpa only [mem_preimage,planeCoordinates.apply_symm_apply] using hp
    filter_upwards [(isOpen_interior.preimage planeCoordinates.continuous).mem_nhds hp'] with z hz
    simpa only [Function.comp_apply,planeCoordinates.symm_apply_apply] using
      heq (planeCoordinates z) (interior_subset hz)

/-- A genuine relative replacement is appended to the existing original Lens
homotopy. The SAME compact carrier is fixed throughout, including its interior. -/
theorem append_protected_replacement (d γ : ℂ → X)
    (hd : ContMDiff IPlane JFour ∞ d) (hγ : ContMDiff IPlane JFour ∞ γ)
    (F : C(Lens,X)) (c : Plane → X) (K : Set Plane)
    (hdC : ∀ z∈K, d (planeCoordinates.symm z)=c z)
    (H : C(unitInterval×Lens,X))
    (hHend : ∀ z : Lens, H (0,z)=F z ∧ H (1,z)=d (planeCoordinates.symm z.val))
    (hHfix : ∀ t (z : Lens), z.val∈interior K → H (t,z)=F z)
    (hrep : RelativeReplacement d γ
      ((planeCoordinates⁻¹'interior lens) \ (planeCoordinates⁻¹'K))) :
    (∀ z∈K, γ (planeCoordinates.symm z)=c z) ∧
    ∃ H' : C(unitInterval×Lens,X),
      (∀ z : Lens, H' (0,z)=F z ∧ H' (1,z)=γ (planeCoordinates.symm z.val)) ∧
      ∀ t (z : Lens), z.val∈interior K → H' (t,z)=F z := by
  obtain ⟨_hγ,Cγ,_hCγ,_hCγU,_hgγ,G,hGend,hGfix⟩ := hrep
  have hGprotected : ∀ t z, z∈K → G (t,planeCoordinates.symm z)=d (planeCoordinates.symm z) := by
    intro t z hz
    apply hGfix
    intro hu
    apply hu.2
    change planeCoordinates (planeCoordinates.symm z)∈K
    simpa only [planeCoordinates.apply_symm_apply] using hz
  have hγC : ∀ z∈K, γ (planeCoordinates.symm z)=c z := by
    intro z hz
    exact ((hGend _).2).symm.trans ((hGprotected 1 z hz).trans (hdC z hz))
  let dL : C(Lens,X) := ⟨fun z=>d (planeCoordinates.symm z.val),
    hd.continuous.comp (planeCoordinates.symm.continuous.comp continuous_subtype_val)⟩
  let γL : C(Lens,X) := ⟨fun z=>γ (planeCoordinates.symm z.val),
    hγ.continuous.comp (planeCoordinates.symm.continuous.comp continuous_subtype_val)⟩
  let G₀ : C(unitInterval×Lens,X) := G.comp
    ⟨fun p=>(p.1,planeCoordinates.symm p.2.val),continuous_fst.prodMk
      (planeCoordinates.symm.continuous.comp (continuous_subtype_val.comp continuous_snd))⟩
  let H₀ : ContinuousMap.Homotopy F dL :=
    { toContinuousMap:=H, map_zero_left:=fun z=>(hHend z).1, map_one_left:=fun z=>(hHend z).2 }
  let H₁ : ContinuousMap.Homotopy dL γL :=
    { toContinuousMap:=G₀, map_zero_left:=fun z=>(hGend _).1, map_one_left:=fun z=>(hGend _).2 }
  refine ⟨hγC,(H₀.trans H₁).toContinuousMap,?_,?_⟩
  · intro z
    exact ⟨(H₀.trans H₁).map_zero_left z,(H₀.trans H₁).map_one_left z⟩
  · intro t z hz
    change (H₀.trans H₁) (t,z)=F z
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hHfix _ z hz
    · exact (hGprotected _ z.val (interior_subset hz)).trans
        (((hHend z).2).symm.trans (hHfix 1 z hz))

end Poincare4D.SameRichCollarGenericDisk
