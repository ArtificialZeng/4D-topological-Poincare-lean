import SmoothNormalConsumers

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Bundle Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSmoothNormalQuotientBundle
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion ActualImmersionNormalFrame
open ActualNormalQuotientBundle
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

variable (Ω : Opens ℂ)
local instance openRoomChartedSpace : ChartedSpace ℂ (Ω : Set ℂ) :=
  inferInstanceAs (ChartedSpace ℂ Ω)

/-- Same original map, packed only for Mathlib's existing topological pullback API. -/
def nativeDisk (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) : C((Ω : Set ℂ),X) :=
  ⟨fun z => d z,hd.continuous.comp continuous_subtype_val⟩

@[instance_reducible]
def nativeFiberBundle (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) :
    FiberBundle (EuclideanSpace ℝ (Fin 4))
      (Bundle.Pullback (fun z : (Ω : Set ℂ) => d z) (TangentSpace JFour)) :=
  FiberBundle.pullback (nativeDisk Ω d hd)

theorem nativeVectorBundle (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) :
    letI := nativeFiberBundle Ω d hd
    VectorBundle ℝ (EuclideanSpace ℝ (Fin 4))
      (Bundle.Pullback (fun z : (Ω : Set ℂ) => d z) (TangentSpace JFour)) :=
  VectorBundle.pullback ℝ (nativeDisk Ω d hd)

/-- Direct specialization of Mathlib's smooth-pullback proof. The optional general
Pullback.olean is unavailable in this environment; no library rebuild is performed. -/
theorem nativeSmoothVectorBundle (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) :
    letI := nativeFiberBundle Ω d hd
    letI := nativeVectorBundle Ω d hd
    ContMDiffVectorBundle ∞ (EuclideanSpace ℝ (Fin 4))
      (Bundle.Pullback (fun z : (Ω : Set ℂ) => d z) (TangentSpace JFour)) IPlane := by
  letI := nativeFiberBundle Ω d hd
  letI := nativeVectorBundle Ω d hd
  constructor
  rintro _ _ ⟨e,he,rfl⟩ ⟨e',he',rfl⟩
  have hdΩ : ContMDiff IPlane JFour ∞ (fun z : (Ω : Set ℂ) => d z) :=
    hd.comp contMDiff_subtype_val
  refine ((contMDiffOn_coordChangeL e e').comp hdΩ.contMDiffOn (fun b hb => hb)).congr ?_
  rintro b (hb : d b ∈ e.baseSet ∩ e'.baseSet)
  apply ContinuousLinearMap.ext
  intro v
  change ((e.pullback (nativeDisk Ω d hd)).coordChangeL ℝ
    (e'.pullback (nativeDisk Ω d hd)) b) v=(e.coordChangeL ℝ e' (d b)) v
  rw [e.coordChangeL_apply e' hb, (e.pullback (nativeDisk Ω d hd)).coordChangeL_apply' _]
  exacts [rfl,hb]

/-- Exact CP3 property in the ACTUAL smooth source and quotient bundle structures. -/
def nativeQuotientSmoothProperty (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (C : ∀ z : Ω, ImmersionChart d z) : Prop :=
  letI := openRoomChartedSpace Ω
  letI := nativeFiberBundle Ω d hd
  letI := nativeVectorBundle Ω d hd
  letI := nativeSmoothVectorBundle Ω d hd
  letI := normalFiberBundle hd (Ω : Set ℂ) C
  letI := normalVectorBundle hd (Ω : Set ℂ) C
  letI := quotient_contMDiffVectorBundle hd Ω C
  ContMDiff (IPlane.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (IPlane.prod IPlane) ∞
    (nativeQuotient d (Ω : Set ℂ))

/-- Optional successor RAW target, frozen only after the CP1+CP2 consumer passed.
The open regular room, atlas, and smooth bundle are all OUTPUTS. -/
def actualSmoothNativeQuotientTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (_hS : IsCompact S)
    (_himm : ∀ z ∈ S, Injective (mfderiv IPlane JFour d z))
    (_hint : ∀ z ∈ S, JFour.IsInteriorPoint (d z)),
    ∃ B : SmoothQuotientData d hd S, nativeQuotientSmoothProperty B.room.omega d hd B.charts

end Poincare4D.ActualSmoothNormalQuotientBundle
