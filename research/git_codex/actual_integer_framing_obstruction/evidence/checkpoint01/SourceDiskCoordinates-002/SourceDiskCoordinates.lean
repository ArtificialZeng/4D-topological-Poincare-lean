import IntegerFramingTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Bundle Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualIntegerFramingObstruction
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open ActualSmoothNormalQuotientBundle ActualSmoothNormalTrivialization
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ→X} {hd : ContMDiff IPlane JFour ∞ d} {S : Set ℂ}

def diskInclusion (B : SmoothNormalCoordinateData d hd S) : C(S,B.room.omega) :=
  ⟨fun z=>⟨z,B.room.contains z.property⟩,continuous_subtype_val.subtype_mk _⟩

def diskCharts (B : SmoothNormalCoordinateData d hd S) : ∀ z : S,ImmersionChart d z :=
  fun z=>B.charts (diskInclusion B z)

def normalDiskInclusion (B : SmoothNormalCoordinateData d hd S) :
    NormalTotal d S→NormalTotal d (B.room.omega : Set ℂ) :=
  fun p=>⟨diskInclusion B p.proj,p.2⟩

/-- Restriction is continuous in the ORIGINAL canonical quotient topology,
proved with the SAME actual local immersion charts on both bases. -/
theorem normalDiskInclusion_continuous (B : SmoothNormalCoordinateData d hd S) :
    Continuous (normalDiskInclusion B) := by
  letI := normalFiberBundle hd S (diskCharts B)
  letI := normalVectorBundle hd S (diskCharts B)
  letI := normalFiberBundle hd (B.room.omega : Set ℂ) B.charts
  letI := normalVectorBundle hd (B.room.omega : Set ℂ) B.charts
  apply continuous_iff_continuousAt.mpr
  intro p
  have hid := (FiberBundle.continuousAt_totalSpace ℂ
    (id : NormalTotal d S→NormalTotal d S)).mp (continuousAt_id (x:=p))
  apply (FiberBundle.continuousAt_totalSpace ℂ _).mpr
  exact ⟨(diskInclusion B).continuous.continuousAt.comp hid.1,hid.2⟩

def diskForward (B : SmoothNormalCoordinateData d hd S) : NormalTotal d S→↥S × ℂ :=
  fun p=>(p.proj,basisCoordinate (B.basis (diskInclusion B p.proj)) p.2)

def diskInverse (B : SmoothNormalCoordinateData d hd S) : ↥S × ℂ→NormalTotal d S :=
  fun p=>⟨p.1,(basisCoordinate (B.basis (diskInclusion B p.1))).symm p.2⟩

theorem diskForward_continuous (B : SmoothNormalCoordinateData d hd S) : Continuous (diskForward B) := by
  letI : ChartedSpace ℂ (B.room.omega : Set ℂ) := openRoomChartedSpace B.room.omega
  letI := normalFiberBundle hd S (diskCharts B)
  letI := normalVectorBundle hd S (diskCharts B)
  letI := normalFiberBundle hd (B.room.omega : Set ℂ) B.charts
  letI := normalVectorBundle hd (B.room.omega : Set ℂ) B.charts
  letI := quotient_contMDiffVectorBundle hd B.room.omega B.charts
  exact (FiberBundle.continuous_proj ℂ (NormalFiber d S)).prodMk
    ((B.smooth.1.continuous.comp (normalDiskInclusion_continuous B)).snd)

theorem diskInverse_continuous (B : SmoothNormalCoordinateData d hd S) : Continuous (diskInverse B) := by
  letI : ChartedSpace ℂ (B.room.omega : Set ℂ) := openRoomChartedSpace B.room.omega
  letI := normalFiberBundle hd S (diskCharts B)
  letI := normalVectorBundle hd S (diskCharts B)
  letI := normalFiberBundle hd (B.room.omega : Set ℂ) B.charts
  letI := normalVectorBundle hd (B.room.omega : Set ℂ) B.charts
  letI := quotient_contMDiffVectorBundle hd B.room.omega B.charts
  have hg : Continuous (fun p : ↥S × ℂ=>basisInverse B.basis (diskInclusion B p.1,p.2)) :=
    B.smooth.2.continuous.comp (((diskInclusion B).continuous.comp continuous_fst).prodMk continuous_snd)
  apply continuous_iff_continuousAt.mpr
  intro p
  have h := (FiberBundle.continuousAt_totalSpace ℂ _).mp (hg.continuousAt (x:=p))
  apply (FiberBundle.continuousAt_totalSpace ℂ _).mpr
  exact ⟨continuous_fst.continuousAt,h.2⟩

/-- The actual smooth global coordinates restricted to the original compact disk.
S is not assigned a new smooth manifold structure. -/
def diskTrivialization (B : SmoothNormalCoordinateData d hd S) : Trivialization ℂ (π ℂ (NormalFiber d S)) := by
  let h : NormalTotal d S ≃ₜ ↥S × ℂ := {
    toFun:=diskForward B
    invFun:=diskInverse B
    left_inv:=by intro p;cases p;simp [diskForward,diskInverse]
    right_inv:=by intro p;simp [diskForward,diskInverse]
    continuous_toFun:=diskForward_continuous B
    continuous_invFun:=diskInverse_continuous B }
  exact {
    toOpenPartialHomeomorph:=h.toOpenPartialHomeomorph
    baseSet:=univ
    open_baseSet:=isOpen_univ
    source_eq:=by simp
    target_eq:=by simp
    proj_toFun:=fun _ _=>rfl }

@[simp] theorem diskTrivialization_baseSet (B : SmoothNormalCoordinateData d hd S) :
    (diskTrivialization B).baseSet=univ := rfl

theorem diskTrivialization_linear (B : SmoothNormalCoordinateData d hd S) :
    (diskTrivialization B).IsLinear ℝ := by
  constructor
  intro z _
  exact (basisCoordinate (B.basis (diskInclusion B z))).toLinearMap.isLinear

theorem diskTrivialization_restrict (B : SmoothNormalCoordinateData d hd S)
    (z : S) (q : DiskNormalQuotient d z) :
    (diskTrivialization B ⟨z,q⟩).2=
      (globalTrivialization B ⟨⟨z,B.room.contains z.property⟩,q⟩).2 := rfl

end Poincare4D.ActualIntegerFramingObstruction
