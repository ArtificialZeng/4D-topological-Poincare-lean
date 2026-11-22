import A9XInteriorTransitions5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option linter.style.haveILetI false
open Set Topology
open scoped Manifold ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree)

variable {Q : LevelTree}

def stageInteriorInHandle (Q : LevelTree) : Set (Handle Q) :=
  Subtype.val '' ((physicalBoundary Q 2)ᶜ : Set (Stage Q 2))

private def interiorReflection (b : Bool) : FourSpace ≃L[ℝ] FourSpace :=
  (KinkyPlumbing.planeTwist b).prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)

def adjustedStageDiffeo (S : SmoothStage Q 2) (flip : Handle Q → Bool) (x : Stage Q 2) :
    letI := S.charts
    PartialDiffeomorph (𝓡∂ 4) 𝓘(ℝ,FourSpace) (Stage Q 2) FourSpace ∞ := by
  letI := S.charts
  exact (interiorStageDiffeomorph S x).trans
    (interiorReflection (flip x.val)).toDiffeomorph.toPartialDiffeomorph

def adjustedStageChart (S : SmoothStage Q 2) (flip : Handle Q → Bool) (x : Stage Q 2) :
    OpenPartialHomeomorph (Stage Q 2) FourSpace := by
  letI := S.charts
  exact (adjustedStageDiffeo S flip x).toOpenPartialHomeomorph

theorem adjustedStageChart_source (S : SmoothStage Q 2) (flip : Handle Q → Bool) (x : Stage Q 2) :
    (adjustedStageChart S flip x).source = (interiorStageChart S x).source := by
  letI := S.charts
  change (interiorStageChart S x).source ∩ _ ⁻¹' univ = _
  simp

theorem adjustedStageChart_mem (S : SmoothStage Q 2) (flip : Handle Q → Bool) (x : Stage Q 2)
    (hx : x ∉ physicalBoundary Q 2) : x ∈ (adjustedStageChart S flip x).source := by
  rw [adjustedStageChart_source]
  exact interiorStageChart_mem_source S x hx

theorem adjustedStageTargetWitness (S : SmoothStage Q 2) (flip : Handle Q → Bool) (x : Stage Q 2)
    (hx : x ∉ physicalBoundary Q 2) : Nonempty (adjustedStageChart S flip x).target :=
  ⟨⟨_,(adjustedStageChart S flip x).map_source (adjustedStageChart_mem S flip x hx)⟩⟩

def adjustedRootChart (S : SmoothStage Q 2) (flip : Handle Q → Bool) (x : Stage Q 2)
    (hx : x ∉ physicalBoundary Q 2) : OpenPartialHomeomorph (Handle Q) FourSpace :=
  extendStageChart (adjustedStageChart S flip x) (adjustedStageTargetWitness S flip x hx)

theorem adjustedRootChart_source_subset (S : SmoothStage Q 2) (flip : Handle Q → Bool)
    (x : Stage Q 2) (hx : x ∉ physicalBoundary Q 2) :
    (adjustedRootChart S flip x hx).source ⊆ stageInteriorInHandle Q := by
  rw [adjustedRootChart,extendStageChart_source]
  rintro _ ⟨z,hz,rfl⟩
  rw [adjustedStageChart_source] at hz
  exact ⟨z,interiorStageChart_source_interior S x hz,rfl⟩

theorem adjustedRootChart_mem_source (S : SmoothStage Q 2) (flip : Handle Q → Bool) (x : Stage Q 2)
    (hx : x ∉ physicalBoundary Q 2) : x.val ∈ (adjustedRootChart S flip x hx).source := by
  rw [adjustedRootChart,extendStageChart_source]
  exact ⟨x,adjustedStageChart_mem S flip x hx,rfl⟩

theorem stageInteriorInHandle_open (S : SmoothStage Q 2) : IsOpen (stageInteriorInHandle Q) := by
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨x,hx,rfl⟩
  let e := adjustedRootChart S (fun _ => false) x hx
  exact ⟨e.source,adjustedRootChart_source_subset S _ x hx,e.open_source,
    adjustedRootChart_mem_source S _ x hx⟩

private def emptyRootChart (x : Handle Q) : OpenPartialHomeomorph (Handle Q) FourSpace where
  toPartialEquiv :=
    { toFun := fun _ => 0
      invFun := fun _ => x
      source := ∅
      target := ∅
      map_source' := mapsTo_empty _ _
      map_target' := mapsTo_empty _ _
      left_inv' := fun _ h => (notMem_empty _ h).elim
      right_inv' := fun _ h => (notMem_empty _ h).elim }
  open_source := isOpen_empty
  open_target := isOpen_empty
  continuousOn_toFun := continuousOn_const
  continuousOn_invFun := continuousOn_const

def interiorHandleChart (S : SmoothStage Q 2) (flip : Handle Q → Bool) (x : Handle Q) :
    OpenPartialHomeomorph (Handle Q) FourSpace := open Classical in
  if h : x ∈ stageInteriorInHandle Q then
    adjustedRootChart S flip h.choose h.choose_spec.1
  else emptyRootChart x

theorem interiorHandleChart_at_stage (S : SmoothStage Q 2) (flip : Handle Q → Bool)
    (x : Stage Q 2) (hx : x ∉ physicalBoundary Q 2) :
    interiorHandleChart S flip x.val = adjustedRootChart S flip x hx := by
  have h : x.val ∈ stageInteriorInHandle Q := ⟨x,hx,rfl⟩
  rw [interiorHandleChart,dite_eq_left h]
  have he : h.choose = x := Subtype.ext h.choose_spec.2
  conv_lhs => congr <;> try rw [he]

theorem interiorHandleChart_source_subset (S : SmoothStage Q 2) (flip : Handle Q → Bool)
    (x : Handle Q) : (interiorHandleChart S flip x).source ⊆ stageInteriorInHandle Q := by
  by_cases h : x ∈ stageInteriorInHandle Q
  · rw [interiorHandleChart,dite_eq_left h]
    exact adjustedRootChart_source_subset S flip _ _
  · rw [interiorHandleChart,dite_eq_right h]
    exact empty_subset _

theorem interiorHandleChart_mem (S : SmoothStage Q 2) (flip : Handle Q → Bool)
    (x : Handle Q) (hx : x ∈ stageInteriorInHandle Q) : x ∈ (interiorHandleChart S flip x).source := by
  obtain ⟨z,hz,rfl⟩ := hx
  rw [interiorHandleChart_at_stage S flip z hz]
  exact adjustedRootChart_mem_source S flip z hz

theorem interiorHandleChart_smooth (S : SmoothStage Q 2) (flip : Handle Q → Bool) (x y : Handle Q) :
    ContDiffOn ℝ ∞ ((interiorHandleChart S flip y) ∘ (interiorHandleChart S flip x).symm)
      ((interiorHandleChart S flip x).target ∩
        (interiorHandleChart S flip x).symm ⁻¹' (interiorHandleChart S flip y).source) := by
  letI := S.charts
  letI := S.manifold
  by_cases hx : x ∈ stageInteriorInHandle Q
  · by_cases hy : y ∈ stageInteriorInHandle Q
    · have he₁ : interiorHandleChart S flip x = adjustedRootChart S flip hx.choose hx.choose_spec.1 := by
        rw [interiorHandleChart,dite_eq_left hx]
      have he₂ : interiorHandleChart S flip y = adjustedRootChart S flip hy.choose hy.choose_spec.1 := by
        rw [interiorHandleChart,dite_eq_left hy]
      rw [he₁,he₂]
      exact extended_charts_smooth_transition (adjustedStageDiffeo S flip hx.choose)
        (adjustedStageDiffeo S flip hy.choose)
        (adjustedStageTargetWitness S flip hx.choose hx.choose_spec.1)
        (adjustedStageTargetWitness S flip hy.choose hy.choose_spec.1)
    · have he : interiorHandleChart S flip y = emptyRootChart y := by
        rw [interiorHandleChart,dite_eq_right hy]
      rw [he]
      change ContDiffOn ℝ ∞ _ (_ ∩ _ ⁻¹' (∅ : Set (Handle Q)))
      simp
  · have he : interiorHandleChart S flip x = emptyRootChart x := by
      rw [interiorHandleChart,dite_eq_right hx]
    rw [he]
    change ContDiffOn ℝ ∞ _ (∅ ∩ _)
    simp

/-- The remaining orientation question for the actual smooth stage
coordinates. A sign choice can reflect one real axis of each chart. -/
def interiorOrientationTarget (S : SmoothStage Q 2) : Prop :=
  ∃ flip : Handle Q → Bool, ∀ x y z,
    z ∈ (interiorHandleChart S flip x).source → z ∈ (interiorHandleChart S flip y).source →
    0 < LinearMap.det (fderiv ℝ ((interiorHandleChart S flip y) ∘
      (interiorHandleChart S flip x).symm) (interiorHandleChart S flip x z)).toLinearMap

def interiorOrientedChartsOfSigns (S : SmoothStage Q 2) (h : interiorOrientationTarget S) :
    OrientedCharts FourSpace (Handle Q) where
  regular := stageInteriorInHandle Q
  open_regular := stageInteriorInHandle_open S
  chart := interiorHandleChart S h.choose
  source_subset := interiorHandleChart_source_subset S h.choose
  mem_source := interiorHandleChart_mem S h.choose
  smooth_transition := interiorHandleChart_smooth S h.choose
  positive_transition := h.choose_spec

theorem interiorOrientedCharts_compatible (S : SmoothStage Q 2) (h : interiorOrientationTarget S) :
    RootChartsCompatible S (interiorOrientedChartsOfSigns S h) := by
  letI := S.charts
  letI := S.manifold
  intro x hx
  obtain ⟨z,hz,he⟩ := hx
  have hz' : z = x := Subtype.ext he
  subst z
  change (ContMDiffAt (𝓡∂ 4) 𝓘(ℝ,FourSpace) ∞
      (fun y : Stage Q 2 => interiorHandleChart S h.choose x.val y.val) x) ∧
    Function.Bijective (mfderiv (𝓡∂ 4) 𝓘(ℝ,FourSpace)
      (fun y : Stage Q 2 => interiorHandleChart S h.choose x.val y.val) x)
  rw [interiorHandleChart_at_stage S h.choose x hz]
  exact extended_chart_stage_compatible (adjustedStageDiffeo S h.choose x)
    (adjustedStageTargetWitness S h.choose x hz) x (adjustedStageChart_mem S _ x hz)

theorem interiorOrientedCharts_cover (S : SmoothStage Q 2) (h : interiorOrientationTarget S)
    (x : Stage Q 2) (hx : x ∉ physicalBoundary Q 2) :
    x.val ∈ (interiorOrientedChartsOfSigns S h).regular := ⟨x,hx,rfl⟩

end Poincare4D.A9X
