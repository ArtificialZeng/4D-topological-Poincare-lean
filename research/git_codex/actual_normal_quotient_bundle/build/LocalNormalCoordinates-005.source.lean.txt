import NormalQuotientTopology

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Bundle Topology Filter
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNormalQuotientBundle
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion ActualImmersionNormalFrame
open ActualNormalTransition

run_cmd Lean.logInfo "PHASE quotientCoordinates"

/-- The supplier's literal quotient equivalence is a HOMEOMORPHISM for the
existing quotient topology, proved by quotient descent and the actual normal lift. -/
def quotientCoordinates {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : ℂ →L[ℝ] V) (E : (ℂ × ℂ) ≃L[ℝ] V) (hE : ∀ a,E (a,0)=A a) :
    (V ⧸ A.range) ≃L[ℝ] ℂ where
  toLinearEquiv := trueNormalQuotientEquiv A E hE
  continuous_toFun := (A.range.isQuotientMap_mkQ.continuous_iff).mpr (normalCoordinate E).continuous
  continuous_invFun := by
    have heq : (⇑(trueNormalQuotientEquiv A E hE).symm) =
        fun a => Submodule.Quotient.mk (normalColumn E a) := by
      funext a
      apply (trueNormalQuotientEquiv A E hE).injective
      simp
    change Continuous (⇑(trueNormalQuotientEquiv A E hE).symm)
    rw [heq]
    exact A.range.continuous_mkQ.comp (normalColumn E).continuous

run_cmd Lean.logInfo "PHASE quotientCoordinates done"

@[simp] theorem quotientCoordinates_mk {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : ℂ →L[ℝ] V) (E : (ℂ × ℂ) ≃L[ℝ] V) (hE : ∀ a,E (a,0)=A a) (v : V) :
    quotientCoordinates A E hE (Submodule.Quotient.mk v)=(E.symm v).2 := rfl

@[simp] theorem quotientCoordinates_symm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : ℂ →L[ℝ] V) (E : (ℂ × ℂ) ≃L[ℝ] V) (hE : ∀ a,E (a,0)=A a) (a : ℂ) :
    (quotientCoordinates A E hE).symm a=Submodule.Quotient.mk (E (0,a)) := by
  apply (quotientCoordinates A E hE).injective
  simp

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

run_cmd Lean.logInfo "PHASE pointwise algebra done"

/-- The patch is relatively open even when S has boundary or corners. -/
def normalPatch {d : ℂ → X} {x : ℂ} (C : ImmersionChart d x) (S : Set ℂ) : Set S :=
  {z | (z : ℂ)-x ∈ ball 0 C.radius}

theorem normalPatch_open {d : ℂ → X} {x : ℂ} (C : ImmersionChart d x) (S : Set ℂ) :
    IsOpen (normalPatch C S) := isOpen_ball.preimage (continuous_subtype_val.sub continuous_const)

theorem patch_source {d : ℂ → X} {x : ℂ} (C : ImmersionChart d x)
    {z : ℂ} (hz : z-x ∈ ball 0 C.radius) : d z ∈ C.chart.source := by
  simpa only [add_sub_cancel] using C.source_mem (z-x) hz

/-- Actual chart derivative at d z, with no global tangent-coordinate identification. -/
def patchSplitting {d : ℂ → X} {x : ℂ} (C : ImmersionChart d x)
    (z : ℂ) (hz : z-x ∈ ball 0 C.radius) : Ambient ≃L[ℝ] TangentSpace JFour (d z) :=
  ((chartMDifferentiable C.chart).mfderiv (patch_source C hz)).symm

theorem patchSplitting_tangent {d : ℂ → X} {x : ℂ}
    (hd : ContMDiff IPlane JFour ∞ d) (C : ImmersionChart d x)
    (z : ℂ) (hz : z-x ∈ ball 0 C.radius) (a : ℂ) :
    patchSplitting C z hz (a,0)=mfderiv IPlane JFour d z a := by
  let D := (chartMDifferentiable C.chart).mfderiv (patch_source C hz)
  apply D.injective
  change D (D.symm (a,0))=D (mfderiv IPlane JFour d z a)
  rw [D.apply_symm_apply]
  have heq := disk_chart_derivative hd C ⟨z-x,hz⟩
  have hzx : x+(z-x)=z := by abel
  dsimp only at heq
  rw [hzx] at heq
  exact (congrArg (fun L : ℂ →L[ℝ] Ambient => L a) heq).symm

def patchCoordinates {d : ℂ → X} {x : ℂ}
    (hd : ContMDiff IPlane JFour ∞ d) (C : ImmersionChart d x)
    (z : ℂ) (hz : z-x ∈ ball 0 C.radius) : DiskNormalQuotient d z ≃L[ℝ] ℂ := by
  let A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv IPlane JFour d z
  let E : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) := patchSplitting C z hz
  have hE : ∀ a : ℂ, E (a,0)=A a := patchSplitting_tangent hd C z hz
  let Q := quotientCoordinates A E hE
  exact Q


run_cmd Lean.logInfo "PHASE patch splitting done"

/-- Junk values outside the open patch have no geometric meaning. -/
def normalPretrivialization {d : ℂ → X} {x : ℂ}
    (hd : ContMDiff IPlane JFour ∞ d) (C : ImmersionChart d x) (S : Set ℂ) :
    Pretrivialization ℂ (π ℂ (NormalFiber d S)) where
  toFun p := (p.proj,if hz : (p.proj : ℂ)-x ∈ ball 0 C.radius then patchCoordinates hd C p.proj hz p.2 else 0)
  invFun p := ⟨p.1,if hz : (p.1 : ℂ)-x ∈ ball 0 C.radius then (patchCoordinates hd C p.1 hz).symm p.2 else 0⟩
  source := π ℂ (NormalFiber d S) ⁻¹' normalPatch C S
  target := normalPatch C S ×ˢ univ
  map_source' := by intro p hp; exact ⟨hp,mem_univ _⟩
  map_target' := by intro p hp; exact hp.1
  left_inv' := by
    intro p hp
    change (⟨p.proj,_⟩ : NormalTotal d S)=p
    simp only [normalPatch,mem_ofPred_eq,mem_preimage] at hp
    simp only [dite_eq_left hp,ContinuousLinearEquiv.symm_apply_apply]
  right_inv' := by
    rintro ⟨z,a⟩ hp
    simp only [normalPatch,mem_ofPred_eq,mem_prod] at hp
    simp only [dite_eq_left hp.1,ContinuousLinearEquiv.apply_symm_apply]
  open_target := (normalPatch_open C S).prod isOpen_univ
  baseSet := normalPatch C S
  open_baseSet := normalPatch_open C S
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

instance normalPretrivialization_linear {d : ℂ → X} {x : ℂ}
    (hd : ContMDiff IPlane JFour ∞ d) (C : ImmersionChart d x) (S : Set ℂ) :
    (normalPretrivialization hd C S).IsLinear ℝ where
  linear z hz := by
    have hz' : (z : ℂ)-x ∈ ball 0 C.radius := hz
    change IsLinearMap ℝ (fun q => if h : (z : ℂ)-x ∈ ball 0 C.radius then
      patchCoordinates hd C z h q else 0)
    simp only [dite_eq_left hz']
    exact (patchCoordinates hd C z hz').toLinearEquiv.isLinear

end Poincare4D.ActualNormalQuotientBundle
