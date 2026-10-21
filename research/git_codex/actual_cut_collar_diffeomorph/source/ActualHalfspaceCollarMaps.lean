import ActualSmoothCutCollarInverses

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCutCollarDiffeomorph
open ProperCobordism OriginalCountableMorseDecomposition NativeComparisonTransport
open ActualCompactSlabCorners ActualSlabCutCollars ActualSmoothCutCollars
open ActualSmoothCutCollarInverses RegularLevelSmoothTransport

/-- The actual halfspace time parameter, with its inherited open-subset atlas. -/
def collarTime (ε : ℝ) : Opens (EuclideanHalfSpace 1) :=
  ⟨{u | u.val 0<ε},isOpen_lt halfLineVal_smooth.continuous continuous_const⟩

theorem halfLineOfReal_inverse (u : EuclideanHalfSpace 1) :
    halfLineOfReal (u.val 0)=u := by
  apply Subtype.ext
  ext i
  fin_cases i
  exact halfLineOfReal_readout u.property

/-- The new smooth time carrier is exactly TOP-equivalent to the old Ico,
with the same real clock and with zero included. -/
def collarTimeHomeomorph (ε : ℝ) : collarTime ε ≃ₜ Ico (0:ℝ) ε where
  toFun u := ⟨u.val.val 0,u.val.property,u.property⟩
  invFun t := ⟨halfLineOfReal t.val,by
    change (halfLineOfReal t.val).val 0<ε
    rw [halfLineOfReal_readout t.property.1]
    exact t.property.2⟩
  left_inv u := Subtype.ext (halfLineOfReal_inverse u.val)
  right_inv t := Subtype.ext (halfLineOfReal_readout t.property.1)
  continuous_toFun := (halfLineVal_smooth.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    have h : Continuous (fun t : Ico (0:ℝ) ε => halfLineOfReal t.val) :=
      (𝓡∂ 1).continuous_symm.comp (continuous_subtype_val.smul continuous_const)
    exact h.subtype_mk _

theorem collarTime_nonempty {ε : ℝ} (hε : 0<ε) : Nonempty (collarTime ε) :=
  ⟨(collarTimeHomeomorph ε).symm ⟨0,le_rfl,hε⟩⟩

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- Reparameterize the SAME actual lower collar by genuine halfspace time. -/
def lowerHalfspaceHomeomorph (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) {ε : ℝ} (hε : 0<ε)
    (hεab : ε<R.inputs.level m-R.inputs.level n)
    (B : SmoothRegularFlow U R.function (R.inputs.level n) (R.inputs.level n+ε)) :
    (lowerFace R n m × collarTime ε) ≃ₜ lowerCutOpen R n m ε :=
  (Homeomorph.prodCongr (Homeomorph.refl (lowerFace R n m))
    (collarTimeHomeomorph ε)).trans
      (smoothLowerCutCollarOfFlow R n m hab hε hεab B).topological.homeo

/-- Reparameterize the SAME actual upper collar by genuine halfspace time. -/
def upperHalfspaceHomeomorph (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) {ε : ℝ} (hε : 0<ε)
    (hεab : ε<R.inputs.level m-R.inputs.level n)
    (B : SmoothRegularFlow U R.function (R.inputs.level m-ε) (R.inputs.level m)) :
    (upperFace R n m × collarTime ε) ≃ₜ upperCutOpen R n m ε :=
  (Homeomorph.prodCongr (Homeomorph.refl (upperFace R n m))
    (collarTimeHomeomorph ε)).trans
      (smoothUpperCutCollarOfFlow R n m hab hε hεab B).topological.homeo

end Poincare4D.ActualCutCollarDiffeomorph
