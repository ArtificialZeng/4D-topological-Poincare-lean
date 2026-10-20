import ActualSafeSlabGeometry

noncomputable section
set_option autoImplicit false
open Set Metric Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualCriticalSafeSlab
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualCriticalSurgeryComplement ActualCriticalShellField ActualCriticalBeltBarrier
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ActualSmoothMorseNormalProducts
open ProperJointHandles OriginalSmoothSphereTubes ActualRadialExteriorPatch

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {c : ℝ}

/-- The real safe compact set and matching closed set are constructed here;
only actual singleton criticality and actual whole-window end regularity are
retained. No field, flow, matching or protected-trajectory certificate is input. -/
theorem exists_original_safe_slab_field (D₀ : OriginalMorseData U g f₀ f₁)
    (Dq : MorseChart 5 2 two_le_five c fiveModel g) {ρ : ℝ}
    (hρ : 0 < ρ) (hρr : ρ < handleRadius Dq) (hOnly : NativeSlabSingleton Dq)
    (hB : ∀x:P, f₀ x∈Icc (c-handleHeight Dq) (c+handleHeight Dq/2) →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hT : ∀x:U, f₁ x∈Icc (c-handleHeight Dq) (c+handleHeight Dq/2) →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x)
    (hinterior : ∀x∈actualShell Dq,nativeModel.IsInteriorPoint x) :
    Nonempty (ActualRadialExteriorField Dq (safeSlab Dq ρ) (matchingAnnulus Dq ρ)) :=
  exists_original_radial_exterior_field D₀ Dq (safeSlab Dq ρ)
    (safeSlab_compact D₀ Dq hρ hρr) (fun _ hx => hx.1)
    (safeSlab_native_noncritical Dq hOnly) hB hT
    (matchingAnnulus Dq ρ) (matchingAnnulus_closed D₀ Dq hρ hρr)
    (matchingAnnulus_subset_actualShell Dq hρ hρr) hinterior

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem indexTwoChart_p_eq {k : ℕ} {hk : k≤5}
    (D : MorseChart 5 k hk c fiveModel g) (h : k=2) :
    (indexTwoChart D h).p=D.p := by
  subst k
  rfl

variable {a b : ℝ} {N : Set (CappedCylinder (U:Set P))}

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- The SAME original actual family internally supplies its real chart center. -/
theorem joint_chart_zero_eq (F : JointFamily U g f₀ f₁ a b N)
    (q : {x : CappedCylinder (U:Set P) | g x∈Icc a b ∧ IsCriticalPointAt nativeModel g x})
    (hq : F.interior.k q=2) :
    (indexTwoChart (F.interior.D q) hq).χ 0=q.val :=
  (indexTwoChart (F.interior.D q) hq).map_zero |>.trans
    ((indexTwoChart_p_eq (F.interior.D q) hq).trans (F.interior.center q))

/-- Actual original JointFamily consumer for the CONSTRUCTED K and A. The
native-interior requirement and original chart center are discharged inside;
the genuine singleton-slab and whole-window end assumptions remain explicit. -/
theorem exists_joint_safe_slab_field (D₀ : OriginalMorseData U g f₀ f₁)
    (F : JointFamily U g f₀ f₁ a b N)
    (q : {x : CappedCylinder (U:Set P) | g x∈Icc a b ∧ IsCriticalPointAt nativeModel g x})
    (hq : F.interior.k q=2) {ρ : ℝ} (hρ : 0<ρ)
    (hρr : ρ<handleRadius (indexTwoChart (F.interior.D q) hq))
    (hOnly : ∀x∈criticalSlab (indexTwoChart (F.interior.D q) hq),
      IsCriticalPointAt nativeModel g x → x=q.val)
    (hB : ∀x:P, f₀ x∈Icc
      (g q.val-handleHeight (indexTwoChart (F.interior.D q) hq))
      (g q.val+handleHeight (indexTwoChart (F.interior.D q) hq)/2) →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hT : ∀x:U, f₁ x∈Icc
      (g q.val-handleHeight (indexTwoChart (F.interior.D q) hq))
      (g q.val+handleHeight (indexTwoChart (F.interior.D q) hq)/2) →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    Nonempty (ActualRadialExteriorField (indexTwoChart (F.interior.D q) hq)
      (safeSlab (indexTwoChart (F.interior.D q) hq) ρ)
      (matchingAnnulus (indexTwoChart (F.interior.D q) hq) ρ)) := by
  apply exists_joint_radial_exterior_field D₀ F q hq
    (safeSlab (indexTwoChart (F.interior.D q) hq) ρ)
    (safeSlab_compact D₀ _ hρ hρr) (fun _ hx => hx.1)
    (safeSlab_native_noncritical _ ?_) hB hT
    (matchingAnnulus (indexTwoChart (F.interior.D q) hq) ρ)
    (matchingAnnulus_closed D₀ _ hρ hρr)
    (matchingAnnulus_subset_actualShell _ hρ hρr)
  intro x hx hc
  exact (hOnly x hx hc).trans (joint_chart_zero_eq F q hq).symm

/-- Existing injective-critical-value original realizations and a real fitting
punctured gap remove the singleton premise without changing this function or
its q chart. The gap bound and true physical-end window regularity remain. -/
theorem exists_joint_safe_slab_field_of_injective_punctured_gap
    (D₀ : OriginalMorseData U g f₀ f₁) (F : JointFamily U g f₀ f₁ a b N)
    (q : {x : CappedCylinder (U:Set P) | g x∈Icc a b ∧ IsCriticalPointAt nativeModel g x})
    (hq : F.interior.k q=2) {ρ δ : ℝ} (hρ : 0<ρ)
    (hρr : ρ<handleRadius (indexTwoChart (F.interior.D q) hq))
    (hwindow : handleHeight (indexTwoChart (F.interior.D q) hq)<δ)
    (hgap : ∀t:ℝ, |t-g q.val|<δ → t≠g q.val →
      ∀x,g x=t → ¬IsCriticalPointAt nativeModel g x)
    (hinj : Set.InjOn g {x | IsCriticalPointAt nativeModel g x})
    (hB : ∀x:P, f₀ x∈Icc
      (g q.val-handleHeight (indexTwoChart (F.interior.D q) hq))
      (g q.val+handleHeight (indexTwoChart (F.interior.D q) hq)/2) →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hT : ∀x:U, f₁ x∈Icc
      (g q.val-handleHeight (indexTwoChart (F.interior.D q) hq))
      (g q.val+handleHeight (indexTwoChart (F.interior.D q) hq)/2) →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    Nonempty (ActualRadialExteriorField (indexTwoChart (F.interior.D q) hq)
      (safeSlab (indexTwoChart (F.interior.D q) hq) ρ)
      (matchingAnnulus (indexTwoChart (F.interior.D q) hq) ρ)) := by
  apply exists_original_safe_slab_field D₀ _ hρ hρr
    (nativeSlabSingleton_of_puncturedGap_injective _ hwindow hgap hinj ?_) hB hT
    (fun _ hx => joint_actualShell_native_interior F q hq hx)
  rw [joint_chart_zero_eq F q hq]
  exact q.property.2

end Poincare4D.ActualCriticalSafeSlab
