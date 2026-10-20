import ActualRadialExteriorPatch
import NativeSmoothRegularFlow

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRadialExteriorPatch
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open ActualCriticalShellField ProperMorseHandleCharts ActualSmoothMorseNormalProducts
open NativeFlow NativeBoundaryFlow RegularLevelSmoothTransport
open DifferentialGeometry.Analysis.ODE

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {c : ℝ}

/-- Complete dynamics of the SAME constructed radial/exterior field. This
states no protected-slab confinement or exact cross-critical endpoint yet. -/
structure ActualRadialExteriorFlow
    {Dq : MorseChart 5 2 two_le_five c fiveModel g}
    {K A : Set (CappedCylinder (U:Set P))} (F : ActualRadialExteriorField Dq K A) where
  flow : CappedCylinder (U:Set P) → ℝ → CappedCylinder (U:Set P)
  initial : ∀x, flow x 0=x
  integral : ∀x, IsMIntegralCurve (flow x) F.V
  add : ∀x s t, flow x (t+s)=flow (flow x s) t
  smooth : ContMDiff (𝓘(ℝ,ℝ).prod nativeModel) nativeModel ∞
    (fun z:ℝ×CappedCylinder (U:Set P) => flow z.2 z.1)
  ends : ∀x t, (flow x t∈range (bottom (U:Set P)) ↔ x∈range (bottom (U:Set P))) ∧
    (flow x t∈range (top (U:Set P)) ↔ x∈range (top (U:Set P)))
  support : ∀x t, flow x t∈tsupport F.V ↔ x∈tsupport F.V
  stationary : ∀x, x∉tsupport F.V → ∀t, flow x t=x

/-- Existing true native completeness applies to the ACTUAL patched field;
the complete solution family is an output, not an assumed flow. -/
theorem ActualRadialExteriorField.has_complete_flow
    {Dq : MorseChart 5 2 two_le_five c fiveModel g}
    {K A : Set (CappedCylinder (U:Set P))} (F : ActualRadialExteriorField Dq K A) :
    Nonempty (ActualRadialExteriorFlow F) := by
  have hc := exists_capped_complete_solution_family U F.V F.smooth F.tangent_ends F.compact
  obtain ⟨Φ,hzero,hcurve,hadd,hsm,hends,hfix⟩ :=
    exists_smooth_native_complete_family U F.V F.compact hc
  exact ⟨⟨Φ,hzero,hcurve,hadd,hsm,
    fun x t => ⟨(hends x t).1,(hends x t).2.1⟩,
    fun x t => (hends x t).2.2,hfix⟩⟩

namespace ActualRadialExteriorFlow
variable {Dq : MorseChart 5 2 two_le_five c fiveModel g}
  {K A : Set (CappedCylinder (U:Set P))}
  {F : ActualRadialExteriorField Dq K A} (Φ : ActualRadialExteriorFlow F)

omit [T2Space P] in
/-- Global increasing height, derived from the constructed field's bounds. -/
theorem height_monotone (D : OriginalMorseData U g f₀ f₁)
    (x : CappedCylinder (U:Set P)) : Monotone (fun t => g (Φ.flow x t)) := by
  have hd (t:ℝ) := hasDerivAt_df_comp_integralCurve (I:=nativeModel) g D.smooth F.V (Φ.integral x) t
  apply monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
  intro t
  rw [(hd t).deriv]
  exact (F.bounds (Φ.flow x t)).1

omit [T2Space P] in
/-- Height cannot grow faster than the actual elapsed flow time. -/
theorem height_sub_time_antitone (D : OriginalMorseData U g f₀ f₁)
    (x : CappedCylinder (U:Set P)) : Antitone (fun t => g (Φ.flow x t)-t) := by
  have hd (t:ℝ) := (hasDerivAt_df_comp_integralCurve (I:=nativeModel)
    g D.smooth F.V (Φ.integral x) t).sub (hasDerivAt_id t)
  apply antitone_of_deriv_nonpos (fun t => (hd t).differentiableAt)
  intro t
  rw [(hd t).deriv]
  exact sub_nonpos.mpr (F.bounds (Φ.flow x t)).2

omit [T2Space P] in
theorem height_forward_bounds (D : OriginalMorseData U g f₀ f₁)
    (x : CappedCylinder (U:Set P)) {t:ℝ} (ht:0≤t) :
    g x ≤ g (Φ.flow x t) ∧ g (Φ.flow x t) ≤ g x+t := by
  have hlo := Φ.height_monotone D x ht
  have hup := Φ.height_sub_time_antitone D x ht
  change g (Φ.flow x 0) ≤ g (Φ.flow x t) at hlo
  change g (Φ.flow x t)-t ≤ g (Φ.flow x 0)-0 at hup
  rw [Φ.initial] at hlo hup
  constructor
  · exact hlo
  · linarith

omit [T2Space P] in
/-- A genuine incoming point stays within the actual height slab up to the
crossing duration. Avoidance of the excluded chart ball is separate. -/
theorem height_mem_crossing_slab (D : OriginalMorseData U g f₀ f₁)
    (x : CappedCylinder (U:Set P)) {ell upper t:ℝ}
    (hx:g x=ell) (ht:t∈Icc (0:ℝ) (upper-ell)) :
    g (Φ.flow x t)∈Icc ell upper := by
  have h := Φ.height_forward_bounds D x ht.1
  rw [hx] at h
  exact ⟨h.1,by linarith [h.2,ht.2]⟩

end ActualRadialExteriorFlow

section OriginalJointFamily
open ProperJointHandles OriginalSmoothSphereTubes
variable {a₀ b₀ : ℝ} {N : Set (CappedCylinder (U:Set P))}

/-- SAME original joint family supplies the actual radial/exterior field
and its complete smooth native flow. Closed-shell and safe-compact geometry
remain explicit inputs; no protected trajectory or final product is asserted. -/
theorem exists_joint_radial_exterior_field_and_flow
    (D : OriginalMorseData U g f₀ f₁)
    (J : JointFamily U g f₀ f₁ a₀ b₀ N)
    (q : {x : CappedCylinder (U:Set P) | g x∈Icc a₀ b₀ ∧ IsCriticalPointAt nativeModel g x})
    (hq : J.interior.k q = 2)
    {a b : ℝ} (K : Set (CappedCylinder (U:Set P))) (hK : IsCompact K)
    (hband : ∀x∈K, g x∈Icc a b)
    (hreg : ∀x∈K, ¬IsCriticalPointAt nativeModel g x)
    (hB : ∀x:P, f₀ x∈Icc a b → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hT : ∀x:U, f₁ x∈Icc a b → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x)
    (A : Set (CappedCylinder (U:Set P))) (hA : IsClosed A)
    (hAO : A ⊆ actualShell (indexTwoChart (J.interior.D q) hq)) :
    ∃ F : ActualRadialExteriorField (indexTwoChart (J.interior.D q) hq) K A,
      Nonempty (ActualRadialExteriorFlow F) := by
  obtain ⟨F⟩ := exists_joint_radial_exterior_field D J q hq K hK hband hreg hB hT A hA hAO
  exact ⟨F,F.has_complete_flow⟩

end OriginalJointFamily
end Poincare4D.ActualRadialExteriorPatch
