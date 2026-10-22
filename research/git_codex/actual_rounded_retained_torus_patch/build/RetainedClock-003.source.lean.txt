import RetainedTorusTarget
import DifferentialGeometry.Topology.Manifold.InverseFunction

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRoundedRetainedTorus
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology

def scalarEquiv (k:ℝ) (hk:k≠0) : ℝ ≃L[ℝ] ℝ where
  toLinearEquiv := {
    toFun:=fun x=>k*x
    invFun:=fun x=>k⁻¹*x
    left_inv:=by intro x;change k⁻¹*(k*x)=x;rw [←mul_assoc,inv_mul_cancel₀ hk,one_mul]
    right_inv:=by intro x;change k*(k⁻¹*x)=x;rw [←mul_assoc,mul_inv_cancel₀ hk,one_mul]
    map_add':=by intro x y;ring
    map_smul':=by intro t x;change k*(t*x)=t*(k*x);ring }
  continuous_toFun:=by fun_prop
  continuous_invFun:=by fun_prop

/-- The ACTUAL phase function has a local smooth inverse where its derivative
is nonzero. The source and target here are real; no ambient boundary hypothesis. -/
theorem clock_local_diffeomorph {θ:ℝ→ℝ} (hθ:ContDiff ℝ ∞ θ) {h:ℝ}
    (hh:deriv θ h≠0) : IsLocalDiffeomorphAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ θ h := by
  let L:=scalarEquiv (deriv θ h) hh
  have hdf:fderiv ℝ θ h=L.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro x
    change fderiv ℝ θ h x=deriv θ h*x
    exact fderiv_eq_deriv_mul
  let A:=(NormedSpace.fromTangentSpace (𝕜:=ℝ) h).trans
    (L.trans (NormedSpace.fromTangentSpace (𝕜:=ℝ) (θ h)).symm)
  have hd:mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) θ h=A.toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv,hdf]
    rfl
  exact isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
    isOpen_univ (mem_univ h) hθ.contMDiff.contMDiffOn ⟨A,hd.symm⟩

theorem clock_strictMono {θ:ℝ→ℝ} (hθ:ContDiff ℝ ∞ θ) {a b:ℝ} (hab:a<b)
    (hderiv:∀ h,|h|<b → 0<deriv θ h) : StrictMonoOn θ (Icc (-a) a) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc (-a) a) hθ.continuous.continuousOn
  intro h hh
  rw [interior_Icc] at hh
  apply hderiv
  rw [abs_lt]
  constructor <;> linarith [hh.1,hh.2]

/-- Existence and uniqueness use the true newly produced clock, not the old
continuous compression's linear height phase or a global circle angle inverse. -/
theorem unique_trimmed_height {θ:ℝ→ℝ} (hθ:ContDiff ℝ ∞ θ) {δ a b t:ℝ}
    (ha:0<a) (hab:a<b) (hderiv:∀ h,|h|<b → 0<deriv θ h)
    (hleft:θ (-a)<2*δ) (hright:2*Real.pi-2*δ<θ a)
    (ht0:2*δ<t) (ht1:t<2*Real.pi-2*δ) :
    ∃! h:ℝ,|h|<a ∧ θ h=t := by
  have ht:t∈Icc (θ (-a)) (θ a):=⟨by linarith,by linarith⟩
  obtain ⟨h,hh,hht⟩:=intermediate_value_Icc (by linarith: -a≤a) hθ.continuous.continuousOn ht
  have hlo:-a<h := by
    rcases lt_or_eq_of_le hh.1 with hl|he
    · exact hl
    · rw [←he] at hht
      linarith
  have hhi:h<a := by
    rcases lt_or_eq_of_le hh.2 with hl|he
    · exact hl
    · rw [he] at hht
      linarith
  refine ⟨h,⟨abs_lt.mpr ⟨hlo,hhi⟩,hht⟩,?_⟩
  intro k hk
  exact (clock_strictMono hθ hab hderiv).injOn
    ⟨(abs_lt.mp hk.1).1.le,(abs_lt.mp hk.1).2.le⟩ hh (hk.2.trans hht.symm)
end Poincare4D.ActualRoundedRetainedTorus
