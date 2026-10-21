import NativeEndHeightProfileCalculus

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped ContDiff
open Poincare4D.NativeRelativeCriticalSwap.NativeCancelPhysicalEnds
namespace Poincare4D.NativeEndHeightProfileInverse

/-- The genuine global original-profile homeomorphism. -/
def profileHomeomorph (a b h : ℝ) (hh : 0<h) (hgap : 2*h<b-a) : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (endHeightProfile a b h)
    (profile_strictMono hh hgap) (profile_surjective hh hgap)).toHomeomorph

section Properties
variable {a b h : ℝ} (hh : 0<h) (hgap : 2*h<b-a)
local notation "J" => profileHomeomorph a b h hh hgap
include hh hgap

@[simp] theorem profileHomeomorph_apply (r : ℝ) : J r=endHeightProfile a b h r := rfl

theorem profileHomeomorph_strictMono : StrictMono J := profile_strictMono hh hgap

theorem profileHomeomorph_contDiff : ContDiff ℝ ∞ (J : ℝ→ℝ) := profile_contDiff hh hgap

theorem profileHomeomorph_symm_contDiff : ContDiff ℝ ∞ ((J).symm : ℝ→ℝ) := by
  apply (J).contDiff_symm_deriv (f':=deriv (endHeightProfile a b h))
  · intro r; exact ne_of_gt (profile_deriv_pos hh hgap r)
  · intro r
    change HasDerivAt (endHeightProfile a b h) (deriv (endHeightProfile a b h) r) r
    exact ((profile_contDiff hh hgap).differentiable (by simp) r).hasDerivAt
  · exact profileHomeomorph_contDiff hh hgap

theorem profileHomeomorph_symm_hasDerivAt (r : ℝ) :
    HasDerivAt ((J).symm : ℝ→ℝ) (deriv (endHeightProfile a b h) ((J).symm r))⁻¹ r := by
  apply (J).toOpenPartialHomeomorph.hasDerivAt_symm (by trivial)
    (ne_of_gt (profile_deriv_pos hh hgap ((J).symm r)))
  change HasDerivAt (endHeightProfile a b h)
    (deriv (endHeightProfile a b h) ((J).symm r)) ((J).symm r)
  exact ((profile_contDiff hh hgap).differentiable (by simp) ((J).symm r)).hasDerivAt

theorem profileHomeomorph_symm_deriv_pos (r : ℝ) : 0<deriv ((J).symm : ℝ→ℝ) r := by
  rw [(profileHomeomorph_symm_hasDerivAt hh hgap r).deriv]
  exact inv_pos.mpr (profile_deriv_pos hh hgap ((J).symm r))

theorem profileHomeomorph_eqOn : EqOn J id (Ioo a b)ᶜ := by
  intro r hr
  change endHeightProfile a b h r=r
  exact ite_eq_right hr

theorem profileHomeomorph_symm_eqOn : EqOn (J).symm id (Ioo a b)ᶜ := by
  intro r hr
  apply (J).injective
  rw [(J).apply_symm_apply]
  exact (profileHomeomorph_eqOn hh hgap hr).symm

theorem profileHomeomorph_mapsTo : MapsTo J (Ioo a b) (Ioo a b) := by
  have ha : J a=a := profileHomeomorph_eqOn hh hgap (by simp)
  have hb : J b=b := profileHomeomorph_eqOn hh hgap (by simp)
  intro r hr
  constructor
  · simpa only [ha] using profileHomeomorph_strictMono hh hgap hr.1
  · simpa only [hb] using profileHomeomorph_strictMono hh hgap hr.2

theorem profileHomeomorph_symm_mapsTo : MapsTo (J).symm (Ioo a b) (Ioo a b) := by
  have ha : J a=a := profileHomeomorph_eqOn hh hgap (by simp)
  have hb : J b=b := profileHomeomorph_eqOn hh hgap (by simp)
  intro r hr
  constructor
  · by_contra hn
    have H := (profileHomeomorph_strictMono hh hgap).monotone (not_lt.mp hn)
    have H' : r≤a := by simpa only [(J).apply_symm_apply,ha] using H
    exact not_le_of_gt hr.1 H'
  · by_contra hn
    have H := (profileHomeomorph_strictMono hh hgap).monotone (not_lt.mp hn)
    have H' : b≤r := by simpa only [(J).apply_symm_apply,hb] using H
    exact not_le_of_gt hr.2 H'

end Properties

/-- Exact frozen original-profile target, without any new small-collar bound. -/
theorem nativeEndHeightProfileInverseTarget_holds : nativeEndHeightProfileInverseTarget := by
  intro a b h hh hgap
  refine ⟨profileHomeomorph a b h hh hgap,(fun r=>rfl),
    profileHomeomorph_strictMono hh hgap, profileHomeomorph_contDiff hh hgap,
    profileHomeomorph_symm_contDiff hh hgap,?_,profileHomeomorph_symm_deriv_pos hh hgap,
    profileHomeomorph_eqOn hh hgap,profileHomeomorph_symm_eqOn hh hgap,
    profileHomeomorph_mapsTo hh hgap,profileHomeomorph_symm_mapsTo hh hgap⟩
  exact profile_deriv_pos hh hgap

end Poincare4D.NativeEndHeightProfileInverse
