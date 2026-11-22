import B2SLiteralHeight
import B2SLiteralOrbit
import B2SBirthIndex
import DifferentialGeometry.Topology.Morse.Strip.Foundations.RelativePerturbation

noncomputable section
open Set Filter
open scoped ContDiff Manifold Topology
namespace Poincare4D.B2S
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

/-- The continuous bump attains every value in its prescribed interval. -/
theorem LiteralSupportedHeight.bump_image {V : Set E5} (D : LiteralSupportedHeight V) :
    range D.bump = Icc (0 : ℝ) 1 := by
  have hcompact := D.compact.image (continuous_apply (0 : Fin 5))
  obtain ⟨m,hm⟩ := hcompact.bddAbove
  have hq : axis (m+1) ∉ D.K := by
    intro h
    have hm' := hm ⟨axis (m+1),h,rfl⟩
    change axis (m+1) 0 ≤ m at hm'
    norm_num [axis] at hm'
  have hzero : D.bump (axis (m+1)) = 0 := D.support hq
  obtain ⟨O,_,hseg,hb⟩ := D.core
  have hone : D.bump (axis 0) = 1 :=
    hb (hseg ⟨0,⟨by linarith [D.positive], D.positive.le⟩,rfl⟩)
  apply Subset.antisymm
  · rintro z ⟨x,rfl⟩
    exact D.bump_range x
  · simpa only [hzero,hone] using
      intermediate_value_univ (axis (m+1)) (axis 0) D.bump_smooth.continuous

theorem LiteralSupportedHeight.eq_birth_near_axis {V : Set E5}
    (D : LiteralSupportedHeight V) {t : ℝ} (ht : t ∈ Icc (-D.r) D.r) :
    D.h =ᶠ[𝓝 (axis t)] birth (3*D.r^2) := by
  obtain ⟨O,hO,hseg,hb⟩ := D.core
  exact Filter.mem_of_superset (hO.mem_nhds (hseg ⟨t,ht,rfl⟩)) fun x hx => by
    change D.h x = birth (3*D.r^2) x
    rw [D.formula, show D.bump x = 1 from hb hx]
    ring

theorem LiteralSupportedHeight.hessian_on_segment {V : Set E5}
    (D : LiteralSupportedHeight V) {t : ℝ} (ht : t ∈ Icc (-D.r) D.r) :
    hessianAt 𝓘(ℝ,E5) D.h (axis t) = hessianAt 𝓘(ℝ,E5) (birth (3*D.r^2)) (axis t) := by
  unfold hessianAt
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
  exact MorseExistence.chartHessianAt_congr (D.eq_birth_near_axis ht)

private theorem birth_hessian_separating (s t : ℝ) (ht : t ≠ 0) :
    (QuadraticMap.associated (R := ℝ) (chartHessianAt (birth s) (axis t))).SeparatingLeft := by
  have hc : ContDiffAt ℝ 2 (birth s) (axis t) :=
    ((birth_smooth s).of_le (by simp)).contDiffAt
  rw [MorseExistence.separatingLeft_assoc_iff hc]
  intro v hv
  funext i
  have hh := hv (Pi.single i 1)
  rw [birth_second] at hh
  fin_cases i <;> simp [axis] at hh ⊢
  · exact hh.resolve_left ht
  all_goals linarith

theorem LiteralSupportedHeight.nondegenerate {V : Set E5} (D : LiteralSupportedHeight V)
    {x : E5} (hx : fderiv ℝ D.h x = 0) :
    IsNondegenerateCriticalPointAt 𝓘(ℝ,E5) D.h x := by
  have hd : IsCriticalPointAt 𝓘(ℝ,E5) D.h x := by
    rw [IsCriticalPointAt,mfderiv_eq_fderiv,hx]
    simp
  obtain ⟨t,ht,hne,rfl⟩ : ∃ t ∈ Icc (-D.r) D.r, t ≠ 0 ∧ x = axis t := by
    rcases (D.critical_exact x).mp hx with h | h
    · exact ⟨D.r,⟨by linarith [D.positive],le_rfl⟩,D.positive.ne',h⟩
    · exact ⟨-D.r,⟨le_rfl,by linarith [D.positive]⟩,neg_ne_zero.mpr D.positive.ne',h⟩
  refine ⟨hd,?_⟩
  change (QuadraticMap.associated (R := ℝ) (hessianAt 𝓘(ℝ,E5) D.h (axis t))).SeparatingLeft
  rw [D.hessian_on_segment ht]
  unfold hessianAt
  simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
    using birth_hessian_separating (3*D.r^2) t hne

theorem LiteralSupportedHeight.index_two {V : Set E5} (D : LiteralSupportedHeight V) :
    morseIndex 𝓘(ℝ,E5) D.h (axis D.r) = 2 := by
  unfold morseIndex
  rw [D.hessian_on_segment ⟨by linarith [D.positive],le_rfl⟩]
  exact birth_index_two D.positive

theorem LiteralSupportedHeight.index_three {V : Set E5} (D : LiteralSupportedHeight V) :
    morseIndex 𝓘(ℝ,E5) D.h (axis (-D.r)) = 3 := by
  unfold morseIndex
  rw [D.hessian_on_segment ⟨le_rfl,by linarith [D.positive]⟩]
  exact birth_index_three D.positive

/-- The unstable coordinates are 1 and 2. The stable coordinates are 3 and 4. -/
theorem literal_transverse_split (v : E5) (hv : v 0 = 0) :
    ∃ a b : Fin 2 → ℝ, v = fun i => if i = 1 then a 0 else if i = 2 then a 1 else
      if i = 3 then b 0 else if i = 4 then b 1 else 0 := by
  refine ⟨![v 1,v 2], ![v 3,v 4], ?_⟩
  funext i
  fin_cases i <;> simp [hv]

/-- Assemble the frozen record with the same radius, bump, compact set and height. -/
def LiteralSupportedHeight.toLocalBirth {V : Set E5} (D : LiteralSupportedHeight V) :
    LocalBirth V where
  r := D.r
  positive := D.positive
  bump := D.bump
  bump_smooth := D.bump_smooth
  bump_range := D.bump_range
  K := D.K
  compact := D.compact
  inside := D.inside
  support := D.support
  core := D.core
  h := D.h
  formula := D.formula
  smooth := D.smooth
  outside := D.outside
  critical_exact := D.critical_exact
  nondegenerate := fun _ hx => D.nondegenerate hx
  index_two := D.index_two
  index_three := D.index_three
  gamma := literalOrbit D.r
  equation := literalOrbit_equation D.r
  in_core := fun t => by
    obtain ⟨_,_,hseg,hb⟩ := D.core
    exact hb (hseg (literalOrbit_in_segment D.positive t))
  limits := literalOrbit_limits D.positive
  unique := literalOrbit_unique D.positive
  transverse := literal_transverse_split

theorem literal_b2s4 : B2S4 := by
  intro V hV h0
  obtain ⟨D⟩ := literal_supported_height V hV h0
  exact ⟨D.toLocalBirth⟩

end Poincare4D.B2S
