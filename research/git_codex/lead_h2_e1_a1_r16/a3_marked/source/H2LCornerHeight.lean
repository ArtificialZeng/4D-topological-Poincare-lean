import H2LCanonicalA2
import Mathlib.Analysis.Calculus.Deriv.Comp

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2L
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F NativeComparisonTransport DifferentialGeometry.Topology
open CompactTriadInterface (triadModel)

private theorem directional_zero_on_ray {g : ShellE → ℝ} {z v : ShellE}
    (hg : DifferentiableAt ℝ g z)
    (he : ∀ᶠ t : ℝ in 𝓝[Ici 0] (0 : ℝ), g (z+t • v) = 0) :
    fderiv ℝ g z v = 0 := by
  have hline : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hd := hg.hasFDerivAt.comp_hasDerivWithinAt_of_eq (x := (0:ℝ))
    (hline.hasDerivWithinAt (s := Ici 0)) (by simp)
  have hconst : HasDerivWithinAt (fun t : ℝ => g (z+t • v)) 0 (Ici 0) 0 := by
    exact (hasDerivWithinAt_const _ _ _).congr_of_eventuallyEq_of_mem he (show (0 : ℝ) ∈ Ici (0 : ℝ) from by simp)
  exact (uniqueDiffWithinAt_Ici (0:ℝ)).eq_deriv _ hd hconst

/-- A regular scalar cannot be constant on both axes of a full
quadrant germ. This tests the ordinary ambient derivative. -/
theorem cornerHeight_zero {g : ShellE → ℝ} {z : ShellE} {A : Set ShellE}
    (hg : DifferentiableAt ℝ g z) (hA : IsOpen A) (hz : z ∈ A)
    (h₁ : z.1 0 = 0) (h₂ : z.2 0 = 0)
    (haxis : ∀ y ∈ A, y ∈ range triadModel →
      (y.1 0 = 0 ∨ y.2 0 = 0) → g y = 0) :
    fderiv ℝ g z = 0 := by
  let L := fderiv ℝ g z
  have hzv (v : ShellE) (v₁ : 0 ≤ v.1 0) (v₂ : 0 ≤ v.2 0)
      (hv : v.1 0 = 0 ∨ v.2 0 = 0) : L v = 0 := by
    apply directional_zero_on_ray hg
    have hmem : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), z+t • v ∈ A := by
      apply ContinuousAt.preimage_mem_nhds
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      simpa using hA.mem_nhds hz
    filter_upwards [mem_nhdsWithin_of_mem_nhds hmem, self_mem_nhdsWithin] with t ht htp
    have htp' : 0 ≤ t := htp
    have hread₁ : (z+t • v).1 0 = t * v.1 0 := by
      change (z.1 + t • v.1) 0 = _
      simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,h₁,zero_add]
    have hread₂ : (z+t • v).2 0 = t * v.2 0 := by
      change (z.2 + t • v.2) 0 = _
      simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,h₂,zero_add]
    apply haxis _ ht
    · rw [mem_triad_range,hread₁,hread₂]
      exact ⟨mul_nonneg htp' v₁,mul_nonneg htp' v₂⟩
    · rw [hread₁,hread₂]
      exact hv.elim (fun h => Or.inl (by rw [h,mul_zero])) (fun h => Or.inr (by rw [h,mul_zero]))
  have hleft (v : Euclidean4) : L (v,0) = 0 := by
    by_cases hv : 0 ≤ v 0
    · exact hzv _ hv (by simp) (Or.inr (by simp))
    · have h : L (-(v,0)) = 0 := hzv _ (by change 0 ≤ (-v) 0; simpa using (le_of_lt (lt_of_not_ge hv)))
        (by simp) (Or.inr (by simp))
      simpa only [map_neg,neg_eq_zero] using h
  have hright (v : EuclideanSpace ℝ (Fin 1)) : L (0,v) = 0 := by
    by_cases hv : 0 ≤ v 0
    · exact hzv _ (by simp) hv (Or.inl (by simp))
    · have h : L (-(0,v)) = 0 := hzv _ (by simp)
        (by change 0 ≤ (-v) 0; simpa using (le_of_lt (lt_of_not_ge hv))) (Or.inl (by simp))
      simpa only [map_neg,neg_eq_zero] using h
  apply ContinuousLinearMap.ext
  intro v
  change L v = 0
  rw [show v = (v.1,0)+(0,v.2) from (by simp),map_add,hleft,hright,add_zero]

theorem interior_quadrant :
    interior (range (triadModel : ModelWithCorners ℝ ShellE _)) =
      {z | 0 < z.1 0 ∧ 0 < z.2 0} := by
  have h : range (triadModel : ModelWithCorners ℝ ShellE _) =
      range (𝓡∂ 4) ×ˢ range (𝓡∂ 1) := by
    ext z
    rw [mem_triad_range,range_modelWithCornersEuclideanHalfSpace,range_modelWithCornersEuclideanHalfSpace]
    rfl
  rw [h,interior_prod_eq,interior_range_modelWithCornersEuclideanHalfSpace,
    interior_range_modelWithCornersEuclideanHalfSpace]
  rfl

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- A full Euclidean chart of the literal carrier near a pushed corner.
Both adjacent facets are required to lie in the same horizontal mark. -/
theorem no_boundaryData_of_one_mark_quadrant {Z : RelTriad U} {x : W U}
    (E : PartialDiffeomorph nativeModel shellEuclidean (W U) ShellE ∞)
    (hx : x ∈ E.source) (h₁ : (E x).1 0 = 0) (h₂ : (E x).2 0 = 0)
    (hC : ∀ y ∈ E.source, y ∈ Z.carrier ↔ E y ∈ range triadModel)
    (hL : ∀ y ∈ E.source, y ∈ frontier Z.carrier → y ∈ Z.lower) :
    IsEmpty (B2S.BoundaryData Z) := by
  constructor
  intro D
  let g : ShellE → ℝ := D.base ∘ E.symm
  have htarget : E x ∈ E.target := E.map_source hx
  have hgc : ContMDiffOn shellEuclidean 𝓘(ℝ) ∞ g E.target :=
    D.smooth.comp_contMDiffOn E.symm.contMDiffOn
  have hgd : DifferentiableAt ℝ g (E x) :=
    (contMDiffAt_iff_contDiffAt.mp
      (hgc.contMDiffAt (E.open_target.mem_nhds htarget))).differentiableAt (by simp)
  have hfront (z : ShellE) (hz : z ∈ E.target) (hq : z ∈ range triadModel)
      (haxis : z.1 0 = 0 ∨ z.2 0 = 0) :
      E.symm z ∈ frontier Z.carrier := by
    have hs : E.symm z ∈ E.source := E.map_target hz
    have he : E (E.symm z) = z := E.right_inv hz
    have hqr : E (E.symm z) ∈ range triadModel := he.symm ▸ hq
    have hmem : E.symm z ∈ Z.carrier := (hC _ hs).2 hqr
    refine ⟨subset_closure hmem,?_⟩
    intro hint
    have hNear : ∀ᶠ u in 𝓝 z, E.symm u ∈ Z.carrier :=
      (E.toOpenPartialHomeomorph.symm.continuousOn.continuousAt (E.open_target.mem_nhds hz))
        (mem_interior_iff_mem_nhds.mp hint)
    have hlocal : range (triadModel : ModelWithCorners ℝ ShellE _) ∈ 𝓝 z := by
      filter_upwards [hNear,E.open_target.mem_nhds hz] with u hu hut
      have heq : E (E.symm u) = u := E.right_inv hut
      exact heq ▸ (hC _ (E.map_target hut)).1 hu
    have hh := mem_interior_iff_mem_nhds.mpr hlocal
    rw [interior_quadrant] at hh
    rcases haxis with h | h
    · exact hh.1.ne' h
    · exact hh.2.ne' h
  have haxis_g (z : ShellE) (hz : z ∈ E.target) (hq : z ∈ range triadModel)
      (ha : z.1 0 = 0 ∨ z.2 0 = 0) : g z = 0 :=
    D.lower _ (hL _ (E.map_target hz) (hfront z hz hq ha))
  have hzero := cornerHeight_zero hgd E.open_target htarget h₁ h₂ haxis_g
  have hxe : E.symm (E x) = x := E.left_inv hx
  have hq₀ : E x ∈ range triadModel := (mem_triad_range _).2 ⟨h₁.ge,h₂.ge⟩
  have hfx : x ∈ frontier Z.carrier := hxe ▸ hfront (E x) htarget hq₀ (Or.inl h₁)
  have hxL := hL x hx hfx
  have hxN : x ∈ D.N := D.faces_in (by rw [Z.boundary_eq]; exact Or.inl (Or.inl hxL))
  apply (D.regular x ⟨hxN,Z.compact.isClosed.frontier_subset hfx⟩)
  have heq : g ∘ E =ᶠ[𝓝 x] D.base := by
    filter_upwards [E.open_source.mem_nhds hx] with y hy
    exact congrArg D.base (E.left_inv hy)
  have heD := (E.contMDiffOn.contMDiffAt (E.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hcomp := mvfderiv_comp x hgd.mdifferentiableAt heD
  rw [mvfderiv_eq_fderiv,hzero] at hcomp
  unfold Morse.IsCriticalPointAt
  apply ContinuousLinearMap.ext
  intro v
  have hh := congrArg (fun L : ShellE →L[ℝ] ℝ => L v) (heq.mfderiv_eq
    (I := nativeModel) (I' := 𝓘(ℝ)))
  exact hh.symm.trans (congrArg (fun L : ShellE →L[ℝ] ℝ => L v) hcomp)

end Poincare4D.H2L
