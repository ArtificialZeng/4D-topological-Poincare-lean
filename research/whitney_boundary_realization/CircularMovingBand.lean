import BothBoundaryPatches

/-! The whole moving band is now patched to the actual curved stationary
coordinate at both ends. The upper-arc chart is constructed here, and the
partial inverse is only used on its true target before a relative smooth
extension. No desired corner chart or overlap equation is an input. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Poincare4D.WhitneyBoundaryRealization
open Set Filter Metric Topology Function CleanArcRealization
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

theorem exists_circular_moving_band {δ χ S : Plane → FourSpace}
    (hδ : ContDiff ℝ ∞ δ) (hχ : ContDiff ℝ ∞ χ) (hS : ContDiff ℝ ∞ S)
    (hclean : ∀ t∈Icc (-1 : ℝ) 1,LinearIndependent ℝ (boundaryColumns δ χ t))
    (hpm : 0 < volumeCovector (boundaryColumns δ χ (-1)) (fderiv ℝ S (-1 : Plane) Complex.I))
    (hpp : 0 < volumeCovector (boundaryColumns δ χ 1) (fderiv ℝ S (1 : Plane) Complex.I)) :
    ∃ E : PartialDiffeomorph 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) Plane Plane ∞,
      (E : Plane → Plane)=UpperArc.radial ∧
      (∀ t∈Icc (-1 : ℝ) 1,(t : Plane)∈E.source) ∧
    ∃ F : FourSpace → FourSpace,ContDiff ℝ ∞ F ∧
      (∀ z : Plane,F (z,0)=δ z) ∧
      (∀ p : FourSpace,p.2.im=0 → F p=movingBoundaryMap δ χ p) ∧
      (F=ᶠ[𝓝 (axis (-1))] circularCornerMap (inverseCircleRead E) δ χ S) ∧
      (F=ᶠ[𝓝 (axis 1)] circularCornerMap (inverseCircleRead E) δ χ S) ∧
      (∀ t∈Icc (-1 : ℝ) 1,
        IsLocalDiffeomorphAt 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞ F (axis t)) := by
  obtain ⟨E,εE,hεE,hE,hboxE,-,-⟩ := UpperArc.exists_chart
  have hEs (t : ℝ) (ht : t∈Icc (-1 : ℝ) 1) : (t : Plane)∈E.source := by
    exact hboxE t ht 0 (by simpa using hεE.le)
  let F₀ := movingBoundaryMap δ χ
  let FC := circularCornerMap (inverseCircleRead E) δ χ S
  let O : Set FourSpace := Prod.fst ⁻¹' E.target
  have hO : IsOpen O := E.open_target.preimage continuous_fst
  have hFC : ContDiffOn ℝ ∞ FC O :=
    contDiffOn_circularCornerMap hδ hχ hS E.open_target (contDiffOn_inverseCircleRead E)
  have hF₀ := contDiff_movingBoundaryMap hδ hχ
  have hEnd (e : ℝ) (he : e=-1 ∨ e=1) : axis e∈O := by
    have hei : e∈Icc (-1 : ℝ) 1 := by rcases he with rfl|rfl <;> norm_num
    have hm := E.map_source (hEs e hei)
    have hce : UpperArc.circle e=(e : Plane) := by rcases he with rfl|rfl <;> simp
    have hEe : E (e : Plane)=(e : Plane) := by rw [hE,UpperArc.radial_real,hce]
    change (e : Plane)∈E.target
    rwa [hEe] at hm
  have hRead (e : ℝ) (he : e=-1 ∨ e=1) : inverseCircleRead E (e : Plane)=e := by
    have hei : e∈Icc (-1 : ℝ) 1 := by rcases he with rfl|rfl <;> norm_num
    have hce : UpperArc.circle e=(e : Plane) := by rcases he with rfl|rfl <;> simp
    have hEe : E (e : Plane)=(e : Plane) := by rw [hE,UpperArc.radial_real,hce]
    have hh := congrArg Complex.re (E.left_inv (hEs e hei))
    change (E.symm (E (e : Plane))).re=e at hh
    rw [hEe] at hh
    exact hh
  have hCd (e : ℝ) (he : e=-1 ∨ e=1) : fderiv ℝ FC (axis e)=
      cornerDerivative (fderiv ℝ δ (e : Plane)) (fderiv ℝ χ (e : Plane)) (fderiv ℝ S (e : Plane)) := by
    have hr : DifferentiableAt ℝ (inverseCircleRead E) (e : Plane) :=
      ((contDiffOn_inverseCircleRead E).contDiffAt (E.open_target.mem_nhds (hEnd e he))).differentiableAt (by simp)
    have hd := hasFDerivAt_circularCornerMap hδ hχ hS (e : Plane) hr
    rw [hRead e he] at hd
    change fderiv ℝ (circularCornerMap (inverseCircleRead E) δ χ S) ((e : Plane),0)=_
    simpa only [Complex.ofReal_re] using hd.fderiv
  have h0d (t : ℝ) : fderiv ℝ F₀ (axis t)=
      movingBoundaryDerivative (fderiv ℝ δ (t : Plane)) (fderiv ℝ χ (t : Plane))
        (fourthDirection δ χ t) := by
    change fderiv ℝ (movingBoundaryMap δ χ) (boundaryAxis t)=_
    exact (hasFDerivAt_movingBoundaryMap hδ hχ t).fderiv
  obtain ⟨Fm,hFm,hmg,hmc,-,-⟩ := exists_relative_smooth_germ hF₀ hO hFC (axis (-1)) (hEnd (-1) (Or.inl rfl))
  obtain ⟨Fp,hFp,hpg,hpc,-,-⟩ := exists_relative_smooth_germ hF₀ hO hFC (axis 1) (hEnd 1 (Or.inr rfl))
  have hAX (t : ℝ) : FC (axis t)=F₀ (axis t) :=
    (circularCornerMap_zero _ δ χ S (t : Plane)).trans (movingBoundaryMap_zero δ χ (t : Plane)).symm
  have hZ (p : FourSpace) (hp : p.2.im=0) : FC p=F₀ p :=
    circularCornerMap_whole_moving _ δ χ S p hp
  have hreg (t : ℝ) (ht : t∈Icc (-1 : ℝ) 1) : Function.Injective (fderiv ℝ F₀ (axis t)) := by
    rw [h0d t]
    exact movingBoundaryDerivative_injective _ _ (hclean t ht)
  have hmConvex (s : ℝ) (hs : s∈Icc (0 : ℝ) 1) : Function.Injective
      ((1-s) • fderiv ℝ F₀ (axis (-1))+s • fderiv ℝ Fm (axis (-1))) := by
    rw [hmg.fderiv_eq,hCd (-1) (Or.inl rfl),h0d (-1)]
    apply convex_corner_derivatives_injective _ _ _ (hclean (-1) (by norm_num)) _ s hs
    simpa [boundaryColumns] using hpm
  have hpConvex (s : ℝ) (hs : s∈Icc (0 : ℝ) 1) : Function.Injective
      ((1-s) • fderiv ℝ F₀ (axis 1)+s • fderiv ℝ Fp (axis 1)) := by
    rw [hpg.fderiv_eq,hCd 1 (Or.inr rfl),h0d 1]
    apply convex_corner_derivatives_injective _ _ _ (hclean 1 (by norm_num)) _ s hs
    simpa [boundaryColumns] using hpp
  obtain ⟨F,hF,haxis,hfixed,hgermm,hgermp,hloc⟩ := exists_both_boundary_patches
    (Z:={p : FourSpace | p.2.im=0}) hF₀ hFm hFp
    (fun t => hmc _ (hAX t)) (fun t => hpc _ (hAX t))
    (fun p hp => hmc p (hZ p hp)) (fun p hp => hpc p (hZ p hp)) hreg hmConvex hpConvex
  refine ⟨E,hE,hEs,F,hF,?_,hfixed,hgermm.trans hmg,hgermp.trans hpg,hloc⟩
  intro z
  exact (hfixed (z,0) rfl).trans (movingBoundaryMap_zero δ χ z)

end Poincare4D.WhitneyBoundaryRealization
