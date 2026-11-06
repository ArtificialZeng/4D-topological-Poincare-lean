import NativeWhitneyPipingSourceArcLiteral
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Compactness.Compact
import Mathlib.Order.Interval.Set.Infinite

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped ContDiff unitInterval

namespace Poincare4D.ActualNativeWhitneyPipingSourceArc
open WholeWhitneyCollar (Plane lens upper lensUpper)
open CollarFillingInsertion (lens_frontier_iff)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualWholeWhitneyBoundarySection (complexLens)
open RegularSphereArcsTakeover (contDiff_arc hasDerivAt_arc deriv_arc_ne_zero)

/-- The literal polynomial lens is convex. The upper height gains the
nonnegative concavity correction a*b*(x-y)^2 under an affine mixture. -/
private theorem convex_original_plane_lens : Convex ℝ lens := by
  intro p hp q hq a b ha hb hab
  obtain ⟨⟨hp₀,hp₁⟩,⟨hp₂,hpUpper⟩⟩ := hp
  obtain ⟨⟨hq₀,hq₁⟩,⟨hq₂,hqUpper⟩⟩ := hq
  change a*p.1+b*q.1 ∈ Icc (0 : ℝ) 1 ∧
    a*p.2+b*q.2 ∈ Icc 0 ((a*p.1+b*q.1)*(1-(a*p.1+b*q.1)))
  refine ⟨⟨add_nonneg (mul_nonneg ha hp₀) (mul_nonneg hb hq₀),?_⟩,
    ⟨add_nonneg (mul_nonneg ha hp₂) (mul_nonneg hb hq₂),?_⟩⟩
  · calc
      a*p.1+b*q.1 ≤ a*1+b*1 :=
        add_le_add (mul_le_mul_of_nonneg_left hp₁ ha) (mul_le_mul_of_nonneg_left hq₁ hb)
      _ = 1 := by simpa using hab
  · have hGap :
        (a*p.1+b*q.1)*(1-(a*p.1+b*q.1)) =
          a*(p.1*(1-p.1))+b*(q.1*(1-q.1)) + a*b*(p.1-q.1)^2 := by
      rw [show b = 1-a by linarith]
      ring
    rw [hGap]
    exact (add_le_add (mul_le_mul_of_nonneg_left hpUpper ha)
      (mul_le_mul_of_nonneg_left hqUpper hb)).trans
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)))

theorem convex_piping_lens : Convex ℝ complexLens :=
  convex_original_plane_lens.linear_preimage planeCoordinates.toLinearMap

/-- A single small bending window keeps the moving first endpoint in the
open lens. Convexity then keeps the actual arc in the interior until its
second, literal upper-edge endpoint. -/
theorem piping_bending_window (p q : ℂ) (hp : p ∈ interior complexLens)
    (hq : q ∈ complexLens) :
    ∃ d : ℝ, 0 < d ∧ ∀ c ∈ Ioo (-d) d, ∀ t ∈ Ico (0 : ℝ) 1,
      WhitneyArcHints.arc p q c t ∈ interior complexLens := by
  let F : ℝ × ℝ → ℂ := fun z => p + ((z.1*z.2 : ℝ) : ℂ)*Complex.I*(q-p)
  have hF : Continuous F := by unfold F; fun_prop
  let O : Set (ℝ × ℝ) := F ⁻¹' interior complexLens
  have hO : IsOpen O := isOpen_interior.preimage hF
  have hZero : ({0} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 ⊆ O := by
    rintro ⟨c,t⟩ ⟨hc,_⟩
    have hc0 : c = 0 := mem_singleton_iff.mp hc
    subst c
    change F (0,t) ∈ interior complexLens
    simpa [F] using hp
  obtain ⟨U,V,hU,_,hU₀,hV,hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hO hZero
  obtain ⟨d,hd,hdU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hU₀ (mem_singleton 0)))
  refine ⟨d,hd,?_⟩
  intro c hc t ht
  by_cases ht0 : t = 0
  · simpa [ht0] using hp
  have hcBall : c ∈ ball (0 : ℝ) d := by
    simpa only [mem_ball,Real.dist_eq,sub_zero,abs_lt,mem_Ioo] using hc
  have hFt : F (c,t) ∈ interior complexLens :=
    hUV ⟨hdU hcBall,hV ⟨ht.1,ht.2.le⟩⟩
  apply convex_piping_lens.openSegment_interior_self_subset_interior hFt hq
  refine ⟨1-t,t,sub_pos.mpr ht.2,lt_of_le_of_ne ht.1 (Ne.symm ht0),sub_add_cancel (1 : ℝ) t,?_⟩
  simp only [F,WhitneyArcHints.arc,WhitneyArcHints.coefficient,Complex.real_smul,
    Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
  ring

/-- Derivative of the actual upper parabola's signed height at the
literal endpoint, expressed in the original plane coordinates. -/
theorem piping_upper_height_derivative {γ : ℝ → ℂ} {w : ℂ} {t₀ : ℝ}
    (hγ : HasDerivAt γ w 1) (hEnd : γ 1 = planeCoordinates.symm (upper t₀)) :
    HasDerivAt (pipingUpperHeight ∘ γ)
      ((planeCoordinates w).2 - (1-2*t₀)*(planeCoordinates w).1) 1 := by
  let π₁ : ℂ →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp planeCoordinates.toContinuousLinearMap
  let π₂ : ℂ →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp planeCoordinates.toContinuousLinearMap
  have h₁ : HasDerivAt (fun t => (planeCoordinates (γ t)).1) (planeCoordinates w).1 1 :=
    π₁.hasFDerivAt.comp_hasDerivAt 1 hγ
  have h₂ : HasDerivAt (fun t => (planeCoordinates (γ t)).2) (planeCoordinates w).2 1 :=
    π₂.hasFDerivAt.comp_hasDerivAt 1 hγ
  have h := h₂.sub (h₁.mul ((hasDerivAt_const (x := (1 : ℝ)) (1 : ℝ)).sub h₁))
  have hX : (planeCoordinates (γ 1)).1 = t₀ := by
    rw [hEnd,planeCoordinates.apply_symm_apply]
    rfl
  change HasDerivAt (pipingUpperHeight ∘ γ)
    ((planeCoordinates w).2 -
      ((planeCoordinates w).1 * (1-(planeCoordinates (γ 1)).1) +
        (planeCoordinates (γ 1)).1 * (0-(planeCoordinates w).1))) 1 at h
  rw [hX] at h
  convert h using 1
  ring

theorem nativeWhitneyPipingSourceArcTarget_holds : nativeWhitneyPipingSourceArcTarget := by
  intro p t₀ hp ht₀ q B hB hpB hqB
  let v : ℝ → ℂ := fun c => (1 + ((c * (1 - 2 * (1 : ℝ)) : ℝ) : ℂ)*Complex.I)*(q-p)
  let slope : ℝ → ℝ := fun c =>
    (planeCoordinates (v c)).2 - (1-2*t₀)*(planeCoordinates (v c)).1
  have hqPlane : planeCoordinates q = upper t₀ := planeCoordinates.apply_symm_apply _
  let u : unitInterval := ⟨t₀,ht₀.1.le,ht₀.2.le⟩
  have hqL : q ∈ complexLens := by
    change planeCoordinates q ∈ lens
    rw [hqPlane]
    exact (lensUpper u).property
  have hqFront : upper t₀ ∈ frontier lens :=
    (lens_frontier_iff (lensUpper u)).mpr (Or.inr rfl)
  have hInter : planeCoordinates ⁻¹' interior lens = interior complexLens :=
    planeCoordinates.toHomeomorph.preimage_interior lens
  have hpPlane : planeCoordinates p ∈ interior lens := by
    have h : p ∈ planeCoordinates ⁻¹' interior lens := by rwa [hInter]
    exact h
  have hpq : p ≠ q := by
    intro he
    rw [he,hqPlane] at hpPlane
    exact hqFront.2 hpPlane
  let a := planeCoordinates p
  have ha : a ∈ lens := interior_subset hpPlane
  have hUpper : a.2 < a.1*(1-a.1) := by
    refine lt_of_le_of_ne ha.2.2 ?_
    intro he
    exact ((lens_frontier_iff ⟨a,ha⟩).mpr (Or.inr he)).2 hpPlane
  have hSlope₀ : 0 < slope 0 := by
    have hv₀ : v 0 = q-p := by simp [v]
    change 0 < (planeCoordinates (v 0)).2 - (1-2*t₀)*(planeCoordinates (v 0)).1
    rw [hv₀,planeCoordinates.map_sub,hqPlane]
    change 0 < (t₀*(1-t₀)-a.2) - (1-2*t₀)*(t₀-a.1)
    nlinarith [sq_nonneg (t₀-a.1)]
  have hV : Continuous v := by unfold v; fun_prop
  have hW : Continuous (planeCoordinates ∘ v) := planeCoordinates.continuous.comp hV
  have hSlope : Continuous slope := (continuous_snd.comp hW).sub
    (continuous_const.mul (continuous_fst.comp hW))
  let positive : Set ℝ := {c | 0 < slope c}
  have hPositive : IsOpen positive := isOpen_lt continuous_const hSlope
  obtain ⟨e,he,heSlope⟩ := Metric.mem_nhds_iff.mp (hPositive.mem_nhds hSlope₀)
  obtain ⟨d,hd,hWindow⟩ := piping_bending_window p q hp hqL
  let b := min d e
  have hb : 0 < b := lt_min hd he
  obtain ⟨c,hc,hBad⟩ := (Ioo_infinite (show -b < b by linarith)).exists_notMem_finite
    (hB.image (WhitneyArcHints.badParameter p q))
  have hcD : c ∈ Ioo (-d) d :=
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_left d e)) hc.1,hc.2.trans_le (min_le_left d e)⟩
  have hcE : c ∈ ball (0 : ℝ) e := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right d e)) hc.1,hc.2.trans_le (min_le_right d e)⟩
  let γ := WhitneyArcHints.arc p q c
  have hγ₀ : γ 0 = p := WhitneyArcHints.arc_zero p q c
  have hγ₁ : γ 1 = q := WhitneyArcHints.arc_one p q c
  have hγ : HasDerivAt γ (v c) 1 := hasDerivAt_arc p q c 1
  have hEnd := piping_upper_height_derivative hγ hγ₁
  have hqp : q-p ≠ 0 := sub_ne_zero.mpr hpq.symm
  refine ⟨γ,hγ₀,hγ₁,WhitneyArcHints.arc_injective hqp c,contDiff_arc p q c,
    deriv_arc_ne_zero hpq c,hWindow c hcD,?_,?_,?_⟩
  · intro t ht hHit
    by_cases ht0 : t = 0
    · exact hpB (by rwa [ht0,hγ₀] at hHit)
    by_cases ht1 : t = 1
    · exact hqB (by rwa [ht1,hγ₁] at hHit)
    apply hBad
    exact ⟨γ t,hHit,(WhitneyArcHints.bend_eq_bad_of_hit hqp
      ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),lt_of_le_of_ne ht.2 ht1⟩ rfl).symm⟩
  · rw [hγ.deriv]
    exact hEnd.deriv
  · rw [hEnd.deriv]
    exact heSlope hcE

end Poincare4D.ActualNativeWhitneyPipingSourceArc
#print axioms Poincare4D.ActualNativeWhitneyPipingSourceArc.nativeWhitneyPipingSourceArcTarget_holds
