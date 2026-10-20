import NormalProductDynamics

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualTubeParallelAmbientIsotopy
open ActualSmoothMorseNormalProducts NormalTubeParallelTransversality
  DifferentialGeometry.Topology

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (hr : 0<r) (a : E2)

/-- The actual compact core in the SAME original tube. -/
def tubeCore : Set X := wholeTube O T '' normalClosedProduct (r:=r) (3*r/4)

theorem tubeCore_subset : tubeCore O T⊆O := by
  rintro x ⟨w,_hw,rfl⟩
  exact (T w).property

include hr in
theorem tubeCore_compact : IsCompact (tubeCore O T) :=
  (normalClosedProduct_compact (r:=r) (δ:=3*r/4) (by linarith)).image
    (wholeTube_continuous O T)

/-- Conjugation by the actual old whole tube, not a new ambient chart. -/
def sameTubeDiffeomorph (t : ℝ) : O ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ O :=
  T.symm.trans ((normalProductDiffeomorph r hr a t).trans T)

@[simp] theorem sameTubeDiffeomorph_apply (t : ℝ) (x : O) :
    sameTubeDiffeomorph O T hr a t x=T (normalProductDiffeomorph r hr a t (T.symm x)) := rfl

/-- The genuine conjugated map is literally identity off the one compact core. -/
theorem sameTubeDiffeomorph_stationary (x : O) (hx : x.val∉tubeCore O T) (t : ℝ) :
    sameTubeDiffeomorph O T hr a t x=x := by
  have hn : 3*r/4≤‖(T.symm x).1.val‖ := by
    by_contra! hlt
    apply hx
    refine ⟨T.symm x,hlt.le,?_⟩
    exact congrArg Subtype.val (T.apply_symm_apply x)
  rw [sameTubeDiffeomorph_apply,normalProductDiffeomorph_stationary r hr a _ hn,T.apply_symm_apply]

theorem sameTubeDiffeomorph_zero (x : O) : sameTubeDiffeomorph O T hr a 0 x=x := by
  rw [sameTubeDiffeomorph_apply,normalProductDiffeomorph_zero,T.apply_symm_apply]

/-- True joint C∞ of the conjugated actual product dynamics. -/
theorem sameTubeDiffeomorph_joint_smooth :
    ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) (𝓡∂ 4) ∞
      (fun p : O×ℝ=>sameTubeDiffeomorph O T hr a p.2 p.1) := by
  exact T.contMDiff.comp ((normalProductDiffeomorph_joint_smooth r hr a).comp
    ((T.symm.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))

/-- Exact entire old zero-section track in the SAME original tube. -/
theorem sameTubeDiffeomorph_zero_section (ha : ‖a‖<r/4)
    (t : ℝ) (ht : t∈Icc 0 1) (u : CellBoundary 3) :
    sameTubeDiffeomorph O T hr a t (T (⟨0,by simpa only [norm_zero] using hr⟩,u))=
      T (⟨t•a,by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
        have hmul := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg a)
        nlinarith⟩,u) := by
  rw [sameTubeDiffeomorph_apply,T.symm_apply_apply]
  congr 1
  apply Prod.ext
  · apply Subtype.ext
    exact normalProductDiffeomorph_zero_section r hr a ha t ht u
  · rfl

end Poincare4D.ActualTubeParallelAmbientIsotopy
