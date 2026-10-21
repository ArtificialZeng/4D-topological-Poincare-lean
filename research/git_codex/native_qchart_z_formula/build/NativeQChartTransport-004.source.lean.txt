import NativeQZScale

/-! Actual q-chart product transport and the derivative of the explicit
level-lift scale. The generic coordinate-product proof is reused from the
source-bound DeepSeek/Codex CP2 candidate, not rebuilt with the reference's
boundaryless ambient model. No desired transport identity is assumed. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.QChartTransport
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets NativeQChartZTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Public source port of the already compiled CP2 coordinate-product invariant.
Its supplier is private, so this small generic utility preserves that proof
with DeepSeek/Codex attribution. It is not counted as independent new geometry. -/
theorem coordinate_product_const {n k : ℕ} (hk : k≤n) {r₀ : ℝ}
    {γ : ℝ→Fin n→ℝ} {t₀ t₁ : ℝ}
    (hγ : ∀ t∈Icc t₀ t₁, HasDerivAt γ (ModelField.modelField k r₀ (γ t)) t)
    (i : Fin k) (j : Fin (n-k)) :
    ∀ t∈Icc t₀ t₁, negPart hk (γ t) i*posPart hk (γ t) j =
      negPart hk (γ t₀) i*posPart hk (γ t₀) j := by
  have hd : ∀ t∈Icc t₀ t₁,
      HasDerivAt (fun s => negPart hk (γ s) i*posPart hk (γ s) j) 0 t := by
    intro t ht
    have hn : HasDerivAt (fun s => negPart hk (γ s) i)
        (ModelField.theta r₀ (γ t)*negPart hk (γ t) i) t := by
      have H := (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t
        (ModelField.hasDerivAt_negPart_curve hk hγ ht)
      refine H.congr_deriv ?_
      simp
    have hp : HasDerivAt (fun s => posPart hk (γ s) j)
        (-(ModelField.theta r₀ (γ t)*posPart hk (γ t) j)) t := by
      have H := (EuclideanSpace.proj j).hasFDerivAt.comp_hasDerivAt t
        (ModelField.hasDerivAt_posPart_curve hk hγ ht)
      refine H.congr_deriv ?_
      simp
    have H := hn.mul hp
    convert H using 1; ring
  refine constant_of_has_deriv_right_zero (HasDerivAt.continuousOn hd) fun t ht => ?_
  exact (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt

/-- Pure finite-dimensional linear algebra, ported verbatim from reference
CancelTransverse.solve_transport; independent of the ambient manifold model. -/
theorem solve_transport {k m : ℕ} {u u' : EuclideanSpace ℝ (Fin k)}
    {v v' : EuclideanSpace ℝ (Fin m)} {κ : ℝ} (hu : u ≠ 0)
    (hprod : ∀ i j, u' i*v j+u i*v' j = -κ*(u i*v j))
    (hlev : inner ℝ v v'=inner ℝ u u') (hv0 : v=0 → u'=0 ∧ v'=0) :
    u'=(-κ*(‖v‖^2/(‖u‖^2+‖v‖^2))) • u ∧
      v'=(-κ*(‖u‖^2/(‖u‖^2+‖v‖^2))) • v := by
  by_cases hv : v=0
  · obtain ⟨h1,h2⟩ := hv0 hv
    subst hv
    simp [h1,h2]
  obtain ⟨i₀,hi₀⟩ : ∃ i, u i≠0 := by
    by_contra h
    push Not at h
    exact hu (by ext i; simp [h i])
  obtain ⟨j₀,hj₀⟩ : ∃ j, v j≠0 := by
    by_contra h
    push Not at h
    exact hv (by ext j; simp [h j])
  set α : ℝ := -κ-v' j₀/v j₀ with hα
  set β : ℝ := -κ-u' i₀/u i₀ with hβ
  have hu' : u'=α • u := by
    ext i
    have h := hprod i j₀
    simp only [PiLp.smul_apply,smul_eq_mul,hα]
    field_simp
    linarith
  have hv' : v'=β • v := by
    ext j
    have h := hprod i₀ j
    simp only [PiLp.smul_apply,smul_eq_mul,hβ]
    field_simp
    linarith
  have hsum : α+β = -κ := by
    have h := hprod i₀ j₀
    rw [hu',hv'] at h
    simp only [PiLp.smul_apply,smul_eq_mul] at h
    have h' : (α+β+κ)*(u i₀*v j₀)=0 := by linarith
    rcases mul_eq_zero.1 h' with h''|h''
    · linarith
    · exact absurd h'' (mul_ne_zero hi₀ hj₀)
  have hlev' : β*‖v‖^2=α*‖u‖^2 := by
    rw [hu',hv',inner_smul_right,inner_smul_right,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq] at hlev
    exact hlev
  have hpos : 0<‖u‖^2+‖v‖^2 := by
    have H : 0<‖u‖ := norm_pos_iff.2 hu
    positivity
  have hαv : α = -κ*(‖v‖^2/(‖u‖^2+‖v‖^2)) := by
    field_simp
    nlinarith [hsum,hlev']
  have hβv : β = -κ*(‖u‖^2/(‖u‖^2+‖v‖^2)) := by
    field_simp
    nlinarith [hsum,hlev']
  exact ⟨by rw [hu',hαv],by rw [hv',hβv]⟩

section Actual
variable {crit : Finset (CappedCylinder (U:Set P))}
  {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
  {q : CappedCylinder (U:Set P)} (hq : q∈crit)

/-- The literal scale of a negative/positive coordinate product under the
actual q-level lift. -/
def transverseScale (c₂ ν : ℝ) (x : CappedCylinder (U:Set P)) (r : ℝ) : ℝ :=
  Real.sqrt (Real.exp (-2*r)*‖nativeTransverseZeta F hq c₂ x‖^2+2*ν) /
    Real.sqrt (‖nativeTransverseZeta F hq c₂ x‖^2+2*ν)*Real.exp (-r)

theorem transverseScale_zero {c₂ ν : ℝ} (hν : 0<ν) (x : CappedCylinder (U:Set P)) :
    transverseScale F hq c₂ ν x 0=1 := by
  unfold transverseScale
  rw [mul_zero,Real.exp_zero,one_mul,neg_zero,Real.exp_zero,mul_one,
    div_self (Real.sqrt_ne_zero'.2 (by positivity))]

theorem hasDerivAt_transverseScale {c₂ ν : ℝ} (hν : 0<ν) (x : CappedCylinder (U:Set P)) :
    HasDerivAt (transverseScale F hq c₂ ν x) (-qTransportKappa F hq c₂ ν x) 0 := by
  set A := ‖nativeTransverseZeta F hq c₂ x‖^2 with hA
  have hA0 : 0≤A := by positivity
  have hB : 0<A+2*ν := by positivity
  have h1 : HasDerivAt (fun r : ℝ => Real.exp (-2*r)) (-2) 0 := by
    have H := (Real.hasDerivAt_exp (-2*0)).comp (0:ℝ)
      ((hasDerivAt_id (0:ℝ)).const_mul (-2))
    refine H.congr_deriv ?_
    simp
  have h2 : HasDerivAt (fun r : ℝ => Real.exp (-2*r)*A+2*ν) (-2*A) 0 :=
    (h1.mul_const A).add_const _
  have h3 := h2.sqrt (by simp only [mul_zero,Real.exp_zero,one_mul,ne_eq]; positivity)
  have h4 : HasDerivAt (fun r : ℝ => Real.exp (-r)) (-1) 0 := by
    have H := (Real.hasDerivAt_exp (-0)).comp (0:ℝ) (hasDerivAt_neg (0:ℝ))
    refine H.congr_deriv ?_
    simp
  have h5 := (h3.div_const (Real.sqrt (A+2*ν))).mul h4
  refine h5.congr_deriv ?_
  have hs : Real.sqrt (Real.exp (-2*0)*A+2*ν)=Real.sqrt (A+2*ν) := by simp
  rw [hs,neg_zero,Real.exp_zero]
  unfold qTransportKappa
  have hsq : Real.sqrt (A+2*ν)^2=A+2*ν := Real.sq_sqrt hB.le
  have hsp : 0<Real.sqrt (A+2*ν) := Real.sqrt_pos.2 hB
  field_simp
  nlinarith [hsq]

theorem product_levelLift (c₂ ν : ℝ) (x : CappedCylinder (U:Set P)) (r : ℝ)
    (i : Fin (D.chart q hq).k) (j : Fin (5-(D.chart q hq).k)) :
    negPart (D.chart q hq).hk (nativeTransverseLevelLift (D:=D) hq ν r
      (nativeTransverseCoordinates F hq c₂ x)) i *
    posPart (D.chart q hq).hk (nativeTransverseLevelLift (D:=D) hq ν r
      (nativeTransverseCoordinates F hq c₂ x)) j =
      transverseScale F hq c₂ ν x r *
        (negPart (D.chart q hq).hk (nativeTransverseCoordinates F hq c₂ x) i *
          posPart (D.chart q hq).hk (nativeTransverseCoordinates F hq c₂ x) j) := by
  rw [TransverseField.negPart_lev,TransverseField.posPart_lev]
  simp only [PiLp.smul_apply,smul_eq_mul]
  unfold transverseScale nativeTransverseZeta
  ring

/-- Coordinate products are preserved along the actual deformed q-flow
segment, by its actual model ODE, not by a reference replacement flow. -/
theorem product_invariant_deformation {c₂ ν : ℝ} {x : CappedCylinder (U:Set P)} {r : ℝ}
    (hr : morseNorm 5 (nativeTransverseLevelLift (D:=D) hq ν r
      (nativeTransverseCoordinates F hq c₂ x))<D.rm q hq)
    (hseg : ∀ s∈uIcc 0 (c₂-g x), F.flow s ((D.chart q hq).χ
      (nativeTransverseLevelLift (D:=D) hq ν r (nativeTransverseCoordinates F hq c₂ x))) ∈
        (D.chart q hq).χ '' {z | morseNorm 5 z<D.rm q hq})
    (i : Fin (D.chart q hq).k) (j : Fin (5-(D.chart q hq).k)) :
    negPart (D.chart q hq).hk ((D.chart q hq).χ.symm
      (nativeLevelDeformation F hq c₂ ν r x)) i *
    posPart (D.chart q hq).hk ((D.chart q hq).χ.symm
      (nativeLevelDeformation F hq c₂ ν r x)) j =
      negPart (D.chart q hq).hk (nativeTransverseLevelLift (D:=D) hq ν r
        (nativeTransverseCoordinates F hq c₂ x)) i *
      posPart (D.chart q hq).hk (nativeTransverseLevelLift (D:=D) hq ν r
        (nativeTransverseCoordinates F hq c₂ x)) j := by
  have hγ := F.hasDerivAt_symm_flow_Icc (p:=q) hq
    (x:=(D.chart q hq).χ (nativeTransverseLevelLift (D:=D) hq ν r
      (nativeTransverseCoordinates F hq c₂ x)))
    (t₀:=min 0 (c₂-g x)) (t₁:=max 0 (c₂-g x)) hseg
  have hconst := coordinate_product_const (D.chart q hq).hk hγ i j
  have h0 := hconst 0 left_mem_uIcc
  have hT := hconst (c₂-g x) right_mem_uIcc
  rw [F.flow_zero,(D.chart q hq).χ.left_inv
    ((D.chart q hq).hsrc _ (hr.le.trans (D.hrm q hq).2))] at h0
  exact hT.trans h0.symm

theorem product_w_eq {lo hi c₂ ν : ℝ} (hν : 0<ν)
    {x : CappedCylinder (U:Set P)} (hx : x∈nativeTransverseTube F hq lo hi c₂)
    (hstay : ∀ s∈uIcc 0 (c₂-g x), F.flow s (F.π c₂ x)∈
      (D.chart q hq).χ '' {z | morseNorm 5 z<D.rm q hq})
    (i : Fin (D.chart q hq).k) (j : Fin (5-(D.chart q hq).k)) :
    negPart (D.chart q hq).hk ((D.chart q hq).χ.symm x) i *
      posPart (D.chart q hq).hk ((D.chart q hq).χ.symm x) j =
    negPart (D.chart q hq).hk (nativeTransverseCoordinates F hq c₂ x) i *
      posPart (D.chart q hq).hk (nativeTransverseCoordinates F hq c₂ x) j := by
  have hseg : ∀ s∈uIcc 0 (c₂-g x), F.flow s ((D.chart q hq).χ
      (nativeTransverseLevelLift (D:=D) hq ν 0 (nativeTransverseCoordinates F hq c₂ x))) ∈
      (D.chart q hq).χ '' {z | morseNorm 5 z<D.rm q hq} := by
    rw [TransverseField.lev_zero hq hν,(TransverseField.tube_w_spec F hq hx).2]
    exact hstay
  have H := product_invariant_deformation F hq (r:=0)
    (by rw [TransverseField.lev_zero hq hν]; exact (TransverseField.tube_w_spec F hq hx).1)
    hseg i j
  rw [TransverseField.G_zero F hq hν hx,TransverseField.lev_zero hq hν] at H
  exact H

theorem product_deformation_eq {lo hi c₂ ν : ℝ} (hν : 0<ν)
    {x : CappedCylinder (U:Set P)} (hx : x∈nativeTransverseTube F hq lo hi c₂) {r : ℝ}
    (hr : morseNorm 5 (nativeTransverseLevelLift (D:=D) hq ν r
      (nativeTransverseCoordinates F hq c₂ x))<D.rm q hq)
    (hseg : ∀ s∈uIcc 0 (c₂-g x), F.flow s ((D.chart q hq).χ
      (nativeTransverseLevelLift (D:=D) hq ν r (nativeTransverseCoordinates F hq c₂ x))) ∈
        (D.chart q hq).χ '' {z | morseNorm 5 z<D.rm q hq})
    (hstay : ∀ s∈uIcc 0 (c₂-g x), F.flow s (F.π c₂ x)∈
      (D.chart q hq).χ '' {z | morseNorm 5 z<D.rm q hq})
    (i : Fin (D.chart q hq).k) (j : Fin (5-(D.chart q hq).k)) :
    negPart (D.chart q hq).hk ((D.chart q hq).χ.symm
      (nativeLevelDeformation F hq c₂ ν r x)) i *
    posPart (D.chart q hq).hk ((D.chart q hq).χ.symm
      (nativeLevelDeformation F hq c₂ ν r x)) j =
      transverseScale F hq c₂ ν x r *
        (negPart (D.chart q hq).hk ((D.chart q hq).χ.symm x) i *
          posPart (D.chart q hq).hk ((D.chart q hq).χ.symm x) j) := by
  rw [product_invariant_deformation F hq hr hseg i j,product_levelLift,
    product_w_eq F hq hν hx hstay i j]

end Actual
end Poincare4D.NativeRelativeCriticalSwap.QChartTransport
