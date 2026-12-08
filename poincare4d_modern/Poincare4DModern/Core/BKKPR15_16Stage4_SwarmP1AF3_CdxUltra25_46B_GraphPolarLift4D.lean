import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46B_LowGraphV3Scope4D
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected

/-! Polar lifts for arbitrary continuous nonzero first-coordinate graphs
fixed on the outer half collar. This discharges the auxiliary positive
radial lower bound, angular lift and angular upper bound of the low-radius
graph obstruction from the graph's intrinsic nonvanishing and continuity. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private lemma cdxUltra25_complex_coords_norm (v : Euc 2) :
    ‖(⟨v 0,v 1⟩ : ℂ)‖ = ‖v‖ := by
  have h : ‖(⟨v 0,v 1⟩ : ℂ)‖ ^ 2 = ‖v‖^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp [Real.norm_eq_abs,pow_two]
  nlinarith [norm_nonneg (⟨v 0,v 1⟩ : ℂ),norm_nonneg v]

private def cdxUltra25_unit_normal (v : Euc 2) : Euc 2 := ‖v‖⁻¹ • v

private theorem cdxUltra25_unit_normal_norm {v : Euc 2} (hv : v ≠ 0) :
    ‖cdxUltra25_unit_normal v‖ = 1 := by
  unfold cdxUltra25_unit_normal
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private lemma cdxUltra25_outside_preconnected {r : ℝ} (hr : 0 < r) :
    IsPreconnected {v : Euc 2 | r ≤ ‖v‖} := by
  let S : Set (Euc 2) := {0}ᶜ
  let f : Euc 2 → Euc 2 := fun v => max 1 (r / ‖v‖) • v
  have hrank : 1 < Module.rank ℝ (Euc 2) := by
    rw [← Module.finrank_eq_rank]
    norm_cast
    rw [finrank_euclideanSpace_fin]
    norm_num
  have hS : IsPreconnected S := (isPathConnected_compl_singleton_of_one_lt_rank hrank 0).isConnected.isPreconnected
  have hf : ContinuousOn f S := by
    unfold f
    have hconst : ContinuousOn (fun _ : Euc 2 => (1:ℝ)) S := continuousOn_const
    have hrConst : ContinuousOn (fun _ : Euc 2 => r) S := continuousOn_const
    exact (continuous_max.comp_continuousOn (hconst.prodMk
      (hrConst.div continuous_norm.continuousOn (fun v hv =>
        norm_ne_zero_iff.mpr (fun h => hv (Set.mem_singleton_iff.mpr h)))))).smul continuousOn_id
  have heq : f '' S = {v : Euc 2 | r ≤ ‖v‖} := by
    ext v
    constructor
    · rintro ⟨w,hw,rfl⟩
      have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr (fun h => hw (Set.mem_singleton_iff.mpr h))
      change r ≤ ‖max 1 (r / ‖w‖) • w‖
      rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _))]
      calc r = (r/‖w‖) * ‖w‖ := by field_simp
           _ ≤ max 1 (r/‖w‖) * ‖w‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) hw0.le
    · intro hv
      have hv0 : 0 < ‖v‖ := hr.trans_le hv
      refine ⟨v,fun hh => (norm_pos_iff.mp hv0) (Set.mem_singleton_iff.mp hh),?_⟩
      unfold f
      rw [max_eq_left ((div_le_one hv0).mpr hv),one_smul]
  rw [← heq]
  exact hS.image f hf

/-- Any nowhere-zero continuous graph fixed to the model value on the
outer half collar has a bounded normalized polar lift, with exact zero
angular correction on that collar. -/
theorem cdxUltra25_exists_graph_polar_lift
    (H : Euc 2 → Euc 2) (hH : Continuous H) (hne : ∀ w, H w ≠ 0)
    (hOuter : ∀ w, (63/128 : ℝ) ≤ ‖w‖ →
      H w = (63/64 : ℝ) • rotAngle2D (1/16) torusBaseE0) :
    ∃ (g d : Euc 2 → ℝ) (gmin B : ℝ),
      Continuous g ∧ Continuous d ∧ 0 < gmin ∧ (∀ w, gmin ≤ g w) ∧
      (∀ w, |d w| ≤ B) ∧
      (∀ w, (63/128 : ℝ) ≤ ‖w‖ → g w = 63/64 ∧ d w = 0) ∧
      ∀ w, H w = g w • rotAngle2D (1/16+d w) torusBaseE0 := by
  let u : Euc 2 → Euc 2 := fun w => cdxUltra25_unit_normal (H w)
  have hu : Continuous u := (hH.norm.inv₀ (fun w => norm_ne_zero_iff.mpr (hne w))).smul hH
  have hun (w : Euc 2) : ‖u w‖ = 1 := cdxUltra25_unit_normal_norm (hne w)
  let f : C(Euc 2,Circle) := ⟨fun w =>
    ⟨⟨u w 0,u w 1⟩, mem_sphere_zero_iff_norm.mpr ((cdxUltra25_complex_coords_norm _).trans (hun w))⟩,
    Continuous.subtype_mk (by
      simp_rw [Complex.mk_eq_add_mul_I]
      exact (Complex.continuous_ofReal.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hu)).add
        ((Complex.continuous_ofReal.comp
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hu)).mul continuous_const)) _⟩
  have hOuterN (w : Euc 2) (hw : (63/128 : ℝ) ≤ ‖w‖) :
      ‖H w‖ = 63/64 := by
    rw [hOuter w hw,norm_smul,Real.norm_of_nonneg (by norm_num),norm_rotAngle2D,norm_torusBaseE0,mul_one]
  have huOuter (w : Euc 2) (hw : (63/128 : ℝ) ≤ ‖w‖) :
      u w = rotAngle2D (1/16) torusBaseE0 := by
    unfold u cdxUltra25_unit_normal
    rw [hOuterN w hw,hOuter w hw,smul_smul]
    norm_num
  have hfOuter (w : Euc 2) (hw : (63/128 : ℝ) ≤ ‖w‖) :
      f w = Circle.exp (1/16) := by
    apply Subtype.ext
    change (⟨u w 0,u w 1⟩ : ℂ) = ((Circle.exp (1/16) : Circle) : ℂ)
    rw [huOuter w hw,Circle.coe_exp]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re,rotAngle2D_torusBaseE0]; rfl
    · rw [Complex.exp_ofReal_mul_I_im,rotAngle2D_torusBaseE0]; rfl
  have hb0 : (63/128 : ℝ) ≤ ‖torusBaseE0‖ := by rw [norm_torusBaseE0]; norm_num
  obtain ⟨p, ⟨hp0,hp⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    f torusBaseE0 (1/16) (hfOuter torusBaseE0 hb0).symm
  have hpEq (w : Euc 2) : Circle.exp (p w) = f w := congrFun hp w
  let S : Set (Euc 2) := {v | (63/128 : ℝ) ≤ ‖v‖}
  have hS : IsPreconnected S := cdxUltra25_outside_preconnected (by norm_num)
  let T : Set ℝ := Circle.exp ⁻¹' {Circle.exp (1/16)}
  have hT : IsDiscrete T := isDiscrete_iff_discreteTopology.mpr
    ((Circle.isCoveringMap_exp (Circle.exp (1/16))).discreteTopology_fiber)
  have hmap : MapsTo p S T := by
    intro w hw
    change Circle.exp (p w) = Circle.exp (1/16)
    rw [hpEq,hfOuter w hw]
  have hθOuter (w : Euc 2) (hw : (63/128 : ℝ) ≤ ‖w‖) : p w = 1/16 := by
    rw [← hp0]
    exact hS.constant_of_mapsTo hT p.continuous.continuousOn hmap hw hb0
  let d : Euc 2 → ℝ := fun w => p w-1/16
  have hd : Continuous d := p.continuous.sub continuous_const
  let D := closedBall (0 : Euc 2) (63/128)
  have hD : IsCompact D := isCompact_closedBall _ _
  have hDn : D.Nonempty := ⟨0,mem_closedBall_self (by norm_num)⟩
  obtain ⟨w0,hw0,hmin⟩ := hD.exists_isMinOn hDn hH.norm.continuousOn
  obtain ⟨w1,hw1,hmax⟩ := hD.exists_isMaxOn hDn hd.abs.continuousOn
  let gmin := min ‖H w0‖ (63/64)
  refine ⟨fun w => ‖H w‖,d,gmin,|d w1|,hH.norm,hd,
    lt_min (norm_pos_iff.mpr (hne w0)) (by norm_num),?_,?_,?_,?_⟩
  · intro w
    by_cases h : w ∈ D
    · exact (min_le_left _ _).trans (hmin h)
    · have hbig : (63/128 : ℝ) ≤ ‖w‖ := by
        exact le_of_lt (lt_of_not_ge (fun h' => h (mem_closedBall_zero_iff.mpr h')))
      change gmin ≤ ‖H w‖
      rw [hOuterN w hbig]
      exact min_le_right _ _
  · intro w
    by_cases h : w ∈ D
    · exact hmax h
    · have hbig : (63/128 : ℝ) ≤ ‖w‖ := by
        exact le_of_lt (lt_of_not_ge (fun h' => h (mem_closedBall_zero_iff.mpr h')))
      unfold d
      rw [hθOuter w hbig,sub_self,abs_zero]
      exact abs_nonneg _
  · intro w hw
    exact ⟨hOuterN w hw,by unfold d; rw [hθOuter w hw,sub_self]⟩
  · intro w
    have hpval := congrArg (fun z : Circle => (z : ℂ)) (hpEq w)
    change ((Circle.exp (p w) : Circle) : ℂ) = (⟨u w 0,u w 1⟩ : ℂ) at hpval
    rw [Circle.coe_exp] at hpval
    have hU : rotAngle2D (p w) torusBaseE0 = u w := by
      ext i; fin_cases i
      · have h := congrArg Complex.re hpval
        change (Complex.exp ((p w : ℝ) * Complex.I)).re = u w 0 at h
        rw [Complex.exp_ofReal_mul_I_re] at h
        simpa [rotAngle2D_torusBaseE0] using h
      · have h := congrArg Complex.im hpval
        change (Complex.exp ((p w : ℝ) * Complex.I)).im = u w 1 at h
        rw [Complex.exp_ofReal_mul_I_im] at h
        simpa [rotAngle2D_torusBaseE0] using h
    have hEq : 1/16+d w = p w := by unfold d; ring
    rw [hEq,hU]
    unfold u cdxUltra25_unit_normal
    rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hne w)),one_smul]

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Actual pushed-core collision with an arbitrary continuous nonzero graph.
All radial and angular correction bounds follow intrinsically from its
fixed collar and nonvanishing first coordinate. -/
theorem cdxUltra25_caseB_actual_nonzero_graph_hit
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1) (hExt : V0Stage1ExtClear S1)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g} {m : Qv.Q.S.κ} {sgnV1 : Bool} {α ρ : ℝ}
    {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32} {hA hB}
    (hk : S1.kind k j = .parallelTorus m sgnV1 α ρ hα hρ0 hρ hA hB)
    (F : Euc 2 → Euc4) (hF : Continuous F)
    (a b : Euc 2 → ℝ) (ha : Continuous a) (hb : Continuous b)
    (E R : ℝ) (hE : 0 ≤ E)
    (ha_err : ∀ x, |a x-x 0| ≤ E) (hb_err : ∀ x, |b x-x 1| ≤ E)
    (hfirst_pos : ∀ x, 0 < ‖euc4FstCLM (F x)‖)
    (ha_eq : ∀ x, euc4FstCLM (F x) =
      ‖euc4FstCLM (F x)‖ • rotAngle2D (a x) torusBaseE0)
    (hb_eq : ∀ x, outCorRadialProfile (F x)-outCorT1Center α =
      ‖outCorRadialProfile (F x)-outCorT1Center α‖ • outCorUnitVec (b x))
    (hR : ∀ x, ‖outCorRadialProfile (F x)-outCorT1Center α‖ ≤ R)
    (H : Euc 2 → Euc 2) (hH : Continuous H) (hne : ∀ w, H w ≠ 0)
    (hOuter : ∀ w, (63/128 : ℝ) ≤ ‖w‖ →
      H w = (63/64 : ℝ) • rotAngle2D (1/16) torusBaseE0)
    (C_B : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)))
    (hGraph : ∀ w : Euc 2, ‖w‖ ≤ 63/128 →
      (Qv.Q.cornerChart m).chart.scaledEmbed
        (euc2ProdToEuc4 (H w,w)) ∈
      Set.range C_B.disc.core)
    (D : Set (Euc 2))
    (hRemoved : ∀ x ∉ D,
      ¬ (∃ s ∈ Icc (0 : ℝ) (5/2), F x ∈ outCorHalfHyperplaneB ∧
        outCorRadialProfile (F x) = outCorBarrierCurve α s) ∧
      ¬ (‖euc4SndCLM (F x)‖ ≤ 63/128 ∧ euc4FstCLM (F x) =
        H (euc4SndCLM (F x)))) :
    ∃ x ∈ D, (Qv.Q.cornerChart m).chart.scaledEmbed (F x) ∈
      ((S1.t k).torusMap j '' modelPuncturedTorus4D) ∪
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ∪
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ∪ Set.range C_B.disc.core := by
  obtain ⟨g,d,gmin,B,hg,hd,hgmin,hg_ge,hd_bound,hOuter',hEq⟩ :=
    cdxUltra25_exists_graph_polar_lift H hH hne hOuter
  exact cdxUltra25_caseB_actual_low_graph_hit Qv hLift S1 hKind hExt hk F hF a b ha hb
    E R hE ha_err hb_err hfirst_pos ha_eq hb_eq hR g d hg hd gmin B hgmin hg_ge hd_bound hOuter'
    C_B (fun w hw => by rw [← hEq w]; exact hGraph w hw) D
    (fun x hx => ⟨(hRemoved x hx).1,by rw [← hEq (euc4SndCLM (F x))]; exact (hRemoved x hx).2⟩)

#print axioms cdxUltra25_exists_graph_polar_lift
#print axioms cdxUltra25_caseB_actual_nonzero_graph_hit
end Poincare4DModern.Core
