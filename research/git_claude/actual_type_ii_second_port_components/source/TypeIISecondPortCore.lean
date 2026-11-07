import TypeIISecondPortMetric
import TypeIIComponentDescendantCore

/-!
# CL-ACTUAL-TYPE-II-SECOND-PORT-COMPONENTS: the two entries

**Entry A** (`secondPortBudget_holds : originalSecondPortComponentsBudgetTarget`):

1. **ONE predecessor call.** `componentDescendant_holds` is invoked ONCE at the unary first port; `n = 1 ≤ 9` gives
   its eligibility. It supplies the SAME `P`, its read, coverage and nesting, and the depth-one guard and inverse.
2. **The unary first port.** `phaseLift = 0`, so `(P b ξ).1 = θ₀` and `(P b ξ).2 = N_b ξ`. `J_b` is its isometric
   two-sided inverse.
3. **The whole second slice** (`second_forward` / `second_point`).
   - The actual guard bound excludes hooks.
   - The margin then puts `α₂` in `slice_generic`'s range.
   - So the slice is the two straight arcs.
4. **The second parameter.** The accepted inverse at `x′ = (σ₂, ζ₂)` gives the unique `P₂`. `stdPath_liftVertex` and
   `stdPath_succ` give the read.
5. **The components and the contraction.**
   - `second_components_generic` gives the components.
   - Nesting comes from the accepted strict nesting at `j = 0` and its depth-zero coverage.
   - Distances go through isometries and two positive homotheties, and `hatchMap` is `4 wtr`-Lipschitz.

**Entry B** (`secondPort_holds : originalSecondPortComponentsTarget`). `margin_of_cases` discharges the margin, and
the ONE Entry A then applies.
- `b = false`: the margin exceeds 1 for both `h`, and `n′ ≤ 9 ⇒ phaseBudget k′ < 1` (`budget_small`).
- `n′ = 1`: `phaseBudget k′ = 0` and the margin is positive.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIISecondPort

open Set Metric Topology
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters)
open Poincare4D.ActualDepthDesign (stdPath stdPattern relStd ancestor)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead (tubeChart stageT wtr wtr_pos wtR lq AI AIII frameMap frameInv
  mem_tubeChart_source)
open Poincare4D.ActualDesignOpenCharts (toPair angleH childPhase childA childC)
open Poincare4D.ActualTypeIIFirstHeight (sourceRead)
open Poincare4D.ActualTypeIIDescendantTrace (Desc par descPiece)
open Poincare4D.ActualTypeIIHatchMeridian (conjIf conjIf_conjIf norm_conjIf conjIf_injective hatchMap hatchAngle
  parentSign diskUinv hatchMap_injective guard_iff childC_eq)
open Poincare4D.ActualTypeIIRamifiedHatch (phaseLift phaseBudget hatchAlpha sigmaOf norm_source phaseLift_le
  angleH_phaseLift pi_gt_three'' budget_small)
open Poincare4D.ActualTypeIIComponentDescendant (liftVertex compW stdPath_liftVertex)

/-- **Entry A: the second-port source components under the explicit numeric angular margin.** -/
theorem secondPortBudget_holds : originalSecondPortComponentsBudgetTarget := by
  intro T D w L h v₀ u b hk1 hroute a k sign s m a' k' n' sign' s' m' G θ₀ σb Fb Ab N J V₂ Z₂ z₂ G₂ α₂ σ₂ ζ₂ c₂ K
    ρ₁ ρ₂ margin hB
  have hπ := pi_gt_three''
  -- (1) the ONE accepted first-port descendant packet (unary ⇒ eligible)
  obtain ⟨P, hPf, -, hread, hdesc, hnest, hdepth⟩ :=
    Poincare4D.ActualTypeIIComponentDescendant.componentDescendant_holds T D w L h v₀
      (Or.inr (by rw [hk1]; norm_num))
  have ha : (T.children (D + 1) v₀.val).1 = w := v₀.property
  have hn1 : T.kinkCount (D + 1) a = 1 := by
    show T.kinkCount (D + 1) (T.children (D + 1) v₀.val).1 = 1
    rw [ha]; exact hk1
  have hφ0 : ∀ v : ℂ, phaseLift sign k v = 0 := phaseLift_unary sign k hn1
  -- (2) the unary first port: constant angle and literal normal coordinate
  have hP1 : ∀ ξ : closedBall (0 : ℂ) 2, (P b ξ).1 = ((θ₀ : ℝ) : Real.Angle) := by
    intro ξ
    have e : (P b ξ).1 = -((sigmaOf b (hatchAlpha h - phaseLift sign k (conjIf m (compW b ξ))) : ℝ) : Real.Angle) :=
      (hPf b ξ).1
    rw [e, hφ0, sub_zero]
    exact (angle_secondInput h b).symm
  have hP2 : ∀ ξ : closedBall (0 : ℂ) 2, ((P b ξ).2 : ℂ) = N ξ := by
    intro ξ
    have e : ((P b ξ).2 : ℂ) = conjIf (sign k)
        ((((angleH ((sigmaOf b (hatchAlpha h - phaseLift sign k (conjIf m (compW b ξ))) : ℝ) : Real.Angle) ^ 2)⁻¹ :
          Circle) : ℂ) *
        (if b then frameInv (AIII (hatchAlpha h - phaseLift sign k (conjIf m (compW b ξ)))) true ξ
          else frameInv (AI (hatchAlpha h - phaseLift sign k (conjIf m (compW b ξ)))) false ξ)) :=
      (hPf b ξ).2
    rw [e, hφ0, sub_zero, frameInv_if]
  have hJN : ∀ ξ : ℂ, J (N ξ) = ξ := fun ξ => J_N Fb b s Ab ξ
  have hNJ : ∀ Z : ℂ, N (J Z) = Z := fun Z => N_J Fb b s Ab Z
  have hJn : ∀ Z : ℂ, ‖J Z‖ = ‖Z‖ := fun Z => norm_J Fb b s Ab Z
  have hJiso : Isometry J := isometry_J Fb b s Ab
  -- (3) the second guard data and the angular range from the margin
  have hc0' : childC (n := n') ≠ 0 := Poincare4D.ActualDesignOpenCharts.childC_ne
  have hcpos' : 0 < childC (n := n') := by rw [childC_eq]; positivity
  have hsrc' : ∀ v : ℂ, ‖v‖ ≤ 33 / 128 → ‖childA k' + childC (n := n') • v‖ ≤ 2 := fun v hv => norm_source k' hv
  have hlift' : ∀ v : ℂ, ‖v‖ ≤ 2 → angleH ((phaseLift sign' k' v : ℝ) : Real.Angle) = childPhase sign' k' v :=
    fun v hv => angleH_phaseLift sign' k' hv
  have hm1 : margin ≤ θ₀ - (3 / 8 + 1 / 128) := min_le_left _ _
  have hm2 : margin ≤ 2 * Real.pi - (15 / 128 + 33 / 4096) - θ₀ := min_le_right _ _
  have hrange : ∀ v : ℂ, ‖v‖ ≤ 17 / 64 → 3 / 8 + 1 / 128 ≤ θ₀ - phaseLift sign' k' v ∧
      15 / 128 + 33 / 4096 < θ₀ - phaseLift sign' k' v ∧
      θ₀ - phaseLift sign' k' v < 2 * Real.pi - 15 / 128 - 33 / 4096 := by
    intro v hv
    have h2 := abs_le.1 (phaseLift_le sign' k' hv)
    refine ⟨?_, ?_, ?_⟩ <;> linarith [h2.1, h2.2]
  have hsp := fun (c : Bool) (η : closedBall (0 : ℂ) 2) =>
    second_point θ₀ m' (childA k') (childC (n := n')) hc0' (childPhase sign' k') (phaseLift sign' k') hsrc'
      hlift' hrange c η (mem_closedBall_zero_iff.1 η.2)
  have hball : ∀ (c : Bool) (η : closedBall (0 : ℂ) 2), ‖J (Z₂ c η)‖ ≤ 2 := fun c η => by
    rw [hJn]; exact (hsp c η).2.1
  -- the actual depth-one guard of the SAME `P`, at the constant angle `θ₀`
  have hK : ∀ ξ : closedBall (0 : ℂ) 2, G b ξ ∈ K ↔
      ((angleH.symm ((childPhase sign' k' ((childC (n := n'))⁻¹ • (N ξ - childA k')))⁻¹ *
          angleH ((θ₀ : ℝ) : Real.Angle)),
        conjIf m' ((childC (n := n'))⁻¹ • (N ξ - childA k'))) : Real.Angle × ℂ) ∈ tubeChart '' stageT := by
    intro ξ
    have hd := (hdepth u hroute b ξ).1
    rw [← guard_iff]
    have e1 : (toPair (P b ξ)).1 = ((θ₀ : ℝ) : Real.Angle) := hP1 ξ
    have e2 : (toPair (P b ξ)).2 = N ξ := hP2 ξ
    rw [e1, e2] at hd
    exact ⟨fun hm => hd.1 hm.1, fun hg => ⟨hd.2 hg, mem_range_self ξ⟩⟩
  have hfwd : ∀ ξ : closedBall (0 : ℂ) 2, G b ξ ∈ K →
      ∃ (c : Bool) (η : closedBall (0 : ℂ) 2), (ξ : ℂ) = J (Z₂ c η) := by
    intro ξ hξ
    obtain ⟨c, η, hη, hZ⟩ := second_forward θ₀ m' (childA k') (childC (n := n')) hc0' (childPhase sign' k')
      (phaseLift sign' k') hlift' hrange (N ξ) ((hK ξ).1 hξ)
    exact ⟨c, ⟨η, mem_closedBall_zero_iff.2 hη⟩, (hJN ξ).symm.trans (congrArg J hZ)⟩
  have hbwd : ∀ (c : Bool) (η ξ : closedBall (0 : ℂ) 2), (ξ : ℂ) = J (Z₂ c η) → G b ξ ∈ K := by
    intro c η ξ hξ
    obtain ⟨-, -, hζ, -, hy⟩ := hsp c η
    have hN : N ξ = Z₂ c η := by rw [hξ, hNJ]
    have hy' : ((angleH.symm ((childPhase sign' k' ((childC (n := n'))⁻¹ • (Z₂ c η - childA k')))⁻¹ *
          angleH ((θ₀ : ℝ) : Real.Angle)),
        conjIf m' ((childC (n := n'))⁻¹ • (Z₂ c η - childA k'))) : Real.Angle × ℂ) =
        tubeChart (((σ₂ c η : ℝ) : Real.Angle), ζ₂ c η) := hy
    have hζ' : ‖ζ₂ c η‖ ≤ 2 := hζ
    refine (hK ξ).2 ?_
    rw [hN, hy']
    exact ⟨_, ⟨mem_univ _, mem_closedBall_zero_iff.2 hζ'⟩, rfl⟩
  -- the SAME first map, its injectivity and the second normal coordinates
  have hC : 0 ≤ childC (n := T.kinkCount (D + 1) a) := by rw [childC_eq]; positivity
  have hCpos : 0 < childC (n := T.kinkCount (D + 1) a) * wtr := mul_pos (by rw [childC_eq]; positivity) wtr_pos
  have hGinj : Function.Injective (G b) := by
    intro ξ ξ' he
    have e1 := hatchMap_injective h he
    have hd := dist_diskUinv (parentSign T D w) (hatchAngle h)
      (childA k + childC (n := T.kinkCount (D + 1) a) • conjIf m (compW b ξ))
      (childA k + childC (n := T.kinkCount (D + 1) a) • conjIf m (compW b ξ'))
    rw [e1, dist_self, dist_inner _ hC] at hd
    have h0 : dist (ξ : ℂ) ξ' = 0 := by
      rcases mul_eq_zero.1 hd.symm with h0 | h0
      · exact absurd h0 hCpos.ne'
      · exact h0
    exact Subtype.ext (dist_eq_zero.1 h0)
  have hZ₂ : ∀ (c c' : Bool) (η η' : closedBall (0 : ℂ) 2), Z₂ c η = Z₂ c' η' → compW c η = compW c' η' := by
    intro c c' η η' he
    have he' : childA k' + childC (n := n') • V₂ c η = childA k' + childC (n := n') • V₂ c' η' := he
    have e2 : V₂ c η = V₂ c' η' := smul_right_injective ℂ hc0' (add_left_cancel he')
    exact conjIf_injective m' e2
  have hG₂ : ∀ (c : Bool) (η ξ : closedBall (0 : ℂ) 2), (ξ : ℂ) = J (Z₂ c η) → G₂ c η = G b ξ := by
    intro c η ξ hξ
    show hatchMap h (diskUinv (parentSign T D w) (hatchAngle h)
        (childA k + childC (n := T.kinkCount (D + 1) a) • conjIf m (compW b (J (Z₂ c η))))) =
      hatchMap h (diskUinv (parentSign T D w) (hatchAngle h)
        (childA k + childC (n := T.kinkCount (D + 1) a) • conjIf m (compW b ξ)))
    rw [hξ]
  -- (4) the quantitative source contraction
  have hdz : ∀ (c : Bool) (η η' : closedBall (0 : ℂ) 2), dist (z₂ c η) (z₂ c η') = (ρ₁ * ρ₂) * dist η η' := by
    intro c η η'
    show dist (diskUinv (parentSign T D w) (hatchAngle h)
        (childA k + childC (n := T.kinkCount (D + 1) a) • conjIf m (compW b (J (Z₂ c η)))))
      (diskUinv (parentSign T D w) (hatchAngle h)
        (childA k + childC (n := T.kinkCount (D + 1) a) • conjIf m (compW b (J (Z₂ c η'))))) =
      (childC (n := T.kinkCount (D + 1) a) * wtr * (childC (n := n') * wtr)) * dist η η'
    rw [dist_diskUinv, dist_inner _ hC, hJiso.dist_eq]
    show childC (n := T.kinkCount (D + 1) a) * wtr *
        dist (childA k' + childC (n := n') • conjIf m' (compW c η))
          (childA k' + childC (n := n') • conjIf m' (compW c η')) = _
    rw [dist_inner _ hcpos'.le, Subtype.dist_eq]
    ring
  have hdG : ∀ (c : Bool) (η η' : closedBall (0 : ℂ) 2),
      dist (G₂ c η) (G₂ c η') ≤ (4 * wtr) * (ρ₁ * ρ₂) * dist η η' := by
    intro c η η'
    calc dist (G₂ c η) (G₂ c η') ≤ 4 * wtr * dist (z₂ c η) (z₂ c η') := dist_hatchMap_le h _ _
      _ = (4 * wtr) * (ρ₁ * ρ₂) * dist η η' := by rw [hdz]; ring
  have hρ₁ : ρ₁ = 7 / 8192 := by
    show childC (n := T.kinkCount (D + 1) a) * wtr = 7 / 8192
    rw [childC_eq, hn1]; unfold wtr; norm_num
  have hρ₂pos : 0 < ρ₂ := mul_pos hcpos' wtr_pos
  have hρ₂le : ρ₂ ≤ 7 / 8192 := by
    show childC (n := n') * wtr ≤ 7 / 8192
    have hk := Fin.pos k'
    have hn' : (1 : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hk
    have hc7 : 7 / (16 * ((n' : ℝ) + 1)) ≤ 7 / 32 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    rw [childC_eq]
    unfold wtr
    calc 7 / (16 * ((n' : ℝ) + 1)) * (1 / 256) ≤ 7 / 32 * (1 / 256) :=
          mul_le_mul_of_nonneg_right hc7 (by norm_num)
      _ = 7 / 8192 := by norm_num
  have hL0 : 0 ≤ (4 * wtr) * (ρ₁ * ρ₂) :=
    mul_nonneg (mul_pos (by norm_num) wtr_pos).le (mul_nonneg (by rw [hρ₁]; norm_num) hρ₂pos.le)
  have hG₂c : ∀ c : Bool, Continuous (G₂ c) := fun c =>
    (LipschitzWith.of_dist_le_mul (K := ⟨(4 * wtr) * (ρ₁ * ρ₂), hL0⟩) fun η η' => hdG c η η').continuous
  -- (2) the whole piece is exactly the two complete components
  obtain ⟨hKeq, hne0, hne1, hcp0, hcp1, hcn0, hcn1, hdisj, hemb0, hemb1, hcc⟩ :=
    second_components_generic (G b) hGinj J hJiso.injective Z₂ hZ₂ hball K (fun _ hp => hp.2) hfwd hbwd G₂ hG₂ hG₂c
  -- (1) the unique second parameter and its read
  have hc₂ : ∀ (c : Bool) (η : closedBall (0 : ℂ) 2), ‖c₂ c η‖ ≤ 2 := by
    intro c η
    show ‖conjIf s' ((((angleH ((σ₂ c η : ℝ) : Real.Angle) ^ 2)⁻¹ : Circle) : ℂ) * ζ₂ c η)‖ ≤ 2
    rw [norm_conjIf, norm_mul, Circle.norm_coe, one_mul]
    exact (hsp c η).2.2.1
  let P₂ : Bool → closedBall (0 : ℂ) 2 → Parameters := fun c η =>
    (-((σ₂ c η : ℝ) : Real.Angle), ⟨c₂ c η, mem_closedBall_zero_iff.2 (hc₂ c η)⟩)
  have hinv : ∀ (c : Bool) (η : closedBall (0 : ℂ) 2), ∃ ξ : closedBall (0 : ℂ) 2, (ξ : ℂ) = J (Z₂ c η) ∧
      G₂ c η = G b ξ ∧ stdPattern sign' k' (P₂ c η) = P b ξ ∧
      ∀ p'' : Parameters, stdPattern sign' k' p'' = P b ξ → p'' = P₂ c η := by
    intro c η
    obtain ⟨-, -, hζ, -, hy⟩ := hsp c η
    have hζ' : ‖ζ₂ c η‖ ≤ 2 := hζ
    let ξ : closedBall (0 : ℂ) 2 := ⟨J (Z₂ c η), mem_closedBall_zero_iff.2 (hball c η)⟩
    have hN : N ξ = Z₂ c η := hNJ _
    refine ⟨ξ, rfl, hG₂ c η ξ rfl, ?_⟩
    have hd2 : ∀ y' : Real.Angle × ℂ,
        y' = ((angleH.symm ((childPhase sign' k' ((childC (n := n'))⁻¹ • ((toPair (P b ξ)).2 - childA k')))⁻¹ *
            angleH (toPair (P b ξ)).1),
          conjIf m' ((childC (n := n'))⁻¹ • ((toPair (P b ξ)).2 - childA k'))) : Real.Angle × ℂ) →
        y' ∈ tubeChart.target → ‖(tubeChart.symm y').2‖ ≤ 2 →
        ∃ p' : Parameters, p'.1 = -(tubeChart.symm y').1 ∧
          (p'.2 : ℂ) = conjIf (sign' k') ((((angleH (tubeChart.symm y').1 ^ 2)⁻¹ : Circle) : ℂ) *
            (tubeChart.symm y').2) ∧
          stdPattern sign' k' p' = P b ξ ∧ ∀ p'' : Parameters, stdPattern sign' k' p'' = P b ξ → p'' = p' := by
      rintro y' rfl hyT hx2
      exact ((hdepth u hroute b ξ).2 hyT hx2).2
    have hy' : ((angleH.symm ((childPhase sign' k' ((childC (n := n'))⁻¹ • (Z₂ c η - childA k')))⁻¹ *
          angleH ((θ₀ : ℝ) : Real.Angle)),
        conjIf m' ((childC (n := n'))⁻¹ • (Z₂ c η - childA k'))) : Real.Angle × ℂ) =
        tubeChart (((σ₂ c η : ℝ) : Real.Angle), ζ₂ c η) := hy
    have e1 : (toPair (P b ξ)).1 = ((θ₀ : ℝ) : Real.Angle) := hP1 ξ
    have e2 : (toPair (P b ξ)).2 = Z₂ c η := (hP2 ξ).trans hN
    have hyeq : tubeChart (((σ₂ c η : ℝ) : Real.Angle), ζ₂ c η) =
        ((angleH.symm ((childPhase sign' k' ((childC (n := n'))⁻¹ • ((toPair (P b ξ)).2 - childA k')))⁻¹ *
            angleH (toPair (P b ξ)).1),
          conjIf m' ((childC (n := n'))⁻¹ • ((toPair (P b ξ)).2 - childA k'))) : Real.Angle × ℂ) := by
      rw [e1, e2]; exact hy'.symm
    have hsrcT : (((σ₂ c η : ℝ) : Real.Angle), ζ₂ c η) ∈ tubeChart.source :=
      mem_tubeChart_source (show ‖ζ₂ c η‖ < wtR by unfold wtR; linarith)
    obtain ⟨p, hp1, hp2, hpe, huniq⟩ := hd2 _ hyeq (tubeChart.map_source hsrcT)
      (by rw [tubeChart.left_inv hsrcT]; exact hζ')
    rw [tubeChart.left_inv hsrcT] at hp1 hp2
    have hpP : p = P₂ c η := Prod.ext hp1 (Subtype.ext hp2)
    exact ⟨hpP ▸ hpe, fun p'' hp'' => (huniq p'' hp'').trans hpP⟩
  have hpath : stdPath T (D + 1 + (1 + 1)) u.val = stdPath T (D + 1 + 1) v₀.val ∘ stdPattern sign' k' := by
    rw [← stdPath_liftVertex u, Poincare4D.ActualDepthDesign.stdPath_succ]
    exact congrArg (fun f => f ∘ stdPattern sign' k') (congrArg (stdPath T (D + 1 + 1)) hroute)
  have hread₂ : ∀ (c : Bool) (η : closedBall (0 : ℂ) 2),
      sourceRead T D w L (G₂ c η) = toPair (stdPath T (D + 1 + (1 + 1)) u.val (P₂ c η)) := by
    intro c η
    obtain ⟨ξ, -, hG, hpe, -⟩ := hinv c η
    have hr : sourceRead T D w L (G b ξ) = toPair (stdPath T (D + 1 + 1) v₀.val (P b ξ)) := hread b ξ
    rw [hG, hr, hpath, Function.comp_apply, hpe]
  -- (3) strict nesting from the accepted strict nesting at `j = 0` and the depth-zero coverage
  have hpar : par T D w 0 u = v₀ := Subtype.ext hroute
  have hr0 : ancestor T (D + 1 + 1) 0 (liftVertex (par T D w 0 u)) = v₀.val := by rw [hpar]; rfl
  have hv0 : ancestor T (D + 1 + 1) 0 (liftVertex v₀) = v₀.val := rfl
  have hd0 : descPiece T D w L 0 (h, v₀) ∩ range (G b) =
      G b '' {ξ : closedBall (0 : ℂ) 2 | P b ξ ∈ range (relStd T (D + 1 + 1) 0 (liftVertex v₀))} :=
    (hdesc 0 v₀ hv0).1 b
  have hcov : descPiece T D w L 0 (h, v₀) ∩ range (G b) = range (G b) := by
    rw [hd0]
    ext x
    constructor
    · rintro ⟨ξ, -, rfl⟩; exact mem_range_self ξ
    · rintro ⟨ξ, rfl⟩; exact ⟨ξ, ⟨P b ξ, rfl⟩, rfl⟩
  have hGsub0 : range (G b) ⊆ descPiece T D w L 0 (h, v₀) := by rw [← hcov]; exact inter_subset_left
  have hn : K ⊆ interior (descPiece T D w L 0 (h, par T D w 0 u) ∩ range (G b)) := hnest 0 u hroute hr0 b
  rw [hpar, hcov] at hn
  have hsubK : ∀ c : Bool, range (G₂ c) ⊆ K := fun c => by
    rw [hKeq]
    cases c
    · exact subset_union_left
    · exact subset_union_right
  exact ⟨P, P₂, angle_secondInput h b, fun ξ => ⟨hP1 ξ, hP2 ξ⟩, fun ξ => hread b ξ, hJiso, hJn, hJN, hNJ,
    fun c η => ⟨rfl, rfl⟩, hinv, hread₂, hKeq, hne0, hne1, hcp0, hcp1, hcn0, hcn1, hdisj, hemb0, hemb1, hcc,
    fun c => ⟨(hsubK c).trans hn, (hsubK c).trans (hn.trans (interior_mono hGsub0))⟩,
    hdz, hdG, hρ₁, hρ₂pos, hρ₂le⟩

/-- **The original numeric cases discharge the margin.** -/
theorem margin_of_cases (h b : Bool) {n : ℕ} (k : Fin n)
    (hc : (b = false ∧ (phaseBudget k < 1 ∨ n ≤ 9)) ∨ n = 1) :
    phaseBudget k < min (secondInputAngle h b - (3 / 8 + 1 / 128))
      (2 * Real.pi - (15 / 128 + 33 / 4096) - secondInputAngle h b) := by
  have hπ := pi_gt_three''
  rcases hc with ⟨hb, hB⟩ | hn
  · have hB1 : phaseBudget k < 1 := by
      rcases hB with hB | hB
      · exact hB
      · exact (budget_small k hB).2
    subst hb
    cases h <;> simp only [secondInputAngle, Bool.false_eq_true, ↓reduceIte] <;>
      exact lt_min (by linarith) (by linarith)
  · rw [phaseBudget_unary k hn]
    cases h <;> cases b <;> simp only [secondInputAngle, Bool.false_eq_true, ↓reduceIte] <;>
      exact lt_min (by linarith) (by linarith)

/-- **Entry B: the second-port source components on the original numeric cases.** -/
theorem secondPort_holds : originalSecondPortComponentsTarget := by
  intro T D w L h v₀ u b hk1 hroute a k sign s m a' k' n' sign' s' m' G θ₀ σb Fb Ab N J V₂ Z₂ z₂ G₂ α₂ σ₂ ζ₂ c₂ K
    ρ₁ ρ₂ hc
  exact secondPortBudget_holds T D w L h v₀ u b hk1 hroute (margin_of_cases h b k' hc)

end Poincare4D.ActualTypeIISecondPort
