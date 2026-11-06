import TypeIIHatchMeridianTarget
import TypeIIFirstHeight

/-!
# CL-ACTUAL-TYPE-II-HATCH-MERIDIAN: the trace, the one-step equations and the guarded inverse

`hatchMeridian_holds : originalHatchMeridianTarget`.

* **Trace.** `spanMap_hatchLow_apply` / `spanMap_hatchHigh_apply` put the hatch point on `tubeChart (u_h, z)`.
  - The SAME placement read as in `sourceRead_tube` gives `parameterGauge true s_w (diskTwist b)`, with
    `b = (u_h, conj (collarNormal u_h) · z)`.
  - `relativeFrame u = e(u)² · conj (collarNormal u)` and `collarNormal_mul_conj` cancel the collar factors, so this
    parameter is `P_h z`.
  - Whole pieces then follow from `stdPath_ancestor`, `v.property` and injectivity of `toPair` and `stdPath`.
* **One step.** `stepChart_toPair` reduces `stdPattern sign k` to the literal composition
  `gaugeH ≫ twistH ≫ tubeChart ≫ conjH ≫ childHomeo`, keeping the full `childPhase`.
* **Inverse.** `conjH m ≫ childHomeo` is a homeomorphism. The guard is exactly `tubeChart`'s target plus the source
  norm, using `map_source`, `left_inv` and `right_inv`.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIHatchMeridian

open Set Metric Topology
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters parameterGauge cofaceParam)
open Poincare4D.CassonDesignRealization.ArbitraryFinite (innerPhaseExtension)
open Poincare4D.ActualDepthDesign (stdPath stdPattern relStd)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualDesignOpenCharts (toPair angleH childPhase childA childC stepChart gaugeH twistH conjH
  childHomeo rotH affH)
open Poincare4D.ActualTypeIIFirstHeight (tubeOf hatch sourceRead)
open Poincare4D.ActualTypeIIDescendantTrace (Desc par descPiece)
open Poincare4D.ActualTypeIIOriginalChild (diskTwist)
open Poincare4D.ActualTypeIIDiskFramed (diskFramedBox)
open Poincare4D.ActualTypeIIStagePlacement (stagePlacement)

/-! ### Elementary facts -/

theorem conjIf_conjIf (b : Bool) (z : ℂ) : conjIf b (conjIf b z) = z := by
  cases b <;> simp [conjIf]

theorem norm_conjIf (b : Bool) (z : ℂ) : ‖conjIf b z‖ = ‖z‖ := by
  cases b <;> simp [conjIf]

theorem conjIf_injective (b : Bool) : Function.Injective (conjIf b) := fun z z' h => by
  rw [← conjIf_conjIf b z, h, conjIf_conjIf]

theorem conjIf_smul (b : Bool) (r : ℝ) (z : ℂ) : conjIf b (r • z) = r • conjIf b z := by
  cases b <;> simp [conjIf, Complex.real_smul]

theorem unit_mul_conj {c : ℂ} (hc : ‖c‖ = 1) : c * (starRingEnd ℂ) c = 1 := by
  rw [Complex.mul_conj', hc]
  simp

theorem norm_angleH_sq (u : Real.Angle) : ‖((angleH u : Circle) : ℂ) ^ 2‖ = 1 := by
  rw [norm_pow, Circle.norm_coe, one_pow]

theorem diskUinv_diskU (s : Bool) (u : Real.Angle) (z : ℂ) : diskUinv s u (diskU s u z) = z := by
  unfold diskUinv diskU
  rw [conjIf_conjIf, ← mul_assoc, unit_mul_conj (norm_angleH_sq u), one_mul]

theorem diskU_diskUinv (s : Bool) (u : Real.Angle) (z : ℂ) : diskU s u (diskUinv s u z) = z := by
  unfold diskUinv diskU
  rw [← mul_assoc, mul_comm ((starRingEnd ℂ) _), unit_mul_conj (norm_angleH_sq u), one_mul, conjIf_conjIf]

theorem norm_diskU (s : Bool) (u : Real.Angle) (z : ℂ) : ‖diskU s u z‖ = ‖z‖ := by
  unfold diskU
  rw [norm_conjIf, norm_mul, Complex.norm_conj, norm_angleH_sq, one_mul]

theorem diskU_sub (s : Bool) (u : Real.Angle) (z z' : ℂ) : diskU s u z - diskU s u z' = diskU s u (z - z') := by
  unfold diskU conjIf
  cases s <;> simp [mul_sub, map_sub]

theorem isometry_diskU (s : Bool) (u : Real.Angle) : Isometry (diskU s u) :=
  Isometry.of_dist_eq fun z z' => by rw [dist_eq_norm, dist_eq_norm, diskU_sub, norm_diskU]

theorem hatch_eq_image (h : Bool) : hatch h = hatchMap h '' closedBall (0 : ℂ) 2 := by
  cases h <;> rfl

theorem hatchMap_injective (h : Bool) : Function.Injective (hatchMap h) := by
  have hc1 : wtε * wtr ≠ 0 := by unfold wtε wtr; norm_num
  have hc2 : 4 * wtr ≠ 0 := by unfold wtr; norm_num
  intro z z' hzz
  cases h
  · have h1 := congrArg Prod.fst hzz
    have h2 := congrArg Prod.snd hzz
    simp only [hatchMap, Bool.false_eq_true, ↓reduceIte, lowMap] at h1 h2
    apply Complex.ext
    · exact mul_left_cancel₀ hc1 (by linarith)
    · exact mul_left_cancel₀ hc2 h2
  · have h1 := congrArg Prod.fst hzz
    have h2 := congrArg Prod.snd hzz
    simp only [hatchMap, ↓reduceIte, highMap, neg_inj] at h1 h2
    apply Complex.ext
    · exact mul_left_cancel₀ hc1 (by linarith)
    · exact mul_left_cancel₀ hc2 h2

theorem spanMap_hatchMap (h : Bool) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    spanMap (hatchMap h z) = tubeChart (hatchAngle h, z) := by
  cases h
  · exact spanMap_hatchLow_apply hz
  · exact spanMap_hatchHigh_apply hz

/-! ### The read -/

theorem read_gauge (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) {p : ℝ × ℝ} {u : Real.Angle}
    {ζ : ℂ} (b : Parameters) (hu : b.1 = u) (hb : collarNormal b.1 * (b.2 : ℂ) = ζ)
    (hp : spanMap p = tubeChart (u, ζ)) :
    sourceRead T D w L p = toPair (stdPath T (D + 1) w (parameterGauge true (parentSign T D w) (diskTwist b))) := by
  have hx : heightLift (fun _ => L) p = diskFramedBox L 1 (b.1, (b.2 : ℂ), 0) := by
    have h1 := Poincare4D.ActualTypeIIFirstHeight.heightLift_proj (fun _ => L) p
    rw [hp] at h1
    have e1 : (heightLift (fun _ => L) p).1 = (tubeChart (u, ζ)).1 := congrArg Prod.fst h1
    have e2 : (heightLift (fun _ => L) p).2.2 = (tubeChart (u, ζ)).2 := congrArg Prod.snd h1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [e1]; show _ = (tubeChart (b.1, collarNormal b.1 * (b.2 : ℂ))).1; rw [hb, hu]
    · show L = L + 1 * 0; ring
    · rw [e2]; show _ = (tubeChart (b.1, collarNormal b.1 * (b.2 : ℂ))).2; rw [hb, hu]
  show ((stagePlacement T D w (heightLift (fun _ => L) p)).1,
    (stagePlacement T D w (heightLift (fun _ => L) p)).2.2) = _
  rw [hx, Poincare4D.ActualTypeIIStagePlacement.stagePlacement_diskFramedBox]
  rfl

theorem gauge_eq_hatchParam (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (h : Bool) (z : closedBall (0 : ℂ) 2)
    (hb : (starRingEnd ℂ) (collarNormal (hatchAngle h)) * (z : ℂ) ∈ closedBall (0 : ℂ) 2) :
    parameterGauge true (parentSign T D w) (diskTwist (hatchAngle h, ⟨_, hb⟩)) = hatchParam T D w h z := by
  apply Poincare4D.ActualTypeIIFirstHeight.toPair_injective
  rw [Poincare4D.ActualDesignOpenCharts.toPair_parameterGauge]
  refine Prod.ext rfl ?_
  show (if parentSign T D w then (starRingEnd ℂ) _ else _) = diskU (parentSign T D w) (hatchAngle h) z
  have hk : Poincare4D.ActualTypeIIOriginalChild.kappa (hatchAngle h) *
      ((starRingEnd ℂ) (collarNormal (hatchAngle h)) * (z : ℂ)) =
      (starRingEnd ℂ) (((angleH (hatchAngle h) : Circle) : ℂ) ^ 2) * (z : ℂ) := by
    unfold Poincare4D.ActualTypeIIOriginalChild.kappa Poincare4D.ActualTwistedLongitudeFraming.relativeFrame
    rw [map_mul, Complex.conj_conj, Poincare4D.ActualDesignOpenCharts.angleH_apply, mul_assoc,
      ← mul_assoc (collarNormal _), Poincare4D.ActualTypeIIDiskFramed.collarNormal_mul_conj, one_mul]
  unfold diskU conjIf
  rw [← hk]
  rfl

theorem read_hatch (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (h : Bool) (z : closedBall (0 : ℂ) 2) :
    sourceRead T D w L (hatchMap h z) = toPair (stdPath T (D + 1) w (hatchParam T D w h z)) := by
  have hz := mem_closedBall_zero_iff.1 z.2
  have hb : (starRingEnd ℂ) (collarNormal (hatchAngle h)) * (z : ℂ) ∈ closedBall (0 : ℂ) 2 := by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_conj, norm_collarNormal, one_mul]; exact hz
  have hn : collarNormal (hatchAngle h) * ((starRingEnd ℂ) (collarNormal (hatchAngle h)) * (z : ℂ)) = z := by
    rw [← mul_assoc, Poincare4D.ActualTypeIIDiskFramed.collarNormal_mul_conj, one_mul]
  rw [read_gauge T D w L (hatchAngle h, ⟨_, hb⟩) rfl hn (spanMap_hatchMap h hz), gauge_eq_hatchParam]

theorem descPiece_eq (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (h : Bool) (j : ℕ)
    (v : Desc T D w j) :
    descPiece T D w L j (h, v) =
      (fun z : closedBall (0 : ℂ) 2 => hatchMap h z) ''
        {z : closedBall (0 : ℂ) 2 | hatchParam T D w h z ∈ range (relStd T (D + 1) (j + 1) v.val)} := by
  have hpath : stdPath T (D + 1 + (j + 1)) v.val = stdPath T (D + 1) w ∘ relStd T (D + 1) (j + 1) v.val := by
    rw [Poincare4D.ActualDepthDesign.stdPath_ancestor T (D + 1) (j + 1) v.val, v.property]
  ext p
  constructor
  · rintro ⟨hph, hread⟩
    rw [hatch_eq_image] at hph
    obtain ⟨z, hz, rfl⟩ := hph
    obtain ⟨_, ⟨c, rfl⟩, hc⟩ := hread
    rw [read_hatch T D w L h ⟨z, hz⟩, hpath] at hc
    have hc' := Poincare4D.ActualDepthDesign.injective_stdPath T (D + 1) w
      (Poincare4D.ActualTypeIIFirstHeight.toPair_injective hc)
    exact ⟨⟨z, hz⟩, ⟨c, hc'⟩, rfl⟩
  · rintro ⟨z, ⟨c, hc⟩, rfl⟩
    refine ⟨by rw [hatch_eq_image]; exact ⟨z, z.2, rfl⟩, ?_⟩
    show sourceRead T D w L (hatchMap h z) ∈ tubeOf T (D + 1 + (j + 1)) v.val
    rw [read_hatch]
    exact ⟨_, ⟨c, rfl⟩, by rw [hpath, Function.comp_apply, hc]⟩

/-! ### The one-step equations -/

theorem childA_eq {n : ℕ} (k : Fin n) : childA k = (((2 * (k.val : ℝ) / ((n : ℝ) + 1)) : ℝ) : ℂ) := by
  unfold childA Poincare4D.FiniteKinkGeneratorTubes.blockCenter Poincare4D.FiniteKinkPorts.outerRadius
  rw [Complex.real_smul]
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

theorem childC_eq {n : ℕ} : childC (n := n) = 7 / (16 * ((n : ℝ) + 1)) := by
  unfold childC Poincare4D.FiniteKinkPorts.outerRadius
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem stdPattern_formula {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (b : Parameters) :
    toPair (stdPattern sign k b) =
      (angleH.symm (childPhase sign k (conjIf (sign k ^^ true)
          (tubeChart (-b.1, ((angleH (-b.1) ^ 2 : Circle) : ℂ) * conjIf (sign k) (b.2 : ℂ))).2) *
        angleH (tubeChart (-b.1, ((angleH (-b.1) ^ 2 : Circle) : ℂ) * conjIf (sign k) (b.2 : ℂ))).1),
       childA k + childC (n := n) • conjIf (sign k ^^ true)
          (tubeChart (-b.1, ((angleH (-b.1) ^ 2 : Circle) : ℂ) * conjIf (sign k) (b.2 : ℂ))).2) := by
  rw [← Poincare4D.ActualDesignOpenCharts.stepChart_toPair]
  rfl

theorem forward_holds {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (b : Parameters) :
    let x := tubeChart (-b.1, ((angleH (-b.1) ^ 2 : Circle) : ℂ) * conjIf (sign k) (b.2 : ℂ))
    let v := conjIf (sign k ^^ true) x.2
    ‖v‖ ≤ 2 ∧
    (toPair (stdPattern sign k b)).2 = childA k + childC (n := n) • v ∧
    angleH (stdPattern sign k b).1 = childPhase sign k v * angleH x.1 ∧
    ((cofaceParam n (stdPattern sign k b)).1 : ℂ) =
      Poincare4D.FiniteKinkGeneratorTubes.blockCenter k + (7 / 8 : ℝ) • v ∧
    ((cofaceParam n (stdPattern sign k b)).2 : ℂ) =
      Poincare4D.GlobalSelfPlumbing.normalRadius • (((childPhase sign k v * angleH x.1 : Circle)) : ℂ) := by
  intro x v
  have hf := stdPattern_formula sign k b
  have h2 : (toPair (stdPattern sign k b)).2 = childA k + childC (n := n) • v := congrArg Prod.snd hf
  have h1 : angleH (stdPattern sign k b).1 = childPhase sign k v * angleH x.1 := by
    have e1 : (toPair (stdPattern sign k b)).1 = _ := congrArg Prod.fst hf
    change angleH (toPair (stdPattern sign k b)).1 = _
    rw [e1, Homeomorph.apply_symm_apply]
  have hnorm : ‖v‖ ≤ 2 := by
    rw [norm_conjIf]
    apply norm_tubeChart_le
    rw [norm_mul, Circle.norm_coe, one_mul, norm_conjIf]
    exact mem_closedBall_zero_iff.1 b.2.2
  refine ⟨hnorm, h2, h1, ?_, ?_⟩
  · change (Poincare4D.FiniteKinkPorts.outerRadius n / 2) • (toPair (stdPattern sign k b)).2 = _
    rw [h2]
    unfold childA childC
    have hR := Poincare4D.FiniteKinkPorts.outerRadius_pos n
    have hR1 : Poincare4D.FiniteKinkPorts.outerRadius 1 = 8 := by
      unfold Poincare4D.FiniteKinkPorts.outerRadius; norm_num
    rw [smul_add, smul_smul, smul_smul, hR1]
    have e1 : Poincare4D.FiniteKinkPorts.outerRadius n / 2 * (2 / Poincare4D.FiniteKinkPorts.outerRadius n) = 1 := by
      field_simp
    have e2 : Poincare4D.FiniteKinkPorts.outerRadius n / 2 *
        (2 / Poincare4D.FiniteKinkPorts.outerRadius n * (7 / 32) * (8 / 2)) = 7 / 8 := by
      field_simp
      ring
    rw [e1, e2, one_smul]
  · change Poincare4D.GlobalSelfPlumbing.normalRadius • (((stdPattern sign k b).1.toCircle : Circle) : ℂ) = _
    rw [← Poincare4D.ActualDesignOpenCharts.angleH_apply, h1]

theorem phase_unclamped {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (v : ℂ)
    (u : closedBall (0 : ℂ) (Poincare4D.FiniteKinkPorts.outerRadius 1)) (hu : (u : ℂ) = (4 : ℝ) • v) :
    childPhase sign k v = innerPhaseExtension sign k u := by
  have h4 : Poincare4D.FiniteKinkPorts.outerRadius 1 / 2 = 4 := by
    unfold Poincare4D.FiniteKinkPorts.outerRadius; norm_num
  unfold childPhase
  congr 1
  apply Subtype.ext
  rw [h4, ← hu]
  exact Poincare4D.ActualDesignOpenCharts.clampB_of_le _ _ (mem_closedBall_zero_iff.1 u.2)

/-! ### The guarded inverse -/

/-- The homeomorphism after the tube chart. -/
def postH {n : ℕ} (sign : Fin n → Bool) (k : Fin n) : (Real.Angle × ℂ) ≃ₜ (Real.Angle × ℂ) :=
  (conjH (sign k ^^ true)).trans (childHomeo sign k)

/-- The homeomorphism before the tube chart. -/
def preH {n : ℕ} (sign : Fin n → Bool) (k : Fin n) : (Real.Angle × ℂ) ≃ₜ (Real.Angle × ℂ) :=
  (gaugeH (sign k)).trans twistH

theorem stdPattern_split {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (a : Parameters) :
    toPair (stdPattern sign k a) = postH sign k (tubeChart (preH sign k (toPair a))) := by
  rw [← Poincare4D.ActualDesignOpenCharts.stepChart_toPair]
  rfl

theorem postH_symm {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (θ : Real.Angle) (Z : ℂ) :
    (postH sign k).symm (θ, Z) =
      (angleH.symm ((childPhase sign k ((childC (n := n))⁻¹ • (Z - childA k)))⁻¹ * angleH θ),
        conjIf (sign k ^^ true) ((childC (n := n))⁻¹ • (Z - childA k))) :=
  rfl

theorem norm_preH {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (p : Real.Angle × ℂ) :
    ‖(preH sign k p).2‖ = ‖p.2‖ := by
  obtain ⟨θ, z⟩ := p
  change ‖((angleH (-θ) ^ 2 : Circle) : ℂ) * conjIf (sign k) z‖ = ‖z‖
  rw [norm_mul, Circle.norm_coe, one_mul, norm_conjIf]

theorem inverse_holds {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (θ : Real.Angle) (Z : ℂ) :
    let v := (childC (n := n))⁻¹ • (Z - childA k)
    let y : Real.Angle × ℂ := (angleH.symm ((childPhase sign k v)⁻¹ * angleH θ), conjIf (sign k ^^ true) v)
    let x := tubeChart.symm y
    let ξ := ((((angleH x.1 ^ 2)⁻¹ : Circle) : ℂ) * x.2)
    ((θ, Z) ∈ toPair '' range (stdPattern sign k) ↔ y ∈ tubeChart.target ∧ ‖x.2‖ ≤ 2) ∧
    (y ∈ tubeChart.target → ‖x.2‖ ≤ 2 →
      ‖v‖ ≤ 2 ∧ ‖conjIf (sign k) ξ‖ = ‖x.2‖ ∧
      ∃ b : Parameters, b.1 = -x.1 ∧ (b.2 : ℂ) = conjIf (sign k) ξ ∧ toPair (stdPattern sign k b) = (θ, Z) ∧
        ∀ b' : Parameters, toPair (stdPattern sign k b') = (θ, Z) → b' = b) := by
  intro v y x ξ
  have hy_def : y = (postH sign k).symm (θ, Z) := (postH_symm sign k θ Z).symm
  -- a parameter hitting `(θ, Z)` comes from `x`
  have hhit : ∀ a : Parameters, toPair (stdPattern sign k a) = (θ, Z) →
      y ∈ tubeChart.target ∧ x = preH sign k (toPair a) := by
    intro a ha
    rw [stdPattern_split] at ha
    have hsrc : preH sign k (toPair a) ∈ tubeChart.source := by
      apply mem_tubeChart_source
      rw [norm_preH]
      have := mem_closedBall_zero_iff.1 a.2.2
      unfold wtR
      change ‖(a.2 : ℂ)‖ < 3
      linarith
    have hty : tubeChart (preH sign k (toPair a)) = y := by
      rw [hy_def, ← ha, Homeomorph.symm_apply_apply]
    refine ⟨hty ▸ tubeChart.map_source hsrc, ?_⟩
    show tubeChart.symm y = _
    rw [← hty, tubeChart.left_inv hsrc]
  have hξ : ‖conjIf (sign k) ξ‖ = ‖x.2‖ := by
    rw [norm_conjIf, norm_mul, Circle.norm_coe, one_mul]
  -- under the guard, the literal parameter
  have hbuild : y ∈ tubeChart.target → ‖x.2‖ ≤ 2 →
      ∃ b : Parameters, b.1 = -x.1 ∧ (b.2 : ℂ) = conjIf (sign k) ξ ∧ toPair (stdPattern sign k b) = (θ, Z) ∧
        preH sign k (toPair b) = x := by
    intro hy hx
    refine ⟨(-x.1, ⟨conjIf (sign k) ξ, mem_closedBall_zero_iff.2 (hξ.trans_le hx)⟩), rfl, rfl, ?_, ?_⟩
    · have hpre : preH sign k (toPair (-x.1, ⟨conjIf (sign k) ξ, mem_closedBall_zero_iff.2 (hξ.trans_le hx)⟩)) = x := by
        change ((- -x.1), ((angleH (- -x.1) ^ 2 : Circle) : ℂ) * conjIf (sign k) (conjIf (sign k) ξ)) = x
        rw [neg_neg, conjIf_conjIf]
        refine Prod.ext rfl ?_
        show ((angleH x.1 ^ 2 : Circle) : ℂ) * ((((angleH x.1 ^ 2)⁻¹ : Circle) : ℂ) * x.2) = x.2
        rw [← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
      rw [stdPattern_split, hpre, tubeChart.right_inv hy, hy_def, Homeomorph.apply_symm_apply]
    · change ((- -x.1), ((angleH (- -x.1) ^ 2 : Circle) : ℂ) * conjIf (sign k) (conjIf (sign k) ξ)) = x
      rw [neg_neg, conjIf_conjIf]
      refine Prod.ext rfl ?_
      show ((angleH x.1 ^ 2 : Circle) : ℂ) * ((((angleH x.1 ^ 2)⁻¹ : Circle) : ℂ) * x.2) = x.2
      rw [← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨_, ⟨a, rfl⟩, ha⟩
    obtain ⟨hy, hx⟩ := hhit a ha
    refine ⟨hy, ?_⟩
    rw [hx, norm_preH]
    exact mem_closedBall_zero_iff.1 a.2.2
  · rintro ⟨hy, hx⟩
    obtain ⟨b, -, -, hb, -⟩ := hbuild hy hx
    exact ⟨_, ⟨b, rfl⟩, hb⟩
  · intro hy hx
    obtain ⟨b, hb1, hb2, hb, hpre⟩ := hbuild hy hx
    have hv : ‖v‖ ≤ 2 := by
      have hyx : y = tubeChart x := (tubeChart.right_inv hy).symm
      have hn : ‖y.2‖ ≤ 2 := by
        rw [hyx]
        exact norm_tubeChart_le hx
      rw [← norm_conjIf (sign k ^^ true)]
      exact hn
    refine ⟨hv, hξ, b, hb1, hb2, hb, fun b' hb' => ?_⟩
    obtain ⟨-, hx'⟩ := hhit b' hb'
    apply Poincare4D.ActualTypeIIFirstHeight.toPair_injective
    exact (preH sign k).injective (hx'.symm.trans hpre.symm)

/-! ### The actual successor consumer -/

theorem successor_holds (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (h : Bool) (v₀ : Desc T D w 0)
    (z : closedBall (0 : ℂ) 2) :
    let a := (T.children (D + 1) v₀.val).1
    let k := (T.children (D + 1) v₀.val).2
    let sign := T.sign (D + 1) a
    let θ := -hatchAngle h
    let Z := diskU (parentSign T D w) (hatchAngle h) z
    let v := (childC (n := T.kinkCount (D + 1) a))⁻¹ • (Z - childA k)
    let y : Real.Angle × ℂ := (angleH.symm ((childPhase sign k v)⁻¹ * angleH θ), conjIf (sign k ^^ true) v)
    a = w ∧
    (hatchMap h z ∈ descPiece T D w L 0 (h, v₀) ↔ y ∈ tubeChart.target ∧ ‖(tubeChart.symm y).2‖ ≤ 2) := by
  intro a k sign θ Z v y
  refine ⟨v₀.property, ?_⟩
  rw [descPiece_eq T D w L h 0 v₀]
  have hmem : hatchMap h z ∈ (fun z' : closedBall (0 : ℂ) 2 => hatchMap h z') ''
      {z' : closedBall (0 : ℂ) 2 | hatchParam T D w h z' ∈ range (relStd T (D + 1) (0 + 1) v₀.val)} ↔
      hatchParam T D w h z ∈ range (relStd T (D + 1) (0 + 1) v₀.val) := by
    constructor
    · rintro ⟨z', hz', he⟩
      have : z' = z := Subtype.ext (hatchMap_injective h he)
      exact this ▸ hz'
    · intro hz
      exact ⟨z, hz, rfl⟩
  rw [hmem]
  change hatchParam T D w h z ∈ range (stdPattern sign k) ↔ _
  rw [← (Poincare4D.ActualTypeIIFirstHeight.toPair_injective).mem_set_image]
  exact (inverse_holds sign k θ Z).1

/-- **The actual hatch meridian trace, one-step equations and guarded inverse** (frozen
`originalHatchMeridianTarget`). -/
theorem hatchMeridian_holds : originalHatchMeridianTarget :=
  ⟨fun T D w L h => ⟨hatch_eq_image h, isometry_diskU _ _,
      fun z => ⟨diskUinv_diskU _ _ z, diskU_diskUinv _ _ z, norm_diskU _ _ z⟩,
      fun z => read_hatch T D w L h z, fun j v => descPiece_eq T D w L h j v⟩,
    fun _ sign k => ⟨childA_eq k, childC_eq, fun b => forward_holds sign k b,
      fun v u hu => phase_unclamped sign k v u hu, fun θ Z => inverse_holds sign k θ Z⟩,
    fun T D w L h v₀ z => successor_holds T D w L h v₀ z⟩

end Poincare4D.ActualTypeIIHatchMeridian
