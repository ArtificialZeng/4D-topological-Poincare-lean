import B2SBornCoreExit

noncomputable section
set_option autoImplicit false
open Set Metric Filter Function Topology TopologicalSpace Manifold Bundle
open scoped Manifold ContDiff
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open NativeRelativeCriticalSwap

attribute [local instance] finrank_real_complex_fact'
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E5)

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {e : PartialDiffeomorph IE nativeModel E5 (W U) ∞} {a h₀ b : ℝ}
  {B : NativeBirthHeight S e a h₀ b} {O : Set (W U)}

local notation "p" => e (axis B.localBirth.r)

omit [T2Space P] in
theorem bornExitFace_coordinate (F : NativeBirthField B O) (z : Circle) :
    ∃ i : Fin 5, |bornAttachingCoordinates F (bornExitDrop F z) z.val i| = F.low.r₀ := by
  let y := bornAttachingCoordinates F (bornExitDrop F z) z.val
  have hn : ‖y‖ = F.low.r₀ := bornExitDrop_face F z
  change ∃ i : Fin 5, |y i| = F.low.r₀
  by_contra! h
  have hlt : ‖y‖ < F.low.r₀ := (pi_norm_lt_iff F.low.hr₀).mpr (fun i => by
    rw [Real.norm_eq_abs]
    exact lt_of_le_of_ne ((norm_le_pi_norm y i).trans_eq hn) (h i))
  rw [hn] at hlt
  exact (lt_irrefl _ hlt)

/-- The actual solution crosses the physical face to first order on its
outgoing side. The argument reads the signed coordinate of a touching wall. -/
theorem bornExitFlow_crosses_face (F : NativeBirthField B O) {ε : ℝ}
    (hε : 0 < ε) (hr : √(2*ε) < F.low.r₀)
    (G : NativeBornTubeFlow F (bornExitChamberImage F ε)) (z : Circle) :
    ∀ᶠ t : ℝ in 𝓝[>] (bornFaceExitTime F ε z),
      bornFlowCylinder G ε (t,z) ∈ G.region ∧
      F.low.r₀ < ‖F.low.χ.symm (bornFlowCylinder G ε (t,z))‖ ∧
      bornFlowCylinder G ε (t,z) ∉ bornExitChamberImage F ε := by
  let τ := bornFaceExitTime F ε z
  let w : ℝ → W U := fun t => bornFlowCylinder G ε (t,z)
  let c : E5 := bornExitDirection F z
  let ρ := Real.sqrt (2*(ε+τ))
  have hτ : 0 < τ := bornFaceExitTime_pos F hr z
  have htτ : τ ∈ Icc (0:ℝ) τ := ⟨hτ.le,le_rfl⟩
  have hdrop : ε+τ = bornExitDrop F z := by unfold τ bornFaceExitTime; ring
  have hρ : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) τ) : w t = bornCylinder F ε (t,z) :=
    bornExitFlow_eq F hε hr G z ⟨by linarith [ht.1],ht.2⟩
  have hmem (t : ℝ) (ht : t ∈ Icc (0:ℝ) τ) :
      bornAttachingCoordinates F (ε+t) z.val ∈ bornExitChamber F ε :=
    bornExitParam_mem F hε z ⟨by linarith [ht.1],ht.2⟩
  have hphase (t : ℝ) (ht : t ∈ Icc (0:ℝ) τ) :
      F.low.χ.symm (w t) = bornAttachingCoordinates F (ε+t) z.val :=
    (congrArg F.low.χ.symm (he t ht)).trans
      (F.low.χ.left_inv (F.low.hball (bornExitChamber_ball F ε (hmem t ht))))
  obtain ⟨i,hi⟩ := bornExitFace_coordinate F z
  have hwall : |F.low.χ.symm (w τ) i| = F.low.r₀ := by
    rw [hphase τ htτ,hdrop]
    exact hi
  have hsign (t : ℝ) (ht : t ∈ Icc (0:ℝ) τ) :
      F.low.χ.symm (w t) i = √(2*(ε+t))*c i := by
    rw [hphase t ht,bornAttachingCoordinates_eq_exitDirection F (ε+t) z]
    rfl
  have hci : c i ≠ 0 := by
    intro hz
    rw [hsign τ htτ,hz,mul_zero,abs_zero] at hwall
    exact F.low.hr₀.ne' hwall.symm
  let f : ℝ → ℝ := fun t => c i * F.low.χ.symm (w t) i
  let g : ℝ → ℝ := fun t => √(2*(ε+t)) * (c i)^2
  have hfg (t : ℝ) (ht : t ∈ Icc (0:ℝ) τ) : f t = g t := by
    unfold f g
    rw [hsign t ht]
    ring
  have hw : ContMDiff IR nativeModel ∞ w :=
    G.smooth.comp (contMDiff_id.prodMk (contMDiff_const (c := bornAttachingCircle F ε z)))
  have hx : w τ ∈ F.low.χ '' ball (0:E5) F.low.R' := by
    rw [he τ htτ]
    exact ⟨_,bornExitChamber_ball F ε (hmem τ htτ),rfl⟩
  have hχ : ContMDiffAt nativeModel IE ∞ F.low.χ.symm (w τ) := by
    exact (F.low.contMDiffAt_symm hx).comp (w τ) ((modelChange U).contMDiff (w τ))
  have hiC : ContMDiffAt IE IR ∞ (fun y:E5 => y i) (F.low.χ.symm (w τ)) :=
    (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) i).contMDiff (F.low.χ.symm (w τ))
  have hf : DifferentiableAt ℝ f τ := by
    have hh : ContMDiffAt IR IR ∞ f τ := contMDiffAt_const.mul
      (hiC.comp τ (hχ.comp τ (hw τ)))
    exact (hh.contDiffAt).differentiableAt (by simp)
  have hsqrt : HasDerivAt (fun t : ℝ => √(2*(ε+t))) ρ⁻¹ τ := by
    have hlin : HasDerivAt (fun t : ℝ => 2*(ε+t)) 2 τ := by
      simpa using ((hasDerivAt_id τ).const_add ε).const_mul (2:ℝ)
    convert hlin.sqrt (by positivity : (2*(ε+τ)) ≠ 0) using 1
    change ρ⁻¹ = 2 / (2 * ρ)
    field_simp
  have hg : HasDerivAt g (ρ⁻¹*(c i)^2) τ := hsqrt.mul_const _
  have huniq := uniqueDiffOn_Icc hτ τ htτ
  have hd := (hg.hasDerivWithinAt.congr_of_mem hfg htτ).derivWithin huniq
  rw [hf.hasDerivAt.hasDerivWithinAt.derivWithin huniq] at hd
  have hf' : HasDerivAt f (ρ⁻¹*(c i)^2) τ := by rw [← hd]; exact hf.hasDerivAt
  have hpos : 0 < ρ⁻¹*(c i)^2 := mul_pos (inv_pos.mpr hρ) (sq_pos_of_ne_zero hci)
  have hright : ∀ᶠ t in 𝓝[>] τ, 0 < slope f τ t :=
    (hf'.tendsto_slope.mono_left (nhdsGT_le_nhdsNE τ)).eventually (eventually_gt_nhds hpos)
  have hxT : w τ ∈ bornExitChamberImage F ε := by rw [he τ htτ]; exact ⟨_,hmem τ htτ,rfl⟩
  have hreg : ∀ᶠ t in 𝓝[>] τ, w t ∈ G.region :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (hw.continuous.continuousAt.eventually_mem (G.open_region.mem_nhds (G.tube_in hxT)))
  filter_upwards [hright, hreg, self_mem_nhdsWithin] with t hsl htR ht
  have hs : f τ < f t := by
    rw [slope_def_field] at hsl
    have hgt : τ < t := ht
    exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hgt)).mp hsl)
  have hnonneg : 0 ≤ f τ := by rw [hfg τ htτ]; positivity
  have habs : |c i| * F.low.r₀ < |c i| * |F.low.χ.symm (w t) i| := by
    calc
      _ = |f τ| := by rw [show f τ = c i * F.low.χ.symm (w τ) i from rfl, abs_mul,hwall]
      _ = f τ := abs_of_nonneg hnonneg
      _ < f t := hs
      _ = _ := by
        rw [← abs_of_pos (hnonneg.trans_lt hs),show f t = c i * F.low.χ.symm (w t) i from rfl,abs_mul]
  have hnorm : F.low.r₀ < ‖F.low.χ.symm (w t)‖ := by
    have h : F.low.r₀ < |F.low.χ.symm (w t) i| := by
      by_contra! hh
      exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hh (abs_nonneg (c i)))) habs
    exact h.trans_le (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (F.low.χ.symm (w t)) i)
  refine ⟨htR,hnorm,?_⟩
  rintro ⟨y,hy,heq⟩
  change F.low.χ y = w t at heq
  rw [← heq,F.low.χ.left_inv (F.low.hball (bornExitChamber_ball F ε hy))] at hnorm
  exact (not_lt_of_ge hy.1) hnorm

theorem bornExitFlow_original_chart_overlap (F : NativeBirthField B O) {ε : ℝ}
    (hε : 0 < ε) (hr : √(2*ε) < F.low.r₀)
    (G : NativeBornTubeFlow F (bornExitChamberImage F ε))
    (hO : O ⊆ e '' ball (0:E5) B.δ) (z : Circle) :
    let x := bornFlowCylinder G ε (bornFaceExitTime F ε z,z)
    x ∈ F.K ∧ e.symm x ∈ ball (0:E5) B.δ ∧ e (e.symm x) = x ∧
      B.f x = h₀+B.localBirth.h (e.symm x) := by
  let τ := bornFaceExitTime F ε z
  let x := bornFlowCylinder G ε (τ,z)
  have ht : τ ∈ Icc (-(ε/2)) (bornFaceExitTime F ε z) :=
    ⟨by linarith [bornFaceExitTime_pos F hr z],le_rfl⟩
  have hχ : x = bornCylinder F ε (τ,z) := bornExitFlow_eq F hε hr G z ht
  have hx : x ∈ F.K := by
    rw [hχ]
    exact F.low_in ⟨_,bornExitChamber_ball F ε (bornExitParam_mem F hε z ht),rfl⟩
  obtain ⟨y,hy,hyx⟩ := hO (F.support_in hx)
  have hinv : e.symm x = y := by rw [← hyx]; exact e.left_inv (B.ball_source hy)
  refine ⟨hx,hinv.symm ▸ hy,?_,?_⟩
  · change e (e.symm x) = x
    rw [hinv]
    exact hyx
  · change B.f x = h₀+B.localBirth.h (e.symm x)
    rw [hinv,← hyx]
    exact B.on_chart y hy

end Poincare4D.B2S
