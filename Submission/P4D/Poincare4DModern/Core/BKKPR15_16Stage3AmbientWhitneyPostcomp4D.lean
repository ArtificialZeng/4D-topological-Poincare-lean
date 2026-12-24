import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3PreserveTransverseAvoidPoints4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3WhitneyExtraProbes4D
import Submission.P4D.Poincare4DModern.Outer.WallTrappedMorseSmaleUnconditional5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
A compactly supported smooth ambient diffeomorphism changes the actual
Whitney framing and its collar together, preserving every defining
equation and all self-intersection predicates. If its support lies in
the preselected fixed compact envelope, the new full framing does too.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

/-- A diffeomorphism fixed off its support preserves that support
and every larger set, with no need for a separate support image
hypothesis. -/
theorem SmoothDiffeo4D.image_subset_of_supported
    (φ : SmoothDiffeo4D M) {C E : Set M}
    (hfix : ∀ x, x ∉ C → φ x = x) (hCE : C ⊆ E) :
    φ '' E ⊆ E := by
  rintro _ ⟨x,hx,rfl⟩
  by_cases hxC : x ∈ C
  · apply hCE
    by_contra hnot
    have hEq : φ (φ x) = φ x := hfix _ hnot
    have he : φ x = x := φ.injective hEq
    exact hnot (by rw [he]; exact hxC)
  · rw [hfix x hxC]
    exact hx

theorem SmoothDiffeo4D.pointwise_support
    (φ : SmoothDiffeo4D M) {C : Set M}
    (hfix : ∀ x, x ∉ C → φ x = x) (x : M) :
    φ x = x ∨ (x ∈ C ∧ φ x ∈ C) := by
  by_cases hx : x ∈ C
  · exact Or.inr ⟨hx,φ.image_subset_of_supported hfix Subset.rfl ⟨x,hx,rfl⟩⟩
  · exact Or.inl (hfix x hx)

private def whitneyLensEmbedLinear : Euc 2 →L[ℝ] Euc4 :=
  ({ toFun := fun p => WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0]
     map_add' := fun x y => by ext i; fin_cases i <;> simp
     map_smul' := fun c p => by ext i; fin_cases i <;> simp } :
    Euc 2 →ₗ[ℝ] Euc4).toContinuousLinearMap

private lemma whitneyLensEmbedLinear_injective : Function.Injective whitneyLensEmbedLinear := by
  intro p q he
  ext i
  fin_cases i
  · exact congrArg (fun z : Euc4 => z 1) he
  · exact congrArg (fun z : Euc4 => z 2) he

/-- Full regularity of a locally smooth four-dimensional normal map
implies immersion of its two-dimensional lens restriction. -/
theorem stage3_lens_immersion_of_framing_regular
    {F : Euc4 → M} {U : Set Euc4} (hU : IsOpen U)
    (hF : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F U)
    (hreg : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (p : Euc 2) (hp : (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0] : Euc4) ∈ U) :
    IsManifoldImmersionAt 2 4 (fun q : Euc 2 => F (WithLp.toLp 2 ![(0:ℝ),q 0,q 1,0])) p := by
  let z := whitneyLensEmbedLinear p
  have hz : z ∈ U := hp
  have hFz := hF.contMDiffAt (hU.mem_nhds hz)
  have he : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞
      (chartAt Euc4 (F z)) (F z) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas
      (I := 𝓘(ℝ,Euc4)) (n := ∞) _) (mem_chart_source _ _)
  have hd : DifferentiableAt ℝ (chartAt Euc4 (F z) ∘ F) z :=
    (contMDiffAt_iff_contDiffAt.mp (he.comp _ hFz)).differentiableAt (by simp)
  change Function.Injective (fderiv ℝ ((chartAt Euc4 (F z) ∘ F) ∘ whitneyLensEmbedLinear) p)
  rw [(hd.hasFDerivAt.comp p whitneyLensEmbedLinear.hasFDerivAt).fderiv]
  exact (hreg z hz).injective.comp whitneyLensEmbedLinear_injective

variable {r : M → HalfLine} {δW : ControlRadius} {K_fill : Set M}
  {ρ : ℝ} {Φ : Euc4 → M}
  (W : FramedWhitneyDiscOnCollar4D r δW K_fill ρ Φ)

/-- The actual framed Whitney map postcomposed with a supported ambient
diffeomorphism. Both the new core and the new collar are the true
postcomposed maps, not new arbitrarily chosen fillings. -/
def FramedWhitneyDiscOnCollar4D.postcompose_supported
    (φ : SmoothDiffeo4D M) {C E : Set M}
    (hfix : ∀ x, x ∉ C → φ x = x) (hCE : C ⊆ E)
    (hCK : Disjoint C K_fill)
    (hEsmall : HasControlDiameter r δW E)
    (hWsub : W.Ψ_W '' Metric.thickening W.r_W parabLens4D ⊆ E) :
    FramedWhitneyDiscOnCollar4D r δW K_fill ρ (φ ∘ Φ) := by
  let Ψ := φ ∘ W.Ψ_W
  have hsm : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ Ψ
      (Metric.thickening W.r_W parabLens4D) :=
    φ.contMDiff_fwd.comp_contMDiffOn W.contMDiffOn_Ψ
  have hreg : ∀ z ∈ Metric.thickening W.r_W parabLens4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ z) ∘ Ψ) z) :=
    fun z hz => φ.bijective_fderiv_comp
      (W.contMDiffOn_Ψ.contMDiffAt (Metric.isOpen_thickening.mem_nhds hz))
      (W.bij_fderiv_Ψ z hz)
  have hImg : Ψ '' Metric.thickening W.r_W parabLens4D ⊆ E := by
    rintro _ ⟨z,hz,rfl⟩
    exact φ.image_subset_of_supported hfix hCE ⟨W.Ψ_W z,hWsub ⟨z,hz,rfl⟩,rfl⟩
  let U := W.exists_open_smooth_core.choose
  have hU : IsOpen U := W.exists_open_smooth_core.choose_spec.1
  have hLens : parabLens2D ⊆ U := W.exists_open_smooth_core.choose_spec.2.1
  have hcoreSm : ContMDiffOn (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ W.wCore U :=
    W.exists_open_smooth_core.choose_spec.2.2
  refine
    { m := W.m
      ε := W.ε
      lam_box := W.lam_box
      r_W := W.r_W
      r_top := W.r_top
      hε_pos := W.hε_pos
      hε_le := W.hε_le
      hlam_pos := W.hlam_pos
      hlam_lt := W.hlam_lt
      hrW_pos := W.hrW_pos
      hrW_lt := W.hrW_lt
      hrtop_pos := W.hrtop_pos
      hrtop_le := W.hrtop_le
      hrtop_lt := W.hrtop_lt
      Ψ_W := Ψ
      contMDiffOn_Ψ := hsm
      bij_fderiv_Ψ := hreg
      eq_topTwist_near_bdry := fun z hz => congrArg φ (W.eq_topTwist_near_bdry z hz)
      eq_parabSheetF := fun s t hs ht => congrArg φ (W.eq_parabSheetF s t hs ht)
      eq_parabSheetG := fun t s hs ht => congrArg φ (W.eq_parabSheetG t s hs ht)
      disj_K := ?_
      small := hEsmall.mono hImg
      core_imm := ?_
      core_self_transv := ?_
      core_finite_dp := ?_
      core_dp_int := ?_
      core_outer_eq_collarTwist := fun p hp hnot => congrArg φ (W.core_outer_eq_collarTwist p hp hnot) }
  · apply Set.disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ hK
    rcases φ.pointwise_support hfix (W.Ψ_W z) with he | hC
    · exact Set.disjoint_left.mp W.disj_K ⟨z,hz,rfl⟩ (he ▸ hK)
    · exact Set.disjoint_left.mp hCK hC.2 hK
  · intro p hp
    exact stage3_lens_immersion_of_framing_regular Metric.isOpen_thickening hsm hreg p
      (Metric.self_subset_thickening W.hrW_pos _ ⟨rfl,rfl,hp⟩)
  · intro p hp q hq hne
    exact isManifoldTransverseAt_comp_diffeo φ.contMDiff_fwd φ.contMDiff_bwd
      (hcoreSm.contMDiffAt (hU.mem_nhds (hLens hp)))
      (hcoreSm.contMDiffAt (hU.mem_nhds (hLens hq)))
      (W.core_self_transv p hp q hq hne)
  · refine W.core_finite_dp.subset ?_
    rintro ⟨p,q⟩ ⟨hp,hq,hne,he⟩
    exact ⟨hp,hq,hne,φ.injective he⟩
  · intro p hp q hq hne he
    exact W.core_dp_int p hp q hq hne (φ.injective he)

/-- Full framing support remains in the fixed preselected envelope. -/
theorem FramedWhitneyDiscOnCollar4D.postcompose_supported_image_sub
    (φ : SmoothDiffeo4D M) {C E : Set M}
    (hfix : ∀ x, x ∉ C → φ x = x) (hCE : C ⊆ E) (hCK : Disjoint C K_fill)
    (hEsmall : HasControlDiameter r δW E)
    (hWsub : W.Ψ_W '' Metric.thickening W.r_W parabLens4D ⊆ E) :
    (W.postcompose_supported φ hfix hCE hCK hEsmall hWsub).Ψ_W ''
        Metric.thickening W.r_W parabLens4D ⊆ E := by
  rintro _ ⟨z,hz,rfl⟩
  exact φ.image_subset_of_supported hfix hCE ⟨W.Ψ_W z,hWsub ⟨z,hz,rfl⟩,rfl⟩

#print axioms FramedWhitneyDiscOnCollar4D.postcompose_supported
#print axioms FramedWhitneyDiscOnCollar4D.postcompose_supported_image_sub

end Poincare4DModern.Core
