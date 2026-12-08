import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_DualExcision4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09B2_ContractionAndHomotopy4D
import Poincare4DModern.Core.OAIGeometricMeridianFilling4D

/-! A positive construction on the original dual after excising its protected
pole. A smooth positive width works over the entire stereographic plane. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private swarmW09B_euc4Fst_prod swarmW09B_euc4Snd_prod from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09B2_ContractionAndHomotopy4D

private theorem smooth_width {M : Type} [TopologicalSpace M] (F : Euc 2 × Euc 2 → M)
    (hF : Continuous F) {Z : Set M} (hZ : IsClosed Z) (h0 : ∀ u, F (u,0) ∉ Z) :
    ∃ g : Euc 2 → ℝ, ContDiff ℝ ∞ g ∧ ∀ u,
      0 < g u ∧ g u ≤ 1 ∧ ∀ v : Euc 2, ‖v‖ ≤ g u → F (u,v) ∉ Z := by
  let t (u : Euc 2) : Set ℝ :=
    {c | 0 < c ∧ c ≤ 1 ∧ ∀ v : Euc 2, ‖v‖ ≤ c → F (u,v) ∉ Z}
  have hconv (u) : Convex ℝ (t u) := by
    refine convex_iff_ordConnected.mpr ⟨?_⟩
    intro a ha b hb c hc
    exact ⟨lt_of_lt_of_le ha.1 hc.1, hc.2.trans hb.2.1,
      fun v hv => hb.2.2 v (hv.trans hc.2)⟩
  have hloc (u : Euc 2) : ∃ c : ℝ, ∀ᶠ y in 𝓝 u, c ∈ t y := by
    have hO : IsOpen (F ⁻¹' Zᶜ) := hZ.isOpen_compl.preimage hF
    obtain ⟨U,V,hU,hV,hu,hv,hbox⟩ := isOpen_prod_iff.mp hO u (0 : Euc 2) (h0 u)
    obtain ⟨b,hb,hbV⟩ := Metric.isOpen_iff.mp hV 0 hv
    refine ⟨min 1 (b/2),?_⟩
    filter_upwards [hU.mem_nhds hu] with y hy
    refine ⟨lt_min zero_lt_one (half_pos hb), min_le_left _ _, fun v hw => ?_⟩
    exact hbox (Set.mk_mem_prod hy (hbV (mem_ball_zero_iff.mpr
      (lt_of_le_of_lt (hw.trans (min_le_right _ _)) (half_lt_self hb)))))
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    (n := (⊤ : ℕ∞)) (𝓘(ℝ,Euc 2)) hconv hloc
  exact ⟨g,contMDiff_iff_contDiff.mp g.contMDiff,hg⟩

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η δ : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r η K ι}
  (S : Stage3CleanDualOutput P δ)

local notation "Z" => stage3WhitneyObstacle P S.F'

/-- The punctured dual carries a single smooth normal-width function, extending
over its whole noncompact parameter plane. Its regular framed tube clears the
protected sheets and stays within the original spherical diameter bound. -/
theorem cdxAstra25_punctured_dual_regular_tube (i : ι) :
    ∃ p : SphereS2, (S.G' i).core ⁻¹' Z = {p} ∧
      let Ψ : Euc4 → M := fun z => (S.G' i).extMap
        ((swarmW09B_sphereChart p (euc4FstCLM z)).1,euc4SndCLM z)
      ∃ g : Euc 2 → ℝ, ContDiff ℝ ∞ g ∧ (∀ u, 0 < g u ∧ g u ≤ 1) ∧
        ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ Ψ ∧
        (∀ u v : Euc 2, ‖v‖ ≤ g u →
          Ψ (euc2ProdToEuc4 (u,v)) ∉ Z ∧ Function.Bijective
            (fderiv ℝ (chartAt Euc4 (Ψ (euc2ProdToEuc4 (u,v))) ∘ Ψ) (euc2ProdToEuc4 (u,v)))) ∧
        HasControlDiameter r δ (Ψ '' {z | ‖euc4SndCLM z‖ ≤ g (euc4FstCLM z)}) := by
  obtain ⟨p,hp,_⟩ := cdxAstra25_dual_retained_width_iff S i
  refine ⟨p,hp,?_⟩
  intro Ψ
  let F : Euc 2 × Euc 2 → M := fun q => (S.G' i).extMap ((swarmW09B_sphereChart p q.1).1,q.2)
  have hF : Continuous F := (S.G' i).contMDiff_extMap.continuous.comp
    (((swarmW09B_sphereChart_contDiff p).continuous.comp continuous_fst).prodMk continuous_snd)
  have h0 (u : Euc 2) : F (u,0) ∉ Z := by
    change (S.G' i).extMap ((swarmW09B_sphereChart p u).1,0) ∉ Z
    rw [(S.G' i).extMap_eq (swarmW09B_sphereChart p u) ⟨0,mem_closedBall_self zero_le_one⟩]
    intro h
    have hm : swarmW09B_sphereChart p u ∈ (S.G' i).core ⁻¹' Z := h
    rw [hp,mem_singleton_iff] at hm
    exact swarmW09B_sphereChart_ne_pole p u hm
  obtain ⟨g,hg,hgood⟩ := smooth_width F hF S.isClosed_obstacleW h0
  refine ⟨g,hg,fun u => ⟨(hgood u).1,(hgood u).2.1⟩,?_,?_,?_⟩
  · exact (S.G' i).contMDiff_extMap.comp
      (((swarmW09B_sphereChart_contDiff p).comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff).contMDiff
  · intro u v hv
    refine ⟨?_,?_⟩
    · dsimp only [Ψ]
      rw [swarmW09B_euc4Fst_prod,swarmW09B_euc4Snd_prod]
      exact (hgood u).2.2 v hv
    · exact swarmW09B_sphereChart_framed_regular (S.G' i) (S.G'_bij i) p u
        ⟨v,mem_closedBall_zero_iff.mpr (hv.trans (hgood u).2.1)⟩
  · apply (S.G'_small i).mono
    rintro _ ⟨z,hz,rfl⟩
    change ‖euc4SndCLM z‖ ≤ g (euc4FstCLM z) at hz
    let v : ClosedD2 := ⟨euc4SndCLM z,mem_closedBall_zero_iff.mpr (hz.trans (hgood _).2.1)⟩
    exact ⟨(swarmW09B_sphereChart p (euc4FstCLM z),v),((S.G' i).extMap_eq _ v).symm⟩

/-- Every loop with a lift off the pole bounds on the actual donor, with a
positive uniform thickness and the full donor diameter estimate. -/
theorem cdxAstra25_punctured_dual_fills_lifted_loop (i : ι) :
    ∃ p : SphereS2, (S.G' i).core ⁻¹' Z = {p} ∧
      ∀ γ : C(BoundaryS1,SphereS2), (∀ z, γ z ≠ p) →
        ∃ f : C(ClosedD2,SphereS2), (∀ z, f (boundaryS1ToD2 z) = γ z) ∧
          ∃ e > (0 : ℝ), (∀ u (v : ClosedD2), ‖v.1‖ < e → (S.G' i).framing (f u,v) ∉ Z) ∧
            HasControlDiameter r δ ((S.G' i).framing '' (Set.range f ×ˢ {v : ClosedD2 | ‖v.1‖ < e})) := by
  obtain ⟨p,hp,h⟩ := cdxAstra25_dual_retained_width_iff S i
  refine ⟨p,hp,?_⟩
  intro γ hγ
  obtain ⟨f,hb,hf⟩ := exists_puncturedSphere_meridianFill p γ hγ
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  obtain ⟨e,he,ha⟩ := (h (Set.range f) (isCompact_range f.continuous)).mp
    (fun ⟨u,hu⟩ => hf u hu)
  exact ⟨f,hb,e,he,fun u => ha (f u) ⟨u,rfl⟩,(S.G'_small i).mono (Set.image_subset_range _ _)⟩

#print axioms cdxAstra25_punctured_dual_regular_tube
#print axioms cdxAstra25_punctured_dual_fills_lifted_loop
end Poincare4DModern.Core
