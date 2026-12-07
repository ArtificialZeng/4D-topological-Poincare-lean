import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_03_DualFactoryObstruction4D

/-!
# Adversarial normal-tube obstacle

A room whose closure avoids the base does not authorize moving through the
complement of that room. This constructs a closed obstacle excluding all
routes out of the normal tube and the separated room.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section NormalTube


variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}


private lemma cdxS1_regular_sub_surface (S : FramedSurface) :
    S.sites.regularInterior ⊆ S.sites.surface :=
  sdiff_subset.trans sdiff_subset

set_option maxHeartbeats 2000000 in
/-- A normal projection on the open complement of an adversarial closed set.
The regular Stage-3 surface lies entirely in that complement, as does the
external room, but the two regions are separated. -/
theorem cdxS1_exists_normalTube_obstacle {k : OG.κ}
    (T : P1BDirectRerootedSixLevel D H5.U k) (S : FramedSurface)
    (hS : S.image ⊆ T.W) {U : Set M} (hU : IsOpen U)
    (hUdis : Disjoint (closure U) (T.Φ '' S.image)) :
    ∃ (V : Set M) (ν : M → Euc2),
      IsOpen V ∧ Disjoint V U ∧
      T.Φ '' (S.parametrization '' S.sites.regularInterior) ⊆ V ∧
      ContinuousOn ν (U ∪ V) ∧
      (∀ x ∈ U ∪ V, ν x = 0 ↔ x ∈ T.Φ '' S.image) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc2)) ∞ ν V ∧
      (∀ y ∈ V, y ∈ T.Φ '' S.image →
        Surjective (fderiv ℝ (ν ∘ (chartAt Euc4 y).symm) (chartAt Euc4 y y))) := by
  classical
  obtain ⟨e, hzero, hEd, heq⟩ := S.diffeoOn.extends_to_partialHomeomorph S.sites.isCompact_zeroSection
  have hEinv := hEd.symm
  let E := complexTwoToEuc4CLE_A8
  let W_e : Set Euc4 := E.symm ⁻¹' T.W
  let F : Euc4 → M := T.Φ ∘ E.symm
  have hWe_o : IsOpen W_e := T.openW.preimage E.symm.continuous
  have hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W_e :=
    T.smooth.comp E.symm.contDiff.contMDiff.contMDiffOn fun _ h => h
  have hFb : ∀ z ∈ W_e, Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z) := by
    intro z hz
    have hdiff := (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := T.Φ (E.symm z))).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        (T.smooth.contMDiffAt (T.openW.mem_nhds hz)))).differentiableAt (by simp)
    have hfn : chartAt Euc4 (F z) ∘ F = (chartAt Euc4 (T.Φ (E.symm z)) ∘ T.Φ) ∘ ⇑E.symm := rfl
    rw [hfn, (hdiff.hasFDerivAt.comp z E.symm.hasFDerivAt).fderiv]
    exact (T.regular _ hz).comp E.symm.bijective
  have hFinj : InjOn F W_e :=
    fun _ hx _ hy hxy => E.symm.injective (T.injective hx hy hxy)
  obtain ⟨ψ, hFo, hψcd, hψleft, hψright, hψmem⟩ :=
    exists_smooth_inverse_of_injOn_immersion hWe_o hF_cd hFb hFinj
  have hFImg : F '' W_e = T.Φ '' T.W := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩; exact ⟨E.symm z, hz, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨E z, by change E.symm (E z) ∈ T.W; simpa using hz,
        by change T.Φ (E.symm (E z)) = T.Φ z; rw [E.symm_apply_apply]⟩
  let Cdom := e.source ∩ S.sites.regularInterior ×ˢ (univ : Set ℂ)
  have hCdom_o : IsOpen Cdom := e.open_source.inter (S.sites.regularInterior_open.prod isOpen_univ)
  let B := e '' Cdom
  have hBo : IsOpen B := (hEd.mono inter_subset_left).image hCdom_o
  let B_e := E.symm ⁻¹' B
  have hBe_o : IsOpen B_e := hBo.preimage E.symm.continuous
  let V : Set M := ((F '' W_e) ∩ ψ ⁻¹' B_e) \ closure U
  have hVo : IsOpen V := (hψcd.continuousOn.isOpen_inter_preimage hFo hBe_o).sdiff isClosed_closure
  have hVU : Disjoint V U :=
    Set.disjoint_left.mpr fun _ hx hy => hx.2 (subset_closure hy)
  let ν0 : Euc4 → Euc2 := fun z => complexToEuc2CLE_A8 (e.symm (E.symm z)).2
  let ν : M → Euc2 := fun x => if x ∈ U then complexToEuc2CLE_A8 1 else ν0 (ψ x)
  have hνV (y : M) (hy : y ∈ V) : ν y = ν0 (ψ y) :=
    ite_eq_right (Set.disjoint_left.mp hVU hy)
  have hν0 (z : Euc4) (hz : z ∈ B_e) : ContDiffAt ℝ ∞ ν0 z := by
    have hz' : E.symm z ∈ e.target := by
      obtain ⟨a, ha, he⟩ := hz
      rw [← he]; exact e.map_source ha.1
    have hSnd : SmoothAt (fun x : complexTwoSpace => (e.symm x).2) (E.symm z) :=
      (hEinv.smoothAt _ hz').thenComp (SmoothAt.snd _)
    exact (complexToEuc2CLE_A8.contDiff.contDiffAt.comp _ hSnd.contDiffAt).comp z E.symm.contDiff.contDiffAt
  have hνVcd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc2)) ∞ ν V := by
    have hn : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc2)) ∞ (ν0 ∘ ψ) V :=
      (contMDiffOn_iff_contDiffOn.mpr (fun z hz => (hν0 z hz).contDiffWithinAt)).comp
        (hψcd.mono (sdiff_subset.trans inter_subset_left)) fun _ hy => hy.1.2
    exact hn.congr (fun x hx => hνV x hx)
  have hVreg : T.Φ '' (S.parametrization '' S.sites.regularInterior) ⊆ V := by
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    have hzW : S.parametrization a ∈ T.W := hS ⟨a, cdxS1_regular_sub_surface S ha, rfl⟩
    have hzE : E (S.parametrization a) ∈ W_e := by
      change E.symm (E (S.parametrization a)) ∈ T.W
      simpa using hzW
    have heqF : F (E (S.parametrization a)) = T.Φ (S.parametrization a) := by
      change T.Φ (E.symm (E (S.parametrization a))) = _
      rw [E.symm_apply_apply]
    refine ⟨⟨⟨E (S.parametrization a), hzE, heqF⟩, ?_⟩, ?_⟩
    · change E.symm (ψ (T.Φ (S.parametrization a))) ∈ B
      rw [← heqF, hψleft _ hzE, E.symm_apply_apply]
      refine ⟨(a, 0), ⟨hzero ⟨cdxS1_regular_sub_surface S ha, rfl⟩, ha, trivial⟩, ?_⟩
      exact congrFun heq _
    · exact fun h => Set.disjoint_left.mp hUdis h
        ⟨_, ⟨a, cdxS1_regular_sub_surface S ha, rfl⟩, rfl⟩
  have hVcoord (y : M) (hy : y ∈ V) :
      ∃ a ∈ S.sites.regularInterior, ∃ w : ℂ, (a, w) ∈ e.source ∧
        E.symm (ψ y) = S.chart (a, w) ∧ ν y = complexToEuc2CLE_A8 w ∧
        y = T.Φ (S.chart (a, w)) := by
    obtain ⟨⟨a,w⟩, ⟨hsrc, ha, _⟩, hEq⟩ := hy.1.2
    refine ⟨a, ha, w, hsrc, ?_, ?_, ?_⟩
    · exact hEq.symm.trans (congrFun heq _)
    · rw [hνV y hy]
      change complexToEuc2CLE_A8 (e.symm (E.symm (ψ y))).2 = _
      rw [← hEq, e.left_inv hsrc]
    · rw [← congrFun heq _, hEq]
      exact (hψright y hy.1.1).symm
  have hVzero (y : M) (hy : y ∈ V) : ν y = 0 ↔ y ∈ T.Φ '' S.image := by
    obtain ⟨a, ha, w, hw, hz, hνw, hyEq⟩ := hVcoord y hy
    constructor
    · intro h
      have hw0 : w = 0 := complexToEuc2CLE_A8.injective (by rw [hνw] at h; simpa using h)
      subst w
      exact ⟨S.parametrization a, ⟨a, cdxS1_regular_sub_surface S ha, rfl⟩, hyEq.symm⟩
    · rintro ⟨z, ⟨b, hb, rfl⟩, h⟩
      have hzbW : S.parametrization b ∈ T.W := hS ⟨b, hb, rfl⟩
      have hzW : S.chart (a,w) ∈ T.W := hz ▸ hψmem y hy.1.1
      have hEq : S.parametrization b = S.chart (a,w) :=
        T.injective hzbW hzW (h.trans hyEq)
      have hb0 : (b, (0 : ℂ)) ∈ e.source := hzero (show (b, (0 : ℂ)) ∈ S.sites.zeroSection from ⟨hb, rfl⟩)
      have hp := hEd.injOn hb0 hw (by rw [heq]; exact hEq)
      have hww : (0 : ℂ) = w := congrArg Prod.snd hp
      rw [hνw, ← hww, map_zero]
  have hνU : EqOn ν (fun _ => complexToEuc2CLE_A8 1) U := fun _ h => ite_eq_left h
  have hνcont : ContinuousOn ν (U ∪ V) :=
    (continuousOn_const.congr hνU).union_of_isOpen hνVcd.continuousOn hU hVo
  have hνzero (y : M) (hy : y ∈ U ∪ V) : ν y = 0 ↔ y ∈ T.Φ '' S.image := by
    rcases hy with hu | hv
    · rw [hνU hu]
      exact iff_of_false (fun hz => one_ne_zero (complexToEuc2CLE_A8.injective (by simpa only [map_zero] using hz)))
        (Set.disjoint_left.mp hUdis (subset_closure hu))
    · exact hVzero y hv
  refine ⟨V, ν, hVo, hVU, hVreg, hνcont, hνzero, hνVcd, ?_⟩
  intro y hy hyS
  obtain ⟨a, ha, w, hsrc, hz, hνw, hyEq⟩ := hVcoord y hy
  have hw0 : w = 0 := complexToEuc2CLE_A8.injective (by
    rw [← hνw, (hVzero y hy).mpr hyS, map_zero])
  subst w
  let R : Euc2 → M := fun v => T.Φ (S.chart (a, complexToEuc2CLE_A8.symm v))
  have hR0 : R 0 = y := by
    change T.Φ (S.chart (a, complexToEuc2CLE_A8.symm 0)) = y
    rw [map_zero]; exact hyEq.symm
  have hR_cd : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ R 0 := by
    have hn_sm : SmoothAt (fun v : Euc2 => S.chart (a, complexToEuc2CLE_A8.symm v)) 0 :=
      ((SmoothAt.const _ a).mk (SmoothAt.of_contDiff complexToEuc2CLE_A8.symm.contDiff)).thenComp
        (by rw [map_zero]; exact S.diffeoOn.smoothAt _ ⟨cdxS1_regular_sub_surface S ha, rfl⟩)
    have hm : S.chart (a, complexToEuc2CLE_A8.symm (0 : Euc2)) ∈ T.W := by
      rw [map_zero]
      exact hS ⟨a, cdxS1_regular_sub_surface S ha, rfl⟩
    exact (T.smooth.contMDiffAt (T.openW.mem_nhds hm)).comp 0
      (contMDiffAt_iff_contDiffAt.mpr hn_sm.contDiffAt)
  let c := chartAt Euc4 y
  have hc_src : y ∈ c.source := mem_chart_source Euc4 _
  have hRc : ContDiffAt ℝ ∞ (c ∘ R) 0 := contMDiffAt_iff_contDiffAt.mp
    (((contMDiffOn_chart (x := y)).contMDiffAt (c.open_source.mem_nhds (hR0.symm ▸ hc_src))).comp 0 hR_cd)
  have hνc : ContDiffAt ℝ ∞ (ν ∘ c.symm) (c y) := by
    have hcn : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c.symm (c y) :=
      (contMDiffOn_chart_symm (x := y)).contMDiffAt (c.open_target.mem_nhds (c.map_source hc_src))
    have hn : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc2)) ∞ ν (c.symm (c y)) := by
      rw [c.left_inv hc_src]
      exact hνVcd.contMDiffAt (hVo.mem_nhds hy)
    exact contMDiffAt_iff_contDiffAt.mp (hn.comp (c y) hcn)
  have hevR : ∀ᶠ v in 𝓝 (0 : Euc2), R v ∈ V ∧ R v ∈ c.source := by
    have hIn : R 0 ∈ V ∩ c.source := hR0.symm ▸ ⟨hy,hc_src⟩
    exact hR_cd.continuousAt.eventually ((hVo.inter c.open_source).mem_nhds hIn)
  have hevCoord : ∀ᶠ v in 𝓝 (0 : Euc2),
      (a, complexToEuc2CLE_A8.symm v) ∈ e.source ∧
      S.chart (a, complexToEuc2CLE_A8.symm v) ∈ T.W := by
    have hDom : Continuous (fun v : Euc2 => (a, complexToEuc2CLE_A8.symm v)) :=
      continuous_const.prodMk complexToEuc2CLE_A8.symm.continuous
    have h1 : ∀ᶠ v in 𝓝 (0 : Euc2), (a, complexToEuc2CLE_A8.symm v) ∈ e.source :=
      hDom.continuousAt.eventually (e.open_source.mem_nhds (by simpa using hsrc))
    have h2 : ContinuousAt (fun v : Euc2 => S.chart (a, complexToEuc2CLE_A8.symm v)) 0 := by
      have hc2 : ContinuousAt S.chart ((fun v : Euc2 => (a, complexToEuc2CLE_A8.symm v)) 0) :=
        (S.diffeoOn.smoothAt (a, complexToEuc2CLE_A8.symm (0 : Euc2)) (by
          rw [map_zero]
          exact ⟨cdxS1_regular_sub_surface S ha, rfl⟩)).continuousAt
      exact ContinuousAt.comp (f := fun v : Euc2 => (a, complexToEuc2CLE_A8.symm v))
        (g := S.chart) hc2 (hDom.continuousAt (x := (0 : Euc2)))
    have h3 : ∀ᶠ v in 𝓝 (0 : Euc2), S.chart (a, complexToEuc2CLE_A8.symm v) ∈ T.W :=
      h2.eventually (T.openW.mem_nhds (by
        change S.chart (a, complexToEuc2CLE_A8.symm (0 : Euc2)) ∈ T.W
        rw [map_zero]
        exact hS ⟨a, cdxS1_regular_sub_surface S ha, rfl⟩))
    exact h1.and h3
  have hev : (ν ∘ c.symm) ∘ (c ∘ R) =ᶠ[𝓝 (0 : Euc2)] id := by
    filter_upwards [hevR, hevCoord] with v hv hc'
    change ν (c.symm (c (R v))) = v
    rw [c.left_inv hv.2, hνV _ hv.1]
    have hzE : E (S.chart (a, complexToEuc2CLE_A8.symm v)) ∈ W_e := by
      change E.symm (E (S.chart (a, complexToEuc2CLE_A8.symm v))) ∈ T.W
      rw [E.symm_apply_apply]; exact hc'.2
    have hFeq : F (E (S.chart (a, complexToEuc2CLE_A8.symm v))) = R v := by
      change T.Φ (E.symm (E (S.chart (a, complexToEuc2CLE_A8.symm v)))) = _
      rw [E.symm_apply_apply]
    change complexToEuc2CLE_A8 (e.symm (E.symm (ψ (R v)))).2 = v
    rw [← hFeq, hψleft _ hzE, E.symm_apply_apply, ← congrFun heq _, e.left_inv hc'.1]
    exact complexToEuc2CLE_A8.apply_symm_apply v
  have hder : (fderiv ℝ (ν ∘ c.symm) (c y)).comp (fderiv ℝ (c ∘ R) 0) = ContinuousLinearMap.id ℝ Euc2 := by
    have hw : (c ∘ R) 0 = c y := congrArg c hR0
    rw [← hw, ← fderiv_comp 0 (hw.symm ▸ hνc.differentiableAt (by simp)) (hRc.differentiableAt (by simp)),
      hev.fderiv_eq, fderiv_id]
  intro v
  exact ⟨fderiv ℝ (c ∘ R) 0 v, congrFun (congrArg DFunLike.coe hder) v⟩

end NormalTube
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxS1_exists_normalTube_obstacle
