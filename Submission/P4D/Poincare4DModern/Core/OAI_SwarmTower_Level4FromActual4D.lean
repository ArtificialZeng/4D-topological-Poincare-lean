import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_ActualThreeLevelControlled4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Relative Level-4 generic cores from any actual controlled chart,
without demanding an A8 packet with an unavailable full-width guard. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped ContDiff Manifold
theorem swarm_level4_actual_relative_cores_of_controlled_chart
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M}
    {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}
    (E : V3BalancedCoreCaps_v2 Q N_sep) (k : OG.κ)
    (tower : Tower) {W : Set complexTwoSpace} (Φ : complexTwoSpace → M)
    (hW : IsOpen W) (hSupport : tower.support ⊆ W)
    (hSmooth : ContMDiffOn (𝓘(ℝ,complexTwoSpace)) (𝓘(ℝ,Euc4)) ∞ Φ W)
    (hReg : ∀ z ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z))
    (hPhiInj : InjOn Φ W)
    (hTerm : ∀ j : tower.Terminal, Φ '' (tower.terminalBoundary j).support ⊆ interior (N_sep k) ∩ OG.obstacleWExtᶜ)
    (ε_T : ControlRadius)
    (hδ : ∀ t, δ_out t ≤ chainControlRadius ε_T 3 (by omega) t)
    (hη : ∀ t, η_fill t ≤ chainControlRadius ε_T 3 (by omega) t) :
    ∀ j : tower.Terminal,
    ∃ (g : Euc2 → M) (V : Set Euc2) (d : ℝ),
      IsOpen V ∧ ClosedD2 ⊆ V ∧ d < 1 ∧
      ContMDiffOn (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ g V ∧
      (∀ u : Euc2, d ≤ ‖u‖ → ‖u‖ ≤ 1 →
        g u = Φ ((tower.terminalBoundary j).chart (oaiEuc2Iso u,0))) ∧
      Disjoint (g '' ClosedD2) OG.obstacleWExt ∧
      HasControlDiameter r ε_T (g '' ClosedD2) ∧
      (∀ u ∈ ClosedD2, IsManifoldImmersionAt 2 4 g u) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → IsManifoldTransverseAt 4 g g u v) ∧
      {p : Euc2 × Euc2 | p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2 ∧
        p.1 ≠ p.2 ∧ g p.1 = g p.2}.Finite ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → g u = g v →
        ‖u‖ < 1 ∧ ‖v‖ < 1) := by
  have hγ_cont (j : tower.Terminal) : Continuous (Φ ∘ (tower.terminalBoundary j).circle) :=
    hSmooth.continuousOn.comp_continuous (tower.terminalBoundary j).continuous_circle
      (fun t => hSupport (tower.outlet_subset j (FramedCircle.circle_mem_image _ t)))
  let γ (j : tower.Terminal) : C(BoundaryS1,M) := ⟨(Φ ∘ (tower.terminalBoundary j).circle) ∘ swarmBoundaryUnit,
    (hγ_cont j).comp continuous_swarmBoundaryUnit⟩
  have hs (j : tower.Terminal) : range (γ j) ⊆ interior (N_sep k) ∩ OG.obstacleWExtᶜ := by
    rintro _ ⟨z,rfl⟩
    exact hTerm j (mem_image_of_mem _ (FramedCircle.circle_mem_image _ (swarmBoundaryUnit z)))
  obtain ⟨F,hFb,hFobs,_,hFcontrol⟩ :=
    exists_secondLayer_controlledFills_v2_ST E ε_T hδ hη k γ
      (fun j => (hs j).trans (inter_subset_left.trans interior_subset))
      (fun j => (hs j).trans inter_subset_right)
  intro j
  let bc := tower.terminalBoundary j
  obtain ⟨H,hHo,hHcont,hHd⟩ := bc.diffeoOn.extends_to_open isCompact_attachingCircle
  let O := W ∩ Φ ⁻¹' (interior (N_sep k) ∩ OG.obstacleWExtᶜ)
  have hO : IsOpen O := hSmooth.continuousOn.isOpen_inter_preimage hW
    (isOpen_interior.inter OG.isClosed_obstacleWExt.isOpen_compl)
  let U := H ∩ bc.chart ⁻¹' O
  have hU : IsOpen U := hHd.cont.isOpen_inter_preimage hHo hO
  have hUa : attachingCircle ⊆ U := by
    intro z hz
    have hb : bc.chart z ∈ bc.support := mem_image_of_mem _ hz
    exact ⟨hHcont hz, hSupport (tower.outlet_subset j hb),
      hTerm j (mem_image_of_mem _ hb)⟩
  have hNear : (fun z : complexTwoSpace => z ∈ U) =ᶠ[𝓝ˢ attachingCircle] (fun _ => True) := by
    filter_upwards [hU.mem_nhdsSet.mpr hUa] with z hz
    exact propext ⟨fun _ => trivial,fun _ => hz⟩
  obtain ⟨q,s,hq,hq4,hs,_,hbox⟩ :=
    exists_annular_box_of_eventuallyEq_attachingCircle_ST hNear
  let L : Euc2 →L[ℝ] complexTwoSpace :=
    oaiEuc2Iso.toContinuousLinearEquiv.toContinuousLinearMap.prod 0
  have hL (u : Euc2) : L u = (oaiEuc2Iso u,0) := rfl
  have hLi : Injective L := fun x y he => oaiEuc2Iso.injective (congrArg Prod.fst he)
  have hband (u : Euc2) (h1 : 1-q < ‖u‖) (h2 : ‖u‖ < 1+q) : L u ∈ U := by
    apply (hbox (L u) ?_ ?_ ?_).mpr trivial
    · rwa [hL,LinearIsometryEquiv.norm_map]
    · rwa [hL,LinearIsometryEquiv.norm_map]
    · rw [hL]; simpa using hs
  let V₀ : Set Euc2 := {u | 1-q < ‖u‖ ∧ ‖u‖ < 1+q}
  have hV₀ : IsOpen V₀ :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hLU : MapsTo L V₀ U := fun u hu => hband u hu.1 hu.2
  let raw : Euc2 → M := Φ ∘ bc.chart ∘ L
  have hbcCD : ContMDiffOn (𝓘(ℝ,complexTwoSpace)) (𝓘(ℝ,complexTwoSpace)) ∞ bc.chart H := by
    intro x hx
    exact (hHd.smoothAt x hx).contDiffAt.contMDiffAt.contMDiffWithinAt
  have hRawCD : ContMDiffOn (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ raw V₀ :=
    hSmooth.comp (hbcCD.comp L.contDiff.contMDiff.contMDiffOn
      (fun u hu => (hLU hu).1)) (fun u hu => (hLU hu).2.1)
  have hRawInj : InjOn raw V₀ := by
    intro u hu v hv he
    exact hLi (hHd.injOn (hLU hu).1 (hLU hv).1
      (hPhiInj (hLU hu).2.1 (hLU hv).2.1 he))
  have hRawImm (u : Euc2) (hu : u ∈ V₀) : IsManifoldImmersionAt 2 4 raw u := by
    let x := L u
    let y := bc.chart x
    have hx := hLU hu
    have hy : y ∈ W := hx.2.1
    have hbc : DifferentiableAt ℝ bc.chart x := (hHd.smoothAt x hx.1).contDiffAt.differentiableAt (by simp)
    have hφ : ContMDiffAt (𝓘(ℝ,complexTwoSpace)) (𝓘(ℝ,Euc4)) ∞ Φ y :=
      hSmooth.contMDiffAt (hW.mem_nhds hy)
    have hchart : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (chartAt Euc4 (Φ y)) (Φ y) :=
      contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
    have hder := ((contMDiffAt_iff_contDiffAt.mp (hchart.comp y hφ)).differentiableAt (by simp)).hasFDerivAt
    have hcomp := (hder.comp x hbc.hasFDerivAt).comp u L.hasFDerivAt
    change Injective (fderiv ℝ (chartAt Euc4 (Φ (bc.chart (L u))) ∘ raw) u)
    have he : chartAt Euc4 (Φ (bc.chart (L u))) ∘ raw =
        ((chartAt Euc4 (Φ y) ∘ Φ) ∘ bc.chart) ∘ L := rfl
    rw [he,hcomp.fderiv]
    have hbcinj : Injective (fderiv ℝ bc.chart x) := by
      rw [← differential_eq_fderiv]
      exact (hHd.localDiffeoAt x hx.1).iso.injective
    exact ((hReg y hy).injective.comp hbcinj).comp hLi
  let a := 1-q/2
  let b := 1-q/3
  let c := 1-q/4
  let d := 1-q/8
  let R := 1+q/4
  let S := 1+q/2
  let T := 1+3*q/4
  have ha : 0 < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a,b]; linarith
  have hbc : b < c := by dsimp [b,c]; linarith
  have hcd : c < d := by dsimp [c,d]; linarith
  have hd : d < 1 := by dsimp [d]; linarith
  have hR : 1 < R := by dsimp [R]; linarith
  have hRS : R < S := by dsimp [R,S]; linarith
  have hST : S < T := by dsimp [S,T]; linarith
  let clip (u : Euc2) := (min 1 (T/‖u‖)) • u
  have hclipEq (u : Euc2) (hu : ‖u‖ ≤ T) (hpos : 0 < ‖u‖) : clip u = u := by
    dsimp [clip]
    rw [min_eq_left ((le_div_iff₀ hpos).mpr (by simpa using hu)),one_smul]
  have hclipCont : ContinuousOn clip {u : Euc2 | a ≤ ‖u‖} :=
    ((ContinuousOn.inf continuousOn_const (continuousOn_const.div continuous_norm.continuousOn
      (fun u hu => (ha.trans_le hu).ne'))).smul continuousOn_id)
  have hclipV : MapsTo clip {u : Euc2 | a ≤ ‖u‖} V₀ := by
    intro u hu
    have hu0 : 0 < ‖u‖ := ha.trans_le hu
    have hnorm : ‖clip u‖ = min ‖u‖ T := by
      dsimp [clip]
      rw [norm_smul,Real.norm_of_nonneg (le_min zero_le_one (div_nonneg (by dsimp [T]; linarith) hu0.le)),
        min_mul_of_nonneg _ _ hu0.le,one_mul,div_mul_cancel₀ _ hu0.ne']
    change 1-q < ‖clip u‖ ∧ ‖clip u‖ < 1+q
    rw [hnorm]
    exact ⟨lt_min (by dsimp [a] at hu; linarith) (by dsimp [T]; linarith),
      (min_le_right _ _).trans_lt (by dsimp [T]; linarith)⟩
  let col := raw ∘ clip
  have hColCont : ContinuousOn col {u : Euc2 | a ≤ ‖u‖} :=
    hRawCD.continuousOn.comp hclipCont hclipV
  have hColEq (u : Euc2) (hu : a ≤ ‖u‖) (hv : ‖u‖ ≤ T) : col u = raw u :=
    congrArg raw (hclipEq u hv (ha.trans_le hu))
  have hColCD : ContMDiffOn (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ col {u : Euc2 | a < ‖u‖ ∧ ‖u‖ < S} := by
    apply (hRawCD.mono ?_).congr
    · intro u hu
      exact (hColEq u hu.1.le (hu.2.trans hST).le)
    · intro u hu
      exact ⟨by dsimp [a] at hu; linarith [hu.1],by dsimp [S] at hu; linarith [hu.2]⟩
  have hColImm (u : Euc2) (hu : c ≤ ‖u‖) (h1 : ‖u‖ ≤ 1) : IsManifoldImmersionAt 2 4 col u := by
    have hO : IsOpen {v : Euc2 | a < ‖v‖ ∧ ‖v‖ < T} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have huO : u ∈ {v : Euc2 | a < ‖v‖ ∧ ‖v‖ < T} :=
      ⟨(hab.trans hbc).trans_le hu,h1.trans_lt (by dsimp [T]; linarith)⟩
    have he : col =ᶠ[𝓝 u] raw :=
      Filter.eventually_of_mem (hO.mem_nhds huO) (fun v hv => hColEq v hv.1.le hv.2.le)
    have he' : chartAt Euc4 (col u) ∘ col =ᶠ[𝓝 u] chartAt Euc4 (raw u) ∘ raw := by
      rw [he.eq_of_nhds]
      exact he.fun_comp _
    unfold IsManifoldImmersionAt
    rw [he'.fderiv_eq]
    exact hRawImm u ⟨by dsimp [c] at hu; linarith,h1.trans_lt (by linarith)⟩
  have hColInj : InjOn col {u : Euc2 | c ≤ ‖u‖ ∧ ‖u‖ ≤ 1} := by
    intro u hu v hv he
    have hT : 1 ≤ T := by dsimp [T]; linarith
    rw [hColEq u ((hab.trans hbc).le.trans hu.1) (hu.2.trans hT),
        hColEq v ((hab.trans hbc).le.trans hv.1) (hv.2.trans hT)] at he
    exact hRawInj ⟨by dsimp [c] at hu; linarith [hu.1],hu.2.trans_lt (by linarith)⟩
      ⟨by dsimp [c] at hv; linarith [hv.1],hv.2.trans_lt (by linarith)⟩ he
  have hColSub : col '' {u : Euc2 | a ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ⊆ interior (N_sep k) ∩ OG.obstacleWExtᶜ := by
    rintro _ ⟨u,hu,rfl⟩
    exact (hLU (hclipV hu.1)).2.2
  have hseam (z : BoundaryS1) : F j (boundaryS1ToD2 z) = col z.1 := by
    rw [hFb j z,hColEq z.1 (by rw [mem_sphere_zero_iff_norm.mp z.2]; dsimp [a]; linarith)
      (by rw [mem_sphere_zero_iff_norm.mp z.2]; dsimp [T]; linarith)]
    rfl
  have hclear : Disjoint (range (F j) ∪ col '' {u : Euc2 | a ≤ ‖u‖ ∧ ‖u‖ ≤ 1}) OG.obstacleWExt :=
    disjoint_left.mpr (fun x hx ho => by
      rcases hx with hf | hc
      · exact hFobs j hf ho
      · exact (hColSub hc).2 ho)
  have hControl : HasControlDiameter r ε_T
      (range (F j) ∪ col '' {u : Euc2 | a ≤ ‖u‖ ∧ ‖u‖ ≤ 1}) :=
    hFcontrol.mono (union_subset ((subset_iUnion (fun t => range (F t)) j).trans subset_union_right)
      (hColSub.trans (inter_subset_left.trans (interior_subset.trans subset_union_left))))
  obtain ⟨g,V,hVo,hDV,hgCD,hgCol,hgClear,hgControl,hgImm,hgTr,hgFin,hgOpen⟩ :=
    swarm_level4_relative_generic_core_of_outer_fill P.continuous_r OG.isClosed_obstacleWExt
      ha hab hbc hcd hd hR hRS col hColCont hColCD hColImm hColInj (F j) hseam hclear hControl
  refine ⟨g,V,d,hVo,hDV,hd,hgCD,?_,hgClear,hgControl,hgImm,hgTr,hgFin,hgOpen⟩
  intro u hu h1
  rw [hgCol u hu h1, hColEq u ((hab.trans (hbc.trans hcd)).le.trans hu)
    (h1.trans (by dsimp [T]; linarith))]
  rfl

/-- Original-root actual chart and all its actual terminal relative
generic Level-4 cores, with no remaining cap/body separation input.
The rerooted Whitney collar and final Level-4 disk clearance/balance
are deliberately not asserted. -/
theorem swarm_exists_actual_original_root_with_level4_cores
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M}
    {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}
    (E : V3BalancedCoreCaps_v2 Q N_sep)
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (hPair : Pairwise (fun i j : Σ k, Height2CapIndex (G_W k) =>
      Disjoint (range (E.cap i.1 i.2).disc.framing) (range (E.cap j.1 j.2).disc.framing)))
    (k : OG.κ) {Ω : Set M} (hΩ : IsOpen Ω) (hNΩ : N_sep k ⊆ Ω)
    (ε_T : ControlRadius)
    (hδ : ∀ t, δ_out t ≤ chainControlRadius ε_T 3 (by omega) t)
    (hη : ∀ t, η_fill t ≤ chainControlRadius ε_T 3 (by omega) t) :
    ∃ (tower : Tower) (W : Set complexTwoSpace) (Φ : complexTwoSpace → M)
      (φ : (Φ '' W) ≃ₜ W),
      tower.Admissible ∧ tower.HasLevels [.uncapped,.uncapped,.partiallyCapped] ∧
      IsOpen W ∧ IsOpen (Φ '' W) ∧ tower.support ⊆ W ∧ Φ '' W ⊆ Ω ∧
      (∀ z : W, Φ z.1 = (φ.symm z).1) ∧
      ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W ∧
      (∀ z ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z)) ∧
      (∀ j : tower.Terminal, Φ '' (tower.terminalBoundary j).support ⊆ interior (N_sep k) ∩ OG.obstacleWExtᶜ) ∧
      (∀ j : tower.Terminal,
        ∃ (g : Euc2 → M) (V : Set Euc2) (d : ℝ),
      IsOpen V ∧ ClosedD2 ⊆ V ∧ d < 1 ∧
      ContMDiffOn (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ g V ∧
      (∀ u : Euc2, d ≤ ‖u‖ → ‖u‖ ≤ 1 →
        g u = Φ ((tower.terminalBoundary j).chart (oaiEuc2Iso u,0))) ∧
      Disjoint (g '' ClosedD2) OG.obstacleWExt ∧
      HasControlDiameter r ε_T (g '' ClosedD2) ∧
      (∀ u ∈ ClosedD2, IsManifoldImmersionAt 2 4 g u) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → IsManifoldTransverseAt 4 g g u v) ∧
      {p : Euc2 × Euc2 | p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2 ∧
        p.1 ≠ p.2 ∧ g p.1 = g p.2}.Finite ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → g u = g v →
        ‖u‖ < 1 ∧ ‖v‖ < 1)) := by
  obtain ⟨B,t,R,tower,W,Φ,φ,_,_,_,_,ha,hl,_,_,hWo,hVo,hWL,hVΩ,hφ,hcd,hbij,_,_,_,_,hTerm⟩ :=
    swarm_exists_actual_threeLevel_original_root E hGW hGW_int hPair k hΩ hNΩ
  have hSupport : tower.support ⊆ W := subset_union_left.trans hWL
  have hi : InjOn Φ W := by
    intro x hx y hy he
    have h := φ.symm.injective (show φ.symm ⟨x,hx⟩ = φ.symm ⟨y,hy⟩ from
      Subtype.ext ((hφ ⟨x,hx⟩).symm.trans (he.trans (hφ ⟨y,hy⟩))))
    exact congrArg Subtype.val h
  exact ⟨tower,W,Φ,φ,ha,hl,hWo,hVo,hSupport,hVΩ,hφ,hcd,hbij,hTerm,
    swarm_level4_actual_relative_cores_of_controlled_chart E k tower Φ hWo hSupport hcd hbij hi hTerm ε_T hδ hη⟩

#print axioms swarm_level4_actual_relative_cores_of_controlled_chart
#print axioms swarm_exists_actual_original_root_with_level4_cores
end Poincare4DModern.Core
