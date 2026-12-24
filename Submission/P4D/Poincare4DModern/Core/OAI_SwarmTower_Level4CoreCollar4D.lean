import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_RouteB4D
import Submission.P4D.Poincare4DModern.Core.OAI_P1C_AmbientGenericCores4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Bridge from the actual terminal-circle controlled continuous fills
to relative smooth generic cores. No full framing, balancing, or
body-clearance assertion is made for these generic cores. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Metric Topology
open Poincare4DModern.DiffTop
open scoped ContDiff Manifold

/-- A continuous fill of the OUTER circle of a prescribed collar also
fills its inner circle, with carrier contained in the old filling
and the literal collar track. In the inner half of the source disk
we use the old filling, and on its annulus we reverse the collar. -/
theorem swarm_level4_fill_inner_circle
    {M : Type} [TopologicalSpace M]
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (col : Euc2 → M) (hc : ContinuousOn col {u : Euc2 | a ≤ ‖u‖ ∧ ‖u‖ ≤ 1})
    (F : C(ClosedD2,M))
    (hF : ∀ z : BoundaryS1, F (boundaryS1ToD2 z) = col z.1) :
    ∃ G : C(ClosedD2,M),
      (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = col (a • z.1)) ∧
      range G ⊆ range F ∪ col '' {u : Euc2 | a ≤ ‖u‖ ∧ ‖u‖ ≤ 1} := by
  let A : Set ClosedD2 := {x | ‖(x : Euc2)‖ ≤ 1/2}
  let B : Set ClosedD2 := {x | 1/2 ≤ ‖(x : Euc2)‖}
  let fA (x : A) : ClosedD2 :=
    ⟨(2 : ℝ) • x.1.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hx : ‖(x.1 : Euc2)‖ ≤ 1/2 := x.2
      linarith)⟩
  let ρ (x : ClosedD2) := a + (1-a) * (2*(1-‖(x : Euc2)‖))
  let fB (x : ClosedD2) : Euc2 :=
    (ρ x / ‖(x : Euc2)‖) • x.1
  have hρ (x : ClosedD2) (hx : x ∈ B) : a ≤ ρ x ∧ ρ x ≤ 1 := by
    change 1/2 ≤ ‖(x : Euc2)‖ at hx
    have hu := mem_closedBall_zero_iff.mp x.2
    have h0 : 0 ≤ 2*(1-‖(x : Euc2)‖) := by linarith
    have h1 : 2*(1-‖(x : Euc2)‖) ≤ 1 := by linarith
    constructor
    · dsimp [ρ]; nlinarith [mul_nonneg (sub_nonneg.mpr ha1.le) h0]
    · dsimp [ρ]; nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ha1.le)]
  have hBnorm (x : ClosedD2) (hx : x ∈ B) : ‖fB x‖ = ρ x := by
    have hx' : 0 < ‖(x : Euc2)‖ := lt_of_lt_of_le (by norm_num) hx
    have hρ' := ha.trans_le (hρ x hx).1
    rw [show fB x = (ρ x / ‖(x : Euc2)‖) • x.1 from rfl, norm_smul,
      Real.norm_of_nonneg (div_nonneg hρ'.le hx'.le), div_mul_cancel₀ _ hx'.ne']
  have hBtrack : MapsTo fB B {u : Euc2 | a ≤ ‖u‖ ∧ ‖u‖ ≤ 1} := by
    intro x hx
    change a ≤ ‖fB x‖ ∧ ‖fB x‖ ≤ 1
    rw [hBnorm x hx]
    exact hρ x hx
  have hAcont : Continuous fA := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_subtype_val).const_smul (2 : ℝ)
  have hBcont : ContinuousOn fB B := by
    have hρc : Continuous ρ :=
      continuous_const.add (continuous_const.mul
        (continuous_const.mul (continuous_const.sub continuous_subtype_val.norm)))
    exact (hρc.continuousOn.div continuous_subtype_val.norm.continuousOn
      (fun x hx => (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hx).ne')).smul
      continuous_subtype_val.continuousOn
  let G : ClosedD2 → M := fun x => if hx : x ∈ A then F (fA ⟨x,hx⟩) else col (fB x)
  have hGL : ∀ (x : ClosedD2) (hx : x ∈ A), G x = F (fA ⟨x,hx⟩) := fun _ hx => dite_eq_left hx
  have hGR : EqOn G (col ∘ fB) B := by
    intro x hx
    by_cases h : x ∈ A
    · rw [hGL x h]
      have hn : ‖(x : Euc2)‖ = 1/2 := le_antisymm h hx
      let z : BoundaryS1 :=
        ⟨(2 : ℝ) • x.1,mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),hn]; norm_num)⟩
      have hAz : fA ⟨x,h⟩ = boundaryS1ToD2 z := Subtype.ext rfl
      rw [hAz,hF z]
      have hρx : ρ x = 1 := by dsimp [ρ]; rw [hn]; ring
      have hfb : fB x = z.1 := by
        change (ρ x / ‖(x : Euc2)‖) • (x : Euc2) = (2 : ℝ) • x.1
        rw [hρx,hn]
        norm_num
      exact congrArg col hfb.symm
    · exact dite_eq_right h
  have hGAc : ContinuousOn G A := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (show A.domRestrict G = F ∘ fA from funext fun x => hGL _ x.2) ▸
      (F.continuous.comp hAcont)
  have hGBc : ContinuousOn G B := (hc.comp hBcont hBtrack).congr hGR
  have hAB : A ∪ B = univ := by
    ext x; simp [A,B,le_total]
  have hGc : Continuous G := continuousOn_univ.mp (hAB ▸ hGAc.union_of_isClosed hGBc
    (isClosed_le continuous_subtype_val.norm continuous_const)
    (isClosed_le continuous_const continuous_subtype_val.norm))
  refine ⟨⟨G,hGc⟩,?_,?_⟩
  · intro z
    let x := boundaryS1ToD2 z
    have hn : ‖(x : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
    have hx : x ∈ B := by change 1/2 ≤ ‖(x : Euc2)‖; rw [hn]; norm_num
    change G x = _
    rw [hGR hx]
    have hf : fB x = a • z.1 := by
      change (ρ x / ‖(x : Euc2)‖) • (x : Euc2) = a • z.1
      have hρx : ρ x = a := by dsimp [ρ]; rw [hn]; ring
      rw [hρx,hn,div_one]
      rfl
    exact congrArg col hf
  · rintro _ ⟨x,rfl⟩
    by_cases hx : x ∈ A
    · exact Or.inl ⟨fA ⟨x,hx⟩,(hGL x hx).symm⟩
    · have hxB : x ∈ B := by
        change 1/2 ≤ ‖(x : Euc2)‖
        exact le_of_not_ge hx
      exact Or.inr ⟨fB x,hBtrack hxB,(hGR hxB).symm⟩

/-- The outer-circle fills supplied by Route (b) can therefore be
regularized relative to the actual inward CORE collar using the
existing general-position engine. The carrier bound only requires
the original continuous filling together with the chosen collar.
This theorem deliberately does not assert disjointness from old
tower bodies or balance of the new immersed disk. -/
theorem swarm_level4_relative_generic_core_of_outer_fill
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r) {δ : ControlRadius}
    {K : Set M} (hK : IsClosed K)
    {a b c d R S : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hd : d < 1) (hR : 1 < R) (hRS : R < S)
    (col : Euc2 → M)
    (colCont : ContinuousOn col {u : Euc2 | a ≤ ‖u‖})
    (colSmooth : ContMDiffOn (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ col
      {u : Euc2 | a < ‖u‖ ∧ ‖u‖ < S})
    (colImm : ∀ u : Euc2, c ≤ ‖u‖ → ‖u‖ ≤ 1 → IsManifoldImmersionAt 2 4 col u)
    (colInj : InjOn col {u : Euc2 | c ≤ ‖u‖ ∧ ‖u‖ ≤ 1})
    (F : C(ClosedD2,M))
    (seam : ∀ z : BoundaryS1, F (boundaryS1ToD2 z) = col z.1)
    (clear : Disjoint (range F ∪ col '' {u : Euc2 | a ≤ ‖u‖ ∧ ‖u‖ ≤ 1}) K)
    (control : HasControlDiameter r δ
      (range F ∪ col '' {u : Euc2 | a ≤ ‖u‖ ∧ ‖u‖ ≤ 1})) :
    ∃ (g : Euc2 → M) (V : Set Euc2),
      IsOpen V ∧ ClosedD2 ⊆ V ∧
      ContMDiffOn (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ g V ∧
      (∀ u : Euc2, d ≤ ‖u‖ → ‖u‖ ≤ 1 → g u = col u) ∧
      Disjoint (g '' ClosedD2) K ∧
      HasControlDiameter r δ (g '' ClosedD2) ∧
      (∀ u ∈ ClosedD2, IsManifoldImmersionAt 2 4 g u) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → IsManifoldTransverseAt 4 g g u v) ∧
      {p : Euc2 × Euc2 | p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2 ∧
        p.1 ≠ p.2 ∧ g p.1 = g p.2}.Finite ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → g u = g v →
        ‖u‖ < 1 ∧ ‖v‖ < 1) := by
  obtain ⟨G,hG,hGsub⟩ := swarm_level4_fill_inner_circle ha
    (hab.trans (hbc.trans (hcd.trans hd))) col (colCont.mono fun _ h => h.1) F seam
  have hSub : range G ∪ col '' {u : Euc2 | a ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ⊆
      range F ∪ col '' {u : Euc2 | a ≤ ‖u‖ ∧ ‖u‖ ≤ 1} :=
    union_subset hGsub subset_union_right
  exact exists_ambientGenericCore_with_fixedCollar_P1C hr hK ha hab hbc hcd hd hR hRS
    col colCont colSmooth colImm colInj G hG (clear.mono_left hSub) (control.mono hSub)

open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles in
/-- Actual terminal-circle outer fill on a three-level V2 chart admits
a controlled relative generic core, with the literal inward zero-slice
collar retained. The regular collar and its controlled image are derived
from the given three-level chart, not imposed on an arbitrary fill. -/
theorem swarm_level4_actual_relative_cores_of_threeLevel
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M}
    {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}
    (E : V3BalancedCoreCaps_v2 Q N_sep) (k : OG.κ)
    {U_body Ω : Set M} {B : OAIBodyStagesWithOutletDisks_A8 (G_W k) U_body}
    (C : A8ThreeLevelCollaredChart (G_W k) U_body Ω (interior (N_sep k) ∩ OG.obstacleWExtᶜ) B)
    (ε_T : ControlRadius)
    (hδ : ∀ t, δ_out t ≤ chainControlRadius ε_T 3 (by omega) t)
    (hη : ∀ t, η_fill t ≤ chainControlRadius ε_T 3 (by omega) t) :
    ∀ j : C.ct.tower.Terminal,
    ∃ (g : Euc2 → M) (V : Set Euc2) (d : ℝ),
      IsOpen V ∧ ClosedD2 ⊆ V ∧ d < 1 ∧
      ContMDiffOn (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ g V ∧
      (∀ u : Euc2, d ≤ ‖u‖ → ‖u‖ ≤ 1 →
        g u = C.Φ ((C.ct.tower.terminalBoundary j).chart (oaiEuc2Iso u,0))) ∧
      Disjoint (g '' ClosedD2) OG.obstacleWExt ∧
      HasControlDiameter r ε_T (g '' ClosedD2) ∧
      (∀ u ∈ ClosedD2, IsManifoldImmersionAt 2 4 g u) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → IsManifoldTransverseAt 4 g g u v) ∧
      {p : Euc2 × Euc2 | p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2 ∧
        p.1 ≠ p.2 ∧ g p.1 = g p.2}.Finite ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → g u = g v →
        ‖u‖ < 1 ∧ ‖v‖ < 1) := by
  obtain ⟨F,hFb,hFobs,_,hFcontrol⟩ :=
    exists_secondLayer_controlledFills_of_threeLevel_v2_ST E k C ε_T hδ hη
  intro j
  let bc := C.ct.tower.terminalBoundary j
  obtain ⟨H,hHo,hHcont,hHd⟩ := bc.diffeoOn.extends_to_open isCompact_attachingCircle
  let O := C.W ∩ C.Φ ⁻¹' (interior (N_sep k) ∩ OG.obstacleWExtᶜ)
  have hO : IsOpen O := C.Φ_smooth.continuousOn.isOpen_inter_preimage C.openW
    (isOpen_interior.inter OG.isClosed_obstacleWExt.isOpen_compl)
  let U := H ∩ bc.chart ⁻¹' O
  have hU : IsOpen U := hHd.cont.isOpen_inter_preimage hHo hO
  have hUa : attachingCircle ⊆ U := by
    intro z hz
    have hb : bc.chart z ∈ bc.support := mem_image_of_mem _ hz
    exact ⟨hHcont hz, C.ct.support_subset_ambient (C.ct.outlet_subset j hb),
      C.terminal_outlets_sub j (mem_image_of_mem _ hb)⟩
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
  let raw : Euc2 → M := C.Φ ∘ bc.chart ∘ L
  have hbcCD : ContMDiffOn (𝓘(ℝ,complexTwoSpace)) (𝓘(ℝ,complexTwoSpace)) ∞ bc.chart H := by
    intro x hx
    exact (hHd.smoothAt x hx).contDiffAt.contMDiffAt.contMDiffWithinAt
  have hRawCD : ContMDiffOn (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ raw V₀ :=
    C.Φ_smooth.comp (hbcCD.comp L.contDiff.contMDiff.contMDiffOn
      (fun u hu => (hLU hu).1)) (fun u hu => (hLU hu).2.1)
  have hPhiInj : InjOn C.Φ C.W := by
    intro x hx y hy he
    have hh : C.chart.symm ⟨x,hx⟩ = C.chart.symm ⟨y,hy⟩ := by
      apply Subtype.ext
      rw [← C.Φ_eq_chart_symm ⟨x,hx⟩,← C.Φ_eq_chart_symm ⟨y,hy⟩,he]
    exact congrArg Subtype.val (C.chart.symm.injective hh)
  have hRawInj : InjOn raw V₀ := by
    intro u hu v hv he
    exact hLi (hHd.injOn (hLU hu).1 (hLU hv).1
      (hPhiInj (hLU hu).2.1 (hLU hv).2.1 he))
  have hRawImm (u : Euc2) (hu : u ∈ V₀) : IsManifoldImmersionAt 2 4 raw u := by
    let x := L u
    let y := bc.chart x
    have hx := hLU hu
    have hy : y ∈ C.W := hx.2.1
    have hbc : DifferentiableAt ℝ bc.chart x := (hHd.smoothAt x hx.1).contDiffAt.differentiableAt (by simp)
    have hφ : ContMDiffAt (𝓘(ℝ,complexTwoSpace)) (𝓘(ℝ,Euc4)) ∞ C.Φ y :=
      C.Φ_smooth.contMDiffAt (C.openW.mem_nhds hy)
    have hchart : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (chartAt Euc4 (C.Φ y)) (C.Φ y) :=
      contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
    have hder := ((contMDiffAt_iff_contDiffAt.mp (hchart.comp y hφ)).differentiableAt (by simp)).hasFDerivAt
    have hcomp := (hder.comp x hbc.hasFDerivAt).comp u L.hasFDerivAt
    change Injective (fderiv ℝ (chartAt Euc4 (C.Φ (bc.chart (L u))) ∘ raw) u)
    have he : chartAt Euc4 (C.Φ (bc.chart (L u))) ∘ raw =
        ((chartAt Euc4 (C.Φ y) ∘ C.Φ) ∘ bc.chart) ∘ L := rfl
    rw [he,hcomp.fderiv]
    have hbcinj : Injective (fderiv ℝ bc.chart x) := by
      rw [← differential_eq_fderiv]
      exact (hHd.localDiffeoAt x hx.1).iso.injective
    exact ((C.Φ_bij y hy).injective.comp hbcinj).comp hLi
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

#print axioms swarm_level4_fill_inner_circle
#print axioms swarm_level4_relative_generic_core_of_outer_fill
#print axioms swarm_level4_actual_relative_cores_of_threeLevel

end Poincare4DModern.Core
